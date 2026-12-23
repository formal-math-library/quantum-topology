/-
The space of a surface is at most as large as the state space of a handlebody that it bounds.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.OddDimension
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPairPairing

/-!
# An upper bound on the dimension of the space of a connected surface

The tests of the handlebody side of a standard pair separate the vectors of the surface, and a
combination of tests is the zero functional as soon as its class in the state space of the
handlebody is zero.  So the space of the surface embeds into the dual of a quotient of a subspace
of the state space.

## Main results

* `Canon.bhmvSpace.finrank_le_of_collar`: the bound by the coloured paths of the handlebody.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.bhmvSpace

open StandardPair

/-- **The bound.**  A connected surface that bounds the standard handlebody of genus `g` through a
collar has a space of dimension at most the number of coloured paths of length `g`. -/
theorem finrank_le_of_collar {m : ℕ} (hm : 1 ≤ m) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)))
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W))
    {S : ExtendedSurface} [ConnectedSpace S.surface.carrier] {g : ℕ}
    {c : S.surface.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation S.surface.reverse.orientation)
      (standardHandlebodyOrientation [g]) c) :
    Module.Finite ℂ (bhmvSpace θ S) ∧
      finrank ℂ (bhmvSpace θ S) ≤ Fintype.card (BHMVPlanar.ColouredPath (2 * m - 1) m g) := by
  have hp : 3 ≤ 2 * m + 1 := by omega
  have : Nonempty S.surface.reverse.carrier := (inferInstance : Nonempty S.surface.carrier)
  obtain ⟨p₀, hp₀⟩ := exists_notMem_range hc
  obtain ⟨hfin, hle⟩ := BHMVPlanar.finrank_bhmvStateSpace_le_card_colouredPath (g := g) hm ha
  let Test := {K : FramedLink (collarModel 2) (handlebodies (p₀ := p₀) hc).carrier //
    ∀ i t, (K.band i t).proj ∈ (collarModel 2).interior (handlebodies (p₀ := p₀) hc).carrier}
  let state : (Test →₀ ℂ) →ₗ[ℂ] bhmvStateSpace ℂ a [g] :=
    Finsupp.linearCombination ℂ fun K => bhmvStateSpace.vector ℂ a
      ((K.1 : FramedLink (collarModel 2) (reverseDomain (p₀ := p₀) hc).Space).map
        (contMDiff_nearMap hc) (injective_nearMap hc)
        (isOrientationPreserving_nearMap hc).injective_mfderiv)
  let T : (Test →₀ ℂ) →ₗ[ℂ] (bhmvSpace θ S →ₗ[ℂ] ℂ) := Finsupp.linearCombination ℂ fun K =>
    evaluate θ ((testPair (p₀ := p₀) hc 0).withLink K.1 K.2)
  have hker : LinearMap.ker state ≤ LinearMap.ker T := fun x hx =>
    linearCombination_evaluate_eq_zero hc hp₀ hp ha hθ x hx
  let Q := (LinearMap.ker state).liftQ T hker
  have : Module.Finite ℂ ((Test →₀ ℂ) ⧸ LinearMap.ker state) :=
    Module.Finite.equiv state.quotKerEquivRange.symm
  have hQ : finrank ℂ (LinearMap.range Q) ≤ finrank ℂ (bhmvStateSpace ℂ a [g]) :=
    (LinearMap.finrank_range_le Q).trans
      (state.quotKerEquivRange.finrank_eq.le.trans (Submodule.finrank_le _))
  let ev : bhmvSpace θ S →ₗ[ℂ] (LinearMap.range Q →ₗ[ℂ] ℂ) :=
    (LinearMap.range Q).subtype.flip
  have hev : Injective ev := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    refine eq_zero_of_forall_evaluate_eq_zero hc hp₀ hp ha hθ fun K hK => ?_
    have h := LinearMap.congr_fun hv
      ⟨T (Finsupp.single ⟨K, hK⟩ 1), ⟨Submodule.Quotient.mk (Finsupp.single ⟨K, hK⟩ 1), rfl⟩⟩
    simpa [ev, T] using h
  refine ⟨Module.Finite.of_injective ev hev, ?_⟩
  calc finrank ℂ (bhmvSpace θ S) ≤ finrank ℂ (LinearMap.range Q →ₗ[ℂ] ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hev
    _ = finrank ℂ (LinearMap.range Q) := Subspace.dual_finrank_eq
    _ ≤ _ := hQ.trans hle

end Canon.bhmvSpace

end
