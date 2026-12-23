/-
The first cohomology of a surgery as the solutions of the linking equations.
-/
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementMeridians
import Canon.Lemmas.Kirby.SurgeryMeridianLinking

/-!
# Classes of a surgery and their values on the meridians

Surgery on a framed link of the 3-sphere gives a closed manifold `M`, and a class in `H¹(M; G)` is
determined by its values on the meridians of the components.  The families of values are the
solutions of the equations `∏ j, d j ^ B i j = 1`, with `B` the linking matrix.

## Main results

* `Checks.existsUnique_isMeridianClassValue_iff`
-/

open Metric SpinModular
open scoped Manifold ContDiff

namespace Checks

universe w

variable {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L.toLink}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **First cohomology of a surgery.**  A family of elements of `G` is the family of values on the
meridians of exactly one class in `H¹(M; G)` if and only if it solves the linking equations. -/
theorem existsUnique_isMeridianClassValue_iff (h : Kirby.IsSurgeryExterior L T M o g) (x₀ : M)
    {G : Type w} [CommGroup G] (d : Fin m → G) :
    (∃! η : FundamentalGroup M x₀ →* G, ∀ i, Kirby.IsMeridianClassValue η g T i (d i)) ↔
      ∀ i, ∏ j, d j ^ L.toLink.linkingMatrix L.framing i j = 1 := by
  refine ⟨fun ⟨η, hη, _⟩ => h.prod_zpow_meridianClassValue hη, fun hd => ?_⟩
  obtain ⟨L₀, v, hv, hiso, hfr, hmat⟩ := exists_spatialLink L
  obtain ⟨τ, ψ, σ, hτ, hg, hiff⟩ := exists_gluing_isMeridianClassValue_iff.{w} h hiso hfr
  set F : Canon.SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  obtain ⟨s, ⟨hs, hsv⟩, huniq⟩ := existsUnique_class_surgeryValues (F := F) (o := o.toOther)
    (c := (0 : Additive G)) (add_zero 0) hτ hg (v := Additive.ofMul ∘ d) fun i => by
      rw [← hmat, ← ofMul_one]
      refine (prod_zpow_eq_iff _ d _ 1).1 ?_
      rw [one_zpow, hd i]
  obtain ⟨η, rfl, hη⟩ := existsUnique_cohomologyClass (F := F) hτ hg x₀ hs
  exact ⟨η, (hiff x₀ η d).2 hsv, fun η' hη' =>
    hη η' (huniq _ ⟨cohomologyClass_planeTurn η', (hiff x₀ η' d).1 hη'⟩)⟩

end Checks
