/-
Another inclusion of the bounding surface of the target in a closed-up surface.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Manifold.MovePoints

/-!
# Twisted closed-up surfaces

A bordism has diffeomorphisms which are the identity near its ends and not everywhere.  Composed
with such a diffeomorphism of the bounding surface `F₁`, the inclusion of `F₁` in a closed-up
surface `F₀ ∪ S ∪ -F₁` still presents it as one.

## Main results

* `BordismB.exists_diffeomorph_apply_ne`: a diffeomorphism of a bordism which is the identity on
  the collars near the ends and moves a point.
* `BordismB.CSig.IsClosedUpSurface.exists_ne`: a second inclusion of the bounding surface of the
  target in a closed-up surface.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A bordism with a non-empty incoming end has an orientation-preserving diffeomorphism which
moves a point and is the identity at the points of the in-collar of height less than `1` and on
the out-collar. -/
theorem exists_diffeomorph_apply_ne (W : BordismB M N) [Nonempty M.carrier] :
    ∃ (φ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier) (w : W.carrier), φ w ≠ w ∧
      W.orientation.Preserves W.orientation φ ∧
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < 1 → φ (W.inCollar p) = W.inCollar p) ∧
      ∀ p, φ (W.outCollar p) = W.outCollar p := by
  obtain ⟨y⟩ := ‹Nonempty M.carrier›
  let γ : ℝ → W.carrier := fun s => W.inCollar (Manifold.halfLineMk s, y)
  have hγ : Continuous γ := W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
    (Manifold.continuous_halfLineMk.prodMk continuous_const)
  let U : Set W.carrier := W.inCollar '' {p | 1 < p.1.1 0}
  have hU : IsOpen U := W.isLocalDiffeomorph_inCollar.isOpenMap _
    (isOpen_lt continuous_const (Manifold.continuous_halfLineCoord.comp continuous_fst))
  have h2 : γ 2 ∈ U := ⟨_, lt_of_lt_of_eq one_lt_two
    (Manifold.halfLineCoord_mk_of_nonneg zero_le_two).symm, rfl⟩
  have h3 := (hγ.tendsto 2).eventually (Manifold.eventually_exists_diffeomorph_apply_eq
    (W.isInteriorPoint_inCollar_halfLineMk two_pos y) (hU.mem_nhds h2))
  obtain ⟨s, ⟨⟨φ, hφ, hφU, hφo, -⟩, hs0⟩, hs⟩ := ((h3.and (lt_mem_nhds two_pos)).filter_mono
    nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (a := (2 : ℝ)) (s := {2}ᶜ))).exists
  refine ⟨φ, γ 2, fun h => hs ?_, hφo _, fun p hp => hφU _ ?_, fun p => hφU _ ?_⟩
  · exact ((W.inCollar_halfLineMk_eq_iff hs0.le zero_le_two).1 (hφ.symm.trans h)).1
  · rintro ⟨q, hq, hqp⟩
    rw [W.injective_inCollar hqp] at hq
    exact lt_asymm hp hq
  · rintro ⟨q, -, hqp⟩
    exact disjoint_left.1 W.disjoint_range ⟨q, hqp⟩ ⟨p, rfl⟩

namespace CSig

/-- The bounding surface of a non-empty target lies in a closed-up surface in more than one way:
its inclusion may be composed with a diffeomorphism which is the identity near the boundary. -/
theorem IsClosedUpSurface.exists_ne {Y₀ Y₁ : ClosedOrientedManifold 1}
    {F₀ : BordismB (ClosedOrientedManifold.empty 1) Y₀} {S : BordismB Y₀ Y₁}
    {F₁ : BordismB (ClosedOrientedManifold.empty 1) Y₁}
    {C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)}
    {iIn : F₀.carrier → C.carrier} {iS : S.carrier → C.carrier}
    {iOut : F₁.reverse.carrier → C.carrier} [Nonempty Y₁.carrier]
    (h : IsClosedUpSurface F₀ S F₁ C iIn iS iOut) :
    ∃ i, i ≠ iOut ∧ IsClosedUpSurface F₀ S F₁ C iIn iS i := by
  obtain ⟨G, a₁, a₂, c, hG, hC, rfl, rfl⟩ := h
  obtain ⟨φ, w, hw, hφ, hin, hout⟩ := F₁.reverse.exists_diffeomorph_apply_ne
  refine ⟨iOut ∘ φ.symm, fun hi => hw ?_, G, a₁, a₂, c, hG, ?_, rfl, rfl⟩
  · have h1 := hC.injective_right (congrFun hi (φ w))
    exact h1.symm.trans (φ.symm_apply_apply w)
  · exact hC.of_equiv_source (Diffeomorph.refl _ _ _) (fun x => G.orientation.preservesAt_id x)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ φ hφ ⟨1, one_pos, hin⟩
      ⟨1, one_pos, fun p _ => hout p⟩

end CSig

end BordismB

end
