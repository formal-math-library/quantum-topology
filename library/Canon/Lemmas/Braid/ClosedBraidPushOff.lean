/-
Meridians and push-offs of all components of a closed braid in one presentation of its group.
-/
import Canon.Lemmas.Braid.ClosedBraidTubeMeridian
import Canon.Lemmas.Braid.StrandReturn

/-!
# Meridians and push-offs of a closed braid link

In one presentation of the group of a closed braid by the Artin relators, the inverses of the
generators are the meridians and, at every slot, a small circle and a push-off of the component
are the generator and the inverse of a conjugator of the generator to its image under the power
of the automorphism that brings the slot back.

## Main results

* `Braid.IsClosedBraidFrom.exists_mulEquiv_presentedGroup_pushOff`.
-/

open scoped Manifold
open Metric unitInterval

namespace Braid

open Straighten FundamentalGroup ClosedBraid

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **Meridians and push-offs of a closed braid link in the Artin presentation.**  For a closed
braid of a non-empty word there are a tube, a base point and a presentation of the group by the
Artin relators with: the meridian classes of the tube go to the inverses of the generators of
their cycles, and, for every slot and every open set around its component, a loop bounding in
this set and one following the component in it go, along one path, to the generator and to the
inverse of a conjugator. -/
theorem IsClosedBraidFrom.exists_mulEquiv_presentedGroup_pushOff {f : Fin m → Fin n}
    (hw : w ≠ []) (hL : IsClosedBraidFrom w f L) :
    ∃ (T : Knot.Tube L) (y : L.complement)
      (e : PresentedGroup (Set.range (artinRelator w)) ≃* FundamentalGroup L.complement y),
      T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ (c : Fin m) (k : Fin n), (strandPerm w).SameCycle (f c) k →
        ∃ γ : Path (T.basePoint c) y,
          fundamentalGroupMulEquivOfPath γ (T.meridianClass c) = (e (PresentedGroup.of k))⁻¹) ∧
      ∀ (c : Fin m) (k : Fin n), (strandPerm w).SameCycle (f c) k →
        ∀ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U → Set.range (L c) ⊆ U →
        ∃ (z : L.complement) (δ : Path z y) (M Λ : Path z z) (b : FreeGroup (Fin n)),
          (∃ Hμ : C(I × I, U), (∀ r, Hμ (r, 0) = Hμ (r, 1)) ∧
            (∀ s, (Hμ (0, s) : EuclideanSpace ℝ (Fin 3)) = M s) ∧ ∀ s, Hμ (1, s) = Hμ (1, 0)) ∧
          (∃ (Hℓ : C(I × I, U)) (θ : C(I, ℝ)), θ 1 = θ 0 + 2 * Real.pi ∧
            (∀ r, Hℓ (r, 0) = Hℓ (r, 1)) ∧
            (∀ s, (Hℓ (0, s) : EuclideanSpace ℝ (Fin 3)) = L c (θ s)) ∧
            ∀ s, (Hℓ (1, s) : EuclideanSpace ℝ (Fin 3)) = Λ s) ∧
          fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk M)) =
            e (PresentedGroup.of k) ∧
          (artinWordEquiv w)^[Function.minimalPeriod (strandPerm w) k] (FreeGroup.of k) =
            b * FreeGroup.of k * b⁻¹ ∧
          fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk Λ)) =
            (e (PresentedGroup.mk _ b))⁻¹ := by
  obtain ⟨ζ, ψ, Ψ, e, hζ, hM, hH, hC, hS, hψΨ, hψa, he⟩ :=
    (show IsClosedBraid w L from ⟨f, hL⟩).exists_mulEquiv_presentedGroup_slice hw
  obtain ⟨T, hT, hmer⟩ := hL.exists_tube_meridianClass hw
    (exists_path_slotCircle_of_slice hζ hM hH hC hS hψΨ he)
  refine ⟨T, _, e, hT, hmer, fun c k hk U hU hLU => ?_⟩
  exact hL.exists_loops_of_slice hw c hU hLU hk (minimalPeriod_pos (strandPerm w) k)
    (minimalPeriod_eq_of_sameCycle hk)
    (fun z hz => iterate_wordMap_natCast_add w (Function.iterate_minimalPeriod ..) hz)
    hζ hM hH hC hS hψΨ hψa he

end Braid
