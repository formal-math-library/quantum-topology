/-
Which placed points and carried points lie in the slices of the sheet tower.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.DeepFunctions
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SheetTower

/-!
# Points in the slices of the sheet tower

A placed point of the slab of the model is a direction of both functions below `2`, a point of the
tubes one of the columns of the middle, and a point carried from a ball of the radius `3/2` times
that of its circle one of the inner slab.

## Main results

* `FarFloer.HaydenSundberg.transport_lt_two`.
* `FarFloer.HaydenSundberg.IsDeep.lt_of_tube`.
* `FarFloer.HaydenSundberg.deepBall_lt_two`.
-/

open Set Knot
open scoped ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four-dimensional Euclidean space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {S : SheetData} (H : S.IsGood) {ι ι' : E3 → E3} (P : IsSheetPlacement S ι ι')
  {b : E3 → ℝ}

include H P in
/-- **A placed point of the slab** is below `2` in both transported functions of the slab. -/
theorem transport_lt_two {p : E3} (hp : S.slabFun p < 2) :
    transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι') (sphereFun (1/2) S.slabG)
        (stereoInv (ι p) : E4) < 2 ∧
      transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι')
        (sphereFun (3/2) (S.middleFun ι b)) (stereoInv (ι p) : E4) < 2 := by
  have hR := H.mem_modelRegion_of_slabFun_lt (show S.slabFun p < 7/2 by linarith)
  have hv := norm_coe_stereoInv (ι p)
  have hmem := (mem_dirSet_iff hv).2
    (Or.inr ⟨ι p, mem_image_of_mem ι hR, rfl⟩ : (stereoInv (ι p) : E4) 3 = 1 ∨ _)
  have key : ∀ (c : ℝ) (G : E3 → ℝ), G p < 2 →
      transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι') (sphereFun c G)
        (stereoInv (ι p) : E4) < 2 := fun c G hG => by
    rw [IsDirDiffeo.transport_apply hv hmem, sphereMap_stereoInv, sphereFun_stereoInv,
      (P.map p hR).1, capThree_of_le (by norm_num) (by linarith)]
    exact hG
  exact ⟨key _ _ (nested_lt_two_iff.2 hp), key _ _ (nested_lt_two_iff.2 hp)⟩

include H P in
/-- **A point of the tubes** is below `1` in both functions of the middle column and below `2` in
that of the outer slab. -/
theorem IsDeep.lt_of_tube (D : IsDeep S ι b) {e h : E4 → ℝ} {U U' V V' : Set E4}
    {χ χ' ψ ψ' : E4 → E4}
    (T : IsTowerTransport (1/20) e
      (transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι')
        (sphereFun (3/2) (S.middleFun ι b)))
      (transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι') (sphereFun (1/2) S.slabG))
      h U U' V V' χ χ' ψ ψ') {y : E3} (hy : b y < 1) :
    e (stereoInv y : E4) < 1 ∧
      transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι')
        (sphereFun (3/2) (S.middleFun ι b)) (stereoInv y : E4) < 1 ∧
      transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι') (sphereFun (1/2) S.slabG)
        (stereoInv y : E4) < 2 := by
  have hv := norm_coe_stereoInv y
  obtain ⟨hk, -⟩ := D.transport_middle H P hv
    (Or.inr (by rw [sphereFun_stereoInv]; linarith))
  rw [sphereFun_stereoInv] at hk
  obtain ⟨he, -⟩ := T.low _ hv (Or.inr (by linarith))
  obtain ⟨p, hp, rfl⟩ := D.deep y (by linarith)
  exact ⟨by linarith, by linarith, (transport_lt_two H P (b := b) (by linarith)).1⟩

variable {n : ℕ} {C : Fin n → E3} {R : Fin n → ℝ}

/-- **A point carried from a ball** of radius `3/2` times that of its circle is in the inner
slab. -/
theorem deepBall_lt_two (hR : ∀ i, 0 < R i)
    (hsep : ∀ i j, i ≠ j → 2 * R i + 2 * R j ≤ dist (C i) (C j)) {r : ℝ} {e : E3 → ℝ}
    {X X' : E3 → E3} (hl : ∀ x, X' (X x) = x)
    (he : e = nested (ballFun C R) (roundTube C R r) ∘ X') {i : Fin n} {q : E3}
    (hq : q ∈ Metric.closedBall (C i) (3/2 * R i)) :
    sphereFun 3 e (stereoInv (X q) : E4) < 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hq
  have h : ‖q - C i‖ ^ 2 ≤ 9/4 * R i ^ 2 := by nlinarith [norm_nonneg (q - C i)]
  rw [sphereFun_stereoInv, he, Function.comp_apply, hl, nested_lt_two_iff,
    ballFun_eq hR hsep (by nlinarith [hR i]), hump_eq_one (by nlinarith [hR i]) h]
  norm_num

end FarFloer.HaydenSundberg

end
