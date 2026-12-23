/-
Round circles with vertical fields, and the orientation of the pair's placements.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairPlacement
import Canon.Lemmas.FloerApplications.HaydenSundberg.RoundTubes
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetOrientation
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Knot.StandardCurves

/-!
# Round framed links

Separate horizontal round circles with the vertical field form a framed link whose components
have linking integral zero with their push-offs.  The change from one placement of the pair's sheet
to the other preserves orientation.

## Main results

* `FarFloer.HaydenSundberg.exists_roundFraming`.
* `FarFloer.HaydenSundberg.det_fderiv_pairPlacement_comp_pos`.
-/

open Set Real Knot
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- From the first placement of the pair's sheet to the second the Jacobian is positive. -/
theorem det_fderiv_pairPlacement_comp_pos {s s' : Fin 2} {y : E3}
    (hy : y ∈ pairPlacement s '' pairSheet.modelRegion) :
    0 < (fderiv ℝ (pairPlacement s' ∘ pairPlacementInv s) y).det :=
  (pairMoves s).det_fderiv_placement_comp_pos (pairMoves s') pairSheet_isGood
    (fun _ => pairPlacement_of_mem_outerSet) (fun _ _ => pairPlacement_of_mem_boreSet)
    (fun _ => pairPlacement_of_mem_outerSet) (fun _ _ => pairPlacement_of_mem_boreSet)
    (isSheetPlacement_pairPlacement s).map
    (fun x hx => ((isSheetPlacement_pairPlacement s').map x hx).2) hy
    ((isSheetPlacement_pairPlacement s).map' y hy).2.2

variable {n : ℕ}

/-- **Round circles with vertical fields**: separate circles `(C i, R i)` are the components of a
framed link with the vertical field, each of linking integral zero with its push-offs. -/
theorem exists_roundFraming {C : Fin n → E3} {R : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    (hdisj : ∀ i j p, torusQ (C i) (R i) p = 0 → torusQ (C j) (R j) p = 0 → i = j) :
    ∃ M : FramedLink E3 n, (∀ i t, M.toFun i t = C i + R i • xyCircle 0 t) ∧
      (∀ i, range (M.toFun i) = {p | torusQ (C i) (R i) p = 0}) ∧
      (∀ i t, M.framing i t = !₂[0, 0, 1]) ∧
      ∀ i ε, 0 < ε → linkingIntegral (M.toFun i) (M.pushoff i ε) = 0 := by
  set γ : Fin n → ℝ → E3 := fun i t => C i + R i • xyCircle 0 t with hγ
  have hq : ∀ i t, torusQ (C i) (R i) (γ i t) = 0 := fun i t => by
    simp [hγ, torusQ, shadowSq, mul_pow, ← mul_add, xyCircle_apply_zero, xyCircle_apply_one,
      xyCircle_apply_two]
  have hd : ∀ i t, HasDerivAt (γ i) (R i • deriv (xyCircle 0) t) t := fun i t =>
    (((hasDerivAt_xyCircle 0 t).differentiableAt.hasDerivAt).const_smul (R i)).const_add (C i)
  have hne : ∀ i t, deriv (γ i) t ≠ 0 := fun i t => by
    rw [(hd i t).deriv]
    exact smul_ne_zero (hR i).ne' (deriv_xyCircle_ne_zero 0 t)
  have h2 : ∀ i t, deriv (γ i) t 2 = 0 := fun i t => by
    rw [(hd i t).deriv, (hasDerivAt_xyCircle 0 t).deriv]
    simp
  let M := FramedLink.ofContDiff γ (fun _ _ => !₂[0, 0, 1])
    (fun i => contDiff_const.add ((contDiff_xyCircle 0).const_smul (R i)))
    (fun i t => by simp only [hγ, periodic_xyCircle 0 t]) hne
    (fun i j s t h => by
      obtain rfl := hdisj i j (γ i s) (hq i s) (h ▸ hq j t)
      exact ⟨rfl, xyCircle_injective (smul_right_injective _ (hR i).ne' (add_left_cancel h))⟩)
    (fun _ => contDiff_const) (fun _ _ => rfl)
    (fun i t c h => by
      have := congrArg (fun x : E3 => x 2) h
      simp [h2 i t] at this)
  have hper : ∀ i, Function.Periodic (γ i) (2 * π) := fun i t => by
    simp only [hγ, periodic_xyCircle 0 t]
  have hs : ∀ i, ContDiff ℝ 2 (γ i) := fun i =>
    contDiff_const.add (((contDiff_xyCircle 0).of_le ENat.LEInfty.out).const_smul (R i))
  refine ⟨M, fun i t => rfl, fun i => Subset.antisymm (range_subset_iff.2 (hq i)) fun p hp => ?_,
    fun i t => rfl, fun i ε hε => ?_⟩
  · change torusQ (C i) (R i) p = 0 at hp
    rw [torusQ, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
      sq_eq_zero_iff, div_eq_zero_iff, or_iff_left (by linarith [hR i]), sub_eq_zero,
      sub_eq_zero, shadowSq] at hp
    have he : ((p 0 - C i 0) / R i) ^ 2 + ((p 1 - C i 1) / R i) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hp.1, div_self (pow_ne_zero 2 (hR i).ne')]
    obtain ⟨t, hc, hs'⟩ := exists_cos_eq_sin_eq he
    refine ⟨t, PiLp.ext fun k => ?_⟩
    show (C i + R i • xyCircle 0 t) k = p k
    fin_cases k <;>
      simp [xyCircle_apply_zero, xyCircle_apply_one, xyCircle_apply_two, hc, hs',
        mul_div_cancel₀ _ (hR i).ne', hp.2]
  · have hpush : M.pushoff i ε = fun t => γ i t + ε • !₂[(0 : ℝ), 0, 1] := rfl
    rw [hpush]
    refine linkingIntegral_eq_zero_of_apply_two_lt (hs i) ((hs i).add contDiff_const)
      (hper i) (fun t => by simp only [hper i t]) (a := C i 2 + ε / 2) (fun s => ?_) fun t => ?_
    · show γ i s 2 < _
      simp [hγ, xyCircle_apply_two]
      linarith
    · show _ < (γ i t + ε • !₂[(0 : ℝ), 0, 1]) 2
      simp [hγ, xyCircle_apply_two]
      linarith

end FarFloer.HaydenSundberg

end
