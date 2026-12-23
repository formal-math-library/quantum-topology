/-
Zigzags are straight.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Interchange
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.ZigzagPieces

/-!
# The zigzag relations

The stack of a birth and a death of neighbouring pairs is regularly homotopic to the straight
picture: first its special curve is made to fall through its times, then it is straightened.
Upside down this is the other zigzag.

## Main results

* `FoamCat.KirbyColour.deathMap_comp_birthMap_succ`: a birth and then the death right of it.
* `FoamCat.KirbyColour.deathMap_succ_comp_birthMap`: the other zigzag.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m m' : Fin n → ℕ} {i : Fin n} {a : ℕ}

/-- A path with the levels of a plane path and equal ends is a plane path if it is immersed. -/
theorem IsPlanarPath.congr_place {κ : Type} {comp : κ → Fin n} {d : ℝ}
    {c c' : κ → ℝ → ℝ × ℝ} (h : IsPlanarPath d m m' comp c)
    (hs : ∀ α, ContDiff ℝ ∞ (c' α)) (hl : ∀ α u, (c' α u).1 = (c α u).1)
    (he : ∀ α, ∀ u : ℝ, u = 0 ∨ u = 1 → c' α u = c α u)
    (hne : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, deriv (c' α) u ≠ 0) : IsPlanarPath d m m' comp c' := by
  have hd : ∀ α u, (deriv (c' α) u).1 = (deriv (c α) u).1 := fun α u => by
    have h1 : HasDerivAt (fun v => (c' α v).1) (deriv (c' α) u).1 u :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := c' α u)).comp_hasDerivAt u
        ((hs α).differentiable (by simp) u).hasDerivAt
    have h2 : HasDerivAt (fun v => (c α v).1) (deriv (c α) u).1 u :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := c α u)).comp_hasDerivAt u
        ((h.contDiff α).differentiable (by simp) u).hasDerivAt
    rw [← h1.deriv, ← h2.deriv]
    simp only [hl]
  refine ⟨hs, fun α u hu => hl α u ▸ h.mem_Icc α u hu, fun α u hu => hl α u ▸ h.mem_Ioo α u hu,
    hne, fun α u hu => ?_, fun b => ?_, fun b => ?_⟩
  · rw [he α u hu, hd]
    exact h.exists_end α u hu
  · obtain ⟨α, u, hu, hb, e⟩ := h.exists_inner b
    exact ⟨α, u, hu, hb, (he α u hu).trans e⟩
  · obtain ⟨α, u, hu, hb, e⟩ := h.exists_outer b
    exact ⟨α, u, hu, hb, (he α u hu).trans e⟩

open Classical in
/-- The curves of a zigzag, the special one with the place `y` at the time. -/
def zigCurve (ha : a + 1 ≤ m i) (G Y : ℝ → ℝ) (f : Parallel m → ℝ → ℝ) (x : Parallel m) :
    ℝ → ℝ × ℝ :=
  if x = zigParallel ha then fun u => (G (6 * orient a u), Y (6 * orient a u))
  else graphCurve 2 x.2 (f x)

/-- The change of parameter of the special curve to the times `zigTime`. -/
def zigParam (a : ℕ) (u : ℝ) : ℝ := orient a (zigTime (2 * orient a u) / 6)

theorem isParameterChange_zigParam (a : ℕ) : IsParameterChange (zigParam a) := by
  have hd : ∀ u, HasDerivAt (zigParam a)
      (parallelSign a * (deriv zigTime (2 * orient a u) * (2 * parallelSign a) / 6)) u := fun u =>
    (hasDerivAt_orient a _).comp u
      (((contDiff_zigTime.differentiable (by simp) _).hasDerivAt.comp u
        ((hasDerivAt_orient a u).const_mul 2)).div_const 6)
  have hs : parallelSign a * parallelSign a = 1 := parallelSign_mul_self _
  have hend : ∀ u : ℝ, u = 0 ∨ u = 1 → zigParam a u = u := fun u hu => by
    rcases orient_end a hu with e | e
    · rw [zigParam, e, zigTime_of_le (by norm_num), eq_orient_of_orient_eq e]; norm_num
    · rw [zigParam, e, zigTime_of_ge (by norm_num), eq_orient_of_orient_eq e]; norm_num
  refine ⟨(contDiff_orient a).comp ((contDiff_zigTime.comp
    (contDiff_const.mul (contDiff_orient a))).div_const 6), fun u => ?_, hend 0 (.inl rfl),
    hend 1 (.inr rfl)⟩
  rw [(hd u).deriv]
  calc (0 : ℝ) < deriv zigTime (2 * orient a u) / 3 := div_pos (deriv_zigTime_pos _) (by norm_num)
    _ = _ := by linear_combination (-(deriv zigTime (2 * orient a u)) / 3) * hs

open Classical in
/-- The changes of parameters of a zigzag. -/
def zigParams (ha : a + 1 ≤ m i) (x : Parallel m) : ℝ → ℝ :=
  if x = zigParallel ha then zigParam a else fun u => u

theorem isParameterChange_zigParams (ha : a + 1 ≤ m i) (x : Parallel m) :
    IsParameterChange (zigParams ha x) := by
  unfold zigParams
  split_ifs
  exacts [isParameterChange_zigParam a, isParameterChange_id]

namespace IsLayer

variable {p p' : Parallel m → ℝ → ℝ} {l y l' y' : ℝ → ℝ} (ha : a + 1 ≤ m i)
  (h : IsLayer m i a p l y) (h' : IsLayer m i (a + 1) p' l' y')

include h h'

open Classical in
/-- **A zigzag stacks.** -/
theorem isStacked_zigzag :
    IsStacked 1 1 (Sigma.fst (β := fun k => Fin (m k))) (layerComp i) (layerComp i)
      (zigCurve ha (zigLevel l l')
        (zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y')
        fun x => gluePath (newNumber i a x) (p x) (revPath (p' x)))
      (layerCurve a p l y) (fun α => flipCurve 1 (layerCurve (a + 1) p' l' y' α))
      (fun β => β.getD (zigParallel ha))
      (fun β => β.elim (orientMap (a + 1) a (5 / 6) (-(1 / 3))) fun x =>
        orientMap x.2 x.2 0 (if x = zigParallel ha then 1 / 6 else 1 / 2))
      (fun γ => γ.getD (zigParallel ha))
      (fun γ => γ.elim (orientMap a a (1 / 6) (1 / 3)) fun x =>
        orientMap x.2 x.2 (if x = zigParallel ha then 5 / 6 else 1 / 2)
          (if x = zigParallel ha then 1 / 6 else 1 / 2)) := by
  have hsame : ∀ j : ℕ, ∀ r : ℝ, 0 < r → 0 < parallelSign j * (r * parallelSign j) :=
    fun j r hr => by
      rw [mul_left_comm, parallelSign_mul_self, mul_one]; exact hr
  have hnone : ∀ v : ℝ, 0 < deriv (orientMap (a + 1) a (5 / 6) (-(1 / 3))) v := fun v =>
    deriv_orientMap_pos (by
      rw [parallelSign_succ, show parallelSign a * (-(1 / 3) * -parallelSign a) =
        1 / 3 * (parallelSign a * parallelSign a) by ring, parallelSign_mul_self]
      norm_num) v
  have hq : ∀ x : Parallel m, x ≠ (zigParallel ha) → ∀ v ≤ (1 / 16 : ℝ),
      revPath (p' x) v = copyRadius (newNumber i a x) := fun x hx v hv => by
    rw [revPath, h'.path_late x _ (by linarith), newNumber_succ ha hx]
  have hflip : ∀ (x : Parallel m) (v : ℝ), flipCurve 1 (layerCurve (a + 1) p' l' y' (some x)) v =
      (orient x.2 v, p' x (1 - orient x.2 v)) := fun x v => flipCurve_layerCurve_some ..
  have hdeath : ∀ v : ℝ, arcParam (a + 1) (1 - v) = 1 - 2 * orient a v := fun v => by
    rw [arcParam, show a + 1 + 1 = a + 2 from rfl,
      orient_congr (show parallelSign (a + 2) = parallelSign a by simp [parallelSign, pow_add]),
      orient_one_sub]
    ring
  refine ⟨fun x => ?_, fun β => ?_, fun γ => ?_, fun β => ?_, fun γ => ?_, fun β v => ?_,
    fun γ v => ?_, fun β v hv => ?_, fun γ v hv => ?_, fun β v hv => ?_, fun γ v hv => ?_,
    fun α u hu => ?_, fun β v hv e => ?_, fun γ v hv e => ?_, fun β v hv e => ?_,
    fun γ v hv e => ?_, fun β γ v w hv hw hc e e' e'' => ?_⟩
  · unfold zigCurve
    split_ifs with hx
    · exact ((h.contDiff_zigLevel h').comp (contDiff_const.mul (contDiff_orient a))).prodMk
        ((h.contDiff_zigPlace h').comp (contDiff_const.mul (contDiff_orient a)))
    · exact contDiff_graphCurve (contDiff_gluePath (h.contDiff_path x)
        (contDiff_revPath (h'.contDiff_path x)))
  · rcases β with _ | x <;> rfl
  · rcases γ with _ | x <;> rfl
  · rcases β with _ | x <;> exact fun v => (hasDerivAt_orientMap ..).differentiableAt
  · rcases γ with _ | x <;> exact fun v => (hasDerivAt_orientMap ..).differentiableAt
  · rcases β with _ | x
    · exact hnone v
    · exact deriv_orientMap_pos (hsame _ _ (by split_ifs <;> norm_num)) v
  · rcases γ with _ | x
    · exact deriv_orientMap_pos (hsame _ _ (by norm_num)) v
    · exact deriv_orientMap_pos (hsame _ _ (by split_ifs <;> norm_num)) v
  · rcases β with _ | x
    · exact orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv
    · exact orientMap_mem ⟨by norm_num, by norm_num⟩
        ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩ hv
  · rcases γ with _ | x
    · exact orientMap_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hv
    · exact orientMap_mem ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩
        ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩ hv
  · rcases β with _ | x
    · simp only [Option.getD_none, Option.elim, zigCurve, if_true, layerCurve]
      simp only [orient_orientMap]
      obtain ⟨h0, h1⟩ := orient_mem (a + 1) hv
      rw [show 6 * (5 / 6 + -(1 / 3) * orient (a + 1) v) = 4 - arcParam a v by
        rw [arcParam]; ring]
      have hw := abs_le.1 (abs_arcParam_le a hv)
      rw [h'.zigLevel_late (by linarith [hw.2]), h.zigPlace_birth h' (by linarith [hw.2])
        (by linarith [hw.1]), sub_sub_cancel]
    · by_cases hx : x = zigParallel ha
      · subst hx
        simp only [Option.getD_some, Option.elim, zigCurve, if_true, layerCurve]
        obtain ⟨h0, h1⟩ := orient_mem (zigParallel ha).2 hv
        rw [show ((zigParallel ha).2 : ℕ) = a from rfl] at h0 h1 ⊢
        simp only [orient_orientMap]
        rw [show 6 * ((0 : ℝ) + 1 / 6 * orient a v) = orient a v by ring,
          h.zigLevel_bottom h' (by linarith), h.zigPlace_rest h' (by linarith)]
      · simp only [Option.getD_some, Option.elim, zigCurve, if_neg hx, graphCurve, layerCurve,
          orient_orientMap]
        rw [show 2 * ((0 : ℝ) + 1 / 2 * orient x.2 v) = orient x.2 v by ring,
          gluePath_of_le (hq x hx) (by linarith [(orient_mem x.2 hv).2])]
  · rcases γ with _ | x
    · simp only [Option.getD_none, Option.elim, zigCurve, if_true, flipCurve, layerCurve,
        hdeath]
      simp only [orient_orientMap]
      obtain ⟨h0, h1⟩ := orient_mem a hv
      rw [show 6 * (1 / 6 + 1 / 3 * orient a v) = 1 + 2 * orient a v by ring,
        h.zigLevel_early (by linarith), h.zigPlace_death h' (by linarith) (by linarith),
        show 2 - (1 + 2 * orient a v) = 1 - 2 * orient a v by ring]
      exact Prod.ext (by simp only; ring) rfl
    · rw [hflip]
      by_cases hx : x = zigParallel ha
      · subst hx
        simp only [Option.getD_some, Option.elim, zigCurve, if_true]
        obtain ⟨h0, h1⟩ := orient_mem (zigParallel ha).2 hv
        rw [show ((zigParallel ha).2 : ℕ) = a from rfl] at h0 h1 ⊢
        simp only [orient_orientMap]
        rw [show 6 * ((5 / 6 : ℝ) + 1 / 6 * orient a v) = 5 + orient a v by ring,
          h.zigLevel_top h' (by linarith), h.zigPlace_again h' (by linarith), revPath,
          add_sub_cancel_left]
        exact Prod.ext (by simp only; ring) rfl
      · simp only [Option.getD_some, Option.elim, zigCurve, if_neg hx, graphCurve,
          orient_orientMap]
        rw [show 2 * ((1 / 2 : ℝ) + 1 / 2 * orient x.2 v) = 1 + orient x.2 v by ring,
          gluePath_of_ge (fun v hv => h.path_late x v hv)
            (by linarith [(orient_mem x.2 hv).1]), add_sub_cancel_left, revPath]
  · by_cases hx : α = (zigParallel ha)
    · subst hx
      obtain ⟨h0, h1⟩ := orient_mem a hu
      rcases lt_or_ge (orient a u) (1 / 6) with ho | ho
      · refine .inl ⟨some (zigParallel ha), orient a (6 * orient a u),
          orient_mem _ ⟨by linarith, by linarith⟩, rfl, ?_⟩
        simp only [Option.elim, if_true, orientMap, show ((zigParallel ha).2 : ℕ) = a from rfl,
          orient_orient]
        rw [show (0 : ℝ) + 1 / 6 * (6 * orient a u) = orient a u by ring, orient_orient]
      rcases lt_or_ge (orient a u) (1 / 2) with ho' | ho'
      · refine .inr ⟨none, orient a (3 * orient a u - 1 / 2),
          orient_mem _ ⟨by linarith, by linarith⟩, rfl, ?_⟩
        simp only [Option.elim, orientMap, orient_orient]
        rw [show (1 / 6 : ℝ) + 1 / 3 * (3 * orient a u - 1 / 2) = orient a u by ring, orient_orient]
      rcases lt_or_ge (orient a u) (5 / 6) with ho'' | ho''
      · refine .inl ⟨none, orient (a + 1) (5 / 2 - 3 * orient a u),
          orient_mem _ ⟨by linarith, by linarith⟩, rfl, ?_⟩
        simp only [Option.elim, orientMap, orient_orient]
        rw [show (5 / 6 : ℝ) + -(1 / 3) * (5 / 2 - 3 * orient a u) = orient a u by ring,
          orient_orient]
      · refine .inr ⟨some (zigParallel ha), orient a (6 * orient a u - 5),
          orient_mem _ ⟨by linarith, by linarith⟩, rfl, ?_⟩
        simp only [Option.elim, if_true, orientMap, show ((zigParallel ha).2 : ℕ) = a from rfl,
          orient_orient]
        rw [show (5 / 6 : ℝ) + 1 / 6 * (6 * orient a u - 5) = orient a u by ring, orient_orient]
    · obtain ⟨h0, h1⟩ := orient_mem α.2 hu
      rcases le_or_gt (orient α.2 u) (1 / 2) with ho | ho
      · refine .inl ⟨some α, orient α.2 (2 * orient α.2 u),
          orient_mem _ ⟨by linarith, by linarith⟩, rfl, ?_⟩
        simp only [Option.elim, if_neg hx, orientMap, orient_orient]
        rw [show (0 : ℝ) + 1 / 2 * (2 * orient α.2 u) = orient α.2 u by ring, orient_orient]
      · refine .inr ⟨some α, orient α.2 (2 * orient α.2 u - 1),
          orient_mem _ ⟨by linarith, by linarith⟩, rfl, ?_⟩
        simp only [Option.elim, if_neg hx, orientMap, orient_orient]
        rw [show (1 / 2 : ℝ) + 1 / 2 * (2 * orient α.2 u - 1) = orient α.2 u by ring,
          orient_orient]
  · rcases β with _ | x
    · simp only [layerCurve] at e
      linarith [h.level_pos (arcParam a v)]
    · simp only [layerCurve] at e
      simp only [Option.elim, orientMap, e, mul_zero, add_zero]
      exact (eq_orient_of_orient_eq e).symm
  · rcases γ with _ | x
    · simp only [flipCurve, layerCurve] at e
      linarith [h'.level_pos (arcParam (a + 1) (1 - v))]
    · rw [hflip] at e
      simp only at e
      simp only [Option.elim, orientMap, e]
      have he : (if x = (zigParallel ha) then (5 / 6 : ℝ) else 1 / 2) +
          (if x = (zigParallel ha) then (1 / 6 : ℝ) else 1 / 2) * 1 = 1 := by split_ifs <;> norm_num
      rw [he]
      exact (eq_orient_of_orient_eq e).symm
  · rcases β with _ | x
    · simp only [Option.elim, orientMap]
      obtain ⟨h0, h1⟩ := orient_mem (a + 1) (show v ∈ Icc (0 : ℝ) 1 by
        rcases hv with rfl | rfl <;> simp)
      exact orient_mem_Ioo _ ⟨by linarith, by linarith⟩
    · simp only [layerCurve] at e
      simp only [Option.elim, orientMap, e]
      exact orient_mem_Ioo _ ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩
  · rcases γ with _ | x
    · simp only [Option.elim, orientMap]
      obtain ⟨h0, h1⟩ := orient_mem a (show v ∈ Icc (0 : ℝ) 1 by rcases hv with rfl | rfl <;> simp)
      exact orient_mem_Ioo _ ⟨by linarith, by linarith⟩
    · rw [hflip] at e
      simp only at e
      simp only [Option.elim, orientMap, e]
      exact orient_mem_Ioo _ ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩
  · have hn : newNumber i a (zigParallel ha) = a + 2 := (newNumber_zigParallel ha).1
    have hn' : newNumber i (a + 1) (zigParallel ha) = a := (newNumber_zigParallel ha).2
    have hend : ∀ {j : ℕ} {z : ℝ → ℝ} {u : ℝ}, (∀ w ≤ -(15 / 16 : ℝ), z w = copyRadius j) →
        (∀ w ≥ (15 / 16 : ℝ), z w = copyRadius (j + 1)) → (u = 0 ∨ u = 1) →
        ∃ t : Bool, orient (j + 1) u = (if t then 1 else 0) ∧
          z (arcParam j u) = copyRadius (if t then j + 1 else j) := by
      intro j z u hl hr hu
      rcases arcParam_end j hu with hb | hb
      · exact ⟨false, by rw [arcParam] at hb; simp only [Bool.false_eq_true, if_false]; linarith,
          by rw [hb]; exact hl _ (by norm_num)⟩
      · exact ⟨true, by rw [arcParam] at hb; simp only [if_true]; linarith,
          by rw [hb]; exact hr _ (by norm_num)⟩
    have hw' : 1 - w = 0 ∨ 1 - w = 1 := by rcases hw with rfl | rfl <;> simp
    rcases β with _ | x <;> rcases γ with _ | x'
    · obtain ⟨t, ho, hy⟩ := hend h.place_left h.place_right hv
      obtain ⟨t', ho', hy'⟩ := hend h'.place_left h'.place_right hw'
      simp only [flipCurve, layerCurve, hy, hy'] at e''
      have hnum := Lasagna.Strand.copyRadius_injective e''
      have ho2 : orient (a + 1 + 1) (1 - w) = 1 - orient a w := by
        rw [show a + 1 + 1 = a + 2 from rfl, orient_congr
          (show parallelSign (a + 2) = parallelSign a by simp [parallelSign, pow_add]),
          orient_one_sub]
      rw [ho2] at ho'
      cases t <;> cases t' <;>
        simp only [if_true, if_false, Bool.false_eq_true] at hnum ho ho' <;> try omega
      simp only [Option.getD_none, Option.elim, orientMap, ho,
        show orient a w = 1 by linarith, true_and]
      norm_num
    · obtain ⟨t, ho, hy⟩ := hend h.place_left h.place_right hv
      rw [hflip] at e' e''
      simp only at e'
      simp only [layerCurve, hy] at e''
      rw [e', sub_zero, h'.path_late x' 1 (by norm_num)] at e''
      have hnum := Lasagna.Strand.copyRadius_injective e''
      have hx' : x'.1 = i := hc.symm
      cases t
      · simp only [Bool.false_eq_true, if_false] at hnum ho
        obtain rfl : x' = (zigParallel ha) := injective_newParallel (parallel_ext
          (a := newParallel i (a + 1) x') (b := newParallel i (a + 1) (zigParallel ha)) hx'
          (hnum.symm.trans hn'.symm))
        simp only [Option.getD_none, Option.getD_some, Option.elim, orientMap, ho, e', if_true,
          true_and]
        norm_num
        rfl
      · simp only [if_true] at hnum
        rcases newNumber_ne (a + 1) hx' with hne | hne <;> omega
    · obtain ⟨t', ho', hy'⟩ := hend h'.place_left h'.place_right hw'
      simp only [layerCurve] at e e''
      simp only [flipCurve, layerCurve, hy'] at e''
      rw [e, h.path_late x 1 (by norm_num)] at e''
      have hnum := Lasagna.Strand.copyRadius_injective e''
      have hx' : x.1 = i := hc
      have ho2 : orient (a + 1 + 1) (1 - w) = 1 - orient a w := by
        rw [show a + 1 + 1 = a + 2 from rfl, orient_congr
          (show parallelSign (a + 2) = parallelSign a by simp [parallelSign, pow_add]),
          orient_one_sub]
      rw [ho2] at ho'
      cases t'
      · simp only [Bool.false_eq_true, if_false] at hnum
        rcases newNumber_ne a hx' with hne | hne <;> omega
      · simp only [if_true] at hnum ho'
        obtain rfl : x = (zigParallel ha) := injective_newParallel (parallel_ext
          (a := newParallel i a x) (b := newParallel i a (zigParallel ha)) hx'
          (hnum.trans hn.symm))
        simp only [Option.getD_none, Option.getD_some, Option.elim, orientMap, e,
          show orient a w = 0 by linarith, if_true, true_and]
        norm_num
        rfl
    · rw [hflip] at e' e''
      simp only at e'
      simp only [layerCurve] at e e''
      rw [e, e', sub_zero, h.path_late x 1 (by norm_num),
        h'.path_late x' 1 (by norm_num)] at e''
      have hnum := Lasagna.Strand.copyRadius_injective e''
      have hcc : x.1 = x'.1 := hc
      by_cases hx' : x' = (zigParallel ha)
      · subst hx'
        rw [hn'] at hnum
        rcases newNumber_ne (i := i) a (a := x) hcc with hne | hne <;> omega
      rw [newNumber_succ ha hx'] at hnum
      obtain rfl : x = x' := injective_newParallel (parallel_ext
        (a := newParallel i a x) (b := newParallel i a x') hcc hnum)
      simp only [Option.getD_some, Option.elim, orientMap, e, e', if_neg hx', true_and]
      norm_num

open Classical in
/-- **A zigzag is homotopic to the straight picture.** -/
theorem zigzag_homotopic :
    PlanarHomotopic (1 + 1) m m Sigma.fst
      (fun x u => zigCurve ha (zigLevel l l')
        (zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y')
        (fun x => gluePath (newNumber i a x) (p x) (revPath (p' x))) x (zigParams ha x u))
      (straightCurve (m := m) (1 + 1)) := by
  have hsk := h.isStacked_zigzag ha h'
  have hC := ((hsk.isPlanar h.isPlanar h'.isPlanar_flip one_pos one_pos).comp_parameter
    (isParameterChange_zigParams ha)).toIsPlanarPath
  have hS := (isPlanar_straight (m := m) (d := 1 + 1) (by norm_num)).toIsPlanarPath
  set f := fun x => gluePath (newNumber i a x) (p x) (revPath (p' x))
  set C := fun x u => zigCurve ha (zigLevel l l')
    (zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y') f x (zigParams ha x u)
  set D := fun x u => zigCurve ha (zigLevel l l') (zigFall a) f x (zigParams ha x u)
  let s : ℝ → ℝ := fun u => 2 * orient a u
  have eC : ∀ (Y : ℝ → ℝ) u, zigCurve ha (zigLevel l l') Y f (zigParallel ha) (zigParams ha
      (zigParallel ha) u) =
      (zigLevel l l' (zigTime (s u)), Y (zigTime (s u))) := fun Y u => by
    simp only [zigCurve, zigParams, if_true, zigParam, orient_orient, s]
    congr 2 <;> ring
  have eO : ∀ (Y : ℝ → ℝ) x, x ≠ (zigParallel ha) → (fun u => zigCurve ha (zigLevel l l') Y f x
      (zigParams ha x u)) = graphCurve 2 x.2 (f x) := fun Y x hx => by
    simp only [zigCurve, zigParams, if_neg hx]
  have dC : ∀ (Y : ℝ → ℝ), Differentiable ℝ Y → ∀ u,
      deriv (fun u => zigCurve ha (zigLevel l l') Y f (zigParallel ha) (zigParams ha
          (zigParallel ha) u)) u =
        (deriv zigTime (s u) * (2 * parallelSign a)) •
          (deriv (zigLevel l l') (zigTime (s u)), deriv Y (zigTime (s u))) := fun Y hY u => by
    simp only [eC]
    exact ((((h.contDiff_zigLevel h').differentiable (by simp) _).hasDerivAt.prodMk
      (hY _).hasDerivAt).scomp u ((contDiff_zigTime.differentiable (by simp) _).hasDerivAt.comp u
        ((hasDerivAt_orient a u).const_mul 2))).deriv
  have hfac : ∀ u, deriv zigTime (s u) * (2 * parallelSign a) ≠ 0 := fun u =>
    mul_ne_zero (deriv_zigTime_pos _).ne' (mul_ne_zero two_ne_zero (parallelSign_ne_zero a))
  have hY : Differentiable ℝ (zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y
      y') :=
    (h.contDiff_zigPlace h').differentiable (by simp)
  have hF : Differentiable ℝ (zigFall a) := (contDiff_zigFall a).differentiable (by simp)
  have fall : ∀ t, deriv (zigLevel l l') t = 0 → deriv (zigFall a) t < 0 := fun t ht =>
    deriv_zigFall_neg (h.mem_Icc_of_deriv_zigLevel_nonpos h' ht.le)
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Icc (1 / 32 : ℝ) (1 - 1 / 32) →
      (zigTime (s u) = s u ∧ zigTime (s u) ≤ 1 / 16) ∨
        (zigTime (s u) = s u + 4 ∧ 95 / 16 ≤ zigTime (s u)) := fun u hu hu' => by
    rcases orient_outside a hu' with ho | ho
    · exact .inl ⟨zigTime_of_le (by simp only [s]; linarith), by
        rw [zigTime_of_le (by simp only [s]; linarith)]; simp only [s]; linarith⟩
    · exact .inr ⟨zigTime_of_ge (by simp only [s]; linarith), by
        rw [zigTime_of_ge (by simp only [s]; linarith)]; simp only [s]; linarith⟩
  have hrest : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Icc (1 / 32 : ℝ) (1 - 1 / 32) →
      zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y' (zigTime (s u)) =
          copyRadius a ∧
      zigFall a (zigTime (s u)) = copyRadius a ∧ zigLevel l l' (zigTime (s u)) = s u := by
    intro u hu hu'
    rcases hnear u hu hu' with ⟨he, hle⟩ | ⟨he, hge⟩
    · exact ⟨(h.zigPlace_rest h' (by linarith)).trans (h.path_early (zigParallel ha) _ hle),
        zigFall_of_le (by linarith), by rw [h.zigLevel_bottom h' (by linarith), he]⟩
    · refine ⟨(h.zigPlace_again h' (by linarith)).trans ?_, zigFall_of_ge (by linarith),
        by rw [h.zigLevel_top h' (by linarith), he]; ring⟩
      rw [revPath]
      exact h'.path_early (zigParallel ha) _ (by linarith)
  have hend : ∀ u : ℝ, u = 0 ∨ u = 1 → u ∈ Icc (0 : ℝ) 1 ∧ u ∉ Icc (1 / 32 : ℝ) (1 - 1 / 32) := by
    rintro u (rfl | rfl) <;> norm_num
  have hD : IsPlanarPath (1 + 1) m m Sigma.fst D := by
    refine hC.congr_place (fun x => ?_) (fun x u => ?_) (fun x u hu => ?_) fun x u hu => ?_
    · by_cases hx : x = zigParallel ha
      · subst hx
        simp only [D, eC]
        exact ((h.contDiff_zigLevel h').comp (contDiff_zigTime.comp
          (contDiff_const.mul (contDiff_orient a)))).prodMk ((contDiff_zigFall a).comp
            (contDiff_zigTime.comp (contDiff_const.mul (contDiff_orient a))))
      · show ContDiff ℝ ∞ (fun u => D x u)
        simp only [D]
        rw [eO _ x hx]
        exact contDiff_graphCurve (contDiff_gluePath (h.contDiff_path x)
          (contDiff_revPath (h'.contDiff_path x)))
    · by_cases hx : x = zigParallel ha
      · subst hx; simp only [D, C, eC]
      · exact congrArg Prod.fst (congrFun ((eO (zigFall a) x hx).trans (eO _ x hx).symm) u)
    · by_cases hx : x = zigParallel ha
      · subst hx
        obtain ⟨e1, e2, -⟩ := hrest u (hend u hu).1 (hend u hu).2
        simp only [D, C, eC, e1, e2]
      · exact congrFun ((eO (zigFall a) x hx).trans (eO _ x hx).symm) u
    · by_cases hx : x = zigParallel ha
      · subst hx
        simp only [D]
        rw [dC _ hF]
        intro e
        rcases smul_eq_zero.1 e with e | e
        · exact hfac u e
        · exact (fall _ (Prod.ext_iff.1 e).1).ne (Prod.ext_iff.1 e).2
      · simp only [D]
        rw [eO _ x hx, ← eO (zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y
            y') x hx]
        exact hC.deriv_ne_zero x u hu
  refine (PlanarHomotopic.linear hC hD (η := 1 / 32) (by norm_num) (fun x u hu hu' => ?_)
    fun x u hu σ hσ => ?_).trans
      (PlanarHomotopic.linear hD hS (η := 1 / 32) (by norm_num) (fun x u hu hu' => ?_)
        fun x u hu σ hσ => ?_)
  · by_cases hx : x = zigParallel ha
    · subst hx
      obtain ⟨e1, e2, -⟩ := hrest u hu hu'
      show zigCurve ha _ _ f (zigParallel ha) _ = D (zigParallel ha) u
      simp only [D, eC, e1, e2]
    · exact congrFun ((eO _ x hx).trans (eO _ x hx).symm) u
  · by_cases hx : x = zigParallel ha
    · subst hx
      show (1 - σ) • deriv (fun u => zigCurve ha _ _ f (zigParallel ha) _) u + _ ≠ 0
      simp only [D]
      rw [dC _ hY, dC _ hF, smul_comm, smul_comm σ, ← smul_add]
      intro e
      rcases smul_eq_zero.1 e with e | e
      · exact hfac u e
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at e
      rw [← add_mul, sub_add_cancel, one_mul] at e
      have h1 := h.deriv_zigPlace_neg h' (ha := ha) e.1
      have h2 := fall _ e.1
      rcases hσ.2.lt_or_eq with h3 | h3
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h3) h1,
          mul_nonpos_of_nonneg_of_nonpos hσ.1 h2.le, e.2]
      · subst h3; linarith [e.2]
    · simp only [C, D] at *
      show (1 - σ) • deriv (fun u => zigCurve ha _ _ f x _) u + σ • deriv (fun u => D x u) u ≠ 0
      simp only [D]
      rw [eO _ x hx, eO _ x hx, ← add_smul, sub_add_cancel, one_smul,
        ← eO (zigPlace a (p (zigParallel ha)) (revPath (p' (zigParallel ha))) y y') x hx]
      exact hC.deriv_ne_zero x u hu
  · by_cases hx : x = zigParallel ha
    · subst hx
      obtain ⟨-, e2, e3⟩ := hrest u hu hu'
      simp only [D, eC, e2, e3, straightCurve, s]
      exact Prod.ext (by simp only [zigParallel]; norm_num) rfl
    · refine (congrFun (eO (zigFall a) x hx) u).trans ?_
      simp only [graphCurve, straightCurve, f]
      refine Prod.ext (by simp only; norm_num) ?_
      simp only
      rcases orient_outside x.2 hu' with ho | ho
      · rw [gluePath_of_le (k := newNumber i a x) (q := revPath (p' x))
            (fun v hv => by rw [revPath, h'.path_late x _ (by linarith), newNumber_succ ha hx])
            (by linarith), h.path_early x _ (by linarith)]
      · rw [gluePath_of_ge (k := newNumber i a x) (fun v hv => h.path_late x v hv) (by linarith),
          revPath, h'.path_early x _ (by linarith)]
  · by_cases hx : x = zigParallel ha
    · subst hx
      simp only [D]
      rw [dC _ hF, deriv_straightCurve, show ((zigParallel ha).2 : ℕ) = a from rfl]
      intro e
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at e
      obtain ⟨e1, e2⟩ := e
      have hτ := deriv_zigTime_pos (s u)
      rcases hσ.2.lt_or_eq with h3 | h3
      · have hf0 : deriv (zigFall a) (zigTime (s u)) = 0 := by
          rcases mul_eq_zero.1 e2 with e2 | e2
          · linarith
          · exact (mul_eq_zero.1 e2).resolve_left (hfac u)
        have hG : 0 < deriv (zigLevel l l') (zigTime (s u)) := not_le.1 fun hle =>
          (deriv_zigFall_neg (h.mem_Icc_of_deriv_zigLevel_nonpos h' hle)).ne hf0
        have : (1 - σ) * (deriv zigTime (s u) * 2 * deriv (zigLevel l l') (zigTime (s u))) +
            σ * 2 = 0 := by
          rcases parallelSign_eq_one_or a with t | t <;> rw [t] at e1 <;> linarith
        nlinarith [mul_pos (sub_pos.2 h3) (mul_pos (mul_pos hτ two_pos) hG), hσ.1]
      · subst h3
        rcases parallelSign_eq_one_or a with t | t <;> rw [t] at e1 <;> linarith
    · simp only [D]
      rw [eO _ x hx, deriv_straightCurve,
        deriv_graphCurve ((contDiff_gluePath (h.contDiff_path x)
          (contDiff_revPath (h'.contDiff_path x))).differentiable (by simp))]
      intro e
      simp only [Prod.ext_iff, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at e
      rcases parallelSign_eq_one_or x.2 with t | t <;> rw [t] at e <;> linarith [e.1]

end IsLayer

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {R : Type} [CommRing R] {N : ℕ}
  (A : Lasagna.Theory.{0} R N) (T : Knot.Tube L)

/-- **The first zigzag**: a birth and then the death of the pair right of it. -/
theorem deathMap_comp_birthMap_succ (hj : a ≤ m i) (hj' : a + 1 ≤ m i) (hm : addPair m i = m') :
    deathMap A T hj' hm ∘ₗ birthMap A T hj hm = LinearMap.id := by
  subst hm
  obtain ⟨p, l, y, h⟩ := exists_isLayer hj
  obtain ⟨p', l', y', h'⟩ := exists_isLayer hj'
  have hd : (0 : ℝ) < 1 + 1 := by norm_num
  have hsk := h.isStacked_zigzag hj' h'
  have hC := hsk.isPlanar h.isPlanar h'.isPlanar_flip one_pos one_pos
  rw [← h.map_eq_birthMap A T rfl, ← h'.map_flip_eq_deathMap A T rfl]
  refine (hsk.map_eq h.isPlanar h'.isPlanar_flip A T one_pos one_pos).symm.trans ?_
  rw [← hC.map_comp_parameter A T (isParameterChange_zigParams hj') hd, ← map_straight A T hd]
  exact ((h.zigzag_homotopic hj' h').map_eq A T
    (hC.comp_parameter (isParameterChange_zigParams hj')) (isPlanar_straight hd) hd).symm

/-- **The second zigzag**: a birth and then the death of the pair left of it. -/
theorem deathMap_succ_comp_birthMap (hj : a ≤ m i) (hj' : a + 1 ≤ m i)
    (hm : addPair m i = m') :
    deathMap A T hj hm ∘ₗ birthMap A T hj' hm = LinearMap.id := by
  subst hm
  obtain ⟨p, l, y, h⟩ := exists_isLayer hj
  obtain ⟨p', l', y', h'⟩ := exists_isLayer hj'
  have hd : (0 : ℝ) < 1 + 1 := by norm_num
  have hsk := h.isStacked_zigzag hj' h'
  have hC := hsk.isPlanar h.isPlanar h'.isPlanar_flip one_pos one_pos
  have e : (fun α => flipCurve 1 (flipCurve 1 (layerCurve (a + 1) p' l' y' α))) =
      layerCurve (a + 1) p' l' y' := funext fun α => flipCurve_flipCurve _ _
  rw [← h'.map_eq_birthMap A T rfl, ← h.map_flip_eq_deathMap A T rfl]
  refine Eq.trans ?_ (map_straight A T hd)
  rw [← h'.isPlanar.map_congr A T h'.isPlanar_flip.flip one_pos (by rw [e])]
  refine (hsk.flip.map_eq h'.isPlanar_flip.flip h.isPlanar_flip A T one_pos one_pos).symm.trans ?_
  rw [← hC.map_flip_comp_parameter A T (isParameterChange_zigParams hj') hd,
    ← (isPlanar_straight (m := m) hd).map_congr A T (isPlanar_straight (m := m) hd).flip hd
      (by simp only [flipCurve_straightCurve])]
  exact ((h.zigzag_homotopic hj' h').flip.map_eq A T
    (hC.comp_parameter (isParameterChange_zigParams hj')).flip
    (isPlanar_straight (m := m) hd).flip hd).symm

end FoamCat.KirbyColour

end
