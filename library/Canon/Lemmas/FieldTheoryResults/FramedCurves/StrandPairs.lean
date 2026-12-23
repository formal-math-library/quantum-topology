/-
Pairs of strands that change places.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Crossing
import Canon.Lemmas.FieldTheoryResults.FramedCurves.StraightLines

/-!
# Pairs of strands that change places

Two strands rise from the bottom of the cube to its top and change places on the way.  If they pass
on different sides of a plane, their shape does not matter.

## Main definitions

* `FieldTheoryResults.FramedCurves.IsStrandPair c`: the curves `c` are such strands.
* `FieldTheoryResults.FramedCurves.sides j c`: the strands `c`, pushed to different sides of the plane.

## Main results

* `FieldTheoryResults.FramedCurves.IsStrandPair.isDirect`: straight lines between pairs of strands.
-/

open Set Filter Topology Function Module
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ}

/-- The ends of two strands that change places; the strand `false` starts on the left. -/
def pairEnds : Bool × Bool ≃ Fin 2 ⊕ Fin 2 where
  toFun z := bif z.2 then .inr (bif z.1 then 0 else 1) else .inl (bif z.1 then 1 else 0)
  invFun := Sum.elim (fun r => (decide (r = 1), false)) fun r => (decide (r = 0), true)
  left_inv := by decide
  right_inv := by decide

/-- Two strands rise from the bottom of the cube to its top and change places. -/
structure IsStrandPair (c : Bool → ℝ → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  contDiff i : ContDiff ℝ ∞ (c i)
  strictMono i : StrictMono fun t => c i t height
  mem_Ioo i t (l : Fin (k + 1)) : c i t l.castSucc ∈ Ioo (0 : ℝ) 1
  bottom : ∃ r : Bool → ℝ, r false < r true ∧ ∀ i, ∀ t ≤ 0, c i t = place (r i) t
  top : ∃ r : Bool → ℝ, r true < r false ∧ ∀ i, ∀ t ≥ 1, c i t = place (r i) t

/-- The two strands as arcs. -/
abbrev arcs (c : Bool → ℝ → EuclideanSpace ℝ (Fin (k + 2))) :
    Bool ⊕ Empty → ℝ → EuclideanSpace ℝ (Fin (k + 2)) :=
  Sum.elim c Empty.elim

theorem iUnion_range_arcs (c : Bool → ℝ → EuclideanSpace ℝ (Fin (k + 2))) :
    ⋃ i, range (arcs c i) = range (c false) ∪ range (c true) := by
  ext x
  simp

namespace IsStrandPair

variable {c d : Bool → ℝ → EuclideanSpace ℝ (Fin (k + 2))}

theorem exists_hasEnds (h : IsStrandPair c) (s₁ s₂ t₁ t₂ : Bool) :
    ∃ P, HasEnds (a := [s₁, s₂]) (b := [t₁, t₂]) pairEnds P (arcs c) := by
  obtain ⟨r, hr, h1⟩ := h.bottom
  obtain ⟨q, hq, h2⟩ := h.top
  refine ⟨Sum.elim (fun i => place ((![r false, r true] : Fin 2 → ℝ) i) 0)
    fun i => place ((![q true, q false] : Fin 2 → ℝ) i) 1, ?_⟩
  refine
    { bottom := fun i => by
        rw [Sum.elim_inl, place_height]
        norm_num
      top := fun i => by
        rw [Sum.elim_inr, place_height]
        norm_num
      depth_eq := by
        rintro (i | i) j
        · exact place_depth _ _ j
        · exact place_depth _ _ j
      strictMono_bottom := by
        have h4 : StrictMono ![r false, r true] := by simpa [Fin.strictMono_iff_lt_succ] using hr
        simpa using h4
      strictMono_top := by
        have h4 : StrictMono ![q true, q false] := by simpa [Fin.strictMono_iff_lt_succ] using hq
        simpa using h4
      beyond_eq := fun i ε => ⟨1, one_pos, fun u hu => ?_⟩
      arc_inside := fun i t ht => ?_
      circle_inside := fun i => i.elim
      mem_Ioo := ?_ }
  · have h0 := h1 i (-u) (neg_nonpos.2 hu)
    have h4 := h2 i (1 + u) (le_add_of_nonneg_right hu)
    rw [← zero_add (-u), place_add, zero_add, neg_smul, ← smul_neg] at h0
    rw [place_add] at h4
    rw [one_mul]
    cases i <;> cases ε
    · exact h0
    · exact h4
    · exact h0
    · exact h4
  · have h4 := h.strictMono i ht.1
    have h5 := h.strictMono i ht.2
    simp only [h1 i 0 le_rfl, h2 i 1 le_rfl, place_height] at h4 h5
    exact ⟨h4, h5⟩
  · rintro (i | i) t l
    · exact h.mem_Ioo i t l
    · exact i.elim

/-- **Straight lines** join two strands to strands over the height if they do not meet. -/
theorem isDirect (hc : IsStrandPair c) (hd : IsStrandPair d)
    (hct : ∀ i t, turned (deriv (c i) t) ≠ 0) (hdt : ∀ i t, d i t height = t)
    (h : ∀ t t', ∀ r ∈ Icc (0 : ℝ) 1,
      c false t + r • (d false t - c false t) = c true t' + r • (d true t' - c true t') →
        t ∉ Ioo (0 : ℝ) 1 ∧ t' ∉ Ioo (0 : ℝ) 1) : IsDirect (arcs c) (arcs d) where
  turned_ne i t _ r hr h0 := by
    have h1 : 0 ≤ deriv (c i) t height :=
      ((EuclideanSpace.proj height :
        EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
          ((hc.contDiff i).differentiable (by simp) t).hasDerivAt).nonneg_of_monotone
            (hc.strictMono i).monotone
    obtain ⟨h2, h3⟩ := turned_eq_zero_iff.1 h0
    simp only [Sum.elim_inl, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      deriv_height (hd.contDiff i) (hdt i)] at h2 h3
    have h4 := mul_nonneg (sub_nonneg.2 hr.2) h1
    obtain rfl : r = 0 := le_antisymm (by linarith) hr.1
    exact hct i t (turned_eq_zero_iff.2 ⟨by simpa using h2, by simpa using h3⟩)
  eq_of_eq i j t ht t' r hr heq := by
    have h1 : i = j := by
      cases i <;> cases j
      · rfl
      · exact absurd ht (h t t' r hr heq).1
      · exact absurd ht (h t' t r hr heq.symm).2
      · rfl
    subst h1
    refine ⟨rfl, ?_⟩
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x height) heq
    simp only [Sum.elim_inl, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      hdt] at h2
    have key : StrictMono fun t => c i t height + r * (t - c i t height) := fun t t' htt => by
      have h3 := (convex_Ioi (0 : ℝ)).add_smul_sub_mem
        (mem_Ioi.2 (sub_pos.2 (hc.strictMono i htt))) (mem_Ioi.2 (sub_pos.2 htt)) hr
      simp only [smul_eq_mul, mem_Ioi] at h3
      linarith
    exact key.injective h2

/-- The same for two pairs of strands over the height. -/
theorem isDirect_of_height_eq (hc : IsStrandPair c) (hd : IsStrandPair d)
    (hct : ∀ i t, c i t height = t) (hdt : ∀ i t, d i t height = t)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      c false t + r • (d false t - c false t) ≠ c true t + r • (d true t - c true t)) :
    IsDirect (arcs c) (arcs d) := by
  refine hc.isDirect hd (fun i t h0 => ?_) hdt fun t t' r hr heq => ?_
  · exact one_ne_zero ((deriv_height (hc.contDiff i) (hct i) t).symm.trans
      (turned_eq_zero_iff.1 h0).1)
  · have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x height) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hct, hdt, sub_self, smul_zero,
      add_zero] at h1
    subst h1
    exact ⟨fun ht => h t ht r hr heq, fun ht => h t ht r hr heq⟩

theorem contDiff_arcs (h : IsStrandPair c) (i : Bool ⊕ Empty) : ContDiff ℝ ∞ (arcs c i) := by
  rcases i with i | i
  · exact h.contDiff i
  · exact i.elim

section Blackboard

variable {s₁ s₂ t₁ t₂ : Bool} {M N : FramedCurves k [s₁, s₂] [t₁, t₂]} (hc : IsStrandPair c)
  (hd : IsStrandPair d) (h : IsDirect (arcs c) (arcs d))
  (hM : M.carrier = range (c false) ∪ range (c true)) (hB : M.IsBlackboard)
include hc hd h hM hB

theorem exists_isBlackboard : ∃ N : FramedCurves k [s₁, s₂] [t₁, t₂], N.IsBlackboard ∧
    N.carrier = range (d false) ∪ range (d true) ∧ M.IsIsotopic N := by
  obtain ⟨P, hP⟩ := hc.exists_hasEnds s₁ s₂ t₁ t₂
  obtain ⟨Q, hQ⟩ := hd.exists_hasEnds s₁ s₂ t₁ t₂
  rw [← iUnion_range_arcs] at hM ⊢
  exact h.exists_isBlackboard hc.contDiff_arcs hd.contDiff_arcs hP hQ hM hB

theorem isIsotopic (hN : N.carrier = range (d false) ∪ range (d true)) (hB' : N.IsBlackboard) :
    M.IsIsotopic N := by
  obtain ⟨P, hP⟩ := hc.exists_hasEnds s₁ s₂ t₁ t₂
  obtain ⟨Q, hQ⟩ := hd.exists_hasEnds s₁ s₂ t₁ t₂
  rw [← iUnion_range_arcs] at hM hN
  exact h.isIsotopic hc.contDiff_arcs hd.contDiff_arcs hP hQ hM hB hN hB'

end Blackboard

end IsStrandPair

/-- A smooth function that is positive between `0` and `1` and vanishes elsewhere. -/
def swell (t : ℝ) : ℝ :=
  Real.smoothTransition t * Real.smoothTransition (1 - t)

theorem swell_mem (t : ℝ) : swell t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem swell_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < swell t :=
  mul_pos (Real.smoothTransition.pos_of_pos ht.1)
    (Real.smoothTransition.pos_of_pos (sub_pos.2 ht.2))

/-- The strands `c`, pushed to the two sides of the plane of the row and the height. -/
def sides (j : Fin k) (c : Bool → ℝ → EuclideanSpace ℝ (Fin (k + 2))) (i : Bool) (t : ℝ) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  place (c i t row) t + ((bif i then -1 else 1) * (swell t / 4)) • EuclideanSpace.single (depth j) 1

section Sides

variable {c d : Bool → ℝ → EuclideanSpace ℝ (Fin (k + 2))} (j j' : Fin k) (i : Bool) (t : ℝ)

theorem sides_height : sides j c i t height = t := by
  simp [sides, (Fin.castSucc_lt_last _).ne', height, depth]

theorem sides_row : sides j c i t row = c i t row := by
  simp [sides, row, depth, (Fin.castSucc_lt_last _).ne']

theorem sides_depth : sides j c i t (depth j') =
    1 / 2 + (bif i then -1 else 1) * (swell t / 4) * (if j' = j then 1 else 0) := by
  simp [sides, depth]

theorem IsStrandPair.sides (h : IsStrandPair c) : IsStrandPair (sides j c) where
  contDiff i := by
    have h1 : ContDiff ℝ ∞ fun t => c i t row :=
      (EuclideanSpace.proj row :
        EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).contDiff.comp (h.contDiff i)
    have h2 : ContDiff ℝ ∞ swell := Real.smoothTransition.contDiff.mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
    have h3 : FramedCurves.sides j c i = fun t => place 0 0 + c i t row • along k + t • up k +
        ((bif i then -1 else 1) * (swell t / 4)) • EuclideanSpace.single (depth j) 1 :=
      funext fun t => by rw [FramedCurves.sides, place_eq]
    rw [h3]
    fun_prop
  strictMono i := by
    simp only [sides_height]
    exact strictMono_id
  mem_Ioo i t l := by
    induction l using Fin.lastCases with
    | last =>
      change FramedCurves.sides j c i t row ∈ _
      rw [sides_row]
      exact h.mem_Ioo i t _
    | cast l =>
      change FramedCurves.sides j c i t (depth l) ∈ _
      rw [sides_depth]
      obtain ⟨h1, h2⟩ := swell_mem t
      cases i <;> split_ifs <;> constructor <;> simp <;> linarith
  bottom := by
    obtain ⟨r, hr, h1⟩ := h.bottom
    refine ⟨r, hr, fun i t ht => ?_⟩
    rw [FramedCurves.sides, swell, Real.smoothTransition.zero_of_nonpos ht, h1 i t ht, place_row]
    simp
  top := by
    obtain ⟨r, hr, h1⟩ := h.top
    refine ⟨r, hr, fun i t ht => ?_⟩
    rw [FramedCurves.sides, swell, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht),
      h1 i t ht, place_row]
    simp

/-- The strands keep apart from each other when they are pushed to the two sides. -/
theorem IsStrandPair.isDirect_sides (h : IsStrandPair c) (hc : ∀ i t, c i t height = t)
    (hj : ∀ t, c false t row = c true t row → c true t (depth j) < c false t (depth j)) :
    IsDirect (arcs c) (arcs (FramedCurves.sides j c)) := by
  refine h.isDirect_of_height_eq (h.sides j) hc (sides_height j) fun t ht r hr heq => ?_
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) heq
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x (depth j)) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sides_row, sides_depth,
    cond_true, cond_false, if_true, sub_self, mul_zero, add_zero] at h1 h2
  have h3 := mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 (hj t h1).le)
  have h4 : r * swell t = 0 := by linarith [mul_nonneg hr.1 (swell_pos ht).le]
  obtain rfl := (mul_eq_zero.1 h4).resolve_right (swell_pos ht).ne'
  linarith [hj t h1]

/-- Strands on the two sides of the plane keep apart from each other. -/
theorem IsStrandPair.isDirect_sides_sides (h : IsStrandPair c) (h' : IsStrandPair d) :
    IsDirect (arcs (FramedCurves.sides j c)) (arcs (FramedCurves.sides j' d)) := by
  refine (h.sides j).isDirect_of_height_eq (h'.sides j') (sides_height j) (sides_height j')
    fun t ht r hr heq => ?_
  have h1 := swell_pos ht
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x (depth j)) heq
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x (depth j')) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sides_depth, cond_true,
    cond_false, if_true] at h2 h3
  rcases eq_or_ne j j' with rfl | hj
  · rw [if_pos rfl] at h2
    linarith
  · rw [if_neg hj] at h2
    rw [if_neg hj.symm] at h3
    linarith

end Sides

end FieldTheoryResults.FramedCurves
