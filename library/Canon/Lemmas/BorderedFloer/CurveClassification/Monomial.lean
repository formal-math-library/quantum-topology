/-
The end of the refinement: the handle matches steps one to one.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Refinement

/-!
# A block monomial handle

When no step splits, every step has a greatest threshold at which all its classes lift.  The
steps of opposite sides are thereby matched, and a unitriangular change of basis makes the handle
carry each step to its partner alone.

## Main definitions

* `BorderedFloer.CurveClassification.topThreshold`: the step on the opposite side.

## Main statements

* `BorderedFloer.CurveClassification.exists_monomial`: the change of basis.
-/

namespace BorderedFloer.CurveClassification

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] (F : Frame I) (κ : I → ℕ)
  (B : (Matrix I I (ZMod 2))ˣ)

/-- Every class of the step of `i` lifts above the threshold `q`. -/
def IsFullStep (i : I) (q : ℕ) : Prop :=
  inducedStep F κ (gluing F B) (F.side i) (κ i) q = ⊤

/-- Lowering a threshold enlarges the lifts. -/
theorem IsFullStep.mono {i : I} {q q' : ℕ} (h : IsFullStep F κ B i q) (hq : q' ≤ q) :
    IsFullStep F κ B i q' := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨x, hx, hv⟩ := (mem_inducedStep F κ).1 (h.ge (Submodule.mem_top (x := v)))
  exact (mem_inducedStep F κ).2 ⟨x, ⟨hx.1, hx.2.1, fun j hj => hx.2.2 j (hj.trans_le hq)⟩, hv⟩

/-- At threshold zero every class lifts. -/
theorem isFullStep_zero (hκ : IsLabelling F κ) (i : I) : IsFullStep F κ B i 0 := by
  classical
  refine eq_top_iff.2 fun v _ => (mem_inducedStep F κ).2
    ⟨fun l => if h : κ l = κ i then v ⟨l, h⟩ else 0, ⟨fun l hl => ?_, fun l hl => ?_, by simp⟩,
      fun l => by simp [l.2]⟩
  · simp [show κ l ≠ κ i from fun e => hl (hκ.side_eq l i e)]
  · simp [hl.ne]

/-- Above every label only the zero vector lifts. -/
theorem not_isFullStep_of_lt (i : I) {q : ℕ} (hq : Finset.univ.sup κ < q) :
    ¬ IsFullStep F κ B i q := by
  intro h
  obtain ⟨x, hx, hv⟩ := (mem_inducedStep F κ).1
    (h.ge (Submodule.mem_top (x := fun _ : {l : I // κ l = κ i} => (1 : ZMod 2))))
  have h0 : x ᵥ* gluing F B = 0 :=
    funext fun j => hx.2.2 j ((Finset.le_sup (Finset.mem_univ j)).trans_lt hq)
  have hx0 : x = 0 := by
    rw [← Matrix.vecMul_one x, ← gluing_mul_self F B, ← Matrix.vecMul_vecMul, h0,
      Matrix.zero_vecMul]
  have := hv ⟨i, rfl⟩
  simp [hx0] at this

open Classical in
/-- The greatest threshold at which all classes of the step of `i` lift. -/
noncomputable def topThreshold (i : I) : ℕ :=
  Nat.findGreatest (IsFullStep F κ B i) (Finset.univ.sup κ)

variable (hκ : IsLabelling F κ) (hs : IsStable F κ B)
include hκ hs

omit hs in
/-- All classes lift at the top threshold. -/
theorem isFullStep_topThreshold (i : I) : IsFullStep F κ B i (topThreshold F κ B i) := by
  classical
  exact Nat.findGreatest_spec (P := IsFullStep F κ B i) (Nat.zero_le _) (isFullStep_zero F κ B hκ i)

omit hκ in
/-- Beyond the top threshold no class lifts. -/
theorem inducedStep_succ_topThreshold (i : I) {x : I → ZMod 2}
    (hx : x ∈ lifts F κ (gluing F B) (F.side i) (κ i) (topThreshold F κ B i + 1)) :
    ∀ l, κ l = κ i → x l = 0 := by
  classical
  intro l hl
  rcases hs i (topThreshold F κ B i + 1) with h | h
  · have hm := (mem_inducedStep F κ).2 ⟨x, hx, fun _ => rfl⟩
    rw [h, Submodule.mem_bot] at hm
    exact congrFun hm ⟨l, hl⟩
  · rcases Nat.lt_or_ge (Finset.univ.sup κ) (topThreshold F κ B i + 1) with h' | h'
    · exact absurd h (not_isFullStep_of_lt F κ B i h')
    · have := Nat.le_findGreatest (P := IsFullStep F κ B i) h' h
      change topThreshold F κ B i + 1 ≤ topThreshold F κ B i at this
      omega

omit hs in
/-- The top threshold only depends on the step. -/
theorem topThreshold_congr {i j : I} (h : κ i = κ j) :
    topThreshold F κ B i = topThreshold F κ B j := by
  classical
  unfold topThreshold
  congr 1
  funext q
  simp only [IsFullStep, eq_iff_iff]
  have hs' : F.side i = F.side j := hκ.side_eq i j h
  rw [hs']
  generalize κ i = a at h
  subst h
  rfl

omit hs in
/-- Lifts of the basis vectors of the steps at their top thresholds. -/
theorem exists_topLift (i : I) :
    ∃ x ∈ lifts F κ (gluing F B) (F.side i) (κ i) (topThreshold F κ B i),
      ∀ l, κ l = κ i → x l = (1 : Matrix I I (ZMod 2)) i l := by
  obtain ⟨x, hx, hv⟩ := (mem_inducedStep F κ).1 ((isFullStep_topThreshold F κ B hκ i).ge
    (Submodule.mem_top (x := fun l : {l : I // κ l = κ i} => (1 : Matrix I I (ZMod 2)) i l.1)))
  exact ⟨x, hx, fun l hl => hv ⟨l, hl⟩⟩

/-- The top threshold of a step is a step on the opposite side, with the first as its own top
threshold. -/
theorem exists_opposite_step {d : Matrix I I (ZMod 2)} (hB : IsFlexible F d κ B) (i : I) :
    ∃ j, κ j = topThreshold F κ B i ∧ F.side j = F.side i + 2 ∧ topThreshold F κ B j = κ i := by
  classical
  set R := gluing F B with hR
  have hRR : R * R = 1 := gluing_mul_self F B
  have hback : ∀ z : I → ZMod 2, z ᵥ* R ᵥ* R = z := fun z => by
    rw [Matrix.vecMul_vecMul, hRR, Matrix.vecMul_one]
  have hopp : ∀ (a : Fin 4) (z : I → ZMod 2), (∀ l, F.side l ≠ a → z l = 0) →
      ∀ l, F.side l ≠ a + 2 → (z ᵥ* R) l = 0 := fun a z hz l hl =>
    Finset.sum_eq_zero fun m _ => by
      by_cases hm : F.side m = a
      · simp [hR, gluing_eq_zero F hB.2.1 (show F.side l ≠ F.side m + 2 by rwa [hm])]
      · simp [hz m hm]
  obtain ⟨b, hb, hbv⟩ := exists_topLift F κ B hκ i
  have hbi : b i = 1 := by rw [hbv i rfl, Matrix.one_apply_eq]
  obtain ⟨j, hjq, hj1⟩ : ∃ j, κ j = topThreshold F κ B i ∧ (b ᵥ* R) j ≠ 0 := by
    by_contra h
    push Not at h
    have : b i = 0 := inducedStep_succ_topThreshold F κ B hs i
      ⟨hb.1, hb.2.1, fun l hl => (Nat.lt_succ_iff.1 hl).lt_or_eq.elim (hb.2.2 l) (h l)⟩ i rfl
    rw [hbi] at this
    exact one_ne_zero this
  have hjs : F.side j = F.side i + 2 := by
    by_contra h
    exact hj1 (hopp _ b hb.1 j h)
  have hxj : b ᵥ* R ∈ lifts F κ R (F.side j) (κ j) (κ i) :=
    ⟨fun l hl => hopp _ b hb.1 l (hjs ▸ hl), fun l hl => hb.2.2 l (hjq ▸ hl),
      fun l hl => by rw [hback]; exact hb.2.1 l hl⟩
  have hfull : IsFullStep F κ B j (κ i) := by
    refine (hs j (κ i)).resolve_left fun h => hj1 ?_
    have hm := (mem_inducedStep F κ).2 ⟨_, hxj, fun l : {l : I // κ l = κ j} => rfl⟩
    rw [show inducedStep F κ R (F.side j) (κ j) (κ i) = ⊥ from h, Submodule.mem_bot] at hm
    exact congrFun hm ⟨j, rfl⟩
  have hle : κ i ≤ topThreshold F κ B j :=
    Nat.le_findGreatest (P := IsFullStep F κ B j) (Finset.le_sup (Finset.mem_univ i)) hfull
  refine ⟨j, hjq, hjs, ?_⟩
  by_contra hne
  have hlt : κ i < topThreshold F κ B j := lt_of_le_of_ne hle (Ne.symm hne)
  obtain ⟨y, hy, hyv⟩ := (mem_inducedStep F κ).1 ((isFullStep_topThreshold F κ B hκ j).ge
    (Submodule.mem_top (x := fun l : {l : I // κ l = κ j} => (b ᵥ* R) l.1)))
  have hz : b - y ᵥ* R ∈ lifts F κ R (F.side i) (κ i) (topThreshold F κ B i + 1) := by
    refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
    · have h22 : F.side j + 2 = F.side i := by
        rw [hjs]
        clear * -
        generalize F.side i = z
        revert z; decide
      simp [hb.1 l hl, hopp _ y hy.1 l (h22.symm ▸ hl)]
    · simp [hb.2.1 l hl, ← hR ▸ hy.2.2 l (hl.trans hlt)]
    · rw [Matrix.sub_vecMul, hback, Pi.sub_apply, sub_eq_zero]
      rcases (Nat.lt_succ_iff.1 hl).lt_or_eq with h' | h'
      · rw [hb.2.2 l h', hy.2.1 l (hjq ▸ h')]
      · exact (hyv ⟨l, h'.trans hjq.symm⟩).symm
  have h0 := inducedStep_succ_topThreshold F κ B hs i hz i rfl
  rw [Pi.sub_apply, hbi, hy.2.2 i hlt, sub_zero] at h0
  exact one_ne_zero h0

/-- At the end the handle matches steps: in a graded change of the basis every corner is glued
only to corners of the step matched to its own. -/
theorem exists_monomial {d : Matrix I I (ZMod 2)} (hB : IsFlexible F d κ B) :
    ∃ B' : (Matrix I I (ZMod 2))ˣ, IsFlexible F d κ B' ∧
      ∀ i j, κ j ≠ topThreshold F κ B i → gluing F B' i j = 0 := by
  classical
  set R := gluing F B with hR
  have hback : ∀ z : I → ZMod 2, z ᵥ* R ᵥ* R = z := fun z => by
    rw [Matrix.vecMul_vecMul, gluing_mul_self, Matrix.vecMul_one]
  have hopp : ∀ (a : Fin 4) (z : I → ZMod 2), (∀ l, F.side l ≠ a → z l = 0) →
      ∀ l, F.side l ≠ a + 2 → (z ᵥ* R) l = 0 := fun a z hz l hl =>
    Finset.sum_eq_zero fun m _ => by
      by_cases hm : F.side m = a
      · simp [hR, gluing_eq_zero F hB.2.1 (show F.side l ≠ F.side m + 2 by rwa [hm])]
      · simp [hz m hm]
  choose b hb hbv using exists_topLift F κ B hκ
  choose o ho hos hot using exists_opposite_step F κ B hκ hs hB
  -- the blocks of the handle between matched steps
  let q : I → ℕ := topThreshold F κ B
  let Q : I → Finset I := fun i => Finset.univ.filter fun l => κ l = q i
  let P : I → I → ZMod 2 := fun i l => (b i ᵥ* R) l
  have hback_step : ∀ i l, κ l = q i → q l = κ i := fun i l hl => by
    rw [show q l = q (o i) from topThreshold_congr F κ B hκ (hl.trans (ho i).symm)]
    exact hot i
  have hside : ∀ i l, κ l = q i → F.side l = F.side i + 2 := fun i l hl =>
    (hκ.side_eq l (o i) (hl.trans (ho i).symm)).trans (hos i)
  have hS : ∀ z : Fin 4, z + 2 + 2 = z := by decide
  have key : ∀ i m, κ m = κ i →
      ∑ l ∈ Q i, P i l * P l m = (1 : Matrix I I (ZMod 2)) i m := by
    intro i m hm
    let x : I → ZMod 2 := b i ᵥ* R - ∑ l ∈ Q i, P i l • b l
    have hsum : ∀ r, (∑ l ∈ Q i, P i l • b l) r = ∑ l ∈ Q i, P i l * b l r := fun r => by
      simp [Finset.sum_apply]
    have hxq : ∀ r, κ r ≤ q i → x r = 0 := by
      intro r hr
      simp only [x, Pi.sub_apply, hsum, sub_eq_zero]
      rcases hr.lt_or_eq with h' | h'
      · rw [(hb i).2.2 r h', Finset.sum_eq_zero]
        intro l hl
        rw [(hb l).2.1 r (by rw [(Finset.mem_filter.1 hl).2]; exact h'), mul_zero]
      · rw [Finset.sum_eq_single r]
        · rw [hbv r r rfl, Matrix.one_apply_eq, mul_one]
        · intro l hl hne
          rw [hbv l r (h'.trans (Finset.mem_filter.1 hl).2.symm), Matrix.one_apply_ne hne, mul_zero]
        · simp [Q, h']
    have hz : x ᵥ* R ∈ lifts F κ R (F.side i) (κ i) (q i + 1) := by
      refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
      · have : x ᵥ* R = b i - ∑ l ∈ Q i, P i l • (b l ᵥ* R) := by
          simp [x, Matrix.sub_vecMul, hback, Matrix.sum_vecMul, Matrix.smul_vecMul]
        rw [this, Pi.sub_apply, (hb i).1 r hr, Finset.sum_apply, zero_sub, neg_eq_zero,
          Finset.sum_eq_zero]
        intro l hl
        simp [hopp _ (b l) (hb l).1 r (by rw [hside i l (Finset.mem_filter.1 hl).2, hS]; exact hr)]
      · have : x ᵥ* R = b i - ∑ l ∈ Q i, P i l • (b l ᵥ* R) := by
          simp [x, Matrix.sub_vecMul, hback, Matrix.sum_vecMul, Matrix.smul_vecMul]
        rw [this, Pi.sub_apply, (hb i).2.1 r hr, Finset.sum_apply, zero_sub, neg_eq_zero,
          Finset.sum_eq_zero]
        intro l hl
        have := (hb l).2.2 r (by
          show κ r < q l
          rw [hback_step i l (Finset.mem_filter.1 hl).2]; exact hr)
        simp [hR, this]
      · rw [hback]
        exact hxq r (Nat.lt_succ_iff.1 hr)
    have h0 := inducedStep_succ_topThreshold F κ B hs i hz m hm
    have : (x ᵥ* R) m = (1 : Matrix I I (ZMod 2)) i m - ∑ l ∈ Q i, P i l * P l m := by
      simp [x, P, Matrix.sub_vecMul, hback, Matrix.sum_vecMul, Matrix.smul_vecMul, hbv i m hm]
    rw [this, sub_eq_zero] at h0
    exact h0.symm
  let row : I → I → ZMod 2 := fun i =>
    if (F.side i).val < 2 then b i else ∑ l ∈ Q i, P i l • (b l ᵥ* R)
  let M : Matrix I I (ZMod 2) := Matrix.of row
  have hM1 : IsSideDiagonal F M := by
    intro i r hr
    show row i r = 0
    simp only [row]
    split_ifs
    · exact (hb i).1 r (Ne.symm hr)
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun l hl => ?_
      simp [hopp _ (b l) (hb l).1 r (by rw [hside i l (Finset.mem_filter.1 hl).2, hS]; exact Ne.symm hr)]
  have hM2 : M.BlockTriangular κ := by
    intro i r hr
    show row i r = 0
    simp only [row]
    split_ifs
    · exact (hb i).2.1 r hr
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun l hl => ?_
      have := (hb l).2.2 r (by
        show κ r < q l
        rw [hback_step i l (Finset.mem_filter.1 hl).2]; exact hr)
      simp [hR, this]
  have hM3 : ∀ i r, κ i = κ r → M i r = (1 : Matrix I I (ZMod 2)) i r := by
    intro i r hr
    show row i r = _
    simp only [row]
    split_ifs
    · exact hbv i r hr.symm
    · rw [← key i r hr.symm, Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ => rfl
  obtain ⟨U, hU⟩ := isUnit_of_diag_eq_one hM2 hM3
  have hgr : IsGraded F κ U.val := by
    rw [hU]
    refine ⟨hM1, hM2, fun i j h => ?_⟩
    rw [hM3 i j h, hM3 _ _ (hκ.partner_eq i j h)]
    simp [Matrix.one_apply]
  refine ⟨U * B, hB.mul F hgr, fun i j hj => ?_⟩
  -- the handle carries the rows of a step into the span of those of its partner
  let Pm : Matrix I I (ZMod 2) := Matrix.of fun i l => if κ l = q i then P i l else 0
  have hrow : M * R = Pm * M := by
    refine Matrix.ext fun i r => ?_
    rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply]
    have hlow : ∀ z : Fin 4, ((z + 2).val < 2) ↔ ¬ z.val < 2 := by decide
    have e : ∑ l, Pm i l * M l r = ∑ l ∈ Q i, P i l * row l r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Pm, M, Matrix.of_apply]
      split_ifs <;> simp
    rw [e]
    show (row i ᵥ* R) r = _
    by_cases h : (F.side i).val < 2
    · simp only [row, if_pos h]
      rw [Finset.sum_congr rfl fun l hl => by
        rw [if_neg (by rw [hside i l (Finset.mem_filter.1 hl).2, hlow]; exact not_not.2 h)]]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
      have hQ : ∀ l ∈ Q i, Q l = Finset.univ.filter fun m => κ m = κ i := fun l hl =>
        Finset.filter_congr fun m _ => by rw [hback_step i l (Finset.mem_filter.1 hl).2]
      rw [Finset.sum_congr rfl fun l hl => by rw [hQ l hl], Finset.sum_comm]
      simp only [← Finset.sum_mul]
      rw [Finset.sum_congr rfl fun m hm => by rw [key i m (Finset.mem_filter.1 hm).2],
        Finset.sum_eq_single i]
      · simp
      · intro m _ hm
        rw [Matrix.one_apply_ne (Ne.symm hm), zero_mul]
      · simp
    · simp only [row, if_neg h, Matrix.sum_vecMul, Matrix.smul_vecMul, hback, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [if_pos (by rw [hside i l (Finset.mem_filter.1 hl).2, hlow]; exact h)]
  rw [gluing_mul, ← hR, hU, hrow, Matrix.mul_assoc, ← hU, Units.mul_inv, Matrix.mul_one]
  simp only [Pm, Matrix.of_apply]
  exact if_neg hj

end BorderedFloer.CurveClassification
