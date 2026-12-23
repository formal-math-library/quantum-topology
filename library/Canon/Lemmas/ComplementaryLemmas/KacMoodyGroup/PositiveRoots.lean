import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.WeylGroup

/-!
# Positive and negative real roots

A real root `w α_j` is positive if and only if `w s_j` is longer than `w`. The simple reflection `i`
makes only the simple root `i` negative. For every positive real root `β` except `α_i` some element
of the Weyl group keeps `α_i` positive and makes `β` or `s_i β` negative.
-/

namespace ComplementaryLemmas.KacMoodyGroup.GradedRoots

variable {I : Type*} [DecidableEq I] {A : Matrix I I ℤ} {Y : Type*} [AddCommGroup Y]
  (G : GradedRoots A Y)

/-- The sums of simple roots. -/
def cone : AddSubmonoid Y := AddSubmonoid.closure (Set.range G.root)

variable {G}

lemma root_mem_cone (i : I) : G.root i ∈ G.cone := AddSubmonoid.subset_closure ⟨i, rfl⟩

lemma root_ne_zero (i : I) : G.root i ≠ 0 := fun h ↦ by
  have h1 := G.coroot_root i i
  rw [h, map_zero, G.isGeneralizedCartan.diag] at h1
  exact absurd h1 (by decide)

/-- A sum of simple roots whose negative is one as well is zero. -/
lemma eq_zero_of_mem_cone {d : Y} (h : d ∈ G.cone) (h' : -d ∈ G.cone) : d = 0 :=
  (Below.antisymm (G := G) (y := 0) (y' := d) (by rwa [Below, sub_zero])
    (by rwa [Below, zero_sub])).symm

lemma act_act_inv (w : A.toCoxeterMatrix.Group) (y : Y) : G.act w (G.act w⁻¹ y) = y := by
  rw [← Function.comp_apply (f := G.act w), ← AddMonoid.End.coe_mul, ← map_mul, mul_inv_cancel,
    map_one, AddMonoid.End.one_apply]

lemma act_inv_act (w : A.toCoxeterMatrix.Group) (y : Y) : G.act w⁻¹ (G.act w y) = y := by
  have h := G.act_act_inv w⁻¹ y
  rwa [inv_inv] at h

lemma act_root_ne_zero (w : A.toCoxeterMatrix.Group) (i : I) : G.act w (G.root i) ≠ 0 := fun h ↦
  G.root_ne_zero i (by rw [← G.act_inv_act w (G.root i), h, map_zero])

lemma act_mul_apply (v w : A.toCoxeterMatrix.Group) (y : Y) :
    G.act (v * w) y = G.act v (G.act w y) := by
  rw [map_mul, AddMonoid.End.coe_mul, Function.comp_apply]

variable (G)

/-- The sign of a real root. -/
lemma isRightDescent_iff {w : A.toCoxeterMatrix.Group} {i : I} :
    A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent w i ↔ -G.act w (G.root i) ∈ G.cone :=
  ⟨G.neg_act_root_mem w i, fun h ↦ by_contra fun h' ↦
    G.act_root_ne_zero w i (eq_zero_of_mem_cone (G.act_root_mem w i h') h)⟩

/-- The sign of a real root. -/
lemma not_isRightDescent_iff {w : A.toCoxeterMatrix.Group} {i : I} :
    ¬A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent w i ↔ G.act w (G.root i) ∈ G.cone :=
  ⟨G.act_root_mem w i, fun h h' ↦
    G.act_root_ne_zero w i (eq_zero_of_mem_cone h (G.neg_act_root_mem w i h'))⟩

variable {G}

lemma level_reflection (i : I) (y : Y) : G.level i (G.reflection i y) = G.level i y := by
  rw [reflection_apply, map_sub, map_zsmul, G.level_root, if_pos rfl, smul_zero, sub_zero]

/-- The simple reflection makes only the multiples of the simple root negative. -/
lemma exists_eq_nsmul_root {i : I} {d : Y} (h : d ∈ G.cone) (h' : -G.reflection i d ∈ G.cone) :
    ∃ n : ℕ, d = n • G.root i := by
  have h1 := (level_of_mem h' i).1
  rw [map_neg, level_reflection] at h1
  exact (level_of_mem h i).2 (le_antisymm (by linarith) (level_of_mem h i).1)

lemma reflection_root (i : I) : G.reflection i (G.root i) = -G.root i := by
  rw [reflection_apply, G.coroot_root, G.isGeneralizedCartan.diag]
  module

/-- The simple reflection makes only the simple root negative. -/
lemma act_root_eq {w : A.toCoxeterMatrix.Group} {i j : I}
    (h : ¬A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent w j)
    (h' : A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent
      (A.toCoxeterMatrix.toCoxeterSystem.simple i * w) j) : G.act w (G.root j) = G.root i := by
  have h1 := G.not_isRightDescent_iff.1 h
  have h2 := G.isRightDescent_iff.1 h'
  rw [act_mul_apply, act_simple] at h2
  obtain ⟨n, hn⟩ := exists_eq_nsmul_root h1 h2
  have h3 : n • G.act w⁻¹ (G.root i) = G.root j := by
    rw [← map_nsmul, ← hn, act_inv_act]
  have h4 : G.act w⁻¹ (G.root i) ∈ G.cone := by
    rw [← G.not_isRightDescent_iff, G.isRightDescent_iff]
    refine fun h4 ↦ G.root_ne_zero j (eq_zero_of_mem_cone (root_mem_cone j) ?_)
    rw [← h3, ← smul_neg]
    exact nsmul_mem h4 n
  have h5 : n ≠ 0 := by
    rintro rfl
    exact G.root_ne_zero j (by rw [← h3, zero_smul])
  obtain ⟨m, hm⟩ := (level_of_mem h4 j).2 (by
    have h6 := congrArg (G.level j) h3
    rw [map_nsmul, G.level_root, if_pos rfl, smul_eq_zero] at h6
    exact h6.resolve_left h5)
  rw [hm, ← mul_smul] at h3
  have h6 := congrArg (G.coroot j) h3
  rw [map_nsmul, G.coroot_root, G.isGeneralizedCartan.diag, nsmul_eq_mul] at h6
  have h7 : n * m = 1 := by
    have : ((n * m : ℕ) : ℤ) = 1 := by linarith
    exact_mod_cast this
  rw [hn, Nat.eq_one_of_mul_eq_one_right h7, one_smul]

/-- If `w` carries one simple root to another, then it carries the reflections to each other. -/
lemma mul_simple_eq {w : A.toCoxeterMatrix.Group} {i j : I}
    (h : G.act w (G.root j) = G.root i) : w * A.toCoxeterMatrix.toCoxeterSystem.simple j =
      A.toCoxeterMatrix.toCoxeterSystem.simple i * w := by
  set cs := A.toCoxeterMatrix.toCoxeterSystem
  have h1 : w * cs.simple j * w⁻¹ * cs.simple i = 1 := by
    by_contra hu
    obtain ⟨k, hk⟩ := cs.exists_rightDescent_of_ne_one hu
    have h2 := G.isRightDescent_iff.1 hk
    rw [act_mul_apply, act_mul_apply, act_mul_apply, act_simple, act_simple] at h2
    by_cases hki : k = i
    · subst hki
      rw [reflection_root, map_neg, ← h, act_inv_act, map_neg, reflection_root, neg_neg, h] at h2
      exact G.root_ne_zero k (eq_zero_of_mem_cone (root_mem_cone k) h2)
    · have h3 := (level_of_mem h2 i).1
      rw [G.reflection_apply j, map_sub, act_act_inv, map_zsmul, h, map_neg, map_sub, map_zsmul,
        level_reflection, G.level_root, G.level_root, if_neg hki, if_pos rfl, smul_zero] at h3
      exact absurd h3 (by decide)
  rw [mul_eq_one_iff_eq_inv, cs.inv_simple] at h1
  rw [← h1, inv_mul_cancel_right]

/-- A reflection that makes a real root negative and keeps a simple root positive. -/
lemma not_isRightDescent_reflection {w : A.toCoxeterMatrix.Group} {i j : I}
    (h : ¬A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent w j)
    (h' : G.coroot j (G.act w⁻¹ (G.root i)) ≤ 0) :
    ¬A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent
        (w * A.toCoxeterMatrix.toCoxeterSystem.simple j * w⁻¹) i ∧
      A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent
        (w * A.toCoxeterMatrix.toCoxeterSystem.simple j * w⁻¹ * w) j := by
  have h1 := G.not_isRightDescent_iff.1 h
  constructor
  · rw [G.not_isRightDescent_iff, act_mul_apply, act_mul_apply, act_simple, reflection_apply,
      map_sub, act_act_inv, map_zsmul, sub_eq_add_neg, ← neg_smul]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h')
    rw [hn, natCast_zsmul]
    exact add_mem (root_mem_cone i) (nsmul_mem h1 n)
  · rw [inv_mul_cancel_right, G.isRightDescent_iff, act_mul_apply, act_simple, reflection_root,
      map_neg, neg_neg]
    exact h1

variable (G) in
include G in
/-- For every positive real root `w α_j` except `α_i` some element of the Weyl group keeps `α_i`
positive and makes `w α_j` or `s_i w α_j` negative. -/
theorem exists_isRightDescent {w : A.toCoxeterMatrix.Group} {i j : I}
    (h : ¬A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent w j)
    (h' : ¬A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent
      (A.toCoxeterMatrix.toCoxeterSystem.simple i * w) j) :
    ∃ v, ¬A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent v i ∧
      (A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent (v * w) j ∨
        A.toCoxeterMatrix.toCoxeterSystem.IsRightDescent
          (v * (A.toCoxeterMatrix.toCoxeterSystem.simple i * w)) j) := by
  rcases le_total (G.coroot j (G.act w⁻¹ (G.root i))) 0 with hc | hc
  · obtain ⟨h1, h2⟩ := not_isRightDescent_reflection h hc
    exact ⟨_, h1, .inl h2⟩
  · obtain ⟨h1, h2⟩ := not_isRightDescent_reflection (G := G) (i := i) h' (by
      rw [mul_inv_rev, CoxeterSystem.inv_simple, act_mul_apply, act_simple, reflection_root,
        map_neg, map_neg]
      exact neg_nonpos.2 hc)
    exact ⟨_, h1, .inr h2⟩

variable (G) in
/-- The difference `a - b` is a nonzero sum of simple roots. -/
def StrictlyAbove (a b : Y) : Prop := G.StrictlyBelow b a

instance : IsTrans Y G.StrictlyAbove := ⟨fun _ _ _ h h' ↦ _root_.trans (r := G.StrictlyBelow) h' h⟩

lemma strictlyBelow_of_along_of_mem {d a b : Y} (hd : d ∈ G.cone) (hd' : d ≠ 0)
    (h : Along d a b) : G.StrictlyBelow a b := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨?_, fun h ↦ hd' (eq_zero_of_mem_cone hd ?_)⟩
  · rw [Below, add_sub_cancel_left]
    exact nsmul_mem hd _
  · have h1 : n • d + d = 0 := by rwa [left_eq_add, add_smul, one_smul] at h
    rw [← eq_neg_of_add_eq_zero_left h1]
    exact nsmul_mem hd n

lemma strictlyAbove_of_along_of_mem {d a b : Y} (hd : -d ∈ G.cone) (hd' : d ≠ 0)
    (h : Along d a b) : G.StrictlyAbove a b := by
  obtain ⟨n, rfl⟩ := h
  exact strictlyBelow_of_along_of_mem hd (neg_ne_zero.2 hd')
    ⟨n, by rw [smul_neg, add_neg_cancel_right]⟩

end ComplementaryLemmas.KacMoodyGroup.GradedRoots
