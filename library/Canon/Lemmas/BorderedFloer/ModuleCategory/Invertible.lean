/-
Morphisms of A-infinity modules with invertible linear part.
-/
import Canon.Lemmas.BorderedFloer.ModuleCategory.AInfinity
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Morphisms with invertible linear part

A strictly unital morphism of A∞ modules whose component without inputs is an invertible map
has a strict inverse, the geometric series of its other components, so the modules are homotopy
equivalent.  No boundedness is needed, since on a list of `n` inputs only the first `n + 1` terms
of the series are non-zero.  The component is invertible in particular when it is the identity up
to terms that increase a height of the generators.

## Main results

* `BorderedFloer.exists_rightInverse_family`: the series.
* `BorderedFloer.AInfinityModule.IsMorphism.isHomotopyEquivalent_of_inverse`: the equivalence.
* `BorderedFloer.exists_inverse_of_triangular`: triangular matrices are invertible.
-/

open FurtherNotions

namespace BorderedFloer

variable {A : Type*} {G G' G'' : Type*}

/-- The family that is the map `m` without inputs and zero otherwise. -/
def nilFamily (m : G → G' →₀ ZMod 2) : List A → G → G' →₀ ZMod 2
  | [] => m
  | _ :: _ => 0

/-- The family with its component without inputs removed. -/
def dropNil (f : List A → G → G' →₀ ZMod 2) : List A → G → G' →₀ ZMod 2
  | [] => 0
  | a :: as => f (a :: as)

/-- A family of a map without inputs vanishes on inputs. -/
theorem nilFamily_of_ne_nil (m : G → G' →₀ ZMod 2) :
    ∀ as : List A, as ≠ [] → nilFamily m as = 0
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

/-- The component without inputs and the rest make the family. -/
theorem nilFamily_add_dropNil (f : List A → G → G' →₀ ZMod 2) :
    nilFamily (f []) + dropNil f = f := by
  funext as
  cases as <;> simp [nilFamily, dropNil]

/-- The powers of a family followed by a map. -/
noncomputable def familyPow (u : List A → G → G →₀ ZMod 2) (m : G → G' →₀ ZMod 2) :
    ℕ → List A → G → G' →₀ ZMod 2
  | 0 => nilFamily m
  | n + 1 => splitSum u (familyPow u m n)

/-- A power higher than the number of inputs vanishes. -/
theorem familyPow_eq_zero {u : List A → G → G →₀ ZMod 2} (hu : u [] = 0)
    (m : G → G' →₀ ZMod 2) :
    ∀ (n : ℕ) (as : List A), as.length < n → familyPow u m n as = 0
  | 0, as, h => absurd h (Nat.not_lt_zero _)
  | n + 1, as, h => by
    rw [familyPow, splitSum_eq_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases j with _ | j
    · simp [hu]
    · rw [familyPow_eq_zero hu m n (as.drop (j + 1)) ?_, rowMul_zero]
      simp only [List.length_drop, Finset.mem_range] at hj ⊢
      omega

/-- The geometric series, on each list a finite sum. -/
noncomputable def familySeries (u : List A → G → G →₀ ZMod 2) (m : G → G' →₀ ZMod 2)
    (as : List A) : G → G' →₀ ZMod 2 :=
  ∑ n ∈ Finset.range (as.length + 1), familyPow u m n as

/-- Further terms of the series vanish. -/
theorem familySeries_eq {u : List A → G → G →₀ ZMod 2} (hu : u [] = 0)
    (m : G → G' →₀ ZMod 2) {as : List A} {N : ℕ} (hN : as.length < N) :
    familySeries u m as = ∑ n ∈ Finset.range N, familyPow u m n as :=
  Finset.sum_subset (Finset.range_subset_range.2 hN) fun n _ hn =>
    familyPow_eq_zero hu m n as (Nat.succ_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hn)))

/-- The series is a fixed point. -/
theorem familySeries_rec {u : List A → G → G →₀ ZMod 2} (hu : u [] = 0)
    (m : G → G' →₀ ZMod 2) (as : List A) :
    familySeries u m as = nilFamily m as + splitSum u (familySeries u m) as := by
  rw [familySeries, Finset.sum_range_succ', add_comm]
  refine congrArg (HAdd.hAdd _) ?_
  simp only [familyPow, splitSum_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases j with _ | j
  · simp [hu]
  · rw [familySeries_eq hu m (N := as.length), rowMul_sum]
    simp only [List.length_drop, Finset.mem_range] at hj ⊢
    omega

section Balanced

variable [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I}

/-- A map respecting the idempotents gives a balanced family. -/
theorem isBalanced_nilFamily {p : G → I} {q : G' → I} {m : G → G' →₀ ZMod 2}
    (h : ∀ x y, m x y ≠ 0 → p x = q y) : IsBalanced D p q (nilFamily m) :=
  isBalanced_of_nil D (nilFamily_of_ne_nil m) h

/-- The family with its component without inputs removed is balanced. -/
theorem IsBalanced.dropNil {p : G → I} {q : G' → I} {f : List A → G → G' →₀ ZMod 2}
    (hf : IsBalanced D p q f) : IsBalanced D p q (BorderedFloer.dropNil f) where
  add
    | [], a, b, post => hf.add [] a b post
    | c :: pre, a, b, post => hf.add (c :: pre) a b post
  middle
    | [], a, i, b, post => hf.middle [] a i b post
    | c :: pre, a, i, b, post => hf.middle (c :: pre) a i b post
  head i a post := hf.head i a post
  tail
    | [], a, i => hf.tail [] a i
    | c :: pre, a, i => hf.tail (c :: pre) a i
  nil _ _ h := absurd rfl h

/-- The powers of a balanced family are balanced. -/
theorem IsBalanced.familyPow {p : G → I} {q : G' → I}
    {u : List A → G → G →₀ ZMod 2} (hu : IsBalanced D p p u) {m : G → G' →₀ ZMod 2}
    (hm : ∀ x y, m x y ≠ 0 → p x = q y) : ∀ n, IsBalanced D p q (BorderedFloer.familyPow u m n)
  | 0 => isBalanced_nilFamily hm
  | n + 1 => hu.splitSum (IsBalanced.familyPow hu hm n)

/-- The series of a balanced family is balanced. -/
theorem IsBalanced.familySeries {p : G → I} {q : G' → I}
    {u : List A → G → G →₀ ZMod 2} (hu : IsBalanced D p p u) (hu₀ : u [] = 0)
    {m : G → G' →₀ ZMod 2} (hm : ∀ x y, m x y ≠ 0 → p x = q y) :
    IsBalanced D p q (BorderedFloer.familySeries u m) where
  add pre a b post := by
    simp only [familySeries_eq hu₀ m (N := pre.length + post.length + 2)
      (as := pre ++ _ :: post) (by simp; omega), (hu.familyPow hm _).add pre a b post,
      Finset.sum_add_distrib]
  middle pre a i b post := by
    simp only [familySeries_eq hu₀ m (N := pre.length + post.length + 3)
      (as := pre ++ _ :: _ :: post) (by simp; omega), (hu.familyPow hm _).middle pre a i b post]
  head i a post x y := by
    simp only [BorderedFloer.familySeries, List.length_cons, Finset.sum_apply,
      Finsupp.finsetSum_apply,
      (hu.familyPow hm _).head i a post x y, Finset.sum_ite_irrel, Finset.sum_const_zero]
  tail pre a i x y := by
    simp only [BorderedFloer.familySeries, List.length_append, List.length_cons, List.length_nil,
      Finset.sum_apply, Finsupp.finsetSum_apply, (hu.familyPow hm _).tail pre a i x y,
      Finset.sum_ite_irrel,
      Finset.sum_const_zero]
  nil x y h := hm x y (by simpa [BorderedFloer.familySeries, BorderedFloer.familyPow,
    nilFamily] using h)

omit [Fintype I] [DecidableEq I] [Algebra (ZMod 2) A] in
/-- The series of a family that vanishes on the unit vanishes on the unit. -/
theorem VanishesOnOne.familySeries {u : List A → G → G →₀ ZMod 2}
    (hu : VanishesOnOne u) (m : G → G' →₀ ZMod 2) :
    VanishesOnOne (BorderedFloer.familySeries u m) := by
  intro as h
  rw [BorderedFloer.familySeries]
  refine Finset.sum_eq_zero fun n hn => ?_
  clear hn
  induction n generalizing as with
  | zero => exact nilFamily_of_ne_nil m as (List.ne_nil_of_mem h)
  | succ n ih =>
    rw [BorderedFloer.familyPow, splitSum_eq_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← List.take_append_drop j as, List.mem_append] at h
    rcases h with h | h
    · rw [hu _ h, zero_rowMul]
    · rw [ih _ h, rowMul_zero]

/-- **A right inverse.** A balanced family whose component without inputs has a right inverse
respecting the idempotents has a right inverse. -/
theorem exists_rightInverse_family {p : G → I} {q : G' → I}
    {f : List A → G → G' →₀ ZMod 2} (hf : IsBalanced D p q f)
    (hv : VanishesOnOne f) {m : G' → G →₀ ZMod 2} (hm : ∀ x y, m x y ≠ 0 → q x = p y)
    (h : rowMul (f []) m = rowOne) :
    ∃ g : List A → G' → G →₀ ZMod 2, IsBalanced D q p g ∧ VanishesOnOne g ∧ g [] = m ∧
      ∀ as, splitSum f g as = nilFamily rowOne as := by
  set u := splitSum (nilFamily m) (dropNil f) with hu
  have hu₀ : u [] = 0 := by simp [hu, splitSum_nil, dropNil]
  have hdv : VanishesOnOne (dropNil f) := fun as ha => by
    cases as with
    | nil => simp at ha
    | cons a l => exact hv _ ha
  have huv : VanishesOnOne u := fun as ha => by
    rw [hu, splitSum_eq_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : as.take j = []
    · have hd : as.drop j = as := by conv_rhs => rw [← List.take_append_drop j as, hj,
        List.nil_append]
      rw [hd, hdv _ ha, rowMul_zero]
    · rw [nilFamily_of_ne_nil m _ hj, zero_rowMul]
  refine ⟨familySeries u m, ((isBalanced_nilFamily hm).splitSum hf.dropNil).familySeries hu₀ hm,
    huv.familySeries m, by simp [familySeries, familyPow, nilFamily], fun as => ?_⟩
  have hg : rowMul (f []) (familySeries u m as) =
      nilFamily rowOne as + splitSum (dropNil f) (familySeries u m) as := by
    rw [familySeries_rec hu₀, hu, splitSum_assoc,
      splitSum_eq_nil_mul _ _ (nilFamily_of_ne_nil m), rowMul_add, ← rowMul_assoc]
    cases as <;> simp [nilFamily, h]
  conv_lhs => rw [← nilFamily_add_dropNil f]
  rw [splitSum_add_left, splitSum_eq_nil_mul _ _ (nilFamily_of_ne_nil (f []))]
  simp only [nilFamily] at hg ⊢
  rw [hg, add_assoc, AInfinityModule.matrix_add_self, add_zero]

end Balanced

/-- **Triangular matrices.** A map between the spans of two finite types in bijection that is one
on the bijection and otherwise increases a height is invertible. -/
theorem exists_inverse_of_triangular [Fintype G] [Fintype G'] (m : G → G' →₀ ZMod 2)
    (e : G ≃ G') (r : G → ℝ) (hd : ∀ x, m x (e x) = 1)
    (ht : ∀ x y, m x y ≠ 0 → e x ≠ y → r x < r (e.symm y)) :
    ∃ n : G' → G →₀ ZMod 2, rowMul m n = rowOne ∧ rowMul n m = rowOne := by
  classical
  set s : Matrix G G (ZMod 2) := Matrix.of fun x y => m x (e y) with hs
  have hu : IsUnit s := by
    refine Matrix.vecMul_injective_iff_isUnit.1 fun v w hvw => sub_eq_zero.1 ?_
    have h0 : Matrix.vecMul (v - w) s = 0 := by
      rw [Matrix.sub_vecMul]
      exact sub_eq_zero.2 hvw
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
    obtain ⟨x, hx, hmin⟩ := (Finset.univ.filter fun x => (v - w) x ≠ 0).exists_min_image r
      ⟨x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀⟩⟩
    refine (Finset.mem_filter.1 hx).2 ?_
    have h := congrFun h0 x
    simp only [Matrix.vecMul, dotProduct, hs, Matrix.of_apply, Pi.zero_apply] at h
    rwa [Finset.sum_eq_single x, hd, mul_one] at h
    · intro z _ hz
      by_contra hzx
      have := ht z (e x) (right_ne_zero_of_mul hzx) (fun E => hz (e.injective E))
      rw [Equiv.symm_apply_apply] at this
      exact absurd (hmin z (Finset.mem_filter.2 ⟨Finset.mem_univ _, left_ne_zero_of_mul hzx⟩))
        (not_le.2 this)
    · simp
  have hu' := (Matrix.isUnit_iff_isUnit_det _).1 hu
  refine ⟨matrixRows fun y x => s⁻¹ (e.symm y) x, ?_, ?_⟩
  · ext x z
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv s hu') x) z
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [rowMul_apply_eq_sum, rowOne_apply, ← h, ← e.sum_comp]
    simp [hs]
  · ext y z
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul s hu') (e.symm y)) (e.symm z)
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [rowMul_apply_eq_sum, rowOne_apply]
    simpa [hs] using h

namespace AInfinityModule

variable [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} {M M' : AInfinityModule D}

/-- **A morphism with invertible linear part is a homotopy equivalence.** -/
theorem IsMorphism.isHomotopyEquivalent_of_inverse {f : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hf : IsMorphism M M' f) {m : M'.Gen → M.Gen →₀ ZMod 2} (h₁ : rowMul (f []) m = rowOne)
    (h₂ : rowMul m (f []) = rowOne) : M.IsHomotopyEquivalent M' := by
  have hm : ∀ x y, m x y ≠ 0 → M'.idem x = M.idem y := by
    intro x y hxy
    have hc : rowMul (rowIdem M'.idem (M'.idem x)) m = rowMul m (rowIdem M.idem (M'.idem x)) :=
      calc _ = rowMul (rowMul (rowMul m (f [])) (rowIdem M'.idem (M'.idem x))) m := by
            rw [h₂, rowOne_rowMul]
        _ = _ := by
            rw [rowMul_assoc m, ← rowIdem_rowMul_comm M.idem M'.idem _ hf.balanced.nil,
              rowMul_assoc, rowMul_assoc, h₁, rowMul_rowOne]
    have h := DFunLike.congr_fun (congrFun hc x) y
    rw [rowIdem_rowMul_apply, rowMul_rowIdem_apply, if_pos rfl] at h
    by_contra hne
    exact hxy (h.trans (if_neg fun e => hne e.symm))
  obtain ⟨g, hgb, hgv, hg₀, hfg⟩ := exists_rightInverse_family hf.balanced hf.vanishesOnOne hm h₁
  obtain ⟨f', hfb', -, -, hgf'⟩ :=
    exists_rightInverse_family hgb hgv hf.balanced.nil (hg₀.symm ▸ h₂)
  have hid : ∀ N : AInfinityModule D, identity N = nilFamily rowOne := fun N => by
    funext as
    cases as <;> rfl
  have hfg' : AInfinityModule.composite f g = identity M := funext fun as => (hfg as).trans (by rw [hid])
  have hf' : f' = f := by
    funext as
    calc f' as = splitSum (AInfinityModule.composite f g) f' as := by rw [hfg', identity_composite]
      _ = splitSum f (splitSum g f') as := splitSum_assoc _ _ _ as
      _ = f as := by rw [show splitSum g f' = identity M' from funext fun l =>
            (hgf' l).trans (by rw [hid]), composite_identity]
  have hgf : AInfinityModule.composite g f = identity M' := funext fun as => by
    rw [← hf', hid]; exact hgf' as
  have hdg : IsMorphism M' M g := ⟨hgb, hgv, fun as => by
    have h0 : ∀ l, AInfinityModule.composite f (boundary M' M g) l = 0 := fun l => by
      have := boundary_composite f g (M := M) (M' := M') (M'' := M) l
      rw [hfg', (isMorphism_identity M).boundary_eq_zero,
        show boundary M M' f = 0 from funext hf.boundary_eq_zero] at this
      simpa [AInfinityModule.composite, splitSum_zero_left] using this.symm
    calc boundary M' M g as = splitSum (AInfinityModule.composite g f) (boundary M' M g) as := by
          rw [hgf, identity_composite]
      _ = splitSum g (splitSum f (boundary M' M g)) as := splitSum_assoc _ _ _ as
      _ = 0 := by
          rw [show splitSum f (boundary M' M g) = 0 from funext h0, splitSum_zero_right]⟩
  exact ⟨f, g, hf, hdg, hfg'.symm ▸ IsHomotopic.refl _, hgf.symm ▸ IsHomotopic.refl _⟩

end AInfinityModule

end BorderedFloer
