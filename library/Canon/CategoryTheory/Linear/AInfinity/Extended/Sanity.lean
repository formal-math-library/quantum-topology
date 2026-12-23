import Canon.CategoryTheory.Linear.AInfinity.Extended
import Canon.Lemmas.ComplementaryLemmas.IntervalRelation
import Canon.Models.ChainFactorization.CalabiYau.Thickening
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Extended A∞ categories: tests and examples

The main example is the linear category of a preordered set `Λ`: one copy of the ground ring for
every pair `a ≤ b`, nothing for the other pairs.  For a relation that is not reflexive the same
complexes and comparison maps belong to no extended A∞ category, because there are no units.  A
second example has comparison maps that are isomorphisms only in homology.
-/

namespace ComplementaryLemmas.ExtendedAInfinitySanity

universe w u v

open CategoryTheory ChainFactorization IntervalRelation
open scoped TensorProduct

noncomputable section

/-! ### Laws -/

section Laws

variable {K : Type w} [CommRing K] {Λ : Type u} (Φ : ExtendedAInfinityCategory.{w, u, v} K Λ)

/-- The units are cycles. -/
theorem d_unit (a : Λ) (α : List (Λ × Λ)) (x : Φ.obj (α ++ [])) :
    Φ.d (α ++ [(a, a)]) (Φ.act (.unit a) α x) = Φ.act (.unit a) α (Φ.d (α ++ []) x) := by
  refine (Φ.d_act (.unit a) α x).trans ?_
  simp [OperationDisc.toDisc, Disc.deg, IntervalFunctor.discBoundary]
  exact (add_zero (M := Φ.obj (α ++ [(a, a)])) _).trans (one_smul ℤˣ _)

/-- The binary operation is a chain map. -/
theorem d_mult_two (a b c : Λ) (α : List (Λ × Λ)) (x : Φ.obj (α ++ [(a, b), (b, c)])) :
    Φ.d (α ++ [(a, c)]) (Φ.act (.mult [a, b, c] (Nat.le_refl 3)) α x) =
      Φ.act (.mult [a, b, c] (Nat.le_refl 3)) α (Φ.d (α ++ [(a, b), (b, c)]) x) := by
  refine (Φ.d_act (.mult [a, b, c] (Nat.le_refl 3)) α x).trans ?_
  simp [OperationDisc.toDisc, Disc.deg, IntervalFunctor.discBoundary, IntervalFunctor.relationSum,
    Finset.sum_range_succ]
  exact (add_zero (M := Φ.obj (α ++ [(a, c)])) _).trans (one_smul ℤˣ _)

/-- The binary operation is associative in homology: on a cycle the two bracketings of a triple
product differ by a boundary. -/
theorem bracketings_sub_mem_range (a b c e : Λ) (α : List (Λ × Λ))
    {x : Φ.obj (α ++ arcs [a, b, c, e])} (hx : Φ.d (α ++ arcs [a, b, c, e]) x = 0) :
    Φ.relationTerm (OperationDisc.extend Φ.act) [a, b, c, e] (by simp) 1 2 (by simp) (by omega)
        (by simp) α x -
      Φ.relationTerm (OperationDisc.extend Φ.act) [a, b, c, e] (by simp) 0 2 (by simp) (by omega)
        (by simp) α x ∈ LinearMap.range (Φ.d (α ++ [(a, e)])) := by
  have h := Φ.d_act (.mult [a, b, c, e] (Nat.le_succ 3)) α x
  erw [hx, map_zero, smul_zero, zero_add] at h
  refine ⟨Φ.act (.mult [a, b, c, e] (Nat.le_succ 3)) α x, h.trans ?_⟩
  have h4 : Φ.relationSum (OperationDisc.extend Φ.act) [a, b, c, e] (by simp) α x =
      Φ.relationTerm (OperationDisc.extend Φ.act) [a, b, c, e] (by simp) 0 2 (by simp) (by omega)
          (by simp) α x -
        Φ.relationTerm (OperationDisc.extend Φ.act) [a, b, c, e] (by simp) 1 2 (by simp) (by omega)
          (by simp) α x := by
    simp [IntervalFunctor.relationSum, Finset.sum_range_succ, sub_eq_add_neg,
      Int.negOnePow_even 2 even_two]
  exact (congrArg Neg.neg h4).trans (neg_sub _ _)

/-- An object without endomorphisms is a zero object: the morphisms from it have no homology. -/
theorem exists_d_eq_of_subsingleton (a b : Λ) [Subsingleton (Φ.obj [(a, a)])]
    {x : Φ.obj [(a, b)]} (hx : Φ.d [(a, b)] x = 0) : ∃ y, Φ.d [(a, b)] y = x := by
  obtain ⟨-, -, hsurj⟩ := Φ.isHomologyIso_comparison [(a, b)] [(a, a)]
  have hu : Φ.d ([(a, b)] ++ [(a, a)])
      (Φ.unitAfter (OperationDisc.extend Φ.act) a [(a, b)] x) = 0 := by
    refine (d_unit Φ a [(a, b)] _).trans ?_
    exact (congrArg (Φ.act (.unit a) [(a, b)]) ((Φ.d_perm _ x).trans
      ((congrArg (Φ.perm _) hx).trans (map_zero _)))).trans (map_zero _)
  obtain ⟨t, -, v, hv⟩ := hsurj _ hu
  have ht : Φ.comparison [(a, b)] [(a, a)] = 0 :=
    TensorProduct.ext' fun s t => by rw [Subsingleton.elim t 0, TensorProduct.tmul_zero, map_zero,
      map_zero]
  rw [ht, LinearMap.zero_apply, sub_zero] at hv
  refine ⟨Φ.act (.mult [a, a, b] (by simp)) []
      (Φ.perm (IntervalPerm.ofEq (List.append_assoc [] [(a, a)] [(a, b)]))
        (Φ.perm (IntervalPerm.swapLast [] [(a, b)] [(a, a)]) v)), ?_⟩
  refine Eq.trans ?_ (Φ.mult_unit_left a b [] x)
  refine (d_mult_two Φ a a b [] _).trans (congrArg (Φ.act (.mult [a, a, b] (by simp)) []) ?_)
  refine (Φ.d_perm _ _).trans (congrArg (Φ.perm _) ?_)
  exact (Φ.d_perm _ _).trans (congrArg (Φ.perm _) hv)

/-- The complexes of a relation that relates `a` to `b` but not to itself belong to no extended A∞
category: `a` has no unit. -/
theorem toIntervalFunctor_ne_relationFunctor [Nontrivial K] {r : Λ → Λ → Prop} {a b : Λ}
    (hab : r a b) (ha : ¬ r a a) (Φ : ExtendedAInfinityCategory.{w, u, w} K Λ) :
    Φ.toIntervalFunctor ≠ relationFunctor K r := by
  intro h
  obtain ⟨F, act, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Φ
  obtain rfl : F = relationFunctor K r := h
  have hs : Subsingleton (value K r [(a, a)]) :=
    ⟨fun x y => Subtype.ext ((x.2 fun h => ha (h _ (List.mem_singleton_self _))).trans
      (y.2 fun h => ha (h _ (List.mem_singleton_self _))).symm)⟩
  obtain ⟨y, hy⟩ := @exists_d_eq_of_subsingleton K _ Λ
    ⟨relationFunctor K r, act, h1, h2, h3, h4, h5, h6, h7, h8⟩ a b hs
    (⟨1, fun h => (h fun p hp => by obtain rfl := List.mem_singleton.1 hp; exact hab).elim⟩ :
      value K r [(a, b)]) rfl
  exact zero_ne_one (congrArg Subtype.val hy)

end Laws

/-! ### The linear category of a preordered set -/

section Preorder

variable (K : Type w) [CommRing K] {Λ : Type u} [Preorder Λ]

/-- The composite of arrows that go upwards goes upwards. -/
theorem related_span (L : List Λ) (hL : L ≠ []) (h : Related (· ≤ ·) (arcs L)) :
    Related (· ≤ ·) [span L hL] := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    rcases L with _ | ⟨b, L⟩
    · intro p hp
      obtain rfl := List.mem_singleton.1 hp
      exact le_rfl
    · intro p hp
      obtain rfl := List.mem_singleton.1 hp
      rw [arcs_cons_cons] at h
      have h₁ := h (a, b) (by simp)
      have h₂ := ih (by simp) (fun p hp => h p (List.mem_cons_of_mem _ hp)) _
        (List.mem_singleton_self _)
      simp only [span, List.head_cons] at h₂ ⊢
      rw [List.getLast_cons (by simp)]
      exact h₁.trans h₂

theorem related_target (g : OperationDisc Λ) (α : List (Λ × Λ))
    (h : Related (· ≤ ·) (α ++ g.toDisc.source)) : Related (· ≤ ·) (α ++ g.toDisc.target) := by
  rw [related_append] at h ⊢
  refine ⟨h.1, ?_⟩
  match g with
  | .mult L hL => exact related_span L _ h.2
  | .unit a => exact fun p hp => by obtain rfl := List.mem_singleton.1 hp; exact le_rfl

/-- The factor of a disc: one for the product and the units, zero for the higher operations. -/
def factor : OperationDisc Λ → K
  | .mult L _ => if L.length = 3 then 1 else 0
  | .unit _ => 1

/-- A disc multiplies by its factor. -/
def preorderAct (g : OperationDisc Λ) (α : List (Λ × Λ)) :
    (relationFunctor K (· ≤ ·)).obj (α ++ g.toDisc.source) →ₗ[K]
      (relationFunctor K (· ≤ ·)).obj (α ++ g.toDisc.target) :=
  LinearMap.codRestrict (value K (· ≤ ·) (α ++ g.toDisc.target))
    ((LinearMap.toSpanSingleton K K (factor K g)).comp
      (value K (· ≤ ·) (α ++ g.toDisc.source)).subtype)
    fun x h => by
      change x.1 * factor K g = 0
      rw [x.2 fun h' => h (related_target g α h'), zero_mul]

theorem coe_relationTerm (L : List Λ) (hL : 2 ≤ L.length) (r s : ℕ) (h : r + s < L.length)
    (hs : 2 ≤ s) (hs' : s + 2 ≤ L.length) (α : List (Λ × Λ))
    (x : value K (· ≤ ·) (α ++ arcs L)) :
    (show value K (· ≤ ·) (α ++ [span L (List.ne_nil_of_length_pos (by omega))]) from
      (relationFunctor K (· ≤ ·)).relationTerm (OperationDisc.extend (preorderAct K)) L hL r s h hs
        hs' α x).1 =
      (x.1 * factor K (.mult (block L r s) (length_block L r s h hs))) *
        factor K (.mult (outer L r s) (length_outer L r s h hs')) := rfl

/-- The nested operations cancel: only the two bracketings of a triple product are not zero. -/
theorem preorder_relationSum (L : List Λ) (h : 2 ≤ L.length) (α : List (Λ × Λ)) :
    (relationFunctor K (· ≤ ·)).relationSum (OperationDisc.extend (preorderAct K)) L h α = 0 := by
  apply LinearMap.ext
  intro x
  change value K (· ≤ ·) (α ++ arcs L) at x
  simp only [IntervalFunctor.relationSum, LinearMap.sum_apply]
  by_cases h4 : L.length = 4
  · have key (r : ℕ) (hr : r + 2 < L.length) :
        (relationFunctor K (· ≤ ·)).relationTerm (OperationDisc.extend (preorderAct K)) L h r 2 hr
          le_rfl (by omega) α x = (⟨x.1, fun h' => x.2 fun h'' => h' (related_append.2
            ⟨(related_append.1 h'').1, related_span L _ (related_append.1 h'').2⟩)⟩ :
              value K (· ≤ ·) (α ++ [span L (List.ne_nil_of_length_pos (by omega))])) := by
      refine Subtype.ext ((coe_relationTerm K L h r 2 hr le_rfl (by omega) α x).trans ?_)
      simp only [factor, outer, block, List.length_append, List.length_take, List.length_drop]
      rw [if_pos (by omega), if_pos (by omega), mul_one, mul_one]
    simp only [h4, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [key]
    exact (congrArg (· + _) (one_smul ℤ _)).trans (add_neg_cancel _)
  · refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hrs
    · rw [LinearMap.smul_apply]
      refine (congrArg _ (Subtype.ext ?_)).trans (smul_zero _)
      refine (coe_relationTerm K L h r s hrs.1 hrs.2.1 hrs.2.2 α x).trans ?_
      have : factor K (.mult (outer L r s) (length_outer L r s hrs.1 hrs.2.2)) *
          factor K (.mult (block L r s) (length_block L r s hrs.1 hrs.2.1)) = 0 := by
        simp [factor, outer, block]
        omega
      rw [mul_assoc, mul_comm (factor K (.mult (block L r s) _)), this, mul_zero]
      rfl
    · rfl

variable (Λ) in
/-- The linear category of a preordered set, as an extended A∞ category. -/
def preorder : ExtendedAInfinityCategory.{w, u, w} K Λ where
  toIntervalFunctor := relationFunctor K (· ≤ ·)
  act := preorderAct K
  act_mem g α {p x} hx := by
    change value K (· ≤ ·) (α ++ g.toDisc.source) at x
    change preorderAct K g α x ∈ (if p + g.toDisc.deg 0 = 0 then
      (⊤ : Submodule K (value K (· ≤ ·) (α ++ g.toDisc.target))) else ⊥)
    by_cases hp : p = 0
    · subst hp
      by_cases hg : factor K g = 0
      · rw [show preorderAct K g α x = 0 from Subtype.ext (by
          change x.1 * factor K g = 0
          rw [hg, mul_zero])]
        exact zero_mem _
      · rw [if_pos]
        · exact Submodule.mem_top
        · match g with
          | .mult L h =>
            have hL : L.length = 3 := by
              by_contra hL
              exact hg (if_neg hL)
            simp [OperationDisc.toDisc, Disc.deg, hL]
          | .unit a => rfl
    · obtain rfl := eq_zero_of_mem K hp hx
      rw [map_zero]
      exact zero_mem _
  d_act g α x := by
    have hb : (relationFunctor K (· ≤ ·)).discBoundary (OperationDisc.extend (preorderAct K))
        g.toDisc α = 0 := by
      match g with
      | .mult L h =>
        exact (congrArg Neg.neg (preorder_relationSum K L _ α)).trans neg_zero
      | .unit a => rfl
    rw [hb]
    change (0 : value K (· ≤ ·) (α ++ g.toDisc.target)) = (g.toDisc.deg 0).negOnePow •
      preorderAct K g α (0 : value K (· ≤ ·) (α ++ g.toDisc.source)) + 0
    rw [map_zero, smul_zero, add_zero]
  act_perm _ _ _ _ _ := rfl
  act_comparison g γ α {p x} y hx := by
    change value K (· ≤ ·) γ at x
    change value K (· ≤ ·) (α ++ g.toDisc.source) at y
    by_cases hp : p = 0
    · subst hp
      rw [zero_mul, Int.negOnePow_zero, one_smul]
      exact Subtype.ext (mul_assoc x.1 y.1 (factor K g)).symm
    · obtain rfl := eq_zero_of_mem K hp hx
      simp
  act_act g h α x := by
    refine Subtype.ext ?_
    have : (x.1 * factor K g) * factor K h =
        ((g.toDisc.deg 0 * h.toDisc.deg 0).negOnePow : ℤ) • ((x.1 * factor K h) * factor K g) := by
      cases g <;> cases h <;> simp [factor, OperationDisc.toDisc, Disc.deg]
      all_goals split_ifs <;> simp_all
    match g, h with
    | .mult L _, .mult M _ => exact this
    | .mult L _, .unit b => exact this
    | .unit a, .mult M _ => exact this
    | .unit a, .unit b => exact this
  mult_unit_right a b α x := Subtype.ext (by
    change (x.1 * 1) * 1 = x.1
    simp)
  mult_unit_left a b α x := Subtype.ext (by
    change (x.1 * 1) * 1 = x.1
    simp)
  mult_unit_higher L h4 i hi e α x := Subtype.ext (by
    change (x.1 * 1) * (if L.length = 3 then 1 else 0) = 0
    simp [show L.length ≠ 3 by omega])

/-- The complex of an interval that goes upwards is the ground ring. -/
def preorderEquiv {a b : Λ} (h : a ≤ b) : (preorder K Λ).obj [(a, b)] ≃ₗ[K] K :=
  LinearEquiv.ofBijective (value K (· ≤ ·) [(a, b)]).subtype ⟨Subtype.val_injective, fun x =>
    ⟨⟨x, fun h' => (h' fun p hp => by obtain rfl := List.mem_singleton.1 hp; exact h).elim⟩, rfl⟩⟩

/-- The complex of any other interval is zero. -/
theorem subsingleton_preorder {a b : Λ} (h : ¬ a ≤ b) :
    Subsingleton ((preorder K Λ).obj [(a, b)]) :=
  ⟨fun x y => Subtype.ext ((x.2 fun h' => h (h' _ (List.mem_singleton_self _))).trans
      (y.2 fun h' => h (h' _ (List.mem_singleton_self _))).symm)⟩

/-- Not every extended A∞ category is beneath an extended Calabi–Yau A∞ category: where `a < b` the
morphisms from `a` to `b` are dual to no morphisms. -/
theorem underlying_ne_preorder [Nontrivial K] {a b : Λ} (h : a < b) {dim : ℤ}
    (Ψ : UnitalExtendedCalabiYau.{w, u, w} K Λ dim) :
    underlyingExtendedAInfinityCategory Ψ ≠ preorder K Λ := by
  intro e
  have e' : Ψ.toIntervalFunctor = relationFunctor K (· ≤ ·) :=
    congrArg ExtendedAInfinityCategory.toIntervalFunctor e
  clear e
  obtain ⟨F, act, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := Ψ
  obtain rfl : F = relationFunctor K (· ≤ ·) := e'
  have hs (y : value K (· ≤ ·) (([] ++ [(a, b)]) ++ [(b, a), (a, b)])) : y = 0 :=
    Subtype.ext (y.2 fun h' => h.not_ge (h' (b, a) (by simp)))
  let x : value K (· ≤ ·) ([] ++ [(a, b)]) :=
    ⟨1, fun h' => (h' fun p hp => by obtain rfl := List.mem_singleton.1 hp; exact h.le).elim⟩
  have hx := h10 a b [] x
  have h0 : x = 0 := by
    refine hx.symm.trans ?_
    refine (congrArg _ (congrArg _ (congrArg _ (hs _)))).trans ?_
    erw [map_zero, map_zero]
  exact one_ne_zero (congrArg Subtype.val h0)

end Preorder

/-! ### A category with contractible parts -/

section Thickened

variable {Λ : Type u}

variable (Λ) in
/-- The rationals with a contractible ideal adjoined, at every sequence of intervals. -/
abbrev thickened : ExtendedAInfinityCategory.{0, u, 0} ℚ Λ :=
  underlyingExtendedAInfinityCategory (Thickening.thickened Λ)

/-- The complex of two intervals need not be the tensor product of those of the single intervals:
here the comparison map, bijective in homology, is not injective. -/
theorem not_injective_comparison (p q : Λ × Λ) :
    ¬ Function.Injective ((thickened Λ).comparison [p] [q]) := fun h => by
  have h' : Function.Injective (TensorProduct.lift OnePoint.tripleMul) := h
  have := LinearMap.finrank_le_finrank_of_injective h'
  simp at this

end Thickened

end

end ComplementaryLemmas.ExtendedAInfinitySanity
