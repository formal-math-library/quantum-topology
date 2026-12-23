import Canon.GroupTheory.BiOrderableGroup
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Canon.Models.KleinBottleLex
import Canon.Topology.Knot.Braid.SigmaRelations

namespace BiOrderableGroupSanity

open Group Multiplicative

/-- A bi-orderable group is left-orderable: the source's bi-orderable groups are ⸤the more special⸥
flavour of left-orderable ones (pdf p. 8).
See more: Clay–Rolfsen, Ordered groups and topology, §1.1, unnumbered (pdf p. 8, printed p. 1).
Catalogue: qt-def-bi-orderable-group. -/
theorem isLeftOrderable_of_isBiOrderable {G : Type*} [Group G] (h : IsBiOrderable G) :
    IsLeftOrderable G :=
  let ⟨r, hr⟩ := h
  ⟨r, hr.1⟩

/-- The source's Problem 1.1 (3): a left ordering is a bi-ordering exactly when it is invariant
under conjugation, that is, `r g h` implies `r (f * g * f⁻¹) (f * h * f⁻¹)`.
See more: Clay–Rolfsen, Ordered groups and topology, Problem 1.1 (3) (pdf p. 8, printed p. 1).
Catalogue: qt-def-bi-orderable-group. -/
theorem isBiOrdering_iff_conj {G : Type*} [Group G] (r : G → G → Prop) :
    IsBiOrdering r ↔
      IsLeftOrdering r ∧ ∀ f g h : G, r g h → r (f * g * f⁻¹) (f * h * f⁻¹) := by
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨hl, fun f g h hgh => hr f⁻¹ _ _ (hl.2 f g h hgh)⟩
  · rintro ⟨hl, hc⟩
    refine ⟨hl, fun f g h hgh => ?_⟩
    have h1 := hl.2 f _ _ (hc f⁻¹ g h hgh)
    simpa only [inv_inv, mul_assoc, mul_inv_cancel_left] using h1

/-- The opposite of a bi-ordering is a bi-ordering: reversing the order of a bi-ordering again
gives a bi-ordering, as remarked in the source.
See more: Clay–Rolfsen, Ordered groups and topology, §1.1, unnumbered (pdf p. 8, printed p. 1).
Catalogue: qt-def-bi-orderable-group. -/
theorem isBiOrdering_flip {G : Type*} [Group G] {r : G → G → Prop} (h : IsBiOrdering r) :
    IsBiOrdering (flip r) := by
  obtain ⟨⟨ho, hl⟩, hr⟩ := h
  refine ⟨⟨{ trichotomous := ?_, irrefl := ?_, trans := ?_ }, ?_⟩, ?_⟩
  · intro a b hab hba
    exact ho.trichotomous a b hba hab
  · intro a ha
    exact ho.irrefl a ha
  · intro a b c hab hbc
    exact ho.trans _ _ _ hbc hab
  · intro f g h hgh
    exact hl f h g hgh
  · intro f g h hgh
    exact hr f h g hgh

/-- A group with an element `g ≠ 1` with `g * g = 1` is not bi-orderable: the argument of the
source's Example 1.5 for `-1` among the nonzero reals.
See more: Clay–Rolfsen, Ordered groups and topology, Example 1.5 (pdf p. 9, printed p. 2).
Catalogue: qt-def-bi-orderable-group. -/
theorem not_isBiOrderable_of_mul_self_eq_one {G : Type*} [Group G] (g : G) (hg : g ≠ 1)
    (hgg : g * g = 1) : ¬ IsBiOrderable G := by
  rintro ⟨r, ⟨ho, -⟩, hright⟩
  by_cases h1 : r 1 g
  · have h' := hright g 1 g h1
    rw [one_mul, hgg] at h'
    exact ho.irrefl _ (ho.trans _ _ _ h1 h')
  by_cases h2 : r g 1
  · have h' := hright g g 1 h2
    rw [one_mul, hgg] at h'
    exact ho.irrefl _ (ho.trans _ _ _ h2 h')
  exact hg (ho.trichotomous 1 g h1 h2).symm

/-- A group with an element `y ≠ 1` conjugate to its inverse (`x * y * x⁻¹ = y⁻¹`) is not
bi-orderable: this is the source's short argument against bi-orderability of the braid groups
(§7.1, pdf p. 83), deduced here from Problem 1.1 (3).
See more: Clay–Rolfsen, Ordered groups and topology, §7.1, prose (pdf p. 83).
Catalogue: qt-def-bi-orderable-group. -/
theorem not_isBiOrderable_of_conj_eq_inv {G : Type*} [Group G] (x y : G) (hy : y ≠ 1)
    (hxy : x * y * x⁻¹ = y⁻¹) : ¬ IsBiOrderable G := by
  rintro ⟨r, hr⟩
  obtain ⟨hl, hc⟩ := (isBiOrdering_iff_conj r).1 hr
  have key : ∀ z : G, x * z * x⁻¹ = z⁻¹ → ¬ r 1 z := by
    intro z hz h
    have h1 := hc x 1 z h
    rw [mul_one, mul_inv_cancel, hz] at h1
    have h2 := hl.2 z⁻¹ 1 z h
    rw [mul_one, inv_mul_cancel] at h2
    exact hl.1.irrefl _ (hl.1.trans _ _ _ h1 h2)
  have hinv : x * y⁻¹ * x⁻¹ = y⁻¹⁻¹ := by
    calc x * y⁻¹ * x⁻¹ = (x * y * x⁻¹)⁻¹ := by group
      _ = y⁻¹⁻¹ := by rw [hxy]
  by_cases h1 : r 1 y
  · exact key y hxy h1
  by_cases h2 : r y 1
  · have h' := hl.2 y⁻¹ y 1 h2
    rw [inv_mul_cancel, mul_one] at h'
    exact key y⁻¹ hinv h'
  exact hy (hl.1.trichotomous 1 y h1 h2).symm

/-- The usual order of `ℤ` is a bi-ordering of `Multiplicative ℤ`: the source's Example 1.5.
See more: Clay–Rolfsen, Ordered groups and topology, Example 1.5 (pdf p. 9, printed p. 2).
Catalogue: qt-def-bi-orderable-group. -/
theorem isBiOrdering_intLT :
    IsBiOrdering (fun a b : Multiplicative ℤ => a.toAdd < b.toAdd) := by
  refine ⟨⟨{ trichotomous := ?_, irrefl := ?_, trans := ?_ }, ?_⟩, ?_⟩
  · intro a b hab hba
    apply Multiplicative.toAdd.injective
    omega
  · intro a h
    omega
  · intro a b c hab hbc
    omega
  · intro f g h hgh
    simp only [toAdd_mul] at hgh ⊢
    omega
  · intro f g h hgh
    simp only [toAdd_mul] at hgh ⊢
    omega

/-- `ℤ` is bi-orderable (the source's Example 1.5).
See more: Clay–Rolfsen, Ordered groups and topology, Example 1.5 (pdf p. 9, printed p. 2).
Catalogue: qt-def-bi-orderable-group. -/
theorem isBiOrderable_int : IsBiOrderable (Multiplicative ℤ) :=
  ⟨_, isBiOrdering_intLT⟩

/-- `ℤ` carries a second bi-ordering, the opposite of its usual order, and it is not the usual
one: a group may carry more than one bi-ordering, so the ordering is data beside the group.
See more: Clay–Rolfsen, Ordered groups and topology, §1.1, unnumbered (pdf p. 8, printed p. 1).
Catalogue: qt-def-bi-orderable-group. -/
theorem isBiOrdering_intGT :
    IsBiOrdering (fun a b : Multiplicative ℤ => b.toAdd < a.toAdd) ∧
      (fun a b : Multiplicative ℤ => b.toAdd < a.toAdd) ≠
        (fun a b : Multiplicative ℤ => a.toAdd < b.toAdd) := by
  refine ⟨isBiOrdering_flip isBiOrdering_intLT, fun h => ?_⟩
  have h' := congrFun (congrFun h (ofAdd 1)) (ofAdd 0)
  simp at h'

/-- `≤` on `ℤ` is not irreflexive, so it is not a
bi-ordering: the source's ⸤total ordering⸥ is the strict one of the sentences before it.
See more: Clay–Rolfsen, Ordered groups and topology, §1.1, unnumbered (pdf p. 8, printed p. 1).
Catalogue: qt-def-bi-orderable-group. -/
theorem not_isBiOrdering_le_int :
    ¬ IsBiOrdering (fun a b : Multiplicative ℤ => a.toAdd ≤ b.toAdd) := by
  rintro ⟨⟨h, -⟩, -⟩
  exact h.irrefl 1 le_rfl

/-- The trivial group is bi-orderable, by the empty relation (degenerate: every clause holds
vacuously on one element); the source's definition does not exclude it.
See more: Clay–Rolfsen, Ordered groups and topology, §1.1, unnumbered (pdf p. 8, printed p. 1).
Catalogue: qt-def-bi-orderable-group. -/
theorem isBiOrderable_punit : IsBiOrderable PUnit := by
  refine ⟨fun _ _ => False, ⟨{ trichotomous := ?_, irrefl := ?_, trans := ?_ }, ?_⟩, ?_⟩
  · intro a b _ _
    rfl
  · intro _ h
    exact h
  · intro _ _ _ h _
    exact h
  · intro _ _ _ h
    exact h
  · intro _ _ _ h
    exact h

/-- The multiplicative group of nonzero reals is not bi-orderable: the source's Example 1.5.
The proof uses the element `-1`, which is not `1` but whose square is `1`.
See more: Clay–Rolfsen, Ordered groups and topology, Example 1.5 (pdf p. 9, printed p. 2).
Catalogue: qt-def-bi-orderable-group. -/
theorem not_isBiOrderable_units_real : ¬ IsBiOrderable ℝˣ := by
  refine not_isBiOrderable_of_mul_self_eq_one (-1) ?_ (by simp)
  intro h
  have h' := congrArg Units.val h
  norm_num at h'

/-- The order `g⁻¹ * h ∈ P` of a positive cone `P` is a left ordering (the source's Theorem 1.24,
one direction), used for the Klein bottle group below.
See more: Clay–Rolfsen, Ordered groups and topology, Theorem 1.24 and its proof (pdf p. 12,
printed p. 5).
Catalogue: qt-def-bi-orderable-group. -/
theorem isLeftOrdering_coneOrder {G : Type*} [Group G] {P : Set G} (hP : IsPositiveCone P) :
    IsLeftOrdering (ConeOrder P) := by
  obtain ⟨hmul, h1, hinv, htot⟩ := hP
  refine ⟨{ trichotomous := ?_, irrefl := ?_, trans := ?_ }, ?_⟩
  · intro g h hgh hhg
    simp only [coneOrder_iff] at hgh hhg
    rcases htot (g⁻¹ * h) with e | e | e
    · exact inv_mul_eq_one.mp e
    · exact absurd e hgh
    · exact absurd (by simpa only [mul_inv_rev, inv_inv] using e) hhg
  · intro g hg
    simp only [coneOrder_iff, inv_mul_cancel] at hg
    exact h1 hg
  · intro a b c hab hbc
    simp only [coneOrder_iff] at hab hbc ⊢
    simpa only [mul_assoc, mul_inv_cancel_left] using hmul _ hab _ hbc
  · intro f g h hgh
    simp only [coneOrder_iff] at hgh ⊢
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hgh

/-- The lexicographic cone of the Klein bottle group `ℤ ⋊ ℤ`, second coordinate first, is a
positive cone (the source's Example 1.28 for the group of Example 1.9).
See more: Clay–Rolfsen, Ordered groups and topology, Example 1.28 (pdf p. 13).
Catalogue: qt-def-bi-orderable-group. -/
theorem isPositiveCone_klein :
    IsPositiveCone {x : SemidirectProduct (Multiplicative ℤ) (Multiplicative ℤ)
      (zpowersHom (MulAut (Multiplicative ℤ)) (MulEquiv.inv (Multiplicative ℤ))) |
      0 < x.right.toAdd ∨ (x.right = 1 ∧ 0 < x.left.toAdd)} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro a (ha | ⟨ha1, ha⟩) b (hb | ⟨hb1, hb⟩)
    · exact Or.inl (by simp only [SemidirectProduct.mul_right, toAdd_mul]; omega)
    · exact Or.inl (by simp only [SemidirectProduct.mul_right, toAdd_mul, hb1, toAdd_one]; omega)
    · exact Or.inl (by simp only [SemidirectProduct.mul_right, toAdd_mul, ha1, toAdd_one]; omega)
    · refine Or.inr ⟨by simp only [SemidirectProduct.mul_right, ha1, hb1, mul_one], ?_⟩
      simp only [SemidirectProduct.mul_left, ha1, map_one, MulAut.one_apply, toAdd_mul]
      omega
  · simp only [Set.mem_ofPred_eq, SemidirectProduct.one_right, toAdd_one, lt_self_iff_false,
      SemidirectProduct.one_left, and_false, or_self, not_false_eq_true]
  · rintro g (hg | ⟨hg1, hg⟩) (h | ⟨h1, h⟩)
    · simp only [SemidirectProduct.inv_right, toAdd_inv] at h; omega
    · simp only [SemidirectProduct.inv_right, inv_eq_one] at h1; simp only [h1, toAdd_one,
        lt_self_iff_false] at hg
    · simp only [SemidirectProduct.inv_right, hg1, inv_one, toAdd_one, lt_self_iff_false] at h
    · simp only [SemidirectProduct.inv_left, hg1, inv_one, map_one, MulAut.one_apply,
        toAdd_inv] at h
      omega
  · intro g
    rcases lt_trichotomy g.right.toAdd 0 with h | h | h
    · refine Or.inr (Or.inr (Or.inl ?_))
      simp only [SemidirectProduct.inv_right, toAdd_inv]
      omega
    · have hr : g.right = 1 := toAdd.injective (by simpa only [toAdd_one, toAdd_eq_zero] using h)
      rcases lt_trichotomy g.left.toAdd 0 with k | k | k
      · refine Or.inr (Or.inr (Or.inr
          ⟨by simp only [SemidirectProduct.inv_right, hr, inv_one], ?_⟩))
        simp only [SemidirectProduct.inv_left, hr, inv_one, map_one, MulAut.one_apply, toAdd_inv]
        omega
      · exact Or.inl (SemidirectProduct.ext (toAdd.injective (by simpa only
          [SemidirectProduct.one_left, toAdd_one, toAdd_eq_zero] using k)) hr)
      · exact Or.inr (Or.inl (Or.inr ⟨hr, k⟩))
    · exact Or.inr (Or.inl (Or.inl h))

/-- The lexicographic order of the Klein bottle group is a left ordering but not a bi-ordering:
it is not invariant under conjugation (`t * a * t⁻¹ = a⁻¹` with `1 < a`), so by Problem 1.1 (3)
not right-invariant. A definition that asked left invariance alone would accept it.
See more: Clay–Rolfsen, Ordered groups and topology, Problem 1.1 (3) (pdf p. 8) and Example 1.28
(pdf p. 13).
Catalogue: qt-def-bi-orderable-group. -/
theorem isLeftOrdering_and_not_isBiOrdering_klein :
    IsLeftOrdering (ConeOrder {x : SemidirectProduct (Multiplicative ℤ) (Multiplicative ℤ)
      (zpowersHom (MulAut (Multiplicative ℤ)) (MulEquiv.inv (Multiplicative ℤ))) |
      0 < x.right.toAdd ∨ (x.right = 1 ∧ 0 < x.left.toAdd)}) ∧
    ¬ IsBiOrdering (ConeOrder {x : SemidirectProduct (Multiplicative ℤ) (Multiplicative ℤ)
      (zpowersHom (MulAut (Multiplicative ℤ)) (MulEquiv.inv (Multiplicative ℤ))) |
      0 < x.right.toAdd ∨ (x.right = 1 ∧ 0 < x.left.toAdd)}) := by
  refine ⟨isLeftOrdering_coneOrder isPositiveCone_klein, fun h => ?_⟩
  have hc := ((isBiOrdering_iff_conj _).1 h).2 (SemidirectProduct.inr (ofAdd 1)) 1
    (SemidirectProduct.inl (ofAdd 1))
    (by simpa only [coneOrder_iff, inv_one, one_mul] using KleinBottleLex.not_conj_mem_lexSdp.1)
  simp only [coneOrder_iff, mul_one, mul_inv_cancel, inv_one, one_mul] at hc
  exact KleinBottleLex.not_conj_mem_lexSdp.2 hc

/-- The Klein bottle group is left-orderable (the source's Problem 1.10, pdf p. 10) but not
bi-orderable (§2.3, pdf p. 28): it has an element conjugate to its own inverse,
`x y x⁻¹ = y⁻¹` with `y ≠ 1`, which rules out a bi-ordering. A definition of bi-orderable that
said left-orderable would fail here.
See more: Clay–Rolfsen, Ordered groups and topology, Problem 1.10 (pdf p. 10) and §2.3 (pdf p. 28).
Catalogue: qt-def-bi-orderable-group. -/
theorem isLeftOrderable_and_not_isBiOrderable_klein :
    IsLeftOrderable (SemidirectProduct (Multiplicative ℤ) (Multiplicative ℤ)
      (zpowersHom (MulAut (Multiplicative ℤ)) (MulEquiv.inv (Multiplicative ℤ)))) ∧
    ¬ IsBiOrderable (SemidirectProduct (Multiplicative ℤ) (Multiplicative ℤ)
      (zpowersHom (MulAut (Multiplicative ℤ)) (MulEquiv.inv (Multiplicative ℤ)))) := by
  refine ⟨⟨_, isLeftOrdering_coneOrder isPositiveCone_klein⟩, ?_⟩
  refine not_isBiOrderable_of_conj_eq_inv (SemidirectProduct.inr (ofAdd 1))
    (SemidirectProduct.inl (ofAdd 1)) ?_ ?_
  · intro h
    have h' := congrArg (fun x => x.left.toAdd) h
    simp at h'
  · ext <;> simp

/-- The braid group `B_3` is not bi-orderable. This is the source's §7.1 argument that braid
groups are not bi-orderable, here at `n = 3`: the braid `σ_1 σ_2 σ_1` conjugates
`σ_1 σ_2⁻¹` to its inverse, and `σ_1 σ_2⁻¹ ≠ 1` by its permutation.
See more: Clay–Rolfsen, Ordered groups and topology, §7.1, prose (pdf p. 83).
Catalogue: qt-def-bi-orderable-group. -/
theorem not_isBiOrderable_braidGroup_three : ¬ IsBiOrderable (BraidGroup 3) := by
  have hb := BraidGroup.sigma_braid_of_succ (n := 3) (0 : Fin 2) (1 : Fin 2) rfl
  refine not_isBiOrderable_of_conj_eq_inv
    (BraidGroup.sigma (0 : Fin 2) * BraidGroup.sigma (1 : Fin 2) * BraidGroup.sigma (0 : Fin 2))
    (BraidGroup.sigma (0 : Fin 2) * (BraidGroup.sigma (1 : Fin 2))⁻¹) ?_ ?_
  · intro h
    have h' := congrArg (BraidGroup.toPerm 3) h
    revert h'
    decide
  · set a := BraidGroup.sigma (n := 3) (0 : Fin 2)
    set b := BraidGroup.sigma (n := 3) (1 : Fin 2)
    have h1 : a * b * a * a = b * (a * b * a) := by
      calc a * b * a * a = b * a * b * a := by rw [hb]
        _ = b * (a * b * a) := by group
    have h2 : a * b * a * b = a * (a * b * a) := by
      calc a * b * a * b = a * (b * a * b) := by group
        _ = a * (a * b * a) := by rw [hb]
    calc a * b * a * (a * b⁻¹) * (a * b * a)⁻¹ = a * b * a * a * b⁻¹ * (a * b * a)⁻¹ := by
          group
      _ = b * (a * b * a) * b⁻¹ * (a * b * a)⁻¹ := by rw [h1]
      _ = b * (a⁻¹ * (a * (a * b * a))) * b⁻¹ * (a * b * a)⁻¹ := by group
      _ = b * (a⁻¹ * (a * b * a * b)) * b⁻¹ * (a * b * a)⁻¹ := by rw [h2]
      _ = (a * b⁻¹)⁻¹ := by group

end BiOrderableGroupSanity
