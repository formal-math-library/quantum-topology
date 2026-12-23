import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoCocharacter
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.StableRadical
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The action of `SL₂(q)` on the projective line

The finite group `SL₂(q)` acts doubly transitively on the `q + 1` points of the projective line over
the field with `q` elements.
-/

noncomputable section

open scoped MatrixGroups
open HopfAlgebra HopfAlgebra.SLTwo Matrix

namespace ComplementaryLemmas.SLTwoFrobenius

variable (k : Type) [Field k] (p f : ℕ) [Fact p.Prime] [CharP k p]

/-- The finite group `SL₂(q)` for `q = p ^ f`: the points of `SL₂` that Frobenius fixes. -/
abbrev finiteGroup : Subgroup (Points k (Coord k) k) :=
  (pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _)

/-- The projective line over the field with `q = p ^ f` elements: the points of the projective line
over `k` that Frobenius fixes. -/
def FiniteLine : Type := {c : OnePoint k // c.map (iterateFrobenius k p f) = c}

variable {k p f}

/-- The matrix of an element of `SL₂(q)` is fixed by Frobenius. -/
theorem map_symm_coe (g : finiteGroup k p f) :
    SpecialLinearGroup.map (iterateFrobenius k p f) ((pointsEquiv k k).symm g) =
      (pointsEquiv k k).symm g := by
  apply (pointsEquiv k k).injective
  rw [← pointsEnd_pointsEquiv, MulEquiv.apply_symm_apply]
  exact g.2

/-- An element of `SL₂(q)` from a matrix that Frobenius fixes. -/
def ofMatrix (g : SL(2, k)) (hg : SpecialLinearGroup.map (iterateFrobenius k p f) g = g) :
    finiteGroup k p f :=
  ⟨pointsEquiv k k g, (pointsEnd_pointsEquiv k p f g).trans (congrArg _ hg)⟩

open Classical in
instance : MulAction (finiteGroup k p f) (FiniteLine k p f) where
  smul g c := ⟨SpecialLinearGroup.toGL ((pointsEquiv k k).symm g) • c.1, by
    have h : GeneralLinearGroup.map (iterateFrobenius k p f)
        (SpecialLinearGroup.toGL ((pointsEquiv k k).symm g)) =
          SpecialLinearGroup.toGL ((pointsEquiv k k).symm g) := by
      nth_rw 2 [← map_symm_coe g]
      exact Units.ext (Matrix.ext fun i j => rfl)
    rw [OnePoint.map_smul, h, c.2]⟩
  one_smul c := Subtype.ext (by
    show SpecialLinearGroup.toGL ((pointsEquiv k k).symm 1) • c.1 = c.1
    rw [map_one, map_one, one_smul])
  mul_smul g h c := Subtype.ext (by
    show SpecialLinearGroup.toGL ((pointsEquiv k k).symm (g * h)) • c.1 =
      SpecialLinearGroup.toGL ((pointsEquiv k k).symm g) •
        SpecialLinearGroup.toGL ((pointsEquiv k k).symm h) • c.1
    rw [map_mul, map_mul, mul_smul])

open Classical in
/-- The action of a matrix on the projective line. -/
theorem coe_ofMatrix_smul {g : SL(2, k)}
    (hg : SpecialLinearGroup.map (iterateFrobenius k p f) g = g) (c : FiniteLine k p f) :
    (ofMatrix g hg • c).1 = SpecialLinearGroup.toGL g • c.1 := by
  show SpecialLinearGroup.toGL ((pointsEquiv k k).symm (pointsEquiv k k g)) • c.1 = _
  rw [MulEquiv.symm_apply_apply]

variable (k p f) in
/-- The point at infinity. -/
def FiniteLine.infty : FiniteLine k p f := ⟨.infty, rfl⟩

variable (k p f) in
/-- The point `0`. -/
def FiniteLine.zero : FiniteLine k p f := ⟨((0 : k) : OnePoint k), congrArg _ (map_zero _)⟩

/-- Two different points of the projective line are the images of `∞` and `0`. -/
theorem exists_smul_infty_and (a b : FiniteLine k p f) (hab : a ≠ b) :
    ∃ g : finiteGroup k p f, g • .infty k p f = a ∧ g • .zero k p f = b := by
  classical
  have key : ∀ {x y z w : k}, iterateFrobenius k p f x = x → iterateFrobenius k p f y = y →
      iterateFrobenius k p f z = z → iterateFrobenius k p f w = w → x * w - y * z = 1 →
        ∃ g : finiteGroup k p f,
          (g • FiniteLine.infty k p f).1 = (if z = 0 then .infty else ↑(x / z)) ∧
            (g • FiniteLine.zero k p f).1 = if w = 0 then .infty else ↑(y / w) :=
    fun {x y z w} hx hy hz hw h => by
      let g : SL(2, k) := ⟨!![x, y; z, w], by rw [det_fin_two_of, h]⟩
      have hg : SpecialLinearGroup.map (iterateFrobenius k p f) g = g := by
        refine Subtype.ext (Matrix.ext fun i j => ?_)
        fin_cases i <;> fin_cases j <;> assumption
      refine ⟨ofMatrix g hg, ?_, ?_⟩
      · rw [coe_ofMatrix_smul]
        exact OnePoint.smul_infty_eq_ite _
      · rw [coe_ofMatrix_smul]
        refine OnePoint.smul_some_eq_ite.trans ?_
        simp only [mul_zero, zero_add]
        rfl
  have hcoe : ∀ {x : k}, OnePoint.map (iterateFrobenius k p f) x = x →
      iterateFrobenius k p f x = x := fun h => OnePoint.coe_injective h
  have h0 := map_zero (iterateFrobenius k p f)
  have h1 := map_one (iterateFrobenius k p f)
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => exact (hab rfl).elim
    | coe b =>
      obtain ⟨g, hg, hg'⟩ := key h1 (hcoe hb) h0 h1 (by ring)
      exact ⟨g, Subtype.ext (by rw [hg, if_pos rfl]),
        Subtype.ext (by rw [hg', if_neg one_ne_zero, div_one])⟩
  | coe a =>
    induction b using OnePoint.rec with
    | infty =>
      obtain ⟨g, hg, hg'⟩ := key (hcoe ha) (show _ = -1 by rw [map_neg, h1]) h1 h0 (by ring)
      exact ⟨g, Subtype.ext (by rw [hg, if_neg one_ne_zero, div_one]),
        Subtype.ext (by rw [hg', if_pos rfl])⟩
    | coe b =>
      have hne : a - b ≠ 0 := fun h =>
        hab (Subtype.ext (congrArg (fun x : k => (x : OnePoint k)) (sub_eq_zero.1 h)))
      obtain ⟨g, hg, hg'⟩ := key (hcoe ha) (y := b * (a - b)⁻¹) (w := (a - b)⁻¹)
        (by rw [map_mul, map_inv₀, map_sub, hcoe ha, hcoe hb]) h1
        (by rw [map_inv₀, map_sub, hcoe ha, hcoe hb])
        (by rw [mul_one, ← sub_mul, mul_inv_cancel₀ hne])
      exact ⟨g, Subtype.ext (by rw [hg, if_neg one_ne_zero, div_one]),
        Subtype.ext (by
          rw [hg', if_neg (inv_ne_zero hne), mul_div_cancel_right₀ _ (inv_ne_zero hne)])⟩

/-- The action of `SL₂(q)` on the projective line is doubly transitive. -/
theorem exists_smul_eq_and (a b c d : FiniteLine k p f) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ g : finiteGroup k p f, g • a = c ∧ g • b = d := by
  obtain ⟨g, rfl, rfl⟩ := exists_smul_infty_and a b hab
  obtain ⟨h, rfl, rfl⟩ := exists_smul_infty_and c d hcd
  exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul], by rw [mul_smul, inv_smul_smul]⟩

instance : MulAction.IsPretransitive (finiteGroup k p f) (FiniteLine k p f) where
  exists_smul_eq a b := by
    by_cases h : a = b
    · exact ⟨1, (one_smul _ a).trans h⟩
    · exact (exists_smul_eq_and a b b a h (Ne.symm h)).imp fun g hg => hg.1

variable [IsAlgClosed k] (hf : 1 ≤ f)

include hf

/-- The number of elements of `k` that Frobenius fixes. -/
theorem card_fixed : Nat.card {x : k // iterateFrobenius k p f x = x} = p ^ f := by
  have hq : 1 < p ^ f := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_))
    (card_add_mul_pow_eq hq (by rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)])
      (one_ne_zero (α := k)) 0)
  rw [zero_add, one_mul, iterateFrobenius_def]

theorem finite_fixed : Finite {x : k // iterateFrobenius k p f x = x} :=
  Nat.finite_of_card_ne_zero (by
    rw [card_fixed hf]
    exact pow_ne_zero f (Fact.out : p.Prime).ne_zero)

variable (k p f)

/-- The group `SL₂(q)` is finite. -/
theorem finite_finiteGroup : Finite (finiteGroup k p f) := by
  have := finite_fixed (k := k) (p := p) hf
  refine Finite.of_injective (β := Fin 2 → Fin 2 → {x : k // iterateFrobenius k p f x = x})
    (fun g i j => ⟨((pointsEquiv k k).symm g).1 i j, ?_⟩) fun g h hgh => ?_
  · exact congrFun (congrFun (congrArg Subtype.val (map_symm_coe g)) i) j
  · refine Subtype.ext ((pointsEquiv k k).symm.injective (Subtype.ext (Matrix.ext fun i j => ?_)))
    exact congrArg Subtype.val (congrFun (congrFun hgh i) j)

/-- The projective line over the field with `q` elements has `q + 1` points. -/
theorem card_finiteLine : Nat.card (FiniteLine k p f) = p ^ f + 1 := by
  have := finite_fixed (k := k) (p := p) hf
  rw [← card_fixed (k := k) hf, ← Finite.card_option]
  refine (Nat.card_eq_of_bijective (fun c : Option {x : k // iterateFrobenius k p f x = x} =>
    (c.elim (.infty k p f) fun x => ⟨x.1, congrArg _ x.2⟩ : FiniteLine k p f)) ⟨?_, ?_⟩).symm
  · rintro (_ | x) (_ | y) h
    · rfl
    · exact (OnePoint.infty_ne_coe _ (congrArg Subtype.val h)).elim
    · exact (OnePoint.coe_ne_infty _ (congrArg Subtype.val h)).elim
    · exact congrArg some (Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val h)))
  · rintro ⟨c, hc⟩
    induction c using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe x => exact ⟨some ⟨x, OnePoint.coe_injective hc⟩, rfl⟩

theorem finite_finiteLine : Finite (FiniteLine k p f) :=
  Nat.finite_of_card_ne_zero (by rw [card_finiteLine k p f hf]; omega)

end ComplementaryLemmas.SLTwoFrobenius
