import Canon.RepresentationTheory.FiniteReductive.HarishChandraSeries
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The sign character of the torus of SL(2, 3)

The split torus of `SL(2, 3)` is `{1, -1}`. Its character `-1 ↦ -1` is induced along the upper
unitriangular matrices, and extended to the monomial matrices by the value `i` at
`n = [[0, 1], [-1, 0]]`. The operator `B` of `n` on the induced representation satisfies
`B² = 1 / 3`, without a linear term.
-/

noncomputable section

open Matrix

namespace ComplementaryLemmas.SignSeries

/-- The group `SL(2, 3)`. -/
abbrev SLTwoThree : Type := SpecialLinearGroup (Fin 2) (ZMod 3)

/-- The matrix with the rows `1, t` and `0, 1`. -/
def upper (t : ZMod 3) : SLTwoThree :=
  ⟨!![1, t; 0, 1], by simp⟩

/-- The matrix with the rows `0, 1` and `-1, 0`. -/
def weyl : SLTwoThree :=
  ⟨!![0, 1; -1, 0], by simp⟩

theorem upper_mul (s t : ZMod 3) : upper s * upper t = upper (s + t) := by
  revert s t; decide

theorem upper_injective : Function.Injective upper := by
  unfold Function.Injective; decide

theorem weyl_mul_weyl : weyl * weyl = -1 := by decide

/-- The upper unitriangular matrices. -/
def unipotent : Subgroup SLTwoThree where
  carrier := Set.range upper
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, (upper_mul s t).symm⟩
  one_mem' := ⟨0, by decide⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    exact ⟨-t, by revert t; decide⟩

/-- The split torus `{1, -1}`. -/
def torus : Subgroup SLTwoThree where
  carrier := {1, -1}
  mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := Or.inl rfl
  inv_mem' := by rintro _ (rfl | rfl) <;> simp

/-- The group of monomial matrices, which has four elements. -/
def monomial : Subgroup SLTwoThree :=
  Subgroup.zpowers weyl

theorem torus_le_monomial : torus ≤ monomial := by
  rintro _ (rfl | rfl)
  · exact one_mem _
  · rw [← weyl_mul_weyl]
    exact mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)

theorem entries_of_mem_monomial {g : SLTwoThree} (hg : g ∈ monomial) :
    g.1 1 0 = -g.1 0 1 ∧ g.1 1 1 = g.1 0 0 := by
  obtain ⟨k, rfl⟩ := hg
  have h : (weyl ^ k).1 * weyl.1 = weyl.1 * (weyl ^ k).1 :=
    congrArg Subtype.val ((Commute.refl weyl).zpow_left k).eq
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  change (weyl ^ k).1 1 0 = -(weyl ^ k).1 0 1 ∧ (weyl ^ k).1 1 1 = (weyl ^ k).1 0 0
  generalize (weyl ^ k).1 = w at *
  constructor
  · simpa [weyl, mul_apply, Fin.sum_univ_two] using h0.symm
  · simpa [weyl, mul_apply, Fin.sum_univ_two] using h1.symm

/-- The character of order four of the monomial matrices, with the value `i` at `n`. -/
def quartic : monomial →* ℂ where
  toFun g := (ZMod.valMinAbs (g.1.1 0 0) : ℂ) + (ZMod.valMinAbs (g.1.1 0 1) : ℂ) * Complex.I
  map_one' := by
    have h : ZMod.valMinAbs (1 : ZMod 3) = 1 := by decide
    simp [h]
  map_mul' := by
    have key : ∀ a b c d : ZMod 3, a * a + b * b = 1 → c * c + d * d = 1 →
        (a * c - b * d).valMinAbs = a.valMinAbs * c.valMinAbs - b.valMinAbs * d.valMinAbs ∧
        (a * d + b * c).valMinAbs = a.valMinAbs * d.valMinAbs + b.valMinAbs * c.valMinAbs := by
      decide
    rintro ⟨⟨g, hg'⟩, hg⟩ ⟨⟨h, hh'⟩, hh⟩
    obtain ⟨hg0, hg1⟩ := entries_of_mem_monomial hg
    obtain ⟨hh0, hh1⟩ := entries_of_mem_monomial hh
    dsimp only at hg0 hg1 hh0 hh1
    rw [det_fin_two, hg0, hg1] at hg'
    rw [det_fin_two, hh0, hh1] at hh'
    obtain ⟨k1, k2⟩ := key (g 0 0) (g 0 1) (h 0 0) (h 0 1) (by linear_combination hg')
      (by linear_combination hh')
    have e0 : (g * h) 0 0 = g 0 0 * h 0 0 - g 0 1 * h 0 1 := by
      rw [mul_apply, Fin.sum_univ_two, hh0]; ring
    have e1 : (g * h) 0 1 = g 0 0 * h 0 1 + g 0 1 * h 0 0 := by
      rw [mul_apply, Fin.sum_univ_two, hh1]
    change (ZMod.valMinAbs ((g * h) 0 0) : ℂ) + (ZMod.valMinAbs ((g * h) 0 1) : ℂ) * Complex.I = _
    rw [e0, e1, k1, k2]
    push_cast
    linear_combination -(ZMod.valMinAbs (g 0 1) : ℂ) * (ZMod.valMinAbs (h 0 1) : ℂ) * Complex.I_sq

/-- The extension of the sign character to the monomial matrices, with the value `i` at `n`. -/
def extension : Representation ℂ monomial ℂ :=
  (Algebra.lmul ℂ ℂ).toMonoidHom.comp quartic

/-- The character of the torus with the value `-1` at `-1`. -/
def sign : Representation ℂ torus ℂ :=
  extension.comp (Subgroup.inclusion torus_le_monomial)

/-- The element `-1` of the torus. -/
def negOne : torus :=
  ⟨-1, Or.inr rfl⟩

/-- The element `n` of the group of monomial matrices. -/
def simple : monomial :=
  ⟨weyl, Subgroup.mem_zpowers _⟩

theorem sign_negOne (z : ℂ) : sign negOne z = -z := by
  have h : ZMod.valMinAbs (-1 : ZMod 3) = -1 := by decide
  simp [sign, extension, quartic, negOne, h]

theorem extension_simple (z : ℂ) : extension simple z = Complex.I * z := by
  have h : ZMod.valMinAbs (1 : ZMod 3) = 1 := by decide
  simp [extension, quartic, simple, weyl, h]

/-- The upper unitriangular matrices by their upper right entry. -/
def unipotentEquiv : ZMod 3 ≃ unipotent :=
  Equiv.ofInjective upper upper_injective

theorem coe_unipotentEquiv (t : ZMod 3) : (unipotentEquiv t : SLTwoThree) = upper t := rfl

/-- The index of `n` is the number of upper unitriangular matrices. -/
theorem unipotentIndex_weyl : Subgroup.unipotentIndex unipotent weyl weyl = 3 := by
  have h : (MulAut.conj (weyl * weyl)⁻¹).toMonoidHom = MonoidHom.id SLTwoThree := by
    rw [weyl_mul_weyl]
    ext1 g
    simp
  rw [Subgroup.unipotentIndex, h, Subgroup.map_id, inf_idem, ← Nat.card_congr unipotentEquiv,
    Nat.card_zmod]

theorem basisEndo_apply [Fintype unipotent] (f : SLTwoThree → ℂ) (x : SLTwoThree) :
    Representation.harishChandraBasisEndo extension unipotent simple f x =
      Complex.I / 3 * (f (weyl⁻¹ * upper 0 * x) + f (weyl⁻¹ * upper 1 * x) +
        f (weyl⁻¹ * upper 2 * x)) := by
  have h : Fintype.card unipotent = 3 := by
    rw [← Fintype.card_congr unipotentEquiv, ZMod.card]
  simp only [Representation.harishChandraBasisEndo, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, extension_simple, h]
  rw [← unipotentEquiv.sum_comp, show ∀ F : ZMod 3 → ℂ, ∑ t, F t = F 0 + F 1 + F 2 from
    Fin.sum_univ_three]
  simp only [coe_unipotentEquiv, simple, smul_eq_mul, Nat.cast_ofNat]
  ring

theorem weyl_inv_mul_upper_zero (s : ZMod 3) :
    weyl⁻¹ * upper 0 * (weyl⁻¹ * upper s) = -upper s := by
  revert s; decide

theorem weyl_inv_mul_upper_one (s : ZMod 3) :
    weyl⁻¹ * upper 1 * (weyl⁻¹ * upper s) = upper 2 * (weyl⁻¹ * upper (2 + s)) := by
  revert s; decide

theorem weyl_inv_mul_upper_two (s : ZMod 3) :
    weyl⁻¹ * upper 2 * (weyl⁻¹ * upper s) = -(upper 1 * (weyl⁻¹ * upper (1 + s))) := by
  revert s; decide

/-- The operator of `n` on the induced representation has the square `1 / 3`. -/
theorem basisEndo_basisEndo [Fintype unipotent] {f : SLTwoThree → ℂ}
    (hf : f ∈ Representation.harishChandraInduced sign unipotent) :
    Representation.harishChandraBasisEndo extension unipotent simple
      (Representation.harishChandraBasisEndo extension unipotent simple f) = (1 / 3 : ℂ) • f := by
  have hneg (x : SLTwoThree) : f (-x) = -f x := by
    rw [← sign_negOne, ← hf.2, negOne, neg_one_mul]
  have hup (t : ZMod 3) (x : SLTwoThree) : f (upper t * x) = f x :=
    hf.1 _ ⟨t, rfl⟩ x
  have h0 (s : ZMod 3) (x : SLTwoThree) :
      f (weyl⁻¹ * upper 0 * (weyl⁻¹ * upper s * x)) = -f x := by
    rw [← mul_assoc, weyl_inv_mul_upper_zero, neg_mul, hneg, hup]
  have h1 (s : ZMod 3) (x : SLTwoThree) :
      f (weyl⁻¹ * upper 1 * (weyl⁻¹ * upper s * x)) = f (weyl⁻¹ * upper (2 + s) * x) := by
    rw [← mul_assoc, weyl_inv_mul_upper_one, mul_assoc, hup]
  have h2 (s : ZMod 3) (x : SLTwoThree) :
      f (weyl⁻¹ * upper 2 * (weyl⁻¹ * upper s * x)) = -f (weyl⁻¹ * upper (1 + s) * x) := by
    rw [← mul_assoc, weyl_inv_mul_upper_two, neg_mul, hneg, mul_assoc, hup]
  have e1 : (2 + 2 : ZMod 3) = 1 := by decide
  have e2 : (2 + 1 : ZMod 3) = 0 := by decide
  have e3 : (1 + 2 : ZMod 3) = 0 := by decide
  have e4 : (1 + 1 : ZMod 3) = 2 := by decide
  ext x
  simp only [basisEndo_apply, Pi.smul_apply, smul_eq_mul, h0, h1, h2, add_zero, e1, e2, e3, e4]
  linear_combination -(1 / 3 : ℂ) * f x * Complex.I_sq

theorem upper_mul_apply_one (t : ZMod 3) (x : SLTwoThree) (j : Fin 2) :
    (upper t * x).1 1 j = x.1 1 j := by
  change ((upper t).1 * x.1) 1 j = _
  simp [upper, mul_apply, Fin.sum_univ_two]

/-- The induced representation of the sign character is not zero. -/
theorem harishChandraInduced_sign_ne_bot :
    Representation.harishChandraInduced sign unipotent ≠ ⊥ := by
  let f : SLTwoThree → ℂ := fun x ↦ if x.1 1 0 = 0 then (ZMod.valMinAbs (x.1 1 1) : ℂ) else 0
  have hf : f ∈ Representation.harishChandraInduced sign unipotent := by
    constructor
    · rintro _ ⟨t, rfl⟩ x
      simp only [f, upper_mul_apply_one]
    · rintro ⟨_, rfl | rfl⟩ x
      · rw [one_mul, show (⟨1, Or.inl rfl⟩ : torus) = 1 from rfl, map_one, Module.End.one_apply]
      · have h : ∀ a : ZMod 3, (-a).valMinAbs = -a.valMinAbs := by decide
        rw [neg_one_mul, show (⟨-1, Or.inr rfl⟩ : torus) = negOne from rfl, sign_negOne]
        by_cases hx : x.1 1 0 = 0 <;> simp [f, h, hx]
  intro h
  rw [h, Submodule.mem_bot] at hf
  have h1 := congrFun hf 1
  simp [f] at h1

end ComplementaryLemmas.SignSeries
