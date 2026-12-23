/-
Categorical groups of cocycles, as models.
-/
import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Canon.Lemmas.CategoricalGroup.Obstruction
import Mathlib.Data.ZMod.Basic

/-!
# The categorical group of a 3-cocycle, and one with a non-trivial associator

`GrCategory ρ ω` is a categorical group in which conjugation is `ρ` and the discrepancy of the
standard family is `ω`.  For the standard cocycle of `ℤ/3` with values in `ℤ/3` neither the
discrepancy of any family nor its square is a coboundary.
-/

noncomputable section

namespace CategoryTheory.GrCategoryModel

open MonoidalCategory groupCohomology IsCategoricalGroup TensorCat
  TensorCat.DeltaCategory

attribute [local instance] commGroupAutUnit

section GrCategory

variable {Γ A : Type} [Group Γ] [CommGroup A] (ρ : Γ →* MulAut A) (ω : Γ × Γ × Γ → A)
  [Fact (letI := MulAction.compHom A ρ; IsMulActionCocycle₃ ω)]

/-- The object of degree `g`. -/
def obj (g : Γ) : GrCategory ρ ω :=
  of g

/-- Isomorphism between equal degrees with the scalar `1`. -/
def unitIsoOfEq {X Y : GrCategory ρ ω} (h : X.as = Y.as) : X ≅ Y :=
  ⟨homMk h 1, homMk h.symm 1, hom_ext (mul_one 1), hom_ext (mul_one 1)⟩

/-- A real example: `C_Γ^ω(A)` is a categorical group. -/
instance isCategoricalGroup_grCategory : IsCategoricalGroup (GrCategory ρ ω) where
  all_isIso f := ⟨⟨homMk (as_eq_of_hom f).symm (scalar f)⁻¹, hom_ext (mul_inv_cancel _),
    hom_ext (inv_mul_cancel _)⟩⟩
  isUnit_skeleton x := by
    obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = x := ⟨_, Quotient.out_eq x⟩
    let Y : GrCategory ρ ω := of X.as⁻¹
    refine ⟨⟨toSkeleton X, toSkeleton Y, ?_, ?_⟩, rfl⟩
    · exact (Skeleton.toSkeleton_tensorObj X Y).symm.trans
        (_root_.Quotient.sound (s := isIsomorphicSetoid _) ⟨unitIsoOfEq ρ ω (mul_inv_cancel X.as)⟩)
    · exact (Skeleton.toSkeleton_tensorObj Y X).symm.trans
        (_root_.Quotient.sound (s := isIsomorphicSetoid _) ⟨unitIsoOfEq ρ ω (inv_mul_cancel X.as)⟩)

/-- The class of the object of each degree. -/
def degreeClass : Γ →* Skeleton (GrCategory ρ ω) where
  toFun g := toSkeleton (obj ρ ω g)
  map_one' := rfl
  map_mul' g h := Skeleton.toSkeleton_tensorObj (obj ρ ω g) (obj ρ ω h)

/-- The scalar of an automorphism of the unit. -/
def autScalar (a : A) : Aut (𝟙_ (GrCategory ρ ω)) :=
  ⟨homMk rfl a, homMk rfl a⁻¹, hom_ext (mul_inv_cancel a), hom_ext (inv_mul_cancel a)⟩

/-- The left action of a scalar on any object is that scalar. -/
theorem scalar_unitAct (a : Aut (𝟙_ (GrCategory ρ ω))) (X : GrCategory ρ ω) :
    scalar (unitAct a X).hom = scalar a.hom := by
  change ω (1, 1, X.as) * (scalar a.hom * (ω (1, 1, X.as))⁻¹) = scalar a.hom
  rw [mul_comm (scalar a.hom), mul_inv_cancel_left]

/-- Conjugation in `C_Γ^ω(A)` by the object of degree `g` is `ρ g`. -/
theorem scalar_conj (X : GrCategory ρ ω) (a : Aut (𝟙_ (GrCategory ρ ω))) :
    scalar (conj X a).hom = ρ X.as (scalar a.hom) := by
  rw [← scalar_unitAct ρ ω (conj X a) X, unitAct_conj]
  change (ω (X.as, 1, 1))⁻¹ * (ρ X.as (scalar a.hom) * ω (X.as, 1, 1)) = _
  rw [mul_comm (ρ X.as _), inv_mul_cancel_left]

/-- The isomorphisms with scalar `1` between the products of the standard objects. -/
def degreeFamily (g h : Γ) :
    (obj ρ ω g) ⊗ obj ρ ω h ≅ obj ρ ω (g * h) :=
  unitIsoOfEq ρ ω rfl

/-- The discrepancy of the standard family is the associator. -/
theorem discrepancy_degreeFamily (g h l : Γ) :
    discrepancy (degreeFamily ρ ω) g h l = autScalar ρ ω (ω (g, h, l)) := by
  refine discrepancy_eq _ (rfl : g * h = g * h) (rfl : h * l = h * l)
    (rfl : g * h * l = g * h * l) (mul_assoc g h l).symm (hom_ext ?_)
  have hR : ∀ {a b m : Γ} (p : a * b = m),
      scalar (compTo (degreeFamily ρ ω) p) = 1 := by
    intro a b m p
    subst p
    exact one_mul 1
  change ω (g, h, l) * (ρ g (scalar (compTo (degreeFamily ρ ω) (rfl : h * l = h * l))) *
      scalar (compTo (degreeFamily ρ ω) (mul_assoc g h l).symm)) =
    scalar (compTo (degreeFamily ρ ω) (rfl : g * h = g * h)) *
      (scalar (compTo (degreeFamily ρ ω) (rfl : g * h * l = g * h * l)) *
        scalar (unitAct (autScalar ρ ω (ω (g, h, l)))
          (obj ρ ω (g * h * l))).hom)
  rw [hR, hR, hR, hR, scalar_unitAct, map_one, mul_one, mul_one, one_mul, one_mul]
  rfl

end GrCategory

section Cyclic

/-- The cyclic group of order three. -/
abbrev C3 : Type := Multiplicative (ZMod 3)

/-- The standard 3-cocycle `(a, b, c) ↦ a · ⌊(b + c) / 3⌋` of `ℤ/3` with values in `ℤ/3`. -/
def carryCocycle : C3 × C3 × C3 → C3 := fun p =>
  Multiplicative.ofAdd (p.1.toAdd * (((p.2.1.toAdd.val + p.2.2.toAdd.val) / 3 : ℕ) : ZMod 3))

instance fact_carryCocycle :
    Fact (@IsMulActionCocycle₃ C3 C3 _ _ (MulAction.compHom C3 (1 : C3 →* MulAut C3)).toSMul
      carryCocycle) :=
  ((isMulCocycle₃OnProd_iff (ω := carryCocycle)).2 (by decide)).fact_isMulActionCocycle₃

instance fact_one :
    Fact (@IsMulActionCocycle₃ C3 C3 _ _ (MulAction.compHom C3 (1 : C3 →* MulAut C3)).toSMul
      (1 : C3 × C3 × C3 → C3)) :=
  ((isMulCocycle₃OnProd_iff (ω := (1 : C3 × C3 × C3 → C3))).2
    fun a b c d => by simp).fact_isMulActionCocycle₃

/-- The categorical group of the standard cocycle. -/
abbrev Carry := GrCategory (1 : C3 →* MulAut C3) carryCocycle

/-- The cocycle is not a coboundary, and neither is its square: the product over `j` of the
values at `(1, j, 1)` sees this. -/
theorem not_coboundary_carry (n : ℕ) (hn : n = 1 ∨ n = 2) (b : C3 × C3 → C3) :
    ¬ ∀ g h l, carryCocycle (g, h, l) ^ n = b (h, l) / b (g * h, l) * b (g, h * l) / b (g, h) := by
  intro hb
  let one : C3 := Multiplicative.ofAdd 1
  let two : C3 := Multiplicative.ofAdd 2
  have h₀ := hb one 1 one
  have h₁ := hb one one one
  have h₂ := hb one two one
  have e₂ : one * one = two := by decide
  have e₃ : one * two = 1 := by decide
  have e₃' : two * one = 1 := by decide
  simp only [mul_one, one_mul] at h₀
  rw [e₂] at h₁
  rw [e₃, e₃'] at h₂
  have v₀ : carryCocycle (one, 1, one) = 1 := by decide
  have v₁ : carryCocycle (one, one, one) = 1 := by decide
  have v₂ : carryCocycle (one, two, one) = one := by decide
  rw [v₀, one_pow] at h₀
  rw [v₁, one_pow] at h₁
  rw [v₂] at h₂
  have hz : one ^ n = 1 := by
    have h : 1 * 1 * one ^ n = _ := congrArg₂ (· * ·) (congrArg₂ (· * ·) h₀ h₁) h₂
    simp only [one_mul] at h
    rw [h]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_one]
    abel
  rcases hn with rfl | rfl <;> exact absurd hz (by decide)

/-- No family on representatives of the standard objects has a discrepancy, or squared
discrepancy, that is a coboundary. -/
theorem not_coboundary_discrepancy {x : C3 → Carry}
    (hx : ∀ g, toSkeleton (x g) = toSkeleton (obj 1 carryCocycle g))
    (φ : ∀ g h, x g ⊗ x h ≅ x (g * h)) (n : ℕ) (hn : n = 1 ∨ n = 2)
    (β : C3 × C3 → Aut (𝟙_ Carry)) :
    ¬ ∀ g h l, discrepancy φ g h l ^ n =
      conj (x g) (β (h, l)) / β (g * h, l) * β (g, h * l) / β (g, h) := by
  intro hβ
  obtain ⟨γ, hγ⟩ := exists_discrepancy_eq_mul φ (degreeFamily 1 carryCocycle)
    fun g => (_root_.Quotient.exact (s := isIsomorphicSetoid Carry) (hx g)).some
  let δ : C3 × C3 → C3 := fun p =>
    scalar (β p).hom * scalar (γ p).hom ^ n
  refine not_coboundary_carry n hn δ fun g h l => ?_
  let s : Aut (𝟙_ Carry) →* C3 :=
    { toFun := fun a => scalar a.hom
      map_one' := rfl
      map_mul' := fun a b => mul_comm (scalar b.hom) (scalar a.hom) }
  have hc : ∀ a : Aut (𝟙_ Carry), s (conj (x g) a) = s a := fun a =>
    scalar_conj (1 : C3 →* MulAut C3) carryCocycle (x g) a
  have e₀ : s (discrepancy (degreeFamily 1 carryCocycle) g h l) = carryCocycle (g, h, l) :=
    congrArg s (discrepancy_degreeFamily 1 carryCocycle g h l)
  have e₁ := congrArg s (hβ g h l)
  have e₂ := congrArg s (hγ g h l)
  simp only [map_mul, map_div, map_pow, hc, e₀] at e₁ e₂
  change carryCocycle (g, h, l) ^ n = (s (β (h, l)) * s (γ (h, l)) ^ n) /
    (s (β (g * h, l)) * s (γ (g * h, l)) ^ n) * (s (β (g, h * l)) * s (γ (g, h * l)) ^ n) /
      (s (β (g, h)) * s (γ (g, h)) ^ n)
  rw [e₂, mul_pow, e₁]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow, smul_add, smul_sub]
  abel

/-- The same on a system of representatives of the isomorphism classes. -/
theorem not_coboundary_discrepancy_skeleton {x : Skeleton Carry → Carry}
    (hx : ∀ g, toSkeleton (x g) = g) (φ : ∀ g h, x g ⊗ x h ≅ x (g * h)) (n : ℕ)
    (hn : n = 1 ∨ n = 2) (β : Skeleton Carry × Skeleton Carry → Aut (𝟙_ Carry)) :
    ¬ ∀ g h l, discrepancy φ g h l ^ n =
      conj (x g) (β (h, l)) / β (g * h, l) * β (g, h * l) / β (g, h) := by
  intro hβ
  let c : C3 →* Skeleton Carry := degreeClass (1 : C3 →* MulAut C3) carryCocycle
  let ψ : ∀ g h, x (c g) ⊗ x (c h) ≅ x (c (g * h)) := fun g h =>
    φ (c g) (c h) ≪≫ eqToIso (congrArg x (map_mul c g h).symm)
  have hψ : ∀ g h l, discrepancy ψ g h l = discrepancy φ (c g) (c h) (c l) := by
    intro g h l
    have hc : ∀ {a b m : C3} (p : a * b = m), compTo ψ p =
        compTo (φ := φ) ((map_mul c a b).symm.trans (congrArg c p)) := by
      intro a b m p
      subst p
      simp [compTo, ψ]
    refine discrepancy_eq ψ (rfl : g * h = _) (rfl : h * l = _) (rfl : g * h * l = _)
      (mul_assoc g h l).symm ?_
    simp only [hc]
    exact discrepancy_spec (φ := φ) _ _ _ _
  refine not_coboundary_discrepancy (x := fun g => x (c g)) (fun g => hx (c g)) ψ n hn
    (fun p => β (c p.1, c p.2)) fun g h l => ?_
  rw [hψ, hβ, map_mul c g h, map_mul c h l]

end Cyclic

end CategoryTheory.GrCategoryModel

end
