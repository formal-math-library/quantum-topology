import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.Presentation

universe u

open CategoryTheory Limits Opposite MonoidalCategory MvPolynomial AlgebraicGeometry
open CartesianMonoidalCategory
open scoped TensorProduct LaurentPolynomial MonObj

noncomputable section

namespace HT.Witnesses.AlgebraicGeometry.EllipticCurve.ModuliStack.Presentation

open WeierstrassCurve

variable (k : Type u) [CommRing k]

/-- The coaction on a generator: `c_j ↦ c_j ⊗ T^j`. -/
theorem coaction_algebraMap (i : Fin 2) :
    c₄c₆Coaction k (algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X i)) =
      algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X i) ⊗ₜ
        LaurentPolynomial.T ((![4, 6] : Fin 2 → ℤ) i) := by
  simp [c₄c₆Coaction, IsLocalization.Away.liftAlgHom_apply]

/-- `k`-algebra maps out of `k[c₄, c₆, Δ⁻¹]` agree once they agree on `c₄`, `c₆`. -/
theorem algHom_ext {B : Type u} [CommRing B] [Algebra k B] {f g : c₄c₆Ring k →ₐ[k] B}
    (h : ∀ i, f (algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X i)) =
      g (algebraMap (MvPolynomial (Fin 2) k) (c₄c₆Ring k) (X i))) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (X 0 ^ 3 - X 1 ^ 2 : MvPolynomial (Fin 2) k))
  apply MvPolynomial.algHom_ext
  exact h

/-- The coaction is counital. -/
theorem coaction_counit :
    (Algebra.TensorProduct.map (AlgHom.id k (c₄c₆Ring k))
        (Bialgebra.counitAlgHom k k[T;T⁻¹])).comp (c₄c₆Coaction k) =
      (Algebra.TensorProduct.rid k k (c₄c₆Ring k)).symm.toAlgHom := by
  apply algHom_ext
  intro i
  simp [coaction_algebraMap]

/-- The coaction is coassociative. -/
theorem coaction_coassoc :
    (Algebra.TensorProduct.map (AlgHom.id k (c₄c₆Ring k))
        (Bialgebra.comulAlgHom k k[T;T⁻¹])).comp (c₄c₆Coaction k) =
      (Algebra.TensorProduct.assoc k k k (c₄c₆Ring k) k[T;T⁻¹] k[T;T⁻¹]).toAlgHom.comp
        ((Algebra.TensorProduct.map (c₄c₆Coaction k) (AlgHom.id k k[T;T⁻¹])).comp
          (c₄c₆Coaction k)) := by
  refine algHom_ext k (B := c₄c₆Ring k ⊗[k] (k[T;T⁻¹] ⊗[k] k[T;T⁻¹])) fun i => ?_
  simp [coaction_algebraMap]

open Functor.LaxMonoidal

/-- Mathlib's `braidedAlgSpec` at `R = CommRingCat.of k` (instance search misses it there). -/
instance algSpecBraided : (algSpec (CommRingCat.of k)).Braided := braidedAlgSpec

/-- `k[c₄, c₆, Δ⁻¹]` as an object of `(CommAlgCat k)ᵒᵖ`. -/
abbrev ringOp : (CommAlgCat.{u} (CommRingCat.of k))ᵒᵖ :=
  op (CommAlgCat.of (CommRingCat.of k) (c₄c₆Ring k))

/-- `k[T, T⁻¹]` as an object of `(CommAlgCat k)ᵒᵖ`. -/
abbrev laurentOp : (CommAlgCat.{u} (CommRingCat.of k))ᵒᵖ :=
  op (CommAlgCat.of (CommRingCat.of k) k[T;T⁻¹])

/-- The coaction as a morphism `A ⊗ L ⟶ A` of `(CommAlgCat k)ᵒᵖ`. -/
def coactionOp : ringOp k ⊗ laurentOp k ⟶ ringOp k := (CommAlgCat.ofHom (c₄c₆Coaction k)).op

/-- The counit `L → k` as a morphism `𝟙_ ⟶ L` of `(CommAlgCat k)ᵒᵖ`. -/
def counitOp : 𝟙_ (CommAlgCat.{u} (CommRingCat.of k))ᵒᵖ ⟶ laurentOp k :=
  (CommAlgCat.ofHom (Bialgebra.counitAlgHom k k[T;T⁻¹])).op

/-- The comultiplication `L → L ⊗ L` as a morphism `L ⊗ L ⟶ L` of `(CommAlgCat k)ᵒᵖ`. -/
def comulOp : laurentOp k ⊗ laurentOp k ⟶ laurentOp k :=
  (CommAlgCat.ofHom (Bialgebra.comulAlgHom k k[T;T⁻¹])).op

example : c₄c₆Chart k = (algSpec (CommRingCat.of k)).obj (ringOp k) := rfl
example : multiplicativeGroupSchemeOver (.of k) = (algSpec (CommRingCat.of k)).obj (laurentOp k) :=
  rfl
example : η[multiplicativeGroupSchemeOver (.of k)] =
    ε (algSpec (CommRingCat.of k)) ≫ (algSpec (CommRingCat.of k)).map (counitOp k) := rfl
example : μ[multiplicativeGroupSchemeOver (.of k)] =
    Functor.LaxMonoidal.μ (algSpec (CommRingCat.of k)) (laurentOp k) (laurentOp k) ≫
      (algSpec (CommRingCat.of k)).map (comulOp k) := rfl

/-- The algebra form of `x · 1 = x`: `(id ⊗ ε) ∘ coaction = id`. -/
theorem coactionOp_unit :
    (ρ_ (ringOp k)).inv ≫ ringOp k ◁ counitOp k ≫ coactionOp k = 𝟙 (ringOp k) := by
  apply Quiver.Hom.unop_inj
  ext1
  refine algHom_ext k fun i => ?_
  simp [coactionOp, counitOp, coaction_algebraMap]
  exact (Algebra.TensorProduct.rid k k (c₄c₆Ring k)).apply_symm_apply _

/-- The algebra form of `x · (g h) = (x · g) · h`: the coaction is coassociative. -/
theorem coactionOp_assoc :
    ringOp k ◁ comulOp k ≫ coactionOp k =
      (α_ (ringOp k) (laurentOp k) (laurentOp k)).inv ≫ coactionOp k ▷ laurentOp k ≫
        coactionOp k := by
  apply Quiver.Hom.unop_inj
  ext1
  refine algHom_ext k fun i => ?_
  simp [coactionOp, comulOp, coaction_algebraMap]

/-- `Spec` of the coaction, `Spec A ×_k Spec L ⟶ Spec A`, on `algSpec`'s objects. -/
def actSpec : (algSpec (CommRingCat.of k)).obj (ringOp k) ⊗ (algSpec (CommRingCat.of k)).obj
    (laurentOp k) ⟶ (algSpec (CommRingCat.of k)).obj (ringOp k) :=
  Functor.LaxMonoidal.μ (algSpec (CommRingCat.of k)) (ringOp k) (laurentOp k) ≫
    (algSpec (CommRingCat.of k)).map (coactionOp k)

/-- `x · 1 = x`, universally. -/
theorem actSpec_unit :
    (ρ_ _).inv ≫ _ ◁ (ε (algSpec (CommRingCat.of k)) ≫
      (algSpec (CommRingCat.of k)).map (counitOp k)) ≫ actSpec k = 𝟙 _ := by
  simp only [actSpec, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc]
  rw [← Category.assoc (_ ◁ ε _), ← Category.assoc (ρ_ _).inv,
    Functor.LaxMonoidal.right_unitality_inv, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, coactionOp_unit, CategoryTheory.Functor.map_id]

/-- `x · (g h) = (x · g) · h`, universally. -/
theorem actSpec_assoc :
    _ ◁ (Functor.LaxMonoidal.μ (algSpec (CommRingCat.of k)) (laurentOp k) (laurentOp k) ≫
      (algSpec (CommRingCat.of k)).map (comulOp k)) ≫ actSpec k =
      (α_ _ _ _).inv ≫ actSpec k ▷ _ ≫ actSpec k := by
  simp only [actSpec, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
    Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc]
  rw [← CategoryTheory.Functor.map_comp, coactionOp_assoc, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, ← Functor.LaxMonoidal.associativity_inv_assoc]

/-- `actSpec` typed on the chart and on `𝔾ₘ`. -/
def act : c₄c₆Chart k ⊗ multiplicativeGroupSchemeOver (.of k) ⟶ c₄c₆Chart k := actSpec k

/-- `x · 1 = x`, universally, on the chart. -/
theorem act_unit :
    (ρ_ _).inv ≫ _ ◁ η[multiplicativeGroupSchemeOver (.of k)] ≫ act k = 𝟙 (c₄c₆Chart k) :=
  actSpec_unit k

/-- `x · (g h) = (x · g) · h`, universally, on the chart. -/
theorem act_assoc :
    _ ◁ μ[multiplicativeGroupSchemeOver (.of k)] ≫ act k =
      (α_ (c₄c₆Chart k) _ _).inv ≫ act k ▷ _ ≫ act k :=
  actSpec_assoc k

/-- The right `𝔾ₘ`-action on `Spec k[c₄, c₆, Δ⁻¹]`, `(c₄, c₆) · λ = (λ⁴c₄, λ⁶c₆)`. -/
@[instance_reducible]
def rightActObj : RightActObj (multiplicativeGroupSchemeOver (.of k)) (c₄c₆Chart k) where
  act := act k
  act_one {T} x := by
    have h : lift x (1 : T ⟶ multiplicativeGroupSchemeOver (.of k)) =
        x ≫ (ρ_ _).inv ≫ _ ◁ η[multiplicativeGroupSchemeOver (.of k)] := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst, Category.assoc, whiskerLeft_fst, rightUnitor_inv_fst,
          Category.comp_id]
      · simp only [lift_snd, Category.assoc, whiskerLeft_snd, rightUnitor_inv_snd_assoc,
          comp_toUnit_assoc, Hom.one_def]
    rw [h, Category.assoc, Category.assoc, act_unit, Category.comp_id]
  act_mul {T} x g h := by
    rw [Hom.mul_def, ← lift_whiskerLeft, ← lift_whiskerRight, ← lift_lift_associator_inv,
      Category.assoc, Category.assoc, Category.assoc, act_assoc]

/-- The `𝔾ₘ`-action on `Spec k[c₄, c₆, Δ⁻¹]` with comorphism `c_j ↦ c_j ⊗ T^j`, over any `k`. -/
def gmAction : C₄C₆GmAction k where
  toRightActObj := rightActObj k
  act_left := rfl

/-- Behrens's presentation: `𝔾ₘ` acting on `Spec ℤ[1/6][c₄, c₆, Δ⁻¹]` by `c_j ↦ λ^j c_j`, whose
quotient stack is `(M_ell)_{ℤ[1/6]}`.
See more: Behrens, Topological modular and automorphic forms, p. 11, prose. -/
def gmActionZSixth : WeierstrassCurve.C₄C₆GmAction (Localization.Away (6 : ℤ)) :=
  gmAction (Localization.Away (6 : ℤ))

end HT.Witnesses.AlgebraicGeometry.EllipticCurve.ModuliStack.Presentation
