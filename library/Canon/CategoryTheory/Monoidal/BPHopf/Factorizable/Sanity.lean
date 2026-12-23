/-
Tests for factorizable and anomaly-free BP Hopf algebras and their images under functors.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Factorizable
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.Lemmas.CategoryTheory.BPHopf.FactorizableModel
import Canon.Lemmas.CategoryTheory.BPHopf.RelationModels
import Canon.Lemmas.CategoryTheory.BPHopf.TruncatedPolynomialModel
import Canon.Lemmas.FurtherTheory.BPHopf.Carried
import Canon.Lemmas.FurtherTheory.BPHopf.HopfPairing
import Canon.Lemmas.FurtherTheory.BPHopf.QuadraticForm
import Canon.Lemmas.FurtherTheory.HabiroHopf.OfBP

/-!
# Tests for factorizability, anomaly-freeness and functors preserving BP Hopf algebras

The functions on a finite abelian group with a quadratic form are factorizable just when the
integrals are normalised and the bicharacter of the form is non-degenerate, and anomaly-free just
when the normalised Gauss sum is one.  The pairs of elements of any group are both, in a category
whose braiding is not symmetric.  The free BP Hopf algebra is neither, its image in the quotient by
those axioms is both, and an anomaly-free one is never carried to one that is not.  The algebra
`𝔽₃[x]/(x³)` with ribbon unit `1 + x²` is anomaly-free and not factorizable.

The copairing of a factorizable BP Hopf algebra has an inverse pairing, which is a Hopf pairing, and
the condition is the same for either factor of the copairing.

Functors that carry BP Hopf algebras to each other have composites that do so.  The identity functor
carries one group algebra to another just when an isomorphism of the groups respects the ribbon
elements, so neither the ribbon morphism nor the product can be forgotten; nor can the integrals or
the coproduct, by algebras of functions that differ in them alone.
-/

namespace CategoryTheory.BPHopfFactorizableTests

open MonoidalCategory PROB PROB.Presented FreeBPHopfCat

section Examples

open FurtherTheory

/-- Functions on a finite abelian group with a quadratic form are factorizable just when the
integrals are normalised and the bicharacter of the form is non-degenerate. -/
theorem functions_isFactorizable_iff {K : Type*} [Field K] {Γ : Type} [CommGroup Γ]
    [DecidableEq Γ] [Fintype Γ] (q : UnitQuadraticForm K Γ) (c : Kˣ) :
    (q.bpHopf c).IsFactorizable ↔
      (c : K) ^ 2 * Fintype.card Γ = 1 ∧ ∀ y, (∀ x, q.bichar x y = 1) → y = 1 :=
  q.contraction_eq_iff c

/-- Functions on a finite abelian group with a quadratic form are anomaly-free just when the Gauss
sum of the form is inverse to the scalar of the integral form. -/
theorem functions_isAnomalyFree_iff {K : Type*} [Field K] {Γ : Type} [CommGroup Γ]
    [DecidableEq Γ] [Fintype Γ] (q : UnitQuadraticForm K Γ) (c : Kˣ) :
    (q.bpHopf c).IsAnomalyFree ↔ (c : K) * ∑ x, (q.toFun x : K) = 1 :=
  q.one_ribbon_integral_iff c

/-- The functions on the labels of the double of the group with two elements are factorizable and
anomaly-free. -/
theorem hyperbolic_isFactorizable :
    (UnitQuadraticForm.hyperbolic.bpHopf (Units.mk0 (1 / 2) (by norm_num))).IsFactorizable ∧
      (UnitQuadraticForm.hyperbolic.bpHopf (Units.mk0 (1 / 2) (by norm_num))).IsAnomalyFree := by
  rw [functions_isFactorizable_iff, functions_isAnomalyFree_iff]
  exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- With integrals of the opposite signs they are factorizable and not anomaly-free, and with
integrals that are not normalised they are not factorizable. -/
theorem hyperbolic_scaled :
    (UnitQuadraticForm.hyperbolic.bpHopf (Units.mk0 (-1 / 2) (by norm_num))).IsFactorizable ∧
      ¬ (UnitQuadraticForm.hyperbolic.bpHopf (Units.mk0 (-1 / 2) (by norm_num))).IsAnomalyFree ∧
      ¬ (UnitQuadraticForm.hyperbolic.bpHopf 1).IsFactorizable := by
  rw [functions_isFactorizable_iff, functions_isAnomalyFree_iff, functions_isFactorizable_iff]
  exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
    fun h => absurd h.1 (by decide +kernel)⟩

/-- The pairs of elements of a group are factorizable and anomaly-free.  For the symmetric group on
three letters the braiding of their category is not symmetric. -/
theorem pairs_isFactorizable (G : Type) [Group G] :
    (CrossedSetRel.pairBP G).IsFactorizable ∧ (CrossedSetRel.pairBP G).IsAnomalyFree ∧
      (β_ (CrossedSetRel.pairs (Equiv.Perm (Fin 3))) (CrossedSetRel.pairs _)).hom ≠
        (β_ (CrossedSetRel.pairs (Equiv.Perm (Fin 3))) (CrossedSetRel.pairs _)).inv :=
  ⟨CrossedSetRel.pairBP_isFactorizable G, CrossedSetRel.pairBP_isAnomalyFree G,
    CrossedSetRel.pairs_braiding_ne_inv⟩

end Examples

section Pairing

open FurtherTheory
open scoped CategoryTheory.MonObj ComonObj HopfObj

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- The integral form on the other factor of the copairing gives the same condition. -/
theorem isFactorizable_iff_right (H : BPHopfObj X) :
    H.IsFactorizable ↔ H.copairing ≫ X ◁ H.integral ≫ (ρ_ X).hom = H.cointegral := by
  refine ⟨StatementNotions.copairing_integral_right, fun h => ?_⟩
  let := H.hopf
  calc H.copairing ≫ H.integral ▷ X ≫ (λ_ X).hom
    _ = (H.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom) ≫ H.integral ▷ X ≫ (λ_ X).hom := by
        rw [HandleCalculus.BP.copairing_reversal]
    _ = H.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ X ◁ H.integral ≫ (ρ_ X).hom := by
        rw [Category.assoc, Category.assoc, ← BraidedCategory.braiding_naturality_right_assoc,
          braiding_leftUnitor]
    _ = (H.copairing ≫ X ◁ (𝒮[X] ≫ H.integral) ≫ (ρ_ X).hom) ≫ 𝒮[X] := by
        rw [tensorHom_def']
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, ← rightUnitor_naturality]
        rw [← whisker_exchange_assoc]
    _ = H.cointegral := by rw [H.antipode_integral, h, H.cointegral_antipode]

/-- The copairing of a factorizable BP Hopf algebra is non-degenerate: exactly one pairing satisfies
the zigzag identities with it.  It is a Hopf pairing: in either argument it turns the product into
the coproduct and the unit into the counit. -/
theorem exists_hopfPairing (H : BPHopfObj X) (hf : H.IsFactorizable) : letI := H.hopf
    ∃ p : X ⊗ X ⟶ 𝟙_ C,
      (∀ p' : X ⊗ X ⟶ 𝟙_ C,
        ((λ_ X).inv ≫ H.copairing ▷ X ≫ (α_ X X X).hom ≫ X ◁ p' ≫ (ρ_ X).hom = 𝟙 X ∧
          (ρ_ X).inv ≫ X ◁ H.copairing ≫ (α_ X X X).inv ≫ p' ▷ X ≫ (λ_ X).hom = 𝟙 X) ↔ p' = p) ∧
      μ[X] ▷ X ≫ p = (α_ X X X).hom ≫
        X ◁ (X ◁ Δ[X] ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom) ≫ p ∧
      X ◁ μ[X] ≫ p = (α_ X X X).inv ≫
        (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom) ▷ X ≫ p ∧
      η[X] ▷ X ≫ p = (λ_ X).hom ≫ ε[X] ∧ X ◁ η[X] ≫ p = (ρ_ X).hom ≫ ε[X] := by
  let := H.hopf
  have h₁ := StatementNotions.copairing_pairing_ofBP hf
  have h₂ := StatementNotions.pairing_copairing_ofBP hf
  exact ⟨StatementNotions.pairingOfBP H, fun p' => ⟨fun h => StatementNotions.pairing_unique h.2 h₁,
    fun h => h ▸ ⟨h₁, h₂⟩⟩, mul_pairing h₁ h₂ (HandleCalculus.BP.copairing_comul' H),
    pairing_mul h₁ h₂ H.copairing_comul, one_pairing h₁ (HandleCalculus.BP.copairing_counit_left H),
    pairing_one h₂ (HandleCalculus.BP.copairing_counit_right H)⟩

end Pairing

/-- Applying `F` to an equation of the free category. -/
theorem map_eq {X Y : FreeBPHopfCat} {f g : X ⟶ Y} (h : f = g) :
    FreeFactorizableBPHopfCat.quotientFunctor.map f =
      FreeFactorizableBPHopfCat.quotientFunctor.map g :=
  congrArg _ h

set_option backward.isDefEq.respectTransparency false in
/-- The Hopf algebra generating the quotient. -/
@[implicit_reducible]
def quotientHopf : HopfObj FreeFactorizableBPHopfCat.gen where
  one := FreeFactorizableBPHopfCat.quotientFunctor.map (homMk ηw)
  mul := FreeFactorizableBPHopfCat.quotientFunctor.map (homMk μw)
  one_mul := map_eq hopfObj.one_mul
  mul_one := map_eq hopfObj.mul_one
  mul_assoc := map_eq hopfObj.mul_assoc
  counit := FreeFactorizableBPHopfCat.quotientFunctor.map (homMk εw)
  comul := FreeFactorizableBPHopfCat.quotientFunctor.map (homMk Δw)
  counit_comul := map_eq hopfObj.counit_comul
  comul_counit := map_eq hopfObj.comul_counit
  comul_assoc := map_eq hopfObj.comul_assoc
  mul_comul := map_eq (by
    have h := hopfObj.mul_comul
    simp only [MonoidalCategory.tensorHom_def] at h
    exact h)
  one_comul := map_eq (by
    have h := hopfObj.one_comul
    simp only [MonObj.tensorObj.one_def, MonoidalCategory.tensorHom_def] at h
    exact h)
  mul_counit := map_eq (by
    have h := hopfObj.mul_counit
    simp only [Comon.tensorObj_counit, MonoidalCategory.tensorHom_def] at h
    exact h)
  one_counit := map_eq hopfObj.one_counit
  antipode := FreeFactorizableBPHopfCat.quotientFunctor.map (homMk Sw)
  antipode_left := map_eq hopfObj.antipode_left
  antipode_right := map_eq hopfObj.antipode_right

set_option backward.isDefEq.respectTransparency false in
/-- The BP Hopf algebra generating the quotient. -/
def quotientGen : BPHopfObj FreeFactorizableBPHopfCat.gen where
  hopf := quotientHopf
  antipodeInv := FreeFactorizableBPHopfCat.quotientFunctor.map (homMk S'w)
  antipode_antipodeInv := map_eq bpHopfObj.antipode_antipodeInv
  antipodeInv_antipode := map_eq bpHopfObj.antipodeInv_antipode
  integral := FreeFactorizableBPHopfCat.quotientFunctor.map (homMk lamw)
  cointegral := FreeFactorizableBPHopfCat.quotientFunctor.map (homMk Lamw)
  ribbon := FreeFactorizableBPHopfCat.quotientFunctor.mapIso bpHopfObj.ribbon
  copairing := FreeFactorizableBPHopfCat.quotientFunctor.map (homMk ww)
  comul_integral := map_eq bpHopfObj.comul_integral
  cointegral_mul := map_eq bpHopfObj.cointegral_mul
  cointegral_integral := map_eq bpHopfObj.cointegral_integral
  cointegral_antipode := map_eq bpHopfObj.cointegral_antipode
  antipode_integral := map_eq bpHopfObj.antipode_integral
  ribbon_antipode := map_eq bpHopfObj.ribbon_antipode
  ribbon_counit := map_eq bpHopfObj.ribbon_counit
  ribbon_mul := map_eq bpHopfObj.ribbon_mul
  copairing_eq := map_eq (by
    have h := bpHopfObj.copairing_eq
    simp only [MonoidalCategory.tensorHom_def] at h
    exact h)
  copairing_comul := map_eq (by
    have h := bpHopfObj.copairing_comul
    exact h)
  ribbonInv_comul := map_eq (by
    have h := bpHopfObj.ribbonInv_comul
    simp only [BPHopfObj.monodromy, MonoidalCategory.tensorHom_def] at h
    exact h)
  braiding_eq := map_eq (by
    have h := bpHopfObj.braiding_eq
    simp only [BPHopfObj.braidingComposite, BPHopfObj.monodromy, MonoidalCategory.tensorHom_def] at h
    exact h)

/-- The generator of the quotient is factorizable. -/
theorem quotientGen_isFactorizable : quotientGen.IsFactorizable := by
  refine Eq.trans ?_ (CategoryTheory.Quotient.sound _ (.of FactorizableRelation.factorizable))
  refine map_eq ?_
  simp only [Presented.leftUnitor_eq, eqToIso.hom]
  erw [Category.comp_id]
  rfl

/-- The generator of the quotient is anomaly-free. -/
theorem quotientGen_isAnomalyFree : quotientGen.IsAnomalyFree :=
  CategoryTheory.Quotient.sound _ (.of FactorizableRelation.anomalyFree)

/-- The free generator is not anomaly-free. -/
theorem bpHopfObj_not_isAnomalyFree : ¬ bpHopfObj.IsAnomalyFree := fun h => by
  obtain ⟨Z, ⟨-, rfl⟩, W, ⟨a, e, rfl⟩, -, e'⟩ :=
    (Word.eval_congr involutionRel_length involutionRel_relation (homMk_eq_iff.1
      (show (homMk (ηw.comp (vw.comp lamw)) : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨0⟩) = homMk (.id 0) from h))
      [] []).2 ⟨rfl, rfl⟩
  simp only [List.cons.injEq, and_true] at e e'
  simp [← e] at e'

/-- The free generator is not factorizable. -/
theorem bpHopfObj_not_isFactorizable : ¬ bpHopfObj.IsFactorizable := fun h => by
  have h' : (homMk (ww.comp (lamw.tensor iw)) : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) = homMk Lamw := by
    refine Eq.trans ?_ h
    rw [Presented.leftUnitor_eq]
    simp only [eqToIso.hom, eqToHom_refl]
    erw [Category.comp_id]
    rfl
  obtain ⟨Z, ⟨-, rfl⟩, X₁, X₂, Y₁, Y₂, e, e', ⟨rfl, rfl⟩, rfl, hX⟩ :=
    (Word.eval_congr involutionRel_length involutionRel_relation (homMk_eq_iff.1 h') [] [1]).2
      ⟨rfl, 1, rfl⟩
  simp only [List.nil_append] at e'
  subst e'
  simp at e

/-- With the ribbon unit `1 + x²` the truncated polynomials are anomaly-free. -/
theorem truncated_isAnomalyFree : BPHopfTruncated.model.IsAnomalyFree :=
  BPHopfTruncated.model_values.1

/-- The truncated polynomials are not factorizable. -/
theorem truncated_not_isFactorizable : ¬ BPHopfTruncated.model.IsFactorizable :=
  BPHopfTruncated.model_contraction_ne

/-- Every BP Hopf algebra is carried to itself by the identity functor. -/
theorem isMappedTo_id {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}
    (H : BPHopfObj X) : BPHopfObj.IsMappedTo (𝟭 C) H H :=
  ⟨Iso.refl X, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- The quotient functor carries the free generator to that of the quotient. -/
theorem isMappedTo_quotient :
    BPHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor bpHopfObj quotientGen :=
  ⟨Iso.refl _,
    ((Category.id_comp _).trans (Category.comp_id _)).trans
      (((Category.id_comp _).symm).trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)),
    (Category.id_comp _).trans (Category.comp_id _),
    by
      simp only [Iso.refl_hom, id_tensorHom_id, Category.id_comp]
      exact (congrArg _ (Category.id_comp _)).trans (Category.comp_id _),
    (Category.comp_id _).trans (Category.id_comp _).symm,
    (Category.comp_id _).trans (Category.id_comp _).symm,
    (Category.comp_id _).trans (Category.id_comp _).symm,
    (Category.comp_id _).trans (Category.id_comp _).symm,
    (Category.id_comp _).trans (Category.comp_id _),
    by
      simp only [Iso.refl_hom, id_tensorHom_id]
      exact (Category.id_comp _).trans
        ((congrArg _ (Category.id_comp _)).trans (Category.comp_id _))⟩

/-- A monoidal functor that carries one BP Hopf algebra to another keeps freedom from anomaly. -/
theorem isAnomalyFree_of_isMappedTo {C D : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [Category D] [MonoidalCategory D] [BraidedCategory D] {X : C} {Y : D}
    {F : C ⥤ D} [F.Monoidal] {P : BPHopfObj X} {Q : BPHopfObj Y} (h : BPHopfObj.IsMappedTo F P Q)
    (hP : P.IsAnomalyFree) : Q.IsAnomalyFree := by
  obtain ⟨e, -, h₁, -, -, -, h₂, h₃, -, -⟩ := h
  unfold BPHopfObj.IsAnomalyFree at hP ⊢
  rw [← h₁]
  simp only [Category.assoc]
  rw [← reassoc_of% h₂, ← h₃, ← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc, hP, F.map_id,
    Category.id_comp, Functor.Monoidal.ε_η]

/-- The generator of the quotient is not carried to that of the free category by any monoidal
functor. -/
theorem not_isMappedTo_free (F : FreeFactorizableBPHopfCat ⥤ FreeBPHopfCat) [F.Monoidal] :
    ¬ BPHopfObj.IsMappedTo F quotientGen bpHopfObj := fun h =>
  bpHopfObj_not_isAnomalyFree (isAnomalyFree_of_isMappedTo h quotientGen_isAnomalyFree)

section Functors

open FurtherTheory

universe v u v' u' v'' u''

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] {Y : D}
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E] [BraidedCategory E] {Z : E}

/-- If one functor carries `P` to `Q` and another one carries `Q` to `R`, then their composite carries
`P` to `R`. -/
theorem isMappedTo_comp {F : C ⥤ D} [F.Monoidal] {G : D ⥤ E} [G.Monoidal] {P : BPHopfObj X}
    {Q : BPHopfObj Y} {R : BPHopfObj Z} (h : BPHopfObj.IsMappedTo F P Q)
    (h' : BPHopfObj.IsMappedTo G Q R) : BPHopfObj.IsMappedTo (F ⋙ G) P R :=
  FurtherTheory.isMappedTo_comp h h'

/-- The identity functor carries one group algebra to another, with elements of square one as ribbon
elements, just when some isomorphism of the groups takes one of these elements to the other. -/
theorem isMappedTo_groupAlgebra_iff {K : Type u} [Field K] {A B : Type u} [CommGroup A] [CommGroup B]
    [Fintype A] [Fintype B] {z : A} {z' : B} (hz : z * z = 1) (hz' : z' * z' = 1) :
    BPHopfObj.IsMappedTo (𝟭 (ModuleCat.{u} K)) (groupAlgebra K z hz) (groupAlgebra K z' hz') ↔
      ∃ f : A ≃* B, f z = z' :=
  FurtherTheory.isMappedTo_groupAlgebra_iff K hz hz'

/-- Two BP Hopf algebras that differ in the ribbon morphism alone are not carried to each other: the
group algebra of `ℤ / 2` with the unit, and with the other element of the group, as ribbon element. -/
theorem not_isMappedTo_ribbon : ¬ BPHopfObj.IsMappedTo (𝟭 (ModuleCat.{0} ℚ))
    (groupAlgebra ℚ (1 : Multiplicative (ZMod 2)) rfl)
    (groupAlgebra ℚ (.ofAdd 1 : Multiplicative (ZMod 2)) rfl) := by
  rw [isMappedTo_groupAlgebra_iff]
  rintro ⟨f, h⟩
  exact absurd ((map_one f).symm.trans h) (by decide)

/-- Two BP Hopf algebras that differ in the product alone are not carried to each other: the group
algebras of the two groups of order nine. -/
theorem not_isMappedTo_product : ¬ BPHopfObj.IsMappedTo (𝟭 (ModuleCat.{0} ℚ))
    (groupAlgebra ℚ (1 : Multiplicative (ZMod 9)) rfl)
    (groupAlgebra ℚ (1 : Multiplicative (ZMod 3 × ZMod 3)) rfl) := by
  rw [isMappedTo_groupAlgebra_iff]
  rintro ⟨f, -⟩
  have h : ∀ b : Multiplicative (ZMod 3 × ZMod 3), b ^ 3 = 1 := by decide
  exact absurd (f.injective ((map_pow f _ _).trans ((h _).trans (map_one f).symm)))
    (by decide : (.ofAdd 1 : Multiplicative (ZMod 9)) ^ 3 ≠ 1)

/-- Two BP Hopf algebras that differ in the integrals alone are not carried to each other: the
functions on four labels, with integrals of opposite signs. -/
theorem not_isMappedTo_integrals : ¬ BPHopfObj.IsMappedTo (𝟭 (ModuleCat.{0} ℚ))
    (UnitQuadraticForm.hyperbolic.bpHopf (Units.mk0 (1 / 2) (by norm_num)))
    (UnitQuadraticForm.hyperbolic.bpHopf (Units.mk0 (-1 / 2) (by norm_num))) := fun h =>
  hyperbolic_scaled.2.1 (isAnomalyFree_of_isMappedTo h hyperbolic_isFactorizable.2)

section Coproduct

open scoped TensorProduct CategoryTheory.MonObj ComonObj HopfObj
open AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.FiniteGroupFunctions

/-- The quadratic form with the value one. -/
def trivialForm (Γ : Type) [CommGroup Γ] : UnitQuadraticForm ℚ Γ where
  toFun _ := 1
  map_inv _ := rfl
  map_mul_mul _ _ _ := by simp

/-- The coproduct followed by the product takes a function to its values at squares. -/
theorem mul_comul_apply {Γ : Type} [CommGroup Γ] [DecidableEq Γ] [Fintype Γ]
    (f : FiniteGroupFunctions ℚ Γ) :
    LinearMap.mul' ℚ (FiniteGroupFunctions ℚ Γ) (Coalgebra.comul (R := ℚ) f) =
      fun x => f (x * x) := by
  funext x
  have h (t : FiniteGroupFunctions ℚ Γ ⊗[ℚ] FiniteGroupFunctions ℚ Γ) :
      evalAt x (LinearMap.mul' ℚ _ t) = UnitQuadraticForm.ev₂ ℚ x x t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
    | tmul f g => rfl
  exact (h _).trans (UnitQuadraticForm.ev₂_comul x x f)

/-- The isomorphism of a BP Hopf algebra with its image under the identity functor respects the
coproduct followed by the product. -/
theorem exists_comul_mul {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X Y : C}
    {P : BPHopfObj X} {Q : BPHopfObj Y} (h : BPHopfObj.IsMappedTo (𝟭 C) P Q) :
    letI := P.hopf
    letI := Q.hopf
    ∃ e : X ≅ Y, (Δ[X] ≫ μ[X]) ≫ e.hom = e.hom ≫ Δ[Y] ≫ μ[Y] := by
  obtain ⟨e, h₁, -, h₂, -⟩ := h
  refine ⟨e, ?_⟩
  simp only [Functor.id_map, Functor.LaxMonoidal.id_μ, Functor.OplaxMonoidal.id_δ,
    Category.id_comp] at h₁ h₂
  rw [Category.assoc]
  erw [h₁, reassoc_of% h₂]

/-- Two BP Hopf algebras that differ in the coproduct alone are not carried to each other: the
functions on the two groups of order nine. -/
theorem not_isMappedTo_coproduct : ¬ BPHopfObj.IsMappedTo (𝟭 (ModuleCat.{0} ℚ))
    ((trivialForm (Multiplicative (ZMod 9))).bpHopf 1)
    ((trivialForm (Multiplicative (ZMod 3 × ZMod 3))).bpHopf 1) := fun h => by
  obtain ⟨e, he⟩ := exists_comul_mul h
  let e' : FiniteGroupFunctions ℚ (Multiplicative (ZMod 9)) ≃ₗ[ℚ]
    FiniteGroupFunctions ℚ (Multiplicative (ZMod 3 × ZMod 3)) := e.toLinearEquiv
  have key (f : FiniteGroupFunctions ℚ (Multiplicative (ZMod 9))) :
      e' (fun x => f (x * x)) = fun x => e' f (x * x) := by
    have := ConcreteCategory.congr_hom he f
    rw [← mul_comul_apply, ← mul_comul_apply]
    exact this
  let f : FiniteGroupFunctions ℚ (Multiplicative (ZMod 9)) := delta (.ofAdd 4)
  have h₄ : (fun x => f (x * x * (x * x))) = f := e'.injective (by
    rw [key fun x => f (x * x), key f]
    exact funext fun x => congrArg (e' f) (by revert x; decide))
  have h₁ := congrFun h₄ (.ofAdd 1)
  change (delta (.ofAdd 4) : FiniteGroupFunctions ℚ (Multiplicative (ZMod 9))) (.ofAdd 4) =
    (delta (.ofAdd 4) : FiniteGroupFunctions ℚ (Multiplicative (ZMod 9))) (.ofAdd 1) at h₁
  rw [delta_apply, delta_apply, if_pos rfl, if_neg (by decide)] at h₁
  exact one_ne_zero h₁

end Coproduct

end Functors

end CategoryTheory.BPHopfFactorizableTests
