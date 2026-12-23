import Canon.AlgebraicGeometry.RanSpace.DScheme
import Canon.DerivedGeometry.Ran
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.Operators.ExteriorFactor
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial
import Canon.Lemmas.InfinityCat.UnitVertexMap

/-!
# The theory of D-modules

Symmetric monoidal infinity-categories `D(Y)` with symmetric monoidal pullbacks, functorial in the
prestack `Y`, have exterior products `M ⊠ N = pr₁^! M ⊗ pr₂^! N`. The D-modules over a ring that
contains `ℚ` are an example.

## Main definitions

* `ComplementaryLemmas.DModuleTheory.ofPullback`: exterior products from pullbacks and tensor products.
* `ComplementaryLemmas.dmoduleTheory k`: D-modules over `k`.

## Main results

* `ComplementaryLemmas.DModuleTheory.areNaturallyEquivalent_boxtimes`: the exterior product of `M` and `N`
  is `pr₁^! M ⊗ pr₂^! N`.
-/

universe u

open AlgebraicGeometry CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace ComplementaryLemmas

namespace DModuleTheory

section OfPullback

variable {cat : (AffineScheme.{u}ᵒᵖ ⥤ Type u) → SymmetricMonoidalInfinityCategory.{u + 1}}
  {pullback : ∀ Y Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u, (Y ⟶ Y') → ((cat Y').total ⟶ (cat Y).total)}
  (hf : ∀ Y Y' f, IsSymmetricMonoidalFunctor (cat Y') (cat Y) (pullback Y Y' f))

/-- The pullback of single D-modules. -/
abbrev single {Y Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y ⟶ Y') :
    (underlying (cat Y').proj : SSet.{u + 1}) ⟶ underlying (cat Y).proj :=
  underlyingMap (pullback Y Y' f) (hf Y Y' f).1

/-- The pullback of single D-modules along the identity. -/
theorem single_id (hid : ∀ Y, pullback Y Y (𝟙 Y) = 𝟙 _) (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    single hf (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (underlying (cat Y).proj).ι, underlyingMap_ι, hid, Category.comp_id,
    Category.id_comp]

/-- The pullback of single D-modules along a composite. -/
theorem single_comp
    (hcomp : ∀ Y Y' Y'' f g, pullback Y Y'' (f ≫ g) = pullback Y' Y'' g ≫ pullback Y Y' f)
    {Y Y' Y'' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    single hf g ≫ single hf f = single hf (f ≫ g) := by
  rw [← cancel_mono (underlying (cat Y).proj).ι, Category.assoc, underlyingMap_ι,
    underlyingMap_ι, underlyingMap_ι_assoc, hcomp]

/-- Symmetric monoidal infinity-categories with symmetric monoidal pullbacks are a theory of
D-modules, with exterior product `M ⊠ N = pr₁^! M ⊗ pr₂^! N`. -/
def ofPullback (hid : ∀ Y, pullback Y Y (𝟙 Y) = 𝟙 _)
    (hcomp : ∀ Y Y' Y'' f g, pullback Y Y'' (f ≫ g) = pullback Y' Y'' g ≫ pullback Y Y' f) :
    AlgebraicGeometry.DModuleTheory.{u} where
  cat := cat
  pullback f := pullback _ _ f
  isSymmetricMonoidalFunctor f := hf _ _ f
  pullback_id := hid
  pullback_comp f g := hcomp _ _ _ f g
  boxtimes Y Y' := lift (fst _ _ ≫ single hf (fst Y Y')) (snd _ _ ≫ single hf (snd Y Y')) ≫
    (Operators.exists_tensorProduct (cat (Y ⊗ Y'))).choose
  boxtimes_natural {Y₁ Y₂ Y₁' Y₂'} f g := by
    have := (underlyingQCat (cat (Y₁ ⊗ Y₂))).property
    have h := (Operators.areNaturallyEquivalent_lift_comp_tensor (hf _ _ (f ⊗ₘ g))
      (Operators.exists_tensorProduct (cat (Y₁' ⊗ Y₂'))).choose_spec
      (Operators.exists_tensorProduct (cat (Y₁ ⊗ Y₂))).choose_spec
      (fst _ _ ≫ single hf (fst Y₁' Y₂')) (snd _ _ ≫ single hf (snd Y₁' Y₂'))).symm
    have e : lift ((fst _ _ ≫ single hf (fst Y₁' Y₂')) ≫ single hf (f ⊗ₘ g))
          ((snd _ _ ≫ single hf (snd Y₁' Y₂')) ≫ single hf (f ⊗ₘ g)) =
        (single hf f ⊗ₘ single hf g) ≫
          lift (fst _ _ ≫ single hf (fst Y₁ Y₂)) (snd _ _ ≫ single hf (snd Y₁ Y₂)) := by
      rw [Category.assoc, Category.assoc, single_comp hf hcomp, single_comp hf hcomp,
        tensorHom_fst, tensorHom_snd, ← single_comp hf hcomp, ← single_comp hf hcomp, comp_lift,
        tensorHom_fst_assoc, tensorHom_snd_assoc]
    exact cast (congrArg (AreNaturallyEquivalent _) ((congrArg (· ≫ _) e).trans
      (Category.assoc _ _ _))) h
  isTensorProduct Y := by
    refine FoundationalLemmas.isTensorProduct_of_areNaturallyEquivalent
      (Operators.exists_tensorProduct (cat Y)).choose_spec ?_
    have h := Operators.areNaturallyEquivalent_lift_comp_tensor (hf _ _ (lift (𝟙 Y) (𝟙 Y)))
      (Operators.exists_tensorProduct (cat (Y ⊗ Y))).choose_spec
      (Operators.exists_tensorProduct (cat Y)).choose_spec
      (fst _ _ ≫ single hf (fst Y Y)) (snd _ _ ≫ single hf (snd Y Y))
    have e : lift ((fst _ _ ≫ single hf (fst Y Y)) ≫ single hf (lift (𝟙 Y) (𝟙 Y)))
        ((snd _ _ ≫ single hf (snd Y Y)) ≫ single hf (lift (𝟙 Y) (𝟙 Y))) = 𝟙 _ := by
      rw [Category.assoc, Category.assoc, single_comp hf hcomp, single_comp hf hcomp, lift_fst,
        lift_snd, single_id hf hid, Category.comp_id, Category.comp_id, lift_fst_snd]
    exact cast (congrArg (AreNaturallyEquivalent · _) ((congrArg (· ≫ _) e).trans
      (Category.id_comp _))) h
  unitPt := (Operators.exists_unitObject (cat (𝟙_ _))).choose
  isUnitObject_unitPt := (Operators.exists_unitObject (cat (𝟙_ _))).choose_spec

end OfPullback

variable (T : AlgebraicGeometry.DModuleTheory.{u}) {Y Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u}

/-- `⊗^!` is a tensor product of `D(Y)`. -/
theorem isTensorProduct_tensor (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    (T.cat Y).IsTensorProduct (T.tensor Y) :=
  T.isTensorProduct Y

/-- The exterior product is determined by the pullbacks and tensor products:
`M ⊠ N ≃ pr₁^! M ⊗^! pr₂^! N`. -/
theorem areNaturallyEquivalent_boxtimes {P : T.D (Y ⊗ Y') ⊗ T.D (Y ⊗ Y') ⟶ T.D (Y ⊗ Y')}
    (hP : (T.cat (Y ⊗ Y')).IsTensorProduct P) :
    AreNaturallyEquivalent (T.boxtimes Y Y')
      ((T.upperShriek (fst Y Y') ⊗ₘ T.upperShriek (snd Y Y')) ≫ P) := by
  have := T.quasicategory (Y ⊗ Y')
  have h : AreNaturallyEquivalent (T.boxtimes Y Y' ≫ T.upperShriek (fst Y Y' ⊗ₘ snd Y Y'))
      ((T.upperShriek (fst Y Y') ⊗ₘ T.upperShriek (snd Y Y')) ≫ T.boxtimes _ _) :=
    T.boxtimes_natural (fst Y Y') (snd Y Y')
  have h' := h.comp_right (T.upperShriek (lift (𝟙 (Y ⊗ Y')) (𝟙 (Y ⊗ Y'))))
  rw [Category.assoc, ← T.upperShriek_comp, lift_map, Category.id_comp, Category.id_comp,
    lift_fst_snd, T.upperShriek_id, Category.comp_id, Category.assoc] at h'
  exact h'.trans ((FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct
    (isTensorProduct_tensor T (Y ⊗ Y')) hP).comp_left _)

/-- The exterior product is symmetric: `N ⊠ M ≃ σ^!(M ⊠ N)` for the swap `σ : Y' × Y → Y × Y'`. -/
theorem areNaturallyEquivalent_boxtimes_swap :
    AreNaturallyEquivalent (lift (snd _ _) (fst _ _) ≫ T.boxtimes Y' Y)
      (T.boxtimes Y Y' ≫ T.upperShriek (lift (snd Y' Y) (fst Y' Y))) := by
  have := T.quasicategory (Y' ⊗ Y)
  have hP := isTensorProduct_tensor T (Y' ⊗ Y)
  have hQ := isTensorProduct_tensor T (Y ⊗ Y')
  have h₁ := (areNaturallyEquivalent_boxtimes T hP).comp_left
    (lift (snd (T.D Y) (T.D Y')) (fst (T.D Y) (T.D Y')))
  have h₂ := (areNaturallyEquivalent_boxtimes T hQ).comp_right
    (T.upperShriek (lift (snd Y' Y) (fst Y' Y)))
  have h₃ := Operators.areNaturallyEquivalent_lift_comp_tensor
    (T.isSymmetricMonoidalFunctor (lift (snd Y' Y) (fst Y' Y))) hQ hP
    (fst (T.D Y) (T.D Y') ≫ T.upperShriek (fst Y Y'))
    (snd (T.D Y) (T.D Y') ≫ T.upperShriek (snd Y Y'))
  have h₄ := (FoundationalLemmas.areNaturallyEquivalent_braiding_tensor hP).comp_left
    (T.upperShriek (snd Y' Y) ⊗ₘ T.upperShriek (fst Y' Y))
  have e₁ : (fst (T.D Y) (T.D Y') ≫ T.upperShriek (fst Y Y')) ≫
      T.upperShriek (lift (snd Y' Y) (fst Y' Y)) = fst _ _ ≫ T.upperShriek (snd Y' Y) := by
    rw [Category.assoc, ← T.upperShriek_comp, lift_fst]
  have e₂ : (snd (T.D Y) (T.D Y') ≫ T.upperShriek (snd Y Y')) ≫
      T.upperShriek (lift (snd Y' Y) (fst Y' Y)) = snd _ _ ≫ T.upperShriek (fst Y' Y) := by
    rw [Category.assoc, ← T.upperShriek_comp, lift_snd]
  have h₃' : AreNaturallyEquivalent ((T.upperShriek (snd Y' Y) ⊗ₘ T.upperShriek (fst Y' Y)) ≫
      T.tensor (Y' ⊗ Y)) (((T.upperShriek (fst Y Y') ⊗ₘ T.upperShriek (snd Y Y')) ≫
        T.tensor (Y ⊗ Y')) ≫ T.upperShriek (lift (snd Y' Y) (fst Y' Y))) :=
    cast (congrArg (fun t => AreNaturallyEquivalent (t ≫ T.tensor (Y' ⊗ Y)) _)
      (congrArg₂ lift e₁ e₂)) h₃
  rw [lift_map_assoc] at h₁
  rw [comp_lift_assoc, tensorHom_snd, tensorHom_fst] at h₄
  exact h₁.trans (h₄.trans (h₃'.trans h₂.symm))

/-- A pullback of a unit object is a unit object. -/
theorem isUnitObject_upperShriek (f : Y ⟶ Y') {x : T.D Y' _⦋0⦌} (hx : (T.cat Y').IsUnitObject x) :
    (T.cat Y).IsUnitObject ((T.upperShriek f).app _ x) :=
  ((FoundationalLemmas.isUnitVertex_of_isUnitObject hx).map
    (T.isSymmetricMonoidalFunctor f)).isUnitObject (T.cat Y).isSymmetricMonoidal

/-- The unit is neutral: `M ⊠ k ≃ pr₁^! M`. -/
theorem areNaturallyEquivalent_boxtimes_unit :
    AreNaturallyEquivalent (lift (𝟙 (T.D Y)) (const T.unitPt) ≫ T.boxtimes Y _)
      (T.upperShriek (fst Y _)) := by
  have := T.quasicategory (Y ⊗ 𝟙_ _)
  have hP := isTensorProduct_tensor T (Y ⊗ 𝟙_ _)
  have h := (areNaturallyEquivalent_boxtimes T hP).comp_left (lift (𝟙 (T.D Y)) (const T.unitPt))
  have h' := (FoundationalLemmas.areNaturallyEquivalent_tensor_const hP
    (isUnitObject_upperShriek T (snd Y _) T.isUnitObject_unitPt)).comp_left
      (T.upperShriek (fst Y _))
  rw [lift_map_assoc, Category.id_comp, const_comp] at h
  rw [comp_lift_assoc, Category.comp_id, comp_const] at h'
  exact h.trans h'

/-- `ω_Y` is a unit object of `D(Y)`. -/
theorem isUnitObject_omega (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    (T.cat Y).IsUnitObject (T.omega Y) :=
  isUnitObject_upperShriek T (toUnit Y) T.isUnitObject_unitPt

end DModuleTheory

open DerivedGeometry DerivedGeometry.Prestack

variable (k : Type u) [CommRing k]

/-- The points of a prestack over the algebras over `k`. -/
def pointsOverRing : (AffineScheme.{u}ᵒᵖ ⥤ Type u) ⥤ (CommAlgCat.{u} k ⥤ Type u) :=
  (Functor.whiskeringLeft _ _ _).obj
    (forget₂ (CommAlgCat.{u} k) CommRingCat.{u} ⋙ AffineScheme.equivCommRingCat.inverse.rightOp)

/-- The theory of D-modules over a ring `k` that contains `ℚ`: quasi-coherent sheaves on de Rham
prestacks. -/
def dmoduleTheory [Algebra ℚ k] : AlgebraicGeometry.DModuleTheory.{u} :=
  have := quasicategory_dgAlgebra (k := k)
  have hk := isCoCartesianFamily_moduleFamilyProj k
  let Φ := pointsOverRing k ⋙ deRhamOfFunctor
  DModuleTheory.ofPullback
    (cat := fun Y => ⟨_, qcohProj (Φ.obj Y), isSymmetricMonoidal_qcohProj hk _⟩)
    (pullback := fun _ _ f => Prestack.pullback (Φ.map f))
    (fun _ _ f => isSymMonFunctor_pullback hk (Φ.map f))
    (fun Y => (congrArg Prestack.pullback (Φ.map_id Y)).trans (pullback_id _))
    (fun _ _ _ f g => (congrArg Prestack.pullback (Φ.map_comp f g)).trans (pullback_comp _ _))

end ComplementaryLemmas
