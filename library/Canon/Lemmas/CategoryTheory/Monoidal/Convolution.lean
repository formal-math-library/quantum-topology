import Canon.Lemmas.CategoryTheory.Monoidal.PlacedSystems
import Canon.Lemmas.CategoryTheory.Monoidal.TensorReflection
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Convolution products

Let symmetric monoidal categories with pullback functors be given over the objects of a cartesian
monoidal category, and let `U` be a commutative monoid object.  If the exterior products of objects
over `U` can be pushed forward along the multiplication `U ⊗ U ⟶ U`, and the unit along the unit of
`U`, in a way that is compatible with products and tensor products, then the category over `U` is
symmetric monoidal for the convolution product.  The coherence needs no calculation: exterior
products are the tensor products of graded systems, and the convolution is their reflection.

## Main definitions and results

* `CategoryTheory.TensorPullback.KeepsUniversal`: arrows that stay universal.
* `CategoryTheory.tensorReflected_of_keepsUniversal`: they give tensor reflections.
* `CategoryTheory.HasConvolution F U`: the condition.
* `CategoryTheory.convolution`, `CategoryTheory.symmetricConvolution`: the tensor product.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal GradedSystem

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S] {𝒜 : S → Type u₂}
  [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)]
  (F : TensorPullback 𝒜) {U : S}

namespace TensorPullback

/-- An arrow from an object over `E` to the pullback of an object over `U` that stays universal
after products with other objects and tensor products. -/
def KeepsUniversal {E : S} {d : E ⟶ U} {c : 𝒜 E} {c' : 𝒜 U} (a : c ⟶ (F.map d).obj c') : Prop :=
  ∀ (B : S) (K : 𝒜 (U ⊗ B)), (F.map (d ▷ B)).IsUniversalArrowTo
    (((F.map (fst E B)).map a ≫ (F.comp rfl).hom.app c' ≫
      (F.comp (whiskerRight_fst d B)).inv.app c') ▷ (F.map (d ▷ B)).obj K ≫
        μ (F.map (d ▷ B)) ((F.map (fst U B)).obj c') K)

end TensorPullback

variable {F}

attribute [local instance] Hom.monoid Hom.commMonoid

section Tensor

variable [MonObj U]

theorem isUniversal_placed_tensor {E B : S} (d : E ⟶ U) (c : 𝒜 E) {Y : GradedSystem F U}
    {j : Y.index B} (hj : Y.IsUniversal j) :
    (placed F d c ⊗ Y).IsUniversal (E := E ⊗ B) (fst E B, Y.restrict (snd E B) j) := by
  have h := (isUniversal_placed d c).tensor hj
  have e : (placed F d c).restrict (fst E B) (𝟙 E) = fst E B := Category.comp_id (fst E B)
  rw [e] at h
  exact h

variable {E : S} {d : E ⟶ U} {c : 𝒜 E} {c' : 𝒜 U} (a : c ⟶ (F.map d).obj c')

theorem restrict_whiskerRight {B : S} {Y : GradedSystem F U} (j : Y.index B) :
    (placed F (𝟙 U) c' ⊗ Y).restrict (d ▷ B) (fst U B, Y.restrict (snd U B) j) =
      (ofArrow a ▷ Y).index (fst E B, Y.restrict (snd E B) j) :=
  Prod.ext (whiskerRight_fst d B) ((Y.restrict_comp _ _ _).symm.trans
    (congrArg (Y.restrict · j) (whiskerRight_snd d B)))

theorem isUniversalArrowTo_ofArrow (ha : F.KeepsUniversal a) {B : S} {Y : GradedSystem F U}
    (j : Y.index B) : (F.map (d ▷ B)).IsUniversalArrowTo
      ((ofArrow a ▷ Y).app (fst E B, Y.restrict (snd E B) j) ≫
        ((placed F (𝟙 U) c' ⊗ Y).iso (d ▷ B) (restrict_whiskerRight a j)).inv) := by
  let i := Y.iso (d ▷ B) (Prod.ext_iff.1 (restrict_whiskerRight a j)).2
  have e : (ofArrow a ▷ Y).app (fst E B, Y.restrict (snd E B) j) ≫
      ((placed F (𝟙 U) c' ⊗ Y).iso (d ▷ B) (restrict_whiskerRight a j)).inv =
        (F.map (fst E B)).obj c ◁ i.inv ≫ ((F.map (fst E B)).map a ≫ (F.comp rfl).hom.app c' ≫
          (F.comp (whiskerRight_fst d B)).inv.app c') ▷ (F.map (d ▷ B)).obj _ ≫
            μ (F.map (d ▷ B)) ((F.map (fst U B)).obj c') _ := by
    change (((F.map (fst E B)).map a ≫ (F.comp rfl).hom.app c') ⊗ₘ 𝟙 _) ≫
      ((F.comp (whiskerRight_fst d B)).inv.app c' ⊗ₘ i.inv) ≫ μ (F.map (d ▷ B)) _ _ = _
    rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, tensorHom_def', Category.assoc,
      Category.assoc]
  rw [e]
  exact (Functor.IsUniversalArrowTo.precomp_iff (whiskerLeftIso _ i.symm).hom _).2 (ha B _)

/-- An arrow that stays universal is universal among graded systems, after tensor products. -/
theorem isTensorLocal_ofArrow (ha : F.KeepsUniversal a) :
    ObjectProperty.isTensorLocal (· ∈ Set.range (overBase F U).obj)
      (ObjectProperty.homMk (ofArrow a) : (⟨placed F d c, E, 𝟙 E, isUniversal_placed d c⟩ :
        (represented F U).FullSubcategory) ⟶ (overBase F U).obj c') := by
  rintro ⟨Y, B, j, hj⟩ _ ⟨e, rfl⟩
  have h := bijective_comp (e := e) (ofArrow a ▷ Y) (restrict_whiskerRight a j)
    (isUniversal_placed_tensor d c hj) (isUniversal_placed_tensor (𝟙 U) c' hj)
    (isUniversalArrowTo_ofArrow a ha j _)
  exact ((represented F U).fullyFaithfulι.homEquiv.symm.bijective.comp h).comp
    (represented F U).fullyFaithfulι.homEquiv.bijective

/-- A represented system has a tensor reflection if the object at a universal index has an arrow
that stays universal. -/
theorem tensorReflected_of_keepsUniversal (X : (represented F U).FullSubcategory)
    {i : X.obj.index E} (hi : X.obj.IsUniversal i) (hd : X.obj.degree i = d)
    {a : X.obj.obj i ⟶ (F.map d).obj c'} (ha : F.KeepsUniversal a) :
    tensorReflected (overBase F U) X := by
  subst hd
  exact (tensorReflected (overBase F U)).prop_of_iso (ObjectProperty.isoMk _ (ofIsUniversal hi))
    ⟨c', _, isTensorLocal_ofArrow a ha⟩

variable (F U) in
/-- Tensor products over `U` and the unit can be pushed forward along multiplication and the unit of
`U`, in a way that is compatible with products and tensor products. -/
class HasConvolution : Prop where
  exists_one : ∃ (c : 𝒜 U) (a : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map (1 : 𝟙_ S ⟶ U)).obj c), F.KeepsUniversal a
  exists_mul (c c' : 𝒜 U) : ∃ (e : 𝒜 U) (a : (F.map (fst U U)).obj c ⊗ (F.map (snd U U)).obj c' ⟶
    (F.map (fst U U * snd U U)).obj e), F.KeepsUniversal a

theorem isUniversal_tensor_overBase (c c' : 𝒜 U) :
    ((overBase F U).obj c ⊗ (overBase F U).obj c').obj.IsUniversal (E := U ⊗ U)
      (fst U U, snd U U) := by
  have h := (isUniversal_placed (F := F) (𝟙 U) c).tensor (isUniversal_placed (F := F) (𝟙 U) c')
  have e : (placed F (𝟙 U) c).restrict (fst U U) (𝟙 U) = fst U U := Category.comp_id (fst U U)
  have e' : (placed F (𝟙 U) c').restrict (snd U U) (𝟙 U) = snd U U := Category.comp_id (snd U U)
  rw [e, e'] at h
  exact h

variable {D : Type*} [Category* D] (E' : D ⥤ 𝒜 U) [BraidedCategory S] [IsCommMonObj U]
  [HasConvolution F U]

instance [E'.EssSurj] : ReflectsTensor (E' ⋙ overBase F U) where
  tensorReflected_unit :=
    let ⟨_, _, ha⟩ := HasConvolution.exists_one (F := F) (U := U)
    tensorReflected_comp _ (tensorReflected_of_keepsUniversal _ (i := PUnit.unit)
      (fun _ _ => ⟨toUnit _, rfl, fun _ _ => toUnit_unique _ _⟩) rfl ha)
  tensorReflected_tensor c c' :=
    let ⟨_, _, ha⟩ := HasConvolution.exists_mul (F := F) (E'.obj c) (E'.obj c')
    tensorReflected_comp _ (tensorReflected_of_keepsUniversal _ (isUniversal_tensor_overBase _ _)
      (congrArg₂ (· * ·) (Category.comp_id _) (Category.comp_id _)) ha)

variable (F) [E'.IsEquivalence]

/-- **The convolution product**, on a category equivalent to that over `U`. -/
abbrev convolution : MonoidalCategory D :=
  inferInstanceAs (MonoidalCategory (Reflected (E' ⋙ overBase F U)))

/-- The convolution product is symmetric. -/
abbrev symmetricConvolution :
    letI := convolution F E'
    SymmetricCategory D :=
  inferInstanceAs (SymmetricCategory (Reflected (E' ⋙ overBase F U)))

end Tensor

end CategoryTheory

end
