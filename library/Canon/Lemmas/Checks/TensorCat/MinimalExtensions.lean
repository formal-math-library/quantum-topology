/-
The examples and the dimension formula for minimal non-degenerate extensions.
-/
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.ModularExtension.Minimal.SlightlyDegenerateDimension
import Canon.ModularExtension.MinimalClasses
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# Minimal non-degenerate extensions: examples, dimension and symmetries

`TensorCat.MinimalMext B` is the set of classes of minimal non-degenerate extensions of a braided
fusion category `B`.  Section 4.1 of Lan, Kong and Wen gives an extension of each symmetric
category, the dimension that all extensions have, and an action of the autoequivalences of `B` on
the classes.  They are proved here without unitarity.

* `isMinimalExtension_ofBraided` (Example 4.7): a symmetric fusion category embeds in its Drinfeld
  centre as a minimal extension, so it has a class.
* `globalDim_eq_mul`: the dimension of an extension of `B` is the product of the dimensions of `B`
  and of its Müger centre, so it depends on `B` only.
* `exists_perm` (Remark 4.10): a braided autoequivalence of `B` permutes the classes.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace Checks.MinimalExtensions

section Centre

variable (E : Type u) [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [SymmetricCategory E] [IsFusion ℂ E]

/-- **Example 4.7.**  The Drinfeld centre of a symmetric fusion category, with the embedding by the
braiding, is a minimal non-degenerate extension of it. -/
theorem isMinimalExtension_ofBraided : IsMinimalExtension (DrinfeldCenter.ofBraided E) := by
  have hmap : (mugerCenter E).map (DrinfeldCenter.ofBraided E) =
      (DrinfeldCenter.ofBraided E).essImage := by
    ext Y
    constructor
    · rintro ⟨X, -, ⟨i⟩⟩
      exact ⟨X, ⟨i⟩⟩
    · rintro ⟨X, ⟨i⟩⟩
      exact ⟨X, (mugerCenter_iff E).2 fun Z => SymmetricCategory.symmetry X Z, ⟨i⟩⟩
  obtain ⟨R⟩ := IsMultitensor.rigid (k := ℂ) (C := E)
  refine
    { isFusion := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
      hasTrivialMugerCenter := DrinfeldCenter.hasTrivialMugerCenter_of_isFusion ℂ inferInstance
      additive := DrinfeldCenter.additive_ofBraided
      linear := DrinfeldCenter.linear_ofBraided ℂ
      full := DrinfeldCenter.full_ofBraided
      faithful := DrinfeldCenter.faithful_ofBraided
      centralizer_map_mugerCenter := ?_ }
  rw [hmap]
  ext Y
  rw [DrinfeldCenter.centralizer_essImage_ofBraided_iff]
  constructor
  · intro h
    have hcomm : ∀ U : E, 𝟙 ((DrinfeldCenter.forget E).obj Y) ▷ U ≫
        (DrinfeldCenter.halfBraiding Y U).hom =
          (β_ ((DrinfeldCenter.forget E).obj Y) U).hom ≫ U ◁ 𝟙 ((DrinfeldCenter.forget E).obj Y) :=
      fun U => by
        rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id,
          h U, SymmetricCategory.braiding_swap_eq_inv_braiding]
    let g : (DrinfeldCenter.ofBraided E).obj ((DrinfeldCenter.forget E).obj Y) ⟶ Y :=
      DrinfeldCenter.homMk (𝟙 ((DrinfeldCenter.forget E).obj Y)) hcomm
    have : IsIso ((DrinfeldCenter.forget E).map g) :=
      inferInstanceAs (IsIso (𝟙 ((DrinfeldCenter.forget E).obj Y)))
    have : IsIso g := isIso_of_reflects_iso g (DrinfeldCenter.forget E)
    exact ⟨(DrinfeldCenter.forget E).obj Y, ⟨asIso g⟩⟩
  · rintro ⟨X, ⟨i⟩⟩ U
    have h : (β_ X U).hom ≫ U ◁ (DrinfeldCenter.forget E).map i.hom =
        (DrinfeldCenter.forget E).map i.hom ▷ U ≫ (DrinfeldCenter.halfBraiding Y U).hom :=
      (DrinfeldCenter.halfBraiding_comm i.hom U).symm
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding,
      ← cancel_epi ((DrinfeldCenter.forget E).map i.hom ▷ U), ← h]
    exact (BraidedCategory.braiding_naturality_left ((DrinfeldCenter.forget E).map i.hom) U).symm

end Centre

section Classes

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- **Remark 4.10.**  A linear braided autoequivalence `φ` of `B` permutes the classes of its
minimal extensions: it takes that of `(M, ι)` to that of `(M, φ ⋙ ι)`. -/
theorem exists_perm (φ : B ≌ B) [φ.functor.Braided] [φ.functor.Additive] [φ.functor.Linear ℂ] :
    ∃ σ : Equiv.Perm (MinimalMext B), ∀ E : MinimalExtension B, σ (MinimalMext.mk E) =
      MinimalMext.mk ⟨E.carrier, φ.functor ⋙ E.ι, E.isMinimalExtension.equivalence_comp φ.functor
        (IsTensorFunctor.of_isEquivalence φ.functor)⟩ := by
  let _ : φ.inverse.Braided := inverseBraided φ
  have : φ.IsMonoidal := isMonoidal_inverseMonoidal φ
  have hu : NatTrans.IsMonoidal φ.unitIso.inv :=
    have : NatTrans.IsMonoidal φ.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal φ.unit)
    inferInstance
  have hc : NatTrans.IsMonoidal φ.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal φ.counit)
  let f : MinimalMext B → MinimalMext B := Quot.map
    (fun E => ⟨E.carrier, φ.functor ⋙ E.ι, E.isMinimalExtension.equivalence_comp φ.functor
      (IsTensorFunctor.of_isEquivalence φ.functor)⟩)
    fun _ _ h => IsEquivalentExtension.precomp φ.functor h
  let g : MinimalMext B → MinimalMext B := Quot.map
    (fun E => ⟨E.carrier, φ.inverse ⋙ E.ι, E.isMinimalExtension.equivalence_comp φ.inverse
      (IsTensorFunctor.of_isEquivalence φ.inverse)⟩)
    fun _ _ h => IsEquivalentExtension.precomp φ.inverse h
  refine ⟨⟨f, g, ?_, ?_⟩, fun E => rfl⟩
  · rintro ⟨E⟩
    let e := (Functor.associator φ.inverse φ.functor E.ι).symm ≪≫
      Functor.isoWhiskerRight φ.counitIso E.ι ≪≫ E.ι.leftUnitor
    have : NatTrans.IsMonoidal e.hom := inferInstanceAs
      (NatTrans.IsMonoidal ((Functor.associator φ.inverse φ.functor E.ι).inv ≫
        Functor.whiskerRight φ.counitIso.hom E.ι ≫ E.ι.leftUnitor.hom))
    exact Quot.sound (IsEquivalentExtension.of_iso e)
  · rintro ⟨E⟩
    let e := (Functor.associator φ.functor φ.inverse E.ι).symm ≪≫
      Functor.isoWhiskerRight φ.unitIso.symm E.ι ≪≫ E.ι.leftUnitor
    have : NatTrans.IsMonoidal e.hom := inferInstanceAs
      (NatTrans.IsMonoidal ((Functor.associator φ.functor φ.inverse E.ι).inv ≫
        Functor.whiskerRight φ.unitIso.inv E.ι ≫ E.ι.leftUnitor.hom))
    exact Quot.sound (IsEquivalentExtension.of_iso e)

end Classes

section Dimension

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B]

/-- **The dimension of an extension** is the product of the dimensions of the category and of its
Müger centre. -/
theorem globalDim_eq_mul (E : MinimalExtension B) [RightRigidCategory E.carrier] :
    globalDim ℂ E.carrier =
      globalDim ℂ B * globalDim ℂ (mugerCenter B).FullSubcategory := by
  classical
  have : IsFusion ℂ (mugerCenter B).FullSubcategory := isFusion_mugerCenter ℂ
  have : Finite (SimpleClass E.carrier) := SimpleClass.finite_of_isFiniteAbelian ℂ E.carrier
  let _ : Fintype (SimpleClass E.carrier) := Fintype.ofFinite _
  let _ := IsLocallyFinite.toAbelian ℂ (mugerCenter B).FullSubcategory
  have hmap : (mugerCenter B).map E.ι = ((mugerCenter B).ι ⋙ E.ι).essImage := by
    ext Y
    exact ⟨fun ⟨X, hX, ⟨i⟩⟩ => ⟨⟨X, hX⟩, ⟨i⟩⟩, fun ⟨X, ⟨i⟩⟩ => ⟨X.obj, X.property, ⟨i⟩⟩⟩
  have hthick : IsThickMonoidal ((mugerCenter B).ι ⋙ E.ι).essImage := isThickMonoidal_essImage _
  have h := sum_squaredNorm_mul_sum_centralizer ℂ E.isMinimalExtension.hasTrivialMugerCenter
    ((mugerCenter B).ι ⋙ E.ι).essImage
  rw [← hmap, E.isMinimalExtension.centralizer_map_mugerCenter, hmap] at h
  rw [globalDim_eq_sum_essImage E.ι, globalDim_eq_sum_essImage ((mugerCenter B).ι ⋙ E.ι), mul_comm,
    h]

end Dimension

end Checks.MinimalExtensions
