import Canon.BraidedDualizability.Invertible.Sanity
import Canon.HigherFusion.GappedBoundary.InvertibleBraided
import Canon.HigherFusion.GappedBoundary.InvertibleBraided.Sanity.DivisibleModules
import Canon.Lemmas.BraidedDualizability.FamilyDual.Braided
import Canon.Lemmas.Checks.PrTensor.CompactFunctors
import Canon.Lemmas.FurtherTheory.AlgTwoRex
import Canon.Lemmas.FurtherTheory.RegularRepresentation
import Canon.Lemmas.HigherFusion.GappedBoundary.IndCompletionUnique
import Canon.Lemmas.HigherFusion.GappedBoundary.InvertibleBraidedIdempotent
import Canon.Lemmas.HigherFusion.GappedBoundary.InvertibleTransparent
import Canon.Lemmas.HigherFusion.GappedBoundary.NonzeroFiniteSpaces
import Canon.Lemmas.HigherFusion.GappedBoundary.RightExactTensor
import Canon.Lemmas.Links2.CentralRestriction.Forget
import Canon.Lemmas.PrTensor.IndCompletion
import Canon.Lemmas.PrTensor.RepVectCentral
import Canon.Lemmas.TensorCat.ZeroMonoidal
import Canon.Published2.CentralRestriction.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for invertible braided tensor categories

* The finite-dimensional vector spaces are invertible and the zero category is not.
* An invertible category with a field of endomorphisms of the unit has only the scalars there, so
  finite-dimensional vector spaces over a larger field are not invertible.
* The arrows of finite-dimensional vector spaces are not invertible either, although their unit
  has only scalar endomorphisms: invertibility is more than a simple unit.
* The category of all vector spaces is not: it has no ind-completion in the presentable setting.
* The nonzero finite-dimensional vector spaces are not, having no initial object, although their
  ind-completion is the unit of the presentable setting.
* Invertibility passes along braided equivalences, and holds of every ind-completion or of none.
* An invertible category has no transparent simple object besides the unit.
* The cells are those of finitely cocomplete categories: their objects are the ind-completions of
  braided categories with finite colimits and a right exact tensor product, their 2-morphisms those
  of categories with finite colimits on which the compact objects act, and in a sub-4-category with
  exactly these cells invertibility is the same.
* Cells of the presentable Morita 4-category that are not among them: the families of vector spaces
  on infinitely many points, the representations of an infinite group, their forgetful functor,
  these representations as a bimodule category over themselves, the vector spaces with their
  action on one side, and the `k[X]`-modules on which `X` acts surjectively.
-/

namespace HigherFusion

namespace InvertibleBraidedSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor BraidedDualizability

universe u

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (k : Type u) [Field k]

/-- The finite-dimensional vector spaces are invertible: their ind-completion is the category of
all vector spaces, the unit object. -/
theorem fgModuleCat : IsInvertibleBraidedCategory k (FGModuleCat.{u} k) := by
  suffices h : ∃ (X : BrTensCat k) (I : FGModuleCat.{u} k ⥤ X.carrier) (_ : I.Braided)
      (_ : I.Additive) (_ : I.Linear k),
      IsIndCompletion I ∧ IsInvertibleBraidedCategory.IsObj X ∧
        IsInvertibleBraidedCategory.HasInverse X by
    obtain ⟨X, I, _, _, _, hI, hX₀, hX⟩ := h
    exact ⟨inferInstance, ⟨TensorCat.isRightExactBilinear_curriedTensor_fgModuleCat k,
      X, I, inferInstance, inferInstance, inferInstance, hI, hX₀, hX⟩,
      X, I, inferInstance, inferInstance, inferInstance, hI, hX.top⟩
  refine ⟨BrTensCat.vect k, (ModuleCat.isFG k).ι, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, fun Y => ?_⟩, IsInvertibleBraidedCategory.isObj_vect k,
    IsInvertibleBraidedCategory.hasInverse_vect k⟩
  · exact (inferInstance :
      ((ModuleCat.isFG k).ι : FGModuleCat.{u} k ⥤ ModuleCat.{u} k).Braided)
  · exact inferInstanceAs ((ModuleCat.isFG k).ι : FGModuleCat.{u} k ⥤ ModuleCat.{u} k).Additive
  · exact inferInstanceAs (Functor.Linear k
      ((ModuleCat.isFG k).ι : FGModuleCat.{u} k ⥤ ModuleCat.{u} k))
  · exact inferInstanceAs ((ModuleCat.isFG k).ι : FGModuleCat.{u} k ⥤ ModuleCat.{u} k).Full
  · exact inferInstanceAs ((ModuleCat.isFG k).ι : FGModuleCat.{u} k ⥤ ModuleCat.{u} k).Faithful
  · exact fun X => PrTensorLemmas.isFinitelyPresentable_of_finite k X.obj
  · exact inferInstanceAs (HasFilteredColimitsOfSize.{u, u} (ModuleCat.{u} k))
  · obtain ⟨J, hJ, hJ', F, c, hc, h⟩ := PrTensorLemmas.exists_filtered_isColimit_fgModuleCat k Y
    exact ⟨J, hJ, hJ', F, c, hc, ⟨eqToIso h⟩⟩

/-- The zero category, the braided category with no simple object, is not invertible. -/
theorem not_zero : ¬ IsInvertibleBraidedCategory k TensorCat.ZeroCat.{u, u + 1} := by
  rintro ⟨-, -, X, I, _, _, _, -, h⟩
  refine not_isInvertibleObject_of_isZero ?_ h
  exact (I.map_isZero (TensorCat.ZeroCat.isZero _)).of_iso (Functor.Monoidal.εIso I)

variable {k} in
/-- In an invertible category with nonzero unit, an endomorphism of the unit that is zero or
invertible together with all its differences from scalars is a scalar: the unit of the product
with the inverse has only scalars as endomorphisms, and the product keeps invertible ones. -/
theorem exists_eq_smul_id {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] [BraidedCategory B] (h : IsInvertibleBraidedCategory k B)
    (hd : ∀ t : 𝟙_ B ⟶ 𝟙_ B, t ≠ 0 → IsIso t) (s : 𝟙_ B ⟶ 𝟙_ B) :
    ∃ z : k, s = z • 𝟙 (𝟙_ B) := by
  obtain ⟨-, -, X, I, _, _, _, -, Y, P, ⟨T⟩, hP⟩ := h
  let φ : (𝟙_ B ⟶ 𝟙_ B) → (𝟙_ P.1.carrier ⟶ 𝟙_ P.1.carrier) := fun t =>
    TensorCat.unitEndMap T.functor (Prod.mkHom (TensorCat.unitEndMap I t) (𝟙 (𝟙_ Y.1.carrier)))
  obtain ⟨z, hz⟩ := hP.exists_eq_smul_id (φ s)
  refine ⟨z, sub_eq_zero.1 (Classical.byContradiction fun hne => ?_)⟩
  have hlin : TensorCat.unitEndMap I (s - z • 𝟙 _) = TensorCat.unitEndMap I s - z • 𝟙 _ := by
    simp [TensorCat.unitEndMap, Functor.map_sub, Functor.map_smul]
  have h0 : φ (s - z • 𝟙 _) = 0 := by
    change TensorCat.unitEndMap T.functor (Prod.mkHom (TensorCat.unitEndMap I (s - z • 𝟙 _)) _) = _
    rw [hlin, unitEndMap_sub_smul_of_linear_left T.functor
      (T.isDeligneKellyProduct.isCocontinuousBilinear.2 _)]
    exact sub_eq_zero.2 hz
  have := hd _ hne
  refine hP.not_isZero_tensorUnit ((IsZero.iff_id_eq_zero _).2 ?_)
  have h1 : φ ((s - z • 𝟙 _) ≫ inv (s - z • 𝟙 _)) = 0 := by
    change TensorCat.unitEndMap T.functor (Prod.mkHom (TensorCat.unitEndMap I (_ ≫ _)) _) = _
    rw [TensorCat.unitEndMap_comp, unitEndMap_mkHom_comp_id]
    change φ (s - z • 𝟙 _) ≫ _ = _
    rw [h0, zero_comp]
  rw [IsIso.hom_inv_id] at h1
  refine Eq.trans ?_ h1
  change _ = TensorCat.unitEndMap T.functor (Prod.mkHom (TensorCat.unitEndMap I (𝟙 _)) _)
  rw [TensorCat.unitEndMap_id]
  exact (TensorCat.unitEndMap_id T.functor).symm

variable {k} in
/-- Invertibility does not depend on the ind-completion: every braided linear functor that
exhibits a braided tensor category of the presentable setting as the ind-completion of an
invertible category has invertible target. -/
theorem isInvertibleObject_of_isIndCompletion {B : Type (u + 1)} [Category.{u} B] [Preadditive B]
    [Linear k B] [MonoidalCategory B] [BraidedCategory B] (h : IsInvertibleBraidedCategory k B)
    (X : BrTensCat k) (I : B ⥤ X.carrier) [I.Braided] [I.Linear k] (hI : IsIndCompletion I) :
    IsInvertibleObject (⊤ : SubBrTens k) ⟨X, trivial⟩ := by
  obtain ⟨-, -, X₀, I₀, _, _, _, hI₀, hX₀⟩ := h
  obtain ⟨E, _, _, ⟨_⟩⟩ := IndExtension.exists_braided_equivalence I I₀ hI hI₀
  exact isInvertibleObject_of_braided_equivalence (S := (⊤ : SubBrTens k))
    (X := ⟨X₀, trivial⟩) (X' := ⟨X, trivial⟩) E hX₀

variable {k} in
/-- Invertibility passes along braided linear equivalences. -/
theorem of_braided_equivalence {B B' : Type (u + 1)} [Category.{u} B] [Preadditive B]
    [Linear k B] [MonoidalCategory B] [BraidedCategory B] [Category.{u} B'] [Preadditive B']
    [Linear k B'] [MonoidalCategory B'] [BraidedCategory B'] (e : B' ⥤ B) [e.IsEquivalence]
    [e.Braided] [e.Additive] [e.Linear k] (h : IsInvertibleBraidedCategory k B) :
    IsInvertibleBraidedCategory k B' := by
  obtain ⟨hc, ⟨hb, X, I, _, _, _, hI, hX₀, hX⟩, -⟩ := h
  have hI' : IsIndCompletion (e ⋙ I) := by
    refine ⟨?_, ?_, fun Y => hI.isFinitelyPresentable_obj (e.obj Y), hI.hasFilteredColimits,
      fun Y => ?_⟩
    · have := hI.full
      infer_instance
    · have := hI.faithful
      infer_instance
    · obtain ⟨J, _, _, F, c, ⟨hc⟩, he⟩ := hI.exists_isColimit Y
      let i : (F ⋙ e.inv) ⋙ e ⋙ I ≅ F ⋙ I :=
        Functor.isoWhiskerLeft F (Functor.isoWhiskerRight e.asEquivalence.counitIso I) ≪≫
          Functor.isoWhiskerLeft F I.leftUnitor
      exact ⟨J, inferInstance, inferInstance, F ⋙ e.inv, (Cocone.precompose i.hom).obj c,
        ⟨(IsColimit.precomposeHomEquiv i c).symm hc⟩, he⟩
  exact ⟨⟨fun J _ _ => Adjunction.hasColimitsOfShape_of_equivalence e⟩,
    ⟨TensorCat.isRightExactBilinear_curriedTensor_of_equivalence e hb,
      X, e ⋙ I, inferInstance, inferInstance, inferInstance, hI', hX₀, hX⟩,
    X, e ⋙ I, inferInstance, inferInstance, inferInstance, hI', hX.top⟩

open scoped ModuleCat in
/-- Over the rational numbers, the finite-dimensional real vector spaces are not invertible: their
unit object, which is not zero, has all real numbers as endomorphisms. -/
theorem not_fgModuleCat_real : ¬ IsInvertibleBraidedCategory ℚ (FGModuleCat.{0} ℝ) := fun h => by
  obtain ⟨z, hz⟩ := exists_eq_smul_id h (fun t ht => by
    obtain ⟨c, rfl⟩ : ∃ c : ℝ, t = c • 𝟙 _ := ⟨(show ℝ from t.hom.hom (1 : ℝ)), by
      apply FGModuleCat.hom_ext
      exact LinearMap.ext_ring (show _ = (show ℝ from t.hom.hom (1 : ℝ)) * 1 by simp)⟩
    have hc : c ≠ 0 := fun h0 => ht (by simp [h0])
    exact ⟨c⁻¹ • 𝟙 _, by simp [hc], by simp [hc]⟩) (Real.sqrt 2 • 𝟙 _)
  have := LinearMap.congr_fun (congrArg (fun f => f.hom.hom) hz) (1 : ℝ)
  refine irrational_sqrt_two.ne_rat z ?_
  have h2 : Real.sqrt 2 * 1 = (z : ℚ) • (1 : ℝ) := this
  simpa [Rat.smul_def] using h2

/-- Scalars on the unit do not suffice: the symmetric category of arrows of finite-dimensional
vector spaces, tensored pointwise, is not invertible, the arrow `k ⟶ 0` being a proper idempotent
quotient of the unit. -/
theorem not_arrows :
    ¬ IsInvertibleBraidedCategory k (ComposableArrows (FGModuleCat.{u} k) 1) :=
  not_isInvertibleBraidedCategory_arrows k

/-- The unit of that category is not zero and has only scalar endomorphisms, as for an invertible
category. -/
theorem arrows_unit :
    ¬ IsZero (𝟙_ (ComposableArrows (FGModuleCat.{u} k) 1)) ∧
      ∀ t : 𝟙_ (ComposableArrows (FGModuleCat.{u} k) 1) ⟶ 𝟙_ _, ∃ z : k, t = z • 𝟙 _ := by
  refine ⟨fun h => ?_, arrows_exists_eq_smul_id k⟩
  have e : 𝟙 (𝟙_ (FGModuleCat.{u} k)) = 0 :=
    (congrArg (fun f => f.app 0) ((IsZero.iff_id_eq_zero _).1 h)).trans (NatTrans.app_zero _)
  exact one_ne_zero (α := k) (LinearMap.congr_fun (congrArg (fun f => f.hom.hom) e) (1 : k))

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- The category of all vector spaces is no example: it is not essentially small, so no locally
presentable category contains it as compact objects. -/
theorem not_moduleCat : ¬ IsInvertibleBraidedCategory k (ModuleCat.{u} k) := by
  rintro ⟨-, -, X, I, _, _, _, hI, -⟩
  have := X.isPrTensor.locallyPresentable
  obtain ⟨κ, hκ, _⟩ := IsLocallyPresentable.exists_cardinal.{u} X.carrier
  have := hI.full
  have := hI.faithful
  obtain ⟨Q, _, -, hQ⟩ :=
    ObjectProperty.EssentiallySmall.exists_small_le.{u} (isCardinalPresentable X.carrier κ)
  have hmem : ∀ c : Cardinal.{u}, Q.isoClosure (I.obj (ModuleCat.of k (c.out →₀ k))) := fun c => by
    refine hQ _ ?_
    have := hI.isFinitelyPresentable_obj (ModuleCat.of k (c.out →₀ k))
    exact isCardinalPresentable_of_le (κ := Cardinal.aleph0) _ (Cardinal.IsRegular.aleph0_le hκ.out)
  choose q hq e using hmem
  have hinj : Function.Injective fun c => (⟨q c, hq c⟩ : Subtype Q) := fun a b hab => by
    obtain ⟨i⟩ := e a
    obtain ⟨i'⟩ := e b
    have := (I.preimageIso (i ≪≫ eqToIso (congrArg Subtype.val hab) ≪≫ i'.symm)).toLinearEquiv
    simpa using this.rank_eq
  exact not_small_cardinal.{u, u} (small_of_injective hinj)

/-- A category with a right exact tensor product and all vector spaces, which are invertible, as its
ind-completion is no example unless it has finite colimits: the nonzero finite-dimensional vector
spaces have no initial object. -/
theorem not_nonzeroFinite :
    ¬ IsInvertibleBraidedCategory k (nonzeroFinite k).FullSubcategory := fun h =>
  have := h.1
  not_hasInitial_nonzeroFinite k inferInstance

/-- Their tensor product is right exact and their ind-completion is all vector spaces. -/
theorem nonzeroFinite_completion :
    TensorCat.IsRightExactBilinear k (curriedTensor (nonzeroFinite k).FullSubcategory) ∧
      IsIndCompletion (nonzeroFinite k).ι :=
  ⟨isRightExactBilinear_nonzeroFinite k, isIndCompletion_nonzeroFinite k⟩

variable {k} in
/-- An invertible braided category is non-degenerate: a simple object whose double braiding with
every object is the identity is the unit, when the unit is simple, as in a fusion category. So a
symmetric fusion category with more than one simple object is not invertible. -/
theorem nonempty_iso_tensorUnit_of_transparent {B : Type (u + 1)} [Category.{u} B] [Preadditive B]
    [Linear k B] [MonoidalCategory B] [BraidedCategory B] [HasKernels B]
    (h : IsInvertibleBraidedCategory k B) {g : B} [Simple g] [Simple (𝟙_ B)]
    (hg : ∀ Y : B, (β_ g Y).hom ≫ (β_ Y g).hom = 𝟙 _) : Nonempty (g ≅ 𝟙_ B) := by
  by_contra hne
  refine Simple.not_isZero g (h.isZero_of_transparent hg fun f =>
    Classical.byContradiction fun hf => hne ?_)
  have := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm⟩

/-! ### The cells of finitely cocomplete categories -/

open IsInvertibleBraidedCategory

variable {k} in
/-- The definition says no more than invertibility by cells of finitely cocomplete categories: an
ind-completion is an object among these cells and invertibility by them implies invertibility in
the whole presentable Morita 4-category. -/
theorem iff_hasInverse {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] [BraidedCategory B] :
    IsInvertibleBraidedCategory k B ↔
      HasFiniteColimits B ∧ TensorCat.IsRightExactBilinear k (curriedTensor B) ∧
        ∃ (X : BrTensCat k) (I : B ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive) (_ : I.Linear k),
          IsIndCompletion I ∧ HasInverse X :=
  ⟨fun ⟨hc, ⟨hb, X, I, i₁, i₂, i₃, hI, _, hX⟩, _⟩ => ⟨hc, hb, X, I, i₁, i₂, i₃, hI, hX⟩,
    fun ⟨hc, hb, X, I, i₁, i₂, i₃, hI, hX⟩ =>
      ⟨hc, ⟨hb, X, I, i₁, i₂, i₃, hI, let _ := i₁; IsObj.of_isIndCompletion I hI, hX⟩,
        X, I, i₁, i₂, i₃, hI, hX.top⟩⟩

variable {k} in
/-- Every ind-completion of an invertible category is an object of the Morita 4-category of
finitely cocomplete categories and is invertible there: no choice of ind-completion matters. -/
theorem hasInverse_of_isIndCompletion {B : Type (u + 1)} [Category.{u} B] [Preadditive B]
    [Linear k B] [MonoidalCategory B] [BraidedCategory B] (h : IsInvertibleBraidedCategory k B)
    (X : BrTensCat k) (I : B ⥤ X.carrier) [I.Braided] [I.Linear k] (hI : IsIndCompletion I) :
    IsObj X ∧ HasInverse X := by
  refine ⟨IsObj.of_isIndCompletion I hI, ?_⟩
  obtain ⟨-, ⟨-, X₀, I₀, _, _, _, hI₀, -, hX₀⟩, -⟩ := h
  obtain ⟨E, _, _, ⟨_⟩⟩ := IndExtension.exists_braided_equivalence I I₀ hI hI₀
  exact HasInverse.of_braided_equivalence E hX₀

variable {k} in
/-- The objects are exactly what ind-completion gives: a braided tensor category of the presentable
setting is one of them when it is the ind-completion of a braided category with finite colimits and
a right exact tensor product, namely of its compact objects. -/
theorem isObj_iff_exists_isIndCompletion (X : BrTensCat k) :
    IsObj X ↔ ∃ (B : Type (u + 1)) (_ : Category.{u} B) (_ : Preadditive B) (_ : Linear k B)
      (_ : MonoidalCategory B) (_ : BraidedCategory B) (I : B ⥤ X.carrier) (_ : I.Braided)
      (_ : I.Additive) (_ : I.Linear k), HasFiniteColimits B ∧
        TensorCat.IsRightExactBilinear k (curriedTensor B) ∧ IsIndCompletion I := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, _, _, _, I, _, _, _, _, _, hI⟩ =>
    IsObj.of_isIndCompletion I hI⟩
  let P := ObjectProperty.isFinitelyPresentable.{u} X.carrier
  have : P.IsMonoidal := { prop_unit := h.2.1, prop_tensor := h.2.2 }
  have : IsLocallyFinitelyPresentable.{u} X.carrier := h.1
  have hJ (J : Type) [SmallCategory J] [FinCategory J] : P.IsClosedUnderColimitsOfShape J :=
    isClosedUnderColimitsOfShape_isCardinalPresentable.{u} X.carrier (κ := Cardinal.aleph0.{u})
      ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  have hι : PreservesFiniteColimits P.ι := ⟨fun J _ _ => inferInstance⟩
  have key {F : X.carrier ⥤ X.carrier} (hF : IsCocontinuousLinear k F)
      {G : P.FullSubcategory ⥤ P.FullSubcategory} (e : G ⋙ P.ι ≅ P.ι ⋙ F) :
      TensorCat.IsRightExactLinear k G := by
    obtain ⟨_, _, hF⟩ := hF
    have := hF.preservesFiniteColimits
    have : PreservesFiniteColimits (G ⋙ P.ι) :=
      have := comp_preservesFiniteColimits P.ι F
      preservesFiniteColimits_of_natIso e.symm
    have : (G ⋙ P.ι).Additive := Functor.additive_of_iso e.symm
    have : (G ⋙ P.ι).Linear k := Functor.linear_of_iso k e.symm
    exact ⟨Functor.additive_of_comp_faithful G P.ι,
      ⟨fun f r => P.ι.map_injective ((G ⋙ P.ι).map_smul r f)⟩,
      ⟨fun J _ _ => preservesColimitsOfShape_of_reflects_of_preserves G P.ι⟩⟩
  have hb := X.isPrTensor.isCocontinuousBilinear_curriedTensor
  exact ⟨P.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, P.ι, inferInstance, inferInstance, inferInstance, ⟨fun J _ _ => inferInstance⟩,
    ⟨fun c => key (hb.1 c.obj) (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm),
      fun c => key (hb.2 c.obj) (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)⟩,
    Checks.CompactFunctors.isIndCompletion_ι⟩

variable {k} in
open scoped MonoidalLeftAction MonoidalRightAction in
/-- A 2-morphism is among the cells exactly when it is the ind-completion of a category with finite
colimits on which the compact objects of both algebras act. -/
theorem isTwo_iff_exists_isIndCompletion {X Y : BrTensCat k} {C D : CentralAlg X Y}
    (M : CenteredBimod C D) :
    IsTwo M ↔ ∃ (M₀ : Type (u + 1)) (_ : Category.{u} M₀) (I : M₀ ⥤ M.carrier),
      HasFiniteColimits M₀ ∧ IsIndCompletion I ∧
        (∀ (c : C.carrier) (m : M₀), IsFinitelyPresentable.{u} c →
          ∃ n : M₀, Nonempty (c ⊙ₗ I.obj m ≅ I.obj n)) ∧
        ∀ (m : M₀) (d : D.carrier), IsFinitelyPresentable.{u} d →
          ∃ n : M₀, Nonempty (I.obj m ⊙ᵣ d ≅ I.obj n) := by
  constructor
  · rintro ⟨h, hl, hr⟩
    let P := ObjectProperty.isFinitelyPresentable.{u} M.carrier
    have hJ (J : Type) [SmallCategory J] [FinCategory J] : P.IsClosedUnderColimitsOfShape J :=
      isClosedUnderColimitsOfShape_isCardinalPresentable.{u} M.carrier (κ := Cardinal.aleph0.{u})
        ((hasCardinalLT_aleph0_iff _).2 inferInstance)
    exact ⟨P.FullSubcategory, inferInstance, P.ι, ⟨fun J _ _ => inferInstance⟩,
      Checks.CompactFunctors.isIndCompletion_ι,
      fun c m hc => ⟨⟨_, hl c m.obj hc m.property⟩, ⟨Iso.refl _⟩⟩,
      fun m d hd => ⟨⟨_, hr m.obj d m.property hd⟩, ⟨Iso.refl _⟩⟩⟩
  · rintro ⟨M₀, _, I, -, hI, hl, hr⟩
    have := M.toBimodCatB.isLocallyPresentable
    have key {F : M.carrier ⥤ M.carrier} (hF : ∀ m, ∃ n, Nonempty (F.obj (I.obj m) ≅ I.obj n))
        (m : M.carrier) (hm : IsFinitelyPresentable.{u} m) :
        IsFinitelyPresentable.{u} (F.obj m) := by
      obtain ⟨a, ⟨r⟩⟩ := exists_retract hI m
      obtain ⟨b, ⟨e⟩⟩ := hF a
      have := hI.isFinitelyPresentable_obj b
      have : IsFinitelyPresentable.{u} (F.obj (I.obj a)) :=
        isCardinalPresentable_of_iso e.symm Cardinal.aleph0.{u}
      exact (r.map F).isCardinalPresentable Cardinal.aleph0.{u}
    exact ⟨(isLocallyFinitelyPresentable_of_isIndCompletion hI).2,
      fun c m hc => key (F := (MonoidalLeftAction.curriedAction C.carrier M.carrier).obj c)
        (fun m => hl c m hc) m,
      fun m d hm hd => key (F := (MonoidalRightAction.curriedAction D.carrier M.carrier).obj d)
        (fun m => hr m d hd) m hm⟩

variable {k} in
/-- An invertible category is essentially small, as the objects of Cat_ℂ are. -/
theorem essentiallySmall {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] [BraidedCategory B] (h : IsInvertibleBraidedCategory k B) :
    EssentiallySmall.{u} B := by
  obtain ⟨-, -, X, I, _, _, _, hI, -⟩ := h
  have := X.isPrTensor.locallyPresentable
  exact (isLocallyFinitelyPresentable_of_isIndCompletion hI).1

variable {k} in
/-- In a sub-4-category whose cells are exactly those that come from finitely cocomplete
categories, invertibility of an object is invertibility by those cells. -/
theorem hasInverse_iff_isInvertibleObject (S : SubBrTens k)
    (h₀ : ∀ X : BrTensCat k, S.obj X ↔ IsObj X)
    (h₁ : ∀ {X Y : S.Obj} (C : CentralAlg X.1 Y.1), S.one C ↔ IsOne C)
    (h₂ : ∀ {X Y : S.Obj} {C D : S.One X Y} (M : CenteredBimod C.1 D.1), S.two M ↔ IsTwo M)
    (h₃ : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : M.1 ⟶ N.1),
      PreservesCompactObjects f.toHom.toBimoduleFunctor.toFunctor → S.three f)
    (X : S.Obj) : HasInverse X.1 ↔ IsInvertibleObject S X := by
  have heq : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
      (e : Bicategory.Equivalence M.1 N.1), S.three e.hom ∧ S.three e.inv := by
    intro X Y C D M N e
    let E : M.1.carrier ≌ N.1.carrier :=
      CategoryTheory.Equivalence.mk e.hom.toHom.toBimoduleFunctor.toFunctor
        e.inv.toHom.toBimoduleFunctor.toFunctor
        { hom := e.unit.hom.1
          inv := e.unit.inv.1
          hom_inv_id := congrArg Subtype.val e.unit.hom_inv_id
          inv_hom_id := congrArg Subtype.val e.unit.inv_hom_id }
        { hom := e.counit.hom.1
          inv := e.counit.inv.1
          hom_inv_id := congrArg Subtype.val e.counit.hom_inv_id
          inv_hom_id := congrArg Subtype.val e.counit.inv_hom_id }
    have : e.hom.toHom.toBimoduleFunctor.toFunctor.IsEquivalence := E.isEquivalence_functor
    have : e.inv.toHom.toBimoduleFunctor.toFunctor.IsEquivalence := E.isEquivalence_inverse
    refine ⟨h₃ e.hom fun x hx => ?_, h₃ (M := N) (N := M) e.inv fun x hx => ?_⟩
    · exact (isCardinalPresentable_iff_of_isEquivalence x Cardinal.aleph0.{u} _).2 hx
    · exact (isCardinalPresentable_iff_of_isEquivalence x Cardinal.aleph0.{u} _).2 hx
  have hone : ∀ {X Y : S.Obj} (C D : S.One X Y),
      IsEquivalentOne S C D ↔ AreEquivalentOne C.1 D.1 := fun {X Y} C D => by
    constructor
    · rintro ⟨M, N, P, Q, hP, ⟨e, -, -⟩, hQ, ⟨e', -, -⟩⟩
      exact ⟨M.1, N.1, P.1, Q.1, ⟨(h₂ M.1).1 M.2, (h₂ N.1).1 N.2, (h₂ P.1).1 P.2, (h₂ Q.1).1 Q.2⟩,
        hP, ⟨e⟩, hQ, ⟨e'⟩⟩
    · rintro ⟨M, N, P, Q, ⟨hM, hN, hP₂, hQ₂⟩, hP, ⟨e⟩, hQ, ⟨e'⟩⟩
      exact ⟨⟨M, (h₂ M).2 hM⟩, ⟨N, (h₂ N).2 hN⟩, ⟨P, (h₂ P).2 hP₂⟩, ⟨Q, (h₂ Q).2 hQ₂⟩,
        hP, ⟨e, (heq (M := ⟨P, (h₂ P).2 hP₂⟩) (N := ⟨_, S.two_regular C.2⟩) e).1,
          (heq (M := ⟨P, (h₂ P).2 hP₂⟩) (N := ⟨_, S.two_regular C.2⟩) e).2⟩,
        hQ, ⟨e', (heq (M := ⟨Q, (h₂ Q).2 hQ₂⟩) (N := ⟨_, S.two_regular D.2⟩) e').1,
          (heq (M := ⟨Q, (h₂ Q).2 hQ₂⟩) (N := ⟨_, S.two_regular D.2⟩) e').2⟩⟩
  let V : S.Obj := ⟨BrTensCat.vect k, S.obj_vect⟩
  constructor
  · rintro ⟨Y, P, ⟨hY, hP⟩, hT, C, D, E, F, ⟨hC, hD, hE, hF⟩, cE, eE, cF, eF⟩
    let P' : S.Obj := ⟨P, (h₀ P).2 hP⟩
    exact ⟨⟨Y, (h₀ Y).2 hY⟩, P', hT, ⟨C, (h₁ (X := P') (Y := V) C).2 hC⟩,
      ⟨D, (h₁ (X := V) (Y := P') D).2 hD⟩, ⟨E, (h₁ (X := P') (Y := P') E).2 hE⟩,
      ⟨F, (h₁ (X := V) (Y := V) F).2 hF⟩, cE, (hone _ _).2 eE, cF, (hone _ _).2 eF⟩
  · rintro ⟨Y, P, hT, C, D, E, F, cE, eE, cF, eF⟩
    exact ⟨Y.1, P.1, ⟨(h₀ _).1 Y.2, (h₀ _).1 P.2⟩, hT, C.1, D.1, E.1, F.1,
      ⟨(h₁ C.1).1 C.2, (h₁ D.1).1 D.2, (h₁ E.1).1 E.2, (h₁ F.1).1 F.2⟩,
      cE, (hone _ _).1 eE, cF, (hone _ _).1 eF⟩

open BraidedDualizability.FamilyDual in
/-- The families of vector spaces on infinitely many points, an object of the presentable Morita
4-category, do not come from finitely cocomplete categories: their unit is not compact. -/
theorem not_isObj_families : ¬ IsObj (famBr k (ULift.{u} ℕ)) := fun h => by
  let S : ULift.{u} ℕ → ULift.{u} ℕ → Submodule k k := fun n a =>
    if a.down ≤ n.down then ⊤ else ⊥
  have hS : ∀ {m n : ULift.{u} ℕ}, m ≤ n → ∀ a, S m a ≤ S n a := fun {m n} hmn a => by
    change (if a.down ≤ m.down then ⊤ else ⊥) ≤ (if a.down ≤ n.down then ⊤ else ⊥ : Submodule k k)
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (h₁.trans hmn) h₂
    · exact bot_le
    · exact le_rfl
  let D : ULift.{u} ℕ ⥤ Fam k (ULift.{u} ℕ) :=
    { obj := fun n a => ModuleCat.of k (S n a)
      map := fun f a => ModuleCat.ofHom (Submodule.inclusion (hS (leOfHom f) a)) }
  let c : Cocone D :=
    { pt := 𝟙_ (Fam k (ULift.{u} ℕ))
      ι := { app := fun n a => ModuleCat.ofHom (S n a).subtype } }
  have hmem : ∀ (a : ULift.{u} ℕ) (x : k), x ∈ S a a := fun a x => by simp [S]
  have hc : IsColimit c :=
    { desc := fun s a => ModuleCat.ofHom
        ((s.ι.app a a).hom ∘ₗ LinearMap.codRestrict (S a a) LinearMap.id (hmem a))
      fac := fun s n => funext fun a => ModuleCat.hom_ext <| LinearMap.ext fun x => by
        let m : ULift.{u} ℕ := ⟨max n.down a.down⟩
        have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun
          (s.w (homOfLE (show n ≤ m from le_max_left n.down a.down))) a)) x
        have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun
          (s.w (homOfLE (show a ≤ m from le_max_right n.down a.down))) a)) ⟨x.1, hmem a x.1⟩
        exact h2.symm.trans h1
      uniq := fun s t ht => funext fun a => ModuleCat.hom_ext <| LinearMap.ext fun x =>
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun (ht a) a)) ⟨x, hmem a x⟩ }
  have : IsFinitelyPresentable.{u} (𝟙_ (Fam k (ULift.{u} ℕ))) := h.2.1
  obtain ⟨n, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (𝟙 _)
  let a : ULift.{u} ℕ := ⟨n.down + 1⟩
  have h1 : ((p a).hom (1 : k)).1 = (1 : k) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun hp a)) (1 : k)
  have h2 := ((p a).hom (1 : k)).2
  have h3 : ∀ x ∈ S n a, x = 0 := by
    rw [show S n a = ⊥ from if_neg (by simp [a])]
    exact fun x => (Submodule.mem_bot k).1
  exact one_ne_zero (h1.symm.trans (h3 _ h2))

/-- The cells of the vector spaces are among these: their identity 1-morphism and its identity
2-morphism. -/
theorem isOne_and_isTwo_vect :
    IsOne (CentralAlg.regular (BrTensCat.vect k)) ∧
      IsTwo (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k))) :=
  ⟨(isObj_vect k).isOne_regular, (isObj_vect k).isOne_regular.isTwo_regular⟩

open FurtherTheory in
/-- The forgetful functor of the representations of an infinite group makes the vector spaces a
1-morphism of the presentable Morita 4-category, but not one that comes from finitely cocomplete
categories: the regular representation is compact and its underlying vector space is not. -/
theorem not_isOne_forget : ¬ IsOne (forgetCentralAlg k (Multiplicative ℤ)) := fun h =>
  not_isFinitelyPresentable_regularRep_V k (Multiplicative ℤ)
    (@isCardinalPresentable_of_iso _ _ _ _ (ρ_ (regularRep k (Multiplicative ℤ)).V)
      Cardinal.aleph0.{u} _
      (h.2 _ _ (isFinitelyPresentable_regularRep k (Multiplicative ℤ)) (isObj_vect k).2.1))

open FurtherTheory in
/-- The representations of an infinite group, as a bimodule category over themselves, are a
2-morphism of the presentable Morita 4-category, but not one that comes from finitely cocomplete
categories: the tensor square of the regular representation is not compact. -/
theorem not_isTwo_rep : ¬ IsTwo (CenteredBimod.regular
    (PrTensorLemmas.repVectCentralAlg k (Multiplicative ℤ))) := fun h =>
  not_isFinitelyPresentable_regularRep_tensor k (Multiplicative ℤ)
    (h.2.1 (regularRep k (Multiplicative ℤ)) (regularRep k (Multiplicative ℤ))
      (isFinitelyPresentable_regularRep k _) (isFinitelyPresentable_regularRep k _))

open FurtherTheory Published2.CentralRestriction in
/-- Both actions matter: the vector spaces with the representations of an infinite group acting
through their underlying vector spaces, on the left alone or on the right alone, are 2-morphisms of
the presentable Morita 4-category that do not come from finitely cocomplete categories. -/
theorem not_isTwo_restrict :
    ¬ IsTwo (restrictLeft (forgetRep k (Multiplicative ℤ)) (CenteredBimod.regular _)) ∧
      ¬ IsTwo (restrictRight (forgetRep k (Multiplicative ℤ)) (CenteredBimod.regular _)) := by
  have hR := isFinitelyPresentable_regularRep k (Multiplicative ℤ)
  have h₁ : IsFinitelyPresentable.{u} (𝟙_ (ModuleCat.{u} k)) := (isObj_vect k).2.1
  have key {V : ModuleCat.{u} k} (e : V ≅ (regularRep k (Multiplicative ℤ)).V) :
      ¬ IsFinitelyPresentable.{u} V := fun h =>
    not_isFinitelyPresentable_regularRep_V k (Multiplicative ℤ)
      (@isCardinalPresentable_of_iso _ _ _ _ e Cardinal.aleph0.{u} _ h)
  exact ⟨fun h => key (ρ_ _) (h.2.1 (regularRep k (Multiplicative ℤ)) (𝟙_ (ModuleCat.{u} k)) hR h₁),
    fun h => key (λ_ _) (h.2.2 (𝟙_ (ModuleCat.{u} k)) (regularRep k (Multiplicative ℤ)) h₁ hR)⟩

open FurtherTheory in
/-- The representations of an infinite group are neither among the objects nor, as a tensor category
over the vector spaces, among the 1-morphisms: they are compactly generated, but the tensor square
of the regular representation is not compact. -/
theorem not_isObj_and_not_isOne_rep :
    ¬ IsObj (PrTensorLemmas.repBrTensCat k (Multiplicative ℤ)) ∧
      ¬ IsOne (PrTensorLemmas.repVectCentralAlg k (Multiplicative ℤ)) := by
  have hR := isFinitelyPresentable_regularRep k (Multiplicative ℤ)
  have h := not_isFinitelyPresentable_regularRep_tensor k (Multiplicative ℤ)
  exact ⟨fun h₀ => h (h₀.2.2 _ _ hR hR), fun h₁ => h (h₁.1.2.2 _ _ hR hR)⟩

/-- The `k[X]`-modules on which `X` acts surjectively, with both actions of all `k[X]`-modules, are
a 2-morphism of the presentable Morita 4-category that does not come from finitely cocomplete
categories: both actions preserve compact objects, but these do not generate the category. -/
theorem not_isTwo_divisible : ¬ IsTwo (DivisibleModules.bimod k) := fun h =>
  DivisibleModules.not_isLocallyFinitelyPresentable k h.1

end InvertibleBraidedSanity

end HigherFusion
