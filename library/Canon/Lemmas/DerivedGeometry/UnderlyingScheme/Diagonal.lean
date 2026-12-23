import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.FibreProduct
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The diagonal of a proper map of prestacks is proper

A section of a projection of the scheme fibre product is the map underlying a section of the
projection of the fibre product of prestacks with the same second component.  So the diagonal of a
proper map is a closed immersion on underlying schemes, in particular proper.

## Main results

* `DerivedGeometry.Prestack.isProperMap_diagonal`: the diagonal of a proper map is proper.
-/

universe u

open CategoryTheory Simplicial SSet Limits AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V W : Prestack k}

/-- Maps of points on ordinary algebras compose. -/
theorem classicalPointsMap_comp_hom (φ : X ⟶ U) (ψ : U ⟶ V) :
    classicalPointsMap (φ ≫ ψ).hom = classicalPointsMap φ.hom ≫ classicalPointsMap ψ.hom := by
  let ι := fun Z : Prestack k =>
    (DerivedGeometry.fibreProduct Z.obj.hom (animatedAlgebras.ofAlgebraFunctor k)).ι
  have hι : ∀ {A B : Prestack k} (z : A ⟶ B), classicalPointsMap z.hom ≫ ι B =
      ι A ≫ MonoidalCategory.whiskerRight z.hom.left (nerve (CommAlgCat.{u} k)) :=
    fun z => Subcomplex.lift_ι _ _
  refine (cancel_mono (ι V)).1 ((hι (φ ≫ ψ)).trans ?_)
  exact (congrArg (ι X ≫ ·) (MonoidalCategory.comp_whiskerRight _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hι φ).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hι ψ).symm).trans
        (Category.assoc _ _ _).symm))))

variable {f : X ⟶ V} {g : U ⟶ V}
  {T₀ X₀ U₀ V₀ P₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {eT : (classicalPoints W.obj).left ⟶ schemePointsNerve T₀}
  {eX : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
  {eU : (classicalPoints U.obj).left ⟶ schemePointsNerve U₀}
  {e : (classicalPoints (fibreProduct f g).obj).left ⟶ schemePointsNerve P₀}
  {f₀ : X₀ ⟶ V₀} {g₀ : U₀ ⟶ V₀} {p₀ : P₀ ⟶ X₀} {q₀ : P₀ ⟶ U₀}

/-- A map into the fibre product whose components have underlying maps has an underlying map. -/
theorem isUnderlyingMap_of_components (h : IsPullback p₀ q₀ f₀ g₀)
    (hp : IsUnderlyingMap (fibreProduct.fst f g).hom e eX p₀)
    (hq : IsUnderlyingMap (fibreProduct.snd f g).hom e eU q₀) (δ : W ⟶ fibreProduct f g)
    (δ₀ : T₀ ⟶ P₀) (h₁ : IsUnderlyingMap (δ ≫ fibreProduct.fst f g).hom eT eX (δ₀ ≫ p₀))
    (h₂ : IsUnderlyingMap (δ ≫ fibreProduct.snd f g).hom eT eU (δ₀ ≫ q₀)) :
    IsUnderlyingMap δ.hom eT e δ₀ := by
  let S := Scheme.schemePoints (CommRingCat.of k)
  have hD := InfinityCat.isPullback_nerveMap_elements (α := S.map p₀) (β := S.map q₀)
    (γ := S.map f₀) (δ := S.map g₀) fun R => isPullback_schemePoints_app h R
  unfold IsUnderlyingMap at *
  rw [classicalPointsMap_comp_hom, CategoryTheory.Functor.map_comp] at h₁ h₂
  refine hD.hom_ext ?_ ?_
  · rw [Category.assoc, ← hp, ← Category.assoc, h₁, Category.assoc]
    rfl
  · rw [Category.assoc, ← hq, ← Category.assoc, h₂, Category.assoc]
    rfl

/-- **The diagonal of a proper map is proper**, as is every map that is a section of both
projections. -/
theorem isProperMap_diagonal {Y : Prestack k} {f : X ⟶ Y} (hf : IsProperMap f.hom)
    (δ : X ⟶ fibreProduct f f) (hδ₁ : δ ≫ fibreProduct.fst f f = 𝟙 X)
    (hδ₂ : δ ≫ fibreProduct.snd f f = 𝟙 X) : IsProperMap δ.hom := by
  obtain ⟨X₀, Y₀, eX, eY, f₀, hX, hY, hf₀, hfp⟩ := hf
  obtain ⟨e, he, hp, hq⟩ := exists_isUnderlyingScheme_fibreProduct hX hX hY hf₀ hf₀
    (IsPullback.of_hasPullback f₀ f₀)
  let δ₀ : X₀ ⟶ Limits.pullback f₀ f₀ := Limits.pullback.lift (𝟙 X₀) (𝟙 X₀) rfl
  have hid : ∀ φ : X ⟶ X, φ = 𝟙 X → IsUnderlyingMap φ.hom eX eX (𝟙 X₀) := by
    rintro _ rfl
    unfold IsUnderlyingMap
    let ι : (classicalPoints X.obj).left ⟶ _ := (DerivedGeometry.fibreProduct X.obj.hom
      (animatedAlgebras.ofAlgebraFunctor k)).ι
    have : Mono ι := inferInstanceAs (Mono (SSet.Subcomplex.ι _))
    have hι : classicalPointsMap (𝟙 X : X ⟶ X).hom ≫ (DerivedGeometry.fibreProduct X.obj.hom
        (animatedAlgebras.ofAlgebraFunctor k)).ι = 𝟙 _ ≫ (DerivedGeometry.fibreProduct X.obj.hom
        (animatedAlgebras.ofAlgebraFunctor k)).ι :=
      (Subcomplex.lift_ι _ _).trans ((congrArg (_ ≫ ·) (MonoidalCategory.id_whiskerRight _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    rw [show classicalPointsMap (𝟙 X : X ⟶ X).hom = 𝟙 _ from (cancel_mono ι).1 hι,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id eX).symm
  refine ⟨_, _, eX, e, δ₀, hX, he, isUnderlyingMap_of_components (IsPullback.of_hasPullback f₀ f₀)
    hp hq δ δ₀ ?_ ?_, ?_⟩
  · rw [Limits.pullback.lift_fst]
    exact hid _ hδ₁
  · rw [Limits.pullback.lift_snd]
    exact hid _ hδ₂
  · have : IsProper (Limits.pullback.fst f₀ f₀).left := MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback f₀ f₀).map (Over.forget _)).flip hfp
    have : IsClosedImmersion (δ₀.left ≫ (Limits.pullback.fst f₀ f₀).left) := by
      rw [← Over.comp_left, Limits.pullback.lift_fst]
      exact inferInstanceAs (IsClosedImmersion (𝟙 _))
    have := IsClosedImmersion.of_comp δ₀.left (Limits.pullback.fst f₀ f₀).left
    infer_instance

end DerivedGeometry.Prestack

end
