import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobiUnique
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.SectionIdeal
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Diagonal
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Frames
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Points
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Stack
import Canon.Lemmas.ClassicalLanglands.WeilPairing.PointBundle

/-!
# Abel–Jacobi maps after a change of the base field

Let `K` be a field over `k` and `X` a smooth curve over `k`.  The morphism from `X` to its Picard
stack that a line bundle on `X × X` classifies is, on `K`-algebras, the one that its inverse image
on `X_K × X_K` classifies.  For the line bundle of the diagonal these are the Abel–Jacobi maps of
`X` and of `X_K`.

## Main results

* `ClassicalLanglands.nonempty_toPicardPrestack_comp_picardFieldChange`.
* `ClassicalLanglands.exists_isDiagonalMap_fieldChange`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry
open scoped CategoryTheory.Bicategory

namespace AlgebraicGeometry.LineBundleTensor

open CategoryTheory.Pseudofunctor.Grothendieck (ofElements)
open AlgebraicGeometry.Scheme.Modules (pullback)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type u} [CommRing k] [CommRing K] {C C' : Type (u + 1)} [Category.{u} C]
  [Category.{u} C'] {F : C ⥤ Scheme.{u}} {H : CommAlgCat.{u} K ⥤ Cᵒᵖ} {F' : C' ⥤ Scheme.{u}}
  {H' : CommAlgCat.{u} k ⥤ C'ᵒᵖ} {ρ : CommAlgCat.{u} K ⥤ CommAlgCat.{u} k}
  (σ : ∀ R, F'.obj (H'.obj (ρ.obj R)).unop ⟶ F.obj (H.obj R).unop)
  (hσ : ∀ (R S : CommAlgCat.{u} K) (f : R ⟶ S),
    σ S ≫ baseMap (F := F) (H := H) f = baseMap (F := F') (H := H') (ρ.map f) ≫ σ R)
  {d : Cᵒᵖ} {d' : C'ᵒᵖ} (s : F.obj d.unop ⟶ F'.obj d'.unop) (c : (lineBundleStack F').obj ⟨d'⟩)

/-- The inverse image of a line bundle along a map of schemes. -/
def pullbackBundle : (lineBundleStack F).obj ⟨d⟩ :=
  ⟨⟨(pullback s).obj c.of.obj, c.of.property.pullback s⟩⟩

variable {P : CommAlgCat.{u} K ⥤ Type u} {P' : CommAlgCat.{u} k ⥤ Type u} (η : P ⟶ ρ ⋙ P')

/-- The points of a functor on algebras over `K` as points of one on algebras over `k`. -/
def elementsChange : P.Elements ⥤ P'.Elements :=
  CategoryOfElements.map η ⋙ Functor.Elements.precomp ρ P'

/-- **Classified families and inverse images**: the family of line bundles that the inverse image of
a line bundle classifies is the inverse image of the family that the line bundle classifies. -/
theorem exists_natTrans_ofElements (ξ : ∀ p : P.Elements, d ⟶ H.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ H.map φ.1 = ξ q)
    (ξ' : ∀ p : P'.Elements, d' ⟶ H'.obj p.1)
    (hξ' : ∀ {p q : P'.Elements} (φ : p ⟶ q), ξ' p ≫ H'.map φ.1 = ξ' q)
    (hs : ∀ p : P.Elements, σ p.1 ≫ F.map (ξ p).unop ≫ s =
      F'.map (ξ' ⟨ρ.obj p.1, η.app p.1 p.2⟩).unop) :
    ∃ α : ofElements H (lineBundleStack F) (pullbackBundle s c) ξ hξ ⋙ changePoints σ hσ ⟶
        elementsChange η ⋙ ofElements H' (lineBundleStack F') c ξ' hξ',
      ∀ p, (α.app p).base = 𝟙 _ := by
  refine exists_natTrans_comp_of_isPullbackComp (M := c.of.obj)
    (ofElements H (lineBundleStack F) (pullbackBundle s c) ξ hξ ⋙ changePoints σ hσ)
    (elementsChange η) (ofElements H' (lineBundleStack F') c ξ' hξ') (fun p => 𝟙 _) ?_
    (t := fun p => σ p.1 ≫ F.map (ξ p).unop ≫ s) (t' := fun p => F'.map (ξ' p).unop) ?_
    (fun p => (Scheme.Modules.pullbackCompCongrIso rfl c.of.obj).symm ≪≫ (pullback (σ p.1)).mapIso
      (Scheme.Modules.pullbackCompCongrIso rfl c.of.obj).symm) (fun p => Iso.refl _) ?_ ?_
  · intro p q φ
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro p
    refine (congrArg (· ≫ _) ?_).trans ((Category.id_comp _).trans (hs p))
    exact (congrArg (fun t => F'.map t.unop) (H'.map_id (ρ.obj p.1))).trans (F'.map_id _)
  · intro p q φ
    have e₀ : baseMap (F := F) (H := H) φ.1 ≫ F.map (ξ p).unop = F.map (ξ q).unop := by
      rw [baseMap, ← F.map_comp, ← unop_comp, hξ φ]
    have e₁ : baseMap (F := F) (H := H) φ.1 ≫ F.map (ξ p).unop ≫ s = F.map (ξ q).unop ≫ s := by
      rw [← Category.assoc, e₀]
    have e₂ : baseMap (F := F') (H := H') (ρ.map φ.1) ≫ σ p.1 ≫ F.map (ξ p).unop ≫ s =
        σ q.1 ≫ F.map (ξ q).unop ≫ s := by
      rw [← Category.assoc, ← hσ, Category.assoc, e₁]
    have h := (Scheme.Modules.isPullbackComp_pullback c.of.obj rfl rfl e₁
      (pointHom_ofElements (pullbackBundle s c) ξ hξ φ e₀)).square (hσ _ _ φ.1) rfl rfl e₂
    exact ⟨e₂, h.congr rfl (moduleHom_changeHom σ hσ _) rfl⟩
  · intro p q φ
    have e₀ : baseMap (F := F') (H := H') φ.1 ≫ F'.map (ξ' p).unop = F'.map (ξ' q).unop := by
      rw [baseMap, ← F'.map_comp, ← unop_comp, hξ' φ]
    exact ⟨e₀, isPullbackComp_ofElements c ξ' hξ' φ e₀⟩

end AlgebraicGeometry.LineBundleTensor

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]

/-- A transformation of functors of points over the equalities of algebras, as a 2-morphism from a
composite with a morphism to a restriction to one with a restricted morphism. -/
def squareToRestrictField {Y₁ Y₂ : ClassicalPrestack K} {V₁ V₂ : ClassicalPrestack k}
    (b : Y₁.toBasedCategory ⥤ᵇ Y₂.toBasedCategory) (F : Y₂.obj ⥤ V₂.obj)
    (wF : F ⋙ V₂.p = Y₂.p ⋙ CommAlgCat.restrictScalarsAlgebraMap k K) (S : Y₁.obj ⥤ V₁.obj)
    (wS : S ⋙ V₁.p = Y₁.p ⋙ CommAlgCat.restrictScalarsAlgebraMap k K)
    (a : V₁.toBasedCategory ⥤ᵇ V₂.toBasedCategory) (α : b.toFunctor ⋙ F ⟶ S ⋙ a.toFunctor)
    (hα : ∀ y, ∃ e, V₂.p.map (α.app y) = eqToHom e) :
    b.comp (toRestrictField F wF) ⟶ (toRestrictField S wS).comp (restrictFieldMap K a) :=
  homToRestrictField α hα

end DerivedGeometry.ClassicalPrestack

namespace ClassicalLanglands

open MonoidalCategory CartesianMonoidalCategory Limits ClassicalPrestack LineBundleTensor
open LanglandsStatement (bundlesOfPoints toPicardPrestack op_point_comp)
open Scheme.Modules (idealModule)

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
  (X : Over (Spec (CommRingCat.of k)))

/-- The inverse image of the product of `X_K` with a point lies over that of `X`. -/
theorem productFieldChange_comp_square {A : CommAlgCat.{u} K}
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ fieldChange K X) :
    ((productFieldChange K X A).hom ≫ (fieldChange K X ◁ x).left) ≫ squareFieldChange K X =
      (X ◁ pointFieldChange K X x).left := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Over.whiskerLeft_left_fst _).symm)
    refine (congrArg (_ ≫ ·) (squareFieldChange_fst K X)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg ((productFieldChange K X A).hom ≫ ·)
      (Over.whiskerLeft_left_fst_assoc x (fieldChangeFst K X))).trans
        (productFieldChange_hom_fst K X)
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Over.whiskerLeft_left_snd _).symm)
    refine (congrArg (_ ≫ ·) (squareFieldChange_snd K X)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((productFieldChange K X A).hom ≫ ·)
      (Over.whiskerLeft_left_snd_assoc x (fieldChangeFst K X))).trans ?_
    exact (productFieldChange_hom_snd_assoc K X (x.left ≫ fieldChangeFst K X))

variable {X}

/-- The inverse image on `X_K × X_K` of a line bundle on `X × X`. -/
def bundleFieldChange (c : (picardStack X).obj ⟨op X⟩) :
    (picardStack (fieldChange K X)).obj ⟨op (fieldChange K X)⟩ :=
  pullbackBundle (F := tensorLeft (fieldChange K X) ⋙ Over.forget _)
    (F' := tensorLeft X ⋙ Over.forget _) (d := op (fieldChange K X)) (d' := op X)
    (squareFieldChange K X) c

/-- The line bundles that a line bundle on `X × X` gives at points of `X_K`. -/
theorem exists_natTrans_bundlesOfPoints (c : (picardStack X).obj ⟨op X⟩) :
    ∃ α : bundlesOfPoints (bundleFieldChange K c) ⋙ picardFieldPoints K X ⟶
      elementsChange (pointsFieldChange K X) ⋙ bundlesOfPoints c, ∀ p, (α.app p).base = 𝟙 _ :=
  exists_natTrans_ofElements (F := tensorLeft (fieldChange K X) ⋙ Over.forget _)
    (H := (algSpec (CommRingCat.of K)).rightOp) (F' := tensorLeft X ⋙ Over.forget _)
    (H' := (algSpec (CommRingCat.of k)).rightOp) (ρ := CommAlgCat.restrictScalarsAlgebraMap k K)
    (productChange K X) (productChange_naturality K X) (squareFieldChange K X) c
    (pointsFieldChange K X) (fun p => p.2.op) (fun φ => op_point_comp φ) (fun p => p.2.op)
    (fun φ => op_point_comp φ) fun p =>
      (Category.assoc _ _ _).symm.trans (productFieldChange_comp_square K X p.2)

/-- **The morphism to the Picard stack of a line bundle** on `X × X` is over `K` that of its inverse
image on `X_K × X_K`. -/
theorem nonempty_toPicardPrestack_comp_picardFieldChange (c : (picardStack X).obj ⟨op X⟩) :
    Nonempty ((toPicardPrestack (bundleFieldChange K c)).comp (picardFieldChange K X) ⟶
      (schemeFieldChange K X).comp (restrictFieldMap K (toPicardPrestack c))) := by
  obtain ⟨α, hα⟩ := exists_natTrans_bundlesOfPoints K c
  exact ⟨squareToRestrictField (Y₁ := schemePrestack (fieldChange K X))
    (Y₂ := picardPrestack (fieldChange K X)) (V₁ := schemePrestack X) (V₂ := picardPrestack X)
    (toPicardPrestack (bundleFieldChange K c)) (picardFieldPoints K X)
    (picardFieldPoints_comp_forget K X) (elementsChange (pointsFieldChange K X)) rfl
    (toPicardPrestack c) α fun p => ⟨rfl, hα p⟩⟩

variable [IsSeparated X.hom]

/-- The inverse image of a line bundle inverse to the ideal of the diagonal is inverse to the ideal
of the diagonal. -/
theorem nonempty_pullback_tensorObj_diagonal_iso {M : (X ⊗ X).left.Modules}
    (hM : M.IsInvertible)
    (h : Nonempty (M.tensorObj (idealModule (lift (𝟙 X) (𝟙 X)).left) ≅
      SheafOfModules.unit (X ⊗ X).left.ringCatSheaf))
    (hI : (idealModule (lift (𝟙 (fieldChange K X)) (𝟙 (fieldChange K X))).left).IsInvertible) :
    Nonempty (((Scheme.Modules.pullback (squareFieldChange K X)).obj M).tensorObj
        (idealModule (lift (𝟙 (fieldChange K X)) (𝟙 (fieldChange K X))).left) ≅
      SheafOfModules.unit (fieldChange K X ⊗ fieldChange K X).left.ringCatSheaf) := by
  have hX : (idealModule (lift (𝟙 X) (𝟙 X)).left).IsInvertible := hM.of_tensorObj_iso_unit h.some
  have h₁ : Scheme.LineClass.mk _ (hX.pullback (squareFieldChange K X)) =
      Scheme.LineClass.mk _ hI :=
    Scheme.LineClass.mk_eq_mk_iff.2 (nonempty_pullback_diagonal_iso K X hX hI)
  have h₂ : Scheme.LineClass.mk M hM * Scheme.LineClass.mk _ hX = 1 :=
    Scheme.LineClass.mk_eq_one_iff.2 h
  refine (Scheme.LineClass.mk_eq_one_iff
    (hL := (hM.pullback (squareFieldChange K X)).tensorObj hI)).1 ?_
  have h₃ := congrArg (Scheme.LineClass.pullback (squareFieldChange K X)) h₂
  rw [map_mul, map_one, Scheme.LineClass.pullback_mk, Scheme.LineClass.pullback_mk, h₁] at h₃
  exact h₃

variable [SmoothOfRelativeDimension 1 X.hom]

variable (X) in
/-- The ideal of the diagonal of a smooth curve over a larger field is a line bundle. -/
theorem isInvertible_diagonal_fieldChange :
    (idealModule (lift (𝟙 (fieldChange K X)) (𝟙 (fieldChange K X))).left).IsInvertible :=
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} 1
  have : SmoothOfRelativeDimension 1 (fieldChange K X).hom :=
    this.of_isPullback (.of_hasPullback X.hom _) inferInstance
  have : IsSeparated (fieldChange K X).hom :=
    MorphismProperty.of_isPullback (.of_hasPullback X.hom _) inferInstance
  DetCohomology.isInvertible_idealModule_section
    (congrArg CommaMorphism.left (lift_snd (𝟙 (fieldChange K X)) (𝟙 (fieldChange K X))))

/-- **The Abel–Jacobi map after a change of the base field**: on algebras over `K` the Abel–Jacobi
map of a smooth curve is that of the curve over `K`. -/
theorem exists_isDiagonalMap_fieldChange
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : IsDiagonalMap a) :
    ∃ a' : (schemePrestack (fieldChange K X)).toBasedCategory ⥤ᵇ
        (picardPrestack (fieldChange K X)).toBasedCategory, IsDiagonalMap a' ∧
      Nonempty (a'.comp (picardFieldChange K X) ⟶
        (schemeFieldChange K X).comp (restrictFieldMap K a)) := by
  obtain ⟨M, hM, e, ⟨i⟩⟩ := ha
  obtain ⟨α⟩ := nonempty_toPicardPrestack_comp_picardFieldChange K ⟨⟨M, hM⟩⟩
  exact ⟨toPicardPrestack (bundleFieldChange K ⟨⟨M, hM⟩⟩),
    ⟨_, hM.pullback (squareFieldChange K X), nonempty_pullback_tensorObj_diagonal_iso K hM e
      (isInvertible_diagonal_fieldChange K X), ⟨Iso.refl _⟩⟩,
    ⟨α ≫ BasedCategory.whiskerLeft (schemeFieldChange K X) (restrictFieldHom i.inv)⟩⟩

end ClassicalLanglands

end
