import Canon.Lemmas.CategoryTheory.Monoidal.InducedTensor
import Canon.Lemmas.DGGPR.Bichrome.Morphisms
import Mathlib.CategoryTheory.Monoidal.Widesubcategory

/-!
# Theories on admissible bichrome cobordisms as functors

Decorated surfaces and the diffeomorphism classes of admissible cobordisms with bichrome graphs form
a symmetric monoidal category: a wide subcategory of that of all coloured cobordisms between
surfaces with blue points.  Data on representatives are a bichrome theory exactly when they are
those of a braided monoidal functor on this category.

## Main definitions

* `DGGPR.BichromeCat i`: the symmetric monoidal category of admissible bichrome cobordisms.

## Main results

* `DGGPR.isBichromeTQFT_iff_exists_braided`
-/

open CategoryTheory MonoidalCategory

universe w' w v u

namespace DGGPR

open SkeinStructure.GraphBasis GraphCob

noncomputable section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- Decorated surfaces with blue points, and all coloured cobordisms between them. -/
abbrev BlueCob := InducedCategory (GraphCob (BichromeColour C)) (blueObj (C := C))

/-- The empty surface with blue points. -/
def emptyBlueIso : SurfaceIso (DecoratedSurface.empty : DecoratedSurface (BichromeColour C))
    (DecoratedSurface.empty : DecoratedSurface C).blue := by
  rw [DecoratedSurface.blue_empty]
  exact SurfaceIso.refl _

/-- The disjoint union of surfaces with blue points. -/
def blueTensorData : InducedCategory.TensorData (blueObj (C := C)) where
  tensor := DecoratedSurface.sum
  unit := DecoratedSurface.empty
  tensorIso S T := (blueSumIso S T).symm
  unitIso := isoMk (S := 𝟙_ (GraphCob (BichromeColour C))) (T := blueObj DecoratedSurface.empty)
    (emptyBlueIso C)

instance BlueCob.monoidalCategory : MonoidalCategory (BlueCob C) :=
  (blueTensorData C).monoidalCategory

instance BlueCob.symmetricCategory : SymmetricCategory (BlueCob C) :=
  (blueTensorData C).symmetricCategory

variable {C}

section OfIso

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  {X Y Z X' Y' : GraphCob K}

/-- Composites of isomorphisms of surfaces. -/
private theorem comp_eq_ofIso {f : X ⟶ Y} {f' : Y ⟶ Z} {g : SurfaceIso X.surface Y.surface}
    {g' : SurfaceIso Y.surface Z.surface} (hf : f = ofIso g) (hf' : f' = ofIso g') :
    f ≫ f' = ofIso (g.trans g') := by
  rw [hf, hf', ofIso_comp]

/-- Disjoint unions of isomorphisms of surfaces. -/
private theorem tensor_eq_ofIso {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : SurfaceIso X.surface Y.surface}
    {g' : SurfaceIso X'.surface Y'.surface} (hf : f = ofIso g) (hf' : f' = ofIso g') :
    f ⊗ₘ f' = ofIso (S := X ⊗ X') (T := Y ⊗ Y') (g.sumCongr g') := by
  rw [hf, hf']
  exact sumHom_ofIso g g'

end OfIso

variable {S T U : DecoratedSurface C}

/-- The morphism of an isomorphism of surfaces. -/
def BlueCob.isoHom (g : SurfaceIso S T) : (show BlueCob C from S) ⟶ T :=
  InducedCategory.homMk (ofIso (S := blueObj S) (T := blueObj T) g.blue)

variable (S T U) in
/-- The associator is the associativity of disjoint unions. -/
theorem BlueCob.associator_hom :
    (α_ (show BlueCob C from S) T U).hom = BlueCob.isoHom (SurfaceIso.sumAssoc S T U) := by
  refine InducedCategory.hom_ext ?_
  refine (comp_eq_ofIso (comp_eq_ofIso rfl (tensor_eq_ofIso rfl rfl)) (comp_eq_ofIso rfl
    (comp_eq_ofIso (tensor_eq_ofIso rfl rfl) rfl))).trans (congrArg ofIso (SurfaceIso.ext_apply ?_))
  rintro ((x | x) | x) <;> rfl

variable (S) in
/-- The left unitor drops the empty surface. -/
theorem BlueCob.leftUnitor_hom :
    (λ_ (show BlueCob C from S)).hom = BlueCob.isoHom (SurfaceIso.emptySum S) := by
  refine InducedCategory.hom_ext ?_
  refine (comp_eq_ofIso (comp_eq_ofIso rfl (tensor_eq_ofIso rfl rfl)) rfl).trans
    (congrArg ofIso (SurfaceIso.ext_apply ?_))
  rintro (x | x)
  · exact isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) x
  · rfl

variable (S) in
/-- The right unitor drops the empty surface. -/
theorem BlueCob.rightUnitor_hom :
    (ρ_ (show BlueCob C from S)).hom = BlueCob.isoHom (SurfaceIso.sumEmpty S) := by
  refine InducedCategory.hom_ext ?_
  refine (comp_eq_ofIso (comp_eq_ofIso rfl (tensor_eq_ofIso rfl rfl)) rfl).trans
    (congrArg ofIso (SurfaceIso.ext_apply ?_))
  rintro (x | x)
  · rfl
  · exact isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) x

variable (S T) in
/-- The braiding is the exchange of two surfaces. -/
theorem BlueCob.braiding_hom :
    (β_ (show BlueCob C from S) T).hom = BlueCob.isoHom (SurfaceIso.sumComm S T) := by
  refine InducedCategory.hom_ext ?_
  have h : (blueSumIso S T).hom ≫ (β_ (blueObj S) (blueObj T)).hom ≫ (blueSumIso T S).inv =
      ofIso (SurfaceIso.sumComm S T).blue := by
    refine (comp_eq_ofIso rfl (comp_eq_ofIso rfl rfl)).trans
      (congrArg ofIso (SurfaceIso.ext_apply ?_))
    rintro (x | x) <;> rfl
  exact h

variable {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

/-- The classes of admissible cobordisms with bichrome graphs. -/
def admissibleBichrome : MorphismProperty (BlueCob C) := fun S T f =>
  ∃ M : BichromeCobordism i (show DecoratedSurface C from S) (show DecoratedSurface C from T),
    M.IsAdmissible ∧ M.hom = f.hom

variable {i}

/-- Isomorphisms of surfaces are admissible bichrome cobordisms. -/
theorem admissibleBichrome_isoHom (g : SurfaceIso S T) : admissibleBichrome i (BlueCob.isoHom g) :=
  have ⟨A, hA, _, h⟩ := BichromeCobordism.exists_hom_eq_ofIso i g
  ⟨.ofBlue i A, BichromeCobordism.isAdmissible_ofBlue_iff.2 hA, h⟩

/-- So are they and their inverses. -/
theorem admissibleBichrome_of_hom_eq {e : (show BlueCob C from S) ≅ T} {g : SurfaceIso S T}
    (h : e.hom = BlueCob.isoHom g) : admissibleBichrome i e.hom ∧ admissibleBichrome i e.inv := by
  have e' : e = InducedCategory.isoMk (isoMk (S := blueObj S) (T := blueObj T) g.blue) := Iso.ext h
  exact ⟨h ▸ admissibleBichrome_isoHom g, e' ▸ admissibleBichrome_isoHom g.symm⟩

instance isMultiplicative_admissibleBichrome : (admissibleBichrome i).IsMultiplicative where
  id_mem S := by
    have h : 𝟙 S = BlueCob.isoHom (SurfaceIso.refl (show DecoratedSurface C from S)) := rfl
    exact h ▸ admissibleBichrome_isoHom _
  comp_mem := by
    rintro S T U f g ⟨M, hM, hf⟩ ⟨N, hN, hg⟩
    obtain ⟨X, hX⟩ := M.exists_isGluing N
    refine ⟨X, hM.of_isGluing hN hX, ?_⟩
    rw [← BichromeCobordism.hom_comp hX, hf, hg]
    rfl

instance isMonoidal_admissibleBichrome : (admissibleBichrome i).IsMonoidal := .mk' _ <| by
  rintro S T S' T' f g ⟨M, hM, hf⟩ ⟨N, hN, hg⟩
  obtain ⟨X, hX, h⟩ := M.exists_isDisjointUnion N
  exact ⟨X, hX hM hN, (BichromeCobordism.hom_eq_of_isDisjointUnion h).trans
    (congrArg₂ (fun a b => (blueSumIso _ _).hom ≫ (a ⊗ₘ b) ≫ (blueSumIso _ _).inv) hf hg)⟩

instance isStableUnderBraiding_admissibleBichrome :
    (admissibleBichrome i).IsStableUnderBraiding where
  associator_hom_mem S T U := (admissibleBichrome_of_hom_eq (BlueCob.associator_hom S T U)).1
  associator_inv_mem S T U := (admissibleBichrome_of_hom_eq (BlueCob.associator_hom S T U)).2
  leftUnitor_hom_mem S := (admissibleBichrome_of_hom_eq (BlueCob.leftUnitor_hom S)).1
  leftUnitor_inv_mem S := (admissibleBichrome_of_hom_eq (BlueCob.leftUnitor_hom S)).2
  rightUnitor_hom_mem S := (admissibleBichrome_of_hom_eq (BlueCob.rightUnitor_hom S)).1
  rightUnitor_inv_mem S := (admissibleBichrome_of_hom_eq (BlueCob.rightUnitor_hom S)).2
  braiding_hom_mem S T := (admissibleBichrome_of_hom_eq (BlueCob.braiding_hom S T)).1
  braiding_inv_mem S T := (admissibleBichrome_of_hom_eq (BlueCob.braiding_hom S T)).2

variable (i) in
/-- The symmetric monoidal category of admissible cobordisms with bichrome graphs. -/
abbrev BichromeCat := WideSubcategory (admissibleBichrome i)

/-- The morphism of an admissible bichrome cobordism. -/
def BichromeCobordism.IsAdmissible.hom {M : BichromeCobordism i S T} (h : M.IsAdmissible) :
    (⟨S⟩ : BichromeCat i) ⟶ ⟨T⟩ :=
  ⟨InducedCategory.homMk M.hom, M, h, rfl⟩

/-- Mapping cylinders represent the morphisms of isomorphisms. -/
theorem BichromeCobordism.IsAdmissible.hom_eq {A : BichromeCobordism i S T} (h : A.IsAdmissible)
    {g : SurfaceIso S T} (hA : A.IsMappingCylinder g.toDiffeomorph)
    {f : (⟨S⟩ : BichromeCat i) ⟶ ⟨T⟩} (hf : f.hom = BlueCob.isoHom g) : h.hom = f :=
  WideSubcategory.hom_ext _ (Eq.trans (InducedCategory.hom_ext
    (ofIso_eq_homMk (S := blueObj S) (T := blueObj T) g.blue hA).symm) hf.symm)

variable {V : Type w} [Category.{w'} V] [MonoidalCategory V] [SymmetricCategory V]
  {obj : DecoratedSurface C → V}
  {map : ∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ V ≅ obj DecoratedSurface.empty}

/-- A braided monoidal functor gives a theory on representatives. -/
theorem isBichromeTQFT_of_braided (G : BichromeCat i ⥤ V) [G.Braided] :
    IsBichromeTQFT (i := i) (fun S => G.obj ⟨S⟩) (fun _ h => G.map h.hom)
      (fun S T => Functor.Monoidal.μIso G ⟨S⟩ ⟨T⟩) (Functor.Monoidal.εIso G) where
  map_comp M₁ M₂ X h₁ h₂ h hX := by
    rw [← G.map_comp]
    exact congrArg G.map (WideSubcategory.hom_ext _ (InducedCategory.hom_ext
      (BichromeCobordism.hom_comp hX).symm))
  μ_natural M M' X hM hM' hX hU := by
    rw [BichromeCobordism.cast_eq_relabel] at hU
    refine (Functor.LaxMonoidal.μ_natural G hM.hom hM'.hom).trans ?_
    exact congrArg (fun f => Functor.LaxMonoidal.μ G _ _ ≫ G.map f)
      (WideSubcategory.hom_ext _ (InducedCategory.hom_ext
        (BichromeCobordism.hom_eq_of_isDisjointUnion hU).symm))
  map_congr M M' _ _ h := congrArg G.map (WideSubcategory.hom_ext _ (InducedCategory.hom_ext
      (homMk_congr h)))
  map_id S I h hI := by
    rw [h.hom_eq (g := SurfaceIso.refl S) hI (f := 𝟙 _) rfl, G.map_id]
  associativity S T U A h hA := by
    rw [h.hom_eq (g := SurfaceIso.sumAssoc S T U) hA (f := (α_ _ _ _).hom)
      (BlueCob.associator_hom S T U)]
    exact Functor.LaxMonoidal.associativity G (⟨S⟩ : BichromeCat i) ⟨T⟩ ⟨U⟩
  left_unitality S A h hA := by
    rw [h.hom_eq (g := SurfaceIso.emptySum S) hA (f := (λ_ _).hom) (BlueCob.leftUnitor_hom S)]
    exact Functor.LaxMonoidal.left_unitality G (⟨S⟩ : BichromeCat i)
  right_unitality S A h hA := by
    rw [h.hom_eq (g := SurfaceIso.sumEmpty S) hA (f := (ρ_ _).hom) (BlueCob.rightUnitor_hom S)]
    exact Functor.LaxMonoidal.right_unitality G (⟨S⟩ : BichromeCat i)
  braided S T A h hA := by
    rw [h.hom_eq (g := SurfaceIso.sumComm S T) hA (f := (β_ _ _).hom) (BlueCob.braiding_hom S T)]
    exact Functor.LaxBraided.braided (F := G) (⟨S⟩ : BichromeCat i) ⟨T⟩

/-- The functor of a theory on representatives. -/
def IsBichromeTQFT.toFunctor (h : IsBichromeTQFT obj map μ ε) : BichromeCat i ⥤ V where
  obj S := obj S.obj
  map f := map f.property.choose f.property.choose_spec.1
  map_id S := by
    have hI := (𝟙 S : S ⟶ S).property.choose_spec
    obtain ⟨I, hI', hc, hh⟩ := BichromeCobordism.exists_hom_eq_ofIso i
      (SurfaceIso.refl (show DecoratedSurface C from S.obj))
    refine (h.map_congr _ (.ofBlue i I) _ (BichromeCobordism.isAdmissible_ofBlue_iff.2 hI')
      ?_).trans (h.map_id _ _ _ hc.blue)
    exact Quotient.exact (hI.2.trans hh.symm)
  map_comp f g := by
    obtain ⟨X, hX⟩ := f.property.choose.exists_isGluing g.property.choose
    have hX' := f.property.choose_spec.1.of_isGluing g.property.choose_spec.1 hX
    refine (h.map_congr _ X _ hX' (Quotient.exact ((f ≫ g).property.choose_spec.2.trans ?_))).trans
      (h.map_comp _ _ _ _ _ hX' hX)
    exact (congrArg₂ (· ≫ ·) f.property.choose_spec.2 g.property.choose_spec.2).symm.trans
      (BichromeCobordism.hom_comp hX)

/-- Its values on the representatives. -/
theorem IsBichromeTQFT.toFunctor_map (h : IsBichromeTQFT obj map μ ε) {M : BichromeCobordism i S T}
    (hM : M.IsAdmissible) : h.toFunctor.map hM.hom = map M hM :=
  h.map_congr _ _ _ _ (Quotient.exact hM.hom.property.choose_spec.2)

/-- Structure morphisms are the images of mapping cylinders. -/
theorem IsBichromeTQFT.exists_toFunctor_map_eq (h : IsBichromeTQFT obj map μ ε)
    {f : (⟨S⟩ : BichromeCat i) ⟶ ⟨T⟩} {g : SurfaceIso S T} (hf : f.hom = BlueCob.isoHom g) :
    ∃ (A : BichromeCobordism i S T) (hA : A.IsAdmissible), A.IsMappingCylinder g.toDiffeomorph ∧
      h.toFunctor.map f = map A hA := by
  obtain ⟨A, hA, hc, -⟩ := BichromeCobordism.exists_hom_eq_ofIso i g
  have hA := (BichromeCobordism.isAdmissible_ofBlue_iff (i := i)).2 hA
  exact ⟨.ofBlue i A, hA, hc.blue, by rw [← hA.hom_eq hc.blue hf, h.toFunctor_map]⟩

/-- The products are natural. -/
theorem IsBichromeTQFT.toFunctor_natural (h : IsBichromeTQFT obj map μ ε)
    {S T S' T' : BichromeCat i} (f : S ⟶ T) (f' : S' ⟶ T') :
    (h.toFunctor.map f ⊗ₘ h.toFunctor.map f') ≫ (μ T.obj T'.obj).hom =
      (μ S.obj S'.obj).hom ≫ h.toFunctor.map (f ⊗ₘ f') := by
  obtain ⟨M, hM, hf⟩ := f.property
  obtain ⟨M', hM', hf'⟩ := f'.property
  obtain rfl : hM.hom = f := WideSubcategory.hom_ext _ (InducedCategory.hom_ext hf)
  obtain rfl : hM'.hom = f' := WideSubcategory.hom_ext _ (InducedCategory.hom_ext hf')
  obtain ⟨X, hX, hU⟩ := M.exists_isDisjointUnion M'
  have e : (hX hM hM').hom = hM.hom ⊗ₘ hM'.hom := WideSubcategory.hom_ext _
    (InducedCategory.hom_ext (BichromeCobordism.hom_eq_of_isDisjointUnion hU))
  rw [← BichromeCobordism.cast_eq_relabel X
    (by rw [DecoratedSurface.blue_sum, DecoratedSurface.blue_sum])] at hU
  rw [h.toFunctor_map, h.toFunctor_map, ← e]
  exact (h.μ_natural M M' X hM hM' (hX hM hM') hU).trans
    (congrArg ((μ _ _).hom ≫ ·) (h.toFunctor_map (hX hM hM')).symm)

/-- The functor of a theory is monoidal. -/
def IsBichromeTQFT.coreMonoidal (h : IsBichromeTQFT obj map μ ε) : h.toFunctor.CoreMonoidal where
  εIso := ε
  μIso S T := μ S.obj T.obj
  μIso_hom_natural_left f S := by
    have e := h.toFunctor_natural f (𝟙 S)
    rwa [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at e
  μIso_hom_natural_right S f := by
    have e := h.toFunctor_natural (𝟙 S) f
    rwa [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at e
  associativity S T U := by
    obtain ⟨A, hA, hc, e⟩ := h.exists_toFunctor_map_eq (f := (α_ S T U).hom)
      (BlueCob.associator_hom (C := C) S.obj T.obj U.obj)
    exact (congrArg (_ ≫ _ ≫ ·) e).trans (h.associativity _ _ _ A hA hc)
  left_unitality S := by
    obtain ⟨A, hA, hc, e⟩ := h.exists_toFunctor_map_eq (f := (λ_ S).hom)
      (BlueCob.leftUnitor_hom (C := C) S.obj)
    exact (h.left_unitality _ A hA hc).trans (congrArg (_ ≫ _ ≫ ·) e.symm)
  right_unitality S := by
    obtain ⟨A, hA, hc, e⟩ := h.exists_toFunctor_map_eq (f := (ρ_ S).hom)
      (BlueCob.rightUnitor_hom (C := C) S.obj)
    exact (h.right_unitality _ A hA hc).trans (congrArg (_ ≫ _ ≫ ·) e.symm)

/-- **Bichrome theories are braided monoidal functors.** Data on surfaces and on admissible
cobordisms with bichrome graphs are a bichrome theory exactly when they are the values, the products
and the unit of a braided monoidal functor on the category of admissible bichrome cobordisms. -/
theorem isBichromeTQFT_iff_exists_braided :
    IsBichromeTQFT obj map μ ε ↔
      ∃ (G : BichromeCat i ⥤ V) (_ : G.Braided) (e : ∀ S, G.obj ⟨S⟩ = obj S),
        (∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T) (h : M.IsAdmissible),
          map M h = eqToHom (e S).symm ≫ G.map h.hom ≫ eqToHom (e T)) ∧
        (∀ S T, (μ S T).hom = (eqToHom (e S).symm ⊗ₘ eqToHom (e T).symm) ≫
          Functor.LaxMonoidal.μ G ⟨S⟩ ⟨T⟩ ≫ eqToHom (e (S.sum T))) ∧
        ε.hom = Functor.LaxMonoidal.ε G ≫ eqToHom (e DecoratedSurface.empty) := by
  constructor
  · intro h
    let _ : h.toFunctor.Monoidal := h.coreMonoidal.toMonoidal
    refine ⟨h.toFunctor, { braided := fun S T => ?_ }, fun _ => rfl, fun M hM => ?_,
      fun S T => ?_, ?_⟩
    · obtain ⟨A, hA, hc, e⟩ := h.exists_toFunctor_map_eq (f := (β_ S T).hom)
        (BlueCob.braiding_hom (C := C) S.obj T.obj)
      exact (congrArg (_ ≫ ·) e).trans (h.braided _ _ A hA hc)
    · exact (h.toFunctor_map hM).symm.trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    · have e : (𝟙 (obj S) ⊗ₘ 𝟙 (obj T)) ≫ (μ S T).hom ≫ 𝟙 _ = (μ S T).hom := by simp
      exact e.symm
    · exact (Category.comp_id _).symm
  · rintro ⟨G, _, e, hmap, hμ, hε⟩
    obtain rfl : (fun S => G.obj ⟨S⟩) = obj := funext e
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_tensorHom_id] at hmap hμ hε
    have h₁ : @map = @fun _ _ _ h => G.map h.hom := by
      funext S T M h
      exact hmap M h
    have h₂ : μ = fun S T => Functor.Monoidal.μIso G ⟨S⟩ ⟨T⟩ := by
      funext S T
      exact Iso.ext ((hμ S T).trans (Category.comp_id _))
    have h₃ : ε = Functor.Monoidal.εIso G := Iso.ext (hε.trans (Category.comp_id _))
    rw [h₁, h₂, h₃]
    exact isBichromeTQFT_of_braided G

end

end DGGPR
