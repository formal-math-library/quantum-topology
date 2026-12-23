/-
Bifunctors of complexes with one complex fixed.
-/
import Canon.Lemmas.Algebra.Homology.MapBifunctorTransport
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Bifunctors of complexes with one complex fixed

For a bifunctor `F` and a complex `L` the functor `M ↦ F(M, L)` totalises to `K ↦ F(K, L)`, and
this is compatible with transport along functors in all three variables.

## Main definitions

* `CategoryTheory.Functor.bifunctorRows`, `mapBifunctorRowsIso`
* `CategoryTheory.Functor.bifunctorRowsTransportIso`
-/

open CategoryTheory Limits ComplexShape

noncomputable section

namespace CategoryTheory.Functor

section

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [∀ X, (F.obj X).Additive]
  (L : CochainComplex C₂ ℤ)

/-- `M ↦ F(M, L)`. -/
def bifunctorRows : C₁ ⥤ CochainComplex D ℤ where
  obj M := ((F.obj M).mapHomologicalComplex (up ℤ)).obj L
  map f := (NatTrans.mapHomologicalComplex (F.map f) (up ℤ)).app L
  map_id M := HomologicalComplex.hom_ext _ _ fun p => NatTrans.congr_app (F.map_id M) (L.X p)
  map_comp f g := HomologicalComplex.hom_ext _ _ fun p =>
    NatTrans.congr_app (F.map_comp f g) (L.X p)

variable [F.Additive]

instance : (bifunctorRows F L).Additive where
  map_add {_ _ f g} := HomologicalComplex.hom_ext _ _ fun p =>
    NatTrans.congr_app (F.map_add (f := f) (g := g)) (L.X p)

omit [F.Additive] in
instance (J : Type) [∀ Y, PreservesColimitsOfShape (Discrete J) (F.flip.obj Y)] :
    PreservesColimitsOfShape (Discrete J) (bifunctorRows F L) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun p =>
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) (F.flip.obj (L.X p)))

omit [F.Additive] in
instance [HasZeroObject D] [∀ Y, (F.flip.obj Y).PreservesMonomorphisms] :
    (bifunctorRows F L).PreservesMonomorphisms where
  preserves f _ := @HomologicalComplex.mono_of_mono_f _ _ _ _ _ _ _ _ fun p =>
    inferInstanceAs (Mono ((F.flip.obj (L.X p)).map f))

variable [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- Its totalisation is the bifunctor on complexes. -/
def mapBifunctorRowsIso :
    (F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (whiskeringRight _ _ _).obj
        (HomologicalComplex₂.totalFunctor D (up ℤ) (up ℤ) (up ℤ))).flip.obj L ≅
      HomologicalComplex₂.totalisation (bifunctorRows F L) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

end

section Transport

variable {C₁ C₂ D C₁' C₂' D' : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Category* C₁'] [Category* C₂'] [Category* D'] [Preadditive C₁] [Preadditive C₂]
  [Preadditive D] [Preadditive C₁'] [Preadditive C₂'] [Preadditive D']
  {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  {F' : C₁' ⥤ C₂' ⥤ D'} [F'.Additive] [∀ X, (F'.obj X).Additive]
  {G₁ : C₁ ⥤ C₁'} [G₁.Additive] {G₂ : C₂ ⥤ C₂'} [G₂.Additive] {H : D ⥤ D'} [H.Additive]
  [∀ L : HomologicalComplex₂ D (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [∀ L : HomologicalComplex₂ D' (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]

/-- Transport of bifunctors of complexes with one complex fixed. -/
def bifunctorRowsTransportIso (e : G₁ ⋙ F' ⋙ (whiskeringLeft _ _ _).obj G₂ ≅
      F ⋙ (whiskeringRight _ _ _).obj H) (L : CochainComplex C₂ ℤ) :
    HomologicalComplex₂.totalisation (bifunctorRows F L) ⋙ H.mapHomologicalComplex (up ℤ) ≅
      G₁.mapHomologicalComplex (up ℤ) ⋙ HomologicalComplex₂.totalisation
        (bifunctorRows F' ((G₂.mapHomologicalComplex (up ℤ)).obj L)) :=
  isoWhiskerRight (mapBifunctorRowsIso F L).symm _ ≪≫
    (isoWhiskerRight (mapBifunctorTotalTransportIso e) ((evaluation _ _).obj L)).symm ≪≫
    isoWhiskerLeft _ (mapBifunctorRowsIso F' _)

end Transport

end CategoryTheory.Functor

end
