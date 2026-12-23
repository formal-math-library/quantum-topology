/-
The identity theory gives back every endofunctor of the category of vector spaces.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.Independence
import Canon.Lemmas.HigherCat.UnitEndomorphismsPath
import Canon.PrTensor.FramedFieldTheory.StateSpace

/-!
# Values of the identity theory

For the identity theory of a model of `Tens` or of a sub-4-category of `BrTens`, the endofunctor
of vector spaces read at the closed cell of the loop of an endofunctor `g` is `g`, naturally in
`g`.

## Main results

* `BraidedDualizability.FFT.exists_iso_valueEndofunctor_id_two`,
  `exists_iso_valueEndofunctor_id_three`: the identity theory gives back the endofunctors and
  their transformations.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.FFT

/-- An equivalence given by labels in a cast of `V'`, through a map that factors over `f`, is
undone by `f` followed by the inverse, naturally in the labels. -/
theorem exists_iso_comp_inv_of_labels {U V V' W : NUpleSimplicialSpace.{v} 1} {C : Type*}
    [Category C] (f : U ⟶ W) (L : C ⥤ hoCat W) [L.IsEquivalence] (H : V = V') (φ : V' ⟶ U)
    {ψ : V' ⟶ W} (h : ψ = φ ≫ f) (x : C → V.Obj)
    (y : ∀ {g g' : C}, (g ⟶ g') → (V.homSpace (x g) (x g')).Obj)
    (hobj : ∀ g, L.obj g = (hoCat.map (eqToHom H ≫ ψ)).obj (hoCat.mk (x g)))
    (hmap : ∀ (g g' : C) (η : g ⟶ g'), L.map η = eqToHom (hobj g) ≫
      (hoCat.map (eqToHom H ≫ ψ)).map (hoCat.homMk (y η)) ≫ eqToHom (hobj g').symm) :
    ∃ ι : ∀ g, g ≅ (hoCat.map f ⋙ L.inv).obj ((hoCat.map (eqToHom H ≫ φ)).obj (hoCat.mk (x g))),
      ∀ (g g' : C) (η : g ⟶ g'), η ≫ (ι g').hom =
        (ι g).hom ≫ (hoCat.map f ⋙ L.inv).map
          ((hoCat.map (eqToHom H ≫ φ)).map (hoCat.homMk (y η))) := by
  subst h
  subst H
  have hH : hoCat.map (eqToHom rfl ≫ φ ≫ f) = hoCat.map (eqToHom rfl ≫ φ) ⋙ hoCat.map f := by
    rw [← hoCat.map_comp, Category.assoc]
  refine ⟨fun g => L.asEquivalence.unitIso.app g ≪≫
    L.inv.mapIso (eqToIso ((hobj g).trans (Functor.congr_obj hH (hoCat.mk (x g))))),
    fun g g' η => ?_⟩
  have h₁ : L.map η ≫ eqToHom ((hobj g').trans (Functor.congr_obj hH (hoCat.mk (x g')))) =
      eqToHom ((hobj g).trans (Functor.congr_obj hH (hoCat.mk (x g)))) ≫
        (hoCat.map f).map ((hoCat.map (eqToHom rfl ≫ φ)).map (hoCat.homMk (y η))) := by
    rw [hmap, Functor.congr_hom hH (hoCat.homMk (y η))]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Functor.comp_map]
    exact congrArg _ (Category.comp_id _)
  have h₂ : η ≫ L.asEquivalence.unit.app g' =
      L.asEquivalence.unit.app g ≫ L.inv.map (L.map η) :=
    L.asEquivalence.unit.naturality η
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.inv.map _) h₂).trans
    ((Category.assoc _ _ _).trans ((congrArg (L.asEquivalence.unit.app g ≫ ·)
      ((L.inv.map_comp _ _).symm.trans ((congrArg L.inv.map h₁).trans
        (L.inv.map_comp _ _)))).trans (Category.assoc _ _ _).symm)))

/-- The comparison of loops is the loops as closed cells followed by the value of the identity
theory. -/
theorem loopComparison_eq_ofLoop_comp {d : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d))
    (e : (A.obj (0 : ℕ)).Obj) :
    symmMonoidalFun.loopComparison d (n := 1) A e = closedCells.ofLoop d (n := 1) A e ≫
      symmMonoidalFun.closedCellsValue d (n := 1) (symmMonoidalFun.ofNatTrans (𝟙 A)) := by
  unfold symmMonoidalFun.loopComparison symmMonoidalFun.closedCellsValue
  rw [symmMonoidalFun.closedCellsMap_strictify_ofNatTrans_id]

section Two

variable {K : Type u} [Field K] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  {P : TensPresentation K A} {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e)

/-- The loop of an endofunctor is that of its label. -/
theorem unitLoops_obj_two (g : TensPresentation.unitBimod K ⟶ TensPresentation.unitBimod K) :
    (TensPresentation.unitLoops hP).obj g =
      (hoCat.map (eqToHom (TensPresentation.unitSpace_eq hP) ≫
        symmMonoidalFun.loopComparison 2 (n := 1) A e)).obj (hoCat.mk (P.two g)) :=
  rfl

/-- The loop of a transformation is that of its label. -/
theorem unitLoops_map_two (g g' : TensPresentation.unitBimod K ⟶ TensPresentation.unitBimod K)
    (η : g ⟶ g') :
    (TensPresentation.unitLoops hP).map η =
      (hoCat.map (eqToHom (TensPresentation.unitSpace_eq hP) ≫
        symmMonoidalFun.loopComparison 2 (n := 1) A e)).map (hoCat.homMk (P.three η)) :=
  rfl

/-- The endofunctor that is the value of the identity theory at the closed cell of the loop of `g`
is `g`, compatibly with all transformations. -/
theorem exists_iso_valueEndofunctor_id_two :
    ∃ ι : ∀ g : TensPresentation.unitBimod K ⟶ TensPresentation.unitBimod K,
        g ≅ (TensPresentation.valueEndofunctor hP (symmMonoidalFun.ofNatTrans (𝟙 A))).obj
          ((hoCat.map (eqToHom (TensPresentation.unitSpace_eq hP) ≫
            closedCells.ofLoop 2 (n := 1) A e)).obj (hoCat.mk (P.two g))),
      ∀ (g g' : TensPresentation.unitBimod K ⟶ TensPresentation.unitBimod K) (η : g ⟶ g'),
        η ≫ (ι g').hom = (ι g).hom ≫
          (TensPresentation.valueEndofunctor hP (symmMonoidalFun.ofNatTrans (𝟙 A))).map
            ((hoCat.map (eqToHom (TensPresentation.unitSpace_eq hP) ≫
              closedCells.ofLoop 2 (n := 1) A e)).map (hoCat.homMk (P.three η))) := by
  have hcomp : symmMonoidalFun.loopComparison 2 (n := 1) A e =
      closedCells.ofLoop 2 (n := 1) A e ≫
        symmMonoidalFun.closedCellsValue 2 (n := 1) (symmMonoidalFun.ofNatTrans (n := 3) (𝟙 A)) :=
    loopComparison_eq_ofLoop_comp (d := 2) A e
  unfold TensPresentation.valueEndofunctor readValue
  exact exists_iso_comp_inv_of_labels
    (symmMonoidalFun.closedCellsValue 2 (n := 1) (symmMonoidalFun.ofNatTrans (n := 3) (𝟙 A)))
    (TensPresentation.unitLoops hP) (TensPresentation.unitSpace_eq hP)
    (closedCells.ofLoop 2 (n := 1) A e)
    hcomp (fun g => P.two g) (fun {_ _} η => P.three η) (unitLoops_obj_two hP)
    fun g g' η => (unitLoops_map_two hP g g' η).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end Two

section Three

variable {K : Type u} [Field K] {S : SubBrTens K} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {e : (A.obj (0 : ℕ)).Obj}
  (hP : BrTensPresentation.IsStrictAtUnitTwo P e)

/-- The loop of an endofunctor is that of its label. -/
theorem unitLoops_obj_three (g : BrTensPresentation.UnitEndofunctor S) :
    (BrTensPresentation.unitLoops hP).obj g =
      (hoCat.map (eqToHom (BrTensPresentation.unitSpace_eq hP) ≫
        symmMonoidalFun.loopComparison 3 (n := 1) A e)).obj (hoCat.mk (P.three g)) :=
  rfl

/-- The loop of a transformation is that of its label. -/
theorem unitLoops_map_three (g g' : BrTensPresentation.UnitEndofunctor S) (η : g ⟶ g') :
    (BrTensPresentation.unitLoops hP).map η =
      (hoCat.map (eqToHom (BrTensPresentation.unitSpace_eq hP) ≫
        symmMonoidalFun.loopComparison 3 (n := 1) A e)).map (hoCat.homMk (P.four η.hom)) :=
  rfl

/-- The endofunctor that is the value of the identity theory at the closed cell of the loop of `g`
is `g`, compatibly with all transformations. -/
theorem exists_iso_valueEndofunctor_id_three :
    ∃ ι : ∀ g : BrTensPresentation.UnitEndofunctor S,
        g ≅ (BrTensPresentation.valueEndofunctor hP (symmMonoidalFun.ofNatTrans (𝟙 A))).obj
          ((hoCat.map (eqToHom (BrTensPresentation.unitSpace_eq hP) ≫
            closedCells.ofLoop 3 (n := 1) A e)).obj (hoCat.mk (P.three g))),
      ∀ (g g' : BrTensPresentation.UnitEndofunctor S) (η : g ⟶ g'),
        η ≫ (ι g').hom = (ι g).hom ≫
          (BrTensPresentation.valueEndofunctor hP (symmMonoidalFun.ofNatTrans (𝟙 A))).map
            ((hoCat.map (eqToHom (BrTensPresentation.unitSpace_eq hP) ≫
              closedCells.ofLoop 3 (n := 1) A e)).map (hoCat.homMk (P.four η.hom))) := by
  have hcomp : symmMonoidalFun.loopComparison 3 (n := 1) A e =
      closedCells.ofLoop 3 (n := 1) A e ≫
        symmMonoidalFun.closedCellsValue 3 (n := 1) (symmMonoidalFun.ofNatTrans (n := 4) (𝟙 A)) :=
    loopComparison_eq_ofLoop_comp (d := 3) A e
  unfold BrTensPresentation.valueEndofunctor readValue
  exact exists_iso_comp_inv_of_labels
    (symmMonoidalFun.closedCellsValue 3 (n := 1) (symmMonoidalFun.ofNatTrans (n := 4) (𝟙 A)))
    (BrTensPresentation.unitLoops hP) (BrTensPresentation.unitSpace_eq hP)
    (closedCells.ofLoop 3 (n := 1) A e)
    hcomp (fun g => P.three g) (fun {_ _} η => P.four η.hom) (unitLoops_obj_three hP)
    fun g g' η => (unitLoops_map_three hP g g' η).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end Three

end BraidedDualizability.FFT
