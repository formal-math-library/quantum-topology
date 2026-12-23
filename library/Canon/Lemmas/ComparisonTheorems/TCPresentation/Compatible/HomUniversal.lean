/-
Universal arrows to categories of right exact functors.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.InternalHom
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Cells

/-!
# Universal arrows to categories of right exact functors

A universal functor of two variables is a universal arrow to the functor that sends a category `D`
to the category of right exact functors from a fixed category to `D`.

* `ComparisonTheorems.TCPresentation.homMulti`: the functors of two variables of the 1-cells to a category
  of right exact functors.
* `ComparisonTheorems.TCPresentation.isEquivalence_homMap_precomp`: the universal property.
* `ComparisonTheorems.TCPresentation.exists_homMulti_iso`: every right exact functor of two variables
  comes from a 1-cell.
-/

universe w

open CategoryTheory CategoryTheory.Limits TensorCat

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [CommRing k] (A B V : RexCat.{w, w, w + 1} k) {D P : RexCat.{w, w, w + 1} k}

/-- The functors of the 1-cells between two finitely cocomplete linear categories. -/
@[simps]
def homToFunctor : (A ⟶ B) ⥤ (A ⥤ B) where
  obj F := F.functor
  map η := η

/-- The 2-cells between 1-cells are all the natural transformations. -/
instance : (homToFunctor A B).Full := ⟨fun η => ⟨η, rfl⟩⟩

/-- The 2-cells between 1-cells are natural transformations. -/
instance : (homToFunctor A B).Faithful := ⟨fun h => h⟩

/-- The functor from the product of a family of two categories to their product. -/
def pairProd : (RexOp.pair A V).total ⥤ A × V :=
  Functor.prod' (Pi.eval (fun i => ((RexOp.pair A V).cat i : Type (w + 1))) (0 : Fin 2))
    (Pi.eval (fun i => ((RexOp.pair A V).cat i : Type (w + 1))) (1 : Fin 2))

/-- The product of a family of two categories is their product. -/
instance : (pairProd A V).IsEquivalence where
  faithful := ⟨fun {x y f g} h => funext fun i => by
    fin_cases i
    · exact congrArg (fun e : (pairProd A V).obj x ⟶ (pairProd A V).obj y => e.1) h
    · exact congrArg (fun e : (pairProd A V).obj x ⟶ (pairProd A V).obj y => e.2) h⟩
  full := ⟨fun {x y} f => ⟨fun i => match i with
    | 0 => f.1
    | 1 => f.2, rfl⟩⟩
  essSurj := Functor.essSurj_of_surj fun p => ⟨(RexOp.Hom.pairFunctor A V).obj p, rfl⟩

variable (D) in
/-- The functors of two variables of the 1-cells to a category of right exact functors. -/
def homMulti : (A ⟶ homCat V D) ⥤ ((RexOp.pair A V).total ⥤ D) :=
  homToFunctor A (homCat V D) ⋙ (Functor.whiskeringRight _ _ _).obj (evalFunctor V D) ⋙
    Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (pairProd A V)

/-- The functors on the product of a family of two categories are the functors on their product. -/
instance : ((Functor.whiskeringLeft _ _ D).obj (pairProd A V)).IsEquivalence :=
  (pairProd A V).asEquivalence.congrLeft.isEquivalence_inverse

/-- The transformations of functors of two variables come from 2-cells. -/
instance : (homMulti A V D).Full := by
  unfold homMulti
  infer_instance

/-- The 2-cells are determined by the transformations of functors of two variables. -/
instance : (homMulti A V D).Faithful := by
  unfold homMulti
  infer_instance

variable {A V}

/-- The functors of two variables of composites with a 1-cell to a category of right exact functors
are composites with its functor of two variables. -/
def homMultiIso (u : A ⟶ homCat V P) (D : RexCat.{w, w, w + 1} k) :
    (homMap V P D ⋙ Bicategory.precomp (homCat V D) u) ⋙ homMulti A V D ≅
      homToFunctor P D ⋙ (Functor.whiskeringLeft _ _ D).obj ((homMulti A V P).obj u) :=
  NatIso.ofComponents (fun g => NatIso.ofComponents (fun x => Iso.refl _) fun {x y} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (g.functor.map_comp _ _).symm) fun _ => NatTrans.ext (funext fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The functor of two variables of a 1-cell to a category of right exact functors is right exact
and linear in each variable. -/
theorem isRightExactMultilinear_homMulti (F : A ⟶ homCat V D) :
    IsRightExactMultilinear k ((homMulti A V D).obj F) :=
  RexOp.Hom.isRightExactMultilinear_uncurry₂ (F.functor ⋙ evalFunctor V D)
    ⟨fun a => (rexBifunctors_evalFunctor V D).1 (F.functor.obj a), fun v =>
      rexFunctors_comp k D ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
        ((rexBifunctors_evalFunctor V D).2 v)⟩

/-- **A universal functor of two variables is a universal arrow** to the functor that sends a
category to the category of right exact functors from a fixed one. -/
theorem isEquivalence_homMap_precomp {u : A ⟶ homCat V P}
    (hu : IsUniversalMultilinear k ((homMulti A V P).obj u)) (D : RexCat.{w, w, w + 1} k) :
    (homMap V P D ⋙ Bicategory.precomp (homCat V D) u).IsEquivalence := by
  have h (g g' : P ⟶ D) := hu.bijective_whiskerLeft D g.functor g'.functor
    ⟨g.additive, g.linear, g.preservesFiniteColimits⟩
    ⟨g'.additive, g'.linear, g'.preservesFiniteColimits⟩
  have : (homToFunctor P D ⋙ (Functor.whiskeringLeft _ _ D).obj ((homMulti A V P).obj u)).Full :=
    ⟨(h _ _).2⟩
  have : (homToFunctor P D ⋙
      (Functor.whiskeringLeft _ _ D).obj ((homMulti A V P).obj u)).Faithful :=
    ⟨fun h' => (h _ _).1 h'⟩
  exact
    { faithful := Functor.Faithful.of_comp_iso (homMultiIso u D)
      full := Functor.Full.of_comp_faithful_iso (homMultiIso u D)
      essSurj := ⟨fun F => by
        obtain ⟨g, hg, ⟨i⟩⟩ := hu.exists_comp_iso D _ (isRightExactMultilinear_homMulti F)
        let g' : P ⟶ D :=
          { functor := g
            additive := hg.1
            linear := hg.2.1
            preservesFiniteColimits := hg.2.2 }
        exact ⟨g', ⟨(homMulti A V D).preimageIso ((homMultiIso u D).app g' ≪≫ i)⟩⟩⟩ }

/-- Every functor of two variables that is right exact and linear in each variable is, up to
isomorphism, the functor of two variables of a 1-cell to a category of right exact functors. -/
theorem exists_homMulti_iso {T : (RexOp.pair A V).total ⥤ D} (hT : IsRightExactMultilinear k T) :
    ∃ u : A ⟶ homCat V D, Nonempty ((homMulti A V D).obj u ≅ T) := by
  obtain ⟨u, ⟨i⟩⟩ := exists_comp_evalFunctor_iso (RexOp.Hom.toBifunctor (RexOp.Hom.ofMulti T hT))
    (RexOp.Hom.rexBifunctors_toBifunctor _ fun _ => rfl)
  have h : pairProd A V ⋙ RexOp.Hom.pairFunctor A V = 𝟭 _ :=
    Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl
  exact ⟨u, ⟨Functor.isoWhiskerLeft (pairProd A V) (Functor.uncurry.mapIso i ≪≫
    Functor.currying.counitIso.app (RexOp.Hom.pairFunctor A V ⋙ T)) ≪≫
      Functor.isoWhiskerRight (eqToIso h) T⟩⟩

end ComparisonTheorems.TCPresentation
