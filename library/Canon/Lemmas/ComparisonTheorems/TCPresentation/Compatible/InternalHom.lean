/-
The finitely cocomplete linear category of right exact linear functors.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Universal
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The category of right exact functors

The right exact linear functors between two finitely cocomplete linear categories form a finitely
cocomplete linear category, and right exact linear functors to it are the functors of two variables
that are right exact and linear in each variable.

## Main definitions

* `ComparisonTheorems.TCPresentation.homCat V D`: the category of the right exact linear functors from
  `V` to `D`.
* `ComparisonTheorems.TCPresentation.homMap V D D'`: its functoriality in `D`.
* `ComparisonTheorems.TCPresentation.evalFunctor V D`: the evaluation, and
  `ComparisonTheorems.TCPresentation.exists_comp_evalFunctor_iso`: its universal property.
-/

universe w

open CategoryTheory CategoryTheory.Limits TensorCat

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [CommRing k] (V D : RexCat.{w, w, w + 1} k)

/-- The functors on a small model of `V` that are right exact and linear on `V`. -/
def rexModel : ObjectProperty (SmallModel.{w} V ⥤ D) := fun F =>
  rexFunctors k V D ((equivSmallModel V).functor ⋙ F)

/-- Finite colimits of right exact linear functors are right exact and linear. -/
instance isClosedUnderColimitsOfShape_rexModel (J : Type) [SmallCategory J] [FinCategory J] :
    (rexModel V D).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro G ⟨h⟩
    let e := (equivSmallModel.{w} V).functor
    have hpt (v : SmallModel.{w} V) := isColimitOfPreserves ((evaluation _ _).obj v) h.isColimit
    have hι (j : J) {X Y : V} (f : X ⟶ Y) : (h.ι.app j).app (e.obj X) ≫ G.map (e.map f) =
        (e ⋙ h.diag.obj j).map f ≫ (h.ι.app j).app (e.obj Y) := ((h.ι.app j).naturality _).symm
    refine ⟨⟨fun {X Y} f g => (hpt _).hom_ext fun j => ?_⟩,
      ⟨fun {X Y} f r => (hpt _).hom_ext fun j => ?_⟩, ⟨fun K _ _ => ?_⟩⟩
    · have := (h.prop_diag_obj j).1
      refine (hι j (f + g)).trans ?_
      rw [Functor.map_add, Preadditive.add_comp, ← hι, ← hι, ← Preadditive.comp_add]
      rfl
    · have := (h.prop_diag_obj j).2.1
      refine (hι j (r • f)).trans ?_
      rw [Functor.map_smul, Linear.smul_comp, ← hι, ← Linear.comp_smul]
      rfl
    · have : PreservesColimitsOfShape K (e ⋙ h.diag.flip) := ⟨fun {F} => ⟨fun {c} hc =>
        ⟨evaluationJointlyReflectsColimits _ fun j =>
          have := (h.prop_diag_obj j).2.2
          isColimitOfPreserves (e ⋙ h.diag.obj j) hc⟩⟩⟩
      have : PreservesColimitsOfShape K (colim (J := J) (C := D)) :=
        colimConstAdj.leftAdjoint_preservesColimits.preservesColimitsOfShape
      let i : (e ⋙ h.diag.flip) ⋙ colim ≅ e ⋙ G := NatIso.ofComponents (fun X =>
        (colimit.isColimit (h.diag.flip.obj (e.obj X))).coconePointUniqueUpToIso (hpt (e.obj X)))
          fun {X Y} f => colimit.hom_ext fun j => by simp
      exact preservesColimitsOfShape_of_natIso i

/-- The functors from a small category to an essentially small one form an essentially small
category. -/
instance essentiallySmall_rexModel : EssentiallySmall.{w} (rexModel V D).FullSubcategory :=
  have : EssentiallySmall.{w} (SmallModel.{w} V ⥤ D) := .mk' (equivSmallModel.{w} D).congrRight
  essentiallySmall_of_fully_faithful (rexModel V D).ι

/-- The category of the right exact linear functors from `V` to `D`. -/
def homCat : RexCat.{w, w, w + 1} k where
  carrier := (rexModel V D).FullSubcategory
  hasFiniteColimits := ⟨fun _ _ _ => inferInstance⟩

/-- The right exact functors from `V` to `D` as functors on the small model. -/
def homIncl : homCat V D ⥤ SmallModel.{w} V ⥤ D :=
  (rexModel V D).ι

/-- The inclusion of the right exact functors is full. -/
instance : (homIncl V D).Full := inferInstanceAs (rexModel V D).ι.Full

/-- The inclusion of the right exact functors is faithful. -/
instance : (homIncl V D).Faithful := inferInstanceAs (rexModel V D).ι.Faithful

/-- Finite colimits of right exact functors are formed at the objects. -/
instance (J : Type) [SmallCategory J] [FinCategory J] : PreservesColimitsOfShape J (homIncl V D) :=
  inferInstanceAs (PreservesColimitsOfShape J (rexModel V D).ι)

/-- The values at an object form a right exact linear functor. -/
theorem rexFunctors_evaluation (v : SmallModel.{w} V) :
    rexFunctors k (homCat V D) D (homIncl V D ⋙ (evaluation _ _).obj v) :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, ⟨fun _ _ _ => inferInstance⟩⟩

variable {V D} {D' : RexCat.{w, w, w + 1} k}

/-- A functor to the category of right exact functors is right exact and linear if its values at
the objects are. -/
theorem rexFunctors_of_evaluation {A : RexCat.{w, w, w + 1} k} (F : A ⥤ homCat V D)
    (h : ∀ v, rexFunctors k A D (F ⋙ homIncl V D ⋙ (evaluation _ _).obj v)) :
    rexFunctors k A (homCat V D) F := by
  refine ⟨⟨fun {X Y} f g => ?_⟩, ⟨fun {X Y} f r => ?_⟩, ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc =>
    ⟨isColimitOfReflects (homIncl V D) (evaluationJointlyReflectsColimits _ fun v => ?_)⟩⟩⟩⟩⟩
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun v => ?_))
    have := (h v).1
    exact (F ⋙ homIncl V D ⋙ (evaluation _ _).obj v).map_add
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun v => ?_))
    have := (h v).2.1
    exact (F ⋙ homIncl V D ⋙ (evaluation _ _).obj v).map_smul r f
  · have := (h v).2.2
    exact isColimitOfPreserves (F ⋙ homIncl V D ⋙ (evaluation _ _).obj v) hc

/-- Composition with a right exact linear functor. -/
def postcompHom (V : RexCat.{w, w, w + 1} k) (F : D ⟶ D') : homCat V D ⥤ homCat V D' :=
  (rexModel V D').lift (homIncl V D ⋙ (Functor.whiskeringRight _ _ _).obj F.functor) fun G =>
    rexFunctors_comp k _ G.property ⟨F.additive, F.linear, F.preservesFiniteColimits⟩

/-- Composition with a right exact linear functor is right exact and linear. -/
theorem rexFunctors_postcompHom (V : RexCat.{w, w, w + 1} k) (F : D ⟶ D') :
    rexFunctors k (homCat V D) (homCat V D') (postcompHom V F) :=
  rexFunctors_of_evaluation _ fun v =>
    have h := rexFunctors_comp k D' (rexFunctors_evaluation V D v)
      (G := F.functor) ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
    h

variable (V D D') in
/-- Composition with right exact linear functors from `D` to `D'`. -/
def homMap : (D ⟶ D') ⥤ (homCat V D ⟶ homCat V D') where
  obj F :=
    { functor := postcompHom V F
      additive := (rexFunctors_postcompHom V F).1
      linear := (rexFunctors_postcompHom V F).2.1
      preservesFiniteColimits := (rexFunctors_postcompHom V F).2.2 }
  map η :=
    { app := fun G => ObjectProperty.homMk (Functor.whiskerLeft G.obj η)
      naturality := fun G G' θ => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun v =>
        η.naturality (((homIncl V D).map θ).app v))) }

variable (V D) in
/-- The evaluation of right exact functors from `V` to `D` at the objects of `V`. -/
def evalFunctor : homCat V D ⥤ V ⥤ D :=
  homIncl V D ⋙ (Functor.whiskeringLeft _ _ _).obj (equivSmallModel V).functor

variable (V D) in
/-- The evaluation is right exact and linear in each variable. -/
theorem rexBifunctors_evalFunctor : rexBifunctors k (homCat V D) V D (evalFunctor V D) :=
  ⟨fun G => G.property, fun v => rexFunctors_evaluation V D ((equivSmallModel V).functor.obj v)⟩

/-- The evaluation is full. -/
instance : (evalFunctor V D).Full := inferInstanceAs (Functor.Full (_ ⋙ _))

/-- The evaluation is faithful. -/
instance : (evalFunctor V D).Faithful := inferInstanceAs (Functor.Faithful (_ ⋙ _))

/-- Every functor of two variables that is right exact and linear in each variable is the composite
of the evaluation with a right exact linear functor. -/
theorem exists_comp_evalFunctor_iso {A : RexCat.{w, w, w + 1} k} (T : A ⥤ V ⥤ D)
    (hT : rexBifunctors k A V D T) :
    ∃ F : A ⟶ homCat V D, Nonempty (F.functor ⋙ evalFunctor V D ≅ T) := by
  let e := equivSmallModel.{w} V
  let i (a : A) : e.functor ⋙ e.inverse ⋙ T.obj a ≅ T.obj a :=
    Functor.isoWhiskerRight e.unitIso.symm (T.obj a)
  let F : A ⥤ homCat V D := (rexModel V D).lift (T ⋙ (Functor.whiskeringLeft _ _ _).obj e.inverse)
    fun a => rexFunctors_of_iso k (i a).symm (hT.1 a)
  have hF : rexFunctors k A (homCat V D) F :=
    rexFunctors_of_evaluation F fun v => hT.2 (e.inverse.obj v)
  exact ⟨{ functor := F
           additive := hF.1
           linear := hF.2.1
           preservesFiniteColimits := hF.2.2 }, ⟨NatIso.ofComponents i fun {a b} f =>
             NatTrans.ext (funext fun v => ((T.map f).naturality (e.unitIso.inv.app v)).symm)⟩⟩

end ComparisonTheorems.TCPresentation
