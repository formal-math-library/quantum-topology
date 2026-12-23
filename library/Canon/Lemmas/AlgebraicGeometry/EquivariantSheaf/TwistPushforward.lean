/-
The derived pushforward along a projection commutes with twists.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Natural
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistPullback

/-!
# The derived pushforward along a projection commutes with twists

The restrictions of a twisted module to the opens over a chart are the twists of the restrictions.
So the Čech complexes commute with twists, and with them the derived pushforward.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.twistSndSystemIso`
* `AlgebraicGeometry.GradedRingDiagram.derivedTwistPushforwardSndIso`
-/

open CategoryTheory CategoryTheory.Linear Limits TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (m : ℤ)

/-- Lowering the weights commutes with placing an arrow over an open of the first factor. -/
theorem shiftWeight_map_siteHom {U U' : P} (h : U ≤ U') {A B : Y.Site} (f : A ⟶ B) :
    (Site.shiftWeight (X := X.prod Y) m).map (siteHom (X := X) h f) =
      siteHom h ((Site.shiftWeight m).map f) :=
  Subtype.ext ((Site.shiftWeight_map_val m (siteHom (X := X) h f)).trans
    (congrArg (fun b : Y.ring B.pos => (1 : X.ring U') ⊗ₜ[ℂ] b)
      (Site.shiftWeight_map_val m f).symm))

variable {ι : Type} (pos : Finset ι → P)
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T)

/-- A value of the system of a twisted module is the twisted value. -/
def twistSndObjIso (M : (X.prod Y).Modules) (S : Finset ι) :
    sndObj pos (((X.prod Y).twist m).obj M) S ≅ (Y.twist m).obj (sndObj pos M S) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _) fun {_ _} f =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hS =>
      congrArg (fun g => M.obj.map g (x hS)) (shiftWeight_map_siteHom m le_rfl f))

/-- The twisted values are compatible with the transition maps. -/
theorem sndTrans_comp_twistSndObjIso (M : (X.prod Y).Modules) {S T : Finset ι} (h : S ⊆ T) :
    sndTrans pos hpos (((X.prod Y).twist m).obj M) h ≫ (twistSndObjIso m pos M T).hom =
      (twistSndObjIso m pos M S).hom ≫ (Y.twist m).map (sndTrans pos hpos M h) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => ModuleCat.hom_ext
    (LinearMap.ext fun (x : (sndObj pos (((X.prod Y).twist m).obj M) S).obj.obj A) => ?_)))
  let x' : (sndObj pos M S).obj.obj ((Site.shiftWeight m).obj A) :=
    (twistSndObjIso m pos M S).hom.hom.app A x
  let y : (sndObj pos (((X.prod Y).twist m).obj M) T).obj.obj A :=
    (sndTrans pos hpos (((X.prod Y).twist m).obj M) h).hom.app A x
  let z : (sndObj pos M T).obj.obj ((Site.shiftWeight m).obj A) :=
    (twistSndObjIso m pos M T).hom.hom.app A y
  show z = (sndTrans pos hpos M h).hom.app ((Site.shiftWeight m).obj A) x'
  refine sndAt_ext (M := M) (A := (Site.shiftWeight m).obj A) fun hT => ?_
  show sndAt y hT = _
  by_cases hS : S.Nonempty
  · let w : M.obj.obj ((Site.shiftWeight m).obj (siteAt X Y (pos S) A)) := sndAt x hS
    have h₁ : sndAt y hT =
        M.obj.map ((Site.shiftWeight m).map (siteHom (X := X) (hpos hS h) (𝟙 A))) w :=
      sndTrans_apply pos hpos _ h hS hT A x
    have h₂ := sndTrans_apply pos hpos M h hS hT ((Site.shiftWeight m).obj A) x'
    have h₃ : (Site.shiftWeight m).map (siteHom (X := X) (hpos hS h) (𝟙 A)) =
        siteHom (hpos hS h) (𝟙 ((Site.shiftWeight m).obj A)) :=
      (shiftWeight_map_siteHom m (hpos hS h) (𝟙 A)).trans
        (congrArg (siteHom (hpos hS h)) ((Site.shiftWeight m).map_id A))
    rw [h₃] at h₁
    exact h₁.trans h₂.symm
  · exact (sndTrans_apply_of_empty pos hpos _ h hS hT A x).trans
      (sndTrans_apply_of_empty pos hpos M h hS hT ((Site.shiftWeight m).obj A) x').symm

/-- The system of a twisted module is the twisted system. -/
def twistSndSystemObjIso (M : (X.prod Y).Modules) :
    sndSystemObj pos hpos (((X.prod Y).twist m).obj M) ≅
      sndSystemObj pos hpos M ⋙ Y.twist m :=
  NatIso.ofComponents (twistSndObjIso m pos M) fun h =>
    sndTrans_comp_twistSndObjIso m pos hpos M (leOfHom h)

/-- **The systems commute with twists.** -/
def twistSndSystemIso :
    (X.prod Y).twist m ⋙ sndSystem pos hpos ≅
      sndSystem pos hpos ⋙ (Functor.whiskeringRight _ _ _).obj (Y.twist m) :=
  NatIso.ofComponents (twistSndSystemObjIso m pos hpos) fun _ =>
    NatTrans.ext <| funext fun _ => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
      ModuleCat.hom_ext <| LinearMap.ext fun _ => rfl

section Derived

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- The Čech complexes commute with twists. -/
def twistPushforwardComplexIso :
    ((X.prod Y).twist m).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ pushforwardComplex X Y ≅
      pushforwardComplex X Y ⋙ (Y.twist m).mapHomologicalComplex (ComplexShape.up ℤ) :=
  AlternatingCech.totalOnPrecompIso _ _ _ ≪≫
    AlternatingCech.totalOnIso _
      (twistSndSystemIso m chartPos fun hS h => chartPos_mono hS h) ≪≫
    (AlternatingCech.totalOnPostcompIso _ _ (Y.twist m)).symm

/-- **The derived pushforward commutes with the twist `{m}`.** -/
def derivedTwistPushforwardSndIso :
    (X.prod Y).derivedTwist m ⋙ derivedPushforwardSnd X Y ≅
      derivedPushforwardSnd X Y ⋙ Y.derivedTwist m :=
  Functor.isoWhiskerRight (CochainComplex.descendMapIso ((X.prod Y).twist m)).symm _ ≪≫
    (CochainComplex.descendComp _ (pushforwardComplex X Y)).symm ≪≫
    CochainComplex.descendNatIso (twistPushforwardComplexIso m X Y) ≪≫
    CochainComplex.descendComp (pushforwardComplex X Y) _ ≪≫
    Functor.isoWhiskerLeft _ (CochainComplex.descendMapIso (Y.twist m))

end Derived

end AlgebraicGeometry.GradedRingDiagram

end
