import Canon.ClassicalLanglands.ChernClass
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage

/-!
# The splitting of the logarithmic extension over an open with a frame

A frame `e` of `L` on any open `U` splits `0 → O_X → E_L → N → 0` over `U`: an operator `P` goes
to the section with value `P (log g)` at a frame `g e`. Two frames `e`, `e' = g e` give two
splittings, which differ by `P ↦ P (log g)` over the intersection.

## Main definitions

* `ClassicalLanglands.frameSplitting`: the lift to `E_L` of the operators supported in `U`.
* `ClassicalLanglands.frameTransition`: the difference of two splittings, with values in `O_X`.

## Main results

* `ClassicalLanglands.frameTransition_app`: it is `P ↦ P (log g)`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra sectionOperatorsRing

variable {L : X.left.Modules} {U : X.left.Opens} {e : Γ(L, U)} (he : IsFrame L e)

/-- The function that takes the frame `e` to another frame inside `U`. -/
def frameUnit {W : X.left.Opens} (hW : W ≤ U) (c : Frame L W) : Γ(X.left, c.support.1)ˣ :=
  (IsFrame.exists_unit (he.map (c.le.trans hW)) c.isFrame).choose

theorem frameUnit_spec {W : X.left.Opens} (hW : W ≤ U) (c : Frame L W) :
    c.vec = (frameUnit he hW c : Γ(X.left, c.support.1)) •
      L.presheaf.map (homOfLE (c.le.trans hW)).op e :=
  (IsFrame.exists_unit (he.map (c.le.trans hW)) c.isFrame).choose_spec

theorem eq_frameUnit {W : X.left.Opens} (hW : W ≤ U) (c : Frame L W)
    (g : Γ(X.left, c.support.1)ˣ)
    (hg : c.vec = (g : Γ(X.left, c.support.1)) • L.presheaf.map (homOfLE (c.le.trans hW)).op e) :
    g = frameUnit he hW c :=
  Units.ext ((he c.support.1 (c.le.trans hW)).1 (hg.symm.trans (frameUnit_spec he hW c)))

variable [CharZero k]

set_option maxHeartbeats 1000000 in
/-- The section of the extension over an open inside `U` with a given operator that is `0` at
`e`. -/
def frameLift {W : X.left.Opens} (hW : W ≤ U) :
    (augmentationIdeal X).val.obj (op W) ⟶ (logExtension X L).val.obj (op W) :=
  ModuleCat.ofHom (X := (augmentationPresheaf X).obj (op W))
    (Y := (logExtensionPresheaf X L).obj (op W))
    { toFun := fun P => ⟨(fun c => logDerivative (frameUnit he hW c) (operatorAt P.1 c.support c.le), P.1),
    P.2, fun c d h g hg => by
      show logDerivative (frameUnit he hW d) _ =
        restrictSections X h (logDerivative (frameUnit he hW c) _) + _
      have e₁ : frameUnit he hW d =
          g * Units.map (restrictSections X h : Γ(X.left, c.support.1) →* _)
            (frameUnit he hW c) := by
        refine (eq_frameUnit he hW d _ ?_).symm
        rw [hg, frameUnit_spec he hW c, Scheme.Modules.map_smul,
          map_map_sections (c.le.trans hW) h, Units.val_mul, mul_smul]
        rfl
      rw [e₁, logDerivative_mul, add_comm,
        map_logDerivative (restrictSections X h) (frameUnit he hW c)
          (operatorAt P.1 c.support c.le) (operatorAt P.1 d.support d.le)
          fun s => P.1.2.1 ⟨c.support.1, c.le⟩ ⟨d.support.1, d.le⟩ h s]⟩
      map_add' := fun P Q => Subtype.ext (Prod.ext (funext fun c =>
    map_add (logDerivative (frameUnit he hW c)) (operatorAt P.1 c.support c.le)
      (operatorAt Q.1 c.support c.le)) rfl)
      map_smul' := fun Q P => Subtype.ext (Prod.ext (funext fun c =>
    logDerivative_mul_of_apply_one_eq_zero (frameUnit he hW c) (operatorAt Q c.support c.le)
      (operatorAt P.1 c.support c.le) (P.2 ⟨c.support.1, c.le⟩)) rfl) }

set_option maxHeartbeats 1000000 in
/-- The lifts at `e`, as a map to the direct image of the extension from `U`. -/
def frameSplittingHom :
    augmentationIdeal X ⟶ (openDirectImage U).obj (logExtension X L) :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := fun P => frameLift he (inf_le_left : U ⊓ W.unop ≤ U)
            (restrictSection (augmentationIdeal X) inf_le_right P)
          map_zero' := (congrArg (frameLift he _) (map_zero _)).trans
            (map_zero (frameLift he inf_le_left).hom)
          map_add' := fun P Q => (congrArg (frameLift he _) (map_add _ P Q)).trans
            (map_add (frameLift he inf_le_left).hom _ _) }
      naturality := fun _ _ _ => rfl }
    fun _ r P => (congrArg (frameLift he inf_le_left)
      (PresheafOfModules.map_smul (augmentationIdeal X).val (homOfLE inf_le_right).op r P)).trans
      ((frameLift he inf_le_left).hom.map_smul _ _)⟩

/-- The lift at `e` of the operators supported in `U`. -/
def frameSplitting : sectionsSupportedIn (augmentationIdeal X) U ⟶ logExtension X L :=
  ofDirectImage (frameSplittingHom he)

/-- Inside `U` the splitting is the lift at `e`. -/
theorem frameSplitting_app {W : X.left.Opens} (hW : W ≤ U)
    (s : (sectionsSupportedIn (augmentationIdeal X) U).val.obj (op W)) :
    (frameSplitting he).val.app (op W) s = frameLift he hW s.1 :=
  (eq_gluedImage (frameSplittingHom he) s
    ⟨rfl, fun _ hx hxU => absurd (hW hx) hxU⟩).symm

/-- It splits the extension. -/
theorem frameSplitting_comp :
    frameSplitting he ≫ logExtensionToAugmentation X L =
      sectionsSupportedInι (augmentationIdeal X) U := by
  refine (supportedHomEquiv _ _).injective
    (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_))
  obtain ⟨W⟩ := W
  ext P
  exact congrArg ((logExtensionToAugmentation X L).val.app (op (U ⊓ W)))
    (frameSplitting_app he inf_le_left (toSupported U _ P))

variable (hL : HasFrames L) {V : X.left.Opens} {e' : Γ(L, V)} (he' : IsFrame L e')

/-- The difference of the two splittings over the intersection has values in `O_X`. -/
def frameTransition : sectionsSupportedIn (augmentationIdeal X) (U ⊓ V) ⟶ structureModule X :=
  haveI := (logSequence_shortExact X L hL).mono_f
  (logSequence_shortExact X L hL).exact.lift
    (sectionsSupportedInOfLE _ inf_le_left ≫ frameSplitting he -
      sectionsSupportedInOfLE _ inf_le_right ≫ frameSplitting he')
    (by
      show (_ - _) ≫ logExtensionToAugmentation X L = 0
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, frameSplitting_comp,
        frameSplitting_comp]
      exact sub_self (sectionsSupportedInι (augmentationIdeal X) (U ⊓ V)))

theorem frameTransition_comp :
    frameTransition he hL he' ≫ functionsToLogExtension X L =
      sectionsSupportedInOfLE _ inf_le_left ≫ frameSplitting he -
        sectionsSupportedInOfLE _ inf_le_right ≫ frameSplitting he' :=
  haveI := (logSequence_shortExact X L hL).mono_f
  (logSequence_shortExact X L hL).exact.lift_f _ _

/-- If `e' = g e` on an affine open `W`, the transition takes `P` to `P (log g)` there. -/
theorem frameTransition_app (W : X.left.affineOpens) (hW : W.1 ≤ U ⊓ V) (g : Γ(X.left, W.1)ˣ)
    (hg : L.presheaf.map (homOfLE (hW.trans inf_le_right)).op e' =
      (g : Γ(X.left, W.1)) • L.presheaf.map (homOfLE (hW.trans inf_le_left)).op e)
    (s : (sectionsSupportedIn (augmentationIdeal X) (U ⊓ V)).val.obj (op W.1)) :
    (frameTransition he hL he').val.app (op W.1) s =
      logDerivative g (operatorAt s.1.1 W le_rfl) := by
  let c : Frame L W.1 := Frame.mk W le_rfl
    (L.presheaf.map (homOfLE (hW.trans inf_le_left)).op e) (he.map _)
  have h := congrArg (fun φ : sectionsSupportedIn (augmentationIdeal X) (U ⊓ V) ⟶ logExtension X L
    => φ.val.app (op W.1) s) (frameTransition_comp he hL he')
  have hU := frameSplitting_app he (hW.trans inf_le_left)
    ((sectionsSupportedInOfLE (augmentationIdeal X) inf_le_left).val.app (op W.1) s)
  have hV := frameSplitting_app he' (hW.trans inf_le_right)
    ((sectionsSupportedInOfLE (augmentationIdeal X) inf_le_right).val.app (op W.1) s)
  have hc := congrArg (fun p : logExtensionSections X L W.1 => (p.1.1 c).fn)
    (h.trans (congrArg₂ (· - ·) hU hV))
  have h₁ : frameUnit he (hW.trans inf_le_left) c = 1 :=
    (eq_frameUnit he _ c 1 (one_smul _ _).symm).symm
  have h₂ : frameUnit he' (hW.trans inf_le_right) c = g⁻¹ := by
    refine (eq_frameUnit he' _ c _ ?_).symm
    show L.presheaf.map (homOfLE (hW.trans inf_le_left)).op e = _
    exact ((congrArg ((↑g⁻¹ : Γ(X.left, W.1)) • ·) hg).trans ((mul_smul _ _ _).symm.trans
      ((congrArg (· • _) (Units.inv_mul g)).trans (one_smul _ _)))).symm
  have hz : logDerivative g⁻¹ (operatorAt s.1.1 W le_rfl) +
      logDerivative g (operatorAt s.1.1 W le_rfl) = 0 := by
    rw [← logDerivative_mul, inv_mul_cancel, logDerivative_one_eq_zero]
  let a : Γ(X.left, W.1) := (frameTransition he hL he').val.app (op W.1) s
  have hc' : restrictSections X (le_refl W.1) a = _ := hc
  refine ((restrictSections_self X _ a).symm.trans hc').trans ?_
  show logDerivative (frameUnit he (hW.trans inf_le_left) c) (operatorAt s.1.1 W le_rfl) -
    logDerivative (frameUnit he' (hW.trans inf_le_right) c) (operatorAt s.1.1 W le_rfl) = _
  rw [h₁, h₂]
  exact ((congrArg (· - _) (logDerivative_one_eq_zero (A := Γ(X.left, W.1)) _)).trans
    (zero_sub _)).trans (neg_eq_of_add_eq_zero_right hz)

end ClassicalLanglands

end
