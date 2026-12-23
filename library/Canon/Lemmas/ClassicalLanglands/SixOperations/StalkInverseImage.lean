import Canon.ClassicalLanglands.DModule.GermAction
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkFrame
import Mathlib.Algebra.Category.ModuleCat.Stalk

/-!
# Stalks of the inverse image of a presheaf of rings

For a continuous map `f : X ⟶ Y` and a presheaf of rings `P` on `Y` the value at `x` identifies
the stalk of `f⁻¹P` at `x` with that of `P` at `f x`.  So the stalks of `f⁻¹D_Y` have the frames
of those of `D_Y`, and the stalks of a sheaf with an action of the sections of `P` are modules
over the stalks of `P`.

## Main results

* `ClassicalLanglands.inverseImageStalkEquiv`: `(f⁻¹P)_x ≃ P_(f x)`.
* `ClassicalLanglands.RelativeAction.germ_act`: the stalks of an action.
* `DerivedGeometry.inverseImageStalkFrame`: the frame of a stalk of `f⁻¹D_Y`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite Limits

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (P : TopCat.Presheaf RingCat.{u} Y) (x : X)

/-- The value at a point of a section of `f⁻¹P`. -/
def germValue {U : Opens X} (hx : x ∈ U) :
    germSubring f P U →+* TopCat.Presheaf.stalk (C := RingCat.{u}) P (f x) :=
  (Pi.evalRingHom (fun y : U => TopCat.Presheaf.stalk (C := RingCat.{u}) P (f y.1)) ⟨x, hx⟩).comp
    (germSubring f P U).subtype

/-- The values at a point, as a cocone on the sections of `f⁻¹P` near it. -/
def valueCocone : Cocone ((OpenNhds.inclusion x).op ⋙ (inverseImageRing f P).obj) where
  pt := TopCat.Presheaf.stalk (C := RingCat.{u}) P (f x)
  ι :=
    { app := fun W => RingCat.ofHom (germValue f P x W.unop.2)
      naturality := fun _ _ _ => rfl }

/-- The value at a point, on the stalk of `f⁻¹P`. -/
def inverseImageStalkHom :
    TopCat.Presheaf.stalk (C := RingCat.{u}) (inverseImageRing f P).obj x ⟶
      TopCat.Presheaf.stalk (C := RingCat.{u}) P (f x) :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ (inverseImageRing f P).obj) (valueCocone f P x)

theorem inverseImageStalkHom_germ {U : Opens X} (hx : x ∈ U) (s : germSubring f P U) :
    inverseImageStalkHom f P x
        (TopCat.Presheaf.germ (C := RingCat.{u}) (inverseImageRing f P).obj U x hx s) =
      s.1 ⟨x, hx⟩ :=
  ConcreteCategory.congr_hom (colimit.ι_desc
    (F := (OpenNhds.inclusion x).op ⋙ (inverseImageRing f P).obj)
    (valueCocone f P x) (op (⟨U, hx⟩ : OpenNhds x))) s

theorem bijective_inverseImageStalkHom : Function.Bijective (inverseImageStalkHom f P x) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun t => ?_⟩
  · obtain ⟨U, hxU, s, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (C := RingCat.{u}) (inverseImageRing f P).obj t
    have ht' : (s : germSubring f P U).1 ⟨x, hxU⟩ = 0 :=
      (inverseImageStalkHom_germ f P x hxU s).symm.trans ht
    obtain ⟨W, V, r, hxW, hWU, hV, he⟩ := (s : germSubring f P U).2 x hxU
    obtain ⟨V', hxV', i, i', hr⟩ := TopCat.Presheaf.germ_eq (C := RingCat.{u}) P (f x) (hV hxW)
      (hV hxW) r 0 (((he x hxW).symm.trans ht').trans (map_zero _).symm)
    have hle : W ⊓ (Opens.map f).obj V' ≤ U := inf_le_left.trans hWU
    refine Eq.trans ?_ (map_zero (TopCat.Presheaf.germ (C := RingCat.{u}) (inverseImageRing f P).obj
      (W ⊓ (Opens.map f).obj V') x ⟨hxW, hxV'⟩).hom)
    refine (TopCat.Presheaf.germ_res_apply (C := RingCat.{u}) (inverseImageRing f P).obj
      (homOfLE hle) x ⟨hxW, hxV'⟩ s).symm.trans (congrArg _ ?_)
    refine Subtype.ext (funext fun y => (he y.1 y.2.1).trans ?_)
    refine (TopCat.Presheaf.germ_res_apply (C := RingCat.{u}) P i (f y.1) y.2.2 r).symm.trans ?_
    exact (congrArg _ (hr.trans (map_zero _))).trans (map_zero _)
  · obtain ⟨V, hxV, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := RingCat.{u}) P t
    exact ⟨TopCat.Presheaf.germ (C := RingCat.{u}) (inverseImageRing f P).obj ((Opens.map f).obj V)
      x hxV (toGerms (U := (Opens.map f).obj V) le_rfl r),
      inverseImageStalkHom_germ f P x hxV _⟩

/-- The stalk of `f⁻¹P` at `x` is the stalk of `P` at `f x`. -/
def inverseImageStalkEquiv : TopCat.Presheaf.stalk (C := RingCat.{u}) (inverseImageRing f P).obj x ≃+*
    TopCat.Presheaf.stalk (C := RingCat.{u}) P (f x) :=
  RingEquiv.ofBijective (inverseImageStalkHom f P x).hom (bijective_inverseImageStalkHom f P x)

theorem inverseImageStalkEquiv_germ {U : Opens X} (hx : x ∈ U) (s : germSubring f P U) :
    inverseImageStalkEquiv f P x
        (TopCat.Presheaf.germ (C := RingCat.{u}) (inverseImageRing f P).obj U x hx s) =
      s.1 ⟨x, hx⟩ :=
  inverseImageStalkHom_germ f P x hx s

/-- A germ of `P` at `f x` is the germ at `x` of the section it gives. -/
theorem inverseImageStalkEquiv_symm_germ {U : Opens X} {V : Opens Y}
    (h : U ≤ (Opens.map f).obj V) (hx : x ∈ U) (r : P.obj (op V)) :
    (inverseImageStalkEquiv f P x).symm (germHom P (f x) (h hx) r) =
      TopCat.Presheaf.germ (C := RingCat.{u}) (inverseImageRing f P).obj U x hx (toGerms h r) :=
  (RingEquiv.symm_apply_eq _).2 (inverseImageStalkEquiv_germ f P x hx (toGerms h r)).symm

/-- The sheaf of germs of a presheaf has the same stalks, by the canonical map. -/
theorem inverseImageStalkEquiv_toInverseImageRingId (Q : TopCat.Presheaf RingCat.{u} X)
    (t : TopCat.Presheaf.stalk (C := RingCat.{u}) Q x) :
    inverseImageStalkEquiv (𝟙 X) Q x
      ((TopCat.Presheaf.stalkFunctor RingCat.{u} x).map (toInverseImageRingId Q) t) = t := by
  obtain ⟨U, hxU, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := RingCat.{u}) Q t
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact inverseImageStalkEquiv_germ (𝟙 X) Q x hxU _

namespace RelativeAction

variable {f P} (T : RelativeAction f P)

/-- The stalk of a sheaf with an action of `P` as a module over the stalk of `f⁻¹P`, read over
the stalk of `P` at the image point. -/
@[implicit_reducible]
def stalkModule : Module (TopCat.Presheaf.stalk (C := RingCat.{u}) P (f x))
    ↑(TopCat.Presheaf.stalk T.toPresheafOfModules.presheaf x) :=
  Module.compHom _ (inverseImageStalkEquiv f P x).symm.toRingHom

/-- In the stalks a section of `P` acts by its germ. -/
theorem germ_act {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (hx : x ∈ U)
    (r : P.obj (op V)) (t : T.carrier.obj (op U)) :
    letI := T.stalkModule x
    TopCat.Presheaf.germ T.toPresheafOfModules.presheaf U x hx (T.act h r t) =
      germHom P (f x) (h hx) r •
        (show ↑(TopCat.Presheaf.stalk T.toPresheafOfModules.presheaf x) from
          TopCat.Presheaf.germ T.toPresheafOfModules.presheaf U x hx t) := by
  have := PresheafOfModules.germ_ringCat_smul T.toPresheafOfModules x U hx (toGerms h r) t
  refine Eq.trans ?_ (this.trans ?_)
  · exact congrArg _ (T.smul_toGerms h r t).symm
  · exact congrArg (fun a : TopCat.Presheaf.stalk (C := RingCat.{u}) (inverseImageRing f P).obj x =>
      a • (show ↑(TopCat.Presheaf.stalk T.toPresheafOfModules.presheaf x) from
        TopCat.Presheaf.germ T.toPresheafOfModules.presheaf U x hx t))
      (inverseImageStalkEquiv_symm_germ f P x h hx r).symm

end RelativeAction

end ClassicalLanglands

namespace DerivedGeometry

open AlgebraicGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] (Y : Over (Spec (CommRingCat.of k)))
  {U : Y.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(Y.left, U) (Fin n)) {Z : TopCat.{u}} (g : Z ⟶ Y.left.toTopCat) {z : Z}
  (hz : g z ∈ U)

/-- The frame of the stalk of `g⁻¹D_Y` at a point given by coordinates near its image. -/
def inverseImageStalkFrame : DifferentialFrame (Y.left.presheaf.stalk (g z))
    (TopCat.Presheaf.stalk (C := RingCat.{u})
      (ClassicalLanglands.inverseImageRing g (differentialOperatorSheaf Y).obj).obj z) n :=
  (stalkFrame Y hU c hz).mapEquiv
    (ClassicalLanglands.inverseImageStalkEquiv g (differentialOperatorSheaf Y).obj z).symm

/-- The lifts of the derivations are the germs of the given ones. -/
theorem inverseImageStalkFrame_op (i : Fin n) :
    (inverseImageStalkFrame Y hU c g hz).op i =
      TopCat.Presheaf.germ (C := RingCat.{u})
        (ClassicalLanglands.inverseImageRing g (differentialOperatorSheaf Y).obj).obj
        ((Opens.map g).obj U) z hz (ClassicalLanglands.toGerms
          (U := (Opens.map g).obj U) le_rfl ((differentialFrameOn Y hU c).op i)) :=
  ClassicalLanglands.inverseImageStalkEquiv_symm_germ g (differentialOperatorSheaf Y).obj z le_rfl
    hz _

end DerivedGeometry
