/-
The twist of a leg of a handle of a standard component is a Dehn twist.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Joints
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SeamDehnTwist
import Canon.Lemmas.BordismPresentation.Generation.Proofs.TwistAbsorb
import Canon.Lemmas.BordismPresentation.Model.StructureDiffeos
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Twists about the meridians

The twist of the first leg of a handle `Δ ≫ m` is the mapping cylinder of a turn of the collar of
that leg.  Inside a standard component it turns the collar of the leg of one handle and fixes
everything else, so it, or its inverse, is a Dehn twist about a meridian of the handle.

## Main results

* `BordismPresentation.Generation.exists_legTurn`: the turn in one handle.
* `BordismPresentation.Generation.exists_isRealised_handleSeam`: a handle shown in a component.
* `BordismPresentation.Generation.exists_isDehnTwist_legTwist`: the twist in the component.
-/

open Set CategoryTheory Bicategory
open scoped ContDiff
open Manifold (halfLineMk halfLineCoord)
open CategoryTheory.Bicategory.RibbonGen₁ (A)

noncomputable section

namespace BordismPresentation.Generation

open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model

variable {I : BuildInput}

/-- The collar of the first leg in a handle, on the side of the reversed pants. -/
def legCollar (I : BuildInput) (q : EuclideanHalfSpace 1 × Circle) : (handleBordism I).carrier :=
  glueL (BordismB.reverse I.mul) I.mul ((BordismB.reverse I.mul).outCollar (q.1, Sum.inl q.2))

variable (hI : I.IsCircleInput)
include hI

/-- **The twist of the first leg of a handle** is the mapping cylinder of a turn of its collar. -/
theorem exists_legTurn : ∃ L : CollarDiffeo (handleBordism I) (handleBordism I),
    IsCollarTurn (legCollar I) twistCollarProfile L ∧
      legCell I.data I.data.twist.hom (𝟙 _) = Class.ofDiffeo L := by
  obtain ⟨ι, κ, -, -, σ, δ, -, -, -, -, -, -, hθ⟩ := hI.circleCells
  obtain ⟨D, hD, hDt⟩ := exists_cylinderTurn isCollarProfile_twistCollarProfile
  have hx : I.data.twist.hom = Class.ofDiffeo D := hθ.unique hDt
  have hD' := hD.sumLeft circle
  let x := ((BordismBicat 1).monoidal.tensorIdIso I.data.obj I.data.obj).inv ≫
    tensorMap₂ (BordismBicat 1).monoidal.tensor I.data.twist.hom (𝟙 (𝟙 I.data.obj)) ≫
      ((BordismBicat 1).monoidal.tensorIdIso I.data.obj I.data.obj).hom
  obtain ⟨L, hL, e⟩ := exists_seamTwist I.data.comul I.data.mul
    isCollarProfile_twistCollarProfile hD' (x := x) (by
      dsimp only [x]
      rw [hx]
      refine (congrArg (fun i => Iso.inv i ≫ tensorMap₂ (BordismBicat 1).monoidal.tensor
        (Class.ofDiffeo D) (𝟙 (𝟙 I.data.obj)) ≫ Iso.hom i)
          (tensorIdIso_eq I.data.obj I.data.obj)).trans ?_
      refine (congrArg (fun z => _ ≫ z ≫ _)
        ((congrArg (Class.sum (Class.ofDiffeo D)) (Class.ofDiffeo_refl _).symm).trans
          (Class.sum_ofDiffeo D (CollarDiffeo.refl _)))).trans ?_
      exact ((congrArg (fun z => Class.vcomp _ z) (Class.vcomp_ofDiffeo _ _)).trans
        (Class.vcomp_ofDiffeo _ _)))
  exact ⟨L, hL, (legCell_eq_seamCell I.data _ _).trans e⟩

omit hI in
/-- **A handle shown in a component**: with `p` handles before and `q` after it, it is the middle
of a composite, and the handles after it keep their places. -/
theorem exists_isRealised_handleSeam
    {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence RibbonGen₁.{0} a b →
      BinarySentence RibbonGen₁.{0} a b → Type}
    {t : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b},
      G₂ f g → ((BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom I.data) f ⟶
        (BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom I.data) g)}
    (p q g : ℕ) (hg : p + (q + 1) = g) :
    ∃ e, IsRealised (fun _ => I.data.obj) (dataHom I.data) t (closedComponentSentence g)
        ((afterJoin q).comp (handleSentence.comp (beforeSeam p))) e ∧
      (∀ w, e (componentHandle I g ⟨p, by omega⟩ w) =
        firstPart (fun _ => I.data.obj) (dataHom I.data) (handleSentence.comp (beforeSeam p))
          (afterJoin q)
          (secondPart (fun _ => I.data.obj) (dataHom I.data) (beforeSeam p) handleSentence w)) ∧
      ∀ (j : Fin q) w, e (componentHandle I g ⟨p + 1 + j, by omega⟩ w) =
        secondPart (fun _ => I.data.obj) (dataHom I.data) (handleSentence.comp (beforeSeam p))
          (afterJoin q) (firstPart (fun _ => I.data.obj) (dataHom I.data) (handles q)
            RibbonGen₁.e (handlesPiece I q j w)) := by
  obtain ⟨e, he, hej⟩ := exists_isRealised_split (t := t) p (q + 1) g hg
  obtain ⟨e', he', he'T, he'j⟩ := exists_isRealised_moveHandle (t := t) (beforeSeam p) q
  obtain ⟨f, hf, fa⟩ := exists_isRealised_trans he he'
  refine ⟨f, hf, fun w => ?_, fun j w => ?_⟩
  · exact (fa _).trans ((congrArg e' ((hej (⟨0, Nat.succ_pos q⟩ : Fin (q + 1)) w).trans
      (congrArg _ (congrArg _ (handlesPiece_zero q (Nat.succ_pos q) w))))).trans (he'T w))
  · have hj : (⟨p + 1 + j, by omega⟩ : Fin g) = ⟨p + (⟨j + 1, by omega⟩ : Fin (q + 1)), by
        simp only; omega⟩ := Fin.ext (by simp only; omega)
    rw [hj]
    exact (fa _).trans ((congrArg e' ((hej _ w).trans (congrArg _ (congrArg _
      (handlesPiece_succ q j _ w))))).trans (he'j _))

/-- **The twist of a leg in a component**: read through a realised isomorphism which shows the
handle `p`, the twist of its first leg is the mapping cylinder of an isomorphism `a`, and
`a` or its inverse is a Dehn twist about a meridian of the handle. -/
theorem exists_isDehnTwist_legTwist {p q g : ℕ} (hpg : p < g)
    {e : CollarDiffeo (valueBordism (fun _ => I.data.obj) (dataHom I.data)
        (closedComponentSentence g))
      (valueBordism (fun _ => I.data.obj) (dataHom I.data)
        ((afterJoin q).comp (handleSentence.comp (beforeSeam p))))}
    (hep : ∀ w, e (componentHandle I g ⟨p, hpg⟩ w) =
      firstPart (fun _ => I.data.obj) (dataHom I.data) (handleSentence.comp (beforeSeam p))
        (afterJoin q)
        (secondPart (fun _ => I.data.obj) (dataHom I.data) (beforeSeam p) handleSentence w)) :
    ∃ a b : CollarDiffeo (valueBordism (fun _ => I.data.obj) (dataHom I.data)
        (closedComponentSentence g))
      (valueBordism (fun _ => I.data.obj) (dataHom I.data) (closedComponentSentence g)),
      Class.ofDiffeo a = Class.vcomp (Class.ofDiffeo e)
        (Class.vcomp (Class.hglue (Class.hglue (Class.id _)
          (legCell I.data I.data.twist.hom (𝟙 _))) (Class.id _)) (Class.ofDiffeo e.symm)) ∧
      (b = a ∨ b = a.symm) ∧
      Surface.IsDehnTwist (valueBordism (fun _ => I.data.obj) (dataHom I.data)
        (closedComponentSentence g)).orientation ∅
        (componentMeridian (I := I) (collarWidth / 2) g p) (QuotientGroup.mk (toMember b)) := by
  obtain ⟨L, hL, hLe⟩ := exists_legTurn hI
  let S := valueBordism (fun _ => I.data.obj) (dataHom I.data) (beforeSeam p)
  let X := valueBordism (fun _ => I.data.obj) (dataHom I.data) (afterJoin q)
  set a := e.trans ((glueDiffeo (glueDiffeo (CollarDiffeo.refl S) L)
    (CollarDiffeo.refl X)).trans e.symm) with hadef
  have hae : Class.ofDiffeo a = Class.vcomp (Class.ofDiffeo e)
      (Class.vcomp (Class.hglue (Class.hglue (Class.id S)
        (legCell I.data I.data.twist.hom (𝟙 _))) (Class.id X)) (Class.ofDiffeo e.symm)) := by
    rw [hadef]
    refine (Class.vcomp_ofDiffeo _ _).symm.trans (congrArg (Class.vcomp _)
      ((Class.vcomp_ofDiffeo _ _).symm.trans (congrArg (fun z => Class.vcomp z _) ?_)))
    refine (Class.hglue_ofDiffeo _ _).symm.trans ?_
    refine congrArg₂ Class.hglue ((Class.hglue_ofDiffeo _ _).symm.trans
      (congrArg₂ Class.hglue (Class.ofDiffeo_refl _) hLe.symm)) (Class.ofDiffeo_refl _)
  -- the handle as a piece of the component
  let F : (handleBordism I).carrier → _ := componentHandle I g ⟨p, hpg⟩
  have hF : F = e.symm ∘ glueL (glue S (handleBordism I)) X ∘ glueR S (handleBordism I) :=
    funext fun w => (e.symm_apply_apply _).symm.trans (congrArg e.symm (hep w))
  have hFi : IsInteriorPiece (handleBordism I) _ F := hF ▸
    (isInteriorPiece_collarDiffeo e.symm).comp
      ((isInteriorPiece_glueL _ _).comp (isInteriorPiece_glueR _ _))
  have haF : ∀ w, a (F w) = F (L w) := fun w => by
    rw [hF]
    show e.symm (glueDiffeo (glueDiffeo (CollarDiffeo.refl S) L) (CollarDiffeo.refl X)
      (e (e.symm _))) = _
    rw [e.apply_symm_apply]
    exact congrArg e.symm ((glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueR _ _ w)))
  have hao : ∀ y, y ∉ range F → a y = y := fun y hy => by
    obtain ⟨z, rfl⟩ : ∃ z, e.symm z = y := e.symm.toDiffeomorph.surjective y
    show e.symm (glueDiffeo _ _ (e (e.symm z))) = e.symm z
    rw [e.apply_symm_apply]
    refine congrArg e.symm ?_
    rcases glue_cases (glue S (handleBordism I)) X z with ⟨u, rfl⟩ | ⟨x, rfl⟩
    · refine (glueDiffeo_glueL _ _ _).trans (congrArg _ ?_)
      rcases glue_cases S (handleBordism I) u with ⟨s, rfl⟩ | ⟨w, rfl⟩
      · exact (glueDiffeo_glueL _ _ _).trans rfl
      · exact absurd ⟨w, congrFun hF w⟩ hy
    · exact (glueDiffeo_glueR _ _ _).trans rfl
  have hturn : IsCollarTurn (F ∘ legCollar I) twistCollarProfile a := hL.map haF hao
  have hinl : IsLocalDiffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1))) ∞
      (Sum.inl : Circle → (circle.sum circle).carrier) := fun x => _root_.isLocalDiffeomorphAt_inl x
  obtain ⟨b, hb, hbt⟩ := exists_isDehnTwist_of_collarTurn
    (hFi.injective.comp (injective_seamCollar (BordismB.reverse I.mul) I.mul
      Sum.inl_injective))
    (fun x hx => (isLocalDiffeomorphAt_seamCollar _ _ hinl hx).comp _ _
      (hFi.isLocalDiffeomorphAt _ (isInteriorPoint_handleMeridian hx _
        ⟨_, ⟨x.2, rfl⟩, congrArg (glueL (BordismB.reverse I.mul) I.mul)
          (congrArg I.mul.inCollar (Prod.ext (Manifold.halfLineMk_coord x.1) rfl))⟩)))
    hturn
  refine ⟨a, b, hae, hb, ?_⟩
  refine (congrArg (fun c => Surface.IsDehnTwist _ ∅ c _) ?_).mp hbt
  ext y
  simp only [componentMeridian, mem_iUnion]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨hpg, _, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, _, ⟨_, ⟨z, rfl⟩, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩

end BordismPresentation.Generation
