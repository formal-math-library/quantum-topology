/-
The join along the tube between two tori of the standard model.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.JoinInsert
import Canon.Lemmas.BordismPresentation.Model.TimeReverseCells
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Insertion
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Twists

/-!
# Loops of a seam in a row and the join cut along one

A family of cells is that of a seam when one isomorphism carries the loops inserted at that seam
to it; whiskering and mapping cylinders keep this, so the loops of the middle circle in a segment
between two tori of a closed row are those of a seam.  Hence the tube cut open and joined again on
that circle is a handle of index one followed by its reverse, the handle has the circle for belt
and absorbs the twist of the tube.

## Main definitions

* `BordismPresentation.Action.IsSeamFamily F Φ`: the cells `Φ` are the loops of the seam collar `F`.

## Main results

* `BordismPresentation.Action.isSeamFamily_joinCell`: segments in a row.
* `BordismPresentation.Action.exists_joinCut`: the join.
-/

open Set CategoryTheory Bicategory
open scoped ContDiff CategoryTheory.Prod
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Action

open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model BordismPresentation.MappingClass
open BordismPresentation.Generation (seamCell splitPiece mergePiece middleSeam threeCylindersDiffeo
  whisker_comp_seamCell exists_hasBelt_seamMu)

section Bicat

variable {B : Type*} [Bicategory B] {a b c d : B}

/-- A loop inserted between two 1-cells is the seam cell. -/
theorem whiskerLeft_inLoop (f : a ⟶ b) (x : 𝟙 b ⟶ 𝟙 b) (g : b ⟶ c) :
    f ◁ Planar.inLoop x g = seamCell f x g := by
  simp only [seamCell, Planar.inLoop]
  bicategory

/-- A cell between two composites, placed at the start of a longer one. -/
theorem joinCell_start {e : B} (f : a ⟶ b) (g : b ⟶ a) (t : a ⟶ e) (y : g ≫ f ⟶ g ≫ f) :
    (α_ (f ≫ g) (f ≫ g) t).inv ≫ ((α_ f g (f ≫ g)).hom ≫ f ◁ ((α_ g f g).inv ≫ y ▷ g ≫
      (α_ g f g).hom) ≫ (α_ f g (f ≫ g)).inv) ▷ t ≫ (α_ (f ≫ g) (f ≫ g) t).hom =
      𝟙 ((f ≫ g) ≫ (f ≫ g) ≫ t) ⊗≫ f ◁ y ▷ (g ≫ t) ⊗≫ 𝟙 ((f ≫ g) ≫ (f ≫ g) ≫ t) := by
  bicategory

end Bicat

variable {W X Y Z : CobBicat 1}

/-- The cells `Φ x` are the loops `x` inserted at one seam, whose collar is carried to `F`. -/
def IsSeamFamily {u : X ⟶ Z}
    (F : EuclideanHalfSpace 1 × Y.as.carrier → BordismB.carrier u)
    (Φ : (𝟙 Y ⟶ 𝟙 Y) → (u ⟶ u)) : Prop :=
  ∃ (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) (E : CollarDiffeo (glue S₁ S₂) u),
    (∀ x, Φ x = (mapCyl (f := S₁ ≫ S₂) E).inv ≫ seamCell S₁ x S₂ ≫ (mapCyl (f := S₁ ≫ S₂) E).hom) ∧
      ∀ q, E (glueL S₁ S₂ (BordismB.outCollar S₁ q)) = F q

variable {u : X ⟶ Z} {F : EuclideanHalfSpace 1 × Y.as.carrier → BordismB.carrier u}
  {Φ : (𝟙 Y ⟶ 𝟙 Y) → (u ⟶ u)}

/-- The loops of a seam themselves. -/
theorem isSeamFamily_seamCell (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsSeamFamily (u := f ≫ g) (fun q => glueL f g (BordismB.outCollar f q))
      (fun x => seamCell f x g) := by
  refine ⟨f, g, CollarDiffeo.refl _, fun x => ?_, fun q => rfl⟩
  have e : mapCyl (CollarDiffeo.refl (glue f g)) = Iso.refl (f ≫ g) :=
    Iso.ext (Class.ofDiffeo_refl _)
  rw [e]
  simp

/-- Loops of a seam carried along a mapping cylinder. -/
theorem IsSeamFamily.carry (h : IsSeamFamily F Φ) {v : X ⟶ Z} (e : CollarDiffeo u v) :
    IsSeamFamily (e ∘ F) fun x => (mapCyl e).inv ≫ Φ x ≫ (mapCyl e).hom := by
  obtain ⟨S₁, S₂, E, hΦ, hF⟩ := h
  refine ⟨S₁, S₂, E.trans e, fun x => ?_, fun q => congrArg e (hF q)⟩
  have h1 : (mapCyl (f := S₁ ≫ S₂) (E.trans e)) = mapCyl (f := S₁ ≫ S₂) E ≪≫ mapCyl e :=
    Iso.ext (mapCyl_trans_hom (f := S₁ ≫ S₂) E e).symm
  rw [h1]
  simp [hΦ]

/-- Loops of a seam whiskered before. -/
theorem IsSeamFamily.before (h : IsSeamFamily F Φ) (g : W ⟶ X) :
    IsSeamFamily (u := g ≫ u) (glueR g u ∘ F) fun x => g ◁ Φ x := by
  obtain ⟨S₁, S₂, E, hΦ, hF⟩ := h
  let G : CollarDiffeo (glue g (glue S₁ S₂)) (glue g u) := glueDiffeo (CollarDiffeo.refl g) E
  refine ⟨g ≫ S₁, S₂, (assocDiffeo g S₁ S₂).trans G, fun x => ?_, fun q => ?_⟩
  · have h1 : (mapCyl (f := (g ≫ S₁) ≫ S₂) (g := g ≫ u) ((assocDiffeo g S₁ S₂).trans G)) =
        α_ g S₁ S₂ ≪≫ whiskerLeftIso g (mapCyl (f := S₁ ≫ S₂) E) :=
      Iso.ext (((congrArg (fun z => (α_ g S₁ S₂).hom ≫ z)
          (mapCyl_whiskerLeft (m := 1) g (g := S₁ ≫ S₂) E)).trans
        (mapCyl_trans_hom (f := (g ≫ S₁) ≫ S₂) (g := g ≫ S₁ ≫ S₂) (h := g ≫ u)
          (assocDiffeo g S₁ S₂) G)).symm)
    rw [h1]
    simp [hΦ, seamCell]
  · show G (assocDiffeo g S₁ S₂ (glueL (glue g S₁) S₂ (glueR g S₁ (BordismB.outCollar S₁ q)))) = _
    rw [assocDiffeo_middle]
    exact (glueDiffeo_glueR (CollarDiffeo.refl g) E _).trans (congrArg (glueR g u) (hF q))

/-- Loops of a seam whiskered after. -/
theorem IsSeamFamily.after (h : IsSeamFamily F Φ) {T : CobBicat 1} (g : Z ⟶ T) :
    IsSeamFamily (u := u ≫ g) (glueL u g ∘ F) fun x => Φ x ▷ g := by
  obtain ⟨S₁, S₂, E, hΦ, hF⟩ := h
  let G : CollarDiffeo (glue (glue S₁ S₂) g) (glue u g) := glueDiffeo E (CollarDiffeo.refl g)
  refine ⟨S₁, S₂ ≫ g, (assocDiffeo S₁ S₂ g).symm.trans G, fun x => ?_, fun q => ?_⟩
  · have h1 : (mapCyl (f := S₁ ≫ S₂ ≫ g) (g := u ≫ g) ((assocDiffeo S₁ S₂ g).symm.trans G)) =
        (α_ S₁ S₂ g).symm ≪≫ whiskerRightIso (mapCyl (f := S₁ ≫ S₂) E) g :=
      Iso.ext (((congrArg (fun z => (α_ S₁ S₂ g).inv ≫ z)
          (mapCyl_whiskerRight (f := S₁ ≫ S₂) E g)).trans
        (mapCyl_trans_hom (f := S₁ ≫ S₂ ≫ g) (g := (S₁ ≫ S₂) ≫ g) (h := u ≫ g)
          (assocDiffeo S₁ S₂ g).symm G)).symm)
    rw [h1]
    simp [hΦ, seamCell]
  · show G ((assocDiffeo S₁ S₂ g).symm (glueL S₁ (glue S₂ g) (BordismB.outCollar S₁ q))) = _
    rw [← assocDiffeo_left S₁ S₂ g, CollarDiffeo.symm_apply_apply]
    exact (glueDiffeo_glueL E (CollarDiffeo.refl g) _).trans (congrArg (glueL u g) (hF q))

/-! ### Segments in a row -/

variable {I : BuildInput}

/-- **Loops of a seam in a segment placed in a row** are loops of a seam. -/
theorem isSeamFamily_joinCell {F : EuclideanHalfSpace 1 × Y.as.carrier →
      (glue I.mul (BordismB.reverse I.mul)).carrier}
    {Φ : (𝟙 Y ⟶ 𝟙 Y) → (I.data.mul ≫ I.data.comul ⟶ I.data.mul ≫ I.data.comul)}
    (h : IsSeamFamily (u := I.data.mul ≫ I.data.comul) F Φ) :
    ∀ g i (hi : i ≤ g), IsSeamFamily (u := tower I.data (g + 2))
      (towerPair I.data (g + 2) i (by omega) ∘ jointPiece ∘ F) fun x =>
        joinCell I.data (Φ x) g i
  | g, 0, _ => by
    have hjoint := (((h.after I.data.mul).carry
      (assocDiffeo I.data.mul I.data.comul I.data.mul)).before I.data.comul).carry
        (assocDiffeo I.data.comul I.data.mul (torus I.data)).symm
    have h1 := (hjoint.after (tower I.data g)).carry
      (assocDiffeo (torus I.data) (torus I.data) (tower I.data g))
    exact (congrArg (IsSeamFamily _) (funext fun x => joinCell_start (B := (BordismBicat 1).carrier)
      I.data.comul I.data.mul (tower I.data g) (Φ x))).mp h1
  | g + 1, i + 1, hi => (isSeamFamily_joinCell h g i (by omega)).before (torus I.data)

/-- The loop of the middle one of three circles. -/
abbrev middleLoop (x : 𝟙 I.data.obj ⟶ 𝟙 I.data.obj) :
    𝟙 (CobBicat.of (circle.sum (circle.sum circle))) ⟶
      𝟙 (CobBicat.of (circle.sum (circle.sum circle))) :=
  ModularObjectData.factorLoop (N := BordismBicat 1) (𝟙 (𝟙 I.data.obj))
    (ModularObjectData.factorLoop (N := BordismBicat 1) x (𝟙 (𝟙 I.data.obj)))

/-- **The segments of a row with a loop on the middle circle** are loops of a seam. -/
theorem exists_middleCircle_family
    {p : CollarDiffeo (glue (splitPiece I.mul) (mergePiece I.mul))
      (glue I.mul (BordismB.reverse I.mul))}
    (hp : I.data.frobeniusatorLeft = Class.ofDiffeo p)
    (hp' : I.data.frobeniusatorLeftInv = Class.ofDiffeo p.symm) (g i : ℕ) (hi : i ≤ g) :
    ∃ (S₁ : BordismB (BordismBicat 1).monoidal.tensorUnit.unit.as
        (circle.sum (circle.sum circle)))
      (S₂ : BordismB (circle.sum (circle.sum circle))
        (BordismBicat 1).monoidal.tensorUnit.unit.as)
      (E : CollarDiffeo (glue S₁ S₂) (surfaceValue I.data (g + 2))),
      (∀ x, I.data.unit ◁ (joinCell I.data (I.data.frobeniusatorLeftInv ≫ I.data.middleCircle x ≫
          I.data.frobeniusatorLeft) g i ▷ I.data.counit) =
        Class.vcomp (Class.ofDiffeo E.symm) (Class.vcomp
          (seamCell (B := CobBicat 1) (a := (BordismBicat 1).monoidal.tensorUnit.unit)
            (b := CobBicat.of (circle.sum (circle.sum circle)))
            (c := (BordismBicat 1).monoidal.tensorUnit.unit) S₁ (middleLoop x) S₂)
          (Class.ofDiffeo E))) ∧
      ∀ (h : EuclideanHalfSpace 1) (z : Circle),
        E (glueL S₁ S₂ (S₁.outCollar (h, middleOfThree z))) =
        surfacePair I.data (g + 2) i (by omega) (jointPiece (p (glueL (splitPiece I.mul)
          (mergePiece I.mul) ((splitPiece I.mul).outCollar (h, middleOfThree z))))) := by
  let f := (BordismBicat 1).monoidal.tensorHom (𝟙 I.data.obj) I.data.comul
  let m := (BordismBicat 1).monoidal.assocInvApp I.data.obj I.data.obj I.data.obj ≫
    (BordismBicat 1).monoidal.tensorHom I.data.mul (𝟙 I.data.obj)
  have h := (((isSeamFamily_joinCell ((isSeamFamily_seamCell f m).carry p) g i hi).after
    I.data.counit).before I.data.unit)
  obtain ⟨S₁, S₂, E, hΦ, hF⟩ := h
  refine ⟨S₁, S₂, E, fun x => ?_, fun h z => hF (h, middleOfThree z)⟩
  refine Eq.trans ?_ (hΦ (middleLoop x))
  refine congrArg (fun y => I.data.unit ◁ (joinCell I.data y g i ▷ I.data.counit)) ?_
  refine congrArg₂ Class.vcomp hp' (congrArg₂ Class.vcomp ?_ hp)
  exact (middleCircle_eq I.data x).trans (whiskerLeft_inLoop f (middleLoop x) m)

/-! ### The join -/

section Classes

variable {M N M' N' : ClosedOrientedManifold 1} {S T U : BordismB M N} {S' T' : BordismB M' N'}

/-- A class carried along an isomorphism, beside an identity. -/
theorem sum_id_vcomp_ofDiffeo (R : BordismB M' N') (p : CollarDiffeo S T) (w : Class T T)
    (q : CollarDiffeo T U) :
    Class.sum (Class.id R) (Class.vcomp (Class.ofDiffeo p) (Class.vcomp w (Class.ofDiffeo q))) =
      Class.vcomp (Class.ofDiffeo ((CollarDiffeo.refl R).sum p))
        (Class.vcomp (Class.sum (Class.id R) w)
          (Class.ofDiffeo ((CollarDiffeo.refl R).sum q))) := by
  rw [← Class.sum_ofDiffeo, ← Class.sum_ofDiffeo, Class.ofDiffeo_refl, ← Class.sum_vcomp,
    ← Class.sum_vcomp, Class.id_vcomp, Class.id_vcomp]

/-- Classes carried along two isomorphisms in turn. -/
theorem vcomp_ofDiffeo_carry {R : BordismB M N} (p : CollarDiffeo S T) (p' : CollarDiffeo T U)
    (w : Class U U) (q : CollarDiffeo U R) (q' : CollarDiffeo R S) :
    Class.vcomp (Class.ofDiffeo p) (Class.vcomp (Class.vcomp (Class.ofDiffeo p')
      (Class.vcomp w (Class.ofDiffeo q))) (Class.ofDiffeo q')) =
      Class.vcomp (Class.ofDiffeo (p.trans p'))
        (Class.vcomp w (Class.ofDiffeo (q.trans q'))) := by
  rw [Class.vcomp_assoc, Class.vcomp_assoc, Class.vcomp_ofDiffeo, ← Class.vcomp_assoc,
    Class.vcomp_ofDiffeo]

/-- A class followed by a carried class, in the coordinates carried to. -/
theorem vcomp_ofDiffeo_vcomp_carry (a : Class S T) (b : Class T T) (p : CollarDiffeo T U) :
    Class.vcomp (Class.vcomp a (Class.ofDiffeo p))
      (Class.vcomp (Class.ofDiffeo p.symm) (Class.vcomp b (Class.ofDiffeo p))) =
      Class.vcomp (Class.vcomp a b) (Class.ofDiffeo p) := by
  rw [Class.vcomp_assoc a (Class.ofDiffeo p), ← Class.vcomp_assoc (Class.ofDiffeo p),
    Class.vcomp_ofDiffeo_symm, Class.id_vcomp, ← Class.vcomp_assoc]

/-- The reverse of a carried class followed by it. -/
theorem classTimeReverse_carry_vcomp (a : Class S T) (p : CollarDiffeo T U) :
    Class.vcomp (classTimeReverse (Class.vcomp a (Class.ofDiffeo p)))
      (Class.vcomp a (Class.ofDiffeo p)) =
      Class.vcomp (Class.ofDiffeo p.symm)
        (Class.vcomp (Class.vcomp (classTimeReverse a) a) (Class.ofDiffeo p)) := by
  rw [classTimeReverse_vcomp, classTimeReverse_ofDiffeo, Class.vcomp_assoc, Class.vcomp_assoc]

/-- Two classes in the middle of three, composed. -/
theorem sum_id_sum_id_vcomp {R R₁ R' : BordismB circle circle} (a : Class R R₁)
    (b : Class R₁ R') :
    Class.vcomp (Class.sum (Class.id (BordismB.cylinder circle))
      (Class.sum a (Class.id (BordismB.cylinder circle))))
      (Class.sum (Class.id (BordismB.cylinder circle))
        (Class.sum b (Class.id (BordismB.cylinder circle)))) =
      Class.sum (Class.id (BordismB.cylinder circle))
        (Class.sum (Class.vcomp a b) (Class.id (BordismB.cylinder circle))) := by
  rw [← Class.sum_vcomp, ← Class.sum_vcomp, Class.id_vcomp]

/-- The reverse of a class in the middle of three. -/
theorem classTimeReverse_sum_id_sum_id {R R' : BordismB circle circle} (a : Class R R') :
    classTimeReverse (Class.sum (Class.id (BordismB.cylinder circle))
      (Class.sum a (Class.id (BordismB.cylinder circle)))) =
      Class.sum (Class.id (BordismB.cylinder circle))
        (Class.sum (classTimeReverse a) (Class.id (BordismB.cylinder circle))) := by
  rw [classTimeReverse_sum, classTimeReverse_sum, classTimeReverse_id]

end Classes

/-- The loop of the middle circle, as a class. -/
theorem middleLoop_eq (x : 𝟙 I.data.obj ⟶ 𝟙 I.data.obj) :
    middleLoop x = Class.vcomp (Class.ofDiffeo threeCylindersDiffeo.symm)
      (Class.vcomp (Class.sum (Class.id (BordismB.cylinder circle))
        (Class.sum x (Class.id (BordismB.cylinder circle))))
          (Class.ofDiffeo threeCylindersDiffeo)) := by
  let C₀ := cylinderSumIso circle circle
  let C₁ := cylinderSumIso circle (circle.sum circle)
  let w := Class.sum x (Class.id (BordismB.cylinder circle))
  have h0 : ModularObjectData.factorLoop (N := BordismBicat 1) x (𝟙 (𝟙 I.data.obj)) =
      Class.vcomp (Class.ofDiffeo C₀.symm) (Class.vcomp w (Class.ofDiffeo C₀)) :=
    congrArg (fun i => Iso.inv i ≫ tensorMap₂ (BordismBicat 1).monoidal.tensor x
      (𝟙 (𝟙 I.data.obj)) ≫ Iso.hom i) (tensorIdIso_eq I.data.obj I.data.obj)
  have h1 : middleLoop x = Class.vcomp (Class.ofDiffeo C₁.symm)
      (Class.vcomp (Class.sum (Class.id (BordismB.cylinder circle))
        (Class.vcomp (Class.ofDiffeo C₀.symm) (Class.vcomp w (Class.ofDiffeo C₀))))
          (Class.ofDiffeo C₁)) :=
    (congrArg (fun i => Iso.inv i ≫ tensorMap₂ (BordismBicat 1).monoidal.tensor
      (𝟙 (𝟙 I.data.obj)) (ModularObjectData.factorLoop (N := BordismBicat 1) x
        (𝟙 (𝟙 I.data.obj))) ≫ Iso.hom i)
      (tensorIdIso_eq I.data.obj (CobBicat.of (circle.sum circle)))).trans
      (congrArg (fun z => Class.vcomp (Class.ofDiffeo C₁.symm) (Class.vcomp
        (Class.sum (Class.id (BordismB.cylinder circle)) z) (Class.ofDiffeo C₁))) h0)
  refine (h1.trans (congrArg (fun z => Class.vcomp (Class.ofDiffeo C₁.symm)
    (Class.vcomp z (Class.ofDiffeo C₁)))
      (sum_id_vcomp_ofDiffeo (BordismB.cylinder circle) C₀.symm w C₀))).trans ?_
  refine (vcomp_ofDiffeo_carry _ _ _ _ _).trans (congrArg (fun e => Class.vcomp (Class.ofDiffeo e)
    (Class.vcomp (Class.sum (Class.id (BordismB.cylinder circle)) w)
      (Class.ofDiffeo threeCylindersDiffeo))) (CollarDiffeo.ext fun q => ?_))
  refine threeCylindersDiffeo.toDiffeomorph.injective
    (Eq.trans ?_ (threeCylindersDiffeo.apply_symm_apply q).symm)
  have hz : ∀ z, (CollarDiffeo.refl (BordismB.cylinder circle)).sum C₀
      ((CollarDiffeo.refl (BordismB.cylinder circle)).sum C₀.symm z) = z := by
    rintro (z | z)
    · rfl
    · exact congrArg Sum.inr (C₀.apply_symm_apply z)
  exact (congrArg C₁ (hz (C₁.symm q))).trans (C₁.apply_symm_apply q)

/-- The counit of the disc between two identities, into the identity of three circles. -/
abbrev middleJoin (I : BuildInput) :=
  Class.vcomp (Class.sum (Class.id (BordismB.cylinder circle))
    (Class.sum I.mu (Class.id (BordismB.cylinder circle)))) (Class.ofDiffeo threeCylindersDiffeo)

/-- It absorbs a loop which the counit absorbs. -/
theorem middleJoin_comp {x : 𝟙 I.data.obj ⟶ 𝟙 I.data.obj} (h : I.data.mu ≫ x = I.data.mu) :
    Class.vcomp (middleJoin I) (middleLoop x) = middleJoin I :=
  (congrArg (Class.vcomp (middleJoin I)) (middleLoop_eq x)).trans
    ((vcomp_ofDiffeo_vcomp_carry _ _ _).trans
      (congrArg (fun z => Class.vcomp z (Class.ofDiffeo threeCylindersDiffeo))
        ((sum_id_sum_id_vcomp I.mu x).trans (congrArg (fun z => Class.sum
          (Class.id (BordismB.cylinder circle))
          (Class.sum z (Class.id (BordismB.cylinder circle)))) h))))

/-- Its reverse followed by it is the loop of the cut circle. -/
theorem classTimeReverse_middleJoin_comp :
    Class.vcomp (classTimeReverse (middleJoin I)) (middleJoin I) =
      middleLoop (I.data.muDagger ≫ I.data.mu) :=
  (classTimeReverse_carry_vcomp _ _).trans
    ((congrArg (fun z => Class.vcomp (Class.ofDiffeo threeCylindersDiffeo.symm)
      (Class.vcomp z (Class.ofDiffeo threeCylindersDiffeo)))
        ((congrArg (fun z => Class.vcomp z _) (classTimeReverse_sum_id_sum_id I.mu)).trans
          (sum_id_sum_id_vcomp _ _))).trans
      (middleLoop_eq (I.data.muDagger ≫ I.data.mu)).symm)

/-- **The join cut along the middle circle of a segment in a closed row**: a class whose reverse
followed by it is the segment cut open and joined again, which absorbs the twist of the joining
tube and whose bordisms are handles of index one with that circle for belt. -/
theorem exists_joinCut (hI : I.IsCircleInput) (hD : I.data.IsRibbon)
    {p : CollarDiffeo (glue (splitPiece I.mul) (mergePiece I.mul))
      (glue I.mul (BordismB.reverse I.mul))}
    (hp : I.data.frobeniusatorLeft = Class.ofDiffeo p) (g i : ℕ) (hi : i ≤ g) :
    ∃ (K : BordismB (BordismBicat 1).monoidal.tensorUnit.unit.as
        (BordismBicat 1).monoidal.tensorUnit.unit.as)
      (k : Class K (surfaceValue I.data (g + 2))),
      Class.vcomp (classTimeReverse k) k =
        I.data.unit ◁ (joinCell I.data (I.data.frobeniusatorLeftInv ≫
          I.data.middleCircle (I.data.muDagger ≫ I.data.mu) ≫ I.data.frobeniusatorLeft) g i ▷
            I.data.counit) ∧
      Class.vcomp k (surfaceHom I.data (g + 2)
        (joinAt I.data (g + 2) (i + 1) (joinTube I.data hD))).hom = k ∧
      ∀ W : BordismB (Generation.toSurface K) (Generation.toSurface (surfaceValue I.data (g + 2))),
        Generation.toClass (Hom.mk W) = k → ∃ c, Handle.HasBelt W c ∧
          Surface.IsotopicWithCompactSupport c
            (Generation.surfaceEquiv (surfaceValue I.data (g + 2)) ''
              ((surfacePair I.data (g + 2) i (by omega) ∘ jointPiece) ''
                (p '' middleSeam I.mul (collarWidth / 2)))) := by
  obtain ⟨S₁, S₂, E, hΦ, hF⟩ :=
    exists_middleCircle_family hp (frobeniusatorLeftInv_eq_ofDiffeo hI hp) g i hi
  let o : CobBicat 1 := (BordismBicat 1).monoidal.tensorUnit.unit
  let f : o ⟶ CobBicat.of (circle.sum (circle.sum circle)) := S₁
  let m : CobBicat.of (circle.sum (circle.sum circle)) ⟶ o := S₂
  let k₃ := Class.vcomp
    (Class.hglue (Class.hglue (Class.id S₁) (middleJoin I)) (Class.id S₂))
    (Class.ofDiffeo (glueDiffeo (rightUnitDiffeo S₁ 1 one_pos) (CollarDiffeo.refl S₂)))
  have hk : k₃ = (f ◁ middleJoin I) ▷ m ≫ (ρ_ f).hom ▷ m :=
    congrArg (Class.vcomp _) ((congrArg (Class.hglue _) (Class.ofDiffeo_refl _).symm).trans
      (Class.hglue_ofDiffeo _ _)).symm
  refine ⟨_, Class.vcomp k₃ (Class.ofDiffeo E), ?_, ?_, fun W hW => ?_⟩
  · have hrev : classTimeReverse k₃ =
        (ρ_ f).inv ▷ m ≫ (f ◁ classTimeReverse (middleJoin I)) ▷ m :=
      (congrArg classTimeReverse hk).trans ((cellReverse_comp (X := o) (Y := o) _ _).trans
        (congrArg₂ (· ≫ ·)
          ((cellReverse_whiskerRight _ _).trans (congrArg (· ▷ m) (cellReverse_mapCyl _)))
          ((cellReverse_whiskerRight _ _).trans
            (congrArg (· ▷ m) (cellReverse_whiskerLeft _ _)))))
    have h : Class.vcomp (classTimeReverse k₃) k₃ =
        seamCell f (middleLoop (I.data.muDagger ≫ I.data.mu)) m := by
      refine (congrArg₂ Class.vcomp hrev hk).trans (Eq.trans ?_
        (congrArg (fun z => seamCell f z m) classTimeReverse_middleJoin_comp))
      show ((ρ_ f).inv ▷ m ≫ (f ◁ classTimeReverse (middleJoin I)) ▷ m) ≫
        (f ◁ middleJoin I) ▷ m ≫ (ρ_ f).hom ▷ m =
          seamCell f (classTimeReverse (middleJoin I) ≫ middleJoin I) m
      simp only [seamCell, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    exact (classTimeReverse_carry_vcomp k₃ E).trans ((congrArg (fun z => Class.vcomp
      (Class.ofDiffeo E.symm) (Class.vcomp z (Class.ofDiffeo E))) h).trans (hΦ _).symm)
  · have hs : (surfaceHom I.data (g + 2)
        (joinAt I.data (g + 2) (i + 1) (joinTube I.data hD))).hom =
        I.data.unit ◁ (joinCell I.data (I.data.frobeniusatorLeftInv ≫
          I.data.middleCircle I.data.twist.hom ≫ I.data.frobeniusatorLeft) g i ▷
            I.data.counit) :=
      (congrArg (fun z => I.data.unit ◁ (z ▷ I.data.counit))
        (joinCell_hom I.data (segmentTwist I.data hD) hi)).symm
    have h : Class.vcomp k₃ (seamCell f (middleLoop I.data.twist.hom) m) = k₃ :=
      (congrArg (fun z => Class.vcomp z _) hk).trans
        ((whisker_comp_seamCell (B := CobBicat 1) (f := f) (g := m)
          (k := (middleJoin I : _ ⟶ 𝟙 (CobBicat.of (circle.sum (circle.sum circle)))))
          (x := middleLoop I.data.twist.hom) (middleJoin_comp hI.mu_comp_twist)).trans hk.symm)
    exact (congrArg (Class.vcomp _) (hs.trans (hΦ _))).trans
      ((vcomp_ofDiffeo_vcomp_carry k₃ _ E).trans
        (congrArg (fun z => Class.vcomp z (Class.ofDiffeo E)) h))
  · obtain ⟨c, hc, hci⟩ := exists_hasBelt_seamMu hI S₁ S₂ E hW
    refine ⟨c, hc, (congrArg (Surface.IsotopicWithCompactSupport c ·) ?_).mp
      (hci (collarWidth / 2) (div_nonneg collarWidth_mem.1.le zero_le_two))⟩
    refine congrArg (_ '' ·) ((congrArg range (funext fun z => hF _ z)).trans ?_)
    exact (range_comp (surfacePair I.data (g + 2) i (by omega) ∘ jointPiece) _).trans
      (congrArg _ (range_comp p _))

end BordismPresentation.Action
