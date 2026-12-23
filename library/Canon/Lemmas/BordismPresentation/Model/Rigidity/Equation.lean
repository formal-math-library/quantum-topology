/-
The Frobeniusators as mates of rebracketed associators.
-/
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Model.Rigidity.MateSeams
import Canon.Lemmas.BordismPresentation.Model.StructureDiffeos

/-!
# The Frobeniusators as mates

The left Frobeniusator is, up to the unitors at the two ends, the mate of the isomorphism
`(a⁻¹ ≫ (m ⊗ 1)) ≫ m ≅ (1 ⊗ m) ≫ m` under `η` and `1 ⊗ ε`, and the right one that of
`(a ≫ (1 ⊗ m)) ≫ m ≅ (m ⊗ 1) ≫ m` under `η` and `ε ⊗ 1`.  In the bordism bicategory the
isomorphism of a mate is a mapping cylinder with simple values on the four pieces, and a
Frobeniusator is a mapping cylinder as soon as its mate is one.

## Main definitions

* `BordismPresentation.Rigidity.middleIso R c h`: the middle isomorphism of the mate of `c`.
* `BordismPresentation.Rigidity.middleDiffeo R c h`: the same for an isomorphism of bordisms.
* `BordismPresentation.Rigidity.leftAssocIso D`, `rightAssocIso D`: the isomorphisms of which
  the Frobeniusators are mates.
* `BordismPresentation.Rigidity.leftMate D`, `rightMate D`: the mates.

## Main results

* `frobeniusatorLeft_eq_mate`, `frobeniusatorRight_eq_mate`.
* `middleDiffeo_outer_left`, `middleDiffeo_outer_right`, `middleDiffeo_middleIncl`: the values.
* `leftMate_eq`, `rightMate_eq`: the classes of which the shape is the model of a mate.
* `exists_ofDiffeo_frobeniusatorLeft`, `exists_ofDiffeo_frobeniusatorRight`.
-/

universe w v u₁

open scoped ContDiff
open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Rigidity

section Middle

variable {B : Type u₁} [Bicategory.{w, v} B] {a b c d e : B}

/-- The middle isomorphism of a mate: `k` inserted between a left and a right 1-morphism. -/
def middleIso (R : a ⟶ b) {f' f : b ⟶ c} {g : c ⟶ d} (k : f' ≫ g ≅ f ≫ g) (h : d ⟶ e) :
    (R ≫ f') ≫ g ≫ h ≅ (R ≫ f) ≫ g ≫ h :=
  α_ _ _ _ ≪≫
    whiskerLeftIso R ((α_ _ _ _).symm ≪≫ whiskerRightIso k h ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm

end Middle

section Data

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The isomorphism of which the left Frobeniusator is the mate: `α` and the cancellation of
`a⁻¹ ≫ a`. -/
def leftAssocIso :
    (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫ D.mul ≅
      N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ D.assoc ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (N.monoidal.assocCounitIso D.obj D.obj D.obj) _ ≪≫ λ_ _

/-- The isomorphism of which the right Frobeniusator is the mate: `α⁻¹`. -/
def rightAssocIso :
    (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫ D.mul ≅
      N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul :=
  α_ _ _ _ ≪≫ D.assoc.symm

/-- The mate of `leftAssocIso` under `η` and `1 ⊗ ε`. -/
def leftMate :
    (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj ≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫ 𝟙 (N.monoidal.tensorObj D.obj D.obj) ⟶
      𝟙 (N.monoidal.tensorObj D.obj D.obj) ≫ D.mul ≫ D.comul :=
  (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj ≫
      N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁ D.eta ≫
    (middleIso _ (leftAssocIso D) D.comul).hom ≫
    N.monoidal.leftTensorCounit D.obj D.epsilon ▷ (D.mul ≫ D.comul)

/-- The mate of `rightAssocIso` under `η` and `ε ⊗ 1`. -/
def rightMate :
    (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ N.monoidal.assocApp D.obj D.obj D.obj ≫
        N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫ 𝟙 (N.monoidal.tensorObj D.obj D.obj) ⟶
      𝟙 (N.monoidal.tensorObj D.obj D.obj) ≫ D.mul ≫ D.comul :=
  (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ N.monoidal.assocApp D.obj D.obj D.obj ≫
      N.monoidal.tensorHom (𝟙 D.obj) D.mul) ◁ D.eta ≫
    (middleIso _ (rightAssocIso D) D.comul).hom ≫
    N.monoidal.rightTensorCounit D.epsilon D.obj ▷ (D.mul ≫ D.comul)

/-- The left Frobeniusator is the mate between two unitors. -/
theorem frobeniusatorLeft_eq_mate :
    D.frobeniusatorLeft = (ρ_ _).inv ≫ leftMate D ≫ (λ_ _).hom := by
  simp only [ModularObjectData.frobeniusatorLeft, leftMate, leftAssocIso, middleIso,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalComp]
  bicategory

/-- The right Frobeniusator is the mate between two unitors. -/
theorem frobeniusatorRight_eq_mate :
    D.frobeniusatorRight = (ρ_ _).inv ≫ rightMate D ≫ (λ_ _).hom := by
  simp only [ModularObjectData.frobeniusatorRight, rightMate, rightAssocIso, middleIso,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalComp]
  bicategory

end Data

/-! ### In the bordism bicategory -/

section Bordism

variable {m : ℕ} {a b c d e : CobBicat m}

/-- The middle isomorphism of the mate of an isomorphism of bordisms. -/
def middleDiffeo (R : a ⟶ b) {f' f : b ⟶ c} {g : c ⟶ d}
    (k : CollarDiffeo (glue f' g) (glue f g)) (h : d ⟶ e) :
    CollarDiffeo (glue (glue R f') (glue g h)) (glue (glue R f) (glue g h)) :=
  (assocDiffeo R f' (glue g h)).trans
    ((glueDiffeo (CollarDiffeo.refl R) ((assocDiffeo f' g h).symm.trans
      ((glueDiffeo k (CollarDiffeo.refl h)).trans (assocDiffeo f g h)))).trans
      (assocDiffeo R f (glue g h)).symm)

/-- The middle isomorphism of the mate of a mapping cylinder is one. -/
theorem middleIso_mapCyl (R : a ⟶ b) {f' f : b ⟶ c} {g : c ⟶ d}
    (k : CollarDiffeo (glue f' g) (glue f g)) (h : d ⟶ e) :
    middleIso R (mapCyl (X := b) (Y := d) k) h =
      mapCyl (X := a) (Y := e) (middleDiffeo R k h) := by
  refine Iso.ext ?_
  simp only [middleIso, middleDiffeo, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  rw [mapCyl_whiskerRight]
  change Class.vcomp (Class.ofDiffeo (assocDiffeo R f' (glue g h))) (Class.vcomp
    (Class.hglue (Class.id R) (Class.vcomp (Class.ofDiffeo (assocDiffeo f' g h).symm)
      (Class.vcomp (Class.ofDiffeo (glueDiffeo k (CollarDiffeo.refl h)))
        (Class.ofDiffeo (assocDiffeo f g h)))))
    (Class.ofDiffeo (assocDiffeo R f (glue g h)).symm)) = Class.ofDiffeo _
  rw [Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo, ← Class.ofDiffeo_refl, Class.hglue_ofDiffeo,
    Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]

section Values

variable (R : a ⟶ b) {f' f : b ⟶ a} {g : a ⟶ d} (k : CollarDiffeo (glue f' g) (glue f g))
  (h : d ⟶ a)

/-- The first piece stays. -/
theorem middleDiffeo_outer_left (x : BordismB.carrier R) :
    middleDiffeo R k h (glueL (glue R f') (glue g h) (glueL R f' x)) =
      glueL (glue R f) (glue g h) (glueL R f x) := by
  simp only [middleDiffeo, CollarDiffeo.trans_apply, assocDiffeo_left, glueDiffeo_glueL,
    CollarDiffeo.refl_apply]
  exact (congrArg _ (assocDiffeo_left R f (glue g h) x).symm).trans
    ((assocDiffeo R f (glue g h)).symm_apply_apply _)

/-- The last piece stays. -/
theorem middleDiffeo_outer_right (y : BordismB.carrier h) :
    middleDiffeo R k h (glueR (glue R f') (glue g h) (glueR g h y)) =
      glueR (glue R f) (glue g h) (glueR g h y) := by
  simp only [middleDiffeo, CollarDiffeo.trans_apply, assocDiffeo_right, glueDiffeo_glueR]
  rw [← assocDiffeo_right f' g h y, CollarDiffeo.symm_apply_apply, glueDiffeo_glueR,
    CollarDiffeo.refl_apply, assocDiffeo_right, ← assocDiffeo_right R f (glue g h) (glueR g h y),
    CollarDiffeo.symm_apply_apply]

/-- The associators carry the two middle pieces, as one gluing, to their place among the four. -/
theorem assocDiffeo_middleIncl (z : BordismB.carrier (glue f g)) :
    (assocDiffeo R f (glue g h)).symm
        (glueR R (glue f (glue g h)) (assocDiffeo f g h (glueL (glue f g) h z))) =
      middleIncl R f g h z := by
  rcases glue_cases f g z with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · rw [middleIncl_glueL, assocDiffeo_left, ← assocDiffeo_middle R f (glue g h) p,
      CollarDiffeo.symm_apply_apply]
  · rw [middleIncl_glueR, assocDiffeo_middle, ← assocDiffeo_right R f (glue g h) (glueL g h q),
      CollarDiffeo.symm_apply_apply]

/-- The two middle pieces move by `k`. -/
theorem middleDiffeo_middleIncl (z : BordismB.carrier (glue f' g)) :
    middleDiffeo R k h (middleIncl R f' g h z) = middleIncl R f g h (k z) := by
  have e := (assocDiffeo_middleIncl (f := f') R (g := g) h z).symm
  rw [e, middleDiffeo]
  simp only [CollarDiffeo.trans_apply, CollarDiffeo.apply_symm_apply, glueDiffeo_glueR,
    CollarDiffeo.symm_apply_apply, glueDiffeo_glueL]
  exact assocDiffeo_middleIncl R h (k z)

end Values

variable (D : ModularObjectData (BordismBicat m))

/-- The left mate as the class whose shape is the model of a mate. -/
theorem leftMate_eq {k} (hk : leftAssocIso D = mapCyl k) :
    leftMate D = Class.vcomp (Class.hglue (Class.id _) D.eta)
      (Class.vcomp (Class.ofDiffeo (middleDiffeo _ k D.comul))
        (Class.hglue ((BordismBicat m).monoidal.leftTensorCounit D.obj D.epsilon)
          (Class.id _))) := by
  rw [leftMate, hk]
  erw [middleIso_mapCyl]
  rfl

/-- The right mate as the class whose shape is the model of a mate. -/
theorem rightMate_eq {k} (hk : rightAssocIso D = mapCyl k) :
    rightMate D = Class.vcomp (Class.hglue (Class.id _) D.eta)
      (Class.vcomp (Class.ofDiffeo (middleDiffeo _ k D.comul))
        (Class.hglue ((BordismBicat m).monoidal.rightTensorCounit D.epsilon D.obj)
          (Class.id _))) := by
  rw [rightMate, hk]
  erw [middleIso_mapCyl]
  rfl

/-- The left Frobeniusator is a mapping cylinder as soon as the mate is one. -/
theorem exists_ofDiffeo_frobeniusatorLeft (h : ∃ p, leftMate D = Class.ofDiffeo p) :
    ∃ p, D.frobeniusatorLeft = Class.ofDiffeo p := by
  obtain ⟨p, hp⟩ := h
  refine ⟨(rightUnitDiffeo _ 1 one_pos).symm.trans (p.trans (leftUnitDiffeo _ 1 one_pos)), ?_⟩
  rw [frobeniusatorLeft_eq_mate, hp]
  exact (congrArg (fun t => Class.vcomp _ t) (Class.vcomp_ofDiffeo _ _)).trans
    (Class.vcomp_ofDiffeo _ _)

/-- The right Frobeniusator is a mapping cylinder as soon as the mate is one. -/
theorem exists_ofDiffeo_frobeniusatorRight (h : ∃ p, rightMate D = Class.ofDiffeo p) :
    ∃ p, D.frobeniusatorRight = Class.ofDiffeo p := by
  obtain ⟨p, hp⟩ := h
  refine ⟨(rightUnitDiffeo _ 1 one_pos).symm.trans (p.trans (leftUnitDiffeo _ 1 one_pos)), ?_⟩
  rw [frobeniusatorRight_eq_mate, hp]
  exact (congrArg (fun t => Class.vcomp _ t) (Class.vcomp_ofDiffeo _ _)).trans
    (Class.vcomp_ofDiffeo _ _)

end Bordism

end BordismPresentation.Rigidity
