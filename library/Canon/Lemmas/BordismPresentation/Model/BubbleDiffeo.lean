/-
The bubble with mapping cylinders on the legs.
-/
import Canon.Bordism.BordismBicat
import Canon.Lemmas.BordismPresentation.Model.Normal

/-!
# The bubble of two mapping cylinders

For data of a modular object in the bordism bicategory the bubble with mapping cylinders of `px`
and `py` on the legs is `ε†`, followed by the mapping cylinder of one isomorphism of `Δ ≫ m`,
followed by `ε`.  The isomorphism fixes `Δ` and is `px` and `py` in the collars of the legs
of `m`.

## Main definitions

* `BordismPresentation.Model.legsDiffeo g px py`: the isomorphism of `g` which is `px` and `py`
  in the collars of its two incoming ends.

## Main results

* `BordismPresentation.Model.bubble_eq_ofDiffeo`: the bubble.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented

noncomputable section

universe w v u₁

namespace BordismPresentation.Model

variable {m : ℕ}

/-- Isomorphisms `px` and `py` of the cylinders over `M` and `M'` carried into the collars of the
incoming ends of `g`: the cylinder over `M ⊔ M'` is put before `g` and absorbed by the left
unitor. -/
def legsDiffeo {M M' N : ClosedOrientedManifold m} (g : BordismB (M.sum M') N)
    (px : CollarDiffeo (cylinder M) (cylinder M)) (py : CollarDiffeo (cylinder M') (cylinder M')) :
    CollarDiffeo g g :=
  (leftUnitDiffeo g 1 one_pos).symm.trans
    ((glueDiffeo ((cylinderSumIso M M').symm.trans ((px.sum py).trans (cylinderSumIso M M')))
      (CollarDiffeo.refl g)).trans (leftUnitDiffeo g 1 one_pos))

/-- Two isomorphisms on the legs, conjugated by `(1 ⊗ 1) ≅ 1` and the left unitor, are the mapping
cylinder of `legsDiffeo`. -/
theorem legs_eq_ofDiffeo {X X' Y : CobBicat m} (g : X.sum X' ⟶ Y)
    (px : CollarDiffeo (cylinder X.as) (cylinder X.as))
    (py : CollarDiffeo (cylinder X'.as) (cylinder X'.as)) :
    (λ_ g).inv ≫ (CobBicat.tensorMapId X X').inv ▷ g ≫
        Class.sum (Class.ofDiffeo px) (Class.ofDiffeo py) ▷ g ≫
        (CobBicat.tensorMapId X X').hom ▷ g ≫ (λ_ g).hom =
      Class.ofDiffeo (legsDiffeo (M := X.as) (M' := X'.as) (N := Y.as) g px py) := by
  let U := leftUnitDiffeo (M := (X.sum X').as) (N := Y.as) g 1 one_pos
  let E := cylinderSumIso X.as X'.as
  let r := CollarDiffeo.refl (M := (X.sum X').as) (N := Y.as) g
  have hw : ∀ {S S' : BordismB (X.sum X').as (X.sum X').as} (p : CollarDiffeo S S'),
      Class.hglue (Class.ofDiffeo p) (Class.id g) = Class.ofDiffeo (glueDiffeo p r) := fun p =>
    (congrArg (Class.hglue (Class.ofDiffeo p)) (Class.ofDiffeo_refl _).symm).trans
      (Class.hglue_ofDiffeo _ _)
  rw [Class.sum_ofDiffeo, CobBicat.tensorMapId_hom, CobBicat.tensorMapId_inv]
  change Class.vcomp (Class.ofDiffeo U.symm) (Class.vcomp
    (Class.hglue (Class.ofDiffeo E.symm) (Class.id g)) (Class.vcomp
      (Class.hglue (Class.ofDiffeo (px.sum py)) (Class.id g)) (Class.vcomp
        (Class.hglue (Class.ofDiffeo E) (Class.id g)) (Class.ofDiffeo U)))) = _
  rw [hw, hw, hw, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo,
    Class.vcomp_ofDiffeo]
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => congrArg U ?_)
  change glueDiffeo E r (glueDiffeo (px.sum py) r (glueDiffeo E.symm r (U.symm x))) =
    glueDiffeo (E.symm.trans ((px.sum py).trans E)) r (U.symm x)
  rcases glue_cases (cylinder (X.sum X').as) g (U.symm x) with ⟨w, hw'⟩ | ⟨w, hw'⟩ <;> rw [hw']
  · simp only [glueDiffeo_glueL]; rfl
  · simp only [glueDiffeo_glueR]; rfl

/-- The bubble is `ε†`, then what `x` and `y` do to `m` through its legs, whiskered by `Δ`, then
`ε`. -/
theorem bubble_eq_legs {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)
    (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) {c : D.mul ⟶ D.mul}
    (h : (λ_ D.mul).inv ≫ (N.monoidal.tensorIdIso D.obj D.obj).inv ▷ D.mul ≫
      tensorMap₂ N.monoidal.tensor x y ▷ D.mul ≫
      (N.monoidal.tensorIdIso D.obj D.obj).hom ▷ D.mul ≫ (λ_ D.mul).hom = c) :
    D.bubble x y = D.epsilonDagger ≫ D.comul ◁ c ≫ D.epsilon := by
  simp only [bubble_eq, ← h, bubbleIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Bicategory.whiskerLeft_comp, Category.assoc]

/-- **The bubble of two mapping cylinders** is `ε†`, the mapping cylinder of one isomorphism of
`Δ ≫ m`, and `ε`. -/
theorem bubble_eq_ofDiffeo (D : ModularObjectData (BordismBicat m))
    (px py : CollarDiffeo (cylinder D.obj.as) (cylinder D.obj.as)) :
    D.bubble (Class.ofDiffeo px) (Class.ofDiffeo py) =
      D.epsilonDagger ≫ Class.ofDiffeo (glueDiffeo
        (CollarDiffeo.refl (M := D.obj.as) (N := D.obj.as.sum D.obj.as) D.comul)
        (legsDiffeo (M := D.obj.as) (M' := D.obj.as) (N := D.obj.as) D.mul px py)) ≫
      D.epsilon := by
  have h := bubble_eq_legs D (Class.ofDiffeo px) (Class.ofDiffeo py)
    (c := Class.ofDiffeo (legsDiffeo (M := D.obj.as) (M' := D.obj.as) (N := D.obj.as) D.mul px py))
    (legs_eq_ofDiffeo (X := D.obj) (X' := D.obj) (Y := D.obj) D.mul px py)
  exact h.trans (congrArg (fun t => D.epsilonDagger ≫ t ≫ D.epsilon)
    (CobBicat.mapCyl_whiskerLeft (X := D.obj) (Y := CobBicat.sum D.obj D.obj) (Z := D.obj)
      D.comul (legsDiffeo (M := D.obj.as) (M' := D.obj.as) (N := D.obj.as) D.mul px py)))

end BordismPresentation.Model
