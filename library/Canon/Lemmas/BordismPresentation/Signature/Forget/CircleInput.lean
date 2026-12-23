/-
The input of the circle whose cells are forwarded from a bicategory of bordisms.
-/
import Canon.Lemmas.BordismPresentation.Model.CircleInputExists
import Canon.Lemmas.BordismPresentation.Signature.Forget.CircleCells

/-!
# The forwarded input of the circle

Cells of the circle of a bicategory of bordisms are forwarded to the cells of an input of the
circle in the bordism bicategory.  So their images satisfy the laws of the built data.

## Main results

* `BordismPresentation.Model.exists_isCircleInput_of_isCircleCells`: cells of the circle are part
  of an input of the circle.
* `BordismB.MonoidalCells.IsCircleCells.exists_forward_input`: the forwarded input.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Model

/-- Cells of the circle are completed by folds and cofolds to an input of the circle. -/
theorem exists_isCircleInput_of_isCircleCells
    {mul : (BordismBicat 1).monoidal.tensorObj circleObj circleObj ⟶ circleObj}
    {unit : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circleObj}
    (α : (BordismBicat 1).monoidal.tensorHom mul (𝟙 circleObj) ≫ mul ≅
      (BordismBicat 1).monoidal.assocApp circleObj circleObj circleObj ≫
        (BordismBicat 1).monoidal.tensorHom (𝟙 circleObj) mul ≫ mul)
    (l : (BordismBicat 1).monoidal.tensorHom unit (𝟙 circleObj) ≫ mul ≅
      (BordismBicat 1).monoidal.tensorUnit.lApp circleObj)
    (r : (BordismBicat 1).monoidal.tensorHom (𝟙 circleObj) unit ≫ mul ≅
      (BordismBicat 1).monoidal.tensorUnit.rApp circleObj)
    (β : mul ≅ (BordismBicat 1).symmetric.braiding.bApp circleObj circleObj ≫ mul)
    (θ : 𝟙 circleObj ≅ 𝟙 circleObj)
    (h : ∃ ι κ, (BordismBicat.monoidalCells 1).IsCircleCells mul ι κ α.hom l.hom r.hom β.hom
      θ.hom) :
    ∃ η ε ν μ, (⟨mul, unit, α, l, r, β, θ, η, ε, ν, μ⟩ : BuildInput).IsCircleInput := by
  have hcirc : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  have hfold : ∀ {M N : ClosedOrientedManifold 1} (S : BordismB M N),
      Nonempty (M.carrier ⊕ N.carrier) → ∃ W q, Fold.IsFoldMap (BuildInput.reversePoint S) W q :=
    fun S hne => haveI := hne; Fold.exists_isFoldMap S
  obtain ⟨Wη, qη, hη⟩ := hfold mul (hcirc.map Sum.inr)
  obtain ⟨Wε, qε, hε⟩ :=
    exists_isCofoldMap_of_reverse mul (hfold (BordismB.reverse mul) (hcirc.map Sum.inl))
  obtain ⟨Wν, qν, hν⟩ := hfold unit (hcirc.map Sum.inr)
  obtain ⟨Wμ, qμ, hμ⟩ :=
    exists_isCofoldMap_of_reverse unit (hfold (BordismB.reverse unit) (hcirc.map Sum.inl))
  exact ⟨Class.mk Wη, Class.mk Wε, Class.mk Wν, Class.mk Wμ,
    ⟨h, ⟨Wη, qη, rfl, hη⟩, ⟨Wε, qε, rfl, hε⟩, ⟨Wν, qν, rfl, hν⟩, ⟨Wμ, qμ, rfl, hμ⟩⟩⟩

end BordismPresentation.Model

namespace BordismB.MonoidalCells

open BordismPresentation.Model

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold 1}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells 1 M obj hom hom₂) {A : M.carrier}
  {m : M.monoidal.tensorObj A A ⟶ A} {u : M.monoidal.tensorUnit.unit ⟶ A}
  {ι : (hom m).carrier → ℂ} {κ : (hom u).carrier → ℂ}
  {α : M.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    M.monoidal.assocApp A A A ≫ M.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : M.monoidal.tensorHom u (𝟙 A) ≫ m ≅ M.monoidal.tensorUnit.lApp A}
  {r : M.monoidal.tensorHom (𝟙 A) u ≫ m ≅ M.monoidal.tensorUnit.rApp A}
  {β : m ≅ M.symmetric.braiding.bApp A A ≫ m} {θ : 𝟙 A ≅ 𝟙 A}

/-- Cells of the circle are forwarded to the five cells of an input of the circle. -/
theorem IsCircleCells.exists_forward_input
    (h : K.IsCircleCells m ι κ α.hom l.hom r.hom β.hom θ.hom) (hx : obj A = circleObj) :
    let hm := K.obj_tensor_eq hx hx
    let hI := K.obj_unit_eq
    let i := K.idIso hx
    ∃ I : BuildInput, I.IsCircleInput ∧
      ∃ (em : K.bord hm hx m ≅ I.mul) (eu : K.bord hI hx u ≅ I.unit),
        K.Forwards (K.obj_tensor_eq hm hx) hx (K.compCmp (K.tensorCmp em i) em)
          (K.compCmp (K.assocCmp hx hx hx) (K.compCmp (K.tensorCmp i em) em)) α.hom I.assoc.hom ∧
        K.Forwards (K.obj_tensor_eq hI hx) hx (K.compCmp (K.tensorCmp eu i) em) (K.leftUnitorCmp hx)
          l.hom I.leftUnit.hom ∧
        K.Forwards (K.obj_tensor_eq hx hI) hx (K.compCmp (K.tensorCmp i eu) em)
          (K.rightUnitorCmp hx) r.hom I.rightUnit.hom ∧
        K.Forwards hm hx em (K.compCmp (K.braidCmp hx hx) em) β.hom I.braid.hom ∧
        K.Forwards hx hx i i θ.hom I.twist.hom ∧
        (∃ p : CollarDiffeo (K.bord hm hx m) I.mul, em.hom = Class.ofDiffeo p) ∧
        ∃ p : CollarDiffeo (K.bord hI hx u) I.unit, eu.hom = Class.ofDiffeo p := by
  intro hm hI i
  let cm := Iso.refl (K.bord hm hx m)
  let cu := Iso.refl (K.bord hI hx u)
  have hc := IsCircleCells.forget K hx h
  obtain ⟨η, ε, ν, μ, hin⟩ := exists_isCircleInput_of_isCircleCells
    ((K.compCmp (K.tensorCmp cm i) cm).symm ≪≫ K.forgetIso (K.obj_tensor_eq hm hx) hx α ≪≫
      K.compCmp (K.assocCmp hx hx hx) (K.compCmp (K.tensorCmp i cm) cm))
    ((K.compCmp (K.tensorCmp cu i) cm).symm ≪≫ K.forgetIso (K.obj_tensor_eq hI hx) hx l ≪≫
      K.leftUnitorCmp hx)
    ((K.compCmp (K.tensorCmp i cu) cm).symm ≪≫ K.forgetIso (K.obj_tensor_eq hx hI) hx r ≪≫
      K.rightUnitorCmp hx)
    (K.forgetIso hm hx β ≪≫ K.compCmp (K.braidCmp hx hx) cm) (i.symm ≪≫ K.forgetIso hx hx θ ≪≫ i)
    ⟨_, _, hc⟩
  refine ⟨_, hin, cm, cu, ?_, ?_, ?_, ?_, ?_, exists_ofDiffeo_refl _, exists_ofDiffeo_refl _⟩ <;>
    simp [Forwards, cm, cu]

end BordismB.MonoidalCells
