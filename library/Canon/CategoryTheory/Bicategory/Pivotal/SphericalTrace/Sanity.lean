/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Bicategory.Pivotal.SphericalTrace
import Canon.CategoryTheory.Bicategory.Semistrict.Spherical
import Canon.Lemmas.Bicategory.GradedFold
import Canon.Lemmas.Bicategory.Semistrict.TraceComparison
import Canon.Lemmas.Bicategory.SignDeloop
import Canon.Lemmas.Bicategory.SignDeloopSemistrict
import Canon.Lemmas.CategoryTheory.Bicategory.GradedLinesPivotal

/-!
# Tests for the 2-spherical traces of a pivotal 2-category

The traces are computed in three pivotal 2-categories.

* `SignDeloop.pivotal`: objects `ℤ/2`, 2-morphisms `ℤ/3`, and tensoring with the object `1` on the
  right negates a 2-morphism. There the back trace of `a` at the object `1` is `-a` and the front
  trace is `a`, so this pivotal 2-category is not spherical.
* `DRCopairingExample.pivMonZ4`: the `ℤ/4`-graded lines over `𝔽₅` with units and counits twisted
  by the character `χ(g) = 2 ^ g`. There both traces of a 2-endomorphism `a` of the 1-morphism
  `g` are `χ(-g)² a`, so this pivotal 2-category is spherical.
* `GradedFold.pivMon`: the same lines spread over four objects, the elements of `ℤ/4`, where the
  fold of the object `x` is the 1-morphism `x`. There both traces of a 2-endomorphism `a` of the
  identity 1-morphism of the object `x` are `χ(-x)² a`, which is `-a` for the object `1`: this
  pivotal 2-category is spherical and the two traces of an identity 2-morphism are not `1`.

In the first two, the right planar traces that define the two 2-spherical traces agree with the
left planar traces `tr_L[(α □ A#) ∘ i_{A#}]` and `tr_L[(A# □ α) ∘ i_A]`.

The last section compares the two traces with the traces `SemistrictMonoidal.Pivotal.backTrace`
and `SemistrictMonoidal.Pivotal.frontTrace` of the semistrict form of a pivotal 2-category: they
are equal whenever the two structures have the same ingredients, and the sign 2-category carries
both forms, `SignDeloop.pivotal` and `SignDeloop.semistrictPivotal`.
-/

namespace CategoryTheory.Bicategory.SphericalTraceSanity

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : MonoidalBicategory B}
  {hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors}
  (V : MonoidalPivotal B M hG) {A X : B} {f : A ⟶ X}

/-- The fold `i_A : I ⟶ A# □ A` of an object `A`: the coevaluation of its chosen dual pair. -/
def unfold (A : B) : M.tensorUnit.unit ⟶ M.tensorObj (V.pair A).right A :=
  (V.pair A).coev ≫ eqToHom (congrArg (M.tensorObj (V.pair A).right) (V.pair_left A))

/-- The fold `i_{A#} : I ⟶ A □ A#` of the dual of an object `A`: the coevaluation of the chosen
dual pair of `A#`, whose right object `A##` is `A`. -/
def unfoldDual (A : B) : M.tensorUnit.unit ⟶ M.tensorObj A (V.pair A).right :=
  (V.pair (V.pair A).right).coev ≫
    eqToHom (congrArg₂ M.tensorObj (V.pair_right_right A) (V.pair_left (V.pair A).right))

/-- The left planar trace `tr_L[(α □ A#) ∘ i_{A#}]` of a 2-endomorphism `α` of `f : A ⟶ X`. -/
def backTraceLeft (α : f ⟶ f) : 𝟙 M.tensorUnit.unit ⟶ 𝟙 M.tensorUnit.unit :=
  V.leftTrace (unfoldDual V A ◁ M.tensor.map₂ (f := f ×ₘ 𝟙 (V.pair A).right)
    (g := f ×ₘ 𝟙 (V.pair A).right) (α ×ₘ 𝟙 (𝟙 (V.pair A).right)))

/-- The left planar trace `tr_L[(A# □ α) ∘ i_A]` of a 2-endomorphism `α` of `f : A ⟶ X`. -/
def frontTraceLeft (α : f ⟶ f) : 𝟙 M.tensorUnit.unit ⟶ 𝟙 M.tensorUnit.unit :=
  V.leftTrace (unfold V A ◁ M.tensor.map₂ (f := 𝟙 (V.pair A).right ×ₘ f)
    (g := 𝟙 (V.pair A).right ×ₘ f) (𝟙 (𝟙 (V.pair A).right) ×ₘ α))

/-- The chosen adjoint of the fold `e_A` is the fold `i_{A#}` of the dual object. -/
theorem dual_fold (A : B) : V.dual (V.fold A) = unfoldDual V A := by
  rw [MonoidalPivotal.fold, V.dual_comp, V.dual_ev, PivotalTwist.dual_eqToHom, unfoldDual,
    Category.assoc, eqToHom_trans]

/-- The back trace of an identity 2-morphism is the right planar trace of the identity of
`e_X ∘ (f □ X#)`. -/
theorem backTrace_id (f : A ⟶ X) :
    V.backTrace (𝟙 f) = V.rightTrace (𝟙 (M.tensorHom f (𝟙 (V.pair X).right) ≫ V.fold X)) := by
  rw [MonoidalPivotal.backTrace,
    show (𝟙 f ×ₘ 𝟙 (𝟙 (V.pair X).right)) = 𝟙 (f ×ₘ 𝟙 (V.pair X).right) from rfl,
    PrelaxFunctor.map₂_id, id_whiskerRight]

/-- The front trace of an identity 2-morphism is the right planar trace of the identity of
`e_{X#} ∘ (X# □ f)`. -/
theorem frontTrace_id (f : A ⟶ X) :
    V.frontTrace (𝟙 f) =
      V.rightTrace (𝟙 (M.tensorHom (𝟙 (V.pair X).right) f ≫ V.foldDual X)) := by
  rw [MonoidalPivotal.frontTrace,
    show (𝟙 (𝟙 (V.pair X).right) ×ₘ 𝟙 f) = 𝟙 (𝟙 (V.pair X).right ×ₘ f) from rfl,
    PrelaxFunctor.map₂_id, id_whiskerRight]

end General

section Sign

open DiscDeloop SignDeloop

/-- In `SignDeloop.pivotal` the back trace of a 2-endomorphism `a` of a 1-morphism into `X` is
`X • a`: the dual of `X` acts on it. -/
theorem val_backTrace_sign {A X : Obj} {f : A ⟶ X} (α : f ⟶ f) :
    val (ZMod 3) (pivotal.backTrace α) = act (-X.pt) (val (ZMod 3) α) := by
  rw [MonoidalPivotal.backTrace]
  erw [val_rightTrace]
  rw [val_whiskerRight]
  show act (-X.pt) (val (ZMod 3) α) + 0 = _
  rw [add_zero]

/-- In `SignDeloop.pivotal` the front trace of a 2-endomorphism `a` is `a`. -/
theorem val_frontTrace_sign {A X : Obj} {f : A ⟶ X} (α : f ⟶ f) :
    val (ZMod 3) (pivotal.frontTrace α) = val (ZMod 3) α := by
  rw [MonoidalPivotal.frontTrace]
  erw [val_rightTrace]
  rw [val_whiskerRight]
  show act _ 0 + val (ZMod 3) α = _
  rw [act_zero_right, zero_add]

/-- The back trace of the 2-endomorphism `1` of the identity of the object `1` is `-1 = 2`. -/
theorem val_backTrace_sign_one :
    val (ZMod 3) (pivotal.backTrace (cell 1 : 𝟙 one ⟶ 𝟙 one)) = 2 := by
  decide

/-- The front trace of the 2-endomorphism `1` of the identity of the object `1` is `1`. -/
theorem val_frontTrace_sign_one :
    val (ZMod 3) (pivotal.frontTrace (cell 1 : 𝟙 one ⟶ 𝟙 one)) = 1 := by
  decide

/-- At the unit object `0` both traces of the 2-endomorphism `2` are `2`. -/
theorem val_trace_sign_unit :
    val (ZMod 3) (pivotal.backTrace (cell 2 : 𝟙 (⟨0⟩ : Obj) ⟶ 𝟙 (⟨0⟩ : Obj))) = 2 ∧
      val (ZMod 3) (pivotal.frontTrace (cell 2 : 𝟙 (⟨0⟩ : Obj) ⟶ 𝟙 (⟨0⟩ : Obj))) = 2 := by
  decide

/-- In `SignDeloop.pivotal` the back trace is the left planar trace `tr_L[(α □ A#) ∘ i_{A#}]`. -/
theorem backTrace_sign_eq_left {A X : Obj} {f : A ⟶ X} (α : f ⟶ f) :
    pivotal.backTrace α = backTraceLeft pivotal α := by
  apply val_injective
  rw [val_backTrace_sign, backTraceLeft]
  erw [val_leftTrace]
  rw [val_whiskerLeft]
  show _ = act (-A.pt) (val (ZMod 3) α) + 0
  rw [add_zero, congrArg DiscDeloop.pt f.eq]

/-- In `SignDeloop.pivotal` the front trace is the left planar trace `tr_L[(A# □ α) ∘ i_A]`. -/
theorem frontTrace_sign_eq_left {A X : Obj} {f : A ⟶ X} (α : f ⟶ f) :
    pivotal.frontTrace α = frontTraceLeft pivotal α := by
  apply val_injective
  rw [val_frontTrace_sign, frontTraceLeft]
  erw [val_leftTrace]
  rw [val_whiskerLeft]
  show _ = act _ 0 + val (ZMod 3) α
  rw [act_zero_right, zero_add]

/-- The left planar trace `tr_L[(α □ A#) ∘ i_{A#}]` of the 2-endomorphism `1` of the identity of
the object `1` is `2`, and `tr_L[(A# □ α) ∘ i_A]` is `1`. -/
theorem val_traceLeft_sign_one :
    val (ZMod 3) (backTraceLeft pivotal (cell 1 : 𝟙 one ⟶ 𝟙 one)) = 2 ∧
      val (ZMod 3) (frontTraceLeft pivotal (cell 1 : 𝟙 one ⟶ 𝟙 one)) = 1 := by
  decide

/-- `SignDeloop.pivotal` is not spherical: at the object `1` the front trace of `1` is `1` and
the back trace is `2`. -/
theorem not_isSpherical_sign : ¬ pivotal.IsSpherical := fun h =>
  absurd (congrArg (val (ZMod 3)) (h one (cell 1))) (by decide)

/-- In `SignDeloop.pivotal` the two traces of the identity 2-morphism of every identity
1-morphism agree, although it is not spherical. -/
theorem frontTrace_sign_id (A : Obj) :
    pivotal.frontTrace (𝟙 (𝟙 A)) = pivotal.backTrace (𝟙 (𝟙 A)) :=
  val_injective ((val_frontTrace_sign _).trans (val_backTrace_sign (𝟙 (𝟙 A))).symm)

end Sign

section GradedLines

open DRCopairingExample

/-- In `pivMonZ4` the back trace of a 2-endomorphism `a` of the 1-morphism `g` is `χ(-g)² a`. -/
theorem val_backTrace_z4 {a b : Pt} {f : a ⟶ b} (α : f ⟶ f) :
    (pivMonZ4.backTrace α).val = chi (-f) * chi (-f) * α.val := by
  rw [MonoidalPivotal.backTrace, PlanarPivotal.rightTrace, val_comp, val_comp, val_comp,
    val_eqToHom]
  show chi (-(f + 0 + (0 + 0))) * (1 * (α.val * 1 * chi (-(f + 0 + (0 + 0))))) = _
  simp only [add_zero, one_mul, mul_one]
  ring

/-- In `pivMonZ4` the front trace of a 2-endomorphism `a` of the 1-morphism `g` is `χ(-g)² a`. -/
theorem val_frontTrace_z4 {a b : Pt} {f : a ⟶ b} (α : f ⟶ f) :
    (pivMonZ4.frontTrace α).val = chi (-f) * chi (-f) * α.val := by
  rw [MonoidalPivotal.frontTrace, PlanarPivotal.rightTrace, val_comp, val_comp, val_comp,
    val_eqToHom]
  show chi (-(0 + f + (0 + 0))) * (1 * (1 * α.val * chi (-(0 + f + (0 + 0))))) = _
  simp only [add_zero, zero_add, one_mul]
  ring

/-- The 1-morphism `1` of `ℤ/4`. -/
def oneZ4 : Pt.star ⟶ Pt.star := (1 : ZMod 4)

/-- The back and the front trace of the identity 2-morphism of the 1-morphism `1` are
`χ(3)² = 4`. -/
theorem val_trace_z4_id_one :
    (pivMonZ4.backTrace (𝟙 oneZ4)).val = 4 ∧ (pivMonZ4.frontTrace (𝟙 oneZ4)).val = 4 := by
  decide

/-- The back trace of the identity 2-morphism of the identity 1-morphism of the object is `1`. -/
theorem val_backTrace_z4_id_id : (pivMonZ4.backTrace (𝟙 (𝟙 Pt.star))).val = 1 := by
  decide

/-- `pivMonZ4` is spherical. -/
theorem isSpherical_z4 : pivMonZ4.IsSpherical := fun _ α =>
  Cell2.ext ((val_frontTrace_z4 α).trans (val_backTrace_z4 α).symm)

/-- In the spherical 2-category `pivMonZ4` the front and the back trace agree on every
2-endomorphism of every 1-morphism. -/
theorem frontTrace_z4_eq_backTrace {a b : Pt} {f : a ⟶ b} (α : f ⟶ f) :
    pivMonZ4.frontTrace α = pivMonZ4.backTrace α :=
  Cell2.ext ((val_frontTrace_z4 α).trans (val_backTrace_z4 α).symm)

/-- `χ(g)² = χ(-g)²` for the character `χ(g) = 2 ^ g` of `ℤ/4` with values in `𝔽₅`. -/
theorem chi_sq : ∀ g : Cell1, chi g * chi g = chi (-g) * chi (-g) := by decide

/-- In `pivMonZ4` the back trace is the left planar trace `tr_L[(α □ A#) ∘ i_{A#}]`. -/
theorem backTrace_z4_eq_left {a b : Pt} {f : a ⟶ b} (α : f ⟶ f) :
    pivMonZ4.backTrace α = backTraceLeft pivMonZ4 α := by
  apply Cell2.ext
  rw [val_backTrace_z4, backTraceLeft, PlanarPivotal.leftTrace, val_comp, val_comp, val_comp,
    val_eqToHom]
  show _ = chi (0 + (f + 0)) * (α.val * 1 * (1 * chi (- -(0 + (f + 0)))))
  simp only [add_zero, zero_add, one_mul, mul_one, neg_neg]
  rw [← chi_sq f]
  ring

/-- In `pivMonZ4` the front trace is the left planar trace `tr_L[(A# □ α) ∘ i_A]`. -/
theorem frontTrace_z4_eq_left {a b : Pt} {f : a ⟶ b} (α : f ⟶ f) :
    pivMonZ4.frontTrace α = frontTraceLeft pivMonZ4 α := by
  apply Cell2.ext
  rw [val_frontTrace_z4, frontTraceLeft, PlanarPivotal.leftTrace, val_comp, val_comp, val_comp,
    val_eqToHom]
  show _ = chi (0 + (0 + f)) * (1 * α.val * (1 * chi (- -(0 + (0 + f)))))
  simp only [zero_add, one_mul, neg_neg]
  rw [← chi_sq f]
  ring

end GradedLines

section GradedFold

open DRCopairingExample GradedFold

/-- The 2-endomorphism of scalar `v` of the identity 1-morphism of the object `x` of
`GradedFold.pivMon`. -/
def scalar (x : ZMod 4) (v : ZMod 5) : 𝟙 (⟨x⟩ : Ob) ⟶ 𝟙 (⟨x⟩ : Ob) :=
  ⟨v, fun h => absurd rfl h⟩

/-- In `GradedFold.pivMon` the back trace of the 2-endomorphism `v` of the identity 1-morphism
of the object `x` is `χ(-x)² v`. -/
theorem val_backTrace_gradedFold : ∀ (x : Cell1) (v : ZMod 5),
    (pivMon.backTrace (scalar x v)).val = chi (-x) * chi (-x) * v := by
  decide

/-- In `GradedFold.pivMon` the front trace of the 2-endomorphism `v` of the identity 1-morphism
of the object `x` is `χ(-x)² v`. -/
theorem val_frontTrace_gradedFold : ∀ (x : Cell1) (v : ZMod 5),
    (pivMon.frontTrace (scalar x v)).val = chi (-x) * chi (-x) * v := by
  decide

/-- At the object `1` of `GradedFold.pivMon` the back and the front trace of the identity
2-morphism of the identity 1-morphism are `4 = -1`. -/
theorem val_trace_gradedFold_one :
    (pivMon.backTrace (𝟙 (𝟙 (⟨1⟩ : Ob)))).val = 4 ∧
      (pivMon.frontTrace (𝟙 (𝟙 (⟨1⟩ : Ob)))).val = 4 := by
  decide

/-- At the object `1` of `GradedFold.pivMon` the back trace of the 2-endomorphism `2` of the
identity 1-morphism is `3`. -/
theorem val_backTrace_gradedFold_one_two : (pivMon.backTrace (scalar 1 2)).val = 3 := by
  decide

/-- `GradedFold.pivMon` is spherical. -/
theorem isSpherical_gradedFold : pivMon.IsSpherical := fun A α =>
  Cell2.ext ((val_frontTrace_gradedFold A.pt α.val).trans
    (val_backTrace_gradedFold A.pt α.val).symm)

end GradedFold

section Semistrict

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : MonoidalBicategory B}
  {hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors}
  (V : MonoidalPivotal B M hG) {M' : SemistrictMonoidal B} {P' : M'.PlanarPivotal}
  (V' : SemistrictMonoidal.Pivotal P')

/-- A pivotal structure `V` on a Gray monoid `M` and a pivotal structure `V'` on a semistrict
monoidal 2-category `M'`, on the same strict 2-category, have the same ingredients: the same
chosen adjunctions, unit object, tensor product of objects, left and right tensor products by an
object on 1-morphisms and on 2-morphisms, dual objects and folds `e_A`. -/
def SameIngredients : Prop :=
  P'.toPlanarPivotal = V.toPlanarPivotal ∧ M'.tensorUnit = M.tensorUnit.unit ∧
    (∀ A X : B, M'.tensorObj A X = M.tensorObj A X) ∧
    (∀ (A : B) {X Y : B} (f : X ⟶ Y), HEq ((M'.tensorLeft A).obj f) (M.tensorHom (𝟙 A) f) ∧
      HEq ((M'.tensorRight A).obj f) (M.tensorHom f (𝟙 A))) ∧
    (∀ (A : B) {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g),
      HEq ((M'.tensorLeft A).map α)
          (M.tensor.map₂ (f := 𝟙 A ×ₘ f) (g := 𝟙 A ×ₘ g) (𝟙 (𝟙 A) ×ₘ α)) ∧
        HEq ((M'.tensorRight A).map α)
          (M.tensor.map₂ (f := f ×ₘ 𝟙 A) (g := g ×ₘ 𝟙 A) (α ×ₘ 𝟙 (𝟙 A)))) ∧
    (∀ X : B, V'.dualObj X = (V.pair X).right) ∧ ∀ X : B, HEq (V'.ev X) (V.fold X)

/-- The front trace is the front trace `SemistrictMonoidal.Pivotal.frontTrace` of the semistrict
form of a pivotal 2-category: when a pivotal structure `V'` on a semistrict monoidal 2-category
has the same ingredients as `V`, the two front traces of every 2-endomorphism are equal. -/
theorem frontTrace_heq_semistrict (h : SameIngredients V V') {A X : B} {f : A ⟶ X}
    (α : f ⟶ f) : HEq (V'.frontTrace α) (V.frontTrace α) := by
  obtain ⟨hP, hU, hO, hLo, hL, hD, hE⟩ := h
  have h₁ : HEq (V'.evDual X) (V.fold (V'.dualObj X)) :=
    (eqToHom_comp_heq _ _).trans (hE (V'.dualObj X))
  have h₂ : HEq (V.fold (V'.dualObj X)) (V.pair (V'.dualObj X)).ev := eqToHom_comp_heq _ _
  have h₃ : HEq (V.pair (V'.dualObj X)).ev (V.pair (V.pair X).right).ev := by rw [hD X]
  have he : HEq (V'.evDual X) (V.foldDual X) :=
    h₁.trans (h₂.trans (h₃.trans (eqToHom_comp_heq _ _).symm))
  rw [SemistrictMonoidal.Pivotal.frontTrace, MonoidalPivotal.frontTrace, hP]
  exact SemistrictMonoidal.rightTrace_tensorLeft_heq V.toPlanarPivotal hU hO
    (fun A _ _ f => (hLo A f).1) (fun A _ _ _ _ α => (hL A α).1) (hD X) α he

/-- The back trace is the back trace `SemistrictMonoidal.Pivotal.backTrace` of the semistrict
form of a pivotal 2-category: when a pivotal structure `V'` on a semistrict monoidal 2-category
has the same ingredients as `V`, the two back traces of every 2-endomorphism are equal. -/
theorem backTrace_heq_semistrict (h : SameIngredients V V') {A X : B} {f : A ⟶ X}
    (α : f ⟶ f) : HEq (V'.backTrace α) (V.backTrace α) := by
  obtain ⟨hP, hU, hO, hRo, hR, hD, hE⟩ := h
  rw [SemistrictMonoidal.Pivotal.backTrace, MonoidalPivotal.backTrace, hP]
  exact SemistrictMonoidal.rightTrace_tensorRight_heq V.toPlanarPivotal hU hO
    (fun A _ _ f => (hRo A f).2) (fun A _ _ _ _ α => (hR A α).2) (hD X) α (hE X)

open DiscDeloop SignDeloop

/-- The sign 2-category carries both forms of one pivotal structure: `SignDeloop.pivotal` on the
Gray monoid and `SignDeloop.semistrictPivotal` on the semistrict monoidal 2-category have the
same ingredients. -/
theorem sameIngredients_sign : SameIngredients pivotal semistrictPivotal :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨HEq.rfl, HEq.rfl⟩,
    fun _ _ _ _ _ _ => ⟨HEq.rfl, HEq.rfl⟩, fun _ => rfl, fun _ => heq_of_eq (cell_eq _ _)⟩

/-- On the sign 2-category the two forms `SignDeloop.pivotal` and `SignDeloop.semistrictPivotal`
of the pivotal structure have the same ingredients, and the front trace of every 2-endomorphism
is the same for both. -/
theorem frontTrace_sign_eq_semistrict :
    SameIngredients pivotal semistrictPivotal ∧ ∀ {A X : Obj} {f : A ⟶ X} (α : f ⟶ f),
      semistrictPivotal.frontTrace α = pivotal.frontTrace α :=
  ⟨sameIngredients_sign, fun α =>
    eq_of_heq (frontTrace_heq_semistrict pivotal semistrictPivotal sameIngredients_sign α)⟩

/-- On the sign 2-category the two forms `SignDeloop.pivotal` and `SignDeloop.semistrictPivotal`
of the pivotal structure have the same ingredients, and the back trace of every 2-endomorphism
is the same for both. -/
theorem backTrace_sign_eq_semistrict :
    SameIngredients pivotal semistrictPivotal ∧ ∀ {A X : Obj} {f : A ⟶ X} (α : f ⟶ f),
      semistrictPivotal.backTrace α = pivotal.backTrace α :=
  ⟨sameIngredients_sign, fun α =>
    eq_of_heq (backTrace_heq_semistrict pivotal semistrictPivotal sameIngredients_sign α)⟩

/-- At the object `1` of the sign 2-category the 2-endomorphism `1` of the identity 1-morphism
has the back trace `2` and the front trace `1` in both forms of the pivotal structure. -/
theorem val_trace_sign_one_semistrict :
    val (ZMod 3) (semistrictPivotal.backTrace (cell 1 : 𝟙 one ⟶ 𝟙 one)) = 2 ∧
      val (ZMod 3) (pivotal.backTrace (cell 1 : 𝟙 one ⟶ 𝟙 one)) = 2 ∧
      val (ZMod 3) (semistrictPivotal.frontTrace (cell 1 : 𝟙 one ⟶ 𝟙 one)) = 1 ∧
      val (ZMod 3) (pivotal.frontTrace (cell 1 : 𝟙 one ⟶ 𝟙 one)) = 1 := by
  decide

end Semistrict

end CategoryTheory.Bicategory.SphericalTraceSanity
