/-
Tests of the Serre automorphism: its characterisation, sign lines, the integer model, relations
and an object without a dual.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SerreAutomorphism
import Canon.Lemmas.Bicategory.IntegerModelDual
import Canon.Lemmas.Bicategory.OrderedMonoidDualPair
import Canon.Lemmas.Bicategory.RankOneAdjoint
import Canon.Lemmas.Bicategory.SerreCharacterisation
import Canon.Lemmas.Bicategory.SignLineDual
import Canon.Lemmas.Bicategory.SubsingletonRel
import Canon.Lemmas.Bicategory.SubsingletonRelCo
import Canon.Lemmas.Bicategory.TransportExists
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy

/-!
# Tests of the Serre automorphism

In every symmetric monoidal bicategory a fully dualizable object carries the data from which
its Serre automorphism is formed, and the Serre automorphisms are natural for equivalences: an
equivalence `f : X → Y` gives an invertible 2-cell `S_Y ∘ f ≅ f ∘ S_X`, whatever duality data
were chosen for `X` and for `Y`.  So two choices of duality data for one object give
isomorphic Serre automorphisms.  An endomorphism `f` of `X` is isomorphic to the Serre
automorphism exactly when `(f ⊗ X^∨) ∘ coev ≅ ev^R`, and the Serre automorphism of a fully
dualizable object is an equivalence.  The unit `1`, at which the evaluations end and their right
adjoints begin, satisfies all four equations of a monoidal unit.

Six models carry the other tests.

* The sign lines (residues modulo `4`, each with the two signs as automorphisms) under the sum,
  with identity 2-cells only, are a symmetric monoidal bicategory in two ways: with the Koszul
  symmetry and with the symmetry without signs.  Every line is fully dualizable.  With the Koszul
  symmetry the Serre automorphism of a line is the sign of its parity, for every dual pair and
  every right adjoint of its evaluation; it is its own inverse; it satisfies the condition
  `(S ⊗ X^∨) ∘ coev = ev^R` that characterises it, and the identity does not satisfy it on an
  odd line.  Without signs the
  Serre automorphism is the identity: it is formed with the braiding.
* In the symmetric monoidal bicategory of integers every 1-cell has a degree and every 2-cell is
  an integer.  There every object has duality data for every degree of the evaluation and every
  value of the unit of its adjunction, the right adjoint of the evaluation has the opposite
  degree, and the Serre automorphism has degree `0`, so that it is isomorphic to the identity
  by a 2-cell of every integer value.
* Relations between sets with at most one element: the empty set and the point have duality
  data with a right adjoint of the evaluation, and their Serre automorphisms are the identity
  relations.  No evaluation of the empty set has a left adjoint: the data ask for a right
  adjoint of the evaluation, not for a left one.
* The same relations with the inclusions reversed: the empty set has a dual, and no evaluation
  of it has a right adjoint, so a dualizable object need not carry the data.
* The 2-vector spaces of rank at most one over the field with two elements, where the zero
  vector spaces are 1-cells with both adjoints and without inverse: the Serre automorphism of
  every object is an equivalence, and for a 1-cell `φ : X → Y` with a left adjoint `l` and a
  right adjoint `r` there is an invertible 2-cell `S_X ∘ l ≅ r ∘ S_Y`.
* The number `2` under multiplication, in the bicategory of the ordered monoid of natural
  numbers, has no dual and so carries no such data.
-/

namespace CategoryTheory.Bicategory.SerreAutomorphismSanity

open CategoryTheory Bicategory SymMonBicat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-! ### Fully dualizable objects, and the choice of the duality data -/

section General

universe w v u

variable {C : SymMonBicat.{w, v, u}}

/-- The objects for which the source forms the Serre automorphism: a fully dualizable object is
the left object of a dual pair whose evaluation has a right adjoint. -/
theorem exists_adjointDualPair_of_isFullyDualizableObject {X : C}
    (h : C.monoidal.IsFullyDualizableObject X) : ∃ D : C.AdjointDualPair, D.pair.left = X := by
  obtain ⟨P, rfl, ⟨Q, hQ, hev⟩, -⟩ := h
  obtain ⟨-, r, -, ⟨adj⟩⟩ := hQ P.ev hev
  exact ⟨⟨P, r, adj⟩, rfl⟩

/-- The Serre automorphisms are natural for equivalences: for an equivalence `f : X → Y` and
any duality data of `X` and of `Y` there is an invertible 2-cell `S_Y ∘ f ≅ f ∘ S_X`. -/
theorem nonempty_comp_serre_iso {D D' : C.AdjointDualPair} {f : D.pair.left ⟶ D'.pair.left}
    (hf : Bicategory.IsEquivalence f) : Nonempty (f ≫ D'.serre ≅ D.serre ≫ f) := by
  obtain ⟨T⟩ := AdjointDualPair.nonempty_transportAlong (D := D) (D' := D') hf
  exact ⟨T.serreNaturality⟩

/-- The Serre automorphism of an object does not depend on the duality data, up to an
invertible 2-cell: two dual pairs of one object `X`, each with a right adjoint of its
evaluation, give isomorphic endomorphisms of `X`. -/
theorem nonempty_serre_iso_of_left_eq {X : C} (D D' : C.AdjointDualPair) (h : D.pair.left = X)
    (h' : D'.pair.left = X) :
    Nonempty (eqToHom h.symm ≫ D.serre ≫ eqToHom h ≅ eqToHom h'.symm ≫ D'.serre ≫ eqToHom h') := by
  obtain ⟨⟨L, R, ev, coev, α, β⟩, r, adj⟩ := D
  obtain ⟨⟨L', R', ev', coev', α', β'⟩, r', adj'⟩ := D'
  cases h
  cases h'
  obtain ⟨i⟩ := nonempty_comp_serre_iso (D := ⟨⟨_, R, ev, coev, α, β⟩, r, adj⟩)
    (D' := ⟨⟨_, R', ev', coev', α', β'⟩, r', adj'⟩) ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  simp only [eqToHom_refl]
  exact ⟨λ_ _ ≪≫ i.symm ≪≫ λ_ _ ≪≫ (ρ_ _).symm ≪≫ (λ_ _).symm⟩

/-- The Serre automorphism `S` is characterised up to an invertible 2-cell by the right adjoint
of the evaluation: an endomorphism `f` of `X` is isomorphic to `S` exactly when the coevaluation
`1 → X ⊗ X^∨` (the coevaluation of the pair followed by the braiding) followed by `f ⊗ X^∨` is
isomorphic to `ev^R`. -/
theorem nonempty_iso_serre_iff (D : C.AdjointDualPair) (f : D.pair.left ⟶ D.pair.left) :
    Nonempty (f ≅ D.serre) ↔
      Nonempty ((D.pair.coev ≫ C.symmetric.braiding.bApp D.pair.right D.pair.left) ≫
        C.monoidal.tensorHom f (𝟙 D.pair.right) ≅ D.evR) := by
  refine ⟨fun ⟨i⟩ => ?_, fun ⟨i⟩ => D.nonempty_iso_serre i⟩
  obtain ⟨j⟩ := D.nonempty_coev_comp_serre_tensor_iso
  exact ⟨whiskerLeftIso _ (C.monoidal.tensorHomIso i (Iso.refl _)) ≪≫ j⟩

/-- The Serre automorphism of a fully dualizable object is an automorphism: it is an equivalence,
whatever the duality data. -/
theorem isEquivalence_serre_of_isFullyDualizableObject (D : C.AdjointDualPair)
    (h : C.monoidal.IsFullyDualizableObject D.pair.left) : Bicategory.IsEquivalence D.serre := by
  obtain ⟨P, hP, ⟨Q, hQ, hev⟩, ⟨Q', hQ', hcoev⟩⟩ := h
  obtain ⟨-, r, -, ⟨adj⟩⟩ := hQ P.ev hev
  obtain ⟨-, c, -, ⟨hc⟩⟩ := hQ' P.coev hcoev
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := AdjointDualPair.isEquivalence_serre ⟨P, r, adj⟩ hc
  obtain ⟨⟨L, R, ev, coev, α, β⟩, s, adj'⟩ := D
  cases hP
  obtain ⟨i⟩ := nonempty_comp_serre_iso (D := ⟨P, r, adj⟩)
    (D' := ⟨⟨_, R, ev, coev, α, β⟩, s, adj'⟩) ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  have j := (λ_ _).symm ≪≫ i ≪≫ ρ_ _
  exact ⟨g, ⟨η ≪≫ whiskerRightIso j.symm g⟩, ⟨whiskerLeftIso g j ≪≫ ε⟩⟩

/-- The unit `1` of the bicategory, at which the evaluations end and their right adjoints begin,
satisfies the four equations of a monoidal unit, one for each place of `1` among four objects.
Two of them are fields of `MonoidalBicategory`; those for the first and for the last place follow
from these and the associahedron equation. -/
theorem unitPrisms_monoidal (C : SymMonBicat.{w, v, u}) :
    C.monoidal.twoUnitors.UnitPrism₁ C.monoidal.pentagonator ∧
      C.monoidal.twoUnitors.UnitPrism₂ C.monoidal.pentagonator ∧
      C.monoidal.twoUnitors.UnitPrism₃ C.monoidal.pentagonator ∧
      C.monoidal.twoUnitors.UnitPrism₄ C.monoidal.pentagonator :=
  ⟨Checks.MonoidalBicategory.unitPrism₁ C.monoidal.associahedron C.monoidal.unitPrism₂,
    C.monoidal.unitPrism₂, C.monoidal.unitPrism₃,
    Checks.MonoidalBicategory.unitPrism₄ C.monoidal.associahedron C.monoidal.unitPrism₃⟩

end General

/-! ### Sign lines -/

section SignLines

open SignLine

/-- The sign line `a` with its dual `-a`, evaluation and coevaluation of sign `s`, and the
inverse of the evaluation as its right adjoint. -/
def lineDual (a : SignLine) (s : ZMod 2) : koszulLines.AdjointDualPair where
  pair := dualPair a s
  evR := ⟨⟨show (0 : SignLine) = a + -a by ring, s⟩⟩
  adj := adjOfSgn _ _ rfl

/-- Every sign line is the left object of a dual pair whose evaluation has a right adjoint. -/
theorem exists_adjointDualPair_line (a : SignLine) :
    ∃ D : koszulLines.AdjointDualPair, D.pair.left = ⟨a⟩ :=
  ⟨lineDual a 0, rfl⟩

/-- The right adjoint of the evaluation of a dual pair of sign lines has the sign of the
evaluation: in this model it is the inverse of the evaluation. -/
theorem sgn_evR_eq_sgn_ev (D : koszulLines.AdjointDualPair) : sgn D.evR = sgn D.pair.ev :=
  (sgn_eq_of_adjunction D.adj).symm

/-- With the Koszul symmetry the Serre automorphism of a sign line is the sign of its parity,
whatever the dual pair and the right adjoint of its evaluation. -/
theorem sgn_serre_koszul (D : koszulLines.AdjointDualPair) :
    sgn D.serre = bar D.pair.left.as := by
  have h₁ : sgn D.pair.ev = sgn D.evR := sgn_eq_of_adjunction D.adj
  show (0 : ZMod 2) + ((0 + sgn D.evR) + (0 + ((bar D.pair.left.as * bar D.pair.left.as + 0) +
    (0 + ((0 + sgn D.pair.ev) + 0))))) = _
  rw [h₁]
  generalize sgn D.evR = x
  generalize D.pair.left.as = a
  revert a x; decide

/-- The Serre automorphism of the odd line `1` is the non-trivial sign. -/
theorem sgn_serre_lineDual_one (s : ZMod 2) : sgn (lineDual 1 s).serre = 1 :=
  (sgn_serre_koszul _).trans (show bar (1 : SignLine) = 1 by decide)

/-- The Serre automorphism of the odd line is not the identity, and no 2-cell joins them. -/
theorem serre_lineDual_one_ne_id (s : ZMod 2) :
    (lineDual 1 s).serre ≠ 𝟙 _ ∧ IsEmpty ((lineDual 1 s).serre ⟶ 𝟙 _) := by
  have h : sgn (lineDual 1 s).serre ≠ sgn (𝟙 (lineDual 1 s).pair.left) := by
    rw [sgn_serre_lineDual_one]
    show (1 : ZMod 2) ≠ 0
    decide
  exact ⟨fun e => h (congrArg sgn e), ⟨fun η => h (sgn_eq_of_hom₂ η)⟩⟩

/-- The Serre automorphism of an even line is the identity. -/
theorem serre_lineDual_two (s : ZMod 2) : (lineDual 2 s).serre = 𝟙 _ :=
  hom₁_ext ((sgn_serre_koszul _).trans (show bar (2 : SignLine) = 0 by decide))

/-- The Serre automorphism of a sign line is an automorphism: it is its own inverse. -/
theorem serre_comp_serre_koszul (D : koszulLines.AdjointDualPair) :
    D.serre ≫ D.serre = 𝟙 D.pair.left := by
  apply hom₁_ext
  rw [sgn_comp, sgn_serre_koszul, sgn_id]
  generalize bar D.pair.left.as = x
  revert x; decide

/-- The Serre automorphism `S` of a sign line satisfies the condition that characterises it:
the coevaluation `1 → X ⊗ X^∨` (the coevaluation of the pair followed by the braiding) followed
by `S ⊗ X^∨` is the right adjoint of the evaluation. -/
theorem coev_comp_serre_tensor_koszul (D : koszulLines.AdjointDualPair) :
    (D.pair.coev ≫ koszulSym.braiding.bApp D.pair.right D.pair.left) ≫
        sumBicat.tensorHom D.serre (𝟙 D.pair.right) = D.evR := by
  have h₁ : sgn D.pair.ev = sgn D.evR := sgn_eq_of_adjunction D.adj
  have h₂ : D.pair.left.as + D.pair.right.as = 0 := D.pair.ev.as.eq
  have h₃ : D.pair.right.as = -D.pair.left.as := eq_neg_of_add_eq_zero_right h₂
  have h₄ : sgn D.pair.ev = sgn D.pair.coev := sgn_ev_eq_sgn_coev D.pair
  apply hom₁_ext
  rw [sgn_comp, sgn_comp, sgn_tensorHom, sgn_koszul_bApp, sgn_serre_koszul, sgn_id, ← h₄, h₁, h₃]
  generalize sgn D.evR = x
  generalize D.pair.left.as = a
  revert a x; decide

/-- The identity of the odd line does not satisfy that condition: the coevaluation followed by
the braiding is not the right adjoint of the evaluation. -/
theorem coev_comp_braiding_ne_evR_one (s : ZMod 2) :
    ((lineDual 1 s).pair.coev ≫
        koszulSym.braiding.bApp (lineDual 1 s).pair.right (lineDual 1 s).pair.left) ≫
      sumBicat.tensorHom (𝟙 (lineDual 1 s).pair.left) (𝟙 (lineDual 1 s).pair.right) ≠
        (lineDual 1 s).evR := by
  intro h
  have h' := congrArg sgn h
  rw [sgn_comp, sgn_comp, sgn_tensorHom, sgn_koszul_bApp, sgn_id, sgn_id] at h'
  change s + bar (-1 : SignLine) * bar (1 : SignLine) + (0 + 0) = s at h'
  revert h'
  clear h
  revert s
  decide

/-- With the symmetry without signs the Serre automorphism of every sign line is the identity:
the Serre automorphism is formed with the braiding. -/
theorem serre_plain (D : plainLines.AdjointDualPair) : D.serre = 𝟙 D.pair.left := by
  have h₁ : sgn D.pair.ev = sgn D.evR := sgn_eq_of_adjunction D.adj
  apply hom₁_ext
  show (0 : ZMod 2) + ((0 + sgn D.evR) + (0 + ((0 + 0) + (0 + ((0 + sgn D.pair.ev) + 0))))) = 0
  rw [h₁]
  generalize sgn D.evR = x
  revert x; decide

/-- The Serre autoequivalence formed with left adjoints of the evaluation and of the coevaluation
(`MonoidalBicategory.DualPair.LeftAdjoints.serre`) has, on every sign line, the sign of the Serre
automorphism formed with a right adjoint of the evaluation. -/
theorem sgn_leftAdjoints_serre_eq_sgn_serre (D : koszulLines.AdjointDualPair)
    (A : D.pair.LeftAdjoints) : sgn (A.serre koszulSym) = sgn D.serre := by
  have h₁ : sgn A.coevL = sgn D.pair.coev := sgn_eq_of_adjunction A.coevAdj
  have h₂ : D.pair.left.as + D.pair.right.as = 0 := D.pair.ev.as.eq
  have h₃ : D.pair.right.as = -D.pair.left.as := eq_neg_of_add_eq_zero_right h₂
  rw [sgn_serre_koszul]
  show (0 : ZMod 2) + ((0 + sgn D.pair.coev) + (0 +
    (((bar D.pair.left.as * bar D.pair.right.as + sgn A.coevL) + 0) + 0))) = _
  rw [h₁, h₃]
  generalize sgn D.pair.coev = x
  generalize D.pair.left.as = a
  revert a x; decide

end SignLines

/-! ### The integer model -/

section Integers

open IntegerModel

/-- In the integer model the right adjoint of the evaluation has the opposite degree, and the
Serre automorphism has degree `0`. -/
theorem deg_serre_int (D : intSym.{0}.AdjointDualPair) :
    deg D.evR = -deg D.pair.ev ∧ deg D.serre = 0 := by
  have h : deg D.pair.ev + deg D.evR = 0 := (GCell₂.eq D.adj.unit).symm
  refine ⟨by omega, ?_⟩
  show (0 : ℤ) + ((0 + deg D.evR) + (0 + ((0 + 0) + (0 + ((0 + deg D.pair.ev) + 0))))) = 0
  omega

/-- In the integer model the Serre automorphism is isomorphic to the identity, by a 2-cell of
every integer value. -/
theorem exists_serre_iso_id_int (D : intSym.{0}.AdjointDualPair) (t : ℤ) :
    ∃ e : D.serre ≅ 𝟙 D.pair.left, val e.hom = t :=
  ⟨isoOfInt (deg_serre_int D).2 t, rfl⟩

/-- The object `a` of the integer model with the dual pair `dualPair a e α β` and the right
adjoint of the evaluation whose unit has the value `n`. -/
def intDual (a e α β n : ℤ) : intSym.{0}.AdjointDualPair where
  pair := dualPair a e α β
  evR := negCell (dualPair a e α β).ev
  adj := adjOfInt _ n

/-- The data `intDual a e α β n`: the object is `a`, its dual is `-a`, the evaluation has degree
`e`, its right adjoint has degree `-e`, and the unit of the adjunction has the value `n`. -/
theorem intDual_values (a e α β n : ℤ) :
    (intDual a e α β n).pair.left = ⟨a⟩ ∧ (intDual a e α β n).pair.right = ⟨-a⟩ ∧
      deg (intDual a e α β n).pair.ev = e ∧ deg (intDual a e α β n).evR = -e ∧
        val (intDual a e α β n).adj.unit = n :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Integers

/-! ### Relations between sets with at most one element -/

section Relations

open SubsingletonRel

attribute [local instance] rel

/-- The empty set with its dual, the empty set, and the right adjoint of its evaluation. -/
def emptyDual : relSym.AdjointDualPair :=
  ⟨emptyPair, (1 : ZMod 2), emptyAdj⟩

/-- The point with its dual, the point, and the right adjoint of its evaluation. -/
def pointDual : relSym.AdjointDualPair :=
  ⟨pointPair, (1 : ZMod 2), pointAdj⟩

/-- The data ask for a right adjoint of the evaluation: the empty set has such data, although no
evaluation of a dual pair on the empty set has a left adjoint. -/
theorem exists_adjointDualPair_empty :
    (∃ D : relSym.AdjointDualPair, D.pair.left = (0 : ZMod 2)) ∧
      ∀ D : relSym.AdjointDualPair, D.pair.left = (0 : ZMod 2) →
        ∀ L : relM.tensorUnit.unit ⟶ relM.tensorObj D.pair.left D.pair.right,
          IsEmpty (L ⊣ D.pair.ev) :=
  ⟨⟨emptyDual, rfl⟩, fun D h L => isEmpty_leftAdjoint_ev_of_left D.pair h L⟩

/-- The Serre automorphism of the point is the identity relation. -/
theorem serre_pointDual : pointDual.serre = 𝟙 pointDual.pair.left :=
  show lab pointDual.serre = (1 : ZMod 2) by decide

/-- The Serre automorphism of the empty set is isomorphic to the identity: every two relations
on the empty set agree. -/
theorem nonempty_serre_emptyDual_iso : Nonempty (emptyDual.serre ≅ 𝟙 emptyDual.pair.left) :=
  ⟨isoOf (a := (0 : ZMod 2)) (b := (0 : ZMod 2)) (f := lab emptyDual.serre) (g := (1 : ZMod 2))
    (by decide)⟩

end Relations

/-! ### Relations with reversed inclusions -/

section ReversedInclusions

open SubsingletonRelCo

/-- A dualizable object need not have the data from which the Serre automorphism is formed.
Among the relations between sets with at most one element, with a 2-cell `f ⟶ g` when `f`
contains `g`, the empty set has a dual, and it is the left object of no dual pair with a
right adjoint of the evaluation. -/
theorem not_exists_adjointDualPair_empty_relCo :
    (∃ P : relCoSym.monoidal.DualPair, P.left = (0 : ZMod 2)) ∧
      ¬ ∃ D : relCoSym.AdjointDualPair, D.pair.left = (0 : ZMod 2) :=
  ⟨⟨emptyPair, rfl⟩,
    fun ⟨D, h⟩ => (isEmpty_rightAdjoint_ev_of_left D.pair h D.evR).false D.adj⟩

end ReversedInclusions

/-! ### 2-vector spaces of rank at most one -/

section RankOne

open RankOneTwoVect

/-- The symmetric monoidal bicategory of 2-vector spaces of rank at most one over the field with
two elements: a 1-cell is a line or the zero vector space, and a 2-cell is a scalar. -/
abbrev rankOneBicat : SymMonBicat.{0, 0, 0} :=
  @SymMonBicat.mk Obj bicategory monoidal symmetric.toSyllepticMonoidalBicategory symmetric.symmetric

/-- The Serre automorphism of the 2-vector space of rank one is a line, and that of the zero
2-vector space is the zero vector space, whatever the dual pair and the right adjoint of its
evaluation. -/
theorem dim_serre_rankOne (D : rankOneBicat.AdjointDualPair) :
    D.serre.dim = D.pair.left.rank := by
  obtain ⟨⟨⟨a⟩, ⟨b⟩, ⟨e⟩, ⟨c⟩, α, β⟩, ⟨r⟩, adj⟩ := D
  have h₁ := dim_eq_of_iso α
  have h₂ := dim_eq_of_adjunction adj
  unfold AdjointDualPair.serre
  dsimp only at h₁ h₂ ⊢
  clear α β adj
  revert a b e c r
  decide +kernel

/-- Among the 2-vector spaces of rank at most one the Serre automorphism of every object is
isomorphic to the identity, whatever the duality data. -/
theorem nonempty_serre_iso_id_rankOne (D : rankOneBicat.AdjointDualPair) :
    Nonempty (D.serre ≅ 𝟙 D.pair.left) :=
  ⟨isoOfDim ((dim_serre_rankOne D).trans (dim_id _).symm)⟩

/-- The Serre automorphism is an equivalence in a model whose 1-cells need not be: among the
2-vector spaces of rank at most one the zero vector spaces are 1-cells without inverse, and
the Serre automorphism of every object is an equivalence. -/
theorem isEquivalence_serre_rankOne (D : rankOneBicat.AdjointDualPair) :
    Bicategory.IsEquivalence D.serre := by
  obtain ⟨i⟩ := nonempty_serre_iso_id_rankOne D
  exact ⟨𝟙 _, ⟨(λ_ _).symm ≪≫ whiskerRightIso i.symm _⟩, ⟨whiskerLeftIso _ i ≪≫ λ_ _⟩⟩

/-- The Serre automorphisms relate the two adjoints of a 1-cell: for a 1-cell `φ : X → Y`
between 2-vector spaces of rank at most one with a left adjoint `l` and a right adjoint `r`,
and any duality data of `X` and of `Y`, there is an invertible 2-cell `S_X ∘ l ≅ r ∘ S_Y`. -/
theorem nonempty_leftAdjoint_comp_serre_iso_rankOne (D D' : rankOneBicat.AdjointDualPair)
    (φ : D.pair.left ⟶ D'.pair.left) {l r : D'.pair.left ⟶ D.pair.left} (hl : l ⊣ φ)
    (hr : φ ⊣ r) : Nonempty (l ≫ D.serre ≅ D'.serre ≫ r) := by
  have h₁ : φ.dim = l.dim := dim_eq_of_adjunction hl
  have h₂ : r.dim = φ.dim := dim_eq_of_adjunction hr
  refine ⟨isoOfDim ?_⟩
  rw [comp_dim, comp_dim, dim_serre_rankOne, dim_serre_rankOne, ← h₁, h₂]
  show (D.pair.left.rank && D'.pair.left.rank && φ.lab && D.pair.left.rank) =
    (D'.pair.left.rank && (D.pair.left.rank && D'.pair.left.rank && φ.lab))
  cases D.pair.left.rank <;> cases D'.pair.left.rank <;> cases φ.lab <;> rfl

/-- That relation is not only about equivalences: the zero vector space from the zero 2-vector
space to the 2-vector space of rank one, both with duality data, has a left and a right adjoint
and is not an equivalence. -/
theorem exists_adjoints_not_isEquivalence_rankOne :
    ∃ (D D' : rankOneBicat.AdjointDualPair) (φ : D.pair.left ⟶ D'.pair.left)
      (l r : D'.pair.left ⟶ D.pair.left),
      Nonempty (l ⊣ φ) ∧ Nonempty (φ ⊣ r) ∧ ¬ Bicategory.IsEquivalence φ := by
  refine ⟨⟨zeroPair, transpose zeroPair.ev, adjunction zeroPair.ev⟩,
    ⟨unitPair, transpose unitPair.ev, adjunction unitPair.ev⟩, (⟨true⟩ : Arr _ _),
    transpose (⟨true⟩ : Arr _ _), transpose (⟨true⟩ : Arr _ _), ⟨?_⟩, ⟨adjunction _⟩, fun h => ?_⟩
  · exact adjunction (transpose (⟨true⟩ : (⟨false⟩ : Obj) ⟶ ⟨true⟩))
  · exact Bool.false_ne_true (rank_eq_of_mem_equivalenceClass h)

end RankOne

/-! ### An object without a dual -/

section NoDual

open OrderedMonoidDualPair

attribute [local instance] OrderedMonoidDualPair.monoidalCategory
  OrderedMonoidDualPair.symmetricCategory

/-- The symmetric monoidal bicategory of the natural numbers under multiplication, ordered by
`≤`: one 1-cell `a ⟶ b` when `a ≤ b`, identity 2-cells only. -/
abbrev natMul : SymMonBicat.{0, 0, 0} :=
  ⟨LocallyDiscrete ℕ, bicat ℕ, (OrderedMonoidDualPair.symmetric ℕ).toSyllepticMonoidalBicategory,
    (OrderedMonoidDualPair.symmetric ℕ).symmetric⟩

/-- The number `2` has no dual for the multiplication of natural numbers, so it is not the left
object of a dual pair with a right adjoint of the evaluation. -/
theorem not_exists_adjointDualPair_two : ¬ ∃ D : natMul.AdjointDualPair, D.pair.left = ⟨2⟩ := by
  rintro ⟨D, h⟩
  have h₁ := (le_of_dualPair D.pair).1
  rw [h] at h₁
  have h₂ : 2 * D.pair.right.as ≤ 1 := h₁
  have h₃ : 1 ≤ D.pair.right.as * 2 := by
    have h₄ := (le_of_dualPair D.pair).2
    rw [h] at h₄
    exact h₄
  omega

end NoDual

end CategoryTheory.Bicategory.SerreAutomorphismSanity
