/-
Dual pairs and adjunctions in the symmetric monoidal bicategory of sign lines.
-/
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.CategoryTheory.RigCategory.SignLine
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualizableObject

/-!
# Dual pairs in the bicategory of sign lines

The sign lines `SignLine` (the residues modulo `4`, each with the two signs as automorphisms)
under the sum form a symmetric monoidal category in two ways: with the symmetry without signs
and with the Koszul symmetry, whose sign on `a ⊕ b ≅ b ⊕ a` is the product of the parities of
`a` and `b`. Seen as symmetric monoidal bicategories with identity 2-cells only, they are models
in which every object is fully dualizable, a 2-cell between two 1-cells exists exactly when
their signs agree, and the sign of a composite 1-cell is the sum of the signs that enter it. A
1-cell built from a dual pair through the braiding therefore shows, by its sign, whether and how
often the braiding of an odd line with an odd line enters it.

* `SignLine.sumBicat`, `SignLine.koszulSym`, `SignLine.plainSym`: the monoidal bicategory and
  its two symmetric structures; `SignLine.koszulLines`, `SignLine.plainLines`: the bundles.
* `SignLine.sgn`: the sign of a 1-cell; `SignLine.hom₁_ext`, `SignLine.sgn_eq_of_hom₂`: 1-cells
  with the same sign are equal, and a 2-cell joins 1-cells of the same sign.
* `SignLine.dualPair a s`: the dual pair `(a, -a)` whose evaluation and coevaluation have the
  sign `s`; `SignLine.sgn_ev_eq_sgn_coev`: in every dual pair the two signs agree.
* `SignLine.adjOfSgn`: 1-cells in opposite directions with the same sign are adjoint;
  `SignLine.sgn_eq_of_adjunction`: adjoint 1-cells have the same sign.
* `SignLine.hasAllAdjoints`, `SignLine.isFullyDualizableObject`: every 1-cell has all adjoints
  and every sign line is fully dualizable.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.SignLine

/-- The monoidal bicategory of sign lines under the sum, with identity 2-cells only. -/
abbrev sumBicat : MonoidalBicategory (LocallyDiscrete SignLine) :=
  @LocallyDiscrete.monoidalBicategory SignLine _ addMonoidal

/-- The Koszul symmetric structure on the bicategory of sign lines under the sum. -/
abbrev koszulSym : SymmetricMonoidalBicategory sumBicat.toTensorAssociator sumBicat.pentagonator
    sumBicat.associahedron sumBicat.tensorUnit sumBicat.twoUnitors :=
  @LocallyDiscrete.symmetricMonoidalBicategory SignLine _ addMonoidal addSymmKoszul

/-- The symmetric structure without signs on the bicategory of sign lines under the sum. -/
abbrev plainSym : SymmetricMonoidalBicategory sumBicat.toTensorAssociator sumBicat.pentagonator
    sumBicat.associahedron sumBicat.tensorUnit sumBicat.twoUnitors :=
  @LocallyDiscrete.symmetricMonoidalBicategory SignLine _ addMonoidal addSymm

/-- The symmetric monoidal bicategory of sign lines with the Koszul symmetry. -/
abbrev koszulLines : SymMonBicat.{0, 0, 0} := ⟨LocallyDiscrete SignLine, sumBicat, koszulSym.toSyllepticMonoidalBicategory, koszulSym.symmetric⟩

/-- The symmetric monoidal bicategory of sign lines with the symmetry without signs. -/
abbrev plainLines : SymMonBicat.{0, 0, 0} := ⟨LocallyDiscrete SignLine, sumBicat, plainSym.toSyllepticMonoidalBicategory, plainSym.symmetric⟩

/-- The sign of a 1-cell of the bicategory of sign lines. -/
def sgn {a b : LocallyDiscrete SignLine} (f : a ⟶ b) : ZMod 2 := sign f.as

/-- 1-cells of the bicategory of sign lines with the same sign are equal. -/
theorem hom₁_ext {a b : LocallyDiscrete SignLine} {f g : a ⟶ b} (h : sgn f = sgn g) : f = g :=
  Discrete.ext (hom_ext h)

/-- A 2-cell of the bicategory of sign lines joins 1-cells of the same sign. -/
theorem sgn_eq_of_hom₂ {a b : LocallyDiscrete SignLine} {f g : a ⟶ b} (η : f ⟶ g) :
    sgn f = sgn g := by
  rw [Discrete.ext (Discrete.eq_of_hom η)]

/-- The identity 1-cell of a sign line has the sign `0`. -/
@[simp] theorem sgn_id (a : LocallyDiscrete SignLine) : sgn (𝟙 a) = 0 := rfl

/-- The sign of a composite of 1-cells is the sum of their signs. -/
@[simp] theorem sgn_comp {a b c : LocallyDiscrete SignLine} (f : a ⟶ b) (g : b ⟶ c) :
    sgn (f ≫ g) = sgn f + sgn g := rfl

/-- The sign of the tensor product of two 1-cells is the sum of their signs. -/
@[simp] theorem sgn_tensorHom {a a' b b' : LocallyDiscrete SignLine} (f : a ⟶ a') (g : b ⟶ b') :
    sgn (sumBicat.tensorHom f g) = sgn f + sgn g := rfl

/-- The associator 1-cell of three sign lines has the sign `0`. -/
@[simp] theorem sgn_assocApp (a b c : LocallyDiscrete SignLine) :
    sgn (sumBicat.assocApp a b c) = 0 := rfl

/-- The inverse associator 1-cell of three sign lines has the sign `0`. -/
@[simp] theorem sgn_assocInvApp (a b c : LocallyDiscrete SignLine) :
    sgn (sumBicat.assocInvApp a b c) = 0 := rfl

/-- The left unitor 1-cell of a sign line has the sign `0`. -/
@[simp] theorem sgn_lApp (a : LocallyDiscrete SignLine) :
    sgn (sumBicat.tensorUnit.lApp a) = 0 := rfl

/-- The right unitor 1-cell of a sign line has the sign `0`. -/
@[simp] theorem sgn_rApp (a : LocallyDiscrete SignLine) :
    sgn (sumBicat.tensorUnit.rApp a) = 0 := rfl

/-- The inverse of the left unitor 1-cell of a sign line has the sign `0`. -/
@[simp] theorem sgn_lInvApp (a : LocallyDiscrete SignLine) :
    sgn (sumBicat.tensorUnit.leftUnitor.inv.app a) = 0 := rfl

/-- The inverse of the right unitor 1-cell of a sign line has the sign `0`. -/
@[simp] theorem sgn_rInvApp (a : LocallyDiscrete SignLine) :
    sgn (sumBicat.tensorUnit.rightUnitor.inv.app a) = 0 := rfl

/-- The Koszul braiding of two sign lines has the product of their parities as sign. -/
@[simp] theorem sgn_koszul_bApp (a b : LocallyDiscrete SignLine) :
    sgn (koszulSym.braiding.bApp a b) = bar a.as * bar b.as := rfl

/-- The inverse of the Koszul braiding of two sign lines has the product of their parities as sign.
-/
@[simp] theorem sgn_koszul_bInvApp (a b : LocallyDiscrete SignLine) :
    sgn (koszulSym.braiding.bInvApp a b) = bar a.as * bar b.as := rfl

/-- The braiding without signs has the sign `0`. -/
@[simp] theorem sgn_plain_bApp (a b : LocallyDiscrete SignLine) :
    sgn (plainSym.braiding.bApp a b) = 0 := rfl

/-- The inverse of the braiding without signs has the sign `0`. -/
@[simp] theorem sgn_plain_bInvApp (a b : LocallyDiscrete SignLine) :
    sgn (plainSym.braiding.bInvApp a b) = 0 := rfl

/-- The dual pair `(a, -a)` of sign lines whose evaluation and coevaluation have the sign
`s`. -/
def dualPair (a : SignLine) (s : ZMod 2) : sumBicat.DualPair where
  left := ⟨a⟩
  right := ⟨-a⟩
  ev := ⟨⟨show a + -a = 0 by ring, s⟩⟩
  coev := ⟨⟨show (0 : SignLine) = -a + a by ring, s⟩⟩
  cuspLeft := eqToIso (hom₁_ext (by
    show (0 : ZMod 2) + ((0 + s) + (0 + ((s + 0) + 0))) = 0
    revert s; decide))
  cuspRight := eqToIso (hom₁_ext (by
    show (0 : ZMod 2) + ((s + 0) + (0 + ((0 + s) + 0))) = 0
    revert s; decide))

/-- The evaluation of the dual pair `dualPair a s` has the sign `s`. -/
@[simp] theorem sgn_dualPair_ev (a : SignLine) (s : ZMod 2) : sgn (dualPair a s).ev = s := rfl

/-- The coevaluation of the dual pair `dualPair a s` has the sign `s`. -/
@[simp] theorem sgn_dualPair_coev (a : SignLine) (s : ZMod 2) : sgn (dualPair a s).coev = s :=
  rfl

/-- In every dual pair of sign lines the evaluation and the coevaluation have the same sign:
the left cusp path has the sign of the identity. -/
theorem sgn_ev_eq_sgn_coev (P : sumBicat.DualPair) : sgn P.ev = sgn P.coev := by
  have h : (0 : ZMod 2) + ((0 + sgn P.coev) + (0 + ((sgn P.ev + 0) + 0))) = 0 :=
    sgn_eq_of_hom₂ P.cuspLeft.hom
  generalize sgn P.ev = x at h ⊢
  generalize sgn P.coev = y at h ⊢
  revert x y; decide

/-- Two 1-cells of the bicategory of sign lines in opposite directions with the same sign are
adjoint. -/
def adjOfSgn {a b : LocallyDiscrete SignLine} (f : a ⟶ b) (g : b ⟶ a) (h : sgn f = sgn g) :
    Bicategory.Adjunction f g where
  unit := eqToHom (hom₁_ext (by
    show (0 : ZMod 2) = sgn f + sgn g
    rw [h]; generalize sgn g = x; revert x; decide))
  counit := eqToHom (hom₁_ext (by
    show sgn g + sgn f = (0 : ZMod 2)
    rw [h]; generalize sgn g = x; revert x; decide))
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

/-- Adjoint 1-cells of the bicategory of sign lines have the same sign. -/
theorem sgn_eq_of_adjunction {a b : LocallyDiscrete SignLine} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) : sgn f = sgn g := by
  have h : (0 : ZMod 2) = sgn f + sgn g := sgn_eq_of_hom₂ adj.unit
  generalize sgn f = x at h ⊢
  generalize sgn g = y at h ⊢
  revert x y; decide

/-- The 1-cell in the opposite direction with the same sign. -/
def rev {a b : LocallyDiscrete SignLine} (f : a ⟶ b) : b ⟶ a :=
  ⟨⟨f.as.eq.symm, sgn f⟩⟩

/-- The 1-cell in the opposite direction has the same sign. -/
@[simp] theorem sgn_rev {a b : LocallyDiscrete SignLine} (f : a ⟶ b) : sgn (rev f) = sgn f := rfl

/-- Every 1-cell of the bicategory of sign lines has all adjoints: the 1-cell in the opposite
direction with the same sign is its left adjoint and its right adjoint. -/
theorem hasAllAdjoints {a b : LocallyDiscrete SignLine} (f : a ⟶ b) : HasAllAdjoints f :=
  ⟨fun _ _ _ => True, fun _ _ g _ =>
    ⟨⟨rev g, trivial, ⟨adjOfSgn _ _ rfl⟩⟩, ⟨rev g, trivial, ⟨adjOfSgn _ _ rfl⟩⟩⟩, trivial⟩

/-- Every sign line is fully dualizable. -/
theorem isFullyDualizableObject (a : LocallyDiscrete SignLine) :
    sumBicat.IsFullyDualizableObject a :=
  ⟨dualPair a.as 0, rfl, hasAllAdjoints _, hasAllAdjoints _⟩

end CategoryTheory.SignLine
