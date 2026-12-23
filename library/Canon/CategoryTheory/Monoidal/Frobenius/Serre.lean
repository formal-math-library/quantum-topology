import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.CategoryTheory.Bicategory.Monoidal.SerreAutomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

local notation "𝕀" => M.tensorUnit.unit
local infixr:70 " ⊗ₕ " => M.tensorHom
local notation "𝔩[" X "]" => M.tensorUnit.lApp X
local notation "𝔯[" X "]" => M.tensorUnit.rApp X
local notation "𝔩•[" X "]" => @id (X ⟶ M.tensorObj 𝕀 X) (M.tensorUnit.leftUnitor.inv.app X)
local notation "𝔯•[" X "]" => @id (X ⟶ M.tensorObj X 𝕀) (M.tensorUnit.rightUnitor.inv.app X)
local notation "𝔞[" X ", " Y ", " Z "]" => M.assocApp X Y Z
local notation "𝔞•[" X ", " Y ", " Z "]" => M.assocInvApp X Y Z

/-- Partial dualization in the last variable: for `c : 1 → X ⊗ Y` and `m : Z ⊗ X → W`, the
composite `Z → Z ⊗ 1 → Z ⊗ (X ⊗ Y) → (Z ⊗ X) ⊗ Y → W ⊗ Y`; for `c = Σ aᵢ ⊗ aⁱ`,
`z ↦ Σ m(z, aᵢ) ⊗ aⁱ`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, formula (C.5), p. 43.
Catalogue: qt-def-dual-pair-of-functors-f-f-from-the-pairing-b. -/
def dualizeRight {X Y Z W : B} (c : 𝕀 ⟶ M.tensorObj X Y) (m : M.tensorObj Z X ⟶ W) :
    Z ⟶ M.tensorObj W Y :=
  𝔯•[Z] ≫ (𝟙 Z ⊗ₕ c) ≫ 𝔞•[Z, X, Y] ≫ (m ⊗ₕ 𝟙 Y)

/-- An *E1 object* `(X, η, ∇)`: `η : 1 → X`, `∇ : X ⊗ X → X`, invertible 2-cells
`α : (∇ ⊗ X) ≫ ∇ ≅ a ≫ (X ⊗ ∇) ≫ ∇`, `λ : (η ⊗ X) ≫ ∇ ≅ l`, `ρ : (X ⊗ η) ≫ ∇ ≅ r`, and two
equations between them, `pentagon` and `triangle`.
Freed–Teleman, p. 43, describe an E1 object by its unit and multiplication with unit
2-cells; the page prints no associativity cell and no equation. The two equations are this
library's rendering, in its fully weak monoidal bicategory, of the pictures (12) and (13) of
Bartlett–Douglas–Schommer-Pries–Vicary, Definition 3.1 (p. 15), which presents the structure
by generators and relations drawn as pictures. Picture (12): from the left-nested product
`((∇ ⊗ X) ⊗ X) ≫ (∇ ⊗ X) ≫ ∇` the path `α`, `α`, `α` equals the path `α`, `φ`, `α`, where `φ`
is an interchanger; picture (13): `α` followed by `λ` equals `ρ`. The pictures draw the
1-cells of the monoid only; here the cells of the ambient bicategory are written in: the
pseudonaturality 2-cells of the associator, the pentagonator at `(X, X, X, X)`, the tensor's
composition cells (in `α ⊗ 1`, `1 ⊗ α`, `ρ ⊗ 1`, `1 ⊗ λ` and `φ`) and the middle 2-unitor at
`(X, X)`. Which cells are written in, and in which order, is a convention of this library;
the sources cited do not settle it. A strict unit is not rendered: the unit 2-cells are
invertible, not identities.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, p. 43, prose and (C.3).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 3.1, (12) and (13), p. 15.
Catalogue: qt-def-counit-and-comultiplication-as-right-adjoints-of-and. -/
structure E1Object (X : B) where
  /-- The unit `η : 1 → X`. -/
  unit : 𝕀 ⟶ X
  /-- The multiplication `∇ : X ⊗ X → X`. -/
  mul : M.tensorObj X X ⟶ X
  /-- The associativity 2-cell. -/
  assoc : (mul ⊗ₕ 𝟙 X) ≫ mul ≅ 𝔞[X, X, X] ≫ (𝟙 X ⊗ₕ mul) ≫ mul
  /-- The left unit 2-cell. -/
  unitLeft : (unit ⊗ₕ 𝟙 X) ≫ mul ≅ 𝔩[X]
  /-- The right unit 2-cell. -/
  unitRight : (𝟙 X ⊗ₕ unit) ≫ mul ≅ 𝔯[X]
  /-- The pentagon: from `((∇ ⊗ X) ⊗ X) ≫ (∇ ⊗ X) ≫ ∇` to
  `a ≫ a ≫ (X ⊗ (X ⊗ ∇)) ≫ (X ⊗ ∇) ≫ ∇`, the path `α ⊗ 1`, `α`, the associator's naturality at
  `(1, ∇, 1)`, `1 ⊗ α`, the pentagonator equals the path `α`, the associator's naturality at
  `(∇, 1, 1)`, the interchanger, `α`, the associator's naturality at `(1, 1, ∇)`. -/
  pentagon :
    𝟙 (((mul ⊗ₕ 𝟙 X) ⊗ₕ 𝟙 X) ≫ (mul ⊗ₕ 𝟙 X) ≫ mul) ⊗≫
        (M.tensorIso3 assoc.symm (whiskerLeftIso (𝟙 X) (λ_ (𝟙 X)))).inv ▷ mul ⊗≫
        ((𝔞[X, X, X] ⊗ₕ 𝟙 X) ≫ ((𝟙 X ⊗ₕ mul) ⊗ₕ 𝟙 X)) ◁ assoc.hom ⊗≫
        (𝔞[X, X, X] ⊗ₕ 𝟙 X) ◁ (M.assocNat (𝟙 X) mul (𝟙 X)).hom ▷ ((𝟙 X ⊗ₕ mul) ≫ mul) ⊗≫
        ((𝔞[X, X, X] ⊗ₕ 𝟙 X) ≫ 𝔞[X, M.tensorObj X X, X]) ◁
          (M.tensorIso3 (whiskerLeftIso (𝟙 X) (λ_ (𝟙 X))) assoc.symm).inv ▷ mul ⊗≫
        (M.pentagonator.app X X X X).hom ▷ ((𝟙 X ⊗ₕ (𝟙 X ⊗ₕ mul)) ≫ (𝟙 X ⊗ₕ mul) ≫ mul) ⊗≫
        𝟙 (𝔞[M.tensorObj X X, X, X] ≫ 𝔞[X, X, M.tensorObj X X] ≫
          (𝟙 X ⊗ₕ (𝟙 X ⊗ₕ mul)) ≫ (𝟙 X ⊗ₕ mul) ≫ mul) =
      𝟙 _ ⊗≫ ((mul ⊗ₕ 𝟙 X) ⊗ₕ 𝟙 X) ◁ assoc.hom ⊗≫
        (M.assocNat mul (𝟙 X) (𝟙 X)).hom ▷ ((𝟙 X ⊗ₕ mul) ≫ mul) ⊗≫
        𝔞[M.tensorObj X X, X, X] ◁
          (M.tensorNat (idNat mul)
            (whiskerRightIso (M.tensorIdIso X X) mul ≪≫ λ_ mul ≪≫ (ρ_ mul).symm)).hom ▷ mul ⊗≫
        (𝔞[M.tensorObj X X, X, X] ≫ (𝟙 (M.tensorObj X X) ⊗ₕ mul)) ◁ assoc.hom ⊗≫
        𝔞[M.tensorObj X X, X, X] ◁
          (whiskerRightIso (M.tensorHomIso (M.tensorIdIso X X).symm (Iso.refl mul))
              (𝔞[X, X, X]) ≪≫
            M.assocNat (𝟙 X) (𝟙 X) mul).hom ▷ ((𝟙 X ⊗ₕ mul) ≫ mul) ⊗≫ 𝟙 _
  /-- The triangle: from `((X ⊗ η) ⊗ X) ≫ (∇ ⊗ X) ≫ ∇` to `(r ⊗ X) ≫ ∇`, the 2-cell `ρ ⊗ 1`
  equals the path `α`, the associator's naturality at `(1, η, 1)`, `1 ⊗ λ`, the middle
  2-unitor. -/
  triangle :
    𝟙 (((𝟙 X ⊗ₕ unit) ⊗ₕ 𝟙 X) ≫ (mul ⊗ₕ 𝟙 X) ≫ mul) ⊗≫
        (tensorator M.tensor (𝟙 X ⊗ₕ unit) mul (𝟙 X) (𝟙 X) ≪≫
          M.tensorHomIso unitRight (λ_ (𝟙 X))).hom ▷ mul ⊗≫
        𝟙 ((𝔯[X] ⊗ₕ 𝟙 X) ≫ mul) =
      𝟙 _ ⊗≫ ((𝟙 X ⊗ₕ unit) ⊗ₕ 𝟙 X) ◁ assoc.hom ⊗≫
        (M.assocNat (𝟙 X) unit (𝟙 X)).hom ▷ ((𝟙 X ⊗ₕ mul) ≫ mul) ⊗≫
        𝔞[X, 𝕀, X] ◁ (tensorator M.tensor (𝟙 X) (𝟙 X) (unit ⊗ₕ 𝟙 X) mul ≪≫
          M.tensorHomIso (λ_ (𝟙 X)) unitLeft).hom ▷ mul ⊗≫
        (M.twoUnitors.middleApp X X).hom ▷ mul ⊗≫ 𝟙 _

variable {M} (Sm : SymmetricMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
  M.tensorUnit M.twoUnitors)
local notation "𝔟[" X ", " Y "]" => Sm.braiding.bApp X Y

namespace E1Object

noncomputable section
variable {X : B} (A : M.E1Object X)

/-- The *counit* `ε = η^R : X → 1`, the right adjoint of the unit (a standing hypothesis).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, p. 43, prose and (C.3).
Catalogue: qt-def-counit-and-comultiplication-as-right-adjoints-of-and. -/
def counit [IsLeftAdjoint A.unit] : X ⟶ 𝕀 := rightAdjoint A.unit

/-- The *comultiplication* `Δ = ∇^R : X → X ⊗ X`, the right adjoint of the multiplication.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, p. 43, prose and (C.3).
Catalogue: qt-def-counit-and-comultiplication-as-right-adjoints-of-and. -/
def comul [IsLeftAdjoint A.mul] : X ⟶ M.tensorObj X X := rightAdjoint A.mul

/-- The *pairing* `B = ∇ ≫ ε : X ⊗ X → 1`; for a category, `B(x, y) = Hom(1, x·y)`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, p. 43, prose (before C.6).
Catalogue: qt-def-the-pairing-b. -/
def pairing [IsLeftAdjoint A.unit] : M.tensorObj X X ⟶ 𝕀 := A.mul ≫ A.counit

variable {P : M.DualPair} (A : M.E1Object P.right)

/-- The unit `ε∨ : 1 → Φ∨` of `Φ∨`, dual to `ε` (`1^op = ε∨(1)`): `1 → Φ ⊗ Φ∨ → 1 ⊗ Φ∨ → Φ∨`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, p. 43, prose and (C.3).
Catalogue: qt-def-counit-and-comultiplication-as-right-adjoints-of-and. -/
def dualCounit [IsLeftAdjoint A.unit] : 𝕀 ⟶ P.left :=
  P.coev ≫ (A.counit ⊗ₕ 𝟙 P.left) ≫ 𝔩[P.left]

/-- `f : Φ → Φ∨`, `f(x) = B(x, -)`: the pairing dualized in its second variable.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, formula (C.5), p. 43.
Catalogue: qt-def-dual-pair-of-functors-f-f-from-the-pairing-b. -/
def pairingTranspose [IsLeftAdjoint A.unit] : P.right ⟶ P.left :=
  M.dualizeRight P.coev A.pairing ≫ 𝔩[P.left]

/-- `f∨ : Φ → Φ∨`, `f∨(y) = B(-, y)`: the pairing dualized in its first variable.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, formula (C.5), p. 43.
Catalogue: qt-def-dual-pair-of-functors-f-f-from-the-pairing-b. -/
def pairingTransposeFlip [IsLeftAdjoint A.unit] : P.right ⟶ P.left :=
  M.dualizeRight P.coev (𝔟[P.right, P.right] ≫ A.pairing) ≫ 𝔩[P.left]

/-- The (non-symmetric) *adjoint Frobenius condition*: `B` is perfect, i.e. `f` and `f∨` are
equivalences (invertible up to invertible 2-cells).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Definition C.7.
Catalogue: qt-def-frobenius-algebra-frobenius-form-nondegeneracy-condition. -/
def IsAdjointFrobenius [IsLeftAdjoint A.unit] : Prop :=
  (equivalenceClass B).mem A.pairingTranspose ∧ (equivalenceClass B).mem (A.pairingTransposeFlip Sm)

/-- The *Serre automorphism* `S^b = (f∨)⁻¹ ∘ f : Φ → Φ` (first `f`, then a chosen inverse of `f∨`).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, Definition C.7.
Catalogue: qt-def-frobenius-algebra-frobenius-form-nondegeneracy-condition. -/
def serreAutomorphism [IsLeftAdjoint A.unit] (h : A.IsAdjointFrobenius Sm) : P.right ⟶ P.right :=
  A.pairingTranspose ≫ Classical.choose h.2

variable [IsLeftAdjoint A.unit] (h : A.IsAdjointFrobenius Sm)

/-- A chosen inverse `f⁻¹ : Φ∨ → Φ` of `f`, along which the structure is transported.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, pp. 44–45, prose and (C.11).
Catalogue: qt-con-transporting-the-e1-structure-to-via-f-f-and-back-to-by-dual. -/
def transportInv : P.left ⟶ P.right := Classical.choose h.1

/-- The transported unit `η̄ = η ≫ f : 1 → Φ∨`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, pp. 44–45, prose and (C.11).
Catalogue: qt-con-transporting-the-e1-structure-to-via-f-f-and-back-to-by-dual. -/
def transportUnit : 𝕀 ⟶ P.left := A.unit ≫ A.pairingTranspose

/-- The transported multiplication `∇̄ = (f⁻¹ ⊗ f⁻¹) ≫ ∇ ≫ f : Φ∨ ⊗ Φ∨ → Φ∨`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, pp. 44–45, prose and (C.11).
Catalogue: qt-con-transporting-the-e1-structure-to-via-f-f-and-back-to-by-dual. -/
def transportMul : M.tensorObj P.left P.left ⟶ P.left :=
  (A.transportInv Sm h ⊗ₕ A.transportInv Sm h) ≫ A.mul ≫ A.pairingTranspose

/-- The transported counit `ε̄ = f⁻¹ ≫ ε : Φ∨ → 1`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, pp. 44–45, prose and (C.11).
Catalogue: qt-con-transporting-the-e1-structure-to-via-f-f-and-back-to-by-dual. -/
def transportCounit : P.left ⟶ 𝕀 := A.transportInv Sm h ≫ A.counit

/-- The transported comultiplication `Δ̄ = f⁻¹ ≫ Δ ≫ (f ⊗ f) : Φ∨ → Φ∨ ⊗ Φ∨`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, pp. 44–45, prose and (C.11).
Catalogue: qt-con-transporting-the-e1-structure-to-via-f-f-and-back-to-by-dual. -/
def transportComul [IsLeftAdjoint A.mul] : P.left ⟶ M.tensorObj P.left P.left :=
  A.transportInv Sm h ≫ A.comul ≫ (A.pairingTranspose ⊗ₕ A.pairingTranspose)

/-- `ε̄∨ : 1 → Φ`, the transpose of `ε̄ : Φ∨ → 1` (the unit of the dual):
`1 → Φ ⊗ Φ∨ → Φ ⊗ 1 → Φ`, so `⟨ξ|ε̄∨(1)⟩ = ε̄(ξ)`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, pp. 44–45, prose and (C.11).
Catalogue: qt-con-transporting-the-e1-structure-to-via-f-f-and-back-to-by-dual. -/
def dualTransportCounit : 𝕀 ⟶ P.right :=
  P.coev ≫ (𝟙 P.right ⊗ₕ A.transportCounit Sm h) ≫ 𝔯[P.right]

/-- `η̄∨ : Φ → 1`, the transpose of `η̄ : 1 → Φ∨` (the counit of the dual notion):
`y ↦ ⟨η̄(1)|y⟩`, i.e. `Φ → 1 ⊗ Φ → Φ∨ ⊗ Φ → 1`.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, pp. 44–45, prose and (C.11).
Catalogue: qt-con-transporting-the-e1-structure-to-via-f-f-and-back-to-by-dual. -/
def dualTransportUnit : P.right ⟶ 𝕀 := 𝔩•[P.right] ≫ (A.transportUnit ⊗ₕ 𝟙 P.right) ≫ P.ev

/-- The left multiplication map `λ : Φ → Φ ⊠ Φ∨`, `∇` dualized in its second argument (`z ↦ x·z`).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, pp. 45–46, prose and (C.16).
Catalogue: qt-con-the-left-right-multiplication-maps-and-their-duals. -/
def leftMulMap : P.right ⟶ M.tensorObj P.right P.left := M.dualizeRight P.coev A.mul

/-- The right multiplication map `ρ : Φ → Φ ⊠ Φ∨`, `∇` dualized in its first argument (`z ↦ z·x`).
See more: Freed–Teleman, Gapped boundary theories in three dimensions, pp. 45–46, prose and (C.16).
Catalogue: qt-con-the-left-right-multiplication-maps-and-their-duals. -/
def rightMulMap : P.right ⟶ M.tensorObj P.right P.left :=
  M.dualizeRight P.coev (𝔟[P.right, P.right] ≫ A.mul)

end

end E1Object
end CategoryTheory.Bicategory.MonoidalBicategory
