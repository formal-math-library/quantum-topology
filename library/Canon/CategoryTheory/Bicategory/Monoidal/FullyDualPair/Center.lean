import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualPair
import Canon.CategoryTheory.Monoidal.Fusion.InternalHom
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

universe w v u₁

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type u₁} [Bicategory.{w, v} B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}

/-- The comultiplication `r ≫ l ⟶ (r ≫ l) ≫ (r ≫ l)` of the comonad of an adjunction `l ⊣ r`:
the unit `𝟙 ⟶ l ≫ r` inserted in the middle.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Remark 3.2.5, pdf p. 74
(auxiliary; the printed notion is the coproduct of the cocentre).

Catalogue: qt-def-cocenter-of-a-dual-pair-in-a-monoidal-bicategory. -/
def comonadComul (adj : Bicategory.Adjunction l r) : r ≫ l ⟶ (r ≫ l) ≫ (r ≫ l) :=
  r ◁ (λ_ l).inv ≫ r ◁ (adj.unit ▷ l) ≫ r ◁ (α_ l r l).hom ≫ (α_ r l (r ≫ l)).inv

/-- Left counitality of the comonad of an adjunction: the comultiplication, then the counit on
the left, is the inverse left unitor (from the right triangle identity).
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Remark 3.2.5, pdf p. 74
(auxiliary; the printed notion is the comonoidal structure of the cocentre).

Catalogue: qt-def-cocenter-of-a-dual-pair-in-a-monoidal-bicategory. -/
theorem comonadComul_counit_comul (adj : Bicategory.Adjunction l r) :
    comonadComul adj ≫ adj.counit ▷ (r ≫ l) = (λ_ (r ≫ l)).inv :=
  calc comonadComul adj ≫ adj.counit ▷ (r ≫ l) =
      𝟙 _ ⊗≫ (rightZigzag adj.unit adj.counit) ▷ l ⊗≫ 𝟙 _ := by
        simp only [comonadComul, rightZigzag]; bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

/-- Right counitality of the comonad of an adjunction (from the left triangle identity).
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Remark 3.2.5, pdf p. 74
(auxiliary; the printed notion is the comonoidal structure of the cocentre).

Catalogue: qt-def-cocenter-of-a-dual-pair-in-a-monoidal-bicategory. -/
theorem comonadComul_comul_counit (adj : Bicategory.Adjunction l r) :
    comonadComul adj ≫ (r ≫ l) ◁ adj.counit = (ρ_ (r ≫ l)).inv :=
  calc comonadComul adj ≫ (r ≫ l) ◁ adj.counit =
      𝟙 _ ⊗≫ r ◁ (leftZigzag adj.unit adj.counit) ⊗≫ 𝟙 _ := by
        simp only [comonadComul, leftZigzag]; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

/-- Coassociativity of the comultiplication of the comonad of an adjunction (interchange of the
two units).
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Remark 3.2.5, pdf p. 74
(auxiliary; the printed notion is the comonoidal structure of the cocentre).

Catalogue: qt-def-cocenter-of-a-dual-pair-in-a-monoidal-bicategory. -/
theorem comonadComul_assoc (adj : Bicategory.Adjunction l r) :
    comonadComul adj ≫ (r ≫ l) ◁ comonadComul adj =
      comonadComul adj ≫ comonadComul adj ▷ (r ≫ l) ≫ (α_ (r ≫ l) (r ≫ l) (r ≫ l)).hom :=
  calc comonadComul adj ≫ (r ≫ l) ◁ comonadComul adj =
      𝟙 _ ⊗≫ r ◁ ((adj.unit ▷ 𝟙 a ≫ (l ≫ r) ◁ adj.unit) ▷ l) ⊗≫ 𝟙 _ := by
        simp only [comonadComul]; bicategory
    _ = 𝟙 _ ⊗≫ r ◁ ((𝟙 a ◁ adj.unit ≫ adj.unit ▷ (l ≫ r)) ▷ l) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by simp only [comonadComul]; bicategory

/-- The comonad `r ≫ l` of an adjunction `l ⊣ r`, as a comonoid in the monoidal category
`b ⟶ b`: counit the counit of the adjunction, comultiplication `comonadComul`.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Remark 3.2.5, pdf p. 74
(auxiliary; the printed notion is the comonoidal structure of the cocentre).

Catalogue: qt-def-cocenter-of-a-dual-pair-in-a-monoidal-bicategory. -/
@[instance_reducible]
def comonObj (adj : Bicategory.Adjunction l r) : ComonObj (r ≫ l) where
  counit := adj.counit
  comul := comonadComul adj
  counit_comul := comonadComul_counit_comul adj
  comul_counit := comonadComul_comul_counit adj
  comul_assoc := comonadComul_assoc adj

end CategoryTheory.Bicategory.Adjunction

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u₁} [Bicategory.{w, v} B] {M : MonoidalBicategory B}

local notation "𝕀" => M.tensorUnit.unit

/-- The *centre* `Z = e_L ≫ e : I → I` of a dual pair `⟨L, R⟩_d` with chosen left adjoints (only
`e_L ⊣ e` is used): the left adjoint `e_L : I → L ⊗ R` of the evaluation followed by the
evaluation `e : L ⊗ R → I`. In the 3-category of finite tensor categories, with `L = C`, it is the
first row of Table 3,
`Fun_{C⊠C^mp}(C, C ⊠ C^mp) ⊠_{C⊠C^mp} C ≃ Fun_{C-mod-C}(C, C) =: Z(C)`, the centre (Freed–Teleman,
p. 6: the Drinfeld center); the
equivalence with the category of bimodule functors is not part of this definition.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, §3.2.2, Table 3,
pdf p. 73.
Catalogue: qt-def-center-of-a-dual-pair-in-a-monoidal-bicategory. -/
def DualPair.LeftAdjoints.center {P : M.DualPair} (A : P.LeftAdjoints) : 𝕀 ⟶ 𝕀 :=
  A.evL ≫ P.ev

/-- The monoidal structure of the centre `Z = e_L ≫ e`: the monad of the adjunction `e_L ⊣ e`,
a monoid in the monoidal category `I ⟶ I` (composition). Its unit `𝟙 ⟶ e_L ≫ e` is the unit of
the adjunction (the first disc of Table 4); its multiplication inserts the counit `e ≫ e_L ⟶ 𝟙`.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Remark 3.2.5, pdf pp. 73–74.
Catalogue: qt-def-center-of-a-dual-pair-in-a-monoidal-bicategory. -/
@[instance_reducible]
def DualPair.LeftAdjoints.centerMonObj {P : M.DualPair} (A : P.LeftAdjoints) :
    MonObj A.center :=
  Bicategory.Adjunction.monObjCompRight A.evAdj

/-- The *trace* `T = c ≫ b_{R,L} ≫ e : I → I` of a dual pair `⟨L, R⟩_d` in a symmetric monoidal
bicategory: the coevaluation, the symmetry `R ⊗ L → L ⊗ R`, the evaluation. In the 3-category of
finite tensor categories it is the second row of Table 3, `T(C) := C ⊠_{C⊠C^mp} C`. It is the
value on the nonbounding circle, which Freed–Teleman call the Drinfeld cocenter (their (3.12),
`S¹_n ≅ e ∘ c`; their footnote 6 twists by one double dual, as the right column
`Fun_{C-mod-C}(C^{⟨rr⟩}, C)` of this row does).
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, §3.2.2, Table 3,
pdf p. 73.
Catalogue: qt-def-trace-of-a-dual-pair-in-a-symmetric-monoidal-bicategory. -/
def DualPair.trace
    (Sm : SymmetricMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
      M.tensorUnit M.twoUnitors) (P : M.DualPair) : 𝕀 ⟶ 𝕀 :=
  P.coev ≫ Sm.braiding.bApp P.right P.left ≫ P.ev

/-- The *cocentre* `Z̄ = c ≫ c_L : I → I` of a dual pair `⟨L, R⟩_d` with chosen left adjoints:
the coevaluation `c : I → R ⊗ L` followed by its left adjoint `c_L : R ⊗ L → I`. In the
3-category of finite tensor categories it is the third row of Table 3,
`C ⊠_{C^mp⊠C} Fun(C, Vect) ≃ Fun_{C-mod-C}(C^{⟨rr⟩}, C^{⟨ll⟩}) =: Z̄(C)`; the equivalence with
the category of bimodule functors is not part of this definition. (The related construction of
Freed–Teleman corresponds to `DualPair.trace`, not to this.)
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, §3.2.2, Table 3, p. 73.
Catalogue: qt-def-cocenter-of-a-dual-pair-in-a-monoidal-bicategory. -/
def DualPair.LeftAdjoints.cocenter {P : M.DualPair} (A : P.LeftAdjoints) : 𝕀 ⟶ 𝕀 :=
  P.coev ≫ A.coevL

/-- The comonoidal structure of the cocentre `Z̄ = c ≫ c_L`: the comonad of the adjunction
`c_L ⊣ c`, a comonoid in the monoidal category `I ⟶ I` (composition). Its counit
`c ≫ c_L ⟶ 𝟙` is the counit of the adjunction (the last disc of Table 4); its coproduct inserts
the unit `𝟙 ⟶ c_L ≫ c`.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Remark 3.2.5, pdf p. 74.
Catalogue: qt-def-cocenter-of-a-dual-pair-in-a-monoidal-bicategory. -/
@[instance_reducible]
def DualPair.LeftAdjoints.cocenterComonObj {P : M.DualPair} (A : P.LeftAdjoints) :
    ComonObj A.cocenter :=
  Bicategory.Adjunction.comonObj A.coevAdj

end CategoryTheory.Bicategory.MonoidalBicategory
