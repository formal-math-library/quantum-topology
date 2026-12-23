/-
The naturality 2-cell of the Serre automorphisms formed with a transport of duality data.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualPair
import Canon.CategoryTheory.Bicategory.Monoidal.SerreAutomorphism

/-!
# The naturality 2-cell of the Serre automorphisms

Let `D` and `D'` be dual pairs with right adjoints of their evaluations, for objects `X` and `Y`
of a symmetric monoidal bicategory, and let `f : X → Y` be a 1-cell.  When `f` comes with a
1-cell between the duals and matching comparisons of the evaluations and of their right
adjoints, pasting along the composite that defines the Serre automorphism gives an invertible
2-cell `s_f : S_Y ∘ f ⇒ f ∘ S_X`.

## Main definitions

* `SymMonBicat.AdjointDualPair.TransportAlong D D' f`: such comparison data along `f`.
* `SymMonBicat.AdjointDualPair.TransportAlong.serreNaturality T`: the pasted 2-cell.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

open scoped Pseudofunctor.StrongTrans in
/-- The naturality square `f ≫ r•_Y ≅ r•_X ≫ (f ⊗ 1)` of the inverse `r•` of the right unitor of
a monoidal bicategory at a 1-cell `f : X ⟶ Y`. -/
def rInvNat {X Y : B} (f : X ⟶ Y) :
    f ≫ M.tensorUnit.rInvApp Y ≅ M.tensorUnit.rInvApp X ≫ M.tensorHom f (𝟙 M.tensorUnit.unit) :=
  M.tensorUnit.rightUnitor.inv.naturality f

end CategoryTheory.Bicategory.MonoidalBicategory

namespace CategoryTheory.Bicategory.SymMonBicat

open MonoidalBicategory

variable (C : SymMonBicat.{w, v, u})

namespace AdjointDualPair

variable {C}

/-- The way a 1-cell `f : X → Y` carries the duality data `D` of `X` to the duality data `D'`
of `Y`: a 1-cell `g : X^∨ → Y^∨` between the duals, an invertible 2-cell
`ev_X ≅ ev_Y ∘ (f ⊗ g)`, and an invertible 2-cell `(f ⊗ g) ∘ ev_X^R ≅ ev_Y^R` which is the mate
of the first one under the adjunctions `ev_X ⊣ ev_X^R` and `ev_Y ⊣ ev_Y^R`.  These are the data
from which the naturality 2-cell `s_f : S_Y ∘ f ⇒ f ∘ S_X` of the Serre automorphisms is
pasted. -/
abbrev TransportAlong (D D' : C.AdjointDualPair) (f : D.pair.left ⟶ D'.pair.left) :=
  Σ' (right : D.pair.right ⟶ D'.pair.right)
    (evIso : D.pair.ev ≅ C.monoidal.tensorHom f right ≫ D'.pair.ev)
    (evRIso : D.evR ≫ C.monoidal.tensorHom f right ≅ D'.evR),
    evRIso.hom ≫ (λ_ D'.evR).inv = mateEquiv D.adj D'.adj (evIso.inv ≫ (ρ_ D.pair.ev).inv)

namespace TransportAlong

variable {D D' : C.AdjointDualPair} {f : D.pair.left ⟶ D'.pair.left}

/-- The 1-cell `g : X^∨ → Y^∨` between the duals. -/
abbrev right (T : D.TransportAlong D' f) : D.pair.right ⟶ D'.pair.right := T.1

/-- The comparison `ev_X ≅ ev_Y ∘ (f ⊗ g)` of the evaluations. -/
abbrev evIso (T : D.TransportAlong D' f) :
    D.pair.ev ≅ C.monoidal.tensorHom f T.right ≫ D'.pair.ev := T.2.1

/-- The comparison `(f ⊗ g) ∘ ev_X^R ≅ ev_Y^R` of the right adjoints. -/
abbrev evRIso (T : D.TransportAlong D' f) :
    D.evR ≫ C.monoidal.tensorHom f T.right ≅ D'.evR := T.2.2.1

/-- The comparison of the right adjoints is the mate of the comparison of the evaluations. -/
theorem mate (T : D.TransportAlong D' f) :
    T.evRIso.hom ≫ (λ_ D'.evR).inv =
      mateEquiv D.adj D'.adj (T.evIso.inv ≫ (ρ_ D.pair.ev).inv) := T.2.2.2

/-- The square `1 ≫ ev_Y^R ≅ ev_X^R ≫ (f ⊗ g)` of the right adjoints of the evaluations. -/
def evRSq (T : D.TransportAlong D' f) :
    𝟙 C.monoidal.tensorUnit.unit ≫ D'.evR ≅ D.evR ≫ C.monoidal.tensorHom f T.right :=
  λ_ D'.evR ≪≫ T.evRIso.symm

/-- The square `(f ⊗ g) ≫ ev_Y ≅ ev_X ≫ 1` of the evaluations. -/
def evSq (T : D.TransportAlong D' f) :
    C.monoidal.tensorHom f T.right ≫ D'.pair.ev ≅
      D.pair.ev ≫ 𝟙 C.monoidal.tensorUnit.unit :=
  T.evIso.symm ≪≫ (ρ_ D.pair.ev).symm

/-- The invertible 2-cell `s_f : S_Y ∘ f ⇒ f ∘ S_X` which expresses that the Serre automorphisms
are natural for the 1-cell `f : X → Y`, formed with a transport of the duality data of `X` to
those of `Y` along `f`: the pasting, along the seven 1-cells of the composite
`X → X ⊗ 1 → X ⊗ (X ⊗ X^∨) → (X ⊗ X) ⊗ X^∨ → (X ⊗ X) ⊗ X^∨ → X ⊗ (X ⊗ X^∨) → X ⊗ 1 → X`,
of the naturality square of the inverse right unitor, `f` tensored with the comparison of the
right adjoints, the naturality square of the inverse associator, the naturality square of the
braiding at `(f, f)` tensored with `g`, the naturality square of the associator, `f` tensored
with the comparison of the evaluations, and the naturality square of the right unitor.
Composition is in diagrammatic order, so `S_Y ∘ f` is `f ≫ S_Y`. -/
def serreNaturality (T : D.TransportAlong D' f) : f ≫ D'.serre ≅ D.serre ≫ f :=
  FullyDualPair.sqPaste2 (C.monoidal.rInvNat f)
    (FullyDualPair.sqPaste2 (C.monoidal.tensorNat (FullyDualPair.sqId f).symm T.evRSq)
      (FullyDualPair.sqPaste5 (C.monoidal.assocInvNat f f T.right)
        (C.monoidal.tensorNat (C.symmetric.braiding.bNat f f) (FullyDualPair.sqId T.right).symm)
        (C.monoidal.assocNat f f T.right)
        (C.monoidal.tensorNat (FullyDualPair.sqId f).symm T.evSq)
        (C.monoidal.tensorUnit.rNat f)))

end TransportAlong

end AdjointDualPair

end CategoryTheory.Bicategory.SymMonBicat
