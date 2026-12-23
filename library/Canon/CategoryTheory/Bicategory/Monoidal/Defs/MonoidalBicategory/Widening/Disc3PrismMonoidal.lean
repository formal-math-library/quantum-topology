/-
A monoidal bicategory on the residues mod 3 in which no coherence cell is an identity.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.Bicategory.DiscDeloop
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A monoidal bicategory on `ℤ/3` with non-identity pentagonator and 2-unitors

The bicategory `DiscDeloop (ZMod 3) (ZMod 3)` has the residues mod 3 as objects and as 2-cells.
With the pentagonator `π_{a,b,c,d} = abcd + 1` and the 2-unitors `λ⁻¹_{c,d} = d + 1`,
`μ⁻¹_{a,c} = a + c`, `ρ⁻¹_{a,b} = a + 1` it is a monoidal bicategory, `disc3PrismMonoidal`: the
associahedron axiom is the 4-cocycle equation for `abcd + 1`, and the two unit axioms are the
equations `disc3_unitPrism₂_iff`, `disc3_unitPrism₃_iff`, which give `λ` and `ρ` in terms of
`π` and `μ`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DefsSanity.Disc3Term

open DiscDeloop

/-- Axiom (SM2.i) over `ℤ/3`: `λ⁻¹_{c,d} = π_{a,0,c,d} + μ⁻¹_{a,c+d} - μ⁻¹_{a,c}` for every `a`. -/
theorem disc3_unitPrism₂_iff (f : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3)
    (l m r : ZMod 3 → ZMod 3 → ZMod 3) :
    (twoUnitors (ZMod 3) l m r).UnitPrism₂ (pentagonator (ZMod 3) f) ↔
      ∀ a c d : ZMod 3, l c d = f a 0 c d + m a (c + d) - m a c := by
  refine ⟨fun h a c d => ?_, fun h a c d => val_injective ?_⟩
  · have e := congrArg (val (ZMod 3)) (h ⟨a⟩ ⟨c⟩ ⟨d⟩)
    simp [bicategoricalComp] at e
    linear_combination -e
  · simp [bicategoricalComp]
    linear_combination -h a.pt c.pt d.pt

/-- Axiom (SM2.ii) over `ℤ/3`: `ρ⁻¹_{a,b} = π_{a,b,0,d} + μ⁻¹_{a+b,d} - μ⁻¹_{b,d}` for every `d`. -/
theorem disc3_unitPrism₃_iff (f : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3)
    (l m r : ZMod 3 → ZMod 3 → ZMod 3) :
    (twoUnitors (ZMod 3) l m r).UnitPrism₃ (pentagonator (ZMod 3) f) ↔
      ∀ a b d : ZMod 3, r a b = f a b 0 d + m (a + b) d - m b d := by
  refine ⟨fun h a b d => ?_, fun h a b d => val_injective ?_⟩
  · have e := congrArg (val (ZMod 3)) (h ⟨a⟩ ⟨b⟩ ⟨d⟩)
    simp [bicategoricalComp] at e
    linear_combination -e
  · simp [bicategoricalComp]
    linear_combination -h a.pt b.pt d.pt

/-- The cells `π = abcd + 1`, `λ⁻¹ = d + 1`, `μ⁻¹ = a + c` satisfy (SM2.i). -/
theorem prism_unitPrism₂ :
    (twoUnitors (ZMod 3) (fun _ d => d + 1) (fun a c => a + c) fun a _ => a + 1).UnitPrism₂
      (pentagonator (ZMod 3) fun a b c d => a * b * c * d + 1) :=
  (disc3_unitPrism₂_iff _ _ _ _).mpr fun a c d => by ring

/-- The cells `π = abcd + 1`, `μ⁻¹ = a + c`, `ρ⁻¹ = a + 1` satisfy (SM2.ii). -/
theorem prism_unitPrism₃ :
    (twoUnitors (ZMod 3) (fun _ d => d + 1) (fun a c => a + c) fun a _ => a + 1).UnitPrism₃
      (pentagonator (ZMod 3) fun a b c d => a * b * c * d + 1) :=
  (disc3_unitPrism₃_iff _ _ _ _).mpr fun a b d => by ring

/-- The monoidal bicategory on `ℤ/3` with `π = abcd + 1`, `λ⁻¹ = d + 1`, `μ⁻¹ = a + c`,
`ρ⁻¹ = a + 1`. -/
def disc3PrismMonoidal : MonoidalBicategory (DiscDeloop (ZMod 3) (ZMod 3)) where
  toTensorAssociator := tensorAssociator (ZMod 3) (ZMod 3)
  pentagonator := pentagonator (ZMod 3) fun a b c d => a * b * c * d + 1
  associahedron := (associahedron_iff _).mpr fun a b c d e => by ring
  tensorUnit := tensorUnit (ZMod 3) (ZMod 3)
  twoUnitors := twoUnitors (ZMod 3) (fun _ d => d + 1) (fun a c => a + c) fun a _ => a + 1
  unitPrism₂ := prism_unitPrism₂
  unitPrism₃ := prism_unitPrism₃

/-- There is a monoidal structure over the tensor of `DiscDeloop (ZMod 3) (ZMod 3)` whose
pentagonator is `1` at the unit object and `2` at the object `1`, and whose left 2-unitor is `1`
at the unit object. -/
theorem exists_monoidalBicategory_disc3_nonconstant :
    ∃ M : MonoidalBicategory (DiscDeloop (ZMod 3) (ZMod 3)),
      M.toTensorAssociator = tensorAssociator (ZMod 3) (ZMod 3) ∧
      val (ZMod 3) (M.pentagonator.app ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom = 1 ∧
      val (ZMod 3) (M.pentagonator.app ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩).hom = 2 ∧
      val (ZMod 3) (M.twoUnitors.leftApp ⟨0⟩ ⟨0⟩).hom = 1 :=
  ⟨disc3PrismMonoidal, rfl, by decide⟩

end CategoryTheory.Bicategory.DefsSanity.Disc3Term
