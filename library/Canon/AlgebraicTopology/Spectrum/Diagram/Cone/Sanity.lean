import Canon.AlgebraicTopology.Spectrum.Diagram.Cone

/-!
# Tests for the reduced cone
-/

namespace HomotopicalAlgebra.DiagramSpace

universe u

open CategoryTheory unitInterval

/-- In `EqvGen` of `C p ∧ C q`, related points are equal or both collapsed. -/
theorem eqvGen_collapse {α : Type*} (C : α → Prop) {a b : α}
    (h : Relation.EqvGen (fun p q => C p ∧ C q) a b) : a = b ∨ (C a ∧ C b) := by
  induction h with
  | rel _ _ h => exact .inr h
  | refl => exact .inl rfl
  | symm _ _ _ ih => exact ih.elim (fun e => .inl e.symm) fun h => .inr ⟨h.2, h.1⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁ <;> rcases ih₂ with rfl | h₂
    · exact .inl rfl
    · exact .inr h₂
    · exact .inr h₁
    · exact .inr ⟨h₁.1, h₂.2⟩

/-- The point `[x, s]` of the cone `CX`. -/
def conePoint (X : PointedTopCat.{u}) (x : X.right) (s : I) : (PointedTopCat.cone.obj X).right :=
  Quot.mk _ (x, s)

/-- The cone inclusion `X → CX` is injective (only `X × {1} ∪ {x₀} × I` is collapsed). Catches
`I` based at `0` (the cone end at the inclusion) and `i(x) = [x, 1]`.
Catalogue: ht-def-homotopy-cofiber. -/
theorem coneInclusion_injective (X : PointedTopCat.{u}) :
    Function.Injective (PointedTopCat.coneInclusion.app X).right.hom := by
  intro x y hxy
  have h' : conePoint X x 0 = conePoint X y 0 := hxy
  rcases eqvGen_collapse (fun p : X.right × I => p.1 = X.pt ∨ p.2 = 1) (Quot.eqvGen_exact h')
    with h | ⟨hx, hy⟩
  · exact congrArg Prod.fst h
  · have h01 : (0 : I) ≠ 1 := fun h => absurd (congrArg Subtype.val h) (by norm_num)
    exact (hx.resolve_right h01).trans (hy.resolve_right h01).symm

/-- The reduced cone collapses `{x₀} × I` and `X × {1}` to the basepoint. Catches the unreduced
cone and the cone based at `0`. Catalogue: ht-def-homotopy-cofiber. -/
theorem conePoint_eq_pt (X : PointedTopCat.{u}) (x : X.right) (s : I) :
    conePoint X X.pt s = (PointedTopCat.cone.obj X).pt ∧
      conePoint X x 1 = (PointedTopCat.cone.obj X).pt :=
  ⟨Quot.sound ⟨.inl rfl, .inl rfl⟩, Quot.sound ⟨.inr rfl, .inr rfl⟩⟩

end HomotopicalAlgebra.DiagramSpace
