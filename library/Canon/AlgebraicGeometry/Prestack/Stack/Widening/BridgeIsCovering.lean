import Canon.AlgebraicGeometry.Prestack.Stack

universe u

open CategoryTheory

namespace AlgebraicGeometry.ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- A one-member family `{f : S' → S}` is a `P`-covering iff `f` is in `P` and its classical
truncation `Spec H⁰(S') → Spec H⁰(S)` is surjective.
Catalogue: rt-def-stack. -/
theorem isCovering_single_iff (P : MorphismProperty M.AffineScheme) {S S' : M.AffineScheme}
    (f : S' ⟶ S) :
    M.IsCovering P (fun _ : PUnit.{u + 1} => f) ↔
      P f ∧ Function.Surjective (Spec.map (M.H0.map f.unop).right).base := by
  constructor
  · rintro ⟨-, hP, hs⟩
    refine ⟨hP PUnit.unit, fun x => ?_⟩
    obtain ⟨_, hx⟩ := hs x
    exact hx
  · rintro ⟨hP, hs⟩
    exact ⟨inferInstance, fun _ => hP, fun x => ⟨PUnit.unit, hs x⟩⟩

end AlgebraicGeometry.ConnectiveCommAlgebraModel
