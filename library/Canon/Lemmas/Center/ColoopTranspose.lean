/-
The loops on morphisms into an object with a half-braiding are the transposes of the loops on
morphisms out of it.
-/
import Canon.Lemmas.Center.Coloop

/-!
# The loops around an object with a half-braiding: transposes

Let `b` be a half-braiding on an object `X` of a spherical pivotal category and `S` an object,
with the two-sided dual `Sᘁ` that the pivotal structure gives.  For the pairing
`(f, h) ↦ tr (f ≫ h)` of `Hom(X, T)` with `Hom(T, X)`:

* `HalfBraiding.leftTrace_rloop_comp`: `HalfBraiding.coloop` is the transpose of
  `HalfBraiding.rloop`;
* `HalfBraiding.leftTrace_loop_comp`: `HalfBraiding.rcoloop` is the transpose of
  `HalfBraiding.loop`.

Both are one use of the cyclicity of the trace on `X ⊗ S` and `S ⊗ X`: the trace of a partial
trace over `S` is the trace over the tensor product, on either side in a spherical category
(`PivotalCategoryB.leftTrace_tensor`, `PivotalCategoryB.rightTrace_tensor`).
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

namespace HalfBraiding

section Trans

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] {X : C} (b : HalfBraiding X)

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- In a spherical pivotal category, `HalfBraiding.coloop` is the transpose of
`HalfBraiding.rloop` for the trace pairing of `Hom(X, T)` with `Hom(T, X)`: the trace of
`rloop f ≫ h` is the trace of `f ≫ coloop h`. -/
theorem leftTrace_rloop_comp (S : C) {T : C} (g : S ⊗ T ⟶ T ⊗ S) (f : X ⟶ T) (h : T ⟶ X) :
    PivotalCategoryB.leftTrace (b.rloop S (Sᘁ : C) g f ≫ h) =
      PivotalCategoryB.leftTrace (f ≫ b.coloop S (Sᘁ : C) g h) := by
  have h1 : b.rloop S (Sᘁ : C) g f ≫ h =
      Pivotal.rightPartialTrace S (Sᘁ : C) ((b.β S).hom ≫ S ◁ f ≫ g ≫ h ▷ S) := by
    dsimp only [rloop]
    rw [← Pivotal.rightPartialTrace_comp_right]
    simp only [Category.assoc]
  have h2 : f ≫ b.coloop S (Sᘁ : C) g h =
      Pivotal.leftPartialTrace S (Sᘁ : C) ((S ◁ f ≫ g ≫ h ▷ S) ≫ (b.β S).hom) := by
    dsimp only [coloop]
    rw [← Pivotal.leftPartialTrace_comp_left]
    simp only [Category.assoc]
  rw [h1, h2, IsSpherical.leftTrace_eq_rightTrace, ← PivotalCategoryB.rightTrace_tensor,
    ← IsSpherical.leftTrace_eq_rightTrace, ← PivotalCategoryB.leftTrace_tensor,
    PivotalCategoryB.leftTrace_comp_comm]

/-- In a spherical pivotal category, `HalfBraiding.rcoloop` is the transpose of
`HalfBraiding.loop` for the trace pairing of `Hom(X, T)` with `Hom(T, X)`: the trace of
`loop f ≫ h` is the trace of `f ≫ rcoloop h`. -/
theorem leftTrace_loop_comp (S : C) {T : C} (g : T ⊗ S ⟶ S ⊗ T) (f : X ⟶ T) (h : T ⟶ X) :
    PivotalCategoryB.leftTrace (b.loop S (Sᘁ : C) g f ≫ h) =
      PivotalCategoryB.leftTrace (f ≫ b.rcoloop S (Sᘁ : C) g h) := by
  have h1 : b.loop S (Sᘁ : C) g f ≫ h =
      Pivotal.leftPartialTrace S (Sᘁ : C) ((b.β S).inv ≫ f ▷ S ≫ g ≫ S ◁ h) := by
    dsimp only [loop, loopCore]
    rw [← Pivotal.leftPartialTrace_comp_right]
    simp only [Category.assoc]
  have h2 : f ≫ b.rcoloop S (Sᘁ : C) g h =
      Pivotal.rightPartialTrace S (Sᘁ : C) ((f ▷ S ≫ g ≫ S ◁ h) ≫ (b.β S).inv) := by
    dsimp only [rcoloop]
    rw [← Pivotal.rightPartialTrace_comp_left]
    simp only [Category.assoc]
  rw [h1, h2, ← PivotalCategoryB.leftTrace_tensor, IsSpherical.leftTrace_eq_rightTrace
      (Pivotal.rightPartialTrace S (Sᘁ : C) ((f ▷ S ≫ g ≫ S ◁ h) ≫ (b.β S).inv)),
    ← PivotalCategoryB.rightTrace_tensor, ← IsSpherical.leftTrace_eq_rightTrace,
    PivotalCategoryB.leftTrace_comp_comm]

end Trans

end HalfBraiding

end CategoryTheory
