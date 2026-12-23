import Canon.CategoryTheory.Monoidal.Fusion.FrobeniusPerron

noncomputable section

universe v u

namespace CategoryTheory

open MonoidalCategory TensorProduct

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]

/-- For a braided `D` the Grothendieck ring is commutative: `[X][Y] = [X ⊗ Y] = [Y ⊗ X] = [Y][X]`,
the braiding `X ⊗ Y ≅ Y ⊗ X` making the monoid of isomorphism classes under `⊗` commutative.
Catalogue: qt-con-fusion-ring-grothendieck-ring-of-a-tensor-category. -/
theorem GrothendieckRing.mul_comm_of_braided [BraidedCategory D] (x y : GrothendieckRing D) :
    x * y = y * x := by
  obtain ⟨x, rfl⟩ := RingQuot.mkRingHom_surjective (grothendieckRel D) x
  obtain ⟨y, rfl⟩ := RingQuot.mkRingHom_surjective (grothendieckRel D) y
  rw [← map_mul, ← map_mul]
  exact congrArg _ (mul_comm x y)

/-- For a braided `D` the multiplication of the fusion algebra `K(D) = ℂ ⊗_ℤ K₀(D)` is
commutative: `a * b = b * a` for all `a b`.
Catalogue: qt-con-fusion-ring-grothendieck-ring-of-a-tensor-category. -/
theorem FusionAlgebra.mul_comm [BraidedCategory D] (a b : FusionAlgebra D) : a * b = b * a := by
  let K : CommRing (GrothendieckRing D) :=
    { (inferInstance : Ring (GrothendieckRing D)) with
      mul_comm := GrothendieckRing.mul_comm_of_braided }
  exact (Algebra.TensorProduct.instCommRing (R := ℤ) (A := ℂ) (B := GrothendieckRing D)).mul_comm
    a b

/-- For a braided `D`, the commutative ring structure on the fusion algebra `K(D)`: the ring
structure of the module with the commutativity of its product.
Catalogue: qt-con-fusion-ring-grothendieck-ring-of-a-tensor-category. -/
abbrev FusionAlgebra.commRing [BraidedCategory D] : CommRing (FusionAlgebra D) :=
  { (inferInstance : Ring (FusionAlgebra D)) with mul_comm := FusionAlgebra.mul_comm }

end CategoryTheory
