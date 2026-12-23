import Canon.DerivedGeometry.DG.Algebra

/-!
# The kernel of the map to the indecomposables

In a positive degree `n`, the elements of a commutative dg algebra that die in the linear complex
over `H₀` are the sums of products of elements of positive degrees and of multiples of
boundaries of degree zero.

* `DerivedGeometry.indecomposableKernel B n`: this submodule;
* `DerivedGeometry.indecomposableKernel_map`: maps preserve it.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (B : CommDGAlgCat.{u} k)

/-- The combinations of products `d c · b` with `c` of degree one and `b` of degree `n`, and of
products of two elements of positive degrees with sum `n`. -/
def indecomposableKernel (n : ℤ) : Submodule k B.obj.carrier :=
  Submodule.span k ({x | ∃ c ∈ B.obj.deg 1, ∃ b ∈ B.obj.deg n, B.obj.d c * b = x} ∪
    {x | ∃ (i j : ℤ) (a b : B.obj.carrier), 1 ≤ i ∧ 1 ≤ j ∧ i + j = n ∧
      a ∈ B.obj.deg i ∧ b ∈ B.obj.deg j ∧ a * b = x})

variable {B}

theorem d_mul_mem_indecomposableKernel {n : ℤ} {c b : B.obj.carrier} (hc : c ∈ B.obj.deg 1)
    (hb : b ∈ B.obj.deg n) : B.obj.d c * b ∈ indecomposableKernel B n :=
  Submodule.subset_span (Or.inl ⟨c, hc, b, hb, rfl⟩)

theorem mul_mem_indecomposableKernel {i j : ℤ} {a b : B.obj.carrier} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ha : a ∈ B.obj.deg i) (hb : b ∈ B.obj.deg j) :
    a * b ∈ indecomposableKernel B (i + j) :=
  Submodule.subset_span (Or.inr ⟨i, j, a, b, hi, hj, rfl, ha, hb, rfl⟩)

/-- A linear condition holds on the kernel if it holds on both kinds of products. -/
theorem indecomposableKernel_le {n : ℤ} {M : Submodule k B.obj.carrier}
    (h₁ : ∀ c ∈ B.obj.deg 1, ∀ b ∈ B.obj.deg n, B.obj.d c * b ∈ M)
    (h₂ : ∀ (i j : ℤ) (a b : B.obj.carrier), 1 ≤ i → 1 ≤ j → i + j = n →
      a ∈ B.obj.deg i → b ∈ B.obj.deg j → a * b ∈ M) :
    indecomposableKernel B n ≤ M := by
  refine Submodule.span_le.2 ?_
  rintro _ (⟨c, hc, b, hb, rfl⟩ | ⟨i, j, a, b, hi, hj, hij, ha, hb, rfl⟩)
  exacts [h₁ c hc b hb, h₂ i j a b hi hj hij ha hb]

theorem indecomposableKernel_le_deg (n : ℤ) : indecomposableKernel B n ≤ B.obj.deg n := by
  refine indecomposableKernel_le (fun c hc b hb => ?_) fun i j a b _ _ hij ha hb => ?_
  · simpa using SetLike.mul_mem_graded (B.obj.d_mem hc) hb
  · exact hij ▸ SetLike.mul_mem_graded ha hb

/-- A map of commutative dg algebras preserves the kernel. -/
theorem indecomposableKernel_map {A : CommDGAlgCat.{u} k} (f : B ⟶ A) {n : ℤ}
    {b : B.obj.carrier} (hb : b ∈ indecomposableKernel B n) :
    f.hom.toAlgHom b ∈ indecomposableKernel A n := by
  refine indecomposableKernel_le (M := (indecomposableKernel A n).comap f.hom.toAlgHom.toLinearMap)
    (fun c hc b hb => ?_) (fun i j a b hi hj hij ha hb => ?_) hb
  · simpa [f.hom.map_d] using
      d_mul_mem_indecomposableKernel (f.hom.map_mem hc) (f.hom.map_mem hb)
  · simpa [hij] using
      mul_mem_indecomposableKernel hi hj (f.hom.map_mem ha) (f.hom.map_mem hb)

end DerivedGeometry
