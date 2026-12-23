/-
The bigraded space of a link in the construction of Cautis and Kamnitzer: the statement.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.TangleKernel
import Canon.AlgebraicGeometry.EquivariantSheaf.Triangulated

/-!
# The invariant of a link is a bigraded vector space

The bounded derived category of the point `Y_0 × Y_0` is classified by dimensions in each degree and
weight, and the kernel of a diagram without ends is the sum of its shifted and twisted cohomology.
-/

open CategoryTheory Limits AlgebraicGeometry FurtherTheory EquivariantSheaf

open GradedRingDiagram (BoundedCoherentDerived)

namespace CautisKamnitzer

/-- **Theorem (Cautis–Kamnitzer).** Let `D` be an oriented diagram without ends and `K` its kernel,
an object of the bounded derived category `D(Y_0 × Y_0)` of equivariant coherent sheaves on a point.
The parts `H^{i,j}` of weight `j` of its cohomology in the degrees `i` are finite-dimensional, and
all but finitely many of them are zero.  The kernel is the sum of `dim H^{i,j}` copies of the
structure sheaf in the degree `i` and the weight `j`, and its transform is naturally the
corresponding sum of shifts and twists of `D(Y_0)`, that is, tensoring with `H`.  Objects of
`D(Y_0 × Y_0)` are classified by their dimensions in all degrees and weights, which may be any
family with finite support, so the kernel is determined by `H`.  This category is also that of the
complexes of equivariant modules on the point with bounded coherent cohomology.

The torus acts with the weight `w b - 2 s j` on the vector `j`, counted from zero, of the block `b`;
the action of the source is that of `s = 1` and `w = ![-2, -2]`.

Catalogue: qt-thm-w-the-cautiskamnitzer-invariant-of-a-link-is-a-big
First proved or stated (we believe): Cautis–Kamnitzer (2007), Knot homology via derived categories of coherent sheaves I. -/
theorem linkKernel_isBigradedVectorSpace (s : ℤ) (w : Fin 2 → ℤ) (N : ℕ) :
    let Y := chartDiagram (Nat.zero_le N) (-2 * s) w
    let Kernel : Type 1 := BoundedDerived (Y.prod Y)
    let Δ : Kernel := TangleKernel.diagonalKernel s w (Nat.zero_le N)
    let H (K : Kernel) (i j : ℤ) : ModuleCat.{0} ℂ := TangleKernel.cohomology s w K i j
    let Φ (K : Kernel) : BoundedDerived Y ⥤ BoundedDerived Y := transform K
    let σ (j : ℤ) : Kernel ⥤ Kernel := twist (-j)
    let τ (j : ℤ) : BoundedDerived Y ⥤ BoundedDerived Y := twist (-j)
    (∀ (D : TangleDiagram [] []) (hD : D.width ≤ N),
      let K : Kernel := TangleKernel.tangleKernel s w D hD
      (∀ i j, Module.Finite ℂ (H K i j)) ∧
      ∃ T : Finset (ℤ × ℤ), (∀ i j, (i, j) ∉ T → Module.finrank ℂ (H K i j) = 0) ∧
        let Copy : Type := (p : {p // p ∈ T}) × Fin (Module.finrank ℂ (H K p.1.1 p.1.2))
        Nonempty (K ≅ ⨁ fun c : Copy => (σ c.1.1.2).obj (Δ⟦-c.1.1.1⟧)) ∧
        Nonempty (Φ K ≅ ∐ fun c : Copy =>
          shiftFunctor (BoundedDerived Y) (-c.1.1.1) ⋙ τ c.1.1.2)) ∧
    (∀ K, (∀ i j, Module.Finite ℂ (H K i j)) ∧
      ∃ T : Finset (ℤ × ℤ), ∀ i j, (i, j) ∉ T → Module.finrank ℂ (H K i j) = 0) ∧
    (∀ K K' : Kernel, Nonempty (K ≅ K') ↔
      ∀ i j, Module.finrank ℂ (H K i j) = Module.finrank ℂ (H K' i j)) ∧
    (∀ f : ℤ × ℤ →₀ ℕ, ∃ K, ∀ i j, Module.finrank ℂ (H K i j) = f (i, j)) ∧
    Nonempty (Kernel ≌ BoundedCoherentDerived (Y.prod Y)) :=
  sorry

end CautisKamnitzer
