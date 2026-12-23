import Canon.Export.Skein.ShiftedEdgeExponent
import Canon.Export.Skein.SimpleDiagramTangle
import Canon.Export.Surface.NormalColouring
import Canon.Export.Surface.Signing
import Canon.Skein.ChekhovFock
import Canon.Skein.MarkedSurface
import Canon.Skein.Muller.Cluster
import Canon.Skein.MullerAlgebra

/-!
# The quantum trace on coloured simple diagrams

The statement that Muller's skein algebra of a triangulated marked surface has an injective
quantum trace whose values on simple diagrams have the normal colourings as leading exponents.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- Let `S` be a compact surface marked at finitely many boundary points, `U` their complement,
`Δ` a triangulation, `k` a commutative ring and `v` a unit. There is an injective algebra map `μ`
from Muller's skein algebra at `q = v ^ 2` to the opposite of the Chekhov–Fock torus at `v⁻¹`,
with balanced values, which sends the class of every edge, the boundary edges among them, to a
power of `v` times a monomial. Every crossingless simple diagram has a shift off the marked points
in normal position, and for the normal colouring `col` of each such shift the coordinates `r` of
the value of the diagram satisfy: the coefficient at `col` is
an integer power of `v`, so a unit, and every exponent is at most `col`; every exponent with
non-zero coefficient is `col` less twice the numbers of negative places of a dominated signing,
positive on the boundary; and every homomorphism to a ring of characteristic zero that sends `v`
to `1` keeps the coefficient at the exponent of each signing positive on the boundary non-zero,
that at `col` included.

Catalogue: qt-thm-w-export-exists-colourtrace
Convention: the opposite of the torus at v⁻¹ is written as the torus at v; colourings use ends slid anticlockwise about the marked points; the value of a diagram does not depend on the height order at a marked point up to a power of v, so all orders are allowed; an edge's monomial is that of its push-off. -/
theorem exists_colourTrace
    {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (U : TopologicalSpace.Opens S)
    (MS : Skein.MarkedSurface S (U : Set S)ᶜ) {F E : Type*} [Fintype F] [Fintype E]
    (Δ : Surface.IdealTriangulation U F E)
    (hΔ : Skein.MullerSkein.IsTriangulation MS.orientation Δ)
    (k : Type*) [CommRing k] (v : kˣ) :
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
    ∃ μ : Skein.MullerSkein MS.orientation ((U : Set S)ᶜ) k (v ^ 2) →ₐ[k]
        Skein.ChekhovFock k v Δ.side,
      Function.Injective μ ∧ (∀ x, μ x ∈ Skein.ChekhovFock.balanced v Δ.side) ∧
      (∀ e x, Skein.MullerSkein.IsEdgeClass MS.orientation v Δ e x → ∃ z : ℤ,
        μ x = ((v ^ z : kˣ) : k) •
          Skein.ChekhovFock.monomial v Δ.side (shiftedEdgeExponent Δ e)) ∧
      ∀ (T : Skein.MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)) (n : ℕ) (loop : Fin n → Bool)
        (x : Fin n → ℝ → S), IsSimpleDiagramTangle T loop x →
        (∃ y col, IsBoundaryShift Δ loop x y ∧ IsNormalColouring Δ loop y col) ∧
        ∀ y col, IsBoundaryShift Δ loop x y → IsNormalColouring Δ loop y col →
          ∃ r : (E → ℤ) →₀ k,
            μ (Skein.MullerSkein.mk MS.orientation ((U : Set S)ᶜ) k (v ^ 2) T) =
              r.sum (fun a z => z • Skein.ChekhovFock.monomial v Δ.side a) ∧
            (∃ z : ℤ, r (fun e => (col e : ℤ)) = ((v ^ z : kˣ) : k)) ∧
            (∀ a, r a ≠ 0 → (∀ e, a e ≤ col e) ∧
              ∃ (N : F → Fin 3 → ℕ → Prop) (m : E → ℕ),
                IsDominatedColourSigning Δ.side col N ∧ IsPositiveOnBoundary Δ.side col N ∧
                (∀ f j, m (Δ.side f j) = {p | p < col (Δ.side f j) ∧ N f j p}.ncard) ∧
                a = fun e => (col e : ℤ) - 2 * m e) ∧
            ∀ (R : Type*) [CommRing R] [CharZero R] (ψ : k →+* R), ψ v = 1 →
              ∀ (N : F → Fin 3 → ℕ → Prop) (m : E → ℕ), IsColourSigning Δ.side col N →
                IsPositiveOnBoundary Δ.side col N →
                (∀ f j, m (Δ.side f j) = {p | p < col (Δ.side f j) ∧ N f j p}.ncard) →
                ψ (r fun e => (col e : ℤ) - 2 * m e) ≠ 0 :=
  sorry

end Export
