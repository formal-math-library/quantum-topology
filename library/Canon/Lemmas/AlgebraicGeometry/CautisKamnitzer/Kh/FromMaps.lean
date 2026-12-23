/-
The comparison with Khovanov homology from cubes of marked spaces and maps.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.AmbientWidth
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.Heights
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.Unoriented
import Canon.Lemmas.Khovanov.MarkedCubeMaps

/-!
# The comparison with Khovanov homology from cubes of marked spaces

The form in which the cube of resolutions of the kernel enters: one space for each state, with a
basis of labellings on which the dots of the arcs act as markings, the maps along the edges, and
on each line of weights a complex on these spaces with the cohomology of the unoriented kernel.
Below height zero that cohomology vanishes (`Kh/Heights`), as the bracket does.  The cubes are
asked for only where the blocks are longer than every line, as the cohomology does not depend on
the ambient space (`Kh/AmbientWidth`).

## Main results

* `CautisKamnitzer.exists_regrading_and_invariance_of_maps`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

open scoped Manifold

noncomputable section

namespace CautisKamnitzer

open Diagram KhovanovB

/-- **The whole comparison from cubes of marked spaces and maps.** -/
theorem exists_regrading_and_invariance_of_maps
    (hcube : ∀ (D : TangleDiagram [] []) (N : ℕ), D.width < N → ∀ q : ℤ,
      ∃ (V : (Sliced.toPD D.toSliced).State → Type) (_ : ∀ s, AddCommGroup (V s))
        (_ : ∀ s, Module ℂ (V s))
        (y : ∀ s, (Sliced.toPD D.toSliced).Edge → Module.End ℂ (V s))
        (b : ∀ s, Module.Basis ((Sliced.toPD D.toSliced).Circle s → Bool) ℂ (V s))
        (P : ∀ s, ℤ → Submodule ℂ (V s)) (d : ∀ s t, V s →ₗ[ℂ] V t)
        (C : CochainComplex (ModuleCat.{0} ℂ) ℕ) (e : ∀ i : ℕ, C.X i ≃ₗ[ℂ] cubePiece P i q),
        (∀ s, CubeCommutes.ActsByMarking ((Sliced.toPD D.toSliced).circleOf s) (y s) (b s)) ∧
        (∀ s, iSupIndep (P s)) ∧
        (∀ s ℓ, b s ℓ ∈ P s (⟨s, ℓ⟩ : EnhancedState (Sliced.toPD D.toSliced)).qDegree) ∧
        (∀ s t, d s t ≠ 0 → ∃ c, s c = false ∧ t = Function.update s c true) ∧
        (∀ s t k, ∀ v ∈ P s k, d s t v ∈ P t k) ∧
        (∀ s c, s c = false → ∀ p v, d s (Function.update s c true) (y s p v) =
          y (Function.update s c true) p (d s (Function.update s c true) v)) ∧
        (∀ s c, s c = false → d s (Function.update s c true) ≠ 0) ∧
        (∀ s u, ∑ t, d t u ∘ₗ d s t = 0) ∧
        (∀ (i : ℕ) (v : C.X i) t, (e (i + 1) ((C.d i (i + 1)).hom v) : ∀ s, V s) t =
          ∑ s, d s t ((e i v : ∀ s, V s) s)) ∧
        ∀ a : ℕ, Nonempty (bigradedCohomology ![2, 0]
          (unorientedKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) (a - q) (-q) ≃ₗ[ℂ]
            C.homology a)) :
    (∃ φ : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ,
      ∀ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        (∃ D : TangleDiagram [] [], D.IsDiagramOf L) ∧
        ∀ (D : TangleDiagram [] []) (P : Diagram.PD) (o : P.Orientation),
          D.IsDiagramOf L → P.IsDiagramOf o L → ∀ (N : ℕ), D.width ≤ N → ∀ i j : ℤ,
            Nonempty (bigradedCohomology ![2, 0]
              (tangleKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
                KhovanovB.homology ℂ P o (φ (i, j)).1 (φ (i, j)).2)) ∧
    ∀ (n : ℕ) (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : TangleDiagram [] []), L.Equivalent L' → D.IsDiagramOf L → D'.IsDiagramOf L' →
        ∀ (N N' : ℕ), D.width ≤ N → D'.width ≤ N' →
          ∀ i j : ℤ, Nonempty (bigradedCohomology ![2, 0]
            (tangleKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
              bigradedCohomology ![2, 0]
                (tangleKernel ![2, 0] D' N' (Nat.zero_le N') (Nat.zero_le N')) i j) := by
  refine exists_regrading_and_invariance_of_bracket (hasBracketCohomology_of_unoriented ?_)
  intro D N hN i j
  rcases lt_or_ge i j with hij | hij
  · have := subsingleton_bigradedCohomology_unorientedKernel_of_lt ![2, 0] D N hij
    have := subsingleton_bracketHomology_of_neg (Sliced.toPD D.toSliced) (j := -j)
      (show i - j < 0 by omega)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = i - j := ⟨(i - j).toNat, by omega⟩
    obtain ⟨V, h₁, h₂, y, b, P, d, C, e, hact, hP, hb, hsupp, hdeg, hmark, hne, hsq, he, hC⟩ :=
      hcube D (N + 1) (Nat.lt_succ_of_le hN) (-j)
    obtain ⟨f⟩ := nonempty_homology_linearEquiv_bracketHomology_of_maps (-j) y b hact P hP hb d
      hsupp hdeg hmark hne hsq C e he a
    obtain ⟨g⟩ := hC a
    obtain ⟨t⟩ := nonempty_bigradedCohomology_unorientedKernel_ambient ![2, 0] D (Nat.le_succ N)
      hN ((a : ℤ) - -j) (- -j)
    have g' := (t.trans g).trans f
    rw [show (a : ℤ) - -j = i by omega, neg_neg, ha] at g'
    exact ⟨g'⟩

end CautisKamnitzer

end
