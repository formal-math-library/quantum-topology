/-
Half-solvable knots are the algebraically slice knots: the proof.
-/
import Canon.Knot.Solvable.Statements
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.SliceBall
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.SliceFilling
import Canon.Lemmas.Knot.HalfSolvable.Slice.Proofs.Solvable
import Canon.Lemmas.Knot.TopologicallySlice.ConcordanceGroup
import Canon.Lemmas.MixedLemmas.HalfSolvable.SliceFilling
import Canon.Lemmas.MixedLemmas.HalfSolvable.SurfaceSolution
import Canon.Lemmas.MixedLemmas.Levine.Homomorphism

/-!
# Half-solvable knots are the algebraically slice knots: proof

A solution of level one half makes a Seifert form of the knot vanish on a direct summand of half
the rank, and a knot with such a form has a solution.  A solution also does this for every knot
that is topologically concordant to the given one.  So Levine's homomorphism is defined on the
topological concordance group, and the classes of these knots form its kernel.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

/-- **Half-solvable knots are the algebraically slice knots** (Cochran, Orr and Teichner).

Route: the equivalence is Remark 2 after the definition of solvability in Cochran, Orr and Teichner.
It quotes the folklore Theorem 1.1, that the condition of Levine on Seifert surfaces and the
condition of Cappell and Shaneson on solutions agree, and reads the second as the vanishing of their
surgery obstruction, after surgeries that make the fundamental group of the solution infinite cyclic
(Remark 4).  Departure: neither the obstruction nor these surgeries are used, and both implications
of the theorem are proved directly.  A solution makes a Seifert form vanish on a direct summand of
half the rank (`MixedLemmas.HalfSolvable.isAlgebraicallySlice`, and
`Knot.IsSolvable.isAlgebraicallySlice` for the second definition), as its classes are restricted to
the levels of a circle map of the zero surgery and read by rational duality.  This takes the place
of the three-manifold in the solution, bounded by the Seifert surface and disjoint from surfaces
that carry the isotropic classes, with which the source proves this direction again beside the
invariants of Casson and Gordon.  The covering of the commutator subgroup of the solution is the
infinite cyclic one, so both definitions of half-solvable knots come to the same
(`MixedLemmas.HalfSolvable.isHalfSolvable_of_isSolvable`).  A metaboliser gives a solution
(`Knot.IsAlgebraicallySlice.isSolvable_one`): the four-ball and the standard solid times the circle
glued along a band about the surface, with the pushed Seifert surfaces of the curves of the
metaboliser capped by meridian discs and the tori over the cores.

That topologically concordant knots are solvable together is Remark 1, by a solution glued to a
homology cobordism of the zero surgeries.  Departure: an exterior of the flat annulus is not formed.
The solution lies in a 4-manifold bounded by the 3-sphere, off a flat disc bounded by the second
knot (`FarTopology.CG.exists_sliceFilling`).  The argument on the levels of a circle map then makes
a Seifert form of this knot vanish as well, on the trace of its zero surgery off a flat sphere
(`MixedLemmas.HalfSolvable.isAlgebraicallySlice_of_isSliceDisc`).  For a topologically slice knot the
4-manifold is the ball (`FarTopology.CG.exists_sliceFilling_of_isTopologicallySliceKnot`).
So Levine's homomorphism (`MixedLemmas.Levine.existsUnique_hom`), which vanishes exactly on the
algebraically slice knots (`MixedLemmas.Levine.eq_zero_iff`), comes from the topological concordance
group (`Knot.IsTopologicalConcordanceGroup.existsUnique_addMonoidHom`). -/
theorem isSolvable_one_iff_isAlgebraicallySlice_proved :
    (∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (MixedLemmas.IsHalfSolvable K ↔ IsAlgebraicallySlice K) ∧
        (IsSolvable 1 K ↔ IsAlgebraicallySlice K)) ∧
    (∀ (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (k j : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i t, k (i, Circle.exp t) = K i t) → (∀ i t, j (i, Circle.exp t) = J i t) →
        TopologicallyConcordant k j →
          (MixedLemmas.IsHalfSolvable K ↔ MixedLemmas.IsHalfSolvable J)) ∧
    ∃ (G : Type) (_ : AddCommGroup G)
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G)
      (φ : G →+ AlgebraicConcordanceGroup)
      (C : Type) (_ : AddCommGroup C)
      (d : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → C)
      (ψ : C →+ AlgebraicConcordanceGroup),
      MixedLemmas.IsLevineHomomorphism c φ ∧ IsTopologicalConcordanceGroup C d ∧
        (∀ K, ψ (d K) = φ (c K)) ∧
        (ψ.ker : Set C) = d '' {K | MixedLemmas.IsHalfSolvable K} ∧
        ∀ K, IsAlgebraicallySlice K ↔ d K ∈ ψ.ker := by
  have hsolv : ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsSolvable 1 K ↔ IsAlgebraicallySlice K := fun K =>
    ⟨fun h => IsSolvable.isAlgebraicallySlice (n := 0) h, IsAlgebraicallySlice.isSolvable_one⟩
  have hhalf : ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      MixedLemmas.IsHalfSolvable K ↔ IsAlgebraicallySlice K := fun K =>
    ⟨MixedLemmas.HalfSolvable.isAlgebraicallySlice, fun h =>
      MixedLemmas.HalfSolvable.isHalfSolvable_of_isSolvable one_pos ((hsolv K).2 h)⟩
  have hconc : ∀ (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (k j : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i t, k (i, Circle.exp t) = K i t) → (∀ i t, j (i, Circle.exp t) = J i t) →
        TopologicallyConcordant k j → IsAlgebraicallySlice K → IsAlgebraicallySlice J := by
    intro K J k j hk hj h hK
    obtain ⟨T, W, _, i, Q, _, _, e, ι, D, hT, hi, hQ, _, ho, he, heb, hD, -, hι, hd, h1, h2⟩ :=
      FarTopology.CG.exists_sliceFilling ((hsolv K).2 hK) hk h
    exact MixedLemmas.HalfSolvable.isAlgebraicallySlice_of_isSliceDisc one_pos hT hi hQ ho he heb
      (range_eq_carrier hj ▸ hD) hι hd h1 h2
  obtain ⟨G, inst, c, hc⟩ := exists_isConcordanceGroup
  obtain ⟨φ, hφ, -⟩ := MixedLemmas.Levine.existsUnique_hom hc
  obtain ⟨C, inst', d, hd⟩ := exists_isTopologicalConcordanceGroup
  obtain ⟨ψ, hψ, -⟩ := hd.existsUnique_addMonoidHom (fun K => φ (c K))
    (fun K hK => by
      obtain ⟨J, T, W, _, i, Q, _, _, e, ι, D, hT, hi, hQ, _, ho, he, heb, hD, -, hι, hd, h1, h2⟩ :=
        FarTopology.CG.exists_sliceFilling_of_isTopologicallySliceKnot 1 hK
      exact (MixedLemmas.Levine.eq_zero_iff hφ K).2
        (MixedLemmas.HalfSolvable.isAlgebraicallySlice_of_isSliceDisc one_pos hT hi hQ ho he heb hD
          hι hd h1 h2))
    fun K₁ K₂ K h => by rw [hc.map_connectedSum _ _ _ h, map_add]
  have hker : ∀ K, IsAlgebraicallySlice K ↔ d K ∈ ψ.ker := fun K => by
    rw [AddMonoidHom.mem_ker, hψ]
    exact (MixedLemmas.Levine.eq_zero_iff hφ K).symm
  refine ⟨fun K => ⟨hhalf K, hsolv K⟩, fun K J k j hk hj h => ?_, G, inst, c, φ, C, inst', d, ψ,
    ⟨hc, hφ⟩, hd, hψ, ?_, hker⟩
  · rw [hhalf, hhalf]
    exact ⟨hconc K J k j hk hj h, hconc J K j k hj hk h.symm⟩
  · ext g
    obtain ⟨K, rfl⟩ := hd.surjective g
    refine (hker K).symm.trans ⟨fun h => ⟨K, (hhalf K).2 h, rfl⟩, ?_⟩
    rintro ⟨J, hJ, e⟩
    rw [hker, ← e]
    exact (hker J).1 ((hhalf J).1 hJ)

end Knot

end
