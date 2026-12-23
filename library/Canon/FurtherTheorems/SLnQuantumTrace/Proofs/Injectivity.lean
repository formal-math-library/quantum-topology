/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.Vanishing
import Canon.Lemmas.FurtherTheorems.SLnInjective.Kernel
import Canon.Lemmas.FurtherTheorems.SLnInjective.TraceHighest
import Canon.FurtherTheorems.SLnQuantumTrace.Statements
import Canon.QuantumTrace.SLn.Trace.Proofs

/-!
# Injectivity of the `SLₙ` quantum trace for `n ≤ 3`: proof

A quantum trace kills the bad arcs, so it is defined on the reduced skein algebra.  There it is
injective because it is so on the combinations of webs with highest states.
-/

open scoped Manifold ContDiff
open Skein FurtherTheorems.SLnInjective

universe u v t

namespace FurtherTheorems.SLnQuantumTrace

/-- **Injectivity of the quantum trace for `n ≤ 3`**, proof of
`FurtherTheorems.SLnQuantumTrace.slnQuantumTrace_injective`.

Route: the plan of Lê and Yu for `n = 3`.  Quantum traces exist by `exists_slnQuantumTrace_proved`.
An element of the reduced algebra becomes a combination of webs with highest states when it is
multiplied by corner arcs (`FurtherTheorems.SLnInjective.injective_of_highest`), and on these the trace
is injective, as the leading terms of the traces of standard webs are independent.  Departures: the
source cites a basis of these webs from Frohman and Sikora, its coordinates from Douglas and Sun and
the leading terms from Kim.  Here standard webs only span, modulo webs with fewer points on the
edges (`FurtherTheorems.SLnInjective.mk_mem_sup_three`); the leading terms are those of products of
arcs and tripods in one triangle (`FurtherTheorems.SLnInjective.exists_pieceProducts`), and
`FurtherTheorems.SLnInjective.eq_zero_of_trace_of_standard` compares the two by their numbers.  The
case `n = 2`, for which the source cites Costantino and Lê, has the same proof
(`FurtherTheorems.SLnInjective.eq_zero_of_trace_two`). -/
theorem slnQuantumTrace_injective_proved {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 3) {R : Type*}
    [CommRing R] [IsDomain R] (w : Rˣ) :
    (∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n),
      IsSLnQuantumTrace n w Tr) ∧
    ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n),
      IsSLnQuantumTrace n w Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
        (h : lam.IsSmooth (𝓡∂ 2) o), Surface.IsPuncturedBordered o →
        ((𝓡∂ 2).boundary S = ∅ → Function.Injective (Tr S o F E lam h)) ∧
        ∃ TrR : ReducedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n,
          TrR.comp (ReducedSLnSkein.ofStated n o R (w ^ n)) = Tr S o F E lam h ∧
            Function.Injective TrR := by
  refine ⟨(exists_slnQuantumTrace_proved hn w).2, fun Tr hTr S _ _ _ o F E _ lam h _ => ?_⟩
  -- combinations of webs with highest states
  have h0 : ∀ x ∈ Submodule.span R (StatedSLnSkein.mk o R (w ^ n) '' {W | HasHighestStates W}),
      Tr S o F E lam h x = 0 → x = 0 := by
    obtain rfl | rfl : n = 2 ∨ n = 3 := by omega
    exacts [fun _ => eq_zero_of_trace_two hTr h, fun _ => eq_zero_of_trace_three hTr h]
  obtain ⟨φ, hφ⟩ := exists_reduced_trace hn hTr h
  exact ⟨fun hb => (injective_iff_map_eq_zero _).2 fun x =>
    h0 x (by rw [span_highest_eq_top hb]; exact Submodule.mem_top), φ,
      AlgHom.ext fun x => hφ x,
      injective_of_highest h hn hn' φ fun y hy h1 => h0 y hy ((hφ y).symm.trans h1)⟩

end FurtherTheorems.SLnQuantumTrace
