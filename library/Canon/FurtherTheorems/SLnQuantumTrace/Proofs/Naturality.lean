/-
Naturality of Lê and Yu's SLn quantum trace under change of ideal triangulation: proof.
-/
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.SquarePair
import Canon.Lemmas.FurtherTheorems.SLnNaturality.BalancedTrace
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FaceLattice
import Canon.Lemmas.FurtherTheorems.SLnNaturality.Proofs.FaceIsotopic
import Canon.Lemmas.QuantumTrace.HiattChange.Connected
import Canon.FurtherTheorems.SLnQuantumTrace.Statements
import Canon.QuantumTrace.SLn.Trace.Proofs

/-!
# Naturality of the `SLₙ` quantum trace: proof

Two smooth ideal triangulations of a surface are joined by diagonal exchanges and by isotopies that
carry faces to faces.  Each step gives an isomorphism of the fractions of the balanced algebras that
intertwines the quantum traces, and a choice of such isomorphisms from one triangulation to all
others makes them functorial.
-/

open scoped Manifold ContDiff
open Surface Skein OreLocalization FurtherTheorems.SLnNaturality SLnTriangle

universe u v t

namespace FurtherTheorems.SLnQuantumTrace

section Chain

variable {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {F : Type v} {E : Type t} [Fintype F]

/-- **The quantum traces of two ideal triangulations are intertwined** by an isomorphism of the
fractions of the balanced algebras. -/
theorem exists_fraction_algEquiv_of_isSmooth (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr)
    {lam lam' : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o) :
    ∃ ψ : BalancedFraction w lam' n ≃ₐ[R] BalancedFraction w lam n, ∀ x,
      ψ (numeratorRingHom ⟨Tr S o F E lam' h' x, trace_mem_balanced hn hTr h' x⟩) =
        numeratorRingHom ⟨Tr S o F E lam h x, trace_mem_balanced hn hTr h x⟩ := by
  classical
  have hc := IdealTriangulation.isFaceMoveChain_isSmooth_of_connected.{u, v, t}
    (fun S' _ _ _ _ o' F' E' _ _ _ h h' => h.isFaceMoveChain_of_connectedSpace h') o h h'
  induction hc with
  | exchange T f₁ k₁ f₂ k₂ hf hd _ _ =>
    obtain ⟨ψ, hψ⟩ := exists_balancedFraction_algEquiv (R := R) (lam' := T.diagonalExchange hf hd)
      w hn hf hd (DiagonalExchange.flipSide_eq k₁ k₂ T.side hf)
    exact ⟨ψ, fun x => hψ _ _
      (QuantumTraceNaturality.trace_pair_mem_adjoin_flipPairs hn hTr hf hd h h' x)⟩
  | reindex T T' σ τ r _ _ hiso =>
    obtain ⟨ε, hε⟩ := exists_balanced_algEquiv_relabel (R := R) (n := n) w hiso.1
    exact ⟨congrAlgEquiv ε, fun x => (congrAlgEquiv_numeratorHom ε _).trans
      (congrArg _ (hε _ _ (toFaceTorus_trace_of_isFaceIsotopic hn hTr h h' hiso x)))⟩
  | trans T T' T'' hc hc' ih ih' =>
    obtain ⟨ψ, hψ⟩ := ih h hc.right
    obtain ⟨ψ', hψ'⟩ := ih' hc.right h'
    exact ⟨ψ'.trans ψ, fun x => (congrArg ψ (hψ' x)).trans (hψ x)⟩

end Chain

/-- **Naturality of the quantum trace under change of ideal triangulation**, proof of
`FurtherTheorems.SLnQuantumTrace.slnQuantumTrace_naturality`.

Route: the plan of Lê and Yu, who treat one exchange of a diagonal in the square of that diagonal,
and then chains of exchanges. Quantum traces exist by `exists_slnQuantumTrace_proved`. That
exchanges join any two triangulations, which is cited from Penner, is
`Surface.IdealTriangulation.IsSmooth.isFaceMoveChain_of_connectedSpace`. Departures: the source
compares the trace of the square with a second one, whose values lie in another quantum torus. Here
the isomorphism sends the quantum minors of the matrices of arcs in the square, among which is a
basis of its torus, to the minors after a quarter turn
(`FurtherTheorems.SLnNaturality.exists_balancedFraction_algEquiv`), and the traces are compared on arcs
that generate the skein algebra (`QuantumTraceNaturality.trace_pair_mem_adjoin_flipPairs`). No
relations between chains of exchanges are used, since all isomorphisms are composed of those onto
one fixed triangulation. Isotopic triangulations count as different here, so the chains have steps
of a second kind (`FurtherTheorems.SLnNaturality.toFaceTorus_trace_of_isFaceIsotopic`). -/
theorem slnQuantumTrace_naturality_proved {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] [IsDomain R]
    (w : Rˣ) :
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
        (F : Type v) (E : Type t) [Fintype F],
        Surface.IsPuncturedBordered o → (𝓡∂ 2).boundary S = ∅ →
        (∀ lam : Surface.IdealTriangulation S F E, lam.IsSmooth (𝓡∂ 2) o →
          ∃ Q : (lam.smallVertices n → ℤ) →+ (lam.smallVertices n → ℤ) →+ ℤ,
            (∀ a, Q a a = 0) ∧ Nonempty (balanced w lam n ≃ₐ[R] QuantumTorus R w Q)) ∧
        ∃ (hb : ∀ (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
            (x : StatedSLnSkein n o R (w ^ n)), Tr S o F E lam h x ∈ balanced w lam n)
          (Ψ : ∀ lam lam' : Surface.IdealTriangulation S F E,
            lam.IsSmooth (𝓡∂ 2) o → lam'.IsSmooth (𝓡∂ 2) o →
              (BalancedFraction w lam' n ≃ₐ[R] BalancedFraction w lam n)),
          (∀ lam lam' h h' x,
            Ψ lam lam' h h' (OreLocalization.numeratorRingHom
                ⟨Tr S o F E lam' h' x, hb lam' h' x⟩) =
              OreLocalization.numeratorRingHom ⟨Tr S o F E lam h x, hb lam h x⟩) ∧
          (∀ lam h, Ψ lam lam h h = AlgEquiv.refl) ∧
          ∀ lam lam' lam'' h h' h'',
            (Ψ lam' lam'' h' h'').trans (Ψ lam lam' h h') = Ψ lam lam'' h h'' := by
  refine ⟨(exists_slnQuantumTrace_proved hn w).2, fun Tr hTr S _ _ _ o F E _ _ hbd => ?_⟩
  have := ModelWithCorners.Boundaryless.of_boundary_eq_empty hbd
  refine ⟨fun lam _ => exists_balanced_algEquiv lam (by omega),
    fun lam h x => trace_mem_balanced hn hTr h x, ?_⟩
  by_cases hS : ∃ lam₀ : IdealTriangulation S F E, lam₀.IsSmooth (𝓡∂ 2) o
  · obtain ⟨lam₀, h₀⟩ := hS
    choose Φ hΦ using fun (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) =>
      exists_fraction_algEquiv_of_isSmooth hn hTr h h₀
    refine ⟨fun lam lam' h h' => (Φ lam' h').symm.trans (Φ lam h), fun lam lam' h h' x => ?_,
      fun lam h => (Φ lam h).symm_trans_self, fun lam lam' lam'' h h' h'' => ?_⟩
    · rw [AlgEquiv.trans_apply, ← hΦ lam' h', AlgEquiv.symm_apply_apply, hΦ]
    · ext x
      simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  · exact ⟨fun lam _ h => (hS ⟨lam, h⟩).elim, fun lam _ h => (hS ⟨lam, h⟩).elim,
      fun lam h => (hS ⟨lam, h⟩).elim, fun lam _ _ h => (hS ⟨lam, h⟩).elim⟩

end FurtherTheorems.SLnQuantumTrace
