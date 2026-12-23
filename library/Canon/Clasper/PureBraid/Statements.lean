/-
Statement of Habiro's characterisation of `C_k`-equivalence by pure braid commutators.
-/
import Canon.Clasper.PureBraidEquivalence
import Canon.Clasper.CMove
import Canon.Manifold3.Oriented

open scoped Manifold ContDiff

namespace Clasper

namespace Link

/-- **Habiro, Theorem 5.12.** Let `M` be a nonempty connected oriented 3-manifold, that is, a
nonempty connected smooth manifold with a structure `T` of an oriented 3-manifold, and let
`k ≥ 1`.  Two links in `M` of the same pattern are `C_k`-equivalent if and only if they are
`P'_k`-equivalent: the links being regarded up to ambient isotopy, one is obtained from the
other by the insertion, inside an embedded cylinder meeting the first link in trivial strands,
of a pure braid from the `k`-th term of the lower central series of a pure braid group.

Catalogue: qt-thm-characterization-of-ck-equivalence-by-pure-braid-commutators
First proved or stated (we believe): Habiro (2000), Claspers and finite type invariants of links. -/
theorem cEquivalent_iff_pEquivalent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M] [ConnectedSpace M]
    (T : Manifold3.Oriented I M) {a c : ℕ} {P : Fin a × Bool → M} (γ γ' : Link I M P c) {k : ℕ}
    (hk : 1 ≤ k) :
    γ.CEquivalent T.orientation k γ' ↔ γ.PEquivalentUpToIsotopy k γ' := sorry

end Link

end Clasper
