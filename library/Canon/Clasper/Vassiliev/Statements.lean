/-
Statement of Habiro's Corollary 6.8: links that are `C_{k+1}`-equivalent are `V_k`-equivalent.
-/
import Canon.Clasper.Vassiliev
import Canon.Clasper.CMove
import Canon.Manifold3.Oriented

open scoped Manifold ContDiff

namespace Clasper

namespace Link

/-- **Habiro, Corollary 6.8.** Let `M` be an oriented 3-manifold, possibly with boundary, that is
a smooth manifold with a structure `T` of an oriented 3-manifold, and let `k ≥ 0`.  If two links
in `M` of the same pattern are `C_{k+1}`-equivalent, then they are `V_k`-equivalent: the
difference of their classes lies in the `(k + 1)`-st term of the Vassiliev–Goussarov filtration.

Catalogue: qt-cor-ck-1-equivalence-implies-vk-equivalence
First proved or stated (we believe): Habiro (2000), Claspers and finite type invariants of links; Goussarov (2000), Variations of knotted graphs. The geometric technique of n-equivalence [for his own moves]; Stanford (1996), Braid commutators and Vassiliev invariants [for pure braid commutators]. -/
theorem CEquivalent.vEquivalent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (T : Manifold3.Oriented I M)
    {a c : ℕ} {P : Fin a × Bool → M} {γ γ' : Link I M P c} (k : ℕ)
    (h : γ.CEquivalent T.orientation (k + 1) γ') : γ.VEquivalent T.orientation k γ' := sorry

end Link

end Clasper
