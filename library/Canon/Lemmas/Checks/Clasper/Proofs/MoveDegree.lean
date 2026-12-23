import Canon.Clasper.PureBraid.Proofs

/-!
# `C_k`-equivalence becomes finer as the degree grows

For `1 ≤ k ≤ l`, links in a connected manifold that are `C_l`-equivalent are `C_k`-equivalent: the
last part of Proposition 3.7 of Habiro's *Claspers and finite type invariants of links*. This
follows from the description of `C_k`-equivalence by pure braids in the `k`-th term of the lower
central series. The first part, that a single `C_l`-move is a single `C_k`-move, is not treated.
-/

open scoped Manifold ContDiff

namespace Checks.CMove

open Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Nonempty M] [ConnectedSpace M] {a c : ℕ} {P : Fin a × Bool → M}
  {γ γ' : Link I M P c} {k l : ℕ}

/-- For `1 ≤ k ≤ l`, `C_l`-equivalent links are `C_k`-equivalent. -/
theorem cEquivalent_of_le (T : Manifold3.Oriented I M) (hk : 1 ≤ k) (hkl : k ≤ l)
    (h : γ.CEquivalent T.orientation l γ') : γ.CEquivalent T.orientation k γ' := by
  obtain ⟨hE, n, b, hb, hγ⟩ :=
    (Link.cEquivalent_iff_pEquivalent_proved T γ γ' (hk.trans hkl)).1 h
  exact (Link.cEquivalent_iff_pEquivalent_proved T γ γ' hk).2 ⟨hE, n, b,
    (Braid.PureBraidGroup n).lowerCentralSeries_antitone (Nat.sub_le_sub_right hkl 1) hb, hγ⟩

/-- For `1 ≤ k ≤ l`, links related by a `C_l`-move are `C_k`-equivalent. -/
theorem cEquivalent_of_isCMove (T : Manifold3.Oriented I M) (hk : 1 ≤ k) (hkl : k ≤ l)
    (h : γ.IsCMove T.orientation l γ') : γ.CEquivalent T.orientation k γ' :=
  cEquivalent_of_le T hk hkl (Relation.EqvGen.rel _ _ (Or.inl h))

end Checks.CMove
