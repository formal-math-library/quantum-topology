import Canon.AlgebraicTopology.Spectrum.Orthogonal.Examples
import Canon.Lemmas.ComplementaryLemmas.InvertedRing.Exists
import Canon.Lemmas.ComplementaryLemmas.InvertedRing.RealKTheory
import Canon.Lemmas.FurtherTheory.StolzTeichner.LoopClass

/-!
# Periodic real K-theory exists

For every choice of a map that represents the Bott class there is a ring spectrum `ko[1/β]`.  The map
may start at any level, also at level one.
-/

namespace ComplementaryLemmas.PeriodicRealKTheory

variable {K : ConnectiveKTheory} {ko : OrthogonalRingSpectrum.{0}} {c : K.Complexification ko}
  {u : K.BottRepresentative} (G : c.RealBottElements u)

/-- Every Bott class of connective real K-theory can be inverted. -/
theorem nonempty_periodic : Nonempty (PeriodicRealKTheory G) := by
  have hA (n : ℕ) : WeakHausdorffSpace.{0} (ko.X n) := by
    have := t2Space_real c n
    exact ⟨fun K f => (isCompact_range f.continuous).isClosed⟩
  let S := invertedRingSpectrum
    (isCentralLoop_of_isCentralPoint fun s => isCentralPoint_real c (G.beta s)) hA
  let j (p : ℕ) (y : ko.X p) : GenLoop (Fin ((8 + G.betaLevel) * p))
      (ko.X (G.betaLevel * p + p)) (ko.base (G.betaLevel * p + p)) :=
    ⟨⟨fun s => ko.μ (G.betaLevel * p) p _ rfl (ko.powLoop G.beta p s) y,
      (ko.continuous_μ _ _ _ rfl).comp
        ((ko.powLoop G.beta p).1.continuous.prodMk continuous_const)⟩, fun s hs =>
      (congrArg (fun z => ko.μ (G.betaLevel * p) p _ rfl z y) ((ko.powLoop G.beta p).2 s hs)).trans
        (ko.μ_base _ _ _ _ (ko.base _) y).1⟩
  exact ⟨{ S with
    j := fun p y => (S.level p).symm (j p y)
    level_j := fun p y s => congrArg (fun f => f s) ((S.level p).apply_symm_apply (j p y)) }⟩

/-- From level two on, the class of a map `S^{k+e} → X_e` is its class in the colimit of the homotopy
groups. -/
theorem stableClass_eq_naiveClass (X : OrthogonalSpectrum.{0}) (k : ℕ) {e : ℕ} (he : 2 ≤ e)
    (p : GenLoop (Fin (k + e)) (X.X e) (X.base e)) :
    X.stableClass k p = X.naiveClass k (by omega) (by omega) ⟦p⟧ :=
  (FurtherTheory.naiveClass_stabMap X k (by omega) (by omega) _ _ ⟦X.suspendLoop p⟧).trans
    (FurtherTheory.naiveClass_stabMap X k (by omega) (by omega) _ _ ⟦p⟧)

/-- **A map `S⁹ → ko₁`** that represents the Bott class can be inverted. -/
theorem exists_periodic_of_level_one (b : GenLoop (Fin 9) (ko.X 1) (ko.base 1))
    (h : OrthogonalSpectrum.stableClass K.toMatrixGroupSpectrum 8 (e := 1) (c.mapLoop b) =
      OrthogonalSpectrum.stableClass K.toMatrixGroupSpectrum 8 (c.mapLoop G.beta)) :
    ∃ G' : c.RealBottElements u, (⟨G'.betaLevel, G'.beta⟩ :
      Σ e, GenLoop (Fin (8 + e)) (ko.X e) (ko.base e)) = ⟨1, b⟩ ∧
        Nonempty (PeriodicRealKTheory G') :=
  ⟨{ G with betaLevel := 1, beta := b, map_beta := h.trans G.map_beta }, rfl, nonempty_periodic _⟩

end ComplementaryLemmas.PeriodicRealKTheory
