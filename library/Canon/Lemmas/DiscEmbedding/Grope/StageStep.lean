import Canon.Lemmas.DiscEmbedding.Grope.BalancedSelf
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Moves
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleDiscs
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleStage

/-!
# One stage from discs with dual tori

Oriented discs with dual tori are first moved by finitely many finger moves, after which they are
negligible and still have dual tori; then the tori are tubed in at the double points and the
stages are negligible too. The dual tori are kept: low enough they meet the stages as they meet the
discs.

## Main results

* `DiscEmbedding.DualTori.exists_isNegligible_moved`: negligible discs on the same rims.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  [T2Space M] [LocallyPathConnectedSpace M] {ι : Type*} [Finite ι]
  {D : PlumbedDiscs J M ι} {X : Set M}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation J M}

/-- **Discs with dual tori become negligible by finger moves**, which keep what lies near the rims
and the dual tori; a single disc stays balanced. -/
theorem DualTori.exists_isNegligible_moved (DT : DualTori J X D)
    (hdim : Module.finrank ℝ EM = 4) (hD : D.PreservesOrientation ν o) (hXc : IsClosed X)
    (hX : D.AttachedTo X) (hc : IsPathConnected (J.interior M \ X)) :
    ∃ (D' : PlumbedDiscs J M ι) (K : Set M), IsCompact K ∧ K ⊆ J.interior M \ X ∧
      D.IsMovedIn D' K ∧ D'.AttachedTo X ∧ D'.PreservesOrientation ν o ∧
      Nonempty (DualTori J X D') ∧ (Subsingleton ι → D.IsBalancedSelf → D'.IsBalancedSelf) ∧
      IsNegligible (J.interior M \ X) D'.support := by
  have hYo : IsOpen (J.interior M \ X) := (J.isOpen_interior (n := ∞) (by simp)).sdiff hXc
  have hS : IsPathConnected ((J.interior M \ X) \ D.support) :=
    D.isPathConnected_diff_support_of_isOpen hYo hX.rim_notMem hc
  obtain ⟨y₀, hy₀, -⟩ := id hS
  obtain ⟨x, F, hx, hF, hneg⟩ := DT.exists_meridianClasses hXc hX hc ⟨y₀, hy₀⟩
  obtain ⟨D', K, hK, hKY, hxK, hmove, hD', hcount, -, -, y', φ, -, hkeep, hcomm⟩ :=
    PlumbedDiscs.exists_fingerMoves hdim hD hYo sdiff_subset hS x hx finite_empty
      F.finite_toSet (fun a ha => hF a ha)
  have hKY' : K ⊆ J.interior M \ X := hKY.trans sdiff_subset
  have hKX : Disjoint K X := disjoint_left.2 fun z hz => (hKY' hz).2
  exact ⟨D', K, hK, hKY', hmove, hmove.attachedTo hKX hX, hD',
    DT.nonempty_of_isMovedIn hmove hK hKY',
    fun h hb => have := h; hb.of_selfCount_eq hcount,
    hneg hmove hK.isClosed hKX hxK φ hkeep fun a ha b hb => hcomm a ha b hb⟩

end DiscEmbedding
