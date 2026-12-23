/-
The family of trajectories at a broken pair.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.DistinctClasses
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedPairPoints
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairVelocity
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryEnds
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryLevel

/-!
# The family at a broken pair

A broken pair of trajectories of index one of admissible data has a representative whose first
piece has lost a given small amount at the time zero.  The trajectories glued from it at long
lengths have index two, as the values of the pieces add, lose more than that amount, and their
velocities are bounded near each length and near those of the pieces on their windows.

## Main results

* `FarTopology.InstantonClosed.exists_normalised_piece`: the first piece.
* `FarTopology.InstantonClosed.exists_pairFamily`: the trajectories and their clauses.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- A trajectory between different connections loses drop. -/
theorem perturbedChernSimons_lt_of_ends_ne {α β : Form M} {A : ℝ → Form M}
    (h : InstantonFloer.Closed.IsFlowLine P π α β A) (hα : IsConnection α) (hβ : IsConnection β)
    (hne : α ≠ β) : perturbedChernSimons P π β < perturbedChernSimons P π α := by
  refine perturbedChernSimons_lt_of_ne_left h hα hβ ?_
  by_contra hcon
  push Not at hcon
  have := strictAnti_perturbedChernSimons h hne (zero_lt_one' ℝ)
  simp only [hcon, lt_self_iff_false] at this

variable [ConnectedSpace M] {f : Form M → ℝ} (hπ : IsAdmissible P π) (d : OrientationData P π)
  (hindexOne : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
    IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
      (HasIndexOne P π w ↔
        f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 1))
  {η : ℝ} (hη : 0 < η) (hquantum : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π,
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      η < perturbedChernSimons P π p - perturbedChernSimons P π q)

include hπ in
/-- The ends of a trajectory of index one of admissible data differ. -/
theorem ends_ne_of_mem_indexOneTrajectories {a b : IrreducibleCriticalClass P π}
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a b) :
    a ≠ b ∧ d.rep a ≠ gaugeTransform e h (d.rep b) := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => hπ.2.1 _ hA
  have hab := ne_of_mem_indexOneTrajectories d hδ hA
  exact ⟨hab, fun heq => hab (eq_of_gaugeTransform_rep_eq d hA.1 heq.symm).symm⟩

include hπ hindexOne hη hquantum in
/-- **The first piece of a broken pair, normalised**: a translate has lost `η` at the time
zero. -/
theorem exists_normalised_piece {a b : IrreducibleCriticalClass P π} {L : ℝ → Form M}
    {h : M → ℍ[ℝ]} (hL : (L, h) ∈ indexOneTrajectories d a b) :
    ∃ A : ℝ → Form M, (A, h) ∈ indexOneTrajectories d a b ∧
      translationOrbit A = translationOrbit L ∧
      perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (A 0) = η := by
  obtain ⟨hh, hflow, hone⟩ := hL
  have ha := rep_mem_criticalSet d a
  have hb := gaugeTransform_mem_criticalSet P π hh (rep_mem_criticalSet d b)
  have hlt := perturbedChernSimons_lt_of_ends_ne hflow ha.1 hb.1
    (ends_ne_of_mem_indexOneTrajectories hπ d ⟨hh, hflow, hone⟩).2
  obtain ⟨t, ht, -⟩ :=
    existsUnique_time_lostDrop hflow ha.1 hb.1 hη (hquantum _ ha _ hb hlt)
  have hA := isFlowLine_translate hflow ha.1 hb.1 t
  have hirr := isIrreducible_gaugeTransform (isIrreducible_rep d b) hh
  refine ⟨fun s => L (s + t), ⟨hh, hA, ?_⟩, ?_, ?_⟩
  · exact (hindexOne _ ha (isIrreducible_rep d a) _ hb hirr _ hA).2
      ((hindexOne _ ha (isIrreducible_rep d a) _ hb hirr _ hflow).1 hone)
  · ext A'
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r + t, funext fun s => by simp [add_assoc]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r - t, funext fun s => congrArg L (by ring)⟩
  · simpa using ht

variable (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hindexTwo : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
    IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
      (IsIndexTwoTrajectory P π p q w ↔
        f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 2))

include hπ hindexOne hquantum hinv hindexTwo in
/-- **The family at a broken pair.**  Trajectories glued from a broken pair whose first piece is
`A`, as `exists_gluedPairPoints` gives them, are trajectories of index two to the class of the
end which lose more than `η`, with velocities bounded near each length and near those of the
pieces on windows about `0` and `2 T`. -/
theorem exists_pairFamily {a b c : IrreducibleCriticalClass P π} {A B : ℝ → Form M}
    {h k' : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a b)
    (hB : (B, k') ∈ indexOneTrajectories d b c) :
    ∃ (δ T₁ R L₀ : ℝ) (ρ : ℝ → ℝ) (v : ℝ → PairPath M) (u : ℝ → ℝ → M → ℍ[ℝ])
      (g : ℝ → M → ℍ[ℝ]) (W : ℝ → ℝ → Form M) (Z P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])),
      0 < δ ∧ 2 ≤ T₁ ∧ Tendsto ρ atTop (𝓝 0) ∧ (∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K) ∧
      ContinuousOn Z (Ici T₁) ∧
      (∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e h (d.rep b)) A
        (fun s => gaugeTransform e h (B s)) T (t - T) i x) ∧
      (∀ T Δ z, ‖P₀ (T + Δ) z - P₀ T z‖ ≤ L₀ * |Δ|) ∧
      (∀ T, T₁ ≤ T → g T ∈ gaugeGroup M ∧
        IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e (g T) (d.rep c)) (pathForm (Z T)) ∧
        η < perturbedChernSimons P π (d.rep a) -
          perturbedChernSimons P π (gaugeTransform e (g T) (d.rep c)) ∧
        pathForm (Z T) = W T ∧
        (∀ t, W T t = gaugeTransform e (u T t) (preglue (gaugeTransform e h (d.rep b)) A
          (fun s => gaugeTransform e h (B s)) T (t - T) + (v T t).2)) ∧
        IsSmoothFamily (fun t => (v T t).1) ∧ (∀ t x, ((v T t).1 x).re = 0) ∧
        IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
        (∀ t x, HasDerivAt (fun s => u T s x) (-(v T t).1 x * u T t x) t) ∧
        (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
        ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0)) ∧
      (∀ T, T₁ ≤ T → v T ∈ sections e ∧
        (∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧ ‖(v T t).2 i x‖ ≤ ρ T ∧
            ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ ρ T) ∧
        (∀ t i x, ‖(v T t).2 i x‖ ≤ R * Real.exp (-δ * |t|) ∧
          ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ R * Real.exp (-δ * |t|)) ∧
        ∀ T' ∈ Icc T (T + 1), ∀ t x,
          ‖(v T t).1 x - (v T' t).1 x‖ ≤ ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T' t).1 x‖ ≤
              ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
            ‖(v T t).2 i x - (v T' t).2 i x‖ ≤ ρ T * |T - T'| ∧
            ∀ k, ‖e.deriv k ((v T t).2 i) x - e.deriv k ((v T' t).2 i) x‖ ≤ ρ T * |T - T'|) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖Z T z - P₀ T z‖ ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ z,
        ‖(Z (T + Δ) z - P₀ (T + Δ) z) - (Z T z - P₀ T z)‖ ≤ ε * Δ) ∧
      (∀ T₀ ∈ Ici T₁, ∀ t, ∃ V : ℝ, ∀ᶠ T in 𝓝[Ici T₁] T₀, ∀ i y,
        ‖vectorField P π (pathForm (Z T) t) i y‖ ≤ V) ∧
      (∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
        ‖vectorField P π (pathForm (Z T) t) i y - vectorField P π (A t) i y‖ ≤ ε) ∧
      ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i y,
        ‖vectorField P π (pathForm (Z T) (2 * T + t)) i y -
          vectorField P π (gaugeTransform e h (B t)) i y‖ ≤ ε := by
  obtain ⟨hh, hflowA, honeA⟩ := hA
  obtain ⟨hk, hflowB, honeB⟩ := hB
  set β := gaugeTransform e h (d.rep b)
  set γ := gaugeTransform e h (gaugeTransform e k' (d.rep c))
  set hk' := mul_mem_gaugeGroup hk hh
  have ha := rep_mem_criticalSet d a
  have hb := rep_mem_criticalSet d b
  have hc := rep_mem_criticalSet d c
  have hai := isIrreducible_rep d a
  have hβ : β ∈ criticalSet P π := gaugeTransform_mem_criticalSet P π hh hb
  have hβi : IsIrreducible e β := isIrreducible_gaugeTransform (isIrreducible_rep d b) hh
  have hc' := gaugeTransform_mem_criticalSet P π hk hc
  have hc'i := isIrreducible_gaugeTransform (isIrreducible_rep d c) hk
  have hγ : γ ∈ criticalSet P π := gaugeTransform_mem_criticalSet P π hh hc'
  have hγi : IsIrreducible e γ := isIrreducible_gaugeTransform hc'i hh
  have hflowL : InstantonFloer.Closed.IsFlowLine P π β γ fun s => gaugeTransform e h (B s) :=
    isFlowLine_gaugeTransform hh hb.1 hc'.1 hflowB
  -- the values of the pieces
  have hdrops : perturbedChernSimons P π β - perturbedChernSimons P π γ =
      perturbedChernSimons P π (d.rep b) -
        perturbedChernSimons P π (gaugeTransform e k' (d.rep c)) := by
    simp only [β, γ]
    rw [perturbedChernSimons_gaugeTransform P π hb.1 hh,
      perturbedChernSimons_gaugeTransform P π hc'.1 hh]
    ring
  have hvA := (hindexOne _ ha hai _ hβ hβi A hflowA).1 honeA
  have hvB := (hindexOne _ hb (isIrreducible_rep d b) _ hc' hc'i B hflowB).1 honeB
  have honeL : HasIndexOne P π fun s => gaugeTransform e h (B s) :=
    (hindexOne _ hβ hβi _ hγ hγi _ hflowL).2 (by
      rw [hdrops]
      simp only [β, γ, hinv h hh _ hb.1, hinv h hh _ hc'.1]
      exact hvB)
  -- the drops of the pieces
  have hltA := perturbedChernSimons_lt_of_ends_ne hflowA ha.1 hβ.1
    (ends_ne_of_mem_indexOneTrajectories hπ d ⟨hh, hflowA, honeA⟩).2
  have hltB := perturbedChernSimons_lt_of_ends_ne hflowB hb.1 hc'.1
    (ends_ne_of_mem_indexOneTrajectories hπ d ⟨hk, hflowB, honeB⟩).2
  obtain ⟨H, hf, hcd⟩ := exists_constantData P π
  obtain ⟨δ, T₁, R, L₀, ρ, v, u, g, W, Z, P₀, hδ, hT₁, hρ, hρK, hZ, hP, hlip, -, hW, hv, -, -,
      hEP, hslow⟩ :=
    exists_gluedPairPoints hf hcd hflowA hflowL ha.1 hβ.1 hγ
      (hπ.2.2 _ ha _ hβ A hflowA) honeA (hπ.2.2 _ hβ _ hγ _ hflowL) honeL
      (injective_hessianEnd_of_isNondegenerate ha.1 hai (hπ.2.1 _ ha))
      (injective_hessianEnd_of_isNondegenerate hβ.1 hβi (hπ.2.1 _ hβ))
      (injective_hessianEnd_of_isNondegenerate hγ.1 hγi (hπ.2.1 _ hγ))
  have hZW : ∀ T, T₁ ≤ T → pathForm (Z T) = W T := fun T hT =>
    funext fun t => funext fun i => funext fun x => (hW T hT).2.2.2.1 t x i
  have hg' : ∀ T, T₁ ≤ T → (fun x => k' x * h x * g T x) ∈ gaugeGroup M ∧
      gaugeTransform e (fun x => k' x * h x * g T x) (d.rep c) =
        gaugeTransform e (g T) γ := fun T hT => by
    refine ⟨mul_mem_gaugeGroup hk' (hW T hT).1, ?_⟩
    rw [gaugeTransform_mul e hk' (hW T hT).1, gaugeTransform_mul e hk hh]
  have hfγ : f γ = f (d.rep c) := by
    simp only [γ]
    rw [hinv h hh _ hc'.1, hinv k' hk _ hc.1]
  refine ⟨δ, T₁, R, L₀, ρ, v, u, fun T x => k' x * h x * g T x, W, Z, P₀, hδ, hT₁, hρ, hρK, hZ,
    hP, hlip, fun T hT => ?_, hv, hEP, hslow, fun T hT t => ?_, fun K ε hε => ?_,
    fun K ε hε => ?_⟩
  · obtain ⟨hgT, hflowT, hcs, -, hrest⟩ := hW T hT
    obtain ⟨hg'', hend⟩ := hg' T hT
    refine ⟨hg'', ?_, ?_, hZW T hT, hrest⟩
    · rw [hend, hZW T hT]
      refine (hindexTwo _ ha hai _ (gaugeTransform_mem_criticalSet P π hgT hγ)
        (isIrreducible_gaugeTransform hγi hgT) _ hflowT).2 ?_
      rw [hinv _ hgT _ hγ.1, hcs]
      rw [hinv k' hk _ hc.1, ← hdrops] at hvB
      simp only [β] at hvA
      rw [hinv h hh _ hb.1] at hvA
      linarith [hfγ]
    · rw [hend, hcs]
      linarith [hquantum _ ha _ hβ hltA]
  all_goals have hu : ∀ T, T₁ ≤ T → _ := fun T hT => (hW T hT).2.2.2.2.2
  · obtain ⟨V, hV⟩ := exists_bound_vectorField_pair (β := β) (u := u) hflowA hflowL hβ.1 hδ hρK
      (fun T hT => (hv T hT).1) (fun T hT => (hv T hT).2.1) (fun T hT => (hv T hT).2.2.2) hu
      (fun T hT => (hW T hT).2.2.2.2.1) hT t
    refine ⟨V, ?_⟩
    filter_upwards [hV, self_mem_nhdsWithin] with T' h hT'
    rw [hZW T' hT']
    exact h
  · filter_upwards [eventually_vectorField_pair_left (β := β) (u := u) hflowA hflowL hβ.1 hδ hρ
      hρK (fun T hT => (hv T hT).1) (fun T hT => (hv T hT).2.1) (fun T hT => (hv T hT).2.2.2) hu
      (fun T hT => (hW T hT).2.2.2.2.1) K hε, eventually_ge_atTop T₁] with T h hT
    rw [hZW T hT]
    exact h
  · filter_upwards [eventually_vectorField_pair_right (β := β) (u := u) hflowA hflowL hβ.1 hδ hρ
      hρK (fun T hT => (hv T hT).1) (fun T hT => (hv T hT).2.1) (fun T hT => (hv T hT).2.2.2) hu
      (fun T hT => (hW T hT).2.2.2.2.1) K hε, eventually_ge_atTop T₁] with T h hT
    rw [hZW T hT]
    exact h

end FarTopology.InstantonClosed

end
