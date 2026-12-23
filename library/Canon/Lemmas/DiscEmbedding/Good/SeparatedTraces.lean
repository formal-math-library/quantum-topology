/-
Discs whose traces in an open set become negligible there.
-/
import Canon.Lemmas.DiscEmbedding.Good.SelfNegligible
import Canon.Lemmas.DiscEmbedding.Grope.Slide.Strip
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Negligible traces

Plumbed discs with rims in a closed set `X` meet an open set `U` in connected traces and `X` in
finitely many points of the open discs.  If they have dual tori in `U \ X`, finger moves inside a
compact subset of `U \ X` make them negligible there, and keep the traces, the points in `X` and
the dual tori.

## Main results

* `DiscEmbedding.PlumbedDiscs.IsMovedIn.crossing_notMem`: no new double point in `X`.
* `DiscEmbedding.DualTori.exists_negligible_traces`: the finger moves.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D D' : PlumbedDiscs J M ι} {X U K : Set M}

namespace PlumbedDiscs

/-- The set of preimages in the open disc `i` of the points of `Y`. -/
theorem isOpen_trace (D : PlumbedDiscs J M ι) {Y : Set M} (hY : IsOpen Y) (i : ι) :
    IsOpen {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ Y} := by
  have hc : ContinuousOn (fun x : ℂ => D.toFun i (x, 0)) (ball (0 : ℂ) 1) :=
    (D.contMDiffOn i).continuousOn.comp (by fun_prop) fun x hx =>
      ⟨ball_subset_ball one_le_two hx, mem_ball_self D.radius_pos⟩
  convert hc.isOpen_inter_preimage isOpen_ball hY using 1
  ext x
  simp

/-- A trace less finitely many points is preconnected. -/
theorem isPreconnected_trace_diff (D : PlumbedDiscs J M ι) {Y : Set M} (hY : IsOpen Y) (i : ι)
    (h : IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ Y}) {F : Set ℂ} (hF : F.Finite) :
    IsPreconnected ({x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ Y} \ F) :=
  Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; norm_num) (D.isOpen_trace hY i) h
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hF

/-- A double point in `X` of discs moved off `X` is an old one. -/
theorem IsMovedIn.crossing_notMem (h : D.IsMovedIn D' K) (hKX : Disjoint K X)
    (hpairs : ∀ pq ∈ D.pairs, D.toFun pq.1.1 (pq.1.2, 0) ∉ X) {pq : (ι × ℂ) × (ι × ℂ)}
    (hpq : pq ∈ D'.pairs) : D'.toFun pq.1.1 (pq.1.2, 0) ∉ X := by
  intro hX
  have hn := D'.norm_pairs pq hpq
  have hr := D'.radius_pos
  have hp := D'.plumbed pq hpq 0 0 (by simpa) (by simpa)
  simp only [sheetFlip_zero, add_zero] at hp
  have hold : ∀ {i : ι} {x : ℂ}, ‖x‖ < 1 → D'.toFun i (x, 0) ∈ X →
      D'.toFun i (x, 0) = D.toFun i (x, 0) := fun {i x} hx hm =>
    (h.core i x hx.le).resolve_right fun h' => disjoint_left.1 hKX h'.2 hm
  have e1 := hold (by linarith [hn.1]) hX
  have e2 := hold (i := pq.2.1) (x := pq.2.2) (by linarith [hn.2]) (hp ▸ hX)
  rcases D.eq_cases (mem_closedBall_zero_iff.2 (by linarith [hn.1] : ‖pq.1.2‖ ≤ 1))
      (mem_closedBall_zero_iff.2 (by linarith [hn.2] : ‖pq.2.2‖ ≤ 1))
      (v := 0) (w := 0) (by simpa using D.radius_pos) (by simpa using D.radius_pos)
      (e1.symm.trans (hp.trans e2)) with ⟨hij, hxy, -⟩ | ⟨z, hz, ⟨h1, -, h3, -⟩ | ⟨h1, h2, h3, h4⟩⟩
  · have := (D'.separated pq hpq pq hpq).2.2 hij
    rw [hxy, sub_self, norm_zero] at this
    linarith
  · simp only [sheetFlip_zero, add_zero] at h3
    exact hpairs z hz (by rw [h1, ← h3, ← e1]; exact hX)
  · simp only [sheetFlip_zero, add_zero] at h3
    exact hpairs z hz (by rw [h2, ← h3, ← e2, ← hp]; exact hX)

end PlumbedDiscs

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M] [LocallyPathConnectedSpace M] [Finite ι]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation J M}

/-- **Negligible traces.**  Discs with dual tori in `U \ X` and connected traces in `U` become
negligible in `U \ X` by moves inside a compact subset of it. -/
theorem DualTori.exists_negligible_traces (hdim : Module.finrank ℝ EM = 4)
    (hD : D.PreservesOrientation ν o) (hX : IsClosed X) (hU : IsOpen U)
    (hUJ : U ⊆ J.interior M) (hc : IsPathConnected (U \ X))
    (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∈ X)
    (htrace : ∀ i, IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ U})
    (hfin : ∀ i, {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ X}.Finite)
    (DT : DualTori J (U \ X)ᶜ D) :
    ∃ (D' : PlumbedDiscs J M ι) (K : Set M), IsCompact K ∧ K ⊆ U \ X ∧ D.IsMovedIn D' K ∧
      D'.PreservesOrientation ν o ∧ IsNegligible (U \ X) D'.support ∧
      Nonempty (DualTori J (U \ X)ᶜ D') := by
  have hY : J.interior M \ (U \ X)ᶜ = U \ X := by
    rw [Set.sdiff_compl]
    exact inter_eq_right.2 (sdiff_subset.trans hUJ)
  obtain ⟨D', K, hK, hKW, hmove, hor, -, hneg⟩ := D.exists_negligibleMove hdim hD (hU.sdiff hX)
    (sdiff_subset.trans hUJ) (fun i x hx h => h.2 (hrim i x hx)) hc
    (fun i => by
      convert D.isPreconnected_trace_diff hU i (htrace i) (hfin i) using 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_and, and_assoc]
      exact and_congr_right fun hx => and_congr_right fun _ =>
        ⟨fun h => fun _ => h, fun h => h hx⟩)
    (fun i => DT.torus i.1) (fun i => DT.isTube i.1)
    (fun i z w _ => not_not.1 (DT.notMem i.1 _)) (fun i => DT.mem_support i.1)
    (fun i => DT.mem_disc i.1) (fun i => by simpa only [hY] using DT.null_fst i.1)
    (fun i => by simpa only [hY] using DT.null_snd i.1)
  exact ⟨D', K, hK, hKW, hmove, hor, hneg, DT.nonempty_of_isMovedIn hmove hK (hY.symm ▸ hKW)⟩

end DiscEmbedding
