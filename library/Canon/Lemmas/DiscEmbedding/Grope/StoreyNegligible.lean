/-
The sides on which storeys leave their circles, and the negligibility of their bodies.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyBase
import Canon.Lemmas.DiscEmbedding.Grope.StoreyBody
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCollar

/-!
# Negligible storeys

A storey is the collar of its circles near them. So what stands on the first sockets of a family
of stages misses the collars of discs leaving the second sockets, and the body of a negligible
storey is negligible.

## Main results

* `DiscEmbedding.IsStorey.isNegligible_storeyBody`: bodies of negligible storeys are negligible.
-/

open Set Metric Function Filter Complex Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [T2Space M]

/-- Near a second socket, what is built on the first sockets of a family of stages lies over
whole turns of the socket and on the side away from the collars of discs leaving it. -/
theorem IsStorey.exists_socket_side {ι : Type u} [Finite ι] {T : TubedDiscs J M ι}
    {X A : Set M} {n : ℕ} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)}
    (hA : IsStorey J (X ∪ ⋃ i, T.stage i) (T.socket true) n P A)
    (pq : {pq // pq ∈ T.pairs}) :
    ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → T.socket false pq (z, w) ∈ A →
      w.re ≤ 0 ∧ ∃ m : ℤ, z.re = m := by
  obtain ⟨δ₁, hδ₁, hhalf⟩ := hA.exists_collar (fun q => T.isTube_socket true q) pq
  have hR := T.isTube_torus _ pq.2
  obtain ⟨δ, hδ, hneg⟩ := (T.isTube_socket false pq).exists_forall_of_eventually
    (Q := fun y _ w => y ∈ A →
      w.re ≤ 0 ∧ ∀ z : ℂ, T.socket false pq (z, w) = y → ∃ m : ℤ, z.re = m) fun x₀ => by
      set φ : ℂ × ℂ → ℂ × ℂ := fun p => ((1 + I) / 2 + I *
        (p.1.re + OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) p.1.im * I), -p.2)
      have hφ : ∀ p, T.socket false pq p = T.torus pq.1 (φ p) := fun p => by
        obtain ⟨z, w⟩ := p
        simp [φ, T.socket_apply]
      have hφc : Continuous φ := by
        have := (OpenPartialHomeomorph.contDiff_univBall (n := 0) (c := (0 : ℝ))
          (r := 1 / 4)).continuous
        fun_prop
      have hsock := (T.isTube_socket false pq).contMDiff.continuous.continuousAt
        (x := ((x₀ : ℂ), (0 : ℂ)))
      by_cases hm : T.socket false pq ((x₀ : ℂ), 0) ∈ A
      swap
      · filter_upwards [hsock.preimage_mem_nhds
          (hA.isCompact.isClosed.isOpen_compl.mem_nhds hm)] with p hp h using absurd h hp
      have hst : T.socket false pq ((x₀ : ℂ), 0) ∈ ⋃ i, T.stage i :=
        mem_iUnion.2 ⟨_, T.mem_stage_iff.2
          (Or.inr ⟨_, pq.2, rfl, Or.inr (T.core_socket_subset false pq ⟨x₀, rfl⟩).1⟩)⟩
      obtain ⟨q, hq⟩ := mem_iUnion.1 (hA.inter_eq_cores.subset ⟨hm, Or.inr hst⟩)
      obtain rfl : q = pq := Subtype.ext (T.eq_of_mem_tube_or_punctured q.2 pq.2
        (Or.inr (T.core_socket_subset true q hq).1)
        (Or.inr (T.core_socket_subset false pq ⟨x₀, rfl⟩).1))
      obtain ⟨t, ht⟩ := hq
      simp only [T.socket_core_apply, ↓reduceIte, Bool.false_eq_true] at ht
      set l : ℂ := (1 + I) / 2 + I * x₀ - ((1 + I) / 2 + 1 * t) with hl
      have hlat : l ∈ gaussLattice := ((hR.eq_iff _ _).1 ht).2
      have hlim : Tendsto (fun p => (φ p).1 - l) (𝓝 ((x₀ : ℂ), (0 : ℂ)))
          (𝓝 ((1 + I) / 2 + (1 : ℂ) * t)) :=
        (hφc.fst.sub continuous_const).tendsto' _ _ (by
          simp [φ]
          ring)
      have hsmall : ∀ᶠ p in 𝓝 ((x₀ : ℂ), (0 : ℂ)), ‖p.2‖ < δ₁ :=
        ((by fun_prop : Continuous fun p : ℂ × ℂ => ‖p.2‖).tendsto' _ 0 (by simp)).eventually
          (gt_mem_nhds hδ₁)
      filter_upwards [hlim.eventually (T.exists_socket_eq true q t hδ₁), hsmall] with p hp hn hmem
      obtain ⟨z', hz', he⟩ := hp (-p.2)
      simp only [↓reduceIte, one_mul] at he
      rw [← hR.apply_add hlat ((φ p).1 - l), sub_add_cancel] at he
      have hmA : T.socket true q (z', -p.2) ∈ A := by
        rw [he, show ((φ p).1, -p.2) = φ p from rfl, ← hφ]; exact hmem
      obtain ⟨hz0, -, hside⟩ := hhalf z' (-p.2) hz' (by simpa using hn) hmA
      refine ⟨by simpa using hside, fun z hz => ?_⟩
      obtain ⟨m, hm⟩ := mem_circlePeriods.1 (((T.isTube_socket false q).eq_iff _ _).1 hz).2
      rw [T.socket_apply] at he
      obtain ⟨-, m', hm'⟩ := mem_gaussLattice.1 ((hR.eq_iff _ _).1 he).2
      have h0 : OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) z'.im = (0 : ℝ) := by
        rw [hz0, OpenPartialHomeomorph.univBall_apply_zero]
      rw [h0] at hm'
      simp [φ] at hm'
      have hm2 := congrArg re hm
      simp at hm2
      exact ⟨m' - m, by push_cast; linarith⟩
  exact ⟨δ, hδ, fun z w hz hw hmem => ⟨(hneg z w hz hw hmem).1, (hneg z w hz hw hmem).2 z rfl⟩⟩

/-- **The body of a negligible storey is negligible**: near a circle it is the whole storey, so
the small loops there, which die in the interior, die off it. -/
theorem IsStorey.isNegligible_storeyBody [LocallyPathConnectedSpace M] {X : Set M} {κ : Type u}
    {C : κ → ℂ × ℂ → M} {n : ℕ} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M}
    (h : IsStorey J X C n P S) (hC : ∀ k, IsTube J circlePeriods (C k)) (hXc : IsClosed X)
    (hneg : IsNegligible (J.interior M \ X) S) :
    IsNegligible (J.interior M \ X) (storeyBody P S) := by
  obtain ⟨-, -, -, hflat, -, hnegl⟩ := h.storeyBody_spec hC
  refine hnegl X hXc (fun y hy => h.inter_eq_cores.subset ⟨hy.2, hy.1⟩)
    (fun k => (subset_iUnion _ k).trans (h.inter_eq_cores.superset.trans inter_subset_right))
    fun k δ hδ => ?_
  obtain ⟨δ₁, hδ₁, hcol⟩ := h.exists_collar hC k
  obtain ⟨δ₂, hδ₂, hout⟩ := h.exists_notMem_base k
  obtain hflat | hflat := hflat
  · refine ⟨0, min δ δ₂ / 2, by simpa using hδ, half_pos (lt_min hδ hδ₂),
      by linarith [min_le_left δ δ₂], fun hm => ?_⟩
    exact absurd (h.inter_eq_cores.superset (hflat hm)).2
      (hout _ (half_pos (lt_min hδ hδ₂)) (by linarith [min_le_right δ δ₂]))
  obtain ⟨δ₃, hδ₃, hbody⟩ := hflat k
  set r := min (min δ δ₂) (min δ₁ δ₃) with hr
  have hr0 : 0 < r := lt_min (lt_min hδ hδ₂) (lt_min hδ₁ hδ₃)
  have hrδ : r ≤ δ ∧ r ≤ δ₂ ∧ r ≤ δ₁ ∧ r ≤ δ₃ :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨0, r / 2, by simpa using hδ, half_pos hr0, by linarith [hrδ.1], fun _ => ?_⟩
  set p₀ : ℂ × ℂ := (((0 : ℝ) : ℂ), ((r / 2 : ℝ) : ℂ)) with hp₀def
  set W := J.interior M \ X
  have hWo : IsOpen W := (J.isOpen_interior (n := ∞) (by simp)).sdiff hXc
  obtain ⟨Φ, hp₀, hΦ⟩ := (hC k).isLocalDiffeomorphAt p₀
  have hp₀W : C k p₀ ∈ W :=
    ⟨(hC k).mem_interior _, hout _ (half_pos hr0) (by linarith [hrδ.2.1])⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (Φ.open_source.mem_nhds hp₀)
    (inter_mem ((hC k).contMDiff.continuous.continuousAt.preimage_mem_nhds (hWo.mem_nhds hp₀W))
      (Metric.ball_mem_nhds p₀ (half_pos hr0))))
  have hsrc : ball p₀ ε ⊆ Φ.source := fun q hq => (hball hq).1
  refine ⟨Φ '' ball p₀ ε, ?_, fun γ hγV => ?_⟩
  · rw [hΦ hp₀]
    exact (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball hsrc).mem_nhds
      (mem_image_of_mem _ (mem_ball_self hε))
  -- inside the small tube the storey is its body
  have hin : ∀ q ∈ ball p₀ ε, C k q ∈ W ∧ (C k q ∈ S → C k q ∈ storeyBody P S) := fun q hq => by
    obtain ⟨-, hqW, hqr⟩ := hball hq
    refine ⟨hqW, fun hS => ?_⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hqr
    have h1 : |q.1.im| < r / 2 := by
      have := (abs_im_le_norm _).trans_lt hqr.1
      simpa [hp₀def] using this
    have h2 : ‖q.2‖ < r := by
      have := norm_le_norm_add_norm_sub' q.2 p₀.2
      rw [show ‖p₀.2‖ = r / 2 by simp [hp₀def, abs_of_pos hr0]] at this
      linarith [hqr.2]
    exact (hbody q.1 q.2 (by linarith [hrδ.2.2.2]) (by linarith [hrδ.2.2.2])).2
      (hcol q.1 q.2 (by linarith [hrδ.2.2.1]) (by linarith [hrδ.2.2.1]) hS)
  choose q hq hqγ using hγV
  have hqe : q = fun z => Φ.symm (γ z : M) := funext fun z => by
    rw [← hqγ z]
    exact (Φ.toOpenPartialHomeomorph.left_inv (hsrc (hq z))).symm
  have hqc : Continuous q := by
    rw [hqe]
    exact Φ.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_subtype_val.comp γ.continuous) fun z => by
        show (γ z : M) ∈ Φ.target
        rw [← hqγ z]
        exact Φ.toOpenPartialHomeomorph.map_source (hsrc (hq z))
  have hCγ : ∀ z, C k (q z) = γ z := fun z => (hΦ (hsrc (hq z))).trans (hqγ z)
  let γ' : C(Circle, ↥(W \ S)) := ⟨fun z => ⟨γ z, (γ z).2.1, fun hS =>
    (γ z).2.2 (hCγ z ▸ (hin _ (hq z)).2 ((hCγ z).symm ▸ hS))⟩,
    (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have hmem : ∀ t : unitInterval × Circle,
      (1 - (t.1 : ℝ)) • q t.2 + (t.1 : ℝ) • p₀ ∈ ball p₀ ε := fun t =>
    convex_ball p₀ ε (hq t.2) (mem_ball_self hε) (by linarith [t.1.2.2]) t.1.2.1 (by ring)
  have hn := hneg γ' ⟨⟨C k p₀, hp₀W⟩, ⟨{
    toFun := fun t => ⟨C k ((1 - (t.1 : ℝ)) • q t.2 + (t.1 : ℝ) • p₀), (hin _ (hmem t)).1⟩
    continuous_toFun := Continuous.subtype_mk ((hC k).contMDiff.continuous.comp (by fun_prop)) _
    map_zero_left := fun z => Subtype.ext (by
      show C k _ = (γ z : M)
      simp [hCγ])
    map_one_left := fun z => Subtype.ext (by simp) }⟩⟩
  have hsub : W \ S ⊆ W \ storeyBody P S := sdiff_subset_sdiff_right sdiff_subset
  exact hn.comp_right (ContinuousMap.inclusion hsub)

end DiscEmbedding
