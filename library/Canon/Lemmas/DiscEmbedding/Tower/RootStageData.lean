/-
The embedded models of the stages of paired discs, from frames of the stages.
-/
import Canon.Lemmas.DiscEmbedding.Tower.RootModelFamily
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Basic

/-!
# The models of the stages of paired discs

Frames and planar maps keep their meaning when their size shrinks.  So, given both for the stages
of paired discs attached to a closed set whose tubes miss it, the stages have models of one small
thickness which meet the set only on their rims.

## Main results

* `DiscEmbedding.PairedDiscs.exists_stageModels`: the models.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open StageEmbedding StageHandle

section Mono

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {n : ℕ} {D : ℂ × ℂ → M} {e : ℝ} {C : Fin n → Bool → ℂ × ℂ → M} {c : Bool → ℝ}
  {φ : Bool → ℝ → ℝ} {S : Set M} {N : M × ℂ → M} {κ κ' : ℝ}

/-- A frame is one of any smaller size. -/
theorem StageEmbedding.IsStageFrame.mono (h : IsStageFrame J D e C c φ S N κ) (hκ : 0 < κ')
    (hle : κ' ≤ κ) : IsStageFrame J D e C c φ S N κ' where
  pos := hκ
  abs_sign := h.abs_sign
  crossing j :=
    { isTube := (h.crossing j).isTube
      continuous := (h.crossing j).continuous
      strictMono := (h.crossing j).strictMono
      pos := hκ
      crossing := fun t u v ht hu hv =>
        (h.crossing j).crossing t u v (ht.trans hle) (hu.trans hle) (hv.trans hle)
      meet := fun z z' hz hz' => (h.crossing j).meet z z' (hz.trans hle) (hz'.trans hle) }
  disjoint i j hij ε ε' z z' hz hz' := h.disjoint i j hij ε ε' z z' (hz.trans hle) (hz'.trans hle)
  isCompact := h.isCompact
  continuousOn := h.continuousOn.mono (prod_mono Subset.rfl (closedBall_subset_closedBall hle))
  injOn := h.injOn.mono (prod_mono Subset.rfl (closedBall_subset_closedBall hle))
  apply_zero := h.apply_zero
  socket_mem j ε z hz := h.socket_mem j ε z (hz.trans hle)
  socket_eq j ε z v hz hv := h.socket_eq j ε z v (hz.trans hle) (hv.trans hle)
  rim_eq x h1 h2 := by
    obtain ⟨h3, h4⟩ := h.rim_eq x (le_trans (by linarith) h1) h2
    exact ⟨h3, fun v hv => h4 v (hv.trans hle)⟩
  rim_unique s hs x v w hx hv hw :=
    h.rim_unique s hs x v w (hx.trans hle) (hv.trans hle) (hw.trans hle)
  rim_socket j ε z x hz hx := h.rim_socket j ε z x (hz.trans hle) (hx.trans hle)

/-- A planar map is one of any smaller size. -/
theorem StageEmbedding.IsPlanarMap.mono {σ : ℝ} {β : Fin n → ℝ × ℝ × ℝ → M} {θ : ℂ → M}
    (h : IsPlanarMap D S κ σ β θ) (hle : κ' ≤ κ) : IsPlanarMap D S κ' σ β θ :=
  { h with rim_le := fun a ha x hx => h.rim_le a ha x (hx.trans hle) }

end Mono

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [T2Space M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- **The models of the stages of paired discs.** -/
theorem PairedDiscs.exists_stageModels {ι : Type} [Finite ι] (P : PairedDiscs (𝓡∂ 4) M ι)
    {ε₀ : ℝ} (hε : 0 < ε₀) (hεr : 16 * ε₀ ≤ P.radius) {X : Set M} (hXc : IsClosed X)
    (hX : P.AttachedTo X) (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε₀ k) X)
    (hXrim : ∃ a > (0 : ℝ), ∀ i x v, P.toFun i (x, v) ∈ X → 1 - a ≤ ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ ≤ a →
      ‖x‖ = 1)
    {n : ι → ℕ} {e : ι → ℝ} {C : (Σ i, Fin (n i) × Bool) → ℂ × ℂ → M} {c : ι → Bool → ℝ}
    {φ : ι → Bool → ℝ → ℝ} {N : ι → M × ℂ → M} {κ : ι → ℝ}
    (hF : ∀ i, IsStageFrame (𝓡∂ 4) (P.toFun i) (e i) (fun j s => C ⟨i, (j, s)⟩) (c i) (φ i)
      (P.stage ε₀ i) (N i) (κ i))
    (hplanar : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ (L : Bool → ℝ → ℝ) (β : Fin (n i) → ℝ × ℝ × ℝ → M) (θ : ℂ → M),
        (∀ s, IsTurn (c i s) (φ i s) η (L s)) ∧
        (∀ j, ContinuousOn (β j) SaddleBlock.surface ∧ InjOn (β j) SaddleBlock.surface ∧
          ∀ s t y, |y| ≤ 1 →
            β j (bandPoint L s t y) = C ⟨i, (j, s)⟩ (⟨t, holeLevel s * (η * y)⟩, 0)) ∧
        IsPlanarMap (P.toFun i) (P.stage ε₀ i) (κ i) η β θ) :
    ∃ a > (0 : ℝ), ∀ U, IsOpen U → (⋃ i, P.stage ε₀ i) ⊆ U → ∀ ε₁ > (0 : ℝ),
      ∃ ε ∈ Ioo 0 ε₁, ∃ (η : ℝ) (ψ : ι → ℂ × ℂ → M) (ζ ν : (Σ i, Fin (n i) × Bool) → ℝ),
        (0 < η ∧ η ≤ ε) ∧
        (∀ i, ContinuousOn (ψ i) (blockDom (cellRadius []) (topRadius []) (rootHandle (n i))) ∧
          InjOn (ψ i) (blockDom (cellRadius []) (topRadius []) (rootHandle (n i))) ∧
          MapsTo (ψ i) (blockDom (cellRadius []) (topRadius []) (rootHandle (n i)))
            (U ∩ (𝓡∂ 4).interior M) ∧
          (∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ topRadius [] → ψ i (z, w) = P.toFun i (z, η • w)) ∧
          ∀ y ∈ blockDom (cellRadius []) (topRadius []) (rootHandle (n i)),
            ψ i y ∈ X → ‖y.1‖ = 1) ∧
        (Pairwise fun i j =>
          Disjoint (ψ i '' blockDom (cellRadius []) (topRadius []) (rootHandle (n i)))
            (ψ j '' blockDom (cellRadius []) (topRadius []) (rootHandle (n j)))) ∧
        (∀ s, 0 < ζ s ∧ ζ s * topRadius [] ≤ ε ∧ |ν s| = 1) ∧
        (∀ s t w, ‖w‖ ≤ topRadius [] →
          ψ s.1 (longMap (cellRadius []) (rootHandle (n s.1) s.2) (edgePoint t w)) =
            stateCollar (shiftCircle (C s) ε) (ζ s) t 0 (stageFibre (ν s) w)) ∧
        ∀ s z w, |z.im| ≤ a → ‖w‖ ≤ a →
          C s (z, w) ∈ ⋃ i, ψ i '' blockDom (cellRadius []) (topRadius []) (rootHandle (n i)) →
            w.re ≤ ε := by
  set κ' : ι → ℝ := fun i => min (κ i) (P.radius / 2) with hκ'
  have hpos : ∀ i, 0 < κ' i := fun i => lt_min (hF i).pos (half_pos P.radius_pos)
  have hr1 : P.radius / 2 < P.radius := half_lt_self P.radius_pos
  have h2ε : 2 * ε₀ < P.radius := by linarith
  refine exists_rootModelFamily hXc (fun i j hij => P.disjoint_stage hε hεr hij)
    (P.stage_subset_interior hε hεr)
    (fun i => (hF i).mono (hpos i) (min_le_left _ _)) (fun i => ?_) (fun i => ?_)
    (fun i x hx => ?_) (fun i => ?_) (fun i y hy => ?_) hXrim
  · exact (P.contMDiffOn i).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx => P.mk_zero_mem_domain hx.2
  · intro x hx y hy he
    rcases PlumbedDiscs.eq_cases (mem_closedBall_zero_iff.2 hx.2) (mem_closedBall_zero_iff.2 hy.2)
        (by simpa using P.radius_pos) (by simpa using P.radius_pos) he with
      ⟨-, h, -⟩ | ⟨pq, hpq, ⟨-, -, h, -⟩ | ⟨-, -, -, h⟩⟩
    · exact h
    all_goals
      exfalso
      simp only [sheetFlip_zero, add_zero] at h
      have h1 := hx.1
      rw [h] at h1
      linarith [(P.norm_pairs pq hpq).1, (P.norm_pairs pq hpq).2, min_le_right (κ i) (P.radius / 2),
        show κ' i = min (κ i) (P.radius / 2) from rfl, P.radius_pos]
  · obtain ⟨Φ, hz, heq⟩ := P.isLocalDiffeomorphAt_toFun i (P.mk_zero_mem_domain hx.le)
    rw [Filter.map_congr (eventually_of_mem (Φ.open_source.mem_nhds hz) heq), heq hz]
    exact le_of_eq (Φ.toOpenPartialHomeomorph.map_nhds_eq hz).symm
  · filter_upwards [hplanar i] with η ⟨L, β, θ, hL, hβ, hθ⟩
    exact ⟨L, β, θ, hL, hβ, hθ.mono (min_le_left _ _)⟩
  · obtain ⟨x, hx, rfl⟩ := (P.stage_inter_eq_rim hX h2ε htube i).subset ⟨hy.2, hy.1⟩
    exact ⟨x, mem_sphere_zero_iff_norm.1 hx, rfl⟩

end DiscEmbedding
