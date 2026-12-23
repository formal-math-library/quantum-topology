import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.NormalMap

/-!
# Compact parts of families of submanifolds

Fibrewise submanifolds are given by equations.  When the parts of the members in a closed set are
bounded and displacements in normal directions do not leave or enter the closed set, these parts
are over near parameters the displaced points of one of them.

## Main results

* `FurtherTheorems.TopologicalCobordism.isCutOut_of_isFibrewiseSubmanifold`
* `FurtherTheorems.TopologicalCobordism.IsCutOut.exists_bijOn`
-/

open Set Filter Function Metric Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.TopologicalCobordism

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Type*} [TopologicalSpace P] {d k : ℕ} {S : Set (V × P)}

/-- The dimension of the members is at most that of the space. -/
theorem le_finrank_of_isFibrewiseSubmanifold (hS : IsFibrewiseSubmanifold d S) {p : V × P}
    (hp : p ∈ S) : d ≤ Module.finrank ℝ V := by
  obtain ⟨-, L, -, hL, -⟩ := hS p hp
  exact hL ▸ L.finrank_le

/-- **Fibrewise submanifolds are given by equations.** -/
theorem isCutOut_of_isFibrewiseSubmanifold (hS : IsFibrewiseSubmanifold d S) :
    IsCutOut (Module.finrank ℝ V - d) S := fun p hp ↦ by
  obtain ⟨Φ, L, hpΦ, hL, hfst, hs, hs', hmem⟩ := hS p hp
  let A : (V ⧸ L) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V - d)) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Submodule.finrank_quotient, hL, finrank_euclideanSpace_fin])
  let π : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V - d)) :=
    LinearMap.toContinuousLinearMap (A.toLinearMap ∘ₗ L.mkQ)
  have hπ : ∀ v, π v = 0 ↔ v ∈ L := fun v ↦
    (LinearEquiv.map_eq_zero_iff A).trans (Submodule.Quotient.mk_eq_zero L)
  have hπs : Surjective π := A.surjective.comp L.mkQ_surjective
  refine ⟨fun q ↦ π (Φ q).1, Φ.source, Φ.open_source, hpΦ,
    isSmoothAlongFibres_comp (isSmoothAlongFibres_of_contDiffOn isOpen_univ π.contDiff.contDiffOn)
      hs fun _ _ ↦ trivial, fun q hq ↦ ?_, fun q hq ↦ (hmem q hq).trans (hπ _).symm⟩
  have hΦq : ((Φ q).1, q.2) = Φ q := Prod.ext rfl (hfst q hq).symm
  have hqt : ((Φ q).1, q.2) ∈ Φ.target := hΦq ▸ Φ.map_source hq
  have hback : (Φ.symm ((Φ q).1, q.2)).1 = q.1 := by rw [hΦq, Φ.left_inv hq]
  have h₁ : HasFDerivAt (fun e ↦ (Φ (e, q.2)).1) (fibreDeriv (fun q ↦ (Φ q).1) q) q.1 :=
    ((hs.1 q hq).differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt (fun e ↦ (Φ.symm (e, q.2)).1)
      (fibreDeriv (fun q ↦ (Φ.symm q).1) ((Φ q).1, q.2)) (Φ q).1 :=
    ((hs'.1 _ hqt).differentiableAt (by simp)).hasFDerivAt
  have h₃ := HasFDerivAt.comp (g := fun e ↦ (Φ (e, q.2)).1) (Φ q).1 (hback.symm ▸ h₁) h₂
  have h₄ : (fun e ↦ (Φ (e, q.2)).1) ∘ (fun e ↦ (Φ.symm (e, q.2)).1) =ᶠ[𝓝 (Φ q).1] id := by
    filter_upwards [(Φ.open_target.preimage (Continuous.prodMk_left q.2)).mem_nhds hqt] with e he
    have h : Φ.symm (e, q.2) = ((Φ.symm (e, q.2)).1, q.2) := Prod.ext rfl (by
      rw [← hfst _ (Φ.map_target he), Φ.right_inv he])
    show (Φ ((Φ.symm (e, q.2)).1, q.2)).1 = e
    rw [← h, Φ.right_inv he]
  have h₅ := (h₃.congr_of_eventuallyEq h₄.symm).unique (hasFDerivAt_id _)
  intro y
  obtain ⟨v, rfl⟩ := hπs y
  refine ⟨fibreDeriv (fun q ↦ (Φ.symm q).1) ((Φ q).1, q.2) v, ?_⟩
  rw [show fibreDeriv (fun q ↦ π (Φ q).1) q = π.comp (fibreDeriv (fun q ↦ (Φ q).1) q) from
    (π.hasFDerivAt.comp q.1 h₁).fderiv]
  exact congrArg π (DFunLike.congr_fun h₅ v)

omit [FiniteDimensional ℝ V] in
/-- Displacements over fewer parameters. -/
theorem IsNormalMap.mono {s₀ : P} {K : Set V} {δ : ℝ} {U U' : Set P} {F : V × P → V}
    (h : IsNormalMap S s₀ K δ U F) (hU : U' ⊆ U) : IsNormalMap S s₀ K δ U' F :=
  ⟨fun w hw s hs ↦ h.mem w hw s (hU hs), fun w hw s hs ↦ h.dist_lt w hw s (hU hs),
    fun w hw s hs ↦ h.isNormal w hw s (hU hs), fun w hw s hs ↦ h.eq_of_isNormal w hw s (hU hs),
    fun w hw s hs ↦ by
      obtain ⟨N, F', hN, hm, hF, hq⟩ := h.exists_smooth w hw s (hU hs)
      exact ⟨N, F', hN, hm, hF, fun q h₁ h₂ h₃ ↦ hq q h₁ h₂ (hU h₃)⟩,
    h.exists_foot⟩

omit [FiniteDimensional ℝ V] in
/-- Displacements are injective. -/
theorem IsNormalMap.injOn {s₀ : P} {K : Set V} {δ : ℝ} {U : Set P} {F : V × P → V}
    (h : IsNormalMap S s₀ K δ U F) (hK : ∀ w ∈ K, (w, s₀) ∈ S) {s : P} (hs : s ∈ U) :
    InjOn (fun w ↦ F (w, s)) K := fun w hw w' hw' he ↦ by
  have he : F (w, s) = F (w', s) := he
  obtain ⟨ζ, -, hζ⟩ := h.exists_foot w hw
  have h₁ := h.dist_lt w hw s hs
  have h₂ := h.dist_lt w' hw' s hs
  have h₀ : 0 < δ := dist_nonneg.trans_lt h₁
  have h₃ : F (w, s) ∈ ball w (2 * δ) := mem_ball.2 (h₁.trans (by linarith))
  have h₄ : w' ∈ ball w (2 * δ) := by
    rw [mem_ball]
    calc dist w' w ≤ dist (F (w', s)) w' + dist (F (w', s)) w := dist_triangle_left _ _ _
      _ < 2 * δ := by rw [← he] at h₂ ⊢; linarith
  exact (hζ w (mem_ball_self (by linarith)) (hK w hw) _ h₃ (h.isNormal w hw s hs)).trans
    (hζ w' h₄ (hK w' hw') _ h₃ (he ▸ h.isNormal w' hw' s hs)).symm

/-- **The near parts are displaced.**  When normal displacements respect the closed set `R`, the
parts in `R` of the near members are the displaced points of the part of one member. -/
theorem IsCutOut.exists_bijOn (hS : IsCutOut k S) (hcl : IsClosed S) {R : Set V} (hR : IsClosed R)
    {s₀ : P} {C : ℝ} (hC : ∀ᶠ s in 𝓝 s₀, ∀ e ∈ R, (e, s) ∈ S → ‖e‖ ≤ C) {ε : ℝ} (hε : 0 < ε)
    (hRε : ∀ w e, (w, s₀) ∈ S → dist e w < ε → IsNormal {e | (e, s₀) ∈ S} w e → (w ∈ R ↔ e ∈ R)) :
    ∃ (δ : ℝ) (U : Set P) (F : V × P → V), δ ≤ ε ∧ IsOpen U ∧ s₀ ∈ U ∧
      IsNormalMap S s₀ ({e | (e, s₀) ∈ S} ∩ R) δ U F ∧
      ∀ s ∈ U, BijOn (fun w ↦ F (w, s)) ({e | (e, s₀) ∈ S} ∩ R) ({e | (e, s) ∈ S} ∩ R) := by
  have hpro : ProperSpace V := FiniteDimensional.proper_real V
  set K := {e | (e, s₀) ∈ S} ∩ R
  have hK : IsCompact K := (isCompact_closedBall (0 : V) C).of_isClosed_subset
    ((hcl.preimage (Continuous.prodMk_left s₀)).inter hR) fun e he ↦
      mem_closedBall_zero_iff.2 (hC.self_of_nhds e he.2 he.1)
  obtain ⟨δ, U, F, A, hδ, hδε, hU, hsU, hF, hA, hKA, hnear⟩ :=
    hS.exists_isNormalMap hK (fun w hw ↦ hw.1) hε
  have hQ : IsCompact ((closedBall (0 : V) C ∩ R) \ A) :=
    ((isCompact_closedBall (0 : V) C).inter_right hR).diff hA
  have h₁ : ∀ᶠ s in 𝓝 s₀, ∀ e ∈ (closedBall (0 : V) C ∩ R) \ A, (e, s) ∉ S :=
    hQ.eventually_forall_of_forall_eventually fun e he ↦
      (hcl.isOpen_compl.preimage continuous_swap).mem_nhds
        (x := (s₀, e)) fun h ↦ he.2 (hKA ⟨h, he.1.2⟩)
  obtain ⟨U₁, hU₁, hU₁o, hsU₁⟩ := _root_.eventually_nhds_iff.1 (h₁.and hC)
  refine ⟨δ, U ∩ U₁, F, hδε, hU.inter hU₁o, ⟨hsU, hsU₁⟩, hF.mono inter_subset_left, fun s hs ↦
    ⟨fun w hw ↦ ⟨hF.mem w hw s hs.1, ?_⟩, hF.injOn (fun w hw ↦ hw.1) hs.1, fun e he ↦ ?_⟩⟩
  · exact (hRε w _ hw.1 ((hF.dist_lt w hw s hs.1).trans_le hδε) (hF.isNormal w hw s hs.1)).1 hw.2
  · obtain ⟨h₂, h₃⟩ := hU₁ s hs.2
    have heA : e ∈ A := by
      by_contra h
      exact h₂ e ⟨⟨mem_closedBall_zero_iff.2 (h₃ e he.2 he.1), he.2⟩, h⟩ he.1
    obtain ⟨w, hw, hd, hn⟩ := hnear e heA
    have hwK : w ∈ K := ⟨hw, (hRε w e hw (hd.trans_le hδε) hn).2 he.2⟩
    exact ⟨w, hwK, (hF.eq_of_isNormal w hwK s hs.1 e he.1 hd hn).symm⟩

end FurtherTheorems.TopologicalCobordism
