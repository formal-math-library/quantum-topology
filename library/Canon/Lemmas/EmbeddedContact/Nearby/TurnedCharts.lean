/-
Coordinates near a closed orbit for a sequence of structures, for the ends of the other sign.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.SheetedEnd.TurnedChart

/-!
# Charts turned about

If the cylinder over a closed orbit is turned about, the coordinates near it for a sequence of
structures serve for the ends in the other direction of the line.

## Main result

* `EmbeddedContact.Ends.TendstoChart.turn`
-/

open Filter Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

theorem norm_stretch_neg_one (v : ℝ × ℝ × ℂ) : ‖stretch (-1) v‖ = ‖v‖ := by
  simp [stretch_apply, Prod.norm_def]

/-- The derivative of a structure after the cylinder has been turned about. -/
theorem norm_fderiv_pulledBack_neg_one_le {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    (hK : ContDiff ℝ ∞ K) (p : ℝ × ℂ) :
    ‖fderiv ℝ (pulledBack (-1) K) p‖ ≤ ‖fderiv ℝ K (-p.1, p.2)‖ := by
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let Q : (ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) →L[ℝ] ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
    (ContinuousLinearMap.compL ℝ _ _ _ (stretch (-1))).comp
      ((ContinuousLinearMap.compL ℝ _ _ _).flip (stretch (-1)))
  have e : pulledBack (-1) K = Q ∘ K ∘ A := by
    refine funext fun p => ContinuousLinearMap.ext fun v => ?_
    rw [pulledBack_apply]
    simp [Q, A, inv_neg]
  have h1 : HasFDerivAt K (fderiv ℝ K (A p)) (A p) :=
    (hK.differentiable (by simp) _).hasFDerivAt
  rw [e, (Q.hasFDerivAt.comp p (h1.comp p A.hasFDerivAt)).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h2 : ‖A v‖ = ‖v‖ := by simp [A, Prod.norm_def]
  have h3 := (fderiv ℝ K (A p)).le_opNorm₂ (A v) (stretch (-1) w)
  rw [h2, norm_stretch_neg_one] at h3
  exact (norm_stretch_neg_one _).trans_le h3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {σ : ℤˣ} {C U : Set M} {θ : ℝ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {K' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
  {Φ' : ℕ → ℝ × ℝ × ℂ → ℝ × M}

/-- **Charts turned about** serve for the other ends. -/
theorem TendstoChart.turn (h : TendstoChart α J σ C θ U K Φ α' X' K' Φ') :
    TendstoChart α J (-σ) C (-θ) U (pulledBack (-1) K) (fun p => Φ (-p.1, -p.2.1, p.2.2)) α' X'
      (fun n => pulledBack (-1) (K' n)) fun n p => Φ' n (-p.1, -p.2.1, p.2.2) := by
  have h1 := h.toIsFibredChart.turn
  have h2 (n : ℕ) := (h.forall_isFibredChart n).turn
  have hc : Continuous fun p : ℝ × ℝ × ℂ => (-p.1, -p.2.1, p.2.2) := by fun_prop
  refine ⟨h1.1, h1.2.1 θ h.hasRotation, fun N => h1.2.2 N (h.isNondegenerateTube N),
    fun n => (h2 n).1, fun n => (h2 n).2.1 θ (h.forall_hasRotation n),
    fun n N => (h2 n).2.2 N (h.forall_isNondegenerateTube n N), fun p hp => ?_, fun p hp => ?_,
    fun r hr => ?_, ?_⟩
  · exact (h.tendsto (-p.1, -p.2.1, p.2.2) hp).comp
      (tendsto_fst.prodMk ((hc.tendsto p).comp tendsto_snd))
  · exact h.mem (-p.1, -p.2.1, p.2.2) hp
  · obtain ⟨W, hW, h3⟩ := h.eventually_exists r hr
    refine ⟨W, hW, h3.mono fun n hn s x hx => ?_⟩
    obtain ⟨p, hp, hpx⟩ := hn s x hx
    exact ⟨(-p.1, -p.2.1, p.2.2), hp, by simpa using hpx⟩
  · obtain ⟨B, hB⟩ := h.exists_norm_le
    refine ⟨B, fun n p hp => ?_⟩
    obtain ⟨h3, h4⟩ := hB n (-p.1, -p.2.1, p.2.2) hp
    refine ⟨(norm_fderiv_pulledBack_neg_one_le
      (h.forall_isFibredChart n).contDiff p.2).trans h3, fun w => ?_⟩
    have h5 := chartDeriv_comp_stretch (h.forall_isFibredChart n).contMDiff (-1) p
    simp only [stretch_apply, neg_mul, one_mul] at h5
    rw [h5, ← norm_stretch_neg_one w]
    exact h4 _

end EmbeddedContact.Ends
