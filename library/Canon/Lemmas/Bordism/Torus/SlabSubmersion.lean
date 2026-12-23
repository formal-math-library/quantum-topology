/-
Stability of submersion along a submanifold.
-/
import Canon.Lemmas.Bordism.Torus.GraphChart
import Canon.Lemmas.Bordism.Torus.SlabCuts

/-!
# Stability of submersion along a submanifold

Where two functions are submersive together along a submanifold they are so nearby; so on a
compact part of the submanifold on which they are submersive together along a level of the first,
they are so near that level.

## Main results

* `HigherBord.StructuredSubset.eventually_isJointlySubmersiveAt`: stability.
* `HigherBord.StructuredSubset.exists_radius_isJointlySubmersiveAt`: near a level.
-/

open Bundle Set Function Filter Metric
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {s t : V → ℝ}

namespace StructuredSubset

variable (N : StructuredSubset F E n V)

/-- Joint submersion along the manifold is stable. -/
theorem eventually_isJointlySubmersiveAt (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) {v : V}
    (hv : v ∈ N.carrier) (h : N.IsJointlySubmersiveAt s t v) :
    ∀ᶠ w in 𝓝[N.carrier] v, N.IsJointlySubmersiveAt s t w := by
  obtain ⟨C⟩ := N.isSubmanifold.exists_graphChart hv
  let D : (V → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun f e u => fderiv ℝ f (C.param u) (fderiv ℝ C.param u e)
  have hD : ∀ f, ContDiff ℝ ∞ f → ∀ e, Continuous (D f e) := fun f hf e =>
    ((hf.continuous_fderiv (by simp)).comp C.contDiff_param.continuous).clm_apply
      ((C.contDiff_param.continuous_fderiv (by simp)).clm_apply continuous_const)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 C.radius := mem_ball_self C.radius_pos
  have hlift : ∀ w : ℝ × ℝ, ∃ e, D s e 0 = w.1 ∧ D t e 0 = w.2 := fun w => by
    obtain ⟨z, hz, hz₁, hz₂⟩ := h w
    rw [← C.param_zero, C.tangentSpace_eq_range h0] at hz
    obtain ⟨e, rfl⟩ := hz
    exact ⟨e, by simpa [D, C.param_zero] using hz₁, by simpa [D, C.param_zero] using hz₂⟩
  obtain ⟨e₁, h₁₁, h₁₂⟩ := hlift (1, 0)
  obtain ⟨e₂, h₂₁, h₂₂⟩ := hlift (0, 1)
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {u | u ∈ ball 0 C.radius ∧ D s e₁ u * D t e₂ u - D s e₂ u * D t e₁ u ≠ 0}
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_ne_fun (((hD s hs e₁).mul (hD t ht e₂)).sub ((hD s hs e₂).mul (hD t ht e₁)))
      continuous_const)
  have hU0 : C.proj (v - v) ∈ U := by
    rw [sub_self, map_zero]
    exact ⟨h0, by simp [h₁₁, h₁₂, h₂₁, h₂₂]⟩
  have hc : ContinuousAt (fun w => C.proj (w - v)) v := by fun_prop
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (inter_mem (C.isOpen_nhd.mem_nhds C.mem_nhd) (hc.preimage_mem_nhds (hU.mem_nhds hU0)))]
    with w hwM hw w'
  obtain ⟨-, hw'⟩ := C.param_proj hwM hw.1
  obtain ⟨hball, hdet⟩ : C.proj (w - v) ∈ U := hw.2
  set u := C.proj (w - v)
  set Δ := D s e₁ u * D t e₂ u - D s e₂ u * D t e₁ u
  refine ⟨fderiv ℝ C.param u (((w'.1 * D t e₂ u - w'.2 * D s e₂ u) / Δ) • e₁ +
    ((w'.2 * D s e₁ u - w'.1 * D t e₁ u) / Δ) • e₂), ?_, ?_, ?_⟩
  · rw [← hw', C.tangentSpace_eq_range hball]
    exact ⟨_, rfl⟩
  · rw [← hw']
    simp only [map_add, map_smul, smul_eq_mul]
    show _ * D s e₁ u + _ * D s e₂ u = _
    field_simp
    simp only [Δ]
    ring
  · rw [← hw']
    simp only [map_add, map_smul, smul_eq_mul]
    show _ * D t e₁ u + _ * D t e₂ u = _
    field_simp
    simp only [Δ]
    ring

/-- On a compact part of the manifold, joint submersion along a level of the first function gives
joint submersion near that level. -/
theorem exists_radius_isJointlySubmersiveAt (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t)
    {K : Set V} (hK : IsCompact K) (hKM : K ⊆ N.carrier) {c : ℝ}
    (h : ∀ v ∈ K, s v = c → N.IsJointlySubmersiveAt s t v) :
    ∃ η : ℝ, 0 < η ∧ ∀ v ∈ K, |s v - c| ≤ η → N.IsJointlySubmersiveAt s t v := by
  have hev : ∀ v : V, v ∈ K → ∃ W ∈ 𝓝 v, ∀ w ∈ W ∩ N.carrier,
      s v = c → N.IsJointlySubmersiveAt s t w := fun v hv => by
    by_cases hc : s v = c
    · obtain ⟨W, hW, hW'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        (N.eventually_isJointlySubmersiveAt hs ht (hKM hv) (h v hv hc))
      exact ⟨W, hW, fun w hw _ => hW' hw⟩
    · exact ⟨univ, univ_mem, fun w _ h' => absurd h' hc⟩
  choose W hW hWj using hev
  let G : Set V := ⋃ (v : V) (hv : v ∈ K) (_ : s v = c), interior (W v hv)
  have hG : IsOpen G := isOpen_iUnion fun v => isOpen_iUnion fun hv =>
    isOpen_iUnion fun _ => isOpen_interior
  rcases (K \ G).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun v hv _ => ?_⟩
    obtain ⟨x, hx, hxc, hvx⟩ : ∃ x hx, s x = c ∧ v ∈ interior (W x hx) := by
      simpa [G] using sdiff_eq_empty.1 hempty hv
    exact hWj x hx v ⟨interior_subset hvx, hKM hv⟩ hxc
  · obtain ⟨z, hz, hmin⟩ := (hK.diff hG).exists_isMinOn hne
      ((hs.continuous.sub continuous_const).abs.continuousOn (s := K \ G))
    have hpos : 0 < |s z - c| := by
      refine abs_pos.2 (sub_ne_zero.2 fun hzc => hz.2 ?_)
      exact mem_iUnion.2 ⟨z, mem_iUnion.2 ⟨hz.1, mem_iUnion.2
        ⟨hzc, mem_interior_iff_mem_nhds.2 (hW z hz.1)⟩⟩⟩
    refine ⟨|s z - c| / 2, by linarith, fun v hv hle => ?_⟩
    by_cases hvG : v ∈ G
    · obtain ⟨x, hx, hxc, hvx⟩ : ∃ x hx, s x = c ∧ v ∈ interior (W x hx) := by
        simpa [G] using hvG
      exact hWj x hx v ⟨interior_subset hvx, hKM hv⟩ hxc
    · have : |s z - c| ≤ |s v - c| := hmin ⟨hv, hvG⟩
      linarith

end StructuredSubset

end HigherBord
