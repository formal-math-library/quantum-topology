/-
Lifts to a real blow-up, and the Hausdorff property.
-/
import Canon.Geometry.Manifold.Chain.Intersection.RealBlowUp
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.PolarTransition

/-!
# Lifts to a real blow-up

Let `B` be a real blow-up of `X` along `ι : Y → X`.  For any coordinates `Φ` of `X` around the
submanifold the map `(y, r, u) ↦ Φ (y, r u)` lifts to `B` near each point of radius zero, and the
lift sends `(y, 0, u)` to the point of the ray of `u`.  If `X` is Hausdorff, then so is `B`.

## Main results

* `Manifold.RealBlowUp.exists_lift`: the lift of polar coordinates.
* `Manifold.RealBlowUp.dense_notMem_range`: the points off the submanifold are dense.
* `Manifold.RealBlowUp.t2Space`: a real blow-up of a Hausdorff manifold is Hausdorff.
-/

open Set Metric Module Filter ComplementaryLemmas ComplementaryLemmas.RealBlowUp
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.RealBlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold K ∞ Y] {ι : Y → X} {k : ℕ}

/-- The point of the normal sphere bundle given by a unit vector in normal coordinates. -/
def normalRay {Φ : Y × 𝔼 (k + 1) → X} {y : Y} (h : IsNormalAt I K ι Φ y) (u : 𝕊 k) :
    NormalSphereBundle I K ι :=
  ⟨y, rayOfNeZero ℝ (normalDir I K ι Φ y u)
    ((map_ne_zero_iff _ h.normalDir_injective).2 (ne_zero_of_mem_unit_sphere u))⟩

omit [IsManifold K ∞ Y] in
/-- Unit vectors in two normal coordinates give the same point of the normal sphere bundle when
their normal vectors have the same ray. -/
theorem normalRay_eq_iff {m : ℕ} {Φ : Y × 𝔼 (k + 1) → X} {Φ' : Y × 𝔼 (m + 1) → X} {y y' : Y}
    (h : IsNormalAt I K ι Φ y) (h' : IsNormalAt I K ι Φ' y') {u : 𝕊 k} {u' : 𝕊 m} :
    normalRay h u = normalRay h' u' ↔
      y' = y ∧ SameRay ℝ (normalDir I K ι Φ y u) (normalDir I K ι Φ' y u') := by
  constructor
  · intro e
    obtain rfl := congrArg Sigma.fst e
    exact ⟨rfl, (ray_eq_iff _ _).1 (eq_of_heq (Sigma.mk.inj e).2)⟩
  · rintro ⟨rfl, e⟩
    exact Sigma.ext rfl (heq_of_eq ((ray_eq_iff _ _).2 e))

omit [IsManifold K ∞ Y] in
/-- Different unit vectors give different points of the normal sphere bundle. -/
theorem injective_normalRay {Φ : Y × 𝔼 (k + 1) → X} {y : Y} (h : IsNormalAt I K ι Φ y) :
    Function.Injective (normalRay h) := fun u v huv => by
  have h1 := ((normalRay_eq_iff h h).1 huv).2
  exact Subtype.ext (((Function.Injective.sameRay_map_iff h.normalDir_injective).1 h1).eq_of_norm_eq
    ((mem_sphere_zero_iff_norm.1 u.2).trans (mem_sphere_zero_iff_norm.1 v.2).symm))

/-- Around each point over the submanifold there are polar coordinates, in which the direction of
the point is its ray. -/
theorem exists_isPolarAt (B : RealBlowUp I I' K ι) {b : B.carrier}
    (hb : b ∈ B.blowDown ⁻¹' range ι) :
    ∃ (k : ℕ) (Φ : Y × 𝔼 (k + 1) → X) (θ : B.carrier → Y × EuclideanHalfSpace 1 × 𝕊 k)
      (h : IsPolarAt I I' K ι B.blowDown Φ θ b),
      B.sphereEquiv ⟨b, hb⟩ = normalRay h.isNormalAt (θ b).2.2 := by
  obtain ⟨k, Φ, θ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := B.exists_polarCoordinates ⟨b, hb⟩
  rw [← h₄] at h₁ h₂
  have h : IsPolarAt I I' K ι B.blowDown Φ θ b := ⟨⟨h₁, h₂⟩, h₃, congrArg halfLineCoord h₅, h₆⟩
  refine ⟨k, Φ, θ, h, ?_⟩
  have h7 := B.mfderiv_inward ⟨b, hb⟩
  have h8 : (B.sphereEquiv ⟨b, hb⟩).1 = (θ b).1 := h₄.symm
  generalize B.sphereEquiv ⟨b, hb⟩ = s at h7 h8 ⊢
  obtain ⟨p, r⟩ := s
  obtain rfl : p = (θ b).1 := h8
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (Module.Ray.someVector_ray r).symm.trans
    ((ray_eq_iff _ _).2 (h.sameRay (r := r) h7.1 h7.2).symm)

omit [IsManifold I ∞ X] [IsManifold K ∞ Y] in
/-- The direction of a unit vector in other normal coordinates. -/
theorem exists_sameRay {m : ℕ} {Φ : Y × 𝔼 (k + 1) → X} {Φ' : Y × 𝔼 (m + 1) → X} {y : Y}
    (h : IsNormalAt I K ι Φ y) (h' : IsNormalAt I K ι Φ' y) (u : 𝕊 k) :
    ∃ w : 𝕊 m, SameRay ℝ (normalDir I K ι Φ y u) (normalDir I K ι Φ' y w) := by
  obtain ⟨Ψ, -, hΨ⟩ := h.exists_transition h'
  have h1 := hΨ.self_of_nhds.2 (u : 𝔼 (k + 1))
  set w := normalDeriv K Ψ y u
  have hw : w ≠ 0 := fun h0 => ne_zero_of_mem_unit_sphere u
    ((map_eq_zero_iff _ h.normalDir_injective).1 (by rw [h1, h0, map_zero]))
  refine ⟨⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)])⟩, ?_⟩
  rw [h1, map_smul]
  exact SameRay.sameRay_pos_smul_right _ (inv_pos.2 (norm_pos_iff.2 hw))

variable [FiniteDimensional ℝ F] [K.Boundaryless]

/-- **The lift of polar coordinates.**  For coordinates `Φ` of `X` around the submanifold the map
`(y, r, u) ↦ Φ (y, r u)` lifts to the blow-up near each point of radius zero, and this point is
sent to its ray. -/
theorem exists_lift (B : RealBlowUp I I' K ι) {Φ : Y × 𝔼 (k + 1) → X} {y : Y}
    (h : IsNormalAt I K ι Φ y) (u : 𝕊 k) :
    ∃ g : Y × EuclideanHalfSpace 1 × 𝕊 k → B.carrier,
      g (y, 0, u) = B.sphereEquiv.symm (normalRay h u) ∧
      ContMDiffAt (polarModel K k) I' ∞ g (y, 0, u) ∧
      ∀ᶠ b in 𝓝 (y, (0 : EuclideanHalfSpace 1), u), B.blowDown (g b) = Φ (polar b) := by
  have h₁ : IsPolarAt I (polarModel K k) K ι (Φ ∘ polar) Φ id
      (y, (0 : EuclideanHalfSpace 1), u) :=
    ⟨h, (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, rfl, .of_forall fun _ => rfl⟩
  obtain ⟨n, Φ', θ, h₂, h₃⟩ := B.exists_isPolarAt (B.sphereEquiv.symm (normalRay h u)).2
  have h₄ : normalRay h u = normalRay h₂.isNormalAt (θ (B.sphereEquiv.symm (normalRay h u))).2.2 :=
    (B.sphereEquiv.apply_symm_apply _).symm.trans h₃
  obtain ⟨hy, hr⟩ := (normalRay_eq_iff _ _).1 h₄
  obtain ⟨g, hg, hgs, hgb⟩ := h₁.exists_transition h₂ hy hr
  exact ⟨g, hg, hgs, hgb.mono fun b hb => hb.1⟩

omit [FiniteDimensional ℝ F] in
/-- The points of the blow-up that do not lie over the submanifold are dense. -/
theorem dense_notMem_range (B : RealBlowUp I I' K ι) : Dense {b | B.blowDown b ∉ range ι} := by
  intro b
  by_cases hb : B.blowDown b ∈ range ι
  swap
  · exact subset_closure hb
  obtain ⟨k, Φ, θ, h, -⟩ := B.exists_isPolarAt hb
  let τ := h.isLocalDiffeomorphAt.localInverse
  have hτ : θ b ∈ τ.source := h.isLocalDiffeomorphAt.localInverse_mem_source
  let p : ℝ → Y × EuclideanHalfSpace 1 × 𝕊 k := fun t => ((θ b).1, halfLineMk t, (θ b).2.2)
  have hp : Continuous p := continuous_const.prodMk (continuous_halfLineMk.prodMk continuous_const)
  have hp0 : p 0 = θ b := Prod.ext rfl (Prod.ext (by
    show halfLineMk 0 = (θ b).2.1
    rw [← h.radius, halfLineMk_coord]) rfl)
  have h1 : Tendsto (τ ∘ p) (𝓝[>] 0) (𝓝 b) := by
    have h2 : ContinuousAt (τ ∘ p) 0 := ContinuousAt.comp (by
      rw [hp0]
      exact (τ.contMDiffOn.contMDiffAt (τ.open_source.mem_nhds hτ)).continuousAt) hp.continuousAt
    have h3 := h2.tendsto
    rw [Function.comp_apply, hp0, h.isLocalDiffeomorphAt.localInverse_left_inv
      h.isLocalDiffeomorphAt.localInverse_mem_target] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [h1.eventually (eventually_isLocalDiffeomorphAt h.isLocalDiffeomorphAt),
    self_mem_nhdsWithin, (hp.continuousAt.mono_left nhdsWithin_le_nhds).eventually_mem
      (hp0 ▸ τ.open_source.mem_nhds hτ)] with t ht ht0 hts hr
  have h2 : τ (p t) ∈ I'.boundary B.carrier := by
    rw [B.boundary_eq]
    exact Or.inl hr
  have h3 := (ht.isBoundaryPoint_iff (by simp)).1 h2
  rw [Function.comp_apply, h.isLocalDiffeomorphAt.localInverse_right_inv hts] at h3
  have h4 : halfLineCoord (halfLineMk t) = 0 := (boundary_polarModel K).subset h3
  rw [halfLineCoord_mk_of_nonneg (le_of_lt ht0)] at h4
  exact (ne_of_gt ht0) h4

/-- **A real blow-up of a Hausdorff manifold is Hausdorff.** -/
theorem t2Space [T2Space X] (B : RealBlowUp I I' K ι) : T2Space B.carrier := by
  refine t2_iff_nhds.2 fun {b b'} hne => ?_
  have hπ : B.blowDown b = B.blowDown b' := tendsto_nhds_unique (l := 𝓝 b ⊓ 𝓝 b')
    ((B.contMDiff_blowDown.continuous.tendsto b).mono_left inf_le_left)
    ((B.contMDiff_blowDown.continuous.tendsto b').mono_left inf_le_right)
  by_cases hb : B.blowDown b ∈ range ι
  swap
  · exact B.bijOn_blowDown.injOn hb (show B.blowDown b' ∉ range ι from hπ ▸ hb) hπ
  have hb' : B.blowDown b' ∈ range ι := hπ ▸ hb
  obtain ⟨k, Φ, θ, h, hr⟩ := B.exists_isPolarAt hb
  obtain ⟨m, Φ', θ', h', hr'⟩ := B.exists_isPolarAt hb'
  have hy : (θ' b').1 = (θ b).1 := B.isSmoothEmbedding.isEmbedding.injective (by
    rw [← h.isNormalAt.eventually_eq.self_of_nhds, ← h'.isNormalAt.eventually_eq.self_of_nhds,
      ← h.polar_eq, ← h'.polar_eq, ← h.eventually_eq.self_of_nhds, ← h'.eventually_eq.self_of_nhds,
      hπ])
  have hn : IsNormalAt I K ι Φ' (θ b).1 := hy ▸ h'.isNormalAt
  obtain ⟨w, hw⟩ := exists_sameRay h.isNormalAt hn (θ b).2.2
  have hm : IsPolarAt I (polarModel K m) K ι (Φ' ∘ polar) Φ' id
      ((θ b).1, (0 : EuclideanHalfSpace 1), w) :=
    ⟨hn, (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, rfl, .of_forall fun _ => rfl⟩
  obtain ⟨f, hfb, hf, hfc⟩ := h.exists_transition hm rfl hw
  -- near both points the two maps to the polar coordinates agree off the submanifold
  have hl : (𝓝 b ⊓ 𝓝 b' ⊓ 𝓟 {c | B.blowDown c ∉ range ι}).NeBot := by
    refine inf_principal_neBot_iff.2 fun A hA => ?_
    obtain ⟨U, hU, V, hV, rfl⟩ := mem_inf_iff.1 hA
    obtain ⟨c, hc, hcb⟩ := B.dense_notMem_range.inter_open_nonempty (interior U ∩ interior V)
      (isOpen_interior.inter isOpen_interior)
      (hne.nonempty_of_mem (inter_mem_inf (interior_mem_nhds.2 hU) (interior_mem_nhds.2 hV)))
    exact ⟨c, ⟨interior_subset hc.1, interior_subset hc.2⟩, hcb⟩
  have hf1 : Tendsto f (𝓝 b ⊓ 𝓝 b' ⊓ 𝓟 {c | B.blowDown c ∉ range ι})
      (𝓝 ((θ b).1, (0 : EuclideanHalfSpace 1), w)) := by
    rw [← hfb]
    exact hf.continuousAt.tendsto.mono_left (inf_le_left.trans inf_le_left)
  have hθ1 : Tendsto θ' (𝓝 b ⊓ 𝓝 b' ⊓ 𝓟 {c | B.blowDown c ∉ range ι}) (𝓝 (θ' b')) :=
    h'.isLocalDiffeomorphAt.contMDiffAt.continuousAt.tendsto.mono_left
      (inf_le_left.trans inf_le_right)
  have hp := (contMDiff_polar (Y := Y) (k := m) K).continuous
  let σ := h'.isNormalAt.isLocalDiffeomorphAt.localInverse
  have hσ : σ.target ∈ 𝓝 ((θ' b').1, (0 : 𝔼 (m + 1))) :=
    σ.open_target.mem_nhds h'.isNormalAt.isLocalDiffeomorphAt.localInverse_mem_target
  have hpf := (hp.tendsto _).comp hf1
  have hpθ := (hp.tendsto _).comp hθ1
  rw [h'.polar_eq] at hpθ
  have heq : ∀ᶠ c in 𝓝 b ⊓ 𝓝 b' ⊓ 𝓟 {c | B.blowDown c ∉ range ι}, f c = θ' c := by
    have h0 : polar ((θ b).1, (0 : EuclideanHalfSpace 1), w) = ((θ' b').1, (0 : 𝔼 (m + 1))) :=
      Prod.ext hy.symm (polar_snd_eq_zero_iff.2 rfl)
    rw [h0] at hpf
    filter_upwards [hpf.eventually_mem hσ, hpθ.eventually_mem hσ,
      (hfc.filter_mono inf_le_left).filter_mono inf_le_left,
      (h'.eventually_eq.filter_mono inf_le_right).filter_mono inf_le_left,
      ((continuous_fst.tendsto _).comp hpθ).eventually h'.isNormalAt.eventually_eq,
      mem_inf_of_right (mem_principal_self _)] with c hc₁ hc₂ hc₃ hc₄ hc₅ hc₆
    have h1 : polar (f c) = polar (θ' c) := by
      refine (h'.isNormalAt.isLocalDiffeomorphAt.localInverse_left_inv hc₁).symm.trans
        (Eq.trans (congrArg _ ?_) (h'.isNormalAt.isLocalDiffeomorphAt.localInverse_left_inv hc₂))
      exact hc₃.1.trans hc₄
    have h2 : (polar (θ' c)).2 ≠ 0 := fun h2 => by
      have h3 : ((θ' c).1, (0 : 𝔼 (m + 1))) = polar (θ' c) := Prod.ext rfl h2.symm
      exact hc₆ ⟨(θ' c).1, hc₅.symm.trans ((congrArg Φ' h3).trans hc₄.symm)⟩
    rw [← polarInv_polar (mt polar_snd_eq_zero_iff.2 h2), ← h1, polarInv_polar]
    exact mt polar_snd_eq_zero_iff.2 (h1 ▸ h2)
  have hfθ : w = (θ' b').2.2 := tendsto_nhds_unique
    ((continuous_snd.snd.tendsto _).comp hf1) (((continuous_snd.snd.tendsto _).comp hθ1).congr'
      (heq.mono fun c hc => congrArg (fun x => x.2.2) hc.symm))
  have h1 : B.sphereEquiv ⟨b, hb⟩ = B.sphereEquiv ⟨b', hb'⟩ := by
    rw [hr, hr']
    exact (normalRay_eq_iff _ _).2 ⟨hy, hfθ ▸ hw⟩
  exact congrArg Subtype.val (B.sphereEquiv.injective h1)

end Manifold.RealBlowUp

end
