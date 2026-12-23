/-
Fibred charts from holomorphic discs across a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.DiscStructure
import Canon.Lemmas.EmbeddedContact.Nearby.SelfChange
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Chart

/-!
# The chart that is given by holomorphic discs

Holomorphic discs across a closed Reeb orbit give coordinates near the cylinder over the orbit in
which the planes across the cylinder are complex lines.

## Main definition

* `EmbeddedContact.Flat.discChart T m Ψ G`: these coordinates.

## Main results

* `EmbeddedContact.Flat.exists_discChart_eq`: they cover a tube.
* `EmbeddedContact.Flat.tendsto_discChart`: they depend continuously on the discs.
* `EmbeddedContact.Flat.isFibredChart_discChart`: they are a fibred chart.
-/

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Function Manifold3 Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The coordinates on the product with the line that are given by the discs `G`. -/
def discChart (T : ℝ) (m : ℂ → ℂ) (Ψ : ℝ × ℂ → M) (G : ℝ × ℂ → ℝ × ℝ × ℂ) (p : ℝ × ℝ × ℂ) :
    ℝ × M :=
  (T * p.1 + (G (T * p.2.1, m p.2.2)).1, Ψ (G (T * p.2.1, m p.2.2)).2)

variable {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ} {T ρ r r₀ c s C ε : ℝ}
  {m : ℂ → ℂ} {G : ℝ × ℂ → ℝ × ℝ × ℂ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The chart covers the tube at all heights. -/
theorem exists_discChart_eq {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hG : HasNormalDiscs K T r c G)
    (hsr : s < r) (hc : c * s ≤ 1 / 4) (hT : T ≠ 0) (hε : 0 < ε) (hm : ∀ z, ‖z‖ < 1 → m z = ε • z)
    {δ : ℝ} (hδ : δ ≤ 1) {x : ℝ × ℂ} (hx : 2 * ‖x.2‖ ≤ s) (hx' : 2 * ‖x.2‖ < ε * δ) (a : ℝ) :
    ∃ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < δ ∧ discChart T m Ψ G p = (a, Ψ x) := by
  obtain ⟨q, hq, rfl⟩ := hG.exists_snd_eq hsr hc hx
  have h1 : ‖ε⁻¹ • q.2‖ < δ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε]
    exact hq.trans_lt hx'
  refine ⟨(T⁻¹ * (a - (G q).1), T⁻¹ * q.1, ε⁻¹ • q.2), h1, ?_⟩
  have h2 : (T * (T⁻¹ * q.1), m (ε⁻¹ • q.2)) = q := by
    rw [hm _ (h1.trans_le hδ), mul_inv_cancel_left₀ hT, smul_inv_smul₀ hε.ne']
  refine Prod.ext ?_ (congrArg (fun q => Ψ (G q).2) h2)
  change T * (T⁻¹ * (a - (G q).1)) + (G (T * (T⁻¹ * q.1), m (ε⁻¹ • q.2))).1 = a
  rw [h2, mul_inv_cancel_left₀ hT, sub_add_cancel]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The charts of discs that converge uniformly converge. -/
theorem tendsto_discChart {G' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hG' : ∀ n p, ‖G' n p - G p‖ ≤ δ n) (hG : Continuous G) (hm : Continuous m) {p : ℝ × ℝ × ℂ}
    (hΨ : ContinuousAt Ψ (G (T * p.2.1, m p.2.2)).2) :
    Tendsto (fun q : ℕ × ℝ × ℝ × ℂ => discChart T m Ψ (G' q.1) q.2) (atTop ×ˢ 𝓝 p)
      (𝓝 (discChart T m Ψ G p)) := by
  have h1 : Tendsto (fun q : ℕ × ℝ × ℝ × ℂ => G' q.1 (T * q.2.2.1, m q.2.2.2)) (atTop ×ˢ 𝓝 p)
      (𝓝 (G (T * p.2.1, m p.2.2))) := by
    have h2 : Tendsto (fun q : ℕ × ℝ × ℝ × ℂ => G (T * q.2.2.1, m q.2.2.2)) (atTop ×ˢ 𝓝 p)
        (𝓝 (G (T * p.2.1, m p.2.2))) :=
      ((by fun_prop : Continuous fun p : ℝ × ℝ × ℂ => G (T * p.2.1, m p.2.2)).tendsto p).comp
        tendsto_snd
    have h3 : Tendsto (fun q : ℕ × ℝ × ℝ × ℂ => G' q.1 (T * q.2.2.1, m q.2.2.2) -
        G (T * q.2.2.1, m q.2.2.2)) (atTop ×ˢ 𝓝 p) (𝓝 0) :=
      squeeze_zero_norm (fun q => hG' q.1 _) (hδ.comp tendsto_fst)
    simpa using h3.add h2
  have h2 : Tendsto (fun q : ℕ × ℝ × ℝ × ℂ => T * q.2.1) (atTop ×ˢ 𝓝 p) (𝓝 (T * p.1)) :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ × ℂ => T * p.1).tendsto p).comp tendsto_snd
  exact (h2.add h1.fst_nhds).prodMk_nhds (hΨ.tendsto.comp h1.snd_nhds)

theorem chartDeriv_discChart (hG : ContDiff ℝ ∞ G) {p : ℝ × ℝ × ℂ}
    (hΨ : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ (G (T * p.2.1, m p.2.2)).2)
    (hm : m =ᶠ[𝓝 p.2.2] fun z => ε • z) (v : ℝ × ℝ × ℂ) :
    chartDeriv (discChart T m Ψ G) p v = tubeDeriv 1 Ψ (G (T * p.2.1, m p.2.2)).2
      (discsDeriv G (T * p.2.1, m p.2.2) (scale T ε v)) := by
  have d1 : HasFDerivAt (fun p : ℝ × ℝ × ℂ => (T * p.2.1, m p.2.2))
      (((T • ContinuousLinearMap.id ℝ ℝ).prodMap (ε • ContinuousLinearMap.id ℝ ℂ)).comp
        (.snd ℝ ℝ (ℝ × ℂ))) p :=
    (((T • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := p.2.1)).prodMap (p := p.2)
      ((ε • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.congr_of_eventuallyEq hm)).comp p
        hasFDerivAt_snd
  have d2 := (hG.differentiable (by simp) (T * p.2.1, m p.2.2)).hasFDerivAt.comp p d1
  have d3 := (hΨ.mdifferentiableAt (by simp)).hasMFDerivAt.comp p d2.snd.hasMFDerivAt
  have d4 := (hasFDerivAt_fst.const_mul T).add d2.fst
  rw [tubeDeriv_apply, one_mul]
  exact Prod.ext (DFunLike.congr_fun d4.fderiv v) ((DFunLike.congr_fun d3.mfderiv v).trans
    (congrArg (modelDeriv Ψ (G (T * p.2.1, m p.2.2)).2) (zero_add _).symm))

variable [IsManifold (𝓡 3) ∞ M]

theorem HasNormalDiscs.apply_add_mul {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    (hG : HasNormalDiscs K T r c G) (t : ℝ) (z : ℂ) (k : ℤ) :
    G (t + k * T, z) = G (t, z) + (0, k * T, 0) := by
  have h1 : Periodic (fun t => G (t, z) - (0, t, 0)) T := fun t => by
    simp only [hG.periodic]
    ext <;> simp
  have h2 : G (t + k * T, z) - (0, t + k * T, 0) = G (t, z) - (0, t, 0) := h1.int_mul k t
  rw [sub_eq_iff_eq_add.1 h2]
  ext <;> simp
  ring

/-- The structure in a thin tube. -/
theorem isLocalTube_tubeStructure (hX : IsInvariantStructure X) (hΨ : IsContactTube α T ρ Ψ H)
    (hr : r < ρ) (hi : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → (tubeDeriv 1 Ψ p).IsInvertible)
    (h0 : ∀ t a b w, tubeStructure X Ψ (t, 0) (a, b, w) = (-b, a, I * w))
    (hC : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → ‖fderiv ℝ (tubeStructure X Ψ) p‖ ≤ C) :
    IsLocalTube (tubeStructure X Ψ) T r C where
  contDiffAt p hp :=
    contDiffAt_tubeStructure hX.contDiffOn hΨ.contMDiffOn (hp.trans_lt hr) (hi p hp)
  periodic t z hz := by simpa using tubeStructure_add_mul hΨ X (p := (t, z)) (hz.trans_lt hr) 1
  apply_apply p v hp := by
    change (tubeDeriv 1 Ψ p).inverse (X _ (tubeDeriv 1 Ψ p
      ((tubeDeriv 1 Ψ p).inverse (X _ (tubeDeriv 1 Ψ p v))))) = _
    rw [(hi p hp).self_apply_inverse, hX.apply_apply, map_neg, (hi p hp).inverse_apply_self]
  apply_zero t v := h0 t v.1 v.2.1 v.2.2
  norm_fderiv_le := hC

/-- **The chart that is given by holomorphic discs** is a fibred chart. -/
theorem isFibredChart_discChart (hΨ : IsContactTube α T ρ Ψ H) (hr₀ : r₀ < ρ)
    (hi : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r₀ → (tubeDeriv 1 Ψ p).IsInvertible)
    (hK : IsLocalTube (tubeStructure X Ψ) T r₀ C) (hG : HasNormalDiscs (tubeStructure X Ψ) T r c G)
    (hsr : s < r) (hc : c * s ≤ 1 / 4) (hs : 2 * s ≤ r₀) (hε : ε ≠ 0) (hm : ContDiff ℝ ∞ m)
    (hms : ∀ z, ‖m z‖ ≤ s) (hm1 : ∀ z, ‖z‖ < 1 → m z = ε • z)
    (h : ∀ t v w, ⟪normalTerm (tubeStructure X Ψ) t v, w⟫ =
      ⟪v, normalTerm (tubeStructure X Ψ) t w⟫)
    (hγ : IsReebOrbit α' (fun t => Ψ (t, 0)) T) :
    IsFibredChart α' X 1 (range fun t => Ψ (t, 0)) (discStructure T ε m (tubeStructure X Ψ) G)
      (discChart T m Ψ G) := by
  have hT : T ≠ 0 := hγ.1.ne'
  have hm2 (z : ℂ) (hz : ‖z‖ < 1) : m =ᶠ[𝓝 z] fun z => ε • z := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz] with z hz
      using hm1 z hz
  have hq (p : ℝ × ℝ × ℂ) : ‖(G (T * p.2.1, m p.2.2)).2.2‖ ≤ r₀ :=
    (hG.norm_snd_snd_le hsr hc (p := (T * p.2.1, m p.2.2)) (hms _)).trans
      ((mul_le_mul_of_nonneg_left (hms _) two_pos.le).trans hs)
  have hΨq (p : ℝ × ℝ × ℂ) : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ (G (T * p.2.1, m p.2.2)).2 :=
    hΨ.contMDiffAt ((hq p).trans_lt hr₀)
  have hd (p v : ℝ × ℝ × ℂ) (hp : ‖p.2.2‖ < 1) := chartDeriv_discChart hG.contDiff (hΨq p)
    (hm2 _ hp) v
  refine ⟨isFibredTube_discStructure hK hG hsr hc hs hT hε hms hm (hm2 0 (by simp)) h, ?_,
    fun p => ?_, ⟨_, T, hγ, rfl, fun s t => ?_, fun a p => ?_⟩, fun p p' hp hp' h => ?_,
    fun p hp v w h => ?_, fun p hp => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => G (T * p.2.1, m p.2.2) := hG.contDiff.comp
      ((contDiff_const.mul contDiff_snd.fst).prodMk (hm.comp contDiff_snd.snd))
    exact ((contDiff_const.mul contDiff_fst).add h1.fst).contMDiff.prodMk fun p =>
      (hΨq p).comp p h1.snd.contMDiff.contMDiffAt
  · have h1 : G (T * (p + (0, 1, 0)).2.1, m (p + (0, 1, 0)).2.2) =
        G (T * p.2.1, m p.2.2) + (0, T, 0) := by
      rw [← hG.periodic]
      simp [mul_add]
    have h2 := (hΨ.eq_iff (G (T * p.2.1, m p.2.2)).2 ((G (T * p.2.1, m p.2.2)).2 + (T, 0))
      ((hq p).trans_lt hr₀) (by simpa using (hq p).trans_lt hr₀)).2 ⟨by simp, 1, by simp⟩
    refine Prod.ext ?_ ((congrArg (fun x : ℝ × ℝ × ℂ => Ψ x.2) h1).trans h2.symm)
    rw [discChart, h1]
    simp [discChart]
  · have h1 : m 0 = 0 := by simpa using hm1 0 (by simp)
    simp [discChart, h1, hG.apply_zero]
  · simp [discChart, raise, mul_add, add_right_comm]
  · obtain ⟨h1, k, hk⟩ := (hΨ.eq_iff _ _ ((hq p).trans_lt hr₀) ((hq p').trans_lt hr₀)).1
      (congrArg Prod.snd h)
    have h2 := hG.apply_add_mul (T * p.2.1) (m p.2.2) k
    have h3 : (T * p.2.1 + k * T, m p.2.2) = (T * p'.2.1, m p'.2.2) := by
      refine hG.eq_of_snd_eq hsr hc (hms _) (hms _) ?_
      rw [h2]
      exact Prod.ext hk.symm (by simpa using h1)
    have h4 := congrArg Prod.fst h
    rw [h3] at h2
    simp only [discChart, h2] at h4
    rw [Prod.mk.injEq, hm1 _ hp, hm1 _ hp'] at h3
    refine ⟨k, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simpa [hT] using h4.symm
    · have h5 : T * (p.2.1 + k) = T * p'.2.1 := by linarith [h3.1]
      simpa using (mul_left_cancel₀ hT h5).symm
    · simpa using (smul_right_injective ℂ hε h3.2).symm
  · have h1 := (hi _ (hq p)).injective ((hd p v hp).symm.trans (h.trans (hd p w hp)))
    exact injective_discsDeriv_scale hG hsr hc hT hε hms p.2 h1
  · refine ContinuousLinearMap.ext fun v =>
      (hd p (discStructure T ε m (tubeStructure X Ψ) G p.2 v) hp).trans ?_
    rw [discsDeriv_scale_discStructure hG hsr hc hT hε hms p.2]
    exact ((hi _ (hq p)).self_apply_inverse _).trans (congrArg (X (discChart T m Ψ G p).2)
      (hd p v hp).symm)

end EmbeddedContact.Flat
