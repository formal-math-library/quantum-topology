/-
Attaching a spike from a boundary point of a manifold.
-/
import Canon.Lemmas.EulerStructure.Correspondence.SpikeLines
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Attaching spikes

Let a segment of a chart lead from a boundary point `b` of a manifold to a closed region in its
interior.  The region is mapped injectively onto a larger set, its union with a spike along the
segment, which contains a neighbourhood of `b` in the manifold.

## Main results

* `EulerVect.exists_attach_of_lines`: the map, if the lines parallel to the segment enter the
  manifold and the region once.
* `EulerVect.exists_attach`: the map, for a region which is the set where a differentiable function
  is at most `r`, and a segment which is nowhere tangent to its boundary.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]

/-- A closed set in a manifold is stretched along a line of a chart up to a boundary point. -/
theorem exists_attach_of_lines {b : M} {w : E} {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ w = 1) {π : E → E}
    (hπ : ∀ x, π x = x - extChartAt I b b - ℓ (x - extChartAt I b b) • w) {D V : Set M}
    {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) {β τ : E → ℝ} (hβ : ContinuousOn β {v | ‖v‖ ≤ ρ})
    (hτ : ContinuousOn τ {v | ‖v‖ ≤ ρ})
    (hβτ : ∀ v, ‖v‖ ≤ ρ → -1 ≤ β v ∧ β v ≤ τ v ∧ τ v < c)
    (hR : ∀ x, ‖π x‖ ≤ ρ → ℓ (x - extChartAt I b b) ≤ c →
      (x ∈ range I ↔ β (π x) ≤ ℓ (x - extChartAt I b b)))
    (hD : ∀ x ∈ range I, ‖π x‖ ≤ ρ → ℓ (x - extChartAt I b b) ≤ c →
      (x ∈ (extChartAt I b).target ∧ (extChartAt I b).symm x ∈ V) ∧
        ((extChartAt I b).symm x ∈ D ↔ τ (π x) ≤ ℓ (x - extChartAt I b b)))
    {D' : Set M} (hDD' : D' ∩ V = D ∩ V) :
    ∃ ψ : M → M, ContinuousOn ψ D' ∧ InjOn ψ D' ∧ D' ⊆ ψ '' D' ∧ ψ '' D' ∈ 𝓝 b ∧
      ∀ x ∉ V, x ∈ ψ '' D' → x ∈ D' := by
  classical
  set e := extChartAt I b with he
  set p := e b with hp
  set L : Set E := {x | ‖π x‖ ≤ ρ ∧ τ (π x) ≤ ℓ (x - p) ∧ ℓ (x - p) ≤ c} with hL
  obtain ⟨Ψ, hΨc, hΨi, hΨb, hΨf, hLΨ, hΨs⟩ := exists_stretch hℓ hρ hβ hτ
    (fun v hv => (hβτ v hv).2) hπ (L := L) fun x => Iff.rfl
  set K : Set M := {z | z ∈ e.source ∧ ‖π (e z)‖ ≤ ρ ∧ ℓ (e z - p) ≤ c} with hK
  have hrange : ∀ z ∈ e.source, e z ∈ range I := fun z hz =>
    extChartAt_target_subset_range b (e.map_source hz)
  have hKV : K ⊆ V := fun z hz => by
    have := (hD _ (hrange z hz.1) hz.2.1 hz.2.2).1.2
    rwa [e.left_inv hz.1] at this
  have hKL : ∀ z ∈ D', z ∈ K → e z ∈ L := fun z hz hzK => by
    have h1 := (hD _ (hrange z hzK.1) hzK.2.1 hzK.2.2).2
    rw [e.left_inv hzK.1] at h1
    exact ⟨hzK.2.1, h1.1 (hDD'.subset ⟨hz, hKV hzK⟩).1, hzK.2.2⟩
  have hbox : ∀ x, ‖π x‖ ≤ ρ → β (π x) ≤ ℓ (x - p) → ℓ (x - p) ≤ c →
      x ∈ e.target ∧ e.symm x ∈ K := fun x h1 h2 h3 => by
    have h4 := (hD x ((hR x h1 h3).2 h2) h1 h3).1.1
    exact ⟨h4, e.map_target h4, by rwa [e.right_inv h4], by rwa [e.right_inv h4]⟩
  have hLK : ∀ x ∈ L, x ∈ e.target ∧ e.symm x ∈ K ∧ e.symm x ∈ D' := fun x hx => by
    have h1 := (hβτ _ hx.1).2.1.trans hx.2.1
    obtain ⟨h2, h3⟩ := hbox x hx.1 h1 hx.2.2
    exact ⟨h2, h3, (hDD'.superset ⟨(hD x ((hR x hx.1 hx.2.2).2 h1) hx.1 hx.2.2).2.2 hx.2.1,
      hKV h3⟩).1⟩
  have hΨK : ∀ x ∈ L, Ψ x ∈ e.target ∧ e.symm (Ψ x) ∈ K := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hΨb x hx
    exact hbox _ (h1 ▸ hx.1) (h1 ▸ h2) h3
  -- the box is compact
  have hπc : Continuous π := by
    rw [show π = fun x => x - p - ℓ (x - p) • w from funext hπ]
    fun_prop
  have hlc : Continuous fun x => ℓ (x - p) := by fun_prop
  have hKcl : IsClosed K := by
    have h1 : K = e.symm '' {x | x ∈ range I ∧ ‖π x‖ ≤ ρ ∧ ℓ (x - p) ≤ c} := by
      ext z
      refine ⟨fun hz => ⟨e z, ⟨hrange z hz.1, hz.2⟩, e.left_inv hz.1⟩, ?_⟩
      rintro ⟨x, ⟨hx, h2, h3⟩, rfl⟩
      exact (hbox x h2 ((hR x h2 h3).1 hx) h3).2
    have h2 : IsCompact {x | x ∈ range I ∧ ‖π x‖ ≤ ρ ∧ ℓ (x - p) ≤ c} := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · exact I.isClosed_range.inter ((isClosed_le hπc.norm continuous_const).inter
          (isClosed_le hlc continuous_const))
      · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨‖p‖ + ρ + (1 + c) * ‖w‖, ?_⟩
        rintro x ⟨hx, h2, h3⟩
        have h4 := ((hβτ _ h2).1).trans ((hR x h2 h3).1 hx)
        have h5 : x = p + π x + ℓ (x - p) • w := by rw [hπ]; abel
        rw [mem_closedBall_zero_iff, h5]
        refine (norm_add₃_le).trans ?_
        rw [norm_smul]
        have h6 : ‖ℓ (x - p)‖ ≤ 1 + c := by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        have := mul_le_mul_of_nonneg_right h6 (norm_nonneg w)
        linarith
    rw [h1]
    exact (h2.image_of_continuousOn ((continuousOn_extChartAt_symm b).mono fun x hx =>
      (hbox x hx.2.1 ((hR x hx.2.1 hx.2.2).1 hx.1) hx.2.2).1)).isClosed
  set ψ : M → M := K.piecewise (fun z => e.symm (Ψ (e z))) id with hψ
  have hψK : ∀ z ∈ K, ψ z = e.symm (Ψ (e z)) := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hψK' : ∀ z ∉ K, ψ z = z := fun z hz => piecewise_eq_of_notMem _ _ _ hz
  have himage : ∀ x ∈ Ψ '' L, e.symm x ∈ ψ '' D' := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hLK x hx
    exact ⟨e.symm x, h3, by rw [hψK _ h2, e.right_inv h1]⟩
  refine ⟨ψ, ?_, fun x hx y hy h => ?_, fun z hz => ?_, ?_, ?_⟩
  · refine ContinuousOn.piecewise (fun a ha => ?_) ?_ continuousOn_id
    · have haK : a ∈ K := hKcl.frontier_subset ha.2
      have h1 : ‖π (e a)‖ = ρ ∨ ℓ (e a - p) = c := by
        by_contra! h
        refine ha.2.2 (mem_interior.2 ⟨e.source ∩ e ⁻¹' {x | ‖π x‖ < ρ ∧ ℓ (x - p) < c},
          fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩, isOpen_extChartAt_preimage' b ?_, haK.1,
          lt_of_le_of_ne haK.2.1 h.1, lt_of_le_of_ne haK.2.2 h.2⟩)
        exact (isOpen_lt hπc.norm continuous_const).inter (isOpen_lt hlc continuous_const)
      rw [hΨf _ (hKL a ha.1 haK) h1, e.left_inv haK.1, id]
    · rw [hKcl.closure_eq]
      refine (continuousOn_extChartAt_symm b).comp (hΨc.comp ((continuousOn_extChartAt b).mono
        fun z hz => hz.2.1) fun z hz => hKL z hz.1 hz.2) fun z hz => (hΨK _ (hKL z hz.1 hz.2)).1
  · by_cases hxK : x ∈ K
    · by_cases hyK : y ∈ K
      · rw [hψK x hxK, hψK y hyK] at h
        have h1 := hΨi (hKL x hx hxK) (hKL y hy hyK)
          (e.symm.injOn (hΨK _ (hKL x hx hxK)).1 (hΨK _ (hKL y hy hyK)).1 h)
        exact e.injOn hxK.1 hyK.1 h1
      · rw [hψK x hxK, hψK' y hyK] at h
        exact absurd (h ▸ (hΨK _ (hKL x hx hxK)).2) hyK
    · by_cases hyK : y ∈ K
      · rw [hψK' x hxK, hψK y hyK] at h
        exact absurd (h ▸ (hΨK _ (hKL y hy hyK)).2) hxK
      · rwa [hψK' x hxK, hψK' y hyK] at h
  · by_cases hzK : z ∈ K
    · have := himage _ (hLΨ (hKL z hz hzK))
      rwa [e.left_inv hzK.1] at this
    · exact ⟨z, hz, hψK' z hzK⟩
  · refine Filter.mem_of_superset ((isOpen_extChartAt_preimage' (I := I) b
      (s := {x | ‖π x‖ < ρ / 2 ∧ ℓ (x - p) < c}) ((isOpen_lt hπc.norm continuous_const).inter
        (isOpen_lt hlc continuous_const))).mem_nhds ⟨mem_extChartAt_source b, ?_, ?_⟩)
      fun z hz => ?_
    · show ‖π p‖ < ρ / 2
      rw [hπ]
      simpa [← hp] using hρ
    · show ℓ (p - p) < c
      simpa using hc
    · have h1 := hrange z hz.1
      have h2 := himage _ (hΨs (e z) hz.2.1.le ((hR _ (by linarith [hz.2.1]) hz.2.2.le).1 h1)
        hz.2.2.le)
      rwa [e.left_inv hz.1] at h2
  · rintro x hx ⟨z, hz, rfl⟩
    by_cases hzK : z ∈ K
    · rw [hψK z hzK] at hx
      exact absurd (hKV (hΨK _ (hKL z hz hzK)).2) hx
    · rwa [hψK' z hzK]

/-- Let `D` be a closed region in the interior of a manifold, the set where a function is at most
`r`, and let a segment of a chart lead from a boundary point `b` into `D`, without being tangent to
the boundary of `D`.  Then `D` is mapped injectively onto a larger set, which contains a
neighbourhood of `b`, by a map that only moves points of a given neighbourhood `V` of the
segment.  The same holds for every set which agrees with `D` in `V`. -/
theorem exists_attach [IsManifold I 1 M] {b : M} (hb : b ∈ I.boundary M) {w : E}
    (hw : extChartAt I b b + w ∈ interior (range I)) {V : Set M} (hV : IsOpen V)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, extChartAt I b b + s • w ∈ (extChartAt I b).target ∧
      (extChartAt I b).symm (extChartAt I b b + s • w) ∈ V)
    {D : Set M} (hD : IsClosed D) (hbD : b ∉ D) {O : Set M} (hO : IsOpen O) (hDO : D ⊆ O)
    {F : M → ℝ} (hF : ContMDiffOn I 𝓘(ℝ, ℝ) 1 F O) {r : ℝ} (hDF : ∀ x ∈ O, x ∈ D ↔ F x ≤ r)
    (h1 : (extChartAt I b).symm (extChartAt I b b + w) ∈ D)
    (hreg : ∀ s ∈ Ioc (0 : ℝ) 1, (extChartAt I b).symm (extChartAt I b b + s • w) ∈ O →
      F ((extChartAt I b).symm (extChartAt I b b + s • w)) = r →
      deriv (fun t : ℝ => F ((extChartAt I b).symm (extChartAt I b b + t • w))) s ≠ 0)
    {D' : Set M} (hDD' : D' ∩ V = D ∩ V) :
    ∃ ψ : M → M, ContinuousOn ψ D' ∧ InjOn ψ D' ∧ D' ⊆ ψ '' D' ∧ ψ '' D' ∈ 𝓝 b ∧
      ∀ x ∉ V, x ∈ ψ '' D' → x ∈ D' := by
  set e := extChartAt I b with he
  set p := e b with hp
  have hpR : p ∈ range I := extChartAt_target_subset_range b (mem_extChartAt_target b)
  have hpi : p ∉ interior (range I) := (I.isBoundaryPoint_iff.1 hb).2
  have hneg : ∀ s < (0 : ℝ), p + s • w ∉ range I := fun s hs h => by
    refine hpi ?_
    have h2 := I.convex_range.combo_self_interior_mem_interior h hw (a := 1 / (1 - s))
      (b := -s / (1 - s)) (by have : 0 < 1 - s := by linarith
                              positivity) (div_pos (by linarith) (by linarith))
      (by rw [← add_div]; exact div_self (by linarith))
    convert h2 using 1
    have h3 : 1 - s ≠ 0 := by linarith
    rw [smul_add, smul_add, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
    rw [show 1 / (1 - s) + -s / (1 - s) = 1 by rw [← add_div]; exact div_self h3,
      show 1 / (1 - s) * s + -s / (1 - s) = 0 by field_simp; ring, one_smul, zero_smul, add_zero]
  have hpos : ∀ s ∈ Ioc (0 : ℝ) 1, p + s • w ∈ interior (range I) := fun s hs =>
    I.convex_range.add_smul_mem_interior hpR hw hs
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hpi (by simpa using hw)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw0
  -- the time of entrance
  have hline : Continuous fun s : ℝ => p + s • w := by fun_prop
  have hcurve : ContinuousOn (fun s : ℝ => e.symm (p + s • w)) (Icc 0 1) :=
    (continuousOn_extChartAt_symm b).comp hline.continuousOn fun s hs => (hseg s hs).1
  set S : Set ℝ := Icc 0 1 ∩ (fun s : ℝ => e.symm (p + s • w)) ⁻¹' D with hS
  have hScl : IsClosed S := hcurve.preimage_isClosed_of_isClosed isClosed_Icc hD
  have hSne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using h1⟩
  have hSbd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  obtain ⟨hT01, hTD⟩ := hScl.csInf_mem hSne hSbd
  set T := sInf S with hT
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hT01.1 fun h => hbD ?_
    have := hTD
    rw [mem_preimage, ← h, zero_smul, add_zero, hp, e.left_inv (mem_extChartAt_source b)] at this
    exact this
  have hbefore : ∀ s ∈ Ico 0 T, e.symm (p + s • w) ∉ D := fun s hs h =>
    (csInf_le hSbd ⟨⟨hs.1, hs.2.le.trans hT01.2⟩, h⟩).not_gt hs.2
  have hpT := hpos T ⟨hT0, hT01.2⟩
  have htgt : e.target ∈ 𝓝 (p + T • w) := by
    have := extChartAt_target_mem_nhdsWithin_of_mem (I := I) (hseg T hT01).1
    rwa [mem_interior_iff_mem_nhds.1 hpT |> nhdsWithin_eq_nhds.2] at this
  have hesymm : ContinuousAt e.symm (p + T • w) :=
    (continuousOn_extChartAt_symm b).continuousAt htgt
  set G : E → ℝ := fun x => F (e.symm x) with hG
  have hGd : ContDiffAt ℝ 1 G (p + T • w) := by
    have h2 : ContMDiffAt 𝓘(ℝ, E) I 1 e.symm (p + T • w) :=
      (contMDiffOn_extChartAt_symm b).contMDiffAt htgt
    exact ((hF.contMDiffAt (hO.mem_nhds (hDO hTD))).comp _ h2).contDiffAt
  have hGZ : ∀ᶠ x in 𝓝 (p + T • w), x ∈ e.symm ⁻¹' D ↔ G x ≤ r := by
    filter_upwards [hesymm.eventually (hO.mem_nhds (hDO hTD))] with x hx
    exact hDF _ hx
  have hder : HasDerivAt (fun t : ℝ => G (p + t • w)) (fderiv ℝ G (p + T • w) w) T := by
    have h2 : HasDerivAt (fun t : ℝ => p + t • w) w T := by
      simpa using ((hasDerivAt_id T).smul_const w).const_add p
    exact (hGd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt T h2
  have hlt : ∀ᶠ s in 𝓝[<] T, r < G (p + s • w) := by
    have h2 : ∀ᶠ s in 𝓝[<] T, s ∈ Ico 0 T := Ico_mem_nhdsLT hT0
    filter_upwards [h2, (hline.continuousAt.eventually hGZ).filter_mono nhdsWithin_le_nhds]
      with s hs hs'
    exact not_le.1 fun h => hbefore s hs (hs'.2 h)
  have hGT : G (p + T • w) = r := by
    refine le_antisymm (hGZ.self_of_nhds.1 hTD) ?_
    exact ge_of_tendsto (hder.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hlt.mono fun s hs => hs.le)
  have hGw : fderiv ℝ G (p + T • w) w < 0 := by
    refine lt_of_le_of_ne ?_ fun h => hreg T ⟨hT0, hT01.2⟩ (hDO hTD) hGT (hder.deriv.trans h)
    refine le_of_tendsto (hder.tendsto_slope.mono_left (nhdsWithin_mono _ fun s hs => hs.ne)) ?_
      (b := 0) (x := 𝓝[<] T)
    filter_upwards [hlt, self_mem_nhdsWithin] with s hs hs'
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (by rw [hGT]; linarith) (by linarith [mem_Iio.1 hs'])
  have hsymm : ∀ s ∈ Icc 0 T, e.target ∈ 𝓝[range I] (p + s • w) ∧
      ContinuousWithinAt e.symm (range I) (p + s • w) := fun s hs => by
    have h2 := hseg s ⟨hs.1, hs.2.trans hT01.2⟩
    have h3 := extChartAt_target_mem_nhdsWithin_of_mem (I := I) h2.1
    exact ⟨h3, (continuousOn_extChartAt_symm b _ h2.1).mono_of_mem_nhdsWithin h3⟩
  have hZ : ∀ s ∈ Ico 0 T, ∀ᶠ x in 𝓝[range I] (p + s • w), x ∉ e.symm ⁻¹' D := fun s hs =>
    (hsymm s ⟨hs.1, hs.2.le⟩).2.eventually (hD.isOpen_compl.mem_nhds (hbefore s hs))
  have hN : ∀ s ∈ Icc 0 T, e.target ∩ e.symm ⁻¹' V ∈ 𝓝[range I] (p + s • w) := fun s hs =>
    inter_mem (hsymm s hs).1
      ((hsymm s hs).2 (hV.mem_nhds (hseg s ⟨hs.1, hs.2.trans hT01.2⟩).2))
  have hπ : ∀ x, (fun x => x - p - ℓ (x - p) • w) x = x - p - ℓ (x - p) • w := fun x => rfl
  obtain ⟨ρ, hρ, c, hc, β, τ, hβ, hτ, hβτ, hR, hD₁⟩ := exists_lines I.convex_range
    I.isClosed_range hneg hT0 hpT hGZ hGd hGT hGw hZ hN hπ
  exact exists_attach_of_lines hℓ hπ hρ hc hβ hτ hβτ hR hD₁ hDD'

end EulerVect
