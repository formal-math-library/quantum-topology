import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalOpen
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalSet
import Canon.Lemmas.CobordismLow.Generic.CubicIsolation

/-!
# Framed functions have finitely many critical points on each member

At a critical point with framed data every vector in the kernel of the Hessian is a multiple of
one on which the cubic term does not vanish, so the point is isolated among the critical points
of its member.  These form a compact set, hence a finite one.

## Main results

* `CobordismLow.DimensionTwo.Framed.IsFrameChart.eventually_exists`: frame charts cover.
* `CobordismLow.DimensionTwo.Framed.finite_criticalPoints`: the finiteness.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k b}

/-- In a graph of the family the tangents at a critical point have no last time. -/
theorem graph_time_eq_zero {N : ℕ} (hN : ∀ z ∈ σ.family.total, ∀ j, N ≤ j → z.1.1 j = 0)
    {T : Submodule ℝ (Coords N)} (π : Coords N →L[ℝ] T) (hπ : ∀ y : T, π y = y)
    {O : Set (T × TopologicalSimplex b.len)} (hO : IsOpen O)
    {W : Set (Coords N × TopologicalSimplex b.len)} (hW : IsOpen W)
    {sec : T × TopologicalSimplex b.len → Coords N} (hsec : IsSmoothAlongFibres sec O)
    (hval : ∀ x ∈ O, (sec x, x.2) ∈ inclPoint N ⁻¹' σ.family.total ∧ π (sec x) = x.1)
    (huniq : ∀ q ∈ W, q ∈ inclPoint N ⁻¹' σ.family.total →
      (π q.1, q.2) ∈ O ∧ sec (π q.1, q.2) = q.1)
    {z : Point 2 b.len} (hz : z ∈ criticalPoints σ.family 1)
    (hzW : (projLinear 2 N z.1, z.2) ∈ W) (w : T) :
    (fibreDeriv sec (π (projLinear 2 N z.1), z.2) w).2 1 = 0 := by
  have hincl : inclPoint N (projLinear 2 N z.1, z.2) = z := inclPoint_projLinear (hN z hz.1)
  have hw : inclLinear 2 N (fibreDeriv sec (π (projLinear 2 N z.1), z.2) w) ∈
      verticalTangent σ.family.total z := by
    rw [← congrArg (verticalTangent σ.family.total) hincl, verticalTangent_inclPoint hN,
      span_tangentConeAt_of_graph π hπ hO hW hsec hval huniq hzW
        (show inclPoint N _ ∈ σ.family.total by rw [hincl]; exact hz.1)]
    exact ⟨_, ⟨w, rfl⟩, rfl⟩
  rw [← Slices.span_frame_eq σ ⟨z, hz.1⟩] at hw
  let τ : Ambient 2 →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp (LinearMap.snd ℝ (ℕ → ℝ) _)
  exact (Submodule.span_le (p := LinearMap.ker τ)).2
    (range_subset_iff.2 ((mem_criticalPoints_iff ⟨z, hz.1⟩).1 hz)) hw

/-- A projection onto the tangent plane at the centre of a frame chart reads its two vectors
injectively. -/
theorem injective_frameReading {N : ℕ}
    (hN : ∀ z ∈ σ.family.total, ∀ j, N ≤ j → z.1.1 j = 0) {p : σ.family.total}
    {T : Submodule ℝ (Coords N)} (π : Coords N →L[ℝ] T) (hπ : ∀ y : T, π y = y)
    (hT : T = Submodule.span ℝ (tangentConeAt ℝ
      {e | (e, p.1.2) ∈ inclPoint N ⁻¹' σ.family.total} (projLinear 2 N p.1.1))) :
    Function.Injective (π.comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (projLinear 2 N ((value σ p).1 0)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (projLinear 2 N ((value σ p).1 1)))) := by
  have hadm := (σ.str : TangentField labelType σ.family.total).isAdmissible p
  have hv : ∀ i, ∃ y : T, inclLinear 2 N y = (value σ p).1 i := fun i ↦ by
    have h := hadm.2 i
    rw [← inclPoint_projLinear (hN p.1 p.2), verticalTangent_inclPoint hN] at h
    obtain ⟨y, hy, he⟩ := h
    exact ⟨⟨y, hT ▸ hy⟩, he⟩
  choose y hy using hv
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  have hAy : w.1 • y 0 + w.2 • y 1 = 0 := by
    rw [← hw]
    simp [← hy, projLinear_inclLinear, hπ]
  have h := congrArg (fun z : T ↦ inclLinear 2 N z) hAy
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, hy, ZeroMemClass.coe_zero,
    map_zero] at h
  have hi := Fintype.linearIndependent_iff.1 hadm.1 ![w.1, w.2]
    (by simpa [Fin.sum_univ_two] using h)
  exact Prod.ext (hi 0) (hi 1)

/-- The points of a member near the centre of a frame chart are values of the chart near zero, and
a critical one among them is a critical point of the last time in the chart. -/
theorem IsFrameChart.eventually_exists {p : σ.family.total} {c : ℝ × ℝ → Ambient 2}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c) {V : Set (ℝ × ℝ)}
    (hV : V ∈ 𝓝 0) :
    ∀ᶠ z in 𝓝 p.1, z ∈ criticalPoints σ.family 1 → z.2 = p.1.2 →
      ∃ ξ ∈ V, c ξ = z.1 ∧ fderiv ℝ (fun η ↦ (c η).2 1) ξ = 0 := by
  obtain ⟨N, hN, hfam⟩ := σ.family.isBordismFamily_total.exists_chart
  let pr : Point 2 b.len → ((Fin N → ℝ) × (Fin 2 → ℝ)) × TopologicalSimplex b.len :=
    fun z ↦ (projLinear 2 N z.1, z.2)
  have hpr : Continuous pr :=
    ((projLinear 2 N).continuous.comp continuous_fst).prodMk continuous_snd
  have hincl : ∀ z ∈ σ.family.total, inclPoint N (pr z) = z := fun z hz ↦
    inclPoint_projLinear (hN z hz)
  have hprS : ∀ z ∈ σ.family.total, pr z ∈ inclPoint N ⁻¹' σ.family.total := fun z hz ↦ by
    rw [mem_preimage, hincl z hz]
    exact hz
  let T := Submodule.span ℝ
    (tangentConeAt ℝ {e | (e, (pr p.1).2) ∈ inclPoint N ⁻¹' σ.family.total} (pr p.1).1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ :=
    hfam.exists_graph (p := pr p.1) (hprS p.1 p.2) rfl π hπ
  -- the chart read in the graph
  let g : ℝ × ℝ → T := fun ξ ↦ π (projLinear 2 N (c ξ))
  have hg : ContDiffAt ℝ 1 g 0 :=
    (π.contDiff.contDiffAt.comp 0 (hc.contDiffAt_projLinear N)).of_le (by simp)
  set A : ℝ × ℝ →L[ℝ] T := π.comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (projLinear 2 N ((value σ p).1 0)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (projLinear 2 N ((value σ p).1 1))) with hA
  have hgA : HasFDerivAt g A 0 := π.hasFDerivAt.comp 0 (hc.hasFDerivAt_projLinear N)
  have hAinj : Function.Injective A := injective_frameReading hN π hπ (p := p) rfl
  let B : (ℝ × ℝ) ≃L[ℝ] T := (LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hAinj (by
    rw [Module.finrank_prod, Module.finrank_self]
    exact (hfam.finrank_span_tangentConeAt (hprS p.1 p.2)).symm)).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt g (B : ℝ × ℝ →L[ℝ] T) 0 :=
    hg.hasStrictFDerivAt' (hgA.congr_fderiv (ContinuousLinearMap.ext fun w ↦ rfl)) one_ne_zero
  -- near zero the chart is the graph of its projection
  have hgood : ∀ᶠ ξ in 𝓝 0, ξ ∈ V ∧ DifferentiableAt ℝ g ξ ∧ (g ξ, p.1.2) ∈ O ∧
      projLinear 2 N (c ξ) = sec (g ξ, p.1.2) ∧ (c ξ, p.1.2) ∈ σ.family.total := by
    have hcW : ∀ᶠ ξ in 𝓝 0, pr (c ξ, p.1.2) ∈ W := by
      have h : ContinuousAt (fun ξ ↦ pr (c ξ, p.1.2)) 0 :=
        hpr.continuousAt.comp (hc.continuousAt.prodMk continuousAt_const)
      refine h.eventually (hW.mem_nhds ?_)
      show pr (c 0, p.1.2) ∈ W
      rw [hc.apply_zero]
      exact hpW
    filter_upwards [hV, (hg.eventually (by simp)).mono fun ξ h ↦ h.differentiableAt one_ne_zero,
      hc.eventually_mem, hcW] with ξ h₁ h₂ h₃ h₄
    obtain ⟨h₅, h₆⟩ := huniq _ h₄ (hprS _ h₃)
    exact ⟨h₁, h₂, h₅, h₆.symm, h₃⟩
  have hgood' := eventually_eventually_nhds.2 hgood
  have himg : g '' {ξ | ∀ᶠ η in 𝓝 ξ, η ∈ V ∧ DifferentiableAt ℝ g η ∧ (g η, p.1.2) ∈ O ∧
      projLinear 2 N (c η) = sec (g η, p.1.2) ∧ (c η, p.1.2) ∈ σ.family.total} ∈
      𝓝 (π (pr p.1).1) := by
    have h0 : g 0 = π (pr p.1).1 := by simp [g, pr, hc.apply_zero]
    rw [← h0, ← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map hgood'
  filter_upwards [hpr.continuousAt.eventually (hW.mem_nhds hpW),
    ((π.continuous.comp hpr.fst).continuousAt).eventually himg] with z hzW hzg hz hzs
  obtain ⟨ξ, hξ, hgξ⟩ := hzg
  obtain ⟨hξV, hdg, hξO, hcξ, hξS⟩ := hξ.self_of_nhds
  have hpz : ((g ξ, p.1.2) : T × TopologicalSimplex b.len) = (π (pr z).1, (pr z).2) :=
    Prod.ext hgξ hzs.symm
  have hsz : sec (g ξ, p.1.2) = (pr z).1 :=
    (congrArg sec hpz).trans (huniq _ hzW (hprS z hz.1)).2
  have hcz : c ξ = z.1 := by
    have e := (hincl _ hξS).symm
    rw [show pr (c ξ, p.1.2) = (projLinear 2 N (c ξ), p.1.2) from rfl, hcξ, hsz] at e
    have e' : (((pr z).1, p.1.2) : _ × TopologicalSimplex b.len) = pr z := Prod.ext rfl hzs.symm
    rw [e'] at e
    exact congrArg Prod.fst (e.trans (hincl z hz.1))
  refine ⟨ξ, hξV, hcz, ?_⟩
  -- the tangent space there has no last time
  have hdsec : ∀ w, (fibreDeriv sec (g ξ, p.1.2) w).2 1 = 0 := fun w ↦ by
    rw [hpz]
    exact graph_time_eq_zero hN π hπ hO hW hsec hval huniq hz hzW w
  have heq : (fun η ↦ (c η).2 1) =ᶠ[𝓝 ξ] fun η ↦ (sec (g η, p.1.2)).2 1 :=
    hξ.mono fun η hη ↦ by
      show (projLinear 2 N (c η)).2 1 = _
      rw [hη.2.2.2.1]
  have hlast := (lastTimeLinear N).hasFDerivAt.comp ξ
      (HasFDerivAt.comp (g := fun e ↦ sec (e, p.1.2)) ξ (hsec.hasFDerivAt hξO) hdg.hasFDerivAt)
  rw [heq.fderiv_eq]
  refine hlast.fderiv.trans (ContinuousLinearMap.ext fun w ↦ ?_)
  exact hdsec _

/-- Framed data at a critical point leave no kernel vector without cubic term. -/
theorem exists_smul_cubic_ne_zero {c : ℝ × ℝ → Ambient 2} {a : ℝ × ℝ}
    (hc : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0) (h : (criticalData c a).IsFramed) {w : ℝ × ℝ}
    (hw : w ≠ 0) (hker : fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1) 0 w = 0) :
    ∃ (u : ℝ × ℝ) (r : ℝ), w = r • u ∧
      iteratedDeriv 3 (fun t : ℝ ↦ (c (t • u)).2 1) 0 ≠ 0 := by
  set J := criticalData c a with hJ
  set H := fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1) 0
  have hH : ∀ v v', J.hessian v v' = H v v' := fun v v' ↦ by
    rw [hJ, criticalData_eq_ofJet hc]
    rfl
  have hsym : H (0, 1) (1, 0) = H (1, 0) (0, 1) :=
    ((contDiffAt_lastTime hc).of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) _ _
  have hw' : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    apply Prod.ext <;> simp
  have e₁ : w.1 * J.hessXX + w.2 * J.hessXV = 0 := by
    have := DFunLike.congr_fun hker ((1 : ℝ), (0 : ℝ))
    rw [hw', map_add, map_smul, map_smul] at this
    simpa [CriticalData.hessXX, CriticalData.hessXV, hH, hsym] using this
  have e₂ : w.1 * J.hessXV + w.2 * J.hessVV = 0 := by
    have := DFunLike.congr_fun hker ((0 : ℝ), (1 : ℝ))
    rw [hw', map_add, map_smul, map_smul] at this
    simpa [CriticalData.hessXV, CriticalData.hessVV, hH] using this
  have hdet : J.det = 0 := by
    by_contra hd
    refine hw (Prod.ext ?_ ?_)
    · exact (mul_eq_zero.1 (show w.1 * J.det = 0 by
        rw [CriticalData.det]
        linear_combination J.hessVV * e₁ - J.hessXV * e₂)).resolve_right hd
    · exact (mul_eq_zero.1 (show w.2 * J.det = 0 by
        rw [CriticalData.det]
        linear_combination J.hessXX * e₂ - J.hessXV * e₁)).resolve_right hd
  have hbirth : ∀ {x y : ℝ}, 0 < x * y → y ≠ 0 := fun h ↦ right_ne_zero_of_mul h.ne'
  have hnormal : J.hessVV ≠ 0 → w = (w.1 / J.hessVV) • J.normalVector := fun ha ↦ by
    refine Prod.ext ?_ ?_
    · simp [CriticalData.normalVector, ha]
    · simp only [CriticalData.normalVector, Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith
  rcases h with h | h | h | ⟨-, ⟨ha, hcub⟩ | ⟨ha, hcc, hcub⟩⟩ | ⟨-, ha, -, hcub⟩
  · exact absurd hdet h.2.ne'
  · exact absurd hdet h.1.ne
  · exact absurd hdet h.2.1.ne'
  · exact ⟨_, _, hnormal ha.ne', hbirth hcub⟩
  · refine ⟨((0 : ℝ), (1 : ℝ)), w.2, ?_, hbirth hcub⟩
    have hb : J.hessXV = 0 := by
      simpa [CriticalData.det, ha] using hdet
    have hw₁ : w.1 = 0 := by simpa [hb, hcc.ne'] using e₁
    apply Prod.ext <;> simp [hw₁]
  · exact ⟨_, _, hnormal ha.ne, hbirth hcub⟩

/-- **Finitely many critical points.** A member with framed data has finitely many critical
points. -/
theorem finite_criticalPoints (hσ : HasCriticalPointsIn CriticalData.IsFramed σ)
    (s : TopologicalSimplex b.len) :
    (criticalPoints σ.family 1 ∩ Prod.snd ⁻¹' {s}).Finite := by
  have hK : IsCompact (criticalPoints σ.family 1 ∩ Prod.snd ⁻¹' {s}) :=
    (isCompact_criticalPoints σ.family fun i ↦ Fin.le_last i).inter_right
      (isClosed_singleton.preimage continuous_snd)
  refine hK.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 ?_))
  rintro p ⟨hp, hps⟩
  rw [← disjoint_iff]
  refine disjoint_principal_right.2 ?_
  obtain ⟨c, hc⟩ := Slices.exists_isFrameChart σ ⟨p, hp.1⟩
  have hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 :=
    (Slices.fderiv_lastTime_eq_zero_iff hc).2 ((mem_criticalPoints_iff ⟨p, hp.1⟩).1 hp)
  have hiso := eventually_fderiv_ne_zero_of_cubic (contDiffAt_lastTime hc.contDiffAt_snd) hcrit
    fun w hw hker ↦ exists_smul_cubic_ne_zero hc.contDiffAt_snd (hσ _ c hc hcrit) hw hker
  rw [eventually_nhdsWithin_iff] at hiso
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [hc.eventually_exists hiso] with z hz hzne hzK
  obtain ⟨ξ, hξ, hcξ, hd⟩ := hz hzK.1 ((hzK.2 : z.2 = s).trans (hps : p.2 = s).symm)
  refine hξ (fun h0 ↦ hzne (Prod.ext ?_ ((hzK.2 : z.2 = s).trans (hps : p.2 = s).symm))) hd
  rw [← hcξ, show ξ = 0 from h0, hc.apply_zero]

end CobordismLow.DimensionTwo.Framed
