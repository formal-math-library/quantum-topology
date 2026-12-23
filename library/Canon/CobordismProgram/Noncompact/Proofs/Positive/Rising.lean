import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Filtration
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical
import Canon.CobordismProgram.Noncompact.Proofs.Classes
import Canon.CobordismProgram.Noncompact.Proofs.Positive.Data

/-!
# Rising surfaces in critical data

A point of a labelled surface rises exactly when, in a frame chart there, the last time is regular
or its Hessian is positive on some vector: a curve of the member is a curve in the coordinates of a
graph through the point, along which the second derivative of the last time is seen by the Hessian
at a critical point.  So the rising class is cut out by critical data with a positive direction,
and contains the bordisms whose critical points are minima, saddles and births of indices zero and
one.

## Main results

* `CobordismProgram.Noncompact.fderiv_fderiv_comp`: the second derivative of a composite.
* `CobordismProgram.Noncompact.isRising_iff_hasCriticalPointsIn`, `risingSub_labelType_eq`,
  `birthSub_le_risingSub`.
-/

open Set Filter Canon Canon.Bordism
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (value fieldBord)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Noncompact

section Composite

variable {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup T]
  [NormedSpace ℝ T] {t : T → ℝ} {ψ : V → T} {z : V}

/-- The second derivative of a composite. -/
theorem fderiv_fderiv_comp (ht : ContDiffAt ℝ 3 t (ψ z)) (hψ : ContDiffAt ℝ 3 ψ z) (v w : V) :
    fderiv ℝ (fderiv ℝ (t ∘ ψ)) z v w =
      fderiv ℝ (fderiv ℝ t) (ψ z) (fderiv ℝ ψ z v) (fderiv ℝ ψ z w) +
        fderiv ℝ t (ψ z) (fderiv ℝ (fderiv ℝ ψ) z v w) := by
  have he : fderiv ℝ (t ∘ ψ) =ᶠ[𝓝 z] fun y ↦ (fderiv ℝ t (ψ y)).comp (fderiv ℝ ψ y) := by
    filter_upwards [hψ.eventually (by simp),
      hψ.continuousAt.eventually (ht.eventually (by simp))] with y hy hy'
    exact fderiv_comp y (hy'.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have hc : HasFDerivAt (fun y ↦ fderiv ℝ t (ψ y))
      ((fderiv ℝ (fderiv ℝ t) (ψ z)).comp (fderiv ℝ ψ z)) z :=
    ((ht.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.comp z
      (hψ.differentiableAt (by simp)).hasFDerivAt
  have hd := ((hψ.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  rw [he.fderiv_eq, (hc.clm_comp hd).fderiv]
  simp [add_comm]

/-- The second derivative along a curve. -/
theorem iteratedDeriv_two_comp {γ : ℝ → T} (ht : ContDiffAt ℝ 3 t (γ 0))
    (hγ : ContDiffAt ℝ 3 γ 0) :
    iteratedDeriv 2 (t ∘ γ) 0 = fderiv ℝ (fderiv ℝ t) (γ 0) (deriv γ 0) (deriv γ 0) +
      fderiv ℝ t (γ 0) (iteratedDeriv 2 γ 0) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply, fderiv_fderiv_comp ht hγ, fderiv_apply_one_eq_deriv]

end Composite

variable {m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  (x : StructuredFamily (fieldStructure labelType) m k b)

/-- Where every frame chart is regular or has a positive direction, the member rises. -/
theorem isRisingAt_of_isCriticalIn (p : x.family.total)
    (h : IsCriticalIn HasPositiveDirection x p) :
    IsRisingAt (fibre x.family.total p.1.2) p.1.1 := by
  obtain ⟨c, hc⟩ := Slices.exists_isFrameChart x p
  have hlast := contDiffAt_lastTime hc.contDiffAt_snd
  have key : ∀ g : ℝ → ℝ × ℝ, ContDiff ℝ ∞ g → g 0 = 0 →
      0 < iteratedDeriv 2 ((fun ξ ↦ (c ξ).2 1) ∘ g) 0 →
      IsRisingAt (fibre x.family.total p.1.2) p.1.1 := fun g hg h0 hpos ↦ by
    refine ⟨c ∘ g, (congrArg c h0).trans hc.apply_zero, ?_, fun j ↦ ?_, ?_, hpos⟩
    · exact (hg.continuous.tendsto' 0 0 h0).eventually hc.eventually_mem
    · exact ContDiffAt.comp (g := fun ξ ↦ (c ξ).1 j) 0 (by rw [h0]; exact hc.contDiffAt_fst j)
        hg.contDiffAt
    · exact ContDiffAt.comp (g := fun ξ ↦ (c ξ).2) 0 (by rw [h0]; exact hc.contDiffAt_snd)
        hg.contDiffAt
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  by_cases hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0
  · obtain ⟨w, hw⟩ := h c hc hcrit
    rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hw
    refine key (fun r ↦ r • w) (contDiff_id.smul contDiff_const) (zero_smul ℝ w) ?_
    have hg : ContDiffAt ℝ 3 (fun r : ℝ ↦ r • w) 0 := contDiffAt_id.smul contDiffAt_const
    rw [iteratedDeriv_two_comp (γ := fun r : ℝ ↦ r • w) (by rwa [zero_smul]) hg, zero_smul, hcrit,
      show deriv (fun r : ℝ ↦ r • w) 0 = w by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).deriv, zero_apply,
      add_zero]
    exact hw
  · obtain ⟨u, hu⟩ : ∃ u, 0 < fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 u := by
      by_contra hle
      simp only [not_exists, not_lt] at hle
      refine hcrit (ContinuousLinearMap.ext fun u ↦ le_antisymm (hle u) ?_)
      simpa using hle (-u)
    refine key (fun r ↦ r ^ 2 • u) ((contDiff_id.pow 2).smul contDiff_const) (by simp) ?_
    have hd : deriv (fun r : ℝ ↦ r ^ 2 • u) = fun r ↦ (2 * r) • u := funext fun r ↦ by
      simpa using ((hasDerivAt_pow 2 r).smul_const u).deriv
    have hg : ContDiffAt ℝ 3 (fun r : ℝ ↦ r ^ 2 • u) 0 :=
      (contDiffAt_id.pow 2).smul contDiffAt_const
    rw [iteratedDeriv_two_comp (γ := fun r : ℝ ↦ r ^ 2 • u) (by simpa using hlast) hg,
      iteratedDeriv_succ, iteratedDeriv_one, hd,
      show deriv (fun r : ℝ ↦ (2 * r) • u) 0 = (2 : ℝ) • u by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const u).deriv]
    simpa using hu

/-- Where a member rises, every critical frame chart has a positive direction. -/
theorem isCriticalIn_of_isRisingAt (p : x.family.total)
    (h : IsRisingAt (fibre x.family.total p.1.2) p.1.1) :
    IsCriticalIn HasPositiveDirection x p := by
  intro c hc hcrit
  obtain ⟨γ, hγ0, hγS, hγ₁, hγ₂, hpos⟩ := h
  obtain ⟨N, hN, hfam⟩ := x.family.isBordismFamily_total.exists_chart
  obtain ⟨p, hp⟩ := p
  obtain ⟨⟨e, s⟩, rfl⟩ := exists_inclPoint (hN p hp)
  let T := Submodule.span ℝ (tangentConeAt ℝ {v | (v, s) ∈ inclPoint N ⁻¹' x.family.total} e)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ :=
    hfam.exists_graph (p := (e, s)) hp rfl π hπ
  have hy := huniq _ hpW hp
  -- the last time on the graph
  let f : T → ℝ := fun y ↦ (sec (y, s)).2 1
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hsec0 : ContDiffAt ℝ ∞ (fun y ↦ sec (y, s)) (π e) := hsec.1 _ hy.1
  have hf : ContDiffAt ℝ 3 f (π e) := (((ContinuousLinearMap.proj 1).comp
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 2 → ℝ))).contDiff.contDiffAt.comp _
      hsec0).of_le h3
  have hproj : projLinear 2 N (inclPoint N (e, s) : Point 2 b.len).1 = e :=
    (congrArg (fun q : Point 2 b.len ↦ projLinear 2 N q.1) (inclPoint_eq (e, s))).trans
      (projLinear_inclLinear e)
  -- maps into the member near the point are seen on the graph
  have hread : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → Ambient 2},
      ContinuousAt g 0 → g 0 = (inclPoint N (e, s) : Point 2 b.len).1 →
      (∀ᶠ v in 𝓝 0, g v ∈ fibre x.family.total (inclPoint N (e, s) : Point 2 b.len).2) →
      (fun v ↦ sec (π (projLinear 2 N (g v)), s)) =ᶠ[𝓝 0] fun v ↦ projLinear 2 N (g v) := by
    intro V _ _ g hg hg0 hgS
    have hg0' : projLinear 2 N (g 0) = e := by rw [hg0, hproj]
    have hlim : Tendsto (fun v ↦ (projLinear 2 N (g v), s)) (𝓝 0) (𝓝 (e, s)) := by
      have h := ((projLinear 2 N).continuous.continuousAt.comp hg).prodMk
        (continuousAt_const (y := s))
      simp only [ContinuousAt, Function.comp_def, hg0'] at h
      exact h
    filter_upwards [hgS, hlim.eventually (hW.mem_nhds hpW)] with v hv hvW
    rw [inclPoint_eq] at hv
    refine (huniq _ hvW ?_).2
    show inclPoint N _ ∈ x.family.total
    rwa [inclPoint_projLinear (p := ((g v, s) : Point 2 b.len)) (hN _ hv)]
  -- the curve
  have hγc : ContinuousAt γ 0 :=
    (continuousAt_pi.2 fun j ↦ (hγ₁ j).continuousAt).prodMk hγ₂.continuousAt
  have hφs : ContDiffAt ℝ 3 (fun r ↦ π (projLinear 2 N (γ r))) 0 :=
    (π.contDiff.contDiffAt.comp (0 : ℝ)
      ((contDiffAt_pi.2 fun j : Fin N ↦ hγ₁ j).prodMk hγ₂)).of_le h3
  have hfγ : (fun r ↦ (γ r).2 1) =ᶠ[𝓝 0] f ∘ fun r ↦ π (projLinear 2 N (γ r)) := by
    filter_upwards [hread hγc hγ0 hγS] with r hr
    exact (congrFun (congrArg Prod.snd hr) 1).symm
  -- the chart
  have hψ : HasFDerivAt (fun ξ ↦ π (projLinear 2 N (c ξ))) (π.comp
      (frameMap fun i ↦ projLinear 2 N ((value x ⟨_, hp⟩).1 i))) 0 :=
    π.hasFDerivAt.comp (0 : ℝ × ℝ) (hc.hasFDerivAt_projLinear N)
  have hψs : ContDiffAt ℝ 3 (fun ξ ↦ π (projLinear 2 N (c ξ))) 0 :=
    (π.contDiff.contDiffAt.comp (0 : ℝ × ℝ) (hc.contDiffAt_projLinear N)).of_le h3
  have hfc : (fun ξ ↦ (c ξ).2 1) =ᶠ[𝓝 0] f ∘ fun ξ ↦ π (projLinear 2 N (c ξ)) := by
    filter_upwards [hread hc.continuousAt hc.apply_zero hc.eventually_mem] with ξ hξ
    exact (congrFun (congrArg Prod.snd hξ) 1).symm
  have hψ0 : π (projLinear 2 N (c 0)) = π e := by
    rw [hc.apply_zero]
    exact congrArg π hproj
  have hφ0 : π (projLinear 2 N (γ 0)) = π e := by
    rw [hγ0]
    exact congrArg π hproj
  -- its differential is onto the plane of the graph
  have hinj : Function.Injective (fderiv ℝ (fun ξ ↦ π (projLinear 2 N (c ξ))) 0) := by
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
    have hd : HasFDerivAt (fun ξ ↦ sec (π (projLinear 2 N (c ξ)), s))
        ((fderiv ℝ (fun y ↦ sec (y, s)) (π e)).comp
          (fderiv ℝ (fun ξ ↦ π (projLinear 2 N (c ξ))) 0)) 0 := by
      rw [hψ.fderiv]
      exact HasFDerivAt.comp (g := fun y ↦ sec (y, s)) (0 : ℝ × ℝ)
        (by rw [hψ0]; exact (hsec0.differentiableAt (by simp)).hasFDerivAt) hψ
    have heq := (hd.congr_of_eventuallyEq (hread hc.continuousAt hc.apply_zero
      hc.eventually_mem).symm).unique (hc.hasFDerivAt_projLinear N)
    have h0 := DFunLike.congr_fun heq ξ
    rw [ContinuousLinearMap.comp_apply, hξ, map_zero] at h0
    have hadm : (frameType 2 2).IsAdmissible
        (verticalTangent x.family.total (inclPoint N (e, s))) (value x ⟨_, hp⟩).1 :=
      (x.str : TangentField labelType x.family.total).isAdmissible ⟨_, hp⟩
    have hincl : ∀ i, inclLinear 2 N (projLinear 2 N ((value x ⟨_, hp⟩).1 i)) =
        (value x ⟨_, hp⟩).1 i := fun i ↦ by
      have h := hadm.2 i
      rw [verticalTangent_inclPoint hN] at h
      obtain ⟨u, -, hu⟩ := h
      exact (congrArg (fun a ↦ inclLinear 2 N (projLinear 2 N a)) hu.symm).trans
        ((congrArg (inclLinear 2 N) (projLinear_inclLinear u)).trans hu)
    have h := congrArg (inclLinear 2 N) h0
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_add, map_smul, hincl, map_zero] at h
    have hi := Fintype.linearIndependent_iff.1 hadm.1 ![ξ.1, ξ.2]
      (by simpa [Fin.sum_univ_two] using h.symm)
    exact Prod.ext (hi 0) (hi 1)
  have hsurj : Function.Surjective (fderiv ℝ (fun ξ ↦ π (projLinear 2 N (c ξ))) 0) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun ξ ↦ π (projLinear 2 N (c ξ))) 0 : ℝ × ℝ →ₗ[ℝ] T)) ?_).1 hinj
    rw [Module.finrank_prod, Module.finrank_self]
    exact (hfam.finrank_span_tangentConeAt hp).symm
  have hcrit' : fderiv ℝ f (π e) = 0 := by
    rw [hfc.fderiv_eq, fderiv_comp _ ((hψ0.symm ▸ hf).differentiableAt (by simp))
      hψ.differentiableAt, hψ0] at hcrit
    refine ContinuousLinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := hsurj y
    exact DFunLike.congr_fun hcrit v
  rw [hfγ.iteratedDeriv_eq 2, iteratedDeriv_two_comp (hφ0.symm ▸ hf) hφs, hφ0, hcrit',
    zero_apply, add_zero] at hpos
  obtain ⟨v, hv⟩ := hsurj (deriv (fun r ↦ π (projLinear 2 N (γ r))) 0)
  refine ⟨v, ?_⟩
  rw [criticalData_eq_ofJet hc.contDiffAt_snd]
  show 0 < fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1) 0 v v
  rw [hfc.fderiv.fderiv_eq, fderiv_fderiv_comp (hψ0.symm ▸ hf) hψs, hψ0, hcrit', zero_apply,
    add_zero, hv]
  exact hpos

/-- **Rising families are those whose critical data have positive directions.** -/
theorem isRising_iff_hasCriticalPointsIn :
    IsRising x.family ↔ HasCriticalPointsIn HasPositiveDirection x :=
  ⟨fun h p ↦ isCriticalIn_of_isRisingAt x p (h p.1 p.2),
    fun h p hp ↦ isRisingAt_of_isCriticalIn x ⟨p, hp⟩ (h ⟨p, hp⟩)⟩

/-- **The rising class of labelled bordisms is that of positive directions.** -/
theorem risingSub_labelType_eq : risingSub labelType = criticalSub HasPositiveDirection :=
  Local.Sub.ext fun z ↦ isRising_iff_hasCriticalPointsIn
    (z : StructuredFamily (fieldStructure labelType) _ _ _)

/-- Minima, saddles and births of indices zero and one leave the surfaces rising. -/
theorem birthSub_le_risingSub : Generation.birthSub ≤ risingSub labelType := by
  rw [risingSub_labelType_eq]
  intro d l z hz p c hc hcrit
  have h := hz p c hc hcrit
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at h ⊢
  exact hasPositiveDirection_of_isBirthData (fun v w ↦
    ((contDiffAt_lastTime hc.contDiffAt_snd).of_le (m := 2) (by norm_num)).isSymmSndFDerivAt
      (by simp) v w) h

end CobordismProgram.Noncompact
