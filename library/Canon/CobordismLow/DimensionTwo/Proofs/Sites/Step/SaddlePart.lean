import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCompact
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Data
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.FoldChart

/-!
# The families of saddles of one slot

A family with a concave fold form and one critical point of the last time has one in each member,
the centre of any chart.  Its data are those of saddles with a cone slope exactly when the label
at the centres agrees in sign with the first coordinate on one vector of the negative cone, a
condition linear in the label which the first coordinates of the frame satisfy themselves.  The
families whose centres lie in a given part with given slots form a subcomplex.

## Main definitions

* `CobordismLow.Sites.IsConeLabel`: the condition on the label.
* `CobordismLow.Sites.IsSaddleFamily`, `IsSaddleAt`, `saddlePart`: families of saddles.

## Main results

* `CobordismLow.Sites.FoldChart.eq_centrePoint`, `hasCriticalEverywhere_of_exists`.
* `CobordismLow.Sites.IsFoldData.isSaddle_coneSlope_iff`, `isConeLabel_slope`.
* `CobordismLow.Sites.FoldChart.hasCriticalPointsIn_iff`: the data read in a chart.
* `CobordismLow.Sites.IsSaddleFamily.piece`, `IsSaddleAt.map`: pieces, faces and degeneracies.
-/

open CategoryTheory Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo (criticalPoints isCompact_criticalPoints)
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (fieldBord value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {m m' : ℕ} {k k' : Fin 2 → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a}

namespace FoldChart

variable (C : FoldChart σ)

/-- A critical point of the last time is the centre of its member. -/
theorem eq_centrePoint {p : Point 2 a.len} (hp : p ∈ criticalPoints σ.family 1) :
    p = C.centrePoint p.2 := by
  obtain ⟨u, hu, he⟩ := C.exists_point_eq hp.1
  obtain ⟨h₀, h₁⟩ := (C.critical_iff hu).1 (by rw [he]; exact hp.2)
  rw [centrePoint, show ![C.centre p.2, 0] = u from funext fun i ↦ by
    fin_cases i
    · exact h₀.symm
    · exact h₁.symm]
  exact he.symm

/-- The centres are the critical points. -/
theorem centrePoint_mem (s : Canon.TopologicalSimplex a.len) :
    C.centrePoint s ∈ criticalPoints σ.family 1 :=
  ⟨C.point_mem (C.centre_mem s), C.critical_centre s⟩

/-- The centre is over its parameter. -/
theorem centrePoint_snd (s : Canon.TopologicalSimplex a.len) : (C.centrePoint s).2 = s :=
  C.point_snd _

/-- The centres move continuously. -/
theorem continuous_centrePoint : Continuous C.centrePoint :=
  (continuous_inclPoint C.size).comp (((C.isPatch.smooth.continuousOn.comp_continuous
    ((continuous_pi (Fin.forall_fin_two.2 ⟨C.continuous_centre, continuous_const⟩)).prodMk
      continuous_id) C.centre_mem)).prodMk continuous_id)

/-- The curvature of the critical values at the centre. -/
def curvature (s : Canon.TopologicalSimplex a.len) : ℝ :=
  iteratedDeriv 2 (fun x ↦ C.profile (x, s)) (C.centre s)

/-- The label at the centre. -/
def centreLabel (s : Canon.TopologicalSimplex a.len) : ℝ × ℝ :=
  C.labelCoord (![C.centre s, 0], s)

/-- The value at a centre: the pushed coordinates of the frame and the label. -/
theorem value_centre {s : Canon.TopologicalSimplex a.len} {p : σ.family.total}
    (hp : p.1 = C.centrePoint s) : (∀ j, (value σ p).1 j =
      inclLinear 2 C.size (fibreDeriv C.map (![C.centre s, 0], s) (C.centreFrame s j))) ∧
      (value σ p).2 = C.centreLabel s := by
  obtain rfl : p = ⟨C.centrePoint s, C.point_mem (C.centre_mem s)⟩ := Subtype.ext hp
  exact ⟨fun j ↦ (C.frameCoord_spec (C.centre_mem s) j).symm,
    (C.labelCoord_spec (C.centre_mem s)).symm⟩

end FoldChart

/-- A concave fold form with one critical point has one in each member. -/
theorem hasCriticalEverywhere_of_exists (h : IsFoldForm 1 IsConcave σ.family.total univ)
    (hne : (criticalPoints σ.family 1).Nonempty) : HasCriticalEverywhere σ := by
  obtain ⟨N, dom, φ, μ, hφ, hμ, hconc, ht⟩ := h
  set A : Set (Canon.TopologicalSimplex a.len) := Prod.snd '' criticalPoints σ.family 1
  have hcrit : ∀ q, q ∈ dom → (inclPoint N (φ q, q.2) ∈ criticalPoints σ.family 1 ↔
      q.1 1 = 0 ∧ deriv (fun x ↦ μ (x, q.2)) (q.1 0) = 0) := fun q hq ↦
    (and_iff_right (hφ.mem_inter hq).2).trans
      (fold_critical_iff one_ne_zero hφ hμ (fun q hq ↦ (ht q hq).2) hq)
  have hd : Continuous fun z : ℝ × Canon.TopologicalSimplex a.len ↦
      deriv (fun x ↦ μ (x, z.2)) z.1 :=
    ((continuousOn_univ.1 (hμ.fibreDeriv isOpen_univ).continuousOn).clm_apply
      continuous_const).congr fun z ↦
        (hμ.hasFDerivAt (q := z) trivial).hasDerivAt.deriv.symm
  have hopen : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro s₀ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ : p ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom :=
      hφ.image_eq.symm ▸ ⟨trivial, hp.1⟩
    obtain ⟨h₁, h₀⟩ := (hcrit q hq).1 hp
    have hq₀ : (![q.1 0, 0], q.2) = q := Prod.ext (funext fun i ↦ by
      fin_cases i <;> simp [h₁]) rfl
    have hc : Continuous fun z : ℝ × Canon.TopologicalSimplex a.len ↦ (![z.1, 0], z.2) :=
      (continuous_pi (Fin.forall_fin_two.2 ⟨continuous_fst, continuous_const⟩)).prodMk
        continuous_snd
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hc.continuousAt.preimage_mem_nhds
      (x := (q.1 0, q.2)) (hφ.isOpen.mem_nhds (by simpa [hq₀] using hq)))
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
    have hanti : StrictAnti (deriv fun x ↦ μ (x, q.2)) := strictAnti_of_deriv_neg fun z ↦ by
      simpa [iteratedDeriv_succ] using hconc q.2 z
    have hl : 0 < deriv (fun x ↦ μ (x, q.2)) (q.1 0 - δ / 2) :=
      h₀ ▸ hanti (by linarith)
    have hr : deriv (fun x ↦ μ (x, q.2)) (q.1 0 + δ / 2) < 0 :=
      h₀ ▸ hanti (by linarith)
    have hsnd : (inclPoint N (φ q, q.2)).2 = q.2 := by simp [inclPoint_eq]
    rw [hsnd]
    filter_upwards [hV,
      (hd.comp (Continuous.prodMk_right _)).continuousAt.eventually (eventually_gt_nhds hl),
      (hd.comp (Continuous.prodMk_right _)).continuousAt.eventually (eventually_lt_nhds hr)]
      with s hsV hsl hsr
    obtain ⟨x, hx, hx₀⟩ := intermediate_value_Icc' (by linarith)
      (hd.comp (Continuous.prodMk_left s)).continuousOn ⟨hsr.le, hsl.le⟩
    have hxd : (![x, 0], s) ∈ dom := hUV (show (x, s) ∈ U ×ˢ V from
      ⟨hδU (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]), hsV⟩)
    exact ⟨_, (hcrit _ hxd).2 ⟨rfl, hx₀⟩, by simp [inclPoint_eq]⟩
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
  have huniv : A = univ := IsClopen.eq_univ ⟨((isCompact_criticalPoints σ.family
    (i₀ := (1 : Fin 2)) fun i ↦ Fin.le_last i).image continuous_snd).isClosed, hopen⟩
    (hne.image _)
  intro s
  obtain ⟨p, hp, rfl⟩ : s ∈ A := huniv ▸ trivial
  exact ⟨p.1, hp.1, hp.2⟩

/-- The label agrees in sign with the first coordinate on a vector of the negative cone of
`c X ^ 2 / 2 + Y ^ 2`: the second vector of the frame if it lies there, else the one orthogonal to
it. -/
def IsConeLabel (c : ℝ) (M : Fin 2 → Fin 2 → ℝ) (l : ℝ × ℝ) : Prop :=
  (c * M 1 0 ^ 2 + 2 * M 1 1 ^ 2 ≤ 0 ∧ 0 < l.2 * M 1 0) ∨
    (0 < c * M 1 0 ^ 2 + 2 * M 1 1 ^ 2 ∧
      0 < frameDet M * (2 * M 1 1 * labelX M l - c * M 1 0 * labelY M l) *
        (M 1 1 * frameDet M))

/-- At a fold of negative curvature the saddles with a cone slope are those with a cone label. -/
theorem IsFoldData.isSaddle_coneSlope_iff {c κ : ℝ} {M : Fin 2 → Fin 2 → ℝ} {l : ℝ × ℝ}
    {J : CriticalData} (hJ : IsFoldData 1 c κ M l J) (hc : c < 0) (hM : frameDet M ≠ 0) :
    J.IsSaddle ∧ J.IsConeSlope ↔ IsConeLabel c M l := by
  have hdet : J.det < 0 := by
    rw [hJ.hessian.det_eq]
    have : 0 < frameDet M ^ 2 := by positivity
    nlinarith
  have hform : 0 < J.slopeForm := by rw [hJ.slopeForm_eq]; positivity
  have hVV : J.hessVV = c * M 1 0 ^ 2 + 2 * M 1 1 ^ 2 := by rw [hJ.hessian.hessVV]; ring
  have hsV : J.slopeV = M 1 0 := by rw [CriticalData.slopeV, hJ.slope]; ring
  have hN : J.normalLabel * J.normalSlope =
      2 * (frameDet M * (2 * M 1 1 * labelX M l - c * M 1 0 * labelY M l) *
        (M 1 1 * frameDet M)) := by
    rw [hJ.hessian.normalLabel_eq hM hJ.label, hJ.normalSlope_eq]
    ring
  rw [IsConeLabel, CriticalData.IsConeSlope, CriticalData.IsSaddle, ← hVV]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h.2.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁, by rwa [hJ.label, hsV] at h₂⟩
    · exact Or.inr ⟨h₁, by rw [hN] at h₂; linarith⟩
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have h₂' : 0 < J.label.2 * J.slopeV := by rwa [hJ.label, hsV]
      exact ⟨⟨hdet, Or.inl ⟨h₁, left_ne_zero_of_mul h₂'.ne'⟩⟩, hform, Or.inl ⟨h₁, h₂'⟩⟩
    · have h₂' : 0 < J.normalLabel * J.normalSlope := by rw [hN]; linarith
      exact ⟨⟨hdet, Or.inr ⟨h₁, left_ne_zero_of_mul h₂'.ne'⟩⟩, hform, Or.inr ⟨h₁, h₂'⟩⟩

/-- The first coordinates of the frame are a cone label. -/
theorem isConeLabel_slope {c : ℝ} {M : Fin 2 → Fin 2 → ℝ} (hc : c < 0) (hM : frameDet M ≠ 0) :
    IsConeLabel c M (M 0 0, M 1 0) := by
  rcases le_or_gt (c * M 1 0 ^ 2 + 2 * M 1 1 ^ 2) 0 with h | h
  · refine Or.inl ⟨h, mul_self_pos.2 fun (h0 : M 1 0 = 0) ↦ hM ?_⟩
    rw [h0] at h
    have : M 1 1 = 0 := by nlinarith [sq_nonneg (M 1 1)]
    simp [frameDet, h0, this]
  · refine Or.inr ⟨h, ?_⟩
    have hX : labelX M (M 0 0, M 1 0) = 1 := by
      rw [labelX]
      field_simp
      simp only [frameDet]
      ring
    have hY : labelY M (M 0 0, M 1 0) = 0 := by
      rw [labelY]
      field_simp
      ring
    rw [hX, hY, show frameDet M * (2 * M 1 1 * 1 - c * M 1 0 * 0) * (M 1 1 * frameDet M) =
      2 * (M 1 1 * frameDet M) ^ 2 by ring]
    have h1 : M 1 1 ≠ 0 := fun h1 ↦ by
      rw [h1] at h
      nlinarith [sq_nonneg (M 1 0)]
    positivity

/-- The cone labels form a convex set. -/
theorem IsConeLabel.combine {c : ℝ} {M : Fin 2 → Fin 2 → ℝ} {l l' : ℝ × ℝ}
    (h : IsConeLabel c M l) (h' : IsConeLabel c M l') {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (huw : u + w = 1) : IsConeLabel c M (u • l + w • l') := by
  have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < u * x + w * y := fun {x y} hx hy ↦ by
    rcases hu.eq_or_lt with rfl | hu'
    · obtain rfl : w = 1 := by linarith
      linarith
    · nlinarith [mul_pos hu' hx, mul_nonneg hw hy.le]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
  · refine Or.inl ⟨h₁, (hpos h₂ h₂').trans_eq ?_⟩
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  · exact absurd h₁ h₁'.not_ge
  · exact absurd h₁' h₁.not_ge
  · refine Or.inr ⟨h₁, (hpos h₂ h₂').trans_eq ?_⟩
    simp only [labelX, labelY, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring

/-- The data of a family with a chart are those of saddles with a cone slope exactly when the
labels at the centres are cone labels. -/
theorem FoldChart.hasCriticalPointsIn_iff (C : FoldChart σ) :
    HasCriticalPointsIn (fun J ↦ J.IsSaddle ∧ J.IsConeSlope) σ ↔
      ∀ s, IsConeLabel (C.curvature s) (C.centreFrame s) (C.centreLabel s) := by
  have hQ : IsKernelDetermined fun J : CriticalData ↦ J.IsSaddle ∧ J.IsConeSlope :=
    isKernelDetermined_isSaddle.and isKernelDetermined_isConeSlope
  have ht : ∀ q ∈ C.dom, (C.map q).2 0 = q.1 0 ∧
      (C.map q).2 1 = C.profile (q.1 0, q.2) + 1 * q.1 1 ^ 2 := fun q hq ↦
    ⟨(C.times q hq).1, by rw [(C.times q hq).2, one_mul]⟩
  refine ⟨fun h s ↦ ?_, fun h p c hc hcrit ↦ ?_⟩
  · let p : σ.family.total := ⟨C.centrePoint s, C.point_mem (C.centre_mem s)⟩
    obtain ⟨hv, hl⟩ := C.value_centre (p := p) rfl
    have hM := frameDet_ne_zero (C.linearIndependent_frameCoord (C.centre_mem s))
    have hcv : C.curvature s < 0 := C.concave s _
    have hp₁ : p.1.1 = inclLinear 2 C.size (C.map (![C.centre s, 0], s)) := by
      simp [p, centrePoint, point, inclPoint_eq]
    have hp₂ : p.1.2 = s := C.centrePoint_snd s
    have hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1
        (planeChart C.map (![C.centre s, 0], s) (C.centreFrame s)) := by
      rw [hp₁, hp₂]
      refine isFrameChart_planeChart C.isPatch.smooth C.isPatch.isOpen (C.centre_mem s)
        (fun e he ↦ ?_) fun j ↦ (hv j).symm
      have := (C.isPatch.mem_inter he).2
      rwa [inclPoint_eq] at this
    have hzero : ∀ e ∈ verticalTangent σ.family.total p.1, e.2 1 = 0 := fun e he ↦ by
      by_contra hne
      refine C.critical_centre s fun w ↦ ⟨(w 1 / e.2 1) • e,
        Submodule.smul_mem _ _ he, fun j hj ↦ ?_⟩
      obtain rfl : j = 1 := le_antisymm (Fin.le_last j) hj
      simp [div_mul_cancel₀ _ hne]
    have hcrit : fderiv ℝ (fun ξ ↦ (planeChart C.map (![C.centre s, 0], s) (C.centreFrame s) ξ).2 1)
        0 = 0 := ContinuousLinearMap.ext fun w ↦ by
      have hadm := ((σ.str : TangentField labelType σ.family.total).isAdmissible p).2
      rw [Slices.fderiv_lastTime hc w, hzero ((value σ p).1 0) (hadm 0),
        hzero ((value σ p).1 1) (hadm 1)]
      simp
    obtain ⟨-, hdata⟩ := C.isPatch.fold_criticalData one_ne_zero C.smooth ht (C.centre_mem s)
      (p := p) rfl hv hM hc hcrit
    by_contra hne
    exact (hdata hQ.not fun J hJ hJ' ↦ hne (by
      rw [← hl]
      exact (hJ.isSaddle_coneSlope_iff (by simpa [curvature] using hcv) hM).1 hJ'))
      (h p _ hc hcrit)
  · obtain ⟨u, hu, he⟩ := C.exists_point_eq p.2
    have hM := frameDet_ne_zero (C.linearIndependent_frameCoord hu)
    have hv : ∀ j, (value σ p).1 j =
        inclLinear 2 C.size (fibreDeriv C.map (u, p.1.2) (C.frameCoord (u, p.1.2) j)) := fun j ↦ by
      rw [show p = ⟨_, C.point_mem hu⟩ from Subtype.ext he.symm]
      exact (C.frameCoord_spec hu j).symm
    obtain ⟨⟨h₁, h₀⟩, hdata⟩ := C.isPatch.fold_criticalData one_ne_zero C.smooth ht hu
      (by exact he.symm) hv hM hc hcrit
    have hu₀ : u = ![C.centre p.1.2, 0] := funext fun i ↦ by
      fin_cases i
      · exact C.eq_centre h₀
      · exact h₁
    obtain ⟨hv', hl⟩ := C.value_centre (s := p.1.2) (p := p)
        (by rw [centrePoint, ← hu₀]; exact he.symm)
    refine hdata hQ fun J hJ ↦ ?_
    subst hu₀
    exact (hJ.isSaddle_coneSlope_iff (C.concave _ _) hM).2 (hl.symm ▸ h p.1.2)

/-- A family of saddles: a concave fold form with a centre in each member, whose data are those of
saddles with a cone slope. -/
structure IsSaddleFamily (σ : StructuredFamily (fieldStructure labelType) m k a) : Prop where
  /-- The form. -/
  form : IsFoldForm 1 IsConcave σ.family.total univ
  /-- The centres exist. -/
  hasCritical : HasCriticalEverywhere σ
  /-- Their data. -/
  data : HasCriticalPointsIn (fun J ↦ J.IsSaddle ∧ J.IsConeSlope) σ

/-- A family of saddles whose centres lie in the part `β` with slots `θ`. -/
structure IsSaddleAt (β : Fin m) (θ : ∀ i, Fin (k i + 1) →o Fin 2)
    (σ : StructuredFamily (fieldStructure labelType) m k a) : Prop extends IsSaddleFamily σ where
  /-- The centres lie in the part. -/
  mem_part : ∀ p ∈ criticalPoints σ.family 1, p ∈ σ.family.part β
  /-- The slots of their times. -/
  slot_eq : ∀ p ∈ criticalPoints σ.family 1, ∀ i,
    slot (σ.family.intervals i) (p.1.2 i) p.2 = θ i

/-- The centres of any chart of a family of saddles have its slots. -/
theorem IsSaddleAt.slot_centrePoint {β : Fin m} {θ : ∀ i, Fin (k i + 1) →o Fin 2}
    (h : IsSaddleAt β θ σ) (C : FoldChart σ) (s : Canon.TopologicalSimplex a.len) (i : Fin 2) :
    slot (σ.family.intervals i) ((C.centrePoint s).1.2 i) s = θ i := by
  have := h.slot_eq _ (C.centrePoint_mem s) i
  rwa [C.centrePoint_snd] at this

/-- A family of saddles has a positive chart. -/
theorem IsSaddleFamily.exists_chart (h : IsSaddleFamily σ) :
    ∃ C : FoldChart σ, C.IsPositive :=
  FoldChart.exists_isPositive h.form h.hasCritical

/-- A piece of a family of saddles which keeps the centres is one. -/
theorem IsSaddleFamily.piece {τ : StructuredFamily (fieldStructure labelType) m' k' b} {i : ℕ}
    {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (h : IsSaddleFamily σ) (hτ : Stage.IsPiece i σ τ u)
    (hc : ∀ e s, (e, u s) ∈ criticalPoints σ.family 1 → (e, s) ∈ τ.family.total) :
    IsSaddleFamily τ ∧ ∀ e s, (e, s) ∈ criticalPoints τ.family 1 ↔
      (e, u s) ∈ criticalPoints σ.family 1 := by
  have key : ∀ e s, (e, s) ∈ criticalPoints τ.family 1 ↔
      (e, u s) ∈ criticalPoints σ.family 1 := fun e s ↦
    ⟨fun he ↦ ⟨hτ.mem_total _ he.1, by rw [← hτ.verticalTangent_eq he.1]; exact he.2⟩,
      fun he ↦ ⟨hc e s he, by rw [hτ.verticalTangent_eq (hc e s he)]; exact he.2⟩⟩
  refine ⟨⟨by simpa using h.form.piece hτ, fun s ↦ ?_, h.data.piece hτ⟩, key⟩
  obtain ⟨e, he, hns⟩ := h.hasCritical (u s)
  exact ⟨e, (key e s).2 ⟨he, hns⟩⟩

/-- Pulling back along a map of simplices keeps the part and the slots. -/
theorem IsSaddleAt.map {β : Fin m} {θ : ∀ i, Fin (k i + 1) →o Fin 2}
    {σ : StructuredFamily (fieldStructure labelType) m k b} (h : IsSaddleAt β θ σ) (f : a ⟶ b) :
    IsSaddleAt β θ (σ.reindex some (fun _ ↦ OrderHom.id) f) := by
  have hpart : ∀ e s, (e, Canon.TopologicalSimplex.map f s) ∈ criticalPoints σ.family 1 →
      (e, s) ∈ (σ.reindex some (fun _ ↦ OrderHom.id) f).family.part β := fun e s he ↦
    (σ.family.mem_reindex_part (fun _ ↦ OrderHom.id) f).2
      ⟨(σ.family.isBordismFamily β).mem_box _ (h.mem_part _ he), h.mem_part _ he⟩
  obtain ⟨hτ, hiff⟩ := h.toIsSaddleFamily.piece
    (Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f) fun e s he ↦
      BordismFamily.mem_total_of_mem_part _ (hpart e s he)
  exact ⟨hτ, fun p hp ↦ hpart _ _ ((hiff _ _).1 hp), fun p hp i ↦
    (slot_reindex (σ.family.intervals i) OrderHom.id f _ p.2).trans
      (h.slot_eq _ ((hiff _ _).1 hp) i)⟩

/-- The families of saddles of one part and one slot. -/
def saddlePart (d : Local.Index 2) (β : Fin (Bridge.toCanonGamma.obj d.1).card)
    (θ : ∀ i, Fin ((d.2.unop i).len + 1) →o Fin 2) :
    ((fieldBord labelType).obj d).Subcomplex where
  obj L := {σ | IsSaddleAt β θ (σ : StructuredFamily (fieldStructure labelType) _ _ L.unop)}
  map f _ h := h.map f.unop

end CobordismLow.Sites
