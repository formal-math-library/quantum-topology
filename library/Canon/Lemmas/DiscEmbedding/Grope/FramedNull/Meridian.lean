import Canon.Lemmas.DiscEmbedding.Good.TurnedDisc
import Canon.Lemmas.DiscEmbedding.Grope.Slide.Crossing
import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Canon.Lemmas.Lasagna.SphereSquare.Position.Implant
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Discs on small meridians of a sheet

Let the open set `O` be, in the chart `C`, the complement of the sheet `w = 0`.  A meridian disc
at the point `z` of the sheet is a thickened disc in `O` which near its rim is the small flat
disc normal to the sheet at `z`; a dual disc is one which near its rim is the outside of that
small disc.  Whether such discs exist for all small radii does not depend on the chart nor on the
point in a connected part of the sheet.

## Main definitions

* `DiscEmbedding.IsRimDisc`: a thickened disc in `O` with given germ at the rim.
* `DiscEmbedding.meridianGerm`, `DiscEmbedding.dualGerm`: the two germs.
* `DiscEmbedding.IsSheetChart`: a chart in which the complement of `O` is `w = 0`.
* `DiscEmbedding.HasMeridianDiscs`, `DiscEmbedding.HasDualDiscs`: discs for all small radii.

## Main results

* `DiscEmbedding.HasDualDiscs.transfer`, `DiscEmbedding.HasDualDiscs.slide`: independence of the
  chart and of the point; likewise for meridian discs.
* `DiscEmbedding.eventually_dualDisc_of_isRimDisc`: one radius gives all smaller ones.
-/

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- `δ` is a thickened disc with open disc in `O` which near its rim is the germ `g`. -/
structure IsRimDisc (J : ModelWithCorners ℝ EM HM) (O : Set M) (g δ : ℂ × ℂ → M) : Prop where
  /-- It is thickened. -/
  isLocalDiffeomorphAt : ∀ y : ℂ, ‖y‖ < 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ δ (y, 0)
  /-- Its germ at the rim. -/
  germ : ∃ η > 0, ∀ y v : ℂ, |‖y‖ - 1| < η → ‖v‖ < η → δ (y, v) = g (y, v)
  /-- Its open disc is in `O`. -/
  mem : ∀ y : ℂ, ‖y‖ < 1 → δ (y, 0) ∈ O

/-- The small flat disc of radius `c` normal to the sheet at `z`. -/
def meridianGerm (C : ℂ × ℂ → M) (z : ℂ) (c : ℝ) (p : ℂ × ℂ) : M := C (z + c • p.2, c • p.1)

/-- The outside of the small flat disc of radius `c` normal to the sheet at `z`. -/
def dualGerm (C : ℂ × ℂ → M) (z : ℂ) (c : ℝ) (p : ℂ × ℂ) : M := C (z + c • p.2, c • p.1⁻¹)

/-- A chart on `U` in which `O` is the complement of the sheet `w = 0`. -/
structure IsSheetChart (J : ModelWithCorners ℝ EM HM) (O : Set M) (C : ℂ × ℂ → M)
    (U : Set (ℂ × ℂ)) : Prop where
  /-- Its domain is open. -/
  isOpen : IsOpen U
  /-- It is regular. -/
  isLocalDiffeomorphAt : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ C p
  /-- It is injective. -/
  injOn : InjOn C U
  /-- It lands in the interior. -/
  mem_interior : ∀ p ∈ U, C p ∈ J.interior M
  /-- Outside the sheet it is in `O`. -/
  mem_iff : ∀ p ∈ U, C p ∈ O ↔ p.2 ≠ 0

/-- Meridian discs of all small radii. -/
def HasMeridianDiscs (J : ModelWithCorners ℝ EM HM) (O : Set M) (C : ℂ × ℂ → M) (z : ℂ) : Prop :=
  ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ δ, IsRimDisc J O (meridianGerm C z c) δ

/-- Dual discs of all small radii. -/
def HasDualDiscs (J : ModelWithCorners ℝ EM HM) (O : Set M) (C : ℂ × ℂ → M) (z : ℂ) : Prop :=
  ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ δ, IsRimDisc J O (dualGerm C z c) δ

variable {O : Set M} {C C' g g' δ : ℂ × ℂ → M} {U U' : Set (ℂ × ℂ)} {z z' : ℂ}

theorem norm_flipCLM_apply (b : Bool) (u : ℂ) : ‖flipCLM b u‖ = ‖u‖ := by
  rw [flipCLM_apply, PlumbedDiscs.norm_sheetFlip]

theorem flipCLM_flipCLM_apply (b : Bool) (u : ℂ) : flipCLM b (flipCLM b u) = u := by
  rw [flipCLM_apply, flipCLM_apply, sheetFlip_sheetFlip]

theorem flipCLM_inv (b : Bool) (u : ℂ) : flipCLM b u⁻¹ = (flipCLM b u)⁻¹ := by
  cases b <;> simp [flipCLM_apply, sheetFlip, map_inv₀]

/-- The flips of the two factors are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_flip (a b : Bool) (p : ℂ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q : ℂ × ℂ => (flipCLM a q.1, flipCLM b q.2)) p := by
  let L : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
    LinearEquiv.toContinuousLinearEquiv
      { ((flipCLM a).prodMap (flipCLM b) : ℂ × ℂ →L[ℝ] ℂ × ℂ).toLinearMap with
        invFun := fun q => (flipCLM a q.1, flipCLM b q.2)
        left_inv := fun q => by simp [flipCLM_flipCLM_apply]
        right_inv := fun q => by simp [flipCLM_flipCLM_apply] }
  exact L.toDiffeomorph.isLocalDiffeomorph p

/-- A rim disc with a germ equal near the rim. -/
theorem IsRimDisc.congr (h : IsRimDisc J O g δ)
    (he : ∃ η > 0, ∀ y v : ℂ, |‖y‖ - 1| < η → ‖v‖ < η → g (y, v) = g' (y, v)) :
    IsRimDisc J O g' δ := by
  obtain ⟨η, hη, hg⟩ := h.germ
  obtain ⟨η', hη', hg'⟩ := he
  exact ⟨h.isLocalDiffeomorphAt, ⟨min η η', lt_min hη hη', fun y v hy hv => by
    rw [hg y v (hy.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)),
      hg' y v (hy.trans_le (min_le_right _ _)) (hv.trans_le (min_le_right _ _))]⟩, h.mem⟩

/-- A rim disc moved by a diffeomorphism keeping `O`, with its factors flipped. -/
theorem IsRimDisc.comp (h : IsRimDisc J O g δ) (Φ : M ≃ₘ⟮J, J⟯ M)
    (hΦ : MapsTo Φ O O) (a b : Bool) :
    IsRimDisc J O (fun p => Φ (g (flipCLM a p.1, flipCLM b p.2)))
      (fun p => Φ (δ (flipCLM a p.1, flipCLM b p.2))) := by
  refine ⟨fun y hy => ?_, ?_, fun y hy => ?_⟩
  · refine IsLocalDiffeomorphAt.comp
      (f := fun p : ℂ × ℂ => δ (flipCLM a p.1, flipCLM b p.2)) (g := Φ) _ _
      (IsLocalDiffeomorphAt.comp (f := fun p : ℂ × ℂ => (flipCLM a p.1, flipCLM b p.2)) (g := δ)
        _ _ (isLocalDiffeomorphAt_flip a b _) ?_) (Φ.isLocalDiffeomorph _)
    simpa using h.isLocalDiffeomorphAt (flipCLM a y) (by rwa [norm_flipCLM_apply])
  · obtain ⟨η, hη, hg⟩ := h.germ
    exact ⟨η, hη, fun y v hy hv => congrArg Φ
      (hg _ _ (by rwa [norm_flipCLM_apply]) (by rwa [norm_flipCLM_apply]))⟩
  · show Φ (δ (flipCLM a y, flipCLM b 0)) ∈ O
    rw [map_zero]
    exact hΦ (h.mem _ (by rwa [norm_flipCLM_apply]))

variable [T2Space M]

/-- A supported family of the chart keeping the sheet is a diffeomorphism keeping `O`. -/
theorem IsSheetChart.exists_move (h : IsSheetChart J O C U) {Θ : ℝ → ℂ × ℂ → ℂ × ℂ}
    (hΘ : Manifold.IsSupportedFamily U Θ) (hkeep : ∀ t q, (Θ t q).2 = 0 ↔ q.2 = 0) :
    ∃ Φ : M ≃ₘ⟮J, J⟯ M, MapsTo Φ O O ∧ (∀ y, Φ y ∈ O → y ∈ O) ∧
      ∀ q ∈ U, Φ (C q) = C (Θ 1 q) := by
  obtain ⟨ψ, -, hoff, hon⟩ :=
    hΘ.exists_isFixingIsotopy (q := C) h.isOpen h.isLocalDiffeomorphAt h.injOn h.mem_interior
  have key : ∀ y, ψ 1 y ∈ O ↔ y ∈ O := fun y => by
    by_cases hy : y ∈ C '' U
    · obtain ⟨q, hq, rfl⟩ := hy
      rw [hon 1 q hq, h.mem_iff _ (hΘ.mapsTo 1 hq), h.mem_iff _ hq, ne_eq, hkeep]
    · rw [hoff 1 y hy]
  exact ⟨ψ 1, fun y hy => (key y).2 hy, fun y hy => (key y).1 hy, fun q hq => hon 1 q hq⟩

/-- **Change of chart.**  Two sheet charts meeting at a point of their sheets differ near it, up
to flips of the factors, by a diffeomorphism keeping `O`. -/
theorem IsSheetChart.exists_change (h : IsSheetChart J O C U) (h' : IsSheetChart J O C' U')
    (hz : (z, (0 : ℂ)) ∈ U) (hz' : (z', (0 : ℂ)) ∈ U') (he : C' (z', 0) = C (z, 0)) :
    ∃ (Φ : M ≃ₘ⟮J, J⟯ M) (a b : Bool), MapsTo Φ O O ∧ ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
      Φ (C (z + flipCLM a p.1, flipCLM b p.2)) = C' (z' + p.1, p.2) := by
  set ψ : ℂ × ℂ → ℂ × ℂ := fun q => invFunOn C U (C' q) with hψdef
  have hψd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ ψ (z', 0) :=
    IsLocalDiffeomorphAt.comp (f := C') (g := invFunOn C U) _ _
      (h'.isLocalDiffeomorphAt _ hz') (by
        rw [he]
        exact Manifold.isLocalDiffeomorphAt_invFunOn h.isOpen h.injOn hz
          (h.isLocalDiffeomorphAt _ hz))
  have hψ0 : ψ (z', 0) = (z, 0) := by
    simp only [hψdef, he, h.injOn.leftInvOn_invFunOn hz]
  have hCψ : ∀ᶠ q in 𝓝 (z', (0 : ℂ)), C (ψ q) = C' q ∧ ψ q ∈ U ∧ q ∈ U' := by
    have h1 : C '' U ∈ 𝓝 (C' (z', 0)) := (Manifold.isOpen_image_of_isLocalDiffeomorphAt h.isOpen
      h.isLocalDiffeomorphAt).mem_nhds ⟨_, hz, he.symm⟩
    filter_upwards [(h'.isLocalDiffeomorphAt _ hz').contMDiffAt.continuousAt.preimage_mem_nhds h1,
      h'.isOpen.mem_nhds hz'] with q hq hq'
    have hq2 : ∃ w ∈ U, C w = C' q := hq
    exact ⟨invFunOn_eq hq2, invFunOn_mem hq2, hq'⟩
  obtain ⟨P, hP, hψP⟩ := id hψd
  have hψs : ∀ᶠ q in 𝓝 (z', (0 : ℂ)), ContDiffAt ℝ ∞ ψ q :=
    (P.open_source.eventually_mem hP).mono fun q hq =>
      contMDiffAt_iff_contDiffAt.1 (IsLocalDiffeomorphAt.contMDiffAt ⟨P, hq, hψP⟩)
  set D := fderiv ℝ ψ (z', 0)
  have hDd : HasFDerivAt ψ D (z', 0) :=
    (hψs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hDi : Injective D := by
    intro x x' hxx
    refine (hψd.mfderivToContinuousLinearEquiv (by simp)).injective ?_
    show mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ψ (z', 0) x =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ψ (z', 0) x'
    rw [mfderiv_eq_fderiv]
    exact hxx
  have hplane : ∀ᶠ y in 𝓝 z', (ψ (y, 0)).2 = 0 := by
    filter_upwards [(Continuous.prodMk_left (0 : ℂ)).tendsto' z' (z', 0) rfl |>.eventually hCψ]
      with y hy
    by_contra hne
    exact absurd ((h.mem_iff _ hy.2.1).2 hne) fun hO =>
      (h'.mem_iff _ hy.2.2).1 (hy.1 ▸ hO) rfl
  have hD2 : ∀ u, (D (u, 0)).2 = 0 := fun u => by
    have h1 : HasFDerivAt (fun y : ℂ => (ψ (y, 0)).2) ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ))) z' :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp z'
        ((show HasFDerivAt ψ D (z', (0 : ℂ)) from hDd).comp (f := fun y : ℂ => (y, (0 : ℂ))) z'
          (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt)
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A u)
      (h1.unique ((hasFDerivAt_const (0 : ℂ) z').congr_of_eventuallyEq hplane))
  set p := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ))
  set r := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  have hpi : Injective p := (injective_iff_map_eq_zero p).2 fun u hu =>
    (Prod.ext_iff.1 (hDi (a₁ := (u, 0)) (a₂ := 0) (by
      rw [map_zero]; exact Prod.ext hu (hD2 u)))).1
  have hri : Injective r := (injective_iff_map_eq_zero r).2 fun w hw => by
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective (f := (p : ℂ →ₗ[ℝ] ℂ))).1 hpi
      (D (0, w)).1
    exact (Prod.ext_iff.1 (hDi (a₁ := ((0 : ℂ), w)) (a₂ := (u, 0))
      (Prod.ext hu.symm (hw.trans (hD2 u).symm)))).2
  obtain ⟨a, ha⟩ := exists_det_comp_flip_pos hpi true
  obtain ⟨b, hb⟩ := exists_det_comp_flip_pos hri true
  set dσ : ℂ × ℂ →L[ℝ] ℂ × ℂ := (flipCLM a).prodMap (flipCLM b)
  set σ : ℂ × ℂ → ℂ × ℂ := fun x => (z', 0) + dσ (x - (z, 0)) with hσ
  have hσd : HasFDerivAt σ dσ (z, 0) :=
    (dσ.hasFDerivAt.comp (z, (0 : ℂ)) ((hasFDerivAt_id _).sub_const _)).const_add _
  have hσ0 : σ (z, 0) = (z', 0) := by simp [σ]
  have hσs : ContDiff ℝ ∞ σ :=
    contDiff_const.add (dσ.contDiff.comp (contDiff_id.sub contDiff_const))
  have hσt : Tendsto σ (𝓝 (z, 0)) (𝓝 (z', 0)) := hσs.continuous.tendsto' _ _ hσ0
  have hGd : fderiv ℝ (ψ ∘ σ) (z, 0) = D.comp dσ :=
    ((show HasFDerivAt ψ D (σ (z, 0)) by rw [hσ0]; exact hDd).comp _ hσd).fderiv
  obtain ⟨Θ, hΘ, hkeep, hΘψ⟩ := exists_planeGerm (ψ := ψ ∘ σ) (c := (z, (0 : ℂ))) rfl
    ((hσt.eventually hψs).mono fun x hx => hx.comp x hσs.contDiffAt)
    (by rw [comp_apply, hσ0, hψ0])
    (by
      have hlin : Continuous fun y : ℂ => z' + flipCLM a (y - z) := by fun_prop
      filter_upwards [(hlin.tendsto' z z' (by simp)).eventually hplane] with y hy
      simpa [σ, dσ, comp_apply] using hy)
    (by
      rw [hGd]
      convert ha using 2
      ext u
      simp [p, dσ, flipCLM_apply, sheetFlip])
    (by
      rw [hGd]
      convert hb using 2
      ext u
      simp [r, dσ, flipCLM_apply, sheetFlip])
    h.isOpen hz
  obtain ⟨Φ, hΦ, -, hΦC⟩ := h.exists_move hΘ hkeep
  refine ⟨Φ, a, b, hΦ, ?_⟩
  set τ : ℂ × ℂ → ℂ × ℂ := fun q => (z + flipCLM a q.1, flipCLM b q.2)
  have hτc : Continuous τ := by fun_prop
  have hτ : Tendsto τ (𝓝 0) (𝓝 (z, 0)) := hτc.tendsto' _ _ (by simp [τ])
  have hsh : Tendsto (fun q : ℂ × ℂ => (z' + q.1, q.2)) (𝓝 0) (𝓝 (z', 0)) :=
    (by fun_prop : Continuous fun q : ℂ × ℂ => (z' + q.1, q.2)).tendsto' _ _ (by simp)
  filter_upwards [hτ.eventually hΘψ, hτ.eventually (h.isOpen.mem_nhds hz), hsh.eventually hCψ]
    with q hq hqU hq'
  have hστ : σ (τ q) = (z' + q.1, q.2) := by
    simp [σ, τ, dσ, flipCLM_flipCLM_apply, Prod.ext_iff]
  rw [hΦC _ hqU, hq, comp_apply, hστ, hq'.1]

/-- A bound on the size of small rim germs. -/
theorem eventually_small {P : ℂ × ℂ → Prop} (hP : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), P p) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ u v : ℂ, ‖u‖ ≤ 2 * c → ‖v‖ ≤ 2 * c → P (v, u) := by
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hP
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with c hc u v hu hv
  refine hεP ?_
  rw [dist_zero_right, Prod.norm_def]
  exact max_lt (by linarith [hc.2]) (by linarith [hc.2])

/-- **Meridian discs do not depend on the chart.** -/
theorem HasMeridianDiscs.transfer (hd : HasMeridianDiscs J O C z) (h : IsSheetChart J O C U)
    (h' : IsSheetChart J O C' U') (hz : (z, (0 : ℂ)) ∈ U) (hz' : (z', (0 : ℂ)) ∈ U')
    (he : C' (z', 0) = C (z, 0)) : HasMeridianDiscs J O C' z' := by
  obtain ⟨Φ, a, b, hΦ, hev⟩ := h.exists_change h' hz hz' he
  filter_upwards [hd, eventually_small hev, self_mem_nhdsWithin] with c ⟨δ, hδ⟩ hc (hc0 : 0 < c)
  refine ⟨_, (hδ.comp Φ hΦ b a).congr ⟨1, one_pos, fun y v hy hv => ?_⟩⟩
  simp only [meridianGerm, ← map_smul]
  refine hc _ _ ?_ ?_
  · rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith [(abs_lt.1 hy).2]
  · rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith

/-- **Dual discs do not depend on the chart.** -/
theorem HasDualDiscs.transfer (hd : HasDualDiscs J O C z) (h : IsSheetChart J O C U)
    (h' : IsSheetChart J O C' U') (hz : (z, (0 : ℂ)) ∈ U) (hz' : (z', (0 : ℂ)) ∈ U')
    (he : C' (z', 0) = C (z, 0)) : HasDualDiscs J O C' z' := by
  obtain ⟨Φ, a, b, hΦ, hev⟩ := h.exists_change h' hz hz' he
  filter_upwards [hd, eventually_small hev, self_mem_nhdsWithin] with c ⟨δ, hδ⟩ hc (hc0 : 0 < c)
  refine ⟨_, (hδ.comp Φ hΦ b a).congr ⟨1 / 2, by norm_num, fun y v hy hv => ?_⟩⟩
  simp only [dualGerm, ← map_smul, ← flipCLM_inv]
  refine hc _ _ ?_ ?_
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hc0.le, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    rw [inv_le_comm₀ (by linarith [(abs_lt.1 hy).1]) two_pos]
    linarith [(abs_lt.1 hy).1]
  · rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith

/-- The chart pushed along its sheet. -/
theorem IsSheetChart.exists_pushed (h : IsSheetChart J O C U) {N : Set ℂ} (hN : IsOpen N)
    (hNc : IsPreconnected N) (hNU : ∀ y ∈ N, (y, (0 : ℂ)) ∈ U) (hz : z ∈ N) (hz' : z' ∈ N) :
    ∃ Φ : M ≃ₘ⟮J, J⟯ M, MapsTo Φ O O ∧ IsSheetChart J O (Φ ∘ C) U ∧
      C (z', 0) = Φ (C (z, 0)) := by
  obtain ⟨Θ, hΘ, hkeep, hpush⟩ := exists_planePush h.isOpen hN hNc hNU hz hz'
  have hk : ∀ t q, (Θ t q).2 = 0 ↔ q.2 = 0 := fun t q => by rw [hkeep]
  obtain ⟨Φ, hΦ, hΦ', hΦC⟩ := h.exists_move hΘ hk
  refine ⟨Φ, hΦ, ⟨h.isOpen, fun p hp => ?_, Φ.injective.comp_injOn h.injOn, fun p hp => ?_,
    fun p hp => ?_⟩, by rw [hΦC _ (hNU z hz), hpush]⟩
  · exact IsLocalDiffeomorphAt.comp (f := C) (g := Φ) _ _ (h.isLocalDiffeomorphAt p hp)
      (Φ.isLocalDiffeomorph _)
  · show Φ (C p) ∈ J.interior M
    rw [hΦC p hp]
    exact h.mem_interior _ (hΘ.mapsTo 1 hp)
  · exact Iff.trans ⟨hΦ' _, fun h1 => hΦ h1⟩ (h.mem_iff p hp)

/-- **Meridian discs slide along the sheet.** -/
theorem HasMeridianDiscs.slide (hd : HasMeridianDiscs J O C z) (h : IsSheetChart J O C U)
    {N : Set ℂ} (hN : IsOpen N) (hNc : IsPreconnected N) (hNU : ∀ y ∈ N, (y, (0 : ℂ)) ∈ U)
    (hz : z ∈ N) (hz' : z' ∈ N) : HasMeridianDiscs J O C z' := by
  obtain ⟨Φ, hΦ, hchart, he⟩ := h.exists_pushed hN hNc hNU hz hz'
  refine HasMeridianDiscs.transfer (C := Φ ∘ C) ?_ hchart h (hNU z hz) (hNU z' hz') he
  filter_upwards [hd] with c ⟨δ, hδ⟩
  exact ⟨_, (hδ.comp Φ hΦ true true).congr ⟨1, one_pos, fun y v _ _ => by
    simp [meridianGerm, flipCLM_apply, sheetFlip]⟩⟩

/-- **Dual discs slide along the sheet.** -/
theorem HasDualDiscs.slide (hd : HasDualDiscs J O C z) (h : IsSheetChart J O C U)
    {N : Set ℂ} (hN : IsOpen N) (hNc : IsPreconnected N) (hNU : ∀ y ∈ N, (y, (0 : ℂ)) ∈ U)
    (hz : z ∈ N) (hz' : z' ∈ N) : HasDualDiscs J O C z' := by
  obtain ⟨Φ, hΦ, hchart, he⟩ := h.exists_pushed hN hNc hNU hz hz'
  refine HasDualDiscs.transfer (C := Φ ∘ C) ?_ hchart h (hNU z hz) (hNU z' hz') he
  filter_upwards [hd] with c ⟨δ, hδ⟩
  exact ⟨_, (hδ.comp Φ hΦ true true).congr ⟨1, one_pos, fun y v _ _ => by
    simp [dualGerm, flipCLM_apply, sheetFlip]⟩⟩

omit [T2Space M] in
/-- **One radius gives all smaller ones.**  A dual disc, extended inwards in the flat normal
disc, gives dual discs of all smaller radii. -/
theorem eventually_dualDisc_of_isRimDisc (h : IsSheetChart J O C U) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsub : ∀ w : ℂ, ‖w‖ ≤ 2 * c₀ → (z, w) ∈ U) (hδ : IsRimDisc J O (dualGerm C z c₀) δ) :
    HasDualDiscs J O C z := by
  classical
  obtain ⟨η, hη, hg⟩ := hδ.germ
  filter_upwards [Ioo_mem_nhdsGT hc₀] with c ⟨hc, hcc⟩
  set l := c / c₀ with hl
  have hl0 : 0 < l := div_pos hc hc₀
  have hl1 : l < 1 := (div_lt_one hc₀).2 hcc
  have hlc : l * c₀ = c := div_mul_cancel₀ c hc₀.ne'
  set δ' : ℂ × ℂ → M := fun q => if ‖q.1‖ ≤ l then δ (l⁻¹ • q.1, l • q.2) else dualGerm C z c q
  have hne : ∀ y : ℂ, l * (1 / 2) ≤ ‖y‖ → y ≠ 0 := fun y hy =>
    norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hy)
  have hval : ∀ y v : ℂ, dualGerm C z c₀ (l⁻¹ • y, l • v) = dualGerm C z c (y, v) := fun y v => by
    simp only [dualGerm, smul_smul, mul_comm c₀ l, hlc]
    congr 2
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul, mul_inv, Complex.ofReal_inv,
      inv_inv, ← mul_assoc, ← Complex.ofReal_mul, mul_comm c₀ l, hlc]
  have hnear : ∀ y : ℂ, ‖y‖ = l → δ' =ᶠ[𝓝 (y, 0)] fun q => δ (l⁻¹ • q.1, l • q.2) := by
    intro y hy
    have hev : ∀ᶠ q in 𝓝 (y, (0 : ℂ)), |‖l⁻¹ • q.1‖ - 1| < η ∧ ‖l • q.2‖ < η := by
      refine ((continuous_fst.const_smul l⁻¹).norm.sub continuous_const).abs.continuousAt
        |>.eventually_lt_const ?_ |>.and ((continuous_snd.const_smul l).norm.continuousAt
          |>.eventually_lt_const ?_)
      · simpa [norm_smul, hy, abs_of_pos hl0, hl0.ne'] using hη
      · simpa using hη
    filter_upwards [hev] with q hq
    simp only [δ']
    split_ifs
    · rfl
    · rw [hg _ _ hq.1 hq.2, hval]
  have hscale : ∀ q : ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun p : ℂ × ℂ => (l⁻¹ • p.1, l • p.2)) q := fun q =>
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
        (Units.mk0 _ (inv_ne_zero hl0.ne'))).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hl0.ne'))).toDiffeomorph.isLocalDiffeomorph q
  have hinner : ∀ y : ℂ, ‖y‖ ≤ l →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (fun q => δ (l⁻¹ • q.1, l • q.2)) (y, 0) := fun y hy =>
    IsLocalDiffeomorphAt.comp (f := fun p : ℂ × ℂ => (l⁻¹ • p.1, l • p.2)) (g := δ) _ _ (hscale _)
      (by
        rw [smul_zero]
        refine hδ.isLocalDiffeomorphAt _ ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hl0).le]
        exact ((inv_mul_le_one₀ hl0).2 hy).trans_lt one_lt_two)
  have hmemU : ∀ y : ℂ, l ≤ ‖y‖ → (z, c • y⁻¹) ∈ U := fun y hy => hsub _ (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le]
    calc c * ‖y‖⁻¹ ≤ c * l⁻¹ := by gcongr
      _ ≤ 2 * c₀ := by rw [hl, inv_div, ← mul_div_assoc, mul_comm, mul_div_assoc,
            div_self hc.ne', mul_one]; linarith)
  refine ⟨δ', fun y hy => ?_, ⟨min (1 - l) 1, lt_min (by linarith) one_pos, fun y v hy _ => ?_⟩,
    fun y hy => ?_⟩
  · rcases lt_trichotomy ‖y‖ l with hyl | hyl | hyl
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hinner y hyl.le) ?_
      filter_upwards [(continuous_fst.norm.continuousAt
        (x := (y, (0 : ℂ)))).eventually_lt_const hyl]
        with q hq
      exact (if_pos hq.le).symm
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hinner y hyl.le) (hnear y hyl).symm
    · have hy0 : y ≠ 0 := norm_pos_iff.1 (hl0.trans hyl)
      have hin : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
          (fun p : ℂ × ℂ => (z + c • p.2, c • p.1⁻¹)) (y, 0) := by
        refine isLocalDiffeomorphAt_of_leftInverse
          (g := fun p : ℂ × ℂ => (c • p.2⁻¹, c⁻¹ • (p.1 - z))) ?_ ?_ ?_
        · filter_upwards [continuous_fst.continuousAt.eventually_ne (x := (y, (0 : ℂ))) hy0]
            with p hp
          exact (contDiffAt_const.add (contDiffAt_snd.const_smul c)).prodMk
            ((contDiffAt_fst.inv hp).const_smul c)
        · refine (DifferentiableAt.const_smul ((differentiableAt_id.snd).inv ?_) c).prodMk
            (((differentiableAt_id.fst).sub_const z).const_smul c⁻¹)
          simp [hc.ne', hy0]
        · filter_upwards [continuous_fst.continuousAt.eventually_ne (x := (y, (0 : ℂ))) hy0]
            with p hp
          refine Prod.ext ?_ ?_
          · simp only [Complex.real_smul, mul_inv, inv_inv, ← mul_assoc]
            rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne'), one_mul]
          · simp [hc.ne']
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (f := fun p : ℂ × ℂ => (z + c • p.2, c • p.1⁻¹)) (g := C) _ _
          hin (by simpa using h.isLocalDiffeomorphAt _ (hmemU y hyl.le))) ?_
      filter_upwards [(continuous_fst.norm.continuousAt
        (x := (y, (0 : ℂ)))).eventually_const_lt hyl]
        with q hq
      exact (if_neg hq.not_ge).symm
  · exact if_neg (not_le.2 (by linarith [(abs_lt.1 hy).1, min_le_left (1 - l) 1]))
  · show (if ‖y‖ ≤ l then δ (l⁻¹ • y, l • (0 : ℂ)) else C (z + c • (0 : ℂ), c • y⁻¹)) ∈ O
    split_ifs with hyl
    · rw [smul_zero]
      rcases hyl.lt_or_eq with h1 | h1
      · refine hδ.mem _ ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hl0).le]
        exact (inv_mul_lt_one₀ hl0).2 h1
      · rw [hg _ _ (by simp [h1, abs_of_pos hl0, hl0.ne', hη]) (by simpa using hη)]
        show C (z + c₀ • (0 : ℂ), _) ∈ O
        have hn : ‖c₀ • (l⁻¹ • y)⁻¹‖ = c₀ := by
          simp [h1, abs_of_pos hl0, abs_of_pos hc₀, hl0.ne']
        rw [smul_zero, add_zero, h.mem_iff _ (hsub _ (by rw [hn]; linarith))]
        exact norm_pos_iff.1 (by rw [hn]; exact hc₀)
    · rw [smul_zero, add_zero, h.mem_iff _ (hmemU y (le_of_lt (not_le.1 hyl)))]
      exact smul_ne_zero hc.ne' (inv_ne_zero (norm_pos_iff.1 (hl0.trans (not_le.1 hyl))))

end DiscEmbedding
