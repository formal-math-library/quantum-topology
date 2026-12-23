/-
Skein-valued counts for the shifted conormal of a knot and flat almost complex structures.
-/
import Canon.Lemmas.BareCurves.Leg.Forms
import Canon.Lemmas.BareCurves.Leg.Sheets
import Canon.Lemmas.BareCurves.Path.Carry
import Canon.Lemmas.BareCurves.Path.ClosedSeries
import Canon.Lemmas.BareCurves.Path.FlatPath
import Canon.Lemmas.BareCurves.Path.TotalSeries

/-!
# Skein-valued counts for flat structures

The counts with boundary on the shifted conormal of a knot are the same for the complex structure of
the resolved conifold and for all structures that are flat near the conormal.

## Main result

* `BareCurves.IsFlatConormal.exists_isFlatBrane`: the brane data.
-/

open AlgebraicTopology ConifoldTransition Filter KnotContact Manifold Set SkeinCount Topology
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {i : thickening Annulus.region → X} {K : SpaceKnot} {b g : ℝ → ℝ}
  {N N' : ℝ → Space} {R h : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
  {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
  {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
  {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)}

/-- A path between two numbers. -/
private def mix (a b t : ℝ) : ℝ := a + Real.smoothTransition t * (b - a)

private theorem contDiff_mix (a b : ℝ) : ContDiff ℝ ∞ (mix a b) :=
  contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)

private theorem mix_zero (a b : ℝ) : mix a b 0 = a := by simp [mix]

private theorem mix_one (a b : ℝ) : mix a b 1 = b := by simp [mix]

private theorem mix_self (a t : ℝ) : mix a a t = a := by simp [mix]

private theorem mix_mem {S : Set ℝ} (hS : Convex ℝ S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (t : ℝ) :
    mix a b t ∈ S := by
  have h1 := hS ha hb (a := 1 - Real.smoothTransition t) (b := Real.smoothTransition t)
    (by linarith [Real.smoothTransition.le_one t]) (Real.smoothTransition.nonneg t) (by ring)
  convert h1 using 1
  simp only [mix, smul_eq_mul]
  ring

/-- **Brane data for flat structures**: the brane data `B` for the complex structure at the shifted
conormal of a knot can be made flat, with any slope and over any ball, and this does not change the
values of the counts of the curves without closed components, of all curves and of the closed
curves. -/
theorem IsFlatConormal.exists_isFlatBrane (hK : IsFlatConormal E K b g N N' R h e i)
    (hF : IsShiftedConormal γ F) (hF' : IsProperSolidTorus F)
    (hi : ∀ x, e (i (torusPoint x)) = conifoldMap (F x)) {J : EndoField E X} (hJ : IsStandard e J)
    (hJ' : IsAlmostComplexStructure J) (hτ : IsCutArea τ F)
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm J i Ω)
    (𝔰 : SpinStructureB _ p₀) : ∃ B : Brane J i 𝔰,
      (∀ m, B.field m = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧ ∃ r₀ > (0 : ℝ),
      ∀ r ∈ Ioo 0 r₀, ∀ κ > 0, ∀ R' ≥ R, ∃ (J' : EndoField E X)
        (hJ' : IsAlmostComplexStructure J') (B' : Brane J' i 𝔰),
        IsFlatBrane K b g N N' R' h r κ e B' ∧ (∃ Ω, IsRealVolumeForm J' i Ω) ∧
        ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
          IsRestriction e σ (fun x => coneForm + a • τ x) →
            IsLagrangianPath i (fun _ => e) (fun _ => σ) (fun _ => J') ∧
            (∀ hJ A x, IsBraneSeries B σ hJ A x ↔ IsBraneSeries B' σ hJ' A x) ∧
            (∀ hJ A x, IsTotalSeries B σ hJ A x ↔ IsTotalSeries B' σ hJ' A x) ∧
            ∀ (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) y,
              IsClosedSeries 𝔰 σ J A y ↔ IsClosedSeries 𝔰 σ J' A y := by
  have he := hK.isSmoothEmbedding
  have hr := hK.range_eq
  have := he.isEmbedding.t2Space
  have := he.isEmbedding.secondCountableTopology
  have hc := hK.isClosedEmbedding.isClosed_range
  have hR : 0 < R := (norm_nonneg _).trans_lt (hK.norm_lt 0)
  have h0 (m) : (e (i m)).2 ≠ 0 := by
    obtain ⟨x, rfl⟩ := torusPoint_surjective m
    rw [hi]
    exact conifoldMap_snd_ne_zero ((isLagrangianImmersion_of_isShiftedConormal hF hF').1 x)
  obtain ⟨P, hP0, hP1, hPc, hP⟩ := exists_isLagrangianPath_flat he hr hF hF' hi hJ hτ hK.height_pos
  obtain ⟨a₁, ha₁, hσ⟩ := exists_forall_exists_isRestriction he hr hJ hJ' hτ
  -- the paths, and structures at their ends
  have hP' {θ κ κ' R₁ R₂ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hκ : 0 < κ) (hκ' : 0 < κ') (hR₁ : 0 < R₁)
      (hR₂ : 0 < R₂) : ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
        IsRestriction e σ (fun x => coneForm + a • τ x) → IsLagrangianPath i (fun _ => e)
          (fun _ => σ) fun t => P (mix θ 1 t) (mix κ κ' t) (mix R₁ R₂ t) := by
    have hm {a : ℝ} (ha : 0 < a) : ∀ᶠ m in 𝓝[>] (0 : ℝ), a ∈ Icc m m⁻¹ := by
      filter_upwards [Ioc_mem_nhdsGT (lt_min ha (inv_pos.2 ha))] with m hm
      exact ⟨hm.2.trans (min_le_left _ _), (le_inv_comm₀ hm.1 ha).1 (hm.2.trans (min_le_right _ _))⟩
    obtain ⟨m, ⟨⟨h1, h2⟩, h3, h4⟩, hm⟩ := ((((hm hκ).and (hm hκ')).and ((hm hR₁).and
      (hm hR₂))).and self_mem_nhdsWithin).exists
    exact hP hm (contDiff_mix _ _) (contDiff_mix _ _) (contDiff_mix _ _) fun t =>
      ⟨mix_mem (convex_Icc _ _) hθ ⟨zero_le_one, le_rfl⟩ t, mix_mem (convex_Icc _ _) h1 h2 t,
        mix_mem (convex_Icc _ _) h3 h4 t⟩
  have hΩ' (κ) (hκ : 0 < κ) (R') (hR' : 0 < R') : ∃ Ω, IsRealVolumeForm (P 1 κ R') i Ω := by
    obtain ⟨a₂, ha₂, h2⟩ := hP' (θ := 0) ⟨le_rfl, zero_le_one⟩ hκ hκ hR' hR'
    obtain ⟨σ, hσ⟩ := hσ (min a₁ a₂) ⟨lt_min ha₁ ha₂, min_le_left _ _⟩
    have h3 := h2 _ ⟨lt_min ha₁ ha₂, min_le_right _ _⟩ σ hσ
    obtain ⟨Ω', -, h4⟩ := exists_isRealVolumeForm h3.isSmoothFamily h3.isTamed
      h3.isLagrangianEmbedding hc (t₀ := 0) (by simpa only [mix_zero, hP0] using hΩ)
    exact ⟨_, by simpa only [mix_one] using h4 1⟩
  -- the brane data of the sheets
  obtain ⟨r₀, hr₀, S, hS, hSd⟩ := hK.exists_sheetBrane 𝔰
  have hcond {r κ R'} (hr : r ∈ Ioo 0 r₀) (hκ : 0 < κ) (hR' : R ≤ R') : r ∈ Ioo 0 r₀ ∧
      IsAlmostComplexStructure (P 1 κ R') ∧ (∃ σ : SymplecticForm 𝓘(ℝ, E) X,
        σ.IsTamed (P 1 κ R') ∧ σ.IsLagrangianEmbedding (𝓡 3) i) ∧
      ∃ κ' > 0, IsFlatOn e (P 1 κ R') κ' {q | ‖q.1‖ ≤ R ∧ h ≤ ‖q.2‖} := by
    have h1 := hR.trans_le hR'
    obtain ⟨a₂, ha₂, h2⟩ := hP' (θ := 1) ⟨zero_le_one, le_rfl⟩ hκ hκ h1 h1
    obtain ⟨σ, hσ⟩ := hσ (min a₁ a₂) ⟨lt_min ha₁ ha₂, min_le_left _ _⟩
    have h3 := h2 _ ⟨lt_min ha₁ ha₂, min_le_right _ _⟩ σ hσ
    simp only [mix_self] at h3
    exact ⟨hr, h3.isAlmostComplexStructure 0, ⟨σ, h3.isTamed 0, h3.isLagrangianEmbedding 0⟩, κ, hκ,
      fun q hq => hP1 κ hκ R' h1 q ⟨hq.1.trans hR', hq.2⟩⟩
  have hcongr {r r' : ℝ} {J J' : EndoField E X} (h h') (hr : r = r') (hJJ : J = J')
      (σ : SymplecticForm 𝓘(ℝ, E) X) (hJ hJ' A) :
      (∀ x, IsBraneSeries (S r J h) σ hJ A x → IsBraneSeries (S r' J' h') σ hJ' A x) ∧
        ∀ x, IsTotalSeries (S r J h) σ hJ A x → IsTotalSeries (S r' J' h') σ hJ' A x := by
    subst hr hJJ
    exact ⟨fun _ => id, fun _ => id⟩
  -- the brane data for the complex structure
  obtain ⟨a₂, ha₂, h2⟩ := hP' (θ := 0) ⟨le_rfl, zero_le_one⟩ one_pos one_pos hR hR
  obtain ⟨σ₀, hσ₀⟩ := hσ (min a₁ a₂) ⟨lt_min ha₁ ha₂, min_le_left _ _⟩
  have h3 := h2 _ ⟨lt_min ha₁ ha₂, min_le_right _ _⟩ σ₀ hσ₀
  have hr₁ : r₀ / 2 ∈ Ioo 0 r₀ := ⟨half_pos hr₀, half_lt_self hr₀⟩
  obtain ⟨B, hB, hBd, hBf⟩ := exists_isDeformation h3.isSmoothFamily h3.isTamed
    h3.isLagrangianEmbedding hc (t₀ := 1) (S (r₀ / 2) _ (by
      simpa only [mix_one] using hcond hr₁ one_pos le_rfl))
  obtain rfl : P (mix 0 1 0) (mix 1 1 0) (mix R R 0) = J := by rw [mix_zero, hP0]
  refine ⟨B 0, fun m => (hBf 0 m).trans ((hS _ _ _).1 m), r₀, hr₀, fun r hr₂ κ hκ R' hR' => ?_⟩
  have hR₀ := hR.trans_le hR'
  refine ⟨P 1 κ R', (hcond hr₂ hκ hR').2.1, S r _ (hcond hr₂ hκ hR'), ⟨hP1 κ hκ R' hR₀,
    fun x v => (hPc 1 ⟨zero_le_one, le_rfl⟩ κ hκ R' hR₀ x v).1,
    fun x hx v hv => (hPc 1 ⟨zero_le_one, le_rfl⟩ κ hκ R' hR₀ x v).2 hx hv, (hS _ _ _).1,
      (hS _ _ _).2.1, (hS _ _ _).2.2⟩, hΩ' κ hκ R' hR₀, ?_⟩
  -- the paths
  obtain ⟨a₃, ha₃, h4⟩ := hP' (θ := 1) ⟨zero_le_one, le_rfl⟩ one_pos hκ hR hR₀
  obtain ⟨a₄, ha₄, h5⟩ := hP' (θ := 1) ⟨zero_le_one, le_rfl⟩ hκ hκ hR₀ hR₀
  simp only [mix_self] at h4 h5
  refine ⟨min a₂ (min a₃ a₄), by positivity, fun a ha σ hσ => ?_⟩
  have h2 := h2 a ⟨ha.1, ha.2.trans (min_le_left _ _)⟩ σ hσ
  have h4 := h4 a ⟨ha.1, ha.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ σ hσ
  have h5 := h5 a ⟨ha.1, ha.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩ σ hσ
  have hcl {θ κ R : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hκ : 0 < κ) (hR : 0 < R) :=
    conifoldFlow_notMem_range he hr (hPc θ hθ κ hκ R hR) h0
  have hκt (t) : 0 < mix 1 κ t := mix_mem (convex_Ioi 0) (mem_Ioi.2 one_pos) hκ t
  have hRt (t) : R ≤ mix R R' t := mix_mem (convex_Ici R) self_mem_Ici hR' t
  have hrt (t) : mix (r₀ / 2) r t ∈ Ioo 0 r₀ := mix_mem (convex_Ioo 0 r₀) hr₁ hr₂ t
  obtain ⟨Ω₂, hΩ₂⟩ := hΩ' _ (hκt 0) _ (hR.trans_le (hRt 0))
  have hBd₂ := hSd _ _ (fun t => hcond (hrt t) (hκt t) (hRt t)) (contDiff_mix _ _) h4.isSmoothFamily
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc₁ := hcongr (J := P (mix 0 1 1) (mix 1 1 1) (mix R R 1)) (by
      simpa only [mix_one] using hcond hr₁ one_pos le_rfl)
    (hcond (hrt 0) (hκt 0) (hRt 0)) (mix_zero _ _).symm (by simp only [mix_one, mix_zero]) σ
    (h2.isAlmostComplexStructure 1) (h4.isAlmostComplexStructure 0)
  have hc₂ := hcongr (hcond (hrt 1) (hκt 1) (hRt 1)) (hcond hr₂ hκ hR') (mix_one _ _)
    (by simp only [mix_one]) σ (h4.isAlmostComplexStructure 1) (h5.isAlmostComplexStructure 0)
  refine ⟨h5, fun hJ A x => ?_, fun hJ A x => ?_, fun A y => ?_⟩
  · obtain ⟨x₁, hx₁⟩ := h2.exists_isBraneSeries (fun _ => ⟨he, hr⟩) hc hΩ hBd (fun _ => h0) A
    obtain ⟨x₂, hx₂⟩ := h4.exists_isBraneSeries (fun _ => ⟨he, hr⟩) hc hΩ₂ hBd₂ (fun _ => h0) A
    have hcl₁ (t) := hcl (mix_mem (convex_Icc 0 1) h01 h11 t) ((mix_self 1 t).symm ▸ one_pos)
      ((mix_self R t).symm ▸ hR)
    have hcl₂ (t) := hcl (θ := 1) h11 (hκt t) (hR.trans_le (hRt t))
    have h6 := hx₁ 0 h01 (hcl₁ 0) hJ
    have h7 := hx₁ 1 h11 (hcl₁ 1) (h2.isAlmostComplexStructure 1)
    rw [hB] at h7
    rw [h6.iff_eq, ((hc₂ A).1 x₂ (hx₂ 1 h11 (hcl₂ 1) _)).iff_eq,
      (hx₂ 0 h01 (hcl₂ 0) _).iff_eq.1 ((hc₁ A).1 x₁ h7)]
  · obtain ⟨x₁, hx₁⟩ := h2.exists_isTotalSeries (fun _ => ⟨he, hr⟩) hc hΩ hBd A
    obtain ⟨x₂, hx₂⟩ := h4.exists_isTotalSeries (fun _ => ⟨he, hr⟩) hc hΩ₂ hBd₂ A
    have h7 := hx₁ 1 h11 (h2.isAlmostComplexStructure 1)
    rw [hB] at h7
    rw [(hx₁ 0 h01 hJ).iff_eq, ((hc₂ A).2 x₂ (hx₂ 1 h11 _)).iff_eq,
      (hx₂ 0 h01 _).iff_eq.1 ((hc₁ A).2 x₁ h7)]
  · obtain ⟨y₁, hy₁⟩ := h2.exists_isClosedSeries (fun _ => ⟨he, hr⟩) (𝔰 := 𝔰) hc hΩ A
    obtain ⟨y₂, hy₂⟩ := h4.exists_isClosedSeries (fun _ => ⟨he, hr⟩) (𝔰 := 𝔰) hc hΩ₂ A
    have h7 := hy₁ 1 h11
    have h8 := hy₂ 0 h01
    have h9 := hy₂ 1 h11
    simp only [mix_zero, mix_one] at h7 h8 h9
    rw [(hy₁ 0 h01).iff_eq, h9.iff_eq, h8.iff_eq.1 h7]

end BareCurves
