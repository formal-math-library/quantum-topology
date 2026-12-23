/-
Smooth curves that leave one point of the plane in different directions form a topological star.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.StarSchoenflies
import Canon.Lemmas.MarkedSurface.Moves.Crosscut
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Straightening regular germs at a point of the plane

Finitely many `C¹` germs at the origin of the plane whose velocities are not positive multiples
of one another are, in a small disc, arcs that meet only at the origin and each meet the bounding
circle once. By the Schoenflies theorem for a star a homeomorphism of the plane that is the
identity outside the disc carries rays onto them.

## Main results

* `Canon.MarkedSurface.exists_ray_straightening`: the homeomorphism.
-/

noncomputable section

open Set Filter Metric
open scoped Topology RealInnerProductSpace

namespace Canon.MarkedSurface

/-- The closed ray from the origin through `u`. -/
def closedRay (u : ℂ) : Set ℂ := {z | ∃ t : ℝ, 0 ≤ t ∧ z = t * u}

lemma mem_star_iff {dirs : Finset ℂ} {z : ℂ} :
    z ∈ _root_.MarkedSurface.star dirs ↔ ∃ u ∈ dirs, z ∈ closedRay u :=
  Iff.rfl

variable {τ : ℝ} {g : ℝ → ℂ}

/-- The quotient of a germ by its parameter tends to the velocity. -/
lemma tendsto_inv_smul_germ (hτ : 0 < τ) (hg : ContDiffOn ℝ 1 g (Icc 0 τ)) (h0 : g 0 = 0) :
    Tendsto (fun t => t⁻¹ • g t) (𝓝[>] 0) (𝓝 (derivWithin g (Icc 0 τ) 0)) := by
  have hd := (hg.differentiableOn one_ne_zero 0 (left_mem_Icc.2 hτ.le)).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 τ \ {0}] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hτ]
    exact nhdsWithin_mono _ fun t ht => ⟨Ioc_subset_Icc_self ht, ht.1.ne'⟩
  refine (hd.mono_left hle).congr' (Eventually.of_forall fun t => ?_)
  simp [slope, h0]

/-- A germ leaves the origin with increasing distance. -/
lemma eventually_strictMonoOn_norm (hτ : 0 < τ) (hg : ContDiffOn ℝ 1 g (Icc 0 τ)) (h0 : g 0 = 0)
    (hv : derivWithin g (Icc 0 τ) 0 ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), StrictMonoOn (fun t => ‖g t‖) (Icc 0 δ) := by
  set v := derivWithin g (Icc 0 τ) 0
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 τ] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hτ]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have hd : Tendsto (derivWithin g (Icc 0 τ)) (𝓝[>] 0) (𝓝 v) :=
    ((hg.continuousOn_derivWithin (uniqueDiffOn_Icc hτ) le_rfl) 0
      (left_mem_Icc.2 hτ.le)).mono_left hle
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪t⁻¹ • g t, derivWithin g (Icc 0 τ) t⟫ := by
    refine ((tendsto_inv_smul_germ hτ hg h0).inner (𝕜 := ℝ) hd).eventually (eventually_gt_nhds ?_)
    rw [real_inner_self_eq_norm_sq]; positivity
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hpos
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ hτ)] with δ hδ
  have hδτ : Icc (0 : ℝ) δ ⊆ Icc 0 τ := Icc_subset_Icc_right (hδ.2.le.trans (min_le_right _ _))
  have hsq : StrictMonoOn (fun t => ‖g t‖ ^ 2) (Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hg.continuousOn.mono hδτ).norm.pow 2) fun t ht => ?_
    rw [interior_Icc] at ht
    have htτ : Icc (0 : ℝ) τ ∈ 𝓝 t :=
      Icc_mem_nhds ht.1 (ht.2.trans_le (hδ.2.le.trans (min_le_right _ _)))
    have hgt := ((hg.differentiableOn one_ne_zero) t (mem_of_mem_nhds htτ)).hasDerivWithinAt
    rw [(hgt.hasDerivAt htτ).norm_sq.deriv]
    have := hsub ⟨ht.1, ht.2.trans (hδ.2.trans_le (min_le_left _ _))⟩
    rw [mem_ofPred_eq, real_inner_smul_left] at this
    have h2 := pos_of_mul_pos_right this (inv_pos.2 ht.1).le
    linarith
  intro a ha b hb hab
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hsq ha hb hab)

/-- The direction of a germ tends to that of its velocity. -/
lemma tendsto_direction (hτ : 0 < τ) (hg : ContDiffOn ℝ 1 g (Icc 0 τ)) (h0 : g 0 = 0)
    (hv : derivWithin g (Icc 0 τ) 0 ≠ 0) :
    Tendsto (fun t => ‖g t‖⁻¹ • g t) (𝓝[>] 0)
      (𝓝 (‖derivWithin g (Icc 0 τ) 0‖⁻¹ • derivWithin g (Icc 0 τ) 0)) := by
  have h := tendsto_inv_smul_germ hτ hg h0
  refine ((h.norm.inv₀ (norm_ne_zero_iff.2 hv)).smul h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : (0 : ℝ) < t := ht
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, smul_smul]
  congr 1
  field_simp

/-- Germs in different directions are disjoint near the origin. -/
lemma eventually_ne_germ {g' : ℝ → ℂ} (hτ : 0 < τ) (hg : ContDiffOn ℝ 1 g (Icc 0 τ)) (h0 : g 0 = 0)
    (hv : derivWithin g (Icc 0 τ) 0 ≠ 0) (hg' : ContDiffOn ℝ 1 g' (Icc 0 τ)) (h0' : g' 0 = 0)
    (hv' : derivWithin g' (Icc 0 τ) 0 ≠ 0)
    (hdir : ∀ r : ℝ, 0 < r → derivWithin g (Icc 0 τ) 0 ≠ r • derivWithin g' (Icc 0 τ) 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Ioc 0 δ, ∀ t ∈ Ioc 0 δ, g s ≠ g' t := by
  set v := derivWithin g (Icc 0 τ) 0
  set v' := derivWithin g' (Icc 0 τ) 0
  have hne : ‖v‖⁻¹ • v ≠ ‖v'‖⁻¹ • v' := fun e => hdir (‖v‖ * ‖v'‖⁻¹)
    (mul_pos (norm_pos_iff.2 hv) (inv_pos.2 (norm_pos_iff.2 hv'))) (by
      rw [mul_smul, ← e, smul_inv_smul₀ (norm_ne_zero_iff.2 hv)])
  have h := ((tendsto_direction hτ hg h0 hv).prodMk_nhds (tendsto_direction hτ hg' h0' hv')).comp
    tendsto_id
  have hsep := t2_separation hne
  obtain ⟨A, A', hA, hA', hvA, hvA', hAA'⟩ := hsep
  obtain ⟨δ₁, hδ₁, hs₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((tendsto_direction hτ hg h0 hv) (hA.mem_nhds hvA))
  obtain ⟨δ₂, hδ₂, hs₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((tendsto_direction hτ hg' h0' hv') (hA'.mem_nhds hvA'))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂)] with δ hδ s hs t ht e
  have h1 : ‖g s‖⁻¹ • g s ∈ A :=
    hs₁ ⟨hs.1, hs.2.trans_lt (hδ.2.trans_le (min_le_left _ _))⟩
  have h2 : ‖g' t‖⁻¹ • g' t ∈ A' :=
    hs₂ ⟨ht.1, ht.2.trans_lt (hδ.2.trans_le (min_le_right _ _))⟩
  rw [e] at h1
  exact disjoint_left.1 hAA' h1 h2

variable {ι : Type*} [Finite ι] {G : ι → ℝ → ℂ}

/-- **Regular germs are a star.** Finitely many `C¹` germs at the origin with velocities in
different directions are, near the origin, the image of rays under a homeomorphism of the plane
that is the identity outside a small disc. -/
theorem exists_ray_straightening (hτ : 0 < τ) (hG : ∀ i, ContDiffOn ℝ 1 (G i) (Icc 0 τ))
    (h0 : ∀ i, G i 0 = 0) (hv : ∀ i, derivWithin (G i) (Icc 0 τ) 0 ≠ 0)
    (hdir : ∀ i j, i ≠ j → ∀ r : ℝ, 0 < r →
      derivWithin (G i) (Icc 0 τ) 0 ≠ r • derivWithin (G j) (Icc 0 τ) 0) :
    ∃ σ ∈ Ioc 0 τ, ∃ R > (0 : ℝ), ∃ (w : ι → ℂ) (Φ : ℂ ≃ₜ ℂ),
      Function.Injective w ∧ (∀ i, ‖w i‖ = 1) ∧ Φ 0 = 0 ∧ (∀ z, R ≤ ‖z‖ → Φ z = z) ∧
      (∀ i, R ≤ ‖G i σ‖) ∧
      ∀ i, ∀ z ∈ ball (0 : ℂ) R, Φ z ∈ G i '' Icc 0 σ ↔ z ∈ closedRay (w i) := by
  classical
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ τ ∧ (∀ i, StrictMonoOn (fun t => ‖G i t‖) (Icc 0 δ)) ∧
      ∀ i j, i ≠ j → ∀ s ∈ Ioc 0 δ, ∀ t ∈ Ioc 0 δ, G i s ≠ G j t := by
    refine Eventually.and ((eventually_le_nhds hτ).filter_mono nhdsWithin_le_nhds)
      (Eventually.and (eventually_all.2 fun i =>
        eventually_strictMonoOn_norm hτ (hG i) (h0 i) (hv i))
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_))
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · exact (eventually_ne_germ hτ (hG i) (h0 i) (hv i) (hG j) (h0 j) (hv j)
        (hdir i j hij)).mono fun δ h _ => h
  obtain ⟨σ, ⟨hστ, hmono, hne⟩, hσ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hσ : (0 : ℝ) < σ := hσ
  have hcont : ∀ i, ContinuousOn (fun t => ‖G i t‖) (Icc 0 σ) := fun i =>
    ((hG i).continuousOn.mono (Icc_subset_Icc_right hστ)).norm
  have hend : ∀ i, 0 < ‖G i σ‖ := fun i => by
    simpa [h0] using hmono i (left_mem_Icc.2 hσ.le) (right_mem_Icc.2 hσ.le) hσ
  obtain ⟨R, hR, hRle⟩ : ∃ R > (0 : ℝ), ∀ i, R < ‖G i σ‖ := by
    have := Fintype.ofFinite ι
    rcases isEmpty_or_nonempty ι with he | he
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => ‖G i σ‖)
        Finset.univ_nonempty
      exact ⟨‖G i₀ σ‖ / 2, half_pos (hend i₀), fun i =>
        (half_lt_self (hend i₀)).trans_le (hi₀ i (Finset.mem_univ _))⟩
  have hδ : ∀ i, ∃ δ ∈ Ioo 0 σ, ‖G i δ‖ = R := fun i => by
    obtain ⟨δ, hδ, he⟩ := intermediate_value_Ioo hσ.le (hcont i)
      (show R ∈ Ioo ‖G i 0‖ ‖G i σ‖ from ⟨by simpa [h0] using hR, hRle i⟩)
    exact ⟨δ, hδ, he⟩
  choose δ hδ hδR using hδ
  have hsubσ : ∀ i, Icc 0 (δ i) ⊆ Icc 0 σ := fun i => Icc_subset_Icc_right (hδ i).2.le
  have hnorm : ∀ i, ∀ t ∈ Icc 0 σ, (‖G i t‖ ≤ R ↔ t ≤ δ i) ∧ (‖G i t‖ < R ↔ t < δ i) :=
    fun i t ht => by
    have hd := Ioo_subset_Icc_self (hδ i)
    exact ⟨(hδR i).symm ▸ (hmono i).le_iff_le ht hd, (hδR i).symm ▸ (hmono i).lt_iff_lt ht hd⟩
  have hinjG : ∀ i, InjOn (G i) (Icc 0 σ) := fun i a ha b hb e =>
    (hmono i).injOn ha hb (congrArg norm e)
  set a : ι → Set ℂ := fun i => (fun t => R⁻¹ • G i t) '' Icc 0 (δ i)
  set w : ι → ℂ := fun i => R⁻¹ • G i (δ i)
  have hnormw : ∀ i, ‖w i‖ = 1 := fun i => by
    simp only [w, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, hδR, inv_mul_cancel₀ hR.ne']
  have hna : ∀ i, ∀ t ∈ Icc 0 (δ i), ‖R⁻¹ • G i t‖ ≤ 1 := fun i t ht => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_one₀ hR]
    exact (hnorm i t (hsubσ i ht)).1.2 ht.2
  have haB : ∀ i, a i ⊆ closedBall 0 1 := fun i => image_subset_iff.2 fun t ht =>
    mem_closedBall_zero_iff.2 (hna i t ht)
  have harc : ∀ i, Jordan.IsArc (a i) 0 (w i) := fun i => by
    refine ⟨fun s => R⁻¹ • G i (δ i * s), ?_, ?_, ?_, by simp [h0], by simp [w]⟩
    · have hmaps : MapsTo (fun s : ℝ => δ i * s) (Icc 0 1) (Icc 0 σ) := fun s hs =>
        hsubσ i ⟨mul_nonneg (hδ i).1.le hs.1, mul_le_of_le_one_right (hδ i).1.le hs.2⟩
      exact (((hG i).continuousOn.mono (Icc_subset_Icc_right hστ)).comp
        (continuous_const.mul continuous_id).continuousOn hmaps).const_smul (R⁻¹)
    · intro s hs s' hs' e
      have := hinjG i (hsubσ i ⟨mul_nonneg (hδ i).1.le hs.1, mul_le_of_le_one_right (hδ i).1.le
          hs.2⟩)
        (hsubσ i ⟨mul_nonneg (hδ i).1.le hs'.1, mul_le_of_le_one_right (hδ i).1.le hs'.2⟩)
        (smul_right_injective ℂ (inv_ne_zero hR.ne') e)
      exact mul_left_cancel₀ (hδ i).1.ne' this
    · rw [show (fun s => R⁻¹ • G i (δ i * s)) = (fun t => R⁻¹ • G i t) ∘ (δ i * ·) from rfl,
        image_comp, image_mul_left_Icc (hδ i).1.le zero_le_one]
      simp [a]
  have haS : ∀ i, a i ∩ sphere 0 1 = {w i} := fun i => by
    refine subset_antisymm ?_ (singleton_subset_iff.2
      ⟨⟨δ i, right_mem_Icc.2 (hδ i).1.le, rfl⟩, mem_sphere_zero_iff_norm.2 (hnormw i)⟩)
    rintro _ ⟨⟨t, ht, rfl⟩, h⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_eq_one₀ hR.ne', ← hδR i] at h
    exact congrArg (fun t => R⁻¹ • G i t)
      ((hmono i).injOn (hsubσ i ht) (Ioo_subset_Icc_self (hδ i)) h.symm)
  have hdisj : ∀ i j, i ≠ j → a i ∩ a j = {0} := fun i j hij => by
    refine subset_antisymm ?_ (singleton_subset_iff.2
      ⟨(harc i).left_mem, (harc j).left_mem⟩)
    rintro _ ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
    have e : G j t = G i s := smul_right_injective ℂ (inv_ne_zero hR.ne') hst
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp [h0]
    rcases ht.1.eq_or_lt with rfl | ht0
    · show R⁻¹ • G i s ∈ ({0} : Set ℂ)
      rw [← e, h0, smul_zero]; rfl
    · exact absurd e.symm (hne i j hij s ⟨hs0, (hsubσ i hs).2⟩ t ⟨ht0, (hsubσ j ht).2⟩)
  obtain ⟨m, ⟨q⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨H, hHc, hHinj, hHimg, hHeq, hH0, hHa'⟩ :=
    _root_.MarkedSurface.exists_homeomorph_closedBall_radial (mem_ball_self one_pos)
      (fun j => harc (q.symm j)) (fun j => haS (q.symm j)) (fun j => haB (q.symm j))
      (fun j l hjl => hdisj _ _ (q.symm.injective.ne hjl))
  have hHa : ∀ i, H '' ((fun t : ℝ => (t : ℂ) * w i) '' Icc 0 1) = a i := fun i => by
    simpa using hHa' (q i)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let k₀ : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨H z, hHimg.subset (mem_image_of_mem H z.2)⟩
  have hk₀c : Continuous k₀ := (continuousOn_iff_continuous_domRestrict.1 hHc).subtype_mk _
  have hk₀b : Function.Bijective k₀ :=
    ⟨fun z z' e => Subtype.ext (hHinj z.2 z'.2 (congrArg Subtype.val e)), fun z => by
      obtain ⟨y, hy, hyz⟩ := hHimg.superset z.2
      exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩⟩
  let k := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k₀ hk₀b) hk₀c
  set f : closedBall (0 : ℂ) 1 → ℂ := fun z => R • (z : ℂ)
  have hf : Topology.IsEmbedding f :=
    (Homeomorph.smulOfNeZero R hR.ne').isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hdiff : range f \ f '' {z | ‖(z : ℂ)‖ = 1} = ball 0 R := by
    ext z
    rw [mem_ball_zero_iff]
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      have h1 : ‖(y : ℂ)‖ < 1 :=
        (mem_closedBall_zero_iff.1 y.2).lt_of_ne fun e => hy ⟨y, e, rfl⟩
      simp only [f, norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_lt_of_lt_one_right hR h1
    · intro hz
      have h1 : ‖R⁻¹ • z‖ < 1 := by
        rwa [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_lt_one₀ hR]
      refine ⟨⟨⟨R⁻¹ • z, mem_closedBall_zero_iff.2 h1.le⟩, smul_inv_smul₀ hR.ne' z⟩, ?_⟩
      rintro ⟨y, hy, hyz⟩
      have : (y : ℂ) = R⁻¹ • z := by rw [← hyz, inv_smul_smul₀ hR.ne']
      exact (this ▸ hy : ‖R⁻¹ • z‖ = 1).not_lt h1
  obtain ⟨Φ, hΦf, hΦout⟩ := _root_.MarkedSurface.exists_homeomorph_of_isEmbedding_closedBall f hf
    (hdiff.symm ▸ isOpen_ball) k fun z hz =>
      Subtype.ext (hHeq (mem_sphere_zero_iff_norm.2 hz))
  rw [hdiff] at hΦout
  refine ⟨σ, ⟨hσ, hστ⟩, R, hR, w, Φ, fun i j e => ?_, hnormw, ?_,
    fun z hz => hΦout z fun hz' => (mem_ball_zero_iff.1 hz').not_ge hz,
    fun i => (hRle i).le, fun i z hz => ?_⟩
  · by_contra hij
    have h2 := (hdisj i j hij).subset ⟨(harc i).right_mem, e ▸ (harc j).right_mem⟩
    simpa [mem_singleton_iff.1 h2] using hnormw i
  · have h := hΦf ⟨0, mem_closedBall_self zero_le_one⟩
    simp only [f, smul_zero] at h
    rw [h]
    show R • H 0 = 0
    rw [hH0, smul_zero]
  · set y : ℂ := R⁻¹ • z
    have hy1 : ‖y‖ < 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_lt_one₀ hR]
      exact mem_ball_zero_iff.1 hz
    have hzy : z = R • y := (smul_inv_smul₀ hR.ne' z).symm
    have hΦz : Φ z = R • H y := by
      rw [hzy]; exact hΦf ⟨y, mem_closedBall_zero_iff.2 hy1.le⟩
    have hHy : ‖H y‖ ≤ 1 := mem_closedBall_zero_iff.1
      (hHimg.subset (mem_image_of_mem H (mem_closedBall_zero_iff.2 hy1.le)))
    have hseg : y ∈ closedRay (w i) ↔ y ∈ (fun t : ℝ => (t : ℂ) * w i) '' Icc 0 1 := by
      constructor
      · rintro ⟨t, ht, e⟩
        refine ⟨t, ⟨ht, ?_⟩, e.symm⟩
        rw [e, norm_mul, hnormw, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at hy1
        exact hy1.le
      · rintro ⟨t, ht, e⟩
        exact ⟨t, ht.1, e.symm⟩
    have hray : z ∈ closedRay (w i) ↔ y ∈ closedRay (w i) := by
      constructor <;> rintro ⟨t, ht, e⟩
      · exact ⟨R⁻¹ * t, mul_nonneg (inv_nonneg.2 hR.le) ht, by
          simp only [y, e, Complex.real_smul]; push_cast; ring⟩
      · exact ⟨R * t, mul_nonneg hR.le ht, by
          rw [hzy, e, Complex.real_smul]; push_cast; ring⟩
    rw [hray, hseg, hΦz]
    constructor
    · rintro ⟨t, ht, e⟩
      have htδ : t ≤ δ i := by
        refine (hnorm i t ht).1.1 ?_
        rw [e, norm_smul, Real.norm_of_nonneg hR.le]
        exact mul_le_of_le_one_right hR.le hHy
      have hmem : H y ∈ a i := ⟨t, ⟨ht.1, htδ⟩, by
        show R⁻¹ • G i t = H y
        rw [e, inv_smul_smul₀ hR.ne']⟩
      rw [← hHa i] at hmem
      obtain ⟨y', hy', hHy'⟩ := hmem
      rwa [← hHinj ?_ (mem_closedBall_zero_iff.2 hy1.le) hHy']
      obtain ⟨s, hs, rfl⟩ := hy'
      rw [mem_closedBall_zero_iff, norm_mul, hnormw, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.1]
      exact hs.2
    · intro hmem
      obtain ⟨t, ht, e⟩ := (hHa i).subset (mem_image_of_mem H hmem)
      exact ⟨t, hsubσ i ht, by rw [← e, smul_inv_smul₀ hR.ne']⟩

end Canon.MarkedSurface
