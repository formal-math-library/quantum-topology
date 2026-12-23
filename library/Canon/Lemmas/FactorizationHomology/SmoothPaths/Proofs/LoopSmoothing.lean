/-
Loops of embedded planes are homotopic to tame ones.
-/
import Canon.Lemmas.FactorizationHomology.SmoothPaths.Proofs.NormalisedFamilies

/-!
# Loops of embedded planes are homotopic to tame ones

A loop of embeddings of the plane in an open set that is continuous in the compact-open topology and
starts at a round embedding is moved, through such embeddings, into a loop whose derivatives are
continuous too. In the homotopies the ends move in families with continuous derivatives.

## Main definitions

* `FactorizationHomology.Bridge.TameHomotopic`: joined by a homotopy whose ends move tamely.

## Main results

* `FactorizationHomology.Bridge.exists_isTameInto_of_loop`
-/

open Filter Metric Set Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

variable {T : Type*} [TopologicalSpace T] {V : Set ℂ}

/-- The derivatives of a continuous family of holomorphic maps are a continuous family. -/
theorem continuousOn_deriv_family {F : T → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ContinuousOn (fun p : T × ℂ => F p.1 p.2) (univ ×ˢ U))
    (hd : ∀ t, DifferentiableOn ℂ (F t) U) :
    ContinuousOn (fun p : T × ℂ => deriv (F p.1) p.2) (univ ×ˢ U) := by
  rintro ⟨t, z⟩ ⟨-, hz⟩
  have h1 : TendstoLocallyUniformlyOn F (F t) (𝓝 t) U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun K hKU hK =>
      Metric.tendstoUniformlyOn_iff.2 fun ε hε => by
        obtain ⟨v, hv, hvε⟩ := hK.mem_uniformity_of_prod (f := F)
          (hF.mono (prod_mono subset_rfl hKU)) (mem_univ t) (Metric.dist_mem_uniformity hε)
        rw [nhdsWithin_univ] at hv
        filter_upwards [hv] with s hs x hx
        rw [dist_comm]
        exact hvε s hs x hx
  have h2 := h1.deriv (Eventually.of_forall hd) hU
  have h3 : Tendsto Prod.fst (𝓝[univ ×ˢ U] (t, z)) (𝓝 t) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_fst.tendsto _)
  have h4 : TendstoLocallyUniformlyOn (fun p : T × ℂ => deriv (F p.1)) (deriv (F t))
      (𝓝[univ ×ˢ U] (t, z)) U := fun u hu x hx => by
    obtain ⟨s, hs, hsu⟩ := h2 u hu x hx
    exact ⟨s, hs, h3.eventually hsu⟩
  exact h4.tendsto_comp (((hd t).deriv hU).continuousOn z hz) hz (tendsto_nhdsWithin_iff.2
    ⟨tendsto_nhdsWithin_of_tendsto_nhds (continuous_snd.tendsto _),
      eventually_nhdsWithin_of_forall fun p hp => hp.2⟩)

theorem isTameInto_const {g : ℂ → ℂ} (hg : IsPlaneEmbedding g) (hV : ∀ v, g v ∈ V) :
    IsTameInto V fun _ : T => g :=
  ⟨fun _ => hg, fun _ => hV, hg.contDiff.continuous.comp continuous_snd,
    (hg.contDiff.continuous_fderiv (by simp)).comp continuous_snd⟩

theorem isTameInto_affine {c a : T → ℂ} (hc : Continuous c) (ha : Continuous a)
    (ha0 : ∀ t, a t ≠ 0) (hV : ∀ t v, c t + a t * squeeze 1 v ∈ V) :
    IsTameInto V fun t v => c t + a t * squeeze 1 v where
  embedding t := ((isPlaneEmbedding_mul (ha0 t)).comp isPlaneEmbedding_squeeze_one).const_add _
  mem := hV
  continuous := (hc.comp continuous_fst).add ((ha.comp continuous_fst).mul
    (isPlaneEmbedding_squeeze_one.contDiff.continuous.comp continuous_snd))
  continuous_fderiv := by
    simp only [fun q : T × ℂ => (fderiv_const_add (f := fun v => a q.1 * squeeze 1 v) (x := q.2)
      (c q.1)).trans (fderiv_const_mul (isPlaneEmbedding_squeeze_one.differentiable q.2) _)]
    exact (ha.comp continuous_fst).smul
      ((isPlaneEmbedding_squeeze_one.contDiff.continuous_fderiv (by simp)).comp continuous_snd)

/-- Continuous families of normalised Riemann maps are tame. -/
theorem isTameInto_normalised {e F : T → ℂ → ℂ} (hF : ∀ t, Canon.IsNormalisedDiscMap (e t) (F t))
    (hFc : ContinuousOn (fun p : T × ℂ => F p.1 p.2) (univ ×ˢ closedBall 0 1))
    (he : ∀ t, IsOpen (e t '' ball 0 1)) {c : T → ℂ} (hc : Continuous c)
    (hV : ∀ t v, c t + F t (squeeze 1 v) ∈ V) :
    IsTameInto V fun t v => c t + F t (squeeze 1 v) := by
  have hq : ∀ v, squeeze 1 v ∈ ball (0 : ℂ) 1 := fun v =>
    mem_ball_zero_iff.2 (norm_squeeze_one_lt v)
  have hqc : Continuous fun p : T × ℂ => (p.1, squeeze 1 p.2) :=
    continuous_fst.prodMk (isPlaneEmbedding_squeeze_one.contDiff.continuous.comp continuous_snd)
  refine ⟨fun t => (isPlaneEmbedding_normalised (hF t) (he t)).const_add _, hV,
    (hc.comp continuous_fst).add (hFc.comp_continuous hqc
      fun p => ⟨mem_univ _, ball_subset_closedBall (hq _)⟩), ?_⟩
  have e1 : ∀ p : T × ℂ, fderiv ℝ (fun v => c p.1 + F p.1 (squeeze 1 v)) p.2 =
      (realLinear (deriv (F p.1) (squeeze 1 p.2)) 0).comp (fderiv ℝ (squeeze 1) p.2) := fun p => by
    have h1 := (hF p.1).differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hq p.2))
    rw [fderiv_const_add, ← fderiv_eq_realLinear h1.hasDerivAt]
    exact fderiv_comp p.2 (h1.restrictScalars ℝ) (isPlaneEmbedding_squeeze_one.differentiable _)
  simp only [e1]
  have h2 := (continuousOn_deriv_family isOpen_ball (hFc.mono (prod_mono subset_rfl
    ball_subset_closedBall)) fun t => (hF t).differentiableOn).comp_continuous hqc
      fun p => ⟨mem_univ _, hq _⟩
  exact ((h2.smul continuous_const).add continuous_const).clm_comp
    ((isPlaneEmbedding_squeeze_one.contDiff.continuous_fderiv (by simp)).comp continuous_snd)

/-- The plane shrunk by the factor `l` in the coordinates of the disc. -/
def contract (l : ℝ) (v : ℂ) : ℂ :=
  spreadBall (l • squeeze 1 v)

variable {l : ℝ}

theorem norm_smul_squeeze_lt (hl : l ∈ Ioc (0 : ℝ) 1) (v : ℂ) : ‖l • squeeze 1 v‖ < 1 := by
  rw [norm_smul, Real.norm_of_nonneg hl.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hl.2).trans_lt (norm_squeeze_one_lt v)

theorem squeeze_contract (hl : l ∈ Ioc (0 : ℝ) 1) (v : ℂ) :
    squeeze 1 (contract l v) = l • squeeze 1 v :=
  squeeze_spreadBall (norm_smul_squeeze_lt hl v)

theorem contract_one (v : ℂ) : contract 1 v = v := by
  rw [contract, one_smul, spreadBall_squeeze]

theorem isPlaneEmbedding_contract (hl : l ∈ Ioc (0 : ℝ) 1) : IsPlaneEmbedding (contract l) :=
  ((isPlaneEmbedding_real_smul hl.1.ne').comp isPlaneEmbedding_squeeze_one).spreadBall
    (norm_smul_squeeze_lt hl)

/-- Loops of embeddings of the plane in a set joined by a homotopy whose ends move tamely. -/
def TameHomotopic (V : Set ℂ) (f g : I → ℂ → ℂ) : Prop :=
  ∃ H : I × I → ℂ → ℂ, IsPlaneFamily (fun _ => V) H ∧ (∀ t, H (0, t) = f t) ∧
    (∀ t, H (1, t) = g t) ∧ IsTameInto V (fun s => H (s, 0)) ∧ IsTameInto V fun s => H (s, 1)

/-- **A loop of embedded planes is homotopic to a tame one**, through homotopies whose ends move
tamely. -/
theorem exists_isTameInto_of_loop {f : I → ℂ → ℂ} (hf : IsPlaneFamily (fun _ => V) f) {c a : ℂ}
    (ha : a ≠ 0) (h0 : f 0 = fun v => c + a * squeeze 1 v) (h1 : f 1 = f 0) :
    ∃ g, Relation.ReflTransGen (TameHomotopic V) f g ∧ IsTameInto V g := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  have hl : ∀ s : I, 1 - (s : ℝ) / 2 ∈ Ioc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  have hqc := isPlaneEmbedding_squeeze_one.contDiff.continuous
  have hends : ∀ t, t = 0 ∨ t = 1 → f t = fun v => c + a * squeeze 1 v := fun t ht => by
    rcases ht with rfl | rfl
    exacts [h0, h1.trans h0]
  have hzero : spreadBall 0 = 0 := by simpa using spreadBall_squeeze 0
  -- first the planes are shrunk
  have s1 : TameHomotopic V f fun t => f t ∘ contract (1 / 2) := by
    have hside : ∀ t, t = 0 ∨ t = 1 → IsTameInto V fun s : I => f t ∘ contract (1 - s / 2) :=
      fun t ht => by
        have e1 : ∀ (s : I) v, f t (contract (1 - s / 2) v) =
            c + a * (1 - s / 2 : ℝ) * squeeze 1 v := fun s v => by
          rw [hends t ht, mul_assoc, ← Complex.real_smul, ← squeeze_contract (hl s)]
        have h2 := isTameInto_affine (V := V) (T := I) (c := fun _ => c)
          (a := fun s => a * (1 - s / 2 : ℝ)) continuous_const (by fun_prop)
          (fun s => mul_ne_zero ha (Complex.ofReal_ne_zero.2 (hl s).1.ne'))
          fun s v => e1 s v ▸ hf.mem t _
        simp only [← e1] at h2
        exact h2
    refine ⟨fun p => f p.2 ∘ contract (1 - p.1 / 2), ⟨fun p => (hf.embedding _).comp
      (isPlaneEmbedding_contract (hl p.1)), fun p v => hf.mem _ _, ?_⟩, fun t => ?_, fun t => ?_,
        hside 0 (.inl rfl), hside 1 (.inr rfl)⟩
    · exact hf.continuous.comp (continuous_fst.snd.prodMk
        (contDiffOn_spreadBall.continuousOn.comp_continuous
          (f := fun q : (I × I) × ℂ => (1 - (q.1.1 : ℝ) / 2) • squeeze 1 q.2) (by fun_prop)
            fun q => mem_ball_zero_iff.2 (norm_smul_squeeze_lt (hl q.1.1) q.2)))
    · funext v
      simp [contract_one]
    · norm_num
  -- then they are joined to their Riemann maps
  let e : I → ℂ → ℂ := fun t z => f t (spreadBall ((1 / 2 : ℝ) • z)) - f t 0
  have hn : ∀ z ∈ closedBall (0 : ℂ) 1, (1 / 2 : ℝ) • z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg one_half_pos.le]
    linarith [mem_closedBall_zero_iff.1 hz]
  have hf0 : Continuous fun t => f t 0 := hf.continuous.comp (continuous_id.prodMk continuous_const)
  have hec : ContinuousOn (fun p : I × ℂ => e p.1 p.2) (univ ×ˢ closedBall 0 1) :=
    (hf.continuous.comp_continuousOn (continuousOn_fst.prodMk
      (contDiffOn_spreadBall.continuousOn.comp (f := fun p : I × ℂ => (1 / 2 : ℝ) • p.2)
        (by fun_prop) fun p hp => hn _ hp.2))).sub (hf0.comp continuous_fst).continuousOn
  have hei : ∀ t, InjOn (e t) (closedBall 0 1) := fun t x hx y hy hxy => by
    have h2 := congrArg (squeeze 1) ((hf.embedding t).injective (sub_left_injective hxy))
    rw [squeeze_spreadBall (mem_ball_zero_iff.1 (hn x hx)),
      squeeze_spreadBall (mem_ball_zero_iff.1 (hn y hy))] at h2
    exact smul_right_injective ℂ one_half_pos.ne' h2
  have he0 : ∀ t, e t 0 = 0 := fun t => by simp [e, hzero]
  have hes : ∀ t, IsPlaneEmbedding (e t ∘ squeeze 1) := fun t =>
    ((hf.embedding t).comp (isPlaneEmbedding_contract hhalf)).sub_const _
  have hlin : ∀ t, t = 0 ∨ t = 1 → Canon.IsLinearOnDisc (e t) (a * (1 / 2 : ℝ)) :=
    fun t ht z hz => by
      simp only [e, hends t ht, squeeze_apply_zero, mul_zero, add_zero, add_sub_cancel_left,
        squeeze_spreadBall (mem_ball_zero_iff.1 (hn z (ball_subset_closedBall hz)))]
      rw [Complex.real_smul, mul_assoc]
  obtain ⟨F, H, K, hF, hH, hK, hH0, hHK, hK1, hconst⟩ :=
    exists_homotopies_normalised hec hei he0 hes (hlin 0 (.inl rfl))
  have hshift : ∀ {H : I × I → ℂ → ℂ}, IsPlaneFamily (fun p => e p.2 '' ball 0 1) H →
      IsPlaneFamily (fun _ => V) fun p v => f p.2 0 + H p v := fun {H} hH =>
    ⟨fun p => (hH.embedding p).const_add _, fun p v => by
      obtain ⟨z, -, hz⟩ := hH.mem p v
      rw [← hz, add_sub_cancel]
      exact hf.mem _ _, (hf0.comp continuous_fst.snd).add hH.continuous⟩
  have hside : ∀ {H : I × I → ℂ → ℂ} (t : I), (∀ s, H (s, t) = e t ∘ squeeze 1) →
      IsTameInto V fun s v => f t 0 + H (s, t) v := fun {H} t h => by
    have h2 : ∀ (s : I) v, f t 0 + H (s, t) v = f t (contract (1 / 2) v) := fun s v => by
      rw [h, Function.comp_apply, add_sub_cancel]
      rfl
    simp only [h2]
    exact isTameInto_const ((hf.embedding t).comp (isPlaneEmbedding_contract hhalf))
      fun v => hf.mem _ _
  have s2 : TameHomotopic V (fun t => f t ∘ contract (1 / 2)) fun t v => f t 0 + K (0, t) v :=
    ⟨_, hshift hH, fun t => funext fun v => by
      rw [hH0, Function.comp_apply, add_sub_cancel]
      rfl, fun t => by rw [hHK], hside 0 fun s => (hconst s 0 _ (hlin 0 (.inl rfl))).1,
        hside 1 fun s => (hconst s 1 _ (hlin 1 (.inr rfl))).1⟩
  have s3 : TameHomotopic V (fun t v => f t 0 + K (0, t) v) fun t v => f t 0 + F t (squeeze 1 v) :=
    ⟨_, hshift hK, fun t => rfl, fun t => by rw [hK1]; rfl,
      hside 0 fun s => (hconst s 0 _ (hlin 0 (.inl rfl))).2,
        hside 1 fun s => (hconst s 1 _ (hlin 1 (.inr rfl))).2⟩
  refine ⟨_, ((Relation.ReflTransGen.single s1).tail s2).tail s3, isTameInto_normalised hF
    (Canon.IsNormalisedDiscMap.continuousOn_uncurry hec hei he0 hF) (fun t =>
      Canon.isOpen_image_unitBall (hec.comp (f := fun z => (t, z)) (by fun_prop)
        fun z hz => ⟨mem_univ _, hz⟩) (hei t)) hf0 fun t v => ?_⟩
  have h2 := (hshift hK).mem (1, t) v
  rwa [hK1] at h2

end FactorizationHomology.Bridge

end
