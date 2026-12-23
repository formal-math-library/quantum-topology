/-
Breaking of maps of the strip of bounded Dirichlet integral into chains.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Breaking
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-!
# Breaking on the strip

The abstract breaking into chains, read for maps of the strip `[0, 1] × ℝ` into a normed space:
the paths are `t ↦ f(·, t)` in the space of arcs and the energy is the Dirichlet integral.

## Main results

* `FloerAnalysis.dirichletIntegral_le_liminf`: lower semicontinuity of the Dirichlet integral.
* `FloerAnalysis.exists_isChainLimit`: breaking into a chain.
-/

open Filter Set MeasureTheory
open scoped ENNReal Topology unitInterval

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Dirichlet integral depends only on the values in the open strip. -/
theorem dirichletIntegral_congr {f g : ℝ × ℝ → W}
    (h : EqOn f g (Ioo (0 : ℝ) 1 ×ˢ univ)) {A : Set ℝ} (hA : MeasurableSet A) :
    dirichletIntegral f A = dirichletIntegral g A :=
  setLIntegral_congr_fun (measurableSet_Ioo.prod hA) fun z hz => by
    have : f =ᶠ[𝓝 z] g :=
      h.eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz.1, mem_univ _⟩)
    simp only [this.fderiv_eq]

/-- The Dirichlet integral over all times is the supremum over the bounded intervals. -/
theorem dirichletIntegral_univ_eq_iSup (f : ℝ × ℝ → W) :
    dirichletIntegral f univ = ⨆ k : ℕ, dirichletIntegral f (Ioc (-(k : ℝ)) k) := by
  have hU : (univ : Set ℝ) = ⋃ k : ℕ, Ioc (-(k : ℝ)) k := by
    refine (iUnion_eq_univ_iff.2 fun t => ?_).symm
    obtain ⟨k, hk⟩ := exists_nat_gt |t|
    exact ⟨k, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  rw [dirichletIntegral, hU, prod_iUnion, setLIntegral_iUnion_of_directed _
    (Monotone.directed_le fun i j hij => prod_mono subset_rfl
      (Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.2 hij)) (Nat.cast_le.2 hij)))]
  rfl

/-- Translation in time. -/
theorem dirichletIntegral_translate (f : ℝ × ℝ → W) (τ a b : ℝ) :
    dirichletIntegral (fun z => f (z.1, z.2 + τ)) (Ioc a b) =
      dirichletIntegral f (Ioc (τ + a) (τ + b)) := by
  have hd : ∀ z, fderiv ℝ (fun z => f (z.1, z.2 + τ)) z = fderiv ℝ f (z + (0, τ)) := fun z => by
    rw [← fderiv_comp_add_right (f := f) ((0 : ℝ), τ)]
    congr 1
    ext ⟨s, t⟩
    simp
  have hpre : (fun z : ℝ × ℝ => z + (0, τ)) ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioc (τ + a) (τ + b)) =
      Ioo (0 : ℝ) 1 ×ˢ Ioc a b := by
    ext ⟨s, t⟩
    simp [add_comm τ]
  rw [dirichletIntegral, dirichletIntegral]
  simp only [hd]
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
  have hm := measurePreserving_add_right (volume : Measure (ℝ × ℝ)) ((0 : ℝ), τ)
  rw [← hpre]
  exact hm.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)
    (fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) _

/-- The Dirichlet integral is lower semicontinuous for convergence of the derivatives at every
point of the open strip. -/
theorem dirichletIntegral_le_liminf [FiniteDimensional ℝ W] {f : ℕ → ℝ × ℝ → W} {g : ℝ × ℝ → W}
    (h : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      Tendsto (fun n => fderiv ℝ (f n) z) atTop (𝓝 (fderiv ℝ g z)))
    {A : Set ℝ} (hA : MeasurableSet A) :
    dirichletIntegral g A ≤ liminf (fun n => dirichletIntegral (f n) A) atTop := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  refine le_trans (le_of_eq ?_) (lintegral_liminf_le fun n =>
    ENNReal.measurable_ofReal.comp ((measurable_fderiv ℝ (f n)).norm.pow_const 2))
  refine setLIntegral_congr_fun (measurableSet_Ioo.prod hA) fun z hz => ?_
  exact (((ENNReal.continuous_ofReal.tendsto _).comp
    ((h z ⟨hz.1, mem_univ _⟩).norm.pow 2)).liminf_eq).symm

/-- The path of arcs of a map of the strip that is continuous on the closed strip. -/
def arcPath (f : ℝ × ℝ → W) (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ)) : C(ℝ, C(I, W)) :=
  ContinuousMap.curry ⟨fun p : ℝ × I => f (p.2, p.1), hf.comp_continuous
    (by fun_prop) fun p => ⟨p.2.2, mem_univ _⟩⟩

omit [NormedSpace ℝ W] in
@[simp]
theorem arcPath_apply (f : ℝ × ℝ → W) (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ)) (t : ℝ)
    (s : I) : arcPath f hf t s = f (s, t) := rfl

omit [NormedSpace ℝ W] in
/-- A uniform end of a map of the strip is a limit of its path of arcs. -/
theorem tendsto_arcPath_iff {f : ℝ × ℝ → W} (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ))
    {q : W} {l : Filter ℝ} :
    Tendsto (arcPath f hf) l (𝓝 (ContinuousMap.const I q)) ↔
      ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, dist (f (s, t)) q < ε := by
  rw [Metric.tendsto_nhds]
  refine forall₂_congr fun ε hε => eventually_congr (Eventually.of_forall fun t => ?_)
  rw [ContinuousMap.dist_lt_iff hε]
  exact ⟨fun h s hs => by simpa using h ⟨s, hs⟩, fun h s => by simpa using h s s.2⟩

/-- **Breaking on the strip.**  The maps `f n` have Dirichlet integrals at most `A` and uniform
ends in the finite set `Q`.  Every sequence of translates has a subsequence converging uniformly
on bounded boxes, with derivatives converging in the open strip, to a member of `N`; the members
of `N` have uniform ends in `Q`, are constant when they stay `ρ`-near a point of `Q`, and have
Dirichlet integral above `ħ` when not constant.  Then a subsequence converges to a chain of
non-constant members of `N` whose first and last points are the ends of the maps. -/
theorem exists_isChainLimit [FiniteDimensional ℝ W] {f : ℕ → ℝ × ℝ → W}
    {N : Set (ℝ × ℝ → W)} {Q : Set W} {A ħ ρ : ℝ} (hA0 : 0 ≤ A) (hħ : 0 < ħ) (hρ : 0 < ρ)
    (hQ : Q.Finite) (hsep : ∀ q ∈ Q, ∀ q' ∈ Q, dist q q' ≤ 2 * ρ → q = q')
    (hf : ∀ n, ContinuousOn (f n) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hA : ∀ n, dirichletIntegral (f n) univ ≤ ENNReal.ofReal A)
    {x y : ℕ → W} (hx : ∀ n, x n ∈ Q) (hy : ∀ n, y n ∈ Q)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (f n z) (x n) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (f n z) (y n) < ε)
    (hN : ∀ w ∈ N, ContinuousOn w (Icc (0 : ℝ) 1 ×ˢ univ))
    (hcompact : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ → ∃ (ψ : ℕ → ℕ), ∃ w ∈ N, StrictMono ψ ∧
      (∀ R : ℝ, ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ stripBox (-R) R,
        dist (f (φ (ψ k)) (z.1, z.2 + τ (ψ k))) (w z) < ε) ∧
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Tendsto
        (fun k => fderiv ℝ (fun z => f (φ (ψ k)) (z.1, z.2 + τ (ψ k))) z) atTop
        (𝓝 (fderiv ℝ w z)))
    (hends : ∀ w ∈ N, dirichletIntegral w univ ≤ ENNReal.ofReal A → ∃ q ∈ Q, ∃ q' ∈ Q,
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (w z) q < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (w z) q' < ε)
    (htrap : ∀ w ∈ N, dirichletIntegral w univ ≤ ENNReal.ofReal A → ∀ q ∈ Q,
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist (w z) q ≤ ρ) →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w z = q)
    (hquantum : ∀ w ∈ N, dirichletIntegral w univ ≤ ENNReal.ofReal A → ∀ q ∈ Q,
      (∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w z ≠ q) →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (w z) q < ε) →
        ENNReal.ofReal ħ < dirichletIntegral w univ) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (p : Fin (m + 1) → W) (w : Fin m → ℝ × ℝ → W) (c : ℕ → Fin m → ℝ),
      StrictMono ψ ∧ IsChainLimit (fun n => f (ψ n)) m p w c ∧ (m : ℝ) * ħ ≤ A ∧
      (∀ j, p j ∈ Q) ∧ (∀ n, p 0 = x (ψ n)) ∧ (∀ n, p (Fin.last m) = y (ψ n)) ∧
      ∀ i, w i ∈ N ∧ dirichletIntegral (w i) univ ≤ ENNReal.ofReal A ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc := by
  classical
  -- reading a path of arcs as a map of the strip
  let unpath : (ℝ → C(I, W)) → ℝ × ℝ → W := fun γ z => γ z.2 (projIcc 0 1 zero_le_one z.1)
  have hun : ∀ (g : ℝ × ℝ → W) (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ univ)),
      EqOn (unpath (arcPath g hg)) g (Icc (0 : ℝ) 1 ×ˢ univ) := fun g hg z hz => by
    simp [unpath, projIcc_of_mem zero_le_one hz.1]
  let γ : ℕ → ℝ → C(I, W) := fun n => arcPath (f n) (hf n)
  let En : ℕ → ℝ → ℝ → ℝ := fun n a b => (dirichletIntegral (f n) (Ioc a b)).toReal
  let N' : Set (ℝ → C(I, W)) := {γ | ∃ (w : ℝ × ℝ → W) (hw : w ∈ N),
    dirichletIntegral w univ ≤ ENNReal.ofReal A ∧ γ = arcPath w (hN w hw)}
  let F : (ℝ → C(I, W)) → ℝ → ℝ → ℝ := fun γ a b =>
    (dirichletIntegral (unpath γ) (Ioc a b)).toReal
  let G : Set C(I, W) := ContinuousMap.const I '' Q
  have hFN : ∀ (w : ℝ × ℝ → W) (hw : w ∈ N) (a b : ℝ),
      F (arcPath w (hN w hw)) a b = (dirichletIntegral w (Ioc a b)).toReal := fun w hw a b => by
    simp only [F]
    rw [dirichletIntegral_congr ((hun w _).mono (prod_mono Ioo_subset_Icc_self subset_rfl))
      measurableSet_Ioc]
  have hmono : ∀ (g : ℝ × ℝ → W) (B : Set ℝ), dirichletIntegral g B ≤ dirichletIntegral g univ :=
    fun g B => lintegral_mono_set (prod_mono subset_rfl (subset_univ _))
  have hfin : ∀ n (B : Set ℝ), dirichletIntegral (f n) B ≠ ⊤ := fun n B =>
    (((hmono _ B).trans (hA n)).trans_lt ENNReal.ofReal_lt_top).ne
  have hatBot : ∀ {g : ℝ × ℝ → W} (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ univ)) {q : W},
      Tendsto (arcPath g hg) atBot (𝓝 (ContinuousMap.const I q)) ↔
      ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (g z) q < ε := by
    intro g hg q
    rw [tendsto_arcPath_iff]
    refine forall₂_congr fun ε _ => ?_
    rw [eventually_atBot]
    exact ⟨fun ⟨a, ha⟩ => ⟨-a, fun z hz => ha z.2 (by simpa using hz.2) z.1 hz.1⟩,
      fun ⟨R, hR⟩ => ⟨-R, fun t ht s hs => hR (s, t) ⟨hs, ht⟩⟩⟩
  have hatTop : ∀ {g : ℝ × ℝ → W} (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ univ)) {q : W},
      Tendsto (arcPath g hg) atTop (𝓝 (ContinuousMap.const I q)) ↔
      ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (g z) q < ε := by
    intro g hg q
    rw [tendsto_arcPath_iff]
    refine forall₂_congr fun ε _ => ?_
    rw [eventually_atTop]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, fun z hz => ha z.2 hz.2 z.1 hz.1⟩,
      fun ⟨R, hR⟩ => ⟨R, fun t ht s hs => hR (s, t) ⟨hs, ht⟩⟩⟩
  have hLF : LimitFamily γ En N' F G A ρ := by
    refine ⟨hρ, hQ.image _, ?_, fun n => (arcPath (f n) (hf n)).continuous,
      fun n => ⟨_, mem_image_of_mem _ (hx n), (hatBot _).2 (hbot n)⟩,
      fun n a b _ => ENNReal.toReal_nonneg, fun n a b c hab hbc => ?_, fun n a b _ => ?_,
      fun φ τ hφ => ?_, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hd
      have h0 : dist q q' ≤ dist (ContinuousMap.const I q) (ContinuousMap.const I q') := by
        simpa using ContinuousMap.dist_apply_le_dist (0 : I) (f := ContinuousMap.const I q)
          (g := ContinuousMap.const I q' )
      rw [hsep q hq q' hq' (h0.trans hd)]
    · simp only [En]
      rw [← ENNReal.toReal_add (hfin n _) (hfin n _), ← Ioc_union_Ioc_eq_Ioc hab hbc]
      congr 1
      rw [dirichletIntegral, dirichletIntegral, dirichletIntegral, prod_union,
        lintegral_union (measurableSet_Ioo.prod measurableSet_Ioc)
          (Disjoint.set_prod_right (Ioc_disjoint_Ioc_of_le le_rfl) _ _)]
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hmono _ _).trans (hA n))).trans_eq
        (ENNReal.toReal_ofReal hA0)
    · obtain ⟨ψ, w, hw, hψ, hconv, hder⟩ := hcompact φ τ hφ
      have hlow : ∀ B : Set ℝ, MeasurableSet B → dirichletIntegral w B ≤ liminf (fun k =>
          dirichletIntegral (fun z => f (φ (ψ k)) (z.1, z.2 + τ (ψ k))) B) atTop :=
        fun B hB => dirichletIntegral_le_liminf hder hB
      have hwA : dirichletIntegral w univ ≤ ENNReal.ofReal A := by
        rw [dirichletIntegral_univ_eq_iSup]
        refine iSup_le fun k => (hlow _ measurableSet_Ioc).trans ?_
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun j => ?_)
        rw [dirichletIntegral_translate]
        exact (hmono _ _).trans (hA _)
      refine ⟨ψ, arcPath w (hN w hw), hψ, ⟨w, hw, hwA, rfl⟩, ?_, fun a b c hab hc => ?_⟩
      · refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK => ?_
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
        refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
        filter_upwards [hconv R ε hε] with k hk t ht
        refine (ContinuousMap.dist_lt_iff hε).2 fun s => ?_
        have ht' := hR ht
        rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_le] at ht'
        rw [dist_comm, arcPath_apply]
        simpa [γ, add_comm (τ (ψ k))] using hk ((s : ℝ), t) ⟨s.2, ht'⟩
      · rw [hFN w hw] at hc
        rcases lt_or_ge c 0 with hneg | hc0
        · exact Eventually.of_forall fun k => hneg.trans_le ENNReal.toReal_nonneg
        have hne : dirichletIntegral w (Ioc a b) ≠ ⊤ :=
          (((hmono _ _).trans hwA).trans_lt ENNReal.ofReal_lt_top).ne
        have hlt := ((ENNReal.ofReal_lt_iff_lt_toReal hc0 hne).2 hc).trans_le
          (hlow _ measurableSet_Ioc)
        filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
        rw [dirichletIntegral_translate] at hk
        exact (ENNReal.ofReal_lt_iff_lt_toReal hc0 (hfin _ _)).1 hk
    · rintro _ ⟨w, hw, hwA, rfl⟩
      obtain ⟨q, hq, q', hq', h1, h2⟩ := hends w hw hwA
      exact ⟨_, mem_image_of_mem _ hq, _, mem_image_of_mem _ hq', (hatBot _).2 h1, (hatTop _).2 h2⟩
    · rintro _ ⟨w, hw, hwA, rfl⟩ _ ⟨q, hq, rfl⟩ hball t
      refine ContinuousMap.ext fun s => htrap w hw hwA q hq (fun z hz => ?_) _ ⟨s.2, mem_univ _⟩
      simpa using (ContinuousMap.dist_apply_le_dist ⟨z.1, hz.1⟩).trans (hball z.2)
  have hq : ∀ v ∈ N', ∀ g : C(I, W), (∃ t, v t ≠ g) → Tendsto v atBot (𝓝 g) →
      ∃ a b, a ≤ b ∧ ħ < F v a b := by
    rintro _ ⟨w, hw, hwA, rfl⟩ g ⟨t, ht⟩ hg
    obtain ⟨g₁, ⟨q, hqQ, rfl⟩, -, -, hg₁, -⟩ := hLF.ends _ ⟨w, hw, hwA, rfl⟩
    obtain rfl := tendsto_nhds_unique hg hg₁
    obtain ⟨s, hs⟩ : ∃ s : I, w (s, t) ≠ q := by
      by_contra! hall
      exact ht (ContinuousMap.ext fun s => by simpa using hall s)
    have hlt := hquantum w hw hwA q hqQ ⟨_, ⟨s.2, mem_univ t⟩, hs⟩ ((hatBot _).1 hg)
    rw [dirichletIntegral_univ_eq_iSup] at hlt
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 hlt
    refine ⟨-(k : ℝ), k, neg_le_self (Nat.cast_nonneg k), ?_⟩
    rw [hFN w hw]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hħ.le
      (((hmono _ _).trans hwA).trans_lt ENNReal.ofReal_lt_top).ne).1 hk
  obtain ⟨φ, m, g, τ, v, hφ, hc, hm, hgG, hg0, hlast⟩ := hLF.exists_chain hħ hq
  have hvN : ∀ i : Fin m, ∃ (w : ℝ × ℝ → W) (hw : w ∈ N),
      dirichletIntegral w univ ≤ ENNReal.ofReal A ∧ v i = arcPath w (hN w hw) :=
    fun i => hc.mem i i.2
  choose w hwN hwA hwv using hvN
  choose q hqQ hqg using hgG
  let p : Fin (m + 1) → W := fun j => q j (Nat.le_of_lt_succ j.2)
  have hp : ∀ j : Fin (m + 1), ContinuousMap.const I (p j) = g j := fun j => hqg _ _
  have happ : ∀ (n : ℕ) (z : ℝ × ℝ) (hz : z.1 ∈ Icc (0 : ℝ) 1) (r : W),
      dist (f (φ n) z) r ≤ dist (γ (φ n) z.2) (ContinuousMap.const I r) := fun n z hz r => by
    simpa [γ] using ContinuousMap.dist_apply_le_dist (f := γ (φ n) z.2)
      (g := ContinuousMap.const I r) ⟨z.1, hz⟩
  -- one radius for all necks
  have hneck : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ j : Fin (m + 1),
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (∀ i : Fin m, i.castSucc < j → τ i n + R ≤ z.2) →
      (∀ i : Fin m, j ≤ i.castSucc → z.2 ≤ τ i n - R) → dist (f (φ n) z) (p j) < ε := by
    intro ε hε
    have hj : ∀ j : Fin (m + 1), ∃ R, ∀ᶠ n in atTop, ∀ t,
        (∀ i < (j : ℕ), τ i n + R ≤ t) → ((j : ℕ) < m → t ≤ τ j n - R) →
          dist (γ (φ n) t) (g j) ≤ ε / 2 := by
      intro j
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hjm | hjm
      · obtain ⟨R, hR⟩ := hc.near j hjm (ε / 2) (half_pos hε)
        exact ⟨R, hR.mono fun n hn t h1 h2 => hn t h1 (h2 hjm)⟩
      · obtain ⟨R, hR⟩ := hlast (ε / 2) (half_pos hε)
        exact ⟨R, hR.mono fun n hn t h1 _ => by rw [hjm]; exact hn t (hjm ▸ h1)⟩
    choose R hR using hj
    obtain ⟨R₀, hR₀⟩ := Finite.exists_le R
    refine ⟨R₀, (eventually_all.2 hR).mono fun n hn j z hz h1 h2 => ?_⟩
    have := hn j z.2 (fun i hi => ?_) (fun hjm => ?_)
    · rw [← hp j] at this
      linarith [happ n z hz.1 (p j)]
    · have := h1 ⟨i, by omega⟩ (Fin.lt_def.2 hi)
      simp only at this
      linarith [hR₀ j]
    · have := h2 ⟨j, hjm⟩ (Fin.le_def.2 le_rfl)
      simp only at this
      linarith [hR₀ j]
  have hchain : IsChainLimit (fun n => f (φ n)) m p w (fun n i => τ i n) := by
    refine ⟨fun i j hij => tendsto_atTop.2 fun R =>
        (hc.eventually_add_le hij j.2 R).mono fun n hn => by linarith,
      fun i R ε hε => ?_, fun i => ?_, fun i => ?_, hneck⟩
    · filter_upwards [hc.eventually_dist_le i.2 (-R) R (half_pos hε)] with n hn z hz
      have h1 := (ContinuousMap.dist_apply_le_dist (⟨z.1, hz.1⟩ : I)).trans (hn z.2 hz.2)
      simp only [hwv, Function.comp_apply, γ, arcPath_apply, add_comm (τ (i : ℕ) n)] at h1
      linarith
    · refine (hatBot (hN _ (hwN i))).1 ?_
      rw [← hwv i, hp]
      exact hc.tendsto_atBot i i.2
    · refine (hatTop (hN _ (hwN i))).1 ?_
      rw [← hwv i, hp]
      exact hc.tendsto_atTop i i.2
  -- the last point is eventually the upper end
  obtain ⟨R, hR⟩ := hneck ρ hρ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hR
  have hlastQ : ∀ n ≥ n₀, p (Fin.last m) = y (φ n) := fun n hn => by
    obtain ⟨R', hR'⟩ := htop (φ n) ρ hρ
    obtain ⟨b, hb⟩ := Finite.exists_le fun i : Fin m => τ i n + R
    have h1 := hn₀ n hn (Fin.last m) ((0 : ℝ), max b R') ⟨by simp, mem_univ _⟩
      (fun i _ => (hb i).trans (le_max_left _ _))
      (fun i hi => absurd hi (Fin.castSucc_lt_last i).not_ge)
    have h2 := hR' ((0 : ℝ), max b R') ⟨by simp, le_max_right b R'⟩
    exact hsep _ (hqQ _ _) _ (hy _)
      (by linarith [dist_triangle_left (p (Fin.last m)) (y (φ n)) (f (φ n) (0, max b R'))])
  have hshift : StrictMono fun n : ℕ => n + n₀ := fun a b hab => by simpa using hab
  have ht := hshift.tendsto_atTop
  refine ⟨fun n => φ (n + n₀), m, p, w, fun n i => τ i (n + n₀), hφ.comp hshift,
    ⟨fun i j hij => (hchain.gap i j hij).comp ht,
      fun i R ε hε => ht.eventually (hchain.tendsto i R ε hε), hchain.end_bot, hchain.end_top,
      fun ε hε => (hchain.neck ε hε).imp fun R hR => ht.eventually hR⟩,
    hm, fun j => hqQ _ _, fun n => ?_, fun n => hlastQ _ (Nat.le_add_left _ _),
    fun i => ⟨hwN i, hwA i, ?_⟩⟩
  · have h := tendsto_nhds_unique ((hatBot (hf _)).2 (hbot (φ (n + n₀)))) (hg0 (n + n₀))
    rw [show g 0 = ContinuousMap.const I (p 0) from (hp 0).symm] at h
    simpa using (congrArg (fun a : C(I, W) => a 0) h).symm
  · obtain ⟨t, ht⟩ := hc.ne_const i i.2
    by_contra! hall
    refine ht ?_
    rw [hwv i, ← Fin.val_castSucc i, ← hp]
    exact ContinuousMap.ext fun s => hall _ ⟨s.2, mem_univ _⟩

end FloerAnalysis
