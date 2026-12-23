import Canon.CobordismSingularities.Proofs.Excision.StratumFrames
import Canon.CobordismSingularities.Structured.Proofs.Extend.StratumImage
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Maps of symmetric doubles

A property of the points of a symmetric double that the reflections keep holds everywhere if it
holds in the orthant; maps that agree near a point of a double agree on its vertical vectors, and
the reflections carry vertical vectors to vertical vectors.  A continuous function to a discrete
space on any subset of a metric space has disjoint open sets around its level sets.

## Main results

* `CobordismSingularities.Extend.forall_of_isWallSymmetric`.
* `CobordismSingularities.Extend.fderiv_apply_eq_of_eventually_eq`.
* `CobordismSingularities.Extend.flipFst_mem_verticalSpace`.
* `CobordismSingularities.Extend.exists_isOpen_pairwise_disjoint_levels`.
-/

open Filter HigherBord Set Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {r n d l c : ℕ} {K : Fin d → ℕ}

/-- The positions with the coordinate `p` negated. -/
def flipFst (p : Fin r) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun q =>
    (if q = p then (-1 : ℝ) else 1) • ContinuousLinearMap.proj (R := ℝ) q

/-- Negating is an update. -/
theorem flipFst_eq_update (p : Fin r) (e : Fin r → ℝ) :
    flipFst p e = Function.update e p (-e p) := by
  funext q
  rcases eq_or_ne q p with rfl | h
  · simp [flipFst]
  · simp [flipFst, h]

/-- Negating twice. -/
theorem flipFst_flipFst (p : Fin r) (e : Fin r → ℝ) : flipFst p (flipFst p e) = e := by
  simp [flipFst_eq_update]

/-- A reflection keeps a symmetric double. -/
theorem flipFst_mem {M : Set (Total r d l)} (hM : IsWallSymmetric M c) {x : Total r d l}
    (hx : x ∈ M) {p : Fin r} (hp : (p : ℕ) < c) : (flipFst p x.1, x.2) ∈ M := by
  rw [flipFst_eq_update]
  exact hM x hx p hp

/-- **A property that the reflections keep holds on a symmetric double when it holds in the
orthant.** -/
theorem forall_of_isWallSymmetric {σ : PBordSimplex r n d K l} (hM : IsWallSymmetric σ.M c)
    {P : Total r d l → Prop}
    (h₀ : ∀ x ∈ σ.M, (∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) → P x)
    (h₁ : ∀ x ∈ σ.M, ∀ p : Fin r, (p : ℕ) < c → P x → P (flipFst p x.1, x.2))
    {x : Total r d l} (hx : x ∈ σ.M) : P x := by
  have hsym : IsWallSymmetric {y | y ∈ σ.M ∧ P y} c := fun y hy p hp =>
    ⟨hM y hy.1 p hp, by
      have := h₁ y hy.1 p hp hy.2
      rwa [flipFst_eq_update] at this⟩
  have hf : Excision.foldPoint c x ∈ σ.M := Excision.mem_of_abs_eq hM hx _
    (fun p hp => if_neg (not_lt.2 hp)) fun p => by split_ifs <;> simp
  have hpos : ∀ p : Fin r, (p : ℕ) < c → 0 ≤ (Excision.foldPoint c x).1 p := fun p hp => by
    simp [Excision.foldPoint, hp]
  exact (Excision.mem_of_abs_eq hsym (x := Excision.foldPoint c x) ⟨hf, h₀ _ hf hpos⟩ x.1
    (fun p hp => by simp [Excision.foldPoint, not_lt.2 hp])
    fun p => by unfold Excision.foldPoint; dsimp only; split_ifs <;> simp).2

/-- A curve in a double with a given vertical velocity. -/
theorem exists_curve_of_mem_verticalSpace (σ : PBordSimplex r n d K l) {x : Total r d l}
    (hx : x ∈ σ.M) {u : (Fin r → ℝ) × (Fin d → ℝ)} (hu : u ∈ verticalSpace σ.M x) :
    ∃ γ : ℝ → Ambient r d l, HasDerivAt γ (u.1, u.2, 0) 0 ∧ γ 0 = x.toAmbient ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Total.toAmbient '' σ.M := by
  obtain ⟨hxM, c', F, -, hF, -⟩ := σ.submersion x hx
  have hu' : ((u.1, u.2, 0) : Ambient r d l) ∈
      tangentSpace (Total.toAmbient '' σ.M) x.toAmbient := Submodule.mem_comap.1 hu
  rw [tangentSpace_eq_ker hF hxM] at hu'
  exact hF.exists_curve hxM (by simpa using hu')

/-- **Maps that agree on a double near a point agree on its vertical vectors there.** -/
theorem fderiv_apply_eq_of_eventually_eq (σ : PBordSimplex r n d K l) {x : Total r d l}
    (hx : x ∈ σ.M) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : Ambient r d l → G} (hf : DifferentiableAt ℝ f x.toAmbient)
    (hg : DifferentiableAt ℝ g x.toAmbient)
    (h : ∀ᶠ z in 𝓝 x, z ∈ σ.M → f z.toAmbient = g z.toAmbient)
    {u : (Fin r → ℝ) × (Fin d → ℝ)} (hu : u ∈ verticalSpace σ.M x) :
    fderiv ℝ f x.toAmbient (u.1, u.2, 0) = fderiv ℝ g x.toAmbient (u.1, u.2, 0) := by
  obtain ⟨γ, hγ, hγ0, hγM⟩ := exists_curve_of_mem_verticalSpace σ hx hu
  have h' : ∀ᶠ e in 𝓝 x.toAmbient, e ∈ Total.toAmbient '' σ.M → f e = g e := by
    rw [Total.isInducing_toAmbient.nhds_eq_comap, eventually_comap] at h
    filter_upwards [h] with e he
    rintro ⟨z, hz, rfl⟩
    exact he z rfl hz
  have hev : f ∘ γ =ᶠ[𝓝 0] g ∘ γ := by
    filter_upwards [hγM, (hγ0 ▸ hγ.continuousAt.tendsto).eventually h'] with t h1 h2
      using h2 h1
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm).unique
    ((hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm).congr_of_eventuallyEq hev)

/-- **The reflections carry vertical vectors to vertical vectors.** -/
theorem flipFst_mem_verticalSpace (σ : PBordSimplex r n d K l) (hM : IsWallSymmetric σ.M c)
    {x : Total r d l} (hx : x ∈ σ.M) {p : Fin r} (hp : (p : ℕ) < c)
    {u : (Fin r → ℝ) × (Fin d → ℝ)} (hu : u ∈ verticalSpace σ.M x) :
    (flipFst p u.1, u.2) ∈ verticalSpace σ.M (flipFst p x.1, x.2) := by
  obtain ⟨γ, hγ, hγ0, hγM⟩ := exists_curve_of_mem_verticalSpace σ hx hu
  let L : Ambient r d l →L[ℝ] Ambient r d l :=
    ((flipFst p).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  refine Submodule.mem_comap.2 ?_
  refine mem_tangentSpace_of_hasDerivAt (γ := fun t => L (γ t))
    (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ) (by rw [hγ0]; rfl) (hγM.mono ?_)
  rintro t ⟨z, hz, hzt⟩
  exact ⟨_, flipFst_mem hM hz hp, by rw [← hzt]; rfl⟩

/-- **Disjoint open sets around the level sets** of a continuous function to a discrete space on
a subset of a metric space. -/
theorem exists_isOpen_pairwise_disjoint_levels {Z V : Type*} [MetricSpace Z] [TopologicalSpace V]
    [DiscreteTopology V] {S : Set Z} {f : Z → V} (hf : ContinuousOn f S) :
    ∃ U : V → Set Z, (∀ v, IsOpen (U v)) ∧ Pairwise (Function.onFun Disjoint U) ∧
      ∀ z ∈ S, z ∈ U (f z) := by
  let S' : V → Set Z := fun v => S ∩ f ⁻¹' {v}
  refine ⟨fun v => {z | Metric.infEDist z (S' v) < Metric.infEDist z (S \ S' v)},
    fun v => isOpen_lt Metric.continuous_infEDist Metric.continuous_infEDist,
    fun v w hne => Set.disjoint_left.2 fun z hv hw => ?_, fun z hz => ?_⟩
  · have h1 : S' v ⊆ S \ S' w := fun y hy => ⟨hy.1, fun h => hne (hy.2.symm.trans h.2)⟩
    have h2 : S' w ⊆ S \ S' v := fun y hy => ⟨hy.1, fun h => hne (h.2.symm.trans hy.2)⟩
    exact lt_irrefl _ (calc
      Metric.infEDist z (S' v) < Metric.infEDist z (S \ S' v) := hv
      _ ≤ Metric.infEDist z (S' w) := Metric.infEDist_anti h2
      _ < Metric.infEDist z (S \ S' w) := hw
      _ ≤ Metric.infEDist z (S' v) := Metric.infEDist_anti h1)
  · show Metric.infEDist z (S' (f z)) < Metric.infEDist z (S \ S' (f z))
    rw [Metric.infEDist_zero_of_mem (show z ∈ S' (f z) from ⟨hz, rfl⟩), pos_iff_ne_zero, ne_eq,
      ← Metric.mem_closure_iff_infEDist_zero, mem_closure_iff_nhdsWithin_neBot, not_neBot]
    have h : ∀ᶠ y in 𝓝[S] z, f y = f z :=
      (hf z hz).eventually (isOpen_discrete {f z} |>.mem_nhds rfl)
    have h' : ∀ᶠ y in 𝓝[S \ S' (f z)] z, False := by
      filter_upwards [nhdsWithin_mono z sdiff_subset h, self_mem_nhdsWithin] with y hy hy'
        using hy'.2 ⟨hy'.1, hy⟩
    exact eventually_false_iff_eq_bot.1 h'

end CobordismSingularities.Extend
