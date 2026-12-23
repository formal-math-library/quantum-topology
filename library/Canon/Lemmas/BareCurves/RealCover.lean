/-
Real branched covers of the sphere with bounds.
-/
import Canon.Lemmas.BareCurves.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Infinitesimal
import Canon.Lemmas.StableMappingClass.Moduli.Compact.BoundedCover
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Real branched covers with bounds

A compact Riemann surface with a real structure is a branched cover of the sphere, in such a way
that the real structure lies over the complex conjugation. The degree and the number of branch
values are bounded by the number of components and the dimension of the space of holomorphic forms:
a function `F` with simple poles on each component exists as soon as there are more points than
forms, and `a F + conj (a F ∘ τ)` is real and has as many poles at least, for almost all numbers
`a`.

## Main results

* `BareCurves.IsRealStructure.order_comp`: real structures keep the orders of functions.
* `BareCurves.IsRealStructure.exists_function`: real functions with simple poles.
* `BareCurves.exists_isBranchedCover`: real branched covers with bounds.
-/

open Filter Function Manifold Module Set Topology
open RiemannSurface (holomorphicOneForms)
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- The order of a function after conjugation on both sides. -/
theorem meromorphicAt_conj_conj {M : ℂ → ℂ} {c : ℂ} (hM : MeromorphicAt M c) :
    MeromorphicAt (fun z => conj (M (conj z))) (conj c) ∧
      meromorphicOrderAt (fun z => conj (M (conj z))) (conj c) = meromorphicOrderAt M c := by
  have key {g : ℂ → ℂ} (hg : AnalyticAt ℂ g c) :
      AnalyticAt ℂ (fun z => conj (g (conj z))) (conj c) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
    have h1 : Tendsto (fun z : ℂ => conj z) (𝓝 (conj c)) (𝓝 c) := by
      simpa using (Complex.continuous_conj.tendsto (conj c))
    filter_upwards [h1.eventually hg] with z hz
    exact differentiableAt_conj_conj_iff.2 hz
  have h1 : Tendsto (fun z : ℂ => conj z) (𝓝[≠] (conj c)) (𝓝[≠] c) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Complex.continuous_conj.tendsto (conj c)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz h
      exact hz (by simpa using congrArg conj (show conj z = c from h))
  cases hn : meromorphicOrderAt M c with
  | top =>
    rw [meromorphicOrderAt_eq_top_iff] at hn
    have h2 : ∀ᶠ z in 𝓝[≠] (conj c), conj (M (conj z)) = 0 := by
      filter_upwards [h1.eventually hn] with z hz
      rw [hz, map_zero]
    exact ⟨(MeromorphicAt.const (0 : ℂ) _).congr (h2.mono fun z hz => hz.symm),
      meromorphicOrderAt_eq_top_iff.2 h2⟩
  | coe n =>
    obtain ⟨g, hg, hg0, h2⟩ := (meromorphicOrderAt_eq_int_iff hM).1 hn
    have h3 : ∀ᶠ z in 𝓝[≠] (conj c), conj (M (conj z)) =
        (z - conj c) ^ n • conj (g (conj z)) := by
      filter_upwards [h1.eventually h2] with z hz
      rw [hz, smul_eq_mul, smul_eq_mul, map_mul, map_zpow₀, map_sub, Complex.conj_conj]
    have h4 : MeromorphicAt (fun z => conj (M (conj z))) (conj c) := by
      refine MeromorphicAt.congr ?_ (h3.mono fun z hz => hz.symm)
      exact (((MeromorphicAt.id _).sub (MeromorphicAt.const _ _)).zpow n).smul
        (key hg).meromorphicAt
    exact ⟨h4, (meromorphicOrderAt_eq_int_iff h4).2 ⟨_, key hg, by simpa using hg0, h3⟩⟩

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D] {τ : D → D}

/-- A real structure carries holomorphic functions to holomorphic functions. -/
theorem IsRealStructure.mdifferentiableAt_comp (hτ : IsRealStructure τ) {F : D → ℂ} {x : D}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (τ x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => conj (F (τ y))) x := by
  set ψ := chartAt ℂ (τ x) with hψ
  have h1 : DifferentiableAt ℂ (F ∘ ψ.symm) (ψ (τ x)) := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) _ ?_
      ((mdifferentiable_chart (I := 𝓘(ℂ)) (τ x)).mdifferentiableAt_symm (mem_chart_target ℂ (τ x))))
    rwa [ψ.left_inv (mem_chart_source ℂ (τ x))]
  have h2 : DifferentiableAt ℂ (fun z => conj ((F ∘ ψ.symm) (conj z))) (conj (ψ (τ x))) :=
    h1.conj_conj
  refine ((mdifferentiableAt_iff_differentiableAt.2 h2).comp x
    (hτ.mdifferentiableAt_conj x)).congr_of_eventuallyEq ?_
  filter_upwards [hτ.continuous.continuousAt.preimage_mem_nhds
    (ψ.open_source.mem_nhds (mem_chart_source ℂ (τ x)))] with y hy
  simp [← hψ, ψ.left_inv hy]

/-- A real structure in charts. -/
theorem IsRealStructure.analyticAt_coordinate (hτ : IsRealStructure τ) (x : D) :
    let u := fun w => conj (chartAt ℂ (τ x) (τ ((chartAt ℂ x).symm w)))
    AnalyticAt ℂ u (chartAt ℂ x x) ∧ deriv u (chartAt ℂ x x) ≠ 0 := by
  intro u
  set φ := chartAt ℂ x
  set ψ := chartAt ℂ (τ x)
  set U : Set ℂ := φ.target ∩ φ.symm ⁻¹' (τ ⁻¹' ψ.source)
  have hU : IsOpen U := φ.isOpen_inter_preimage_symm (ψ.open_source.preimage hτ.continuous)
  have hxU : φ x ∈ U := ⟨mem_chart_target ℂ x, by simp [φ, ψ]⟩
  have h1 : DifferentiableOn ℂ u U := fun w hw => by
    have h2 := hτ.mdifferentiableAt_comp (x := φ.symm w)
      ((mdifferentiable_chart (I := 𝓘(ℂ)) (τ x)).mdifferentiableAt hw.2)
    exact (mdifferentiableAt_iff_differentiableAt.1 (h2.comp w
      ((mdifferentiable_chart (I := 𝓘(ℂ)) x).mdifferentiableAt_symm
        hw.1))).differentiableWithinAt
  refine ⟨h1.analyticAt (hU.mem_nhds hxU), deriv_ne_zero_of_injOn hU h1 (fun w hw w' hw' h => ?_)
    hxU⟩
  exact φ.symm.injOn hw.1 hw'.1 (hτ.involutive.injective (ψ.injOn hw.2 hw'.2
    ((starRingEnd ℂ).injective h)))

/-- A real structure carries meromorphic functions to meromorphic functions. -/
theorem IsRealStructure.order_comp (hτ : IsRealStructure τ) {F : D → ℂ} {x : D}
    (hF : RiemannSurface.MeromorphicAt F (τ x)) :
    RiemannSurface.MeromorphicAt (fun y => conj (F (τ y))) x ∧
      RiemannSurface.order (fun y => conj (F (τ y))) x = RiemannSurface.order F (τ x) := by
  obtain ⟨h1, h2⟩ := hτ.analyticAt_coordinate x
  set φ := chartAt ℂ x
  set ψ := chartAt ℂ (τ x)
  set u := fun w => conj (ψ (τ (φ.symm w)))
  set M := fun z => conj ((F ∘ ψ.symm) (conj z))
  have hu : u (φ x) = conj (ψ (τ x)) := by simp [u, φ]
  obtain ⟨h3, h4⟩ := meromorphicAt_conj_conj hF
  have h5 : M ∘ u =ᶠ[𝓝 (φ x)] (fun y => conj (F (τ y))) ∘ φ.symm := by
    have k1 : ContinuousAt (fun w => τ (φ.symm w)) (φ x) :=
      hτ.continuous.continuousAt.comp (φ.continuousAt_symm (mem_chart_target ℂ x))
    have k2 : τ (φ.symm (φ x)) ∈ ψ.source := by simp [φ, ψ]
    filter_upwards [k1.preimage_mem_nhds (ψ.open_source.mem_nhds k2)] with w hw
    simp [M, u, ψ.left_inv hw]
  have h6 : MeromorphicAt M (u (φ x)) := hu ▸ h3
  refine ⟨(h6.comp_analyticAt h1).congr (h5.filter_mono nhdsWithin_le_nhds), ?_⟩
  refine (meromorphicOrderAt_congr (h5.filter_mono nhdsWithin_le_nhds)).symm.trans ?_
  rw [meromorphicOrderAt_comp_of_deriv_ne_zero h1 h2, hu]
  exact h4

variable [CompactSpace D]

variable (D) in
/-- On each component there are points and numbers orthogonal to the holomorphic forms. -/
theorem exists_orthogonal : ∃ (P : Finset D) (a : D → ℂ), (∀ p ∈ P, a p ≠ 0) ∧
    (∀ x, ∃ p ∈ P, p ∈ connectedComponent x) ∧
    P.card ≤ Nat.card (ConnectedComponents D) * (finrank ℂ (holomorphicOneForms D) + 1) ∧
    ∀ θ : holomorphicOneForms D, ∑ p ∈ P, a p * (θ : atlas ℂ D → ℂ → ℂ)
      ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩ (chartAt ℂ p p) = 0 := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ D
  have : Finite (ConnectedComponents D) := finite_of_compact_of_discrete
  have : Fintype (ConnectedComponents D) := Fintype.ofFinite _
  set g := finrank ℂ (holomorphicOneForms D)
  have key (K : ConnectedComponents D) : ∃ (P : Finset D) (a : D → ℂ), P.Nonempty ∧
      (∀ p ∈ P, a p ≠ 0 ∧ ConnectedComponents.mk p = K) ∧ P.card ≤ g + 1 ∧
      ∀ θ : holomorphicOneForms D, ∑ p ∈ P, a p * (θ : atlas ℂ D → ℂ → ℂ)
        ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩ (chartAt ℂ p p) = 0 := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨P₀, -, h0⟩ := exists_finset_ncard_component (∅ : Finset D) (g + 1)
    have h1 : g + 1 ≤ (P₀.filter (· ∈ connectedComponent x)).card := by
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
      exact h0 x
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq h1
    let T : (S → ℂ) →ₗ[ℂ] Dual ℂ (holomorphicOneForms D) :=
      (formValues (Subtype.val : S → D)).dualMap ∘ₗ (dotProductEquiv ℂ S).toLinearMap
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := T) (by
        rw [Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_coe, hSc]
        exact Nat.lt_succ_self g))
    let a (x : D) : ℂ := if h : x ∈ S then b ⟨x, h⟩ else 0
    have ha (p : S) : a p = b p := dif_pos p.2
    refine ⟨S.filter (a · ≠ 0), a, ?_, fun p hp => ?_, ?_, fun θ => ?_⟩
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 hb0
      exact ⟨p, Finset.mem_filter.2 ⟨p.2, by rwa [ha]⟩⟩
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hp
      exact ⟨h3, ConnectedComponents.coe_eq_coe'.2 (Finset.mem_filter.1 (hS h2)).2⟩
    · exact (Finset.card_filter_le _ _).trans hSc.le
    · rw [Finset.sum_filter_of_ne fun p _ h => left_ne_zero_of_mul h, ← Finset.sum_coe_sort]
      simp only [ha]
      exact LinearMap.congr_fun (LinearMap.mem_ker.1 hb) θ
  choose P a hP ha hcard hsum using key
  refine ⟨Finset.univ.biUnion P, fun x => a (ConnectedComponents.mk x) x, fun p hp => ?_,
    fun x => ?_, ?_, fun θ => ?_⟩
  · obtain ⟨K, -, hK⟩ := Finset.mem_biUnion.1 hp
    simp only [(ha K p hK).2]
    exact (ha K p hK).1
  · obtain ⟨p, hp⟩ := hP (ConnectedComponents.mk x)
    exact ⟨p, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hp⟩,
      ConnectedComponents.coe_eq_coe'.1 (ha _ p hp).2⟩
  · refine Finset.card_biUnion_le.trans
      ((Finset.sum_le_card_nsmul _ _ _ fun K _ => hcard K).trans ?_)
    rw [Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
  · rw [Finset.sum_biUnion]
    · refine Finset.sum_eq_zero fun K _ => ?_
      rw [← hsum K θ]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [(ha K p hp).2]
    · intro K _ K' _ h
      refine Finset.disjoint_left.2 fun p hp hp' => h ?_
      rw [← (ha K p hp).2, (ha K' p hp').2]

variable (D) in
/-- There is a function with simple poles, at least one on each component. -/
theorem exists_simplePoles : ∃ (P : Finset D) (F : D → ℂ),
    (∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) ∧
    (∀ p ∈ P, RiemannSurface.order F p = ((-1 : ℤ) : WithTop ℤ)) ∧
    (∀ x, ∃ p ∈ P, p ∈ connectedComponent x) ∧
    P.card ≤ Nat.card (ConnectedComponents D) * (finrank ℂ (holomorphicOneForms D) + 1) := by
  obtain ⟨P, a, ha, hP, hcard, hsum⟩ := exists_orthogonal D
  obtain ⟨F, hF⟩ := (exists_residue_eq_iff (p := (Subtype.val : P → D)) Subtype.val_injective
    fun p => a p).2 fun θ => (Finset.sum_coe_sort P fun p => a p * (θ : atlas ℂ D → ℂ → ℂ)
      ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩ (chartAt ℂ p p)).trans (hsum θ)
  have hr : range (Subtype.val : P → D) = P := Subtype.range_coe
  have hd (x : D) (hx : x ∉ P) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F : D → ℂ) x := by
    refine (F.2.1 x ?_).mdifferentiableAt (IsOpen.mem_nhds ?_ ?_) <;> rw [hr]
    exacts [hx, P.finite_toSet.isClosed.isOpen_compl, hx]
  refine ⟨P, F, hd, fun p hp => ?_, hP, hcard⟩
  obtain ⟨k, hk, h1⟩ := residueMap_apply F ⟨p, hp⟩
  rw [hF] at h1
  set c := chartAt ℂ p p
  have h2 : ∀ᶠ w in 𝓝[≠] c, ((F : D → ℂ) ∘ (chartAt ℂ p).symm) w =
      (w - c) ^ (-1 : ℤ) • (a p + (w - c) * k w) := by
    filter_upwards [h1, self_mem_nhdsWithin] with w hw hne
    rw [hw, smul_eq_mul, zpow_neg_one, mul_add, inv_mul_cancel_left₀ (sub_ne_zero.2 hne),
      div_eq_inv_mul]
  have h3 : AnalyticAt ℂ (fun w => a p + (w - c) * k w) c :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hk)
  have h4 : MeromorphicAt ((F : D → ℂ) ∘ (chartAt ℂ p).symm) c := by
    refine MeromorphicAt.congr ?_ (h2.mono fun w hw => hw.symm)
    exact (((MeromorphicAt.id _).sub (MeromorphicAt.const _ _)).zpow _).smul h3.meromorphicAt
  exact (meromorphicOrderAt_eq_int_iff h4).2 ⟨_, h3, by simpa using ha p hp, h2⟩

omit [CompactSpace D] in
/-- The order of a linear combination. -/
theorem le_order_add {f g : D → ℂ} {x : D} (hf : RiemannSurface.MeromorphicAt f x)
    (hg : RiemannSurface.MeromorphicAt g x) {n : WithTop ℤ} (hf' : n ≤ RiemannSurface.order f x)
    (hg' : n ≤ RiemannSurface.order g x) (a b : ℂ) :
    RiemannSurface.MeromorphicAt (fun y => a * f y + b * g y) x ∧
      n ≤ RiemannSurface.order (fun y => a * f y + b * g y) x := by
  have key {f : ℂ → ℂ} {c : ℂ} (hf : MeromorphicAt f c) (hf' : n ≤ meromorphicOrderAt f c)
      (a : ℂ) : MeromorphicAt (fun w => a * f w) c ∧
        n ≤ meromorphicOrderAt (fun w => a * f w) c := by
    have h1 : MeromorphicAt (fun _ : ℂ => a) c := MeromorphicAt.const a c
    refine ⟨h1.mul hf, ?_⟩
    have h2 := meromorphicOrderAt_mul h1 hf
    refine hf'.trans (le_trans ?_ h2.ge)
    exact le_add_of_nonneg_left analyticAt_const.meromorphicOrderAt_nonneg
  obtain ⟨h1, h2⟩ := key hf hf' a
  obtain ⟨h3, h4⟩ := key hg hg' b
  exact ⟨h1.add h3, (le_min h2 h4).trans (meromorphicOrderAt_add h1 h3)⟩

/-- On a surface with a real structure there is such a function that is real. -/
theorem IsRealStructure.exists_function (hτ : IsRealStructure τ) :
    ∃ (P : Finset D) (f : D → ℂ), (∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) ∧
    (∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)) ∧
    (∀ x, ∃ p ∈ P, p ∈ connectedComponent x) ∧
    P.card ≤ 2 * (Nat.card (ConnectedComponents D) * (finrank ℂ (holomorphicOneForms D) + 1)) ∧
    (∀ x, τ x ∈ P ↔ x ∈ P) ∧ ∀ x, f (τ x) = conj (f x) := by
  classical
  obtain ⟨P, F, hd, hF, hP, hcard⟩ := exists_simplePoles D
  set G : D → ℂ := fun y => conj (F (τ y)) with hG
  have hττ (x : D) : τ (τ x) = x := hτ.involutive x
  have hPτ (x : D) : x ∈ P ∪ P.image τ ↔ x ∈ P ∨ τ x ∈ P := by
    rw [Finset.mem_union, Finset.mem_image]
    exact or_congr_right ⟨fun ⟨y, hy, h⟩ => h ▸ (hττ y).symm ▸ hy, fun h => ⟨τ x, h, hττ x⟩⟩
  have hFm : RiemannSurface.MeromorphicOn F univ := meromorphicOn_of_finset hd fun p hp => by
    rw [hF p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hF0 (x : D) (hx : x ∉ P) : 0 ≤ RiemannSurface.order F x :=
    (analyticAt_chart (mem_chart_source ℂ x) (eventually_of_mem
      (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx) hd)).meromorphicOrderAt_nonneg
  have hF1 (x : D) : ((-1 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order F x := by
    by_cases hx : x ∈ P
    · exact (hF x hx).ge
    · exact le_trans (by exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0)) (hF0 x hx)
  have hGo (x : D) := hτ.order_comp (hFm (τ x) trivial)
  let f (s : ℝ) (x : D) : ℂ := (1 + s * Complex.I) * F x + conj (1 + s * Complex.I) * G x
  have hbad (x : D) (hx : x ∈ P ∪ P.image τ) :
      {s : ℝ | 0 ≤ RiemannSurface.order (f s) x}.Subsingleton := by
    intro s hs s' hs'
    by_contra hne
    have hf (s : ℝ) : RiemannSurface.MeromorphicAt (f s) x :=
      (le_order_add (hFm x trivial) (hGo x).1 (hF1 x) ((hF1 (τ x)).trans (hGo x).2.ge) _ _).1
    have h1 : (s : ℂ) - s' ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne
    have h2 (a b : ℂ) := (le_order_add (hf s) (hf s') hs hs' a b).2
    have h3 : 0 ≤ RiemannSurface.order F x := by
      refine (h2 ((1 - s' * Complex.I) / (2 * (s - s') * Complex.I))
        (-(1 - s * Complex.I) / (2 * (s - s') * Complex.I))).trans_eq (congrArg
          (RiemannSurface.order · x) (funext fun y => ?_))
      simp only [f, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
      field_simp [Complex.I_ne_zero]
      ring
    have h4 : 0 ≤ RiemannSurface.order G x := by
      refine (h2 (-(1 + s' * Complex.I) / (2 * (s - s') * Complex.I))
        ((1 + s * Complex.I) / (2 * (s - s') * Complex.I))).trans_eq (congrArg
          (RiemannSurface.order · x) (funext fun y => ?_))
      simp only [f, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
      field_simp [Complex.I_ne_zero]
      ring
    rcases (hPτ x).1 hx with hx | hx
    · rw [hF x hx] at h3
      exact absurd h3 (by exact_mod_cast (by norm_num : ¬ (0 : ℤ) ≤ -1))
    · rw [(hGo x).2, hF _ hx] at h4
      exact absurd h4 (by exact_mod_cast (by norm_num : ¬ (0 : ℤ) ≤ -1))
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ x ∈ P ∪ P.image τ, RiemannSurface.order (f s) x < 0 := by
    obtain ⟨s, hs⟩ := ((P ∪ P.image τ).finite_toSet.biUnion
      fun x hx => (hbad x hx).finite).infinite_compl.nonempty
    exact ⟨s, fun x hx => not_le.1 fun h => hs (mem_biUnion hx h)⟩
  refine ⟨P ∪ P.image τ, f s, fun x hx => ?_, fun p hp => ?_, fun x => ?_, ?_, fun x => ?_,
    fun x => ?_⟩
  · rw [hPτ, not_or] at hx
    exact ((hd x hx.1).const_smul (1 + s * Complex.I)).add
      ((hτ.mdifferentiableAt_comp (hd _ hx.2)).const_smul (conj (1 + s * Complex.I)))
  · have h1 := (le_order_add (hFm p trivial) (hGo p).1 (hF1 p) ((hF1 (τ p)).trans (hGo p).2.ge)
      (1 + s * Complex.I) (conj (1 + s * Complex.I))).2
    have h2 := hs p hp
    change ((-1 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order (f s) p at h1
    generalize RiemannSurface.order (f s) p = n at h1 h2 ⊢
    cases n with
    | top => exact absurd h2 (by simp)
    | coe n =>
      have h3 : -1 ≤ n := by exact_mod_cast h1
      have h4 : n < 0 := by exact_mod_cast h2
      rw [show n = -1 by omega]
  · obtain ⟨p, hp, hpx⟩ := hP x
    exact ⟨p, Finset.mem_union_left _ hp, hpx⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := P) (f := τ)
    omega
  · rw [hPτ, hPτ, hττ, or_comm]
  · simp [f, G, hττ, add_comm]

/-- **The number of critical points** of a function with simple poles, on a component. -/
theorem card_critical_le {f : D → ℂ} {P Q : Finset D}
    (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hpole : ∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ))
    (hne : ∀ x, RiemannSurface.order (fun y => f y - f x) x ≠ ⊤)
    (hQ : ∀ x, x ∈ Q ↔ x ∉ P ∧ RiemannSurface.order (fun y => f y - f x) x ≠ 1) (x₀ : D)
    [DecidablePred (· ∈ connectedComponent x₀)] :
    (Q.filter (· ∈ connectedComponent x₀)).card ≤
      2 * finrank ℂ (holomorphicOneForms D) + 2 * P.card := by
  classical
  have hneg (p : D) (hp : p ∈ P) : RiemannSurface.order f p < 0 := by
    rw [hpole p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hsum := finsum_mem_order_sub_one hhol hneg x₀ fun x _ => hne x
  set h : D → ℤ := fun x => (RiemannSurface.order (fun y => f y - f x) x).untop₀ - 1 with hh
  have hgenus : Surface.genus (connectedComponent x₀) ≤ finrank ℂ (holomorphicOneForms D) := by
    have := ChartedSpace.locallyConnectedSpace ℂ D
    have : Finite (ConnectedComponents D) := finite_of_compact_of_discrete
    have : Fintype (ConnectedComponents D) := Fintype.ofFinite _
    have h1 : connectedComponent x₀ = {x | ConnectedComponents.mk x = ConnectedComponents.mk x₀} :=
      Set.ext fun x => ConnectedComponents.coe_eq_coe'.symm
    rw [StableMappingClass.Moduli.finrank_holomorphicOneForms_eq_finsum_genus,
      finsum_eq_sum_of_fintype, h1]
    exact Finset.single_le_sum (f := fun K : ConnectedComponents D =>
      Surface.genus {x // ConnectedComponents.mk x = K}) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (ConnectedComponents.mk x₀))
  have hP (p : D) (hp : p ∈ P) : h p = -2 := by
    rw [hh]
    simp only [order_sub_apply_of_neg (hneg p hp), hpole p hp, WithTop.untop₀_coe]
    norm_num
  have hQ1 (x : D) (hx : x ∈ Q) : 1 ≤ h x := by
    obtain ⟨h1, h2⟩ := (hQ x).1 hx
    have ha := analyticAt_chart (f := f) (mem_chart_source ℂ x) (eventually_of_mem
      (P.finite_toSet.isClosed.isOpen_compl.mem_nhds h1) hhol)
    have h3 := hne x
    rw [hh]
    simp only
    rw [order_sub_eq_analyticOrderAt (mem_chart_source ℂ x) ha,
      ← ha.analyticOrderAt_deriv_add_one] at h2 h3 ⊢
    generalize analyticOrderAt (deriv (f ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) = k at h2 h3 ⊢
    cases k with
    | top => simp at h3
    | coe k =>
      rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, ENat.map_natCast] at h2 ⊢
      rw [WithTop.untop₀_coe]
      have h4 : ((k + 1 : ℕ) : ℤ) ≠ 1 := fun h => h2 (by rw [h]; rfl)
      push_cast at h4 ⊢
      omega
  have h0 (x : D) (hx : x ∉ P) (hx' : x ∉ Q) : h x = 0 := by
    have h1 : RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ) := by
      by_contra h1
      exact hx' ((hQ x).2 ⟨hx, h1⟩)
    rw [hh]
    simp only [h1, WithTop.untop₀_coe, sub_self]
  have h1 : ∑ᶠ x ∈ connectedComponent x₀, h x = ∑ x ∈ Q.filter (· ∈ connectedComponent x₀), h x +
      ∑ x ∈ P.filter (· ∈ connectedComponent x₀), h x := by
    rw [← Finset.sum_union]
    · refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun x => and_congr_left fun hx => ?_)
      rw [← Finset.filter_union, Finset.coe_filter]
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      by_contra h2
      rw [Finset.mem_union, not_or] at h2
      exact hx (h0 x h2.2 h2.1)
    · exact Finset.disjoint_filter_filter (Finset.disjoint_left.2 fun x hx => ((hQ x).1 hx).1)
  have h2 : ((Q.filter (· ∈ connectedComponent x₀)).card : ℤ) ≤
      ∑ x ∈ Q.filter (· ∈ connectedComponent x₀), h x := by
    rw [Finset.cast_card]
    exact Finset.sum_le_sum fun x hx => hQ1 x (Finset.mem_filter.1 hx).1
  have h3 : -2 * (P.card : ℤ) ≤ ∑ x ∈ P.filter (· ∈ connectedComponent x₀), h x := by
    rw [Finset.sum_congr rfl fun x hx => hP x (Finset.mem_filter.1 hx).1, Finset.sum_const,
      nsmul_eq_mul]
    have := Finset.card_filter_le P (· ∈ connectedComponent x₀)
    omega
  rw [h1] at hsum
  omega

/-- **Real branched covers with bounds.** -/
theorem exists_isBranchedCover (c g : ℕ) :
    ∃ N : ℕ, ∀ (D : Type) [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D]
      [CompactSpace D] (τ : D → D), IsRealStructure τ → Nat.card (ConnectedComponents D) ≤ c →
        finrank ℂ (RiemannSurface.holomorphicOneForms D) ≤ g →
        ∃ (f : D → ℂ) (P : Finset D) (Z : Finset ℂ) (d : ℕ), IsBranchedCover f P Z d ∧ d ≤ N ∧
          Z.card ≤ N ∧ (∀ x, τ x ∈ P ↔ x ∈ P) ∧ (∀ x ∉ P, f (τ x) = conj (f x)) ∧
          ∀ z ∈ Z, conj z ∈ Z := by
  classical
  set M := 2 * (c * (g + 1))
  refine ⟨M + 2 * (c * (2 * g + 2 * M)), fun D _ _ _ _ τ hτ hc hg => ?_⟩
  have := ChartedSpace.locallyConnectedSpace ℂ D
  have : Finite (ConnectedComponents D) := finite_of_compact_of_discrete
  have : Fintype (ConnectedComponents D) := Fintype.ofFinite _
  obtain ⟨P, f, hhol, hpole, hP, hcard, hPτ, hfτ⟩ := hτ.exists_function
  have hPM : P.card ≤ M := hcard.trans
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hc (Nat.succ_le_succ hg)))
  have hneg (p : D) (hp : p ∈ P) : RiemannSurface.order f p < 0 := by
    rw [hpole p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hne (x : D) : RiemannSurface.order (fun y => f y - f x) x ≠ ⊤ := fun h => by
    have hpole' (p : D) (hp : p ∈ P) :
        RiemannSurface.order (fun y => f y - f x) p = RiemannSurface.order f p :=
      meromorphicOrderAt_add_eq_left_of_lt (f₂ := fun _ => -f x) (MeromorphicAt.const _ _)
        ((hneg p hp).trans_le analyticAt_const.meromorphicOrderAt_nonneg)
    have h1 := isClopen_setOf_order_eq_top (u := fun y => f y - f x) (meromorphicOn_of_finset
      (fun y hy => (hhol y hy).sub mdifferentiableAt_const) fun p hp => (hpole' p hp).trans_lt
        (hneg p hp))
    obtain ⟨p, hp, hpx⟩ := hP x
    have h2 : RiemannSurface.order (fun y => f y - f x) p = ⊤ :=
      h1.connectedComponent_subset h hpx
    rw [hpole' p hp, hpole p hp] at h2
    exact WithTop.coe_ne_top h2
  set Q := ((finite_setOf_order_sub_ne_one hhol hneg hne).sdiff (t := (P : Set D))).toFinset
  have hQ (x : D) : x ∈ Q ↔ x ∉ P ∧ RiemannSurface.order (fun y => f y - f x) x ≠ 1 := by
    simp [Q, and_comm]
  have hQcard : Q.card ≤ c * (2 * g + 2 * M) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ConnectedComponents.mk) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    refine (Finset.sum_le_card_nsmul _ _ (2 * g + 2 * M) fun K _ => ?_).trans ?_
    · obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe K
      have h1 := card_critical_le hhol hpole hne hQ x₀
      simp only [← ConnectedComponents.coe_eq_coe'] at h1
      exact h1.trans (by omega)
    · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc
  have hreg (x : D) (hx : x ∉ P) (hx' : x ∉ Q) :
      RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ) := by
    by_contra h
    exact hx' ((hQ x).2 ⟨hx, h⟩)
  let O : TopologicalSpace.Opens D := ⟨(P : Set D)ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩
  obtain ⟨-, -, hcov⟩ := isCoveringMapOn_of_simple_poles hhol hpole hreg (O := O) rfl
  have hZ (w : ℂ) (hw : w ∉ Q.image f ∪ (Q.image f).image conj) : w ∉ f '' Q := fun h =>
    hw (Finset.mem_union_left _ (by simpa using h))
  refine ⟨f, P, Q.image f ∪ (Q.image f).image conj, P.card,
    ⟨hhol, hneg, hP, fun x hx hfx => ?_, fun w hw => ?_⟩, hPM.trans (Nat.le_add_right _ _), ?_, hPτ,
    fun x _ => hfτ x, fun z hz => ?_⟩
  · exact isLocalDiffeomorphAt_of_order_sub_eq_one (eventually_of_mem
      (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx) hhol)
      (hreg x hx fun h => hZ _ hfx (mem_image_of_mem f h))
  · rw [← hcov w (hZ w hw), ← Subtype.val_injective.encard_image]
    refine congrArg Set.encard (Set.ext fun x => ?_)
    exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := Q) (f := f)
    have h2 := Finset.card_image_le (s := Q.image f) (f := (conj : ℂ → ℂ))
    omega
  · rcases Finset.mem_union.1 hz with hz | hz
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact Finset.mem_union_left _ (by rwa [Complex.conj_conj])

end BareCurves
