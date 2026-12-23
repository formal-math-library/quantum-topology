/-
Isotopy extension for a family of embeddings of an open set, near a compact subset.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Knot.IsotopyFlow
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Extension of an isotopy of embeddings along a compact set

A family of embeddings of an open set of a manifold without boundary, smooth in time and point,
is followed on a compact set by a homeomorphism of the manifold which is the identity outside a
compact set.  It is the time-one map of the velocity of the family on its track, cut off.

## Main results

* `FiniteTypeFoundations.exists_homeomorph_eqOn_track`.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology Bundle
open Bundle

noncomputable section

open Manifold

namespace FiniteTypeFoundations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The unit field along the line of `ℝ × M` is smooth. -/
theorem contMDiff_timeSection :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞ fun y : ℝ × M =>
      (⟨y, ((1 : ℝ), (0 : E))⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)) := by
  have h₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      fun u : ℝ => (⟨u, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := fun u₀ => by
    refine contMDiffAt_totalSpace.2 ⟨contMDiffAt_id, ?_⟩
    refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (Eventually.of_forall ?_)
    intro u
    simp [trivializationAt_model_space_apply]
  exact contMDiff_equivTangentBundleProd_symm.comp ((h₁.comp contMDiff_fst).prodMk
    ((contMDiff_zeroSection ℝ (TangentSpace I (M := M))).comp contMDiff_snd))

variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

/-- **Isotopy extension along a compact set.**  When the maps `S t` are injective on the open set
`N` and `(t, z) ↦ (t, S t z)` is a local diffeomorphism there, a homeomorphism of the manifold,
the identity outside a compact set, carries `S 0 z` to `S 1 z` for `z` in a compact subset of
`N`. -/
theorem exists_homeomorph_eqOn_track {N C : Set M} (hN : IsOpen N) (hC : IsCompact C)
    (hCN : C ⊆ N) {S : ℝ → M → M}
    (hS : ∀ t, ∀ z ∈ N, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (p.1, S p.1 p.2)) (t, z))
    (hinj : ∀ t, InjOn (S t) N) :
    ∃ ψ : M ≃ₜ M, (∃ K, IsCompact K ∧ ∀ x ∉ K, ψ x = x) ∧ ∀ z ∈ C, ψ (S 0 z) = S 1 z := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  set J := 𝓘(ℝ, ℝ).prod I
  set Φ : ℝ × M → ℝ × M := fun p => (p.1, S p.1 p.2)
  set Ω : Set (ℝ × M) := univ ×ˢ N
  have hΩ : IsOpen Ω := isOpen_univ.prod hN
  have hΦinj : InjOn Φ Ω := fun p hp p' hp' e => by
    obtain ⟨h1, h2⟩ : p.1 = p'.1 ∧ S p.1 p.2 = S p'.1 p'.2 := Prod.ext_iff.1 e
    rw [← h1] at h2
    exact Prod.ext h1 (hinj _ hp.2 hp'.2 h2)
  have hΦd : ∀ p ∈ Ω, IsLocalDiffeomorphAt J J ∞ Φ p := fun p hp => hS p.1 p.2 hp.2
  have hΦs : ContMDiffOn J J ∞ Φ Ω := fun p hp => (hΦd p hp).contMDiffAt.contMDiffWithinAt
  set T : Set (ℝ × M) := Φ '' Ω
  have hT : IsOpen T := isOpen_iff_mem_nhds.2 fun y ⟨p, hp, hy⟩ => by
    obtain ⟨Ψ, hpΨ, hΨ⟩ := hΦd p hp
    refine mem_of_superset ((Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hΩ.inter Ψ.open_source) inter_subset_right).mem_nhds ⟨p, ⟨hp, hpΨ⟩, ?_⟩)
      fun z ⟨q, hq, hz⟩ => ⟨q, hq.1, (hΨ hq.2).trans hz⟩
    exact (hΨ hpΨ).symm.trans hy
  -- the velocity on the track
  let s : (y : ℝ × M) → TangentSpace J y := fun y =>
    if h : ∃ p ∈ Ω, Φ p = y then (mfderiv J J Φ h.choose ((1 : ℝ), (0 : E)) : ℝ × E) else 0
  have hs : ∀ p ∈ Ω, (s (Φ p) : ℝ × E) = mfderiv J J Φ p ((1 : ℝ), (0 : E)) := fun p hp => by
    have h : ∃ q ∈ Ω, Φ q = Φ p := ⟨p, hp, rfl⟩
    exact (dif_pos h).trans (congrArg (fun q : ℝ × M =>
      (mfderiv J J Φ q ((1 : ℝ), (0 : E)) : ℝ × E)) (hΦinj h.choose_spec.1 hp h.choose_spec.2))
  have hs1 : ∀ p ∈ Ω, (s (Φ p) : ℝ × E).1 = 1 := fun p hp => by
    rw [hs p hp]
    have hd := (hΦd p hp).contMDiffAt.mdifferentiableAt (by simp)
    have h₁ := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) (Φ p)).comp p hd.hasMFDerivAt
    have h₂ := hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) p
    exact congrArg (fun L : ℝ × E →L[ℝ] ℝ => L (1, 0)) (hasMFDerivAt_unique h₁ h₂)
  have hssm : ∀ y ∈ T, ContMDiffAt J J.tangent ∞
      (fun y => (⟨y, s y⟩ : TangentBundle J (ℝ × M))) y := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Ψ, hpΨ, hΨ⟩ := hΦd p hp
    have hO : IsOpen (Ψ.target ∩ Ψ.symm ⁻¹' Ω) :=
      Ψ.symm.toOpenPartialHomeomorph.isOpen_inter_preimage hΩ
    have hmem : Φ p ∈ Ψ.target ∩ Ψ.symm ⁻¹' Ω := by
      rw [hΨ hpΨ]
      exact ⟨Ψ.map_source hpΨ, by rw [mem_preimage]; exact (Ψ.left_inv hpΨ).symm ▸ hp⟩
    have hsec : ContMDiffOn J J.tangent ∞ (fun y => tangentMapWithin J J Φ Ω
        (⟨Ψ.symm y, ((1 : ℝ), (0 : E))⟩ : TangentBundle J (ℝ × M)))
        (Ψ.target ∩ Ψ.symm ⁻¹' Ω) :=
      (hΦs.contMDiffOn_tangentMapWithin le_rfl hΩ.uniqueMDiffOn).comp
        (contMDiff_timeSection.comp_contMDiffOn (Ψ.contMDiffOn_invFun.mono inter_subset_left))
        fun y hy => hy.2
    refine ((hsec _ hmem).contMDiffAt (hO.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hmem] with y hy
    rw [tangentMapWithin_eq_tangentMap (p := (⟨Ψ.symm y, ((1 : ℝ), (0 : E))⟩ : TangentBundle J (ℝ × M)))
      (hΩ.uniqueMDiffWithinAt hy.2)
      ((hΦd _ hy.2).contMDiffAt.mdifferentiableAt (by simp))]
    have hy' : Φ (Ψ.symm y) = y := (hΨ (Ψ.map_target hy.1)).trans (Ψ.right_inv hy.1)
    symm
    refine TotalSpace.ext hy' (heq_of_eq ?_)
    conv_rhs => rw [← hy']
    exact (hs _ hy.2).symm
  -- the cut-off functions
  set A : Set (ℝ × M) := Φ '' (Icc (-1 : ℝ) 2 ×ˢ C)
  have hA : IsCompact A := (isCompact_Icc.prod hC).image_of_continuousOn fun p hp =>
    ((hΦd p ⟨trivial, hCN hp.2⟩).contMDiffAt.continuousAt).continuousWithinAt
  obtain ⟨L, hL, hAL, hLT⟩ :=
    exists_compact_between hA hT (image_mono (prod_mono (subset_univ _) hCN))
  obtain ⟨ρ, hρ, -, hρs, hρ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) J
    (isOpen_interior (s := L)) hA.isClosed hAL
  have hρ0 : ∀ y, y ∉ L → ρ y = 0 := fun y hy => by
    by_contra h
    exact hy (interior_subset (hρs ▸ (h : y ∈ support ρ)))
  set K : Set M := Prod.snd '' L
  have hK : IsCompact K := hL.image continuous_snd
  obtain ⟨L', hL', hKL', -⟩ := exists_compact_between hK isOpen_univ (subset_univ _)
  obtain ⟨b, hb, -, hbs, hb1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) I
    (isOpen_interior (s := L')) hK.isClosed hKL'
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := IsotopyFlow.exists_contDiff_cutoff
  -- the field
  let τ : ℝ × M → ℝ := fun y => χ y.1 * b y.2 + -ρ y
  let e : (y : ℝ × M) → TangentSpace J y := fun _ => ((1 : ℝ), (0 : E))
  let V : (y : ℝ × M) → TangentSpace J y := ρ • s + τ • e
  let sv : ℝ × M → ℝ × E := fun y => s y
  let Vv : ℝ × M → ℝ × E := fun y => V y
  have hVdef : ∀ y, Vv y = ρ y • sv y + τ y • ((1 : ℝ), (0 : E)) := fun y => rfl
  have hVs : ContMDiff J J.tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle J (ℝ × M))) := by
    refine ContMDiff.add_section (fun y => ?_)
      ((((hχ.contMDiff.comp contMDiff_fst).mul (hb.comp contMDiff_snd)).add hρ.neg).smul_section
        contMDiff_timeSection)
    by_cases hy : y ∈ T
    · exact (hρ y).smul_section (hssm y hy)
    · refine ((contMDiff_zeroSection ℝ (TangentSpace J (M := ℝ × M))) y).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds (fun h => hy (hLT h))] with z hz
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [hρ0 z hz]; rfl))
  have hV0 : ∀ y : ℝ × M, y ∉ L → Vv y = (χ y.1 * b y.2, 0) := fun y hy => by
    rw [hVdef]
    simp [τ, hρ0 y hy]
  have hV1 : ∀ y : ℝ × M, (Vv y).1 = χ y.1 * b y.2 := fun y => by
    rw [hVdef]
    by_cases hy : y ∈ L
    · obtain ⟨p, hp, rfl⟩ := hLT hy
      simp [τ, show (sv (Φ p)).1 = 1 from hs1 p hp]
    · simp [τ, hρ0 y hy]
  obtain ⟨Θ, hΘ, hΘ0, hΘint, hΘadd, -, -, hΘuniq⟩ := exists_contMDiff_flow hVs
    (K := L ∪ Icc (-2 : ℝ) 3 ×ˢ L') (hL.union (isCompact_Icc.prod hL'))
    (fun y _ => BoundarylessManifold.isInteriorPoint) fun y hy => by
      simp only [mem_union, mem_prod, not_or, not_and_or] at hy
      show Vv y = (0 : ℝ × E)
      rw [hV0 y hy.1]
      rcases hy.2 with h | h
      · simp [hχ0 _ h]
      · have : b y.2 = 0 := by
          by_contra h'
          exact h (interior_subset (hbs ▸ (h' : y.2 ∈ support b)))
        simp [this]
  -- the orbits off `K` are vertical
  have hoff : ∀ c, ∀ x ∉ K, ∀ t, (Θ t (c, x)).2 = x := by
    intro c x hx t
    obtain ⟨G, -, hG0, hG, -, -⟩ := SmoothFlow.exists_contDiff_flow hχ
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 3))
        fun u hu => by_contra fun h => hu (hχ0 u h))
    let γ : ℝ → ℝ × M := fun u => (G (b x * u) c, x)
    have hγ : IsMIntegralCurve γ V := fun u => by
      have hd : HasDerivAt (fun u => G (b x * u) c) (χ (G (b x * u) c) * b x) u := by
        have h := (hG (b x * u) c).comp u ((hasDerivAt_id u).const_mul (b x))
        simpa [Function.comp_def] using h
      have h := (hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) x u)
      refine h.congr_mfderiv ?_
      refine ContinuousLinearMap.ext_ring ?_
      have hV : Vv (γ u) = (χ (G (b x * u) c) * b x, 0) :=
        hV0 _ fun h => hx ⟨_, h, rfl⟩
      show ((_, _) : ℝ × E) = (1 : ℝ) • Vv (γ u)
      rw [hV, one_smul]
      exact Prod.ext (one_mul _) rfl
    have h := hΘuniq γ (-(|t| + 1)) (|t| + 1)
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ (hγ.isMIntegralCurveOn _) t
      (abs_lt.1 (lt_add_one _))
    have h0 : γ 0 = (c, x) := by simp [γ, hG0]
    rw [h0] at h
    exact (congrArg Prod.snd h).symm
  have hon : ∀ c, ∀ x ∈ K, ∀ t, (Θ t (c, x)).2 ∈ K := fun c x hx t => by
    by_contra h
    have h' := hoff (Θ t (c, x)).1 _ h (-t)
    rw [Prod.mk.eta, ← hΘadd, neg_add_cancel, hΘ0] at h'
    exact h (h' ▸ hx)
  have hfst : ∀ c t, ∀ x ∈ K, c ∈ Ioo (-1 : ℝ) 2 → c + t ∈ Ioo (-1 : ℝ) 2 →
      (Θ t (c, x)).1 = c + t := fun c t x hx hc ht => by
    have hg : ∀ t, HasDerivAt (fun t => (Θ t (c, x)).1) (χ (Θ t (c, x)).1) t := fun t => by
      have := IsotopyFlow.hasDerivAt_fst_of_isMIntegralCurve (hΘint (c, x)) t
      rwa [show (V (Θ t (c, x)) : ℝ × E).1 = _ from hV1 _, (hb1 _).1 (hon c x hx t), mul_one] at this
    have := IsotopyFlow.eq_add_of_hasDerivAt_cutoff hχ hχ1 hχ0 hg (t := t)
      (by simpa [hΘ0] using hc) (by simpa [hΘ0] using ht)
    simpa [hΘ0] using this
  have hcont : Continuous fun p : ℝ × ℝ × M => Θ p.1 p.2 := hΘ.continuous
  -- the time-one map
  have hinv : ∀ (c c' : ℝ) (t : ℝ) (x : M), c ∈ Ioo (-1 : ℝ) 2 → c + t = c' →
      c' ∈ Ioo (-1 : ℝ) 2 → (Θ (-t) (c', (Θ t (c, x)).2)).2 = x := fun c c' t x hc e hc' => by
    by_cases hx : x ∈ K
    · have h : Θ t (c, x) = (c', (Θ t (c, x)).2) :=
        Prod.ext ((hfst c t x hx hc (e ▸ hc')).trans e) rfl
      rw [← h, ← hΘadd, neg_add_cancel, hΘ0]
    · rw [hoff c x hx, hoff c' x hx]
  let ψ : M ≃ₜ M :=
    { toFun := fun m => (Θ 1 (0, m)).2
      invFun := fun m => (Θ (-1) (1, m)).2
      left_inv := fun m => hinv 0 1 1 m (by norm_num) (by norm_num) (by norm_num)
      right_inv := fun m => by
        simpa using hinv 1 0 (-1) m (by norm_num) (by norm_num) (by norm_num)
      continuous_toFun := continuous_snd.comp
        (hcont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      continuous_invFun := continuous_snd.comp
        (hcont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))) }
  refine ⟨ψ, ⟨K, hK, fun x hx => hoff 0 x hx 1⟩, fun z hz => ?_⟩
  have hint : IsMIntegralCurveOn (fun u => Φ (u, z)) V (Ioo (-1 : ℝ) 2) := fun u hu => by
    have hu' : (u, z) ∈ Icc (-1 : ℝ) 2 ×ˢ C := ⟨⟨hu.1.le, hu.2.le⟩, hz⟩
    have hmA : Φ (u, z) ∈ A := mem_image_of_mem _ hu'
    have hV : Vv (Φ (u, z)) = mfderiv J J Φ (u, z) ((1 : ℝ), (0 : E)) := by
      have hbK : (Φ (u, z)).2 ∈ K := ⟨_, interior_subset (hAL hmA), rfl⟩
      have hsz : sv (Φ (u, z)) = mfderiv J J Φ (u, z) ((1 : ℝ), (0 : E)) :=
        hs _ ⟨trivial, hCN hz⟩
      rw [hVdef]
      rw [hsz, show τ (Φ (u, z)) = 0 by
        simp [τ, (hρ1 _).1 hmA, (hb1 _).1 hbK, show χ (Φ (u, z)).1 = 1 from hχ1 _ hu'.1],
        (hρ1 _).1 hmA, zero_smul, add_zero]
      exact one_smul ℝ (_ : ℝ × E)
    have hd := ((hΦd (u, z) ⟨trivial, hCN hz⟩).contMDiffAt.mdifferentiableAt
      (by simp)).hasMFDerivAt
    have hγ := hd.comp u ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) u).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) z u))
    refine (hγ.congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring ?_
    show (mfderiv J J Φ (u, z) ((1 : ℝ), (0 : E)) : ℝ × E) = (1 : ℝ) • Vv (Φ (u, z))
    rw [hV]
    exact (one_smul ℝ (_ : ℝ × E)).symm
  exact (congrArg Prod.snd (hΘuniq _ (-1) 2 (by norm_num) hint 1 (by norm_num))).symm

end FiniteTypeFoundations
