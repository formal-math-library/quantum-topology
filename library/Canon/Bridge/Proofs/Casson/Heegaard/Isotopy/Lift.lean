/-
Lifting compactly supported isotopies of conjugacy classes to equivariant isotopies of tuples.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.Isotopy.Step
import Canon.Manifold.CompactIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Lifts of compactly supported isotopies

The inverse of an isotopy is smooth jointly in the parameter and the point.  The time-one map of a
compactly supported isotopy of the classes is a composite of small ones, so it is induced by the
time-one map of an equivariant isotopy of the representations.

## Main results

* `Casson.HeegaardLift.contMDiff_isotopy_symm`
* `Casson.HeegaardLift.isEquivariantIsotopy_comp`
* `Casson.HeegaardLift.IsClassMap.exists_isEquivariantIsotopy_lift`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff Manifold

namespace Casson.HeegaardLift

open Canon Canon.CassonHeegaard
open Canon.CassonHeegaard.Transverse (Entries)

variable {g n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- The inverses of a jointly smooth family of diffeomorphisms are jointly smooth. -/
theorem contMDiff_isotopy_symm [IsManifold (𝓡 n) ∞ N] {ψ : ℝ → N ≃ₘ⟮𝓡 n, 𝓡 n⟯ N}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × N => ψ p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × N => (ψ p.1).symm p.2 := by
  rintro ⟨t₀, c₀⟩
  set d₀ := (ψ t₀).symm c₀ with hd₀
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) d₀ with hφ
  set χ := chartAt (EuclideanSpace ℝ (Fin n)) c₀ with hχ
  let a : ℝ × EuclideanSpace ℝ (Fin n) → N := fun r => ψ r.1 (φ.symm r.2)
  have hφs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ.symm φ.target := contMDiffOn_chart_symm
  have hχd : ContMDiffOn (𝓡 n) (𝓡 n) ∞ χ χ.source := contMDiffOn_chart
  have ha : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ a {r | r.2 ∈ φ.target} :=
    hψ.comp_contMDiffOn (f := fun r : ℝ × EuclideanSpace ℝ (Fin n) => (r.1, φ.symm r.2))
      ((contDiff_fst.contMDiff.contMDiffOn).prodMk
        (hφs.comp contDiff_snd.contMDiff.contMDiffOn fun r hr => hr))
  let U : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {r | r.2 ∈ φ.target} ∩ a ⁻¹' χ.source
  have hU : IsOpen U := ha.continuousOn.isOpen_inter_preimage
    (φ.open_target.preimage continuous_snd) χ.open_source
  let f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) := fun r => (r.1, χ (a r))
  have hf : ContDiffOn ℝ ∞ f U := by
    refine ContDiffOn.prodMk contDiff_fst.contDiffOn ?_
    exact contMDiffOn_iff_contDiffOn.1
      (hχd.comp (ha.mono inter_subset_left) fun r hr => hr.2)
  set r₀ : ℝ × EuclideanSpace ℝ (Fin n) := (t₀, φ d₀) with hr₀
  have hd₀s : d₀ ∈ φ.source := mem_chart_source _ d₀
  have hc₀s : c₀ ∈ χ.source := mem_chart_source _ c₀
  have ha₀ : a r₀ = c₀ := by
    show ψ t₀ (φ.symm (φ d₀)) = c₀
    rw [φ.left_inv hd₀s, hd₀, Diffeomorph.apply_symm_apply]
  have hr₀U : r₀ ∈ U := ⟨φ.map_source hd₀s, by show a r₀ ∈ χ.source; rwa [ha₀]⟩
  have hd := ((hf.contDiffAt (hU.mem_nhds hr₀U)).differentiableAt (by simp)).hasFDerivAt
  have hinj : Injective (fderiv ℝ f r₀) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have hfst : v.1 = 0 := by
      have hd1 := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp r₀ hd
      have := hd1.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := r₀))
      show ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)) v = 0
      rw [← this, ContinuousLinearMap.comp_apply, hv, map_zero]
    have hd2 := ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp r₀
      hd).comp (φ d₀) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t₀ (φ d₀))
    -- the second component has a left inverse at the point
    have hcomp : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun w => φ ((ψ t₀).symm (χ.symm w))) (χ c₀) := by
      have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ χ.symm (χ c₀) :=
        contMDiffOn_chart_symm.contMDiffAt (χ.open_target.mem_nhds (χ.map_source hc₀s))
      have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ ((ψ t₀).symm (χ.symm (χ c₀))) := by
        rw [χ.left_inv hc₀s, ← hd₀]
        exact contMDiffOn_chart.contMDiffAt (φ.open_source.mem_nhds hd₀s)
      exact h2.comp (χ c₀) ((ψ t₀).symm.contMDiff.contMDiffAt.comp (χ c₀) h1)
    have hl := ((contMDiffAt_iff_contDiffAt.1 hcomp).differentiableAt (by simp)).hasFDerivAt
    have hval : χ (a (t₀, φ d₀)) = χ c₀ := by rw [← hr₀, ha₀]
    rw [← hval] at hl
    have hcomp' := hl.comp (φ d₀) hd2
    have hev : (fun v => φ ((ψ t₀).symm (χ.symm (χ (a (t₀, v)))))) =ᶠ[𝓝 (φ d₀)] id := by
      have hc : Continuous fun v : EuclideanSpace ℝ (Fin n) => (t₀, v) := by fun_prop
      filter_upwards [(hU.preimage hc).mem_nhds hr₀U] with v hv
      rw [χ.left_inv hv.2]
      show φ ((ψ t₀).symm (ψ t₀ (φ.symm v))) = v
      rw [Diffeomorph.symm_apply_apply, φ.right_inv hv.1]
    have e := (hcomp'.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (φ d₀))
    have e' := DFunLike.congr_fun e v.2
    have hv' : v = (0, v.2) := Prod.ext hfst rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.id_apply] at e'
    rw [← hv', hv, map_zero, map_zero] at e'
    rw [hv', ← e', Prod.mk_zero_zero]
  have hbij : Bijective (fderiv ℝ f r₀) :=
    ⟨hinj, (fderiv ℝ f r₀).toLinearMap.surjective_of_injective hinj⟩
  obtain ⟨e, he₀, heU, hef, hes⟩ :=
    SU2Rep.exists_openPartialHomeomorph_of_bijective_fderiv hU hf hr₀U hbij
  let V : Set (ℝ × N) := ({p | p.2 ∈ χ.source}) ∩ (fun p => (p.1, χ p.2)) ⁻¹' e.target
  have hχp : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞
      (fun p : ℝ × N => (p.1, χ p.2)) {p | p.2 ∈ χ.source} :=
    contMDiff_fst.contMDiffOn.prodMk_space (hχd.comp contMDiff_snd.contMDiffOn fun p hp => hp)
  have hV : IsOpen V := hχp.continuousOn.isOpen_inter_preimage
    (χ.open_source.preimage continuous_snd) e.open_target
  have hp₀ : (t₀, c₀) ∈ V := by
    refine ⟨hc₀s, ?_⟩
    have := e.map_source he₀
    rw [hef] at this
    simp only [f, ha₀] at this
    exact this
  let G : ℝ × N → N := fun p => φ.symm (e.symm (p.1, χ p.2)).2
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ G V :=
    hφs.comp (contDiff_snd.contMDiff.comp_contMDiffOn
      ((contMDiffOn_iff_contDiffOn.2 hes).comp (hχp.mono inter_subset_left) fun p hp => hp.2))
      fun p hp => (heU (e.map_target hp.2)).1
  refine (hG.contMDiffAt (hV.mem_nhds hp₀)).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hp₀] with p hp
  have hsrc := heU (e.map_target hp.2)
  have h1 := e.right_inv hp.2
  rw [hef] at h1
  obtain ⟨h11, h12⟩ := Prod.ext_iff.1 h1
  simp only [f] at h11 h12
  have h3 : a (e.symm (p.1, χ p.2)) = p.2 := χ.injOn hsrc.2 hp.1 h12
  show (ψ p.1).symm p.2 = G p
  conv_lhs => rw [← h3]
  show (ψ p.1).symm (ψ _ _) = _
  rw [h11, Diffeomorph.symm_apply_apply]

/-- A composite of equivariant isotopies is one. -/
theorem isEquivariantIsotopy_comp
    {Φ Ψ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hΦ : IsEquivariantIsotopy Φ) (hΨ : IsEquivariantIsotopy Ψ) :
    IsEquivariantIsotopy fun t x => Ψ t (Φ t x) where
  smooth := by
    obtain ⟨F₁, G₁, hF₁, hG₁, h₁⟩ := hΦ.smooth
    obtain ⟨F₂, G₂, hF₂, hG₂, h₂⟩ := hΨ.smooth
    refine ⟨fun t e => F₂ t (F₁ t e), fun t e => G₁ t (G₂ t e),
      hF₂.comp (contDiff_fst.prodMk hF₁), hG₁.comp (contDiff_fst.prodMk hG₂), fun t x hx => ?_⟩
    have hy := (hΦ.bijOn t).mapsTo hx
    constructor
    · show F₂ t (F₁ t (entries x)) = _
      rw [(h₁ t x hx).1, (h₂ t _ hy).1]
    · show G₁ t (G₂ t _) = _
      rw [(h₂ t _ hy).2, (h₁ t x hx).2]
  bijOn t := (hΨ.bijOn t).comp (hΦ.bijOn t)
  zero x hx := by rw [hΦ.zero x hx, hΨ.zero x hx]
  compactSupport := by
    obtain ⟨C₁, hC₁s, hC₁, h₁⟩ := hΦ.compactSupport
    obtain ⟨C₂, hC₂s, hC₂, h₂⟩ := hΨ.compactSupport
    exact ⟨C₁ ∪ C₂, union_subset hC₁s hC₂s, hC₁.union hC₂, fun t x hx hn => by
      rw [h₁ t x hx fun h => hn (.inl h), h₂ t x hx fun h => hn (.inr h)]⟩
  map_conjugate t x hx k := by
    rw [hΦ.map_conjugate t x hx k, hΨ.map_conjugate t _ ((hΦ.bijOn t).mapsTo hx)]

namespace IsClassMap

variable {q : ↥(surfaceRepresentations g) → N} (hq : IsClassMap n q)
include hq

variable [IsManifold (𝓡 n) ∞ N] {ψ : ℝ → N ≃ₘ⟮𝓡 n, 𝓡 n⟯ N}

/-- Over short intervals of time the motion of every class is small. -/
theorem exists_uniform_small (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 n) ψ) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, dist t s < δ → ∀ x : ↥(surfaceRepresentations g),
      ∃ z : ↥(surfaceRepresentations g), q z = ψ t ((ψ s).symm (q x)) ∧ IsClose x.1 z.1 := by
  obtain ⟨hsmooth, -, K, hK, hfix⟩ := hψ
  have hinv := contMDiff_isotopy_symm hsmooth
  let P : ℝ × ℝ → N → Prop := fun r c => ∀ x : ↥(surfaceRepresentations g), q x = c →
    ∃ z : ↥(surfaceRepresentations g), q z = ψ r.2 ((ψ r.1).symm (q x)) ∧ IsClose x.1 z.1
  have hev : ∀ s, ∀ c ∈ K, ∀ᶠ w : (ℝ × ℝ) × N in 𝓝 ((s, s), c), P w.1 w.2 := by
    intro s c _
    obtain ⟨x₀, hx₀⟩ := hq.surjective c
    obtain ⟨OS, hOS, hxS, S, hS, hSx, hSq⟩ := hq.exists_section_through x₀
    obtain ⟨U, hU, hU₀, K', -, hKz⟩ :=
      (isClose_self (isIrreducibleTuple_of_mem x₀.2)).exists_smooth_nearest
    let d : (ℝ × ℝ) × N → N := fun w => ψ w.1.2 ((ψ w.1.1).symm w.2)
    have hdc : Continuous d := hsmooth.continuous.comp
      (continuous_fst.snd.prodMk (hinv.continuous.comp (continuous_fst.fst.prodMk continuous_snd)))
    have hd₀ : d ((s, s), c) = c := (ψ s).apply_symm_apply c
    rw [hx₀] at hxS hSx
    have hW : {w : (ℝ × ℝ) × N | w.2 ∈ OS ∧ d w ∈ OS ∧ (S w.2, S (d w)) ∈ U} ∈ 𝓝 ((s, s), c) := by
      have hSc : ContinuousAt S c := hS.continuousOn.continuousAt (hOS.mem_nhds hxS)
      have c1 : ContinuousAt (fun w : (ℝ × ℝ) × N => S w.2) ((s, s), c) :=
        ContinuousAt.comp (g := S) (f := fun w : (ℝ × ℝ) × N => w.2) hSc continuousAt_snd
      have c2 : ContinuousAt (fun w : (ℝ × ℝ) × N => S (d w)) ((s, s), c) :=
        ContinuousAt.comp (g := S) (f := d) (by rwa [hd₀]) hdc.continuousAt
      filter_upwards [(continuous_snd.tendsto ((s, s), c)).eventually (hOS.mem_nhds hxS),
        (hdc.tendsto ((s, s), c)).eventually (hOS.mem_nhds (by rwa [hd₀])),
        (c1.prodMk c2).preimage_mem_nhds (hU.mem_nhds (by simp only [hd₀, hSx]; exact hU₀))]
        with w h1 h2 h3 using ⟨h1, h2, h3⟩
    filter_upwards [hW] with w ⟨hw1, hw2, hw3⟩ x hx
    obtain ⟨a, ha, hae⟩ := hSq _ hw1
    obtain ⟨b, hb, hbe⟩ := hSq _ hw2
    obtain ⟨k, hk, -⟩ := hKz a.1 b.1 (by rw [hae, hbe]; exact hw3)
    obtain ⟨l, hl⟩ := (hq.eq_iff a x).1 (ha.trans hx.symm)
    refine ⟨⟨conjugate (l * k) b.1, CassonHeegaard.conjugate_mem b.2 _⟩, ?_, ?_⟩
    · rw [← hq.apply_eq (l * k) rfl, hb, hx]
    · have h4 := hk.conj l
      rwa [hl, conjugate_conjugate] at h4
  have hgood : ∀ s, ∀ᶠ r in 𝓝 ((s, s) : ℝ × ℝ), ∀ c ∈ K, P r c := fun s =>
    hK.eventually_forall_of_forall_eventually fun c hc => hev s c hc
  let D : Set (ℝ × ℝ) := (fun s => (s, s)) '' Icc 0 1
  have hD : IsCompact D := isCompact_Icc.image (continuous_id.prodMk continuous_id)
  have hDsub : D ⊆ interior {r | ∀ c ∈ K, P r c} := by
    rintro _ ⟨s, -, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (hgood s)
  obtain ⟨δ, hδ, hsub⟩ := hD.exists_thickening_subset_open isOpen_interior hDsub
  refine ⟨δ, hδ, fun s hs t ht x => ?_⟩
  by_cases hx : q x ∈ K
  · have hr : ((s, t) : ℝ × ℝ) ∈ Metric.thickening δ D := by
      refine Metric.mem_thickening_iff.2 ⟨(s, s), ⟨s, hs, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self]
      exact max_lt hδ ht
    exact (interior_subset (hsub hr) : ∀ c ∈ K, P (s, t) c) _ hx x rfl
  · refine ⟨x, ?_, isClose_self (isIrreducibleTuple_of_mem x.2)⟩
    have e : (ψ s).symm (q x) = q x := by
      conv_lhs => rw [← hfix s _ hx]
      exact (ψ s).symm_apply_apply _
    rw [e, hfix t _ hx]

/-- The time-one map of a compactly supported isotopy of the classes is induced by the time-one
map of an equivariant isotopy of the representations. -/
theorem exists_isEquivariantIsotopy_lift (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 n) ψ) :
    ∃ Φ, IsEquivariantIsotopy Φ ∧ ∀ x : ↥(surfaceRepresentations g),
      ∃ h : Φ 1 x.1 ∈ surfaceRepresentations g, q ⟨_, h⟩ = ψ 1 (q x) := by
  obtain ⟨δ, hδ, hsmall⟩ := hq.exists_uniform_small hψ
  obtain ⟨hsmooth, hψ0, K, hK, hfix⟩ := hψ
  have hinv := contMDiff_isotopy_symm hsmooth
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  set h : ℝ := 1 / ((m : ℝ) + 1) with hh
  have hh0 : 0 < h := by positivity
  have hfix' : ∀ s, ∀ c ∉ K, (ψ s).symm c = c := fun s c hc => by
    conv_lhs => rw [← hfix s c hc]
    exact (ψ s).symm_apply_apply _
  have hlast : ((m + 1 : ℕ) : ℝ) * h = 1 := by rw [hh]; push_cast; field_simp
  suffices H : ∀ i ≤ m + 1, ∃ Φ, IsEquivariantIsotopy Φ ∧ ∀ x : ↥(surfaceRepresentations g),
      ∃ h' : Φ 1 x.1 ∈ surfaceRepresentations g, q ⟨_, h'⟩ = ψ ((i : ℕ) * h) (q x) by
    obtain ⟨Φ, hΦ, hΦq⟩ := H (m + 1) le_rfl
    exact ⟨Φ, hΦ, by simpa only [hlast] using hΦq⟩
  intro i hi
  induction i with
  | zero =>
    refine ⟨fun _ => id, QuaternionExample.isEquivariantIsotopy_id g, fun x => ⟨x.2, ?_⟩⟩
    simp [hψ0]
  | succ i ih =>
    obtain ⟨Φ, hΦ, hΦq⟩ := ih (Nat.le_of_succ_le hi)
    set s : ℝ := (i : ℝ) * h with hs
    let u : ℝ → ℝ := fun t => s + Real.smoothTransition t * h
    have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ u :=
      (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)).contMDiff
    have hsI : s ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      calc s ≤ ((m + 1 : ℕ) : ℝ) * h := by
            rw [hs]; gcongr; exact_mod_cast Nat.le_of_succ_le hi
        _ = 1 := hlast
    have hud : ∀ t, dist (u t) s < δ := fun t => by
      rw [Real.dist_eq, show u t - s = Real.smoothTransition t * h by simp [u],
        abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg t) hh0.le)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left hh0.le (Real.smoothTransition.le_one t)) hm
    obtain ⟨Ψ, hΨ, hΨq⟩ := hq.exists_isEquivariantIsotopy_step
      (σ := fun t c => ψ (u t) ((ψ s).symm c)) (τ := fun t c => ψ s ((ψ (u t)).symm c))
      (fun t x => hsmall s hsI (u t) (hud t) x)
      (hsmooth.comp (f := fun p : ℝ × N => (u p.1, (ψ s).symm p.2))
        ((hu.comp contMDiff_fst).prodMk ((ψ s).symm.contMDiff.comp contMDiff_snd)))
      ((ψ s).contMDiff.comp (hinv.comp (f := fun p : ℝ × N => (u p.1, p.2))
        ((hu.comp contMDiff_fst).prodMk contMDiff_snd)))
      (fun t c => by simp) (fun t c => by simp) (fun c => by simp [u, Real.smoothTransition.zero])
      hK (fun t c hc => by rw [hfix' s c hc, hfix _ c hc])
    refine ⟨fun t x => Ψ t (Φ t x), isEquivariantIsotopy_comp hΦ hΨ, fun x => ?_⟩
    obtain ⟨hmem, hx⟩ := hΦq x
    obtain ⟨hmem', hx'⟩ := hΨq 1 ⟨_, hmem⟩
    refine ⟨hmem', ?_⟩
    rw [hx', hx, Diffeomorph.symm_apply_apply]
    congr 2
    simp only [u, Real.smoothTransition.one, hs]
    push_cast
    ring

end IsClassMap

end Casson.HeegaardLift

end
