/-
Whitney umbrellas of a perturbed family of projections of surfaces.
-/
import Canon.Lemmas.SurfaceKnot.Isolated
import Canon.Lemmas.SurfaceKnot.Perturb.Generic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Umbrellas of perturbed projections

A family of surfaces in four-space that is moved by a small polynomial map has regular projections
at all but countably many of the times at which it is moved.  The singular points are Whitney
umbrellas there: a singular point at which the image and the two second derivatives along the kernel
are dependent solves as many equations as there are unknowns, the time among them.

## Main results

* `ae_countable_badTimes`: singular points that are no umbrellas occur at countably many times.
* `exists_countable_isRegularAt`: so do all failures of regularity.
* `exists_umbrella_perturbed`: the umbrellas at the remaining times.
-/

noncomputable section

open Set Filter Topology MeasureTheory Module
open scoped ContDiff

-- the space of jets is a product of spaces of iterated linear maps
set_option maxSynthPendingDepth 3

namespace Checks.GenericSurfaceKnot

open SurfaceKnot

/-- The mixed second derivative of a jet along two vectors of the plane. -/
def jetMix (v w : E2) : Jet2 →L[ℝ] E3 :=
  (ContinuousLinearMap.apply ℝ E3 ((0 : ℝ), w)).comp
    ((ContinuousLinearMap.apply ℝ (ℝ × E2 →L[ℝ] E3) ((0 : ℝ), v)).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ E3 _)))

/-- The mixed second derivative in terms of the jet. -/
theorem jetMix_apply (v w : E2) (J : Jet2) : jetMix v w J = J.2.2 (0, v) (0, w) := rfl

/-- The first coordinate of a vector of the plane in the basis of a normalised vector `dirVec l s`
and the other axis vector. -/
def firstCoord (l : Fin 2) : ℝ × E2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj l).comp (ContinuousLinearMap.snd ℝ ℝ E2)

/-- The second coordinate of a vector of the plane in this basis. -/
def secondCoord (l : Fin 2) (s : ℝ) : ℝ × E2 →L[ℝ] ℝ :=
  (EuclideanSpace.proj l.rev - s • EuclideanSpace.proj l : E2 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ E2)

/-- The symmetric second derivative with a given value at the two vectors of this basis, and zero at
the first one taken twice. -/
def mixJet (l : Fin 2) (s : ℝ) (Q : E3) : ℝ × E2 →L[ℝ] ℝ × E2 →L[ℝ] E3 :=
  (firstCoord l).smulRight ((secondCoord l s).smulRight Q) +
    (secondCoord l s).smulRight ((firstCoord l).smulRight Q)

/-- This second derivative is symmetric. -/
theorem mixJet_symm (l : Fin 2) (s : ℝ) (Q : E3) (u v : ℝ × E2) :
    mixJet l s Q u v = mixJet l s Q v u := by
  simp [mixJet, smul_smul, mul_comm, add_comm]

/-- It vanishes at the first vector taken twice. -/
theorem mixJet_self (l : Fin 2) (s : ℝ) (Q : E3) :
    mixJet l s Q (0, dirVec l s) (0, dirVec l s) = 0 := by
  fin_cases l <;> simp [mixJet, firstCoord, secondCoord, dirVec]

/-- It has the given value at the two vectors. -/
theorem mixJet_mixed (l : Fin 2) (s : ℝ) (Q : E3) :
    mixJet l s Q (0, dirVec l s) (0, EuclideanSpace.single l.rev 1) = Q := by
  fin_cases l <;> simp [mixJet, firstCoord, secondCoord, dirVec]

/-- The times at which a perturbed projection has a singular point of rank one, in a given chart,
where the second derivative along the kernel and another vector lies in the span of the image and of
the second derivative along the kernel. -/
def badTimes {ι : Type*} (C : ChartData ι) (c : Coeff) (k : Fin 1 → ι) : Set ℝ :=
  {t | ∃ x ∈ C.good k, x.1 = t ∧ ∃ v w : E2, v ≠ 0 ∧ jetDir v (C.jets c k x 0) = 0 ∧
    jetDir w (C.jets c k x 0) ≠ 0 ∧ ∃ (z : E2) (β : ℝ), jetMix v w (C.jets c k x 0) =
      jetDir z (C.jets c k x 0) + β • jetSec v (C.jets c k x 0)}

/-- Singular points that are no Whitney umbrellas occur at countably many times. -/
theorem ae_countable_badTimes {ι : Type*} [Countable ι] (C : ChartData ι) :
    ∀ᵐ c : Coeff, ∀ k, (badTimes C c k).Countable := by
  refine ae_all_iff.2 fun k => ?_
  let Φ : Fin 2 → (ℝ × (Fin 1 → E2)) × (ℝ × ℝ × ℝ) → (Fin 1 → Jet2) →L[ℝ] E3 × E3 := fun l x =>
    ((jetDir (dirVec l x.2.1)).prod (jetMix (dirVec l x.2.1) (EuclideanSpace.single l.rev 1) -
      x.2.2.1 • jetDir (EuclideanSpace.single l.rev 1) -
        x.2.2.2 • jetSec (dirVec l x.2.1))).comp (ContinuousLinearMap.proj 0)
  have hsys : ∀ l, C.IsSystem k (C.good k ×ˢ univ) (Φ l) := by
    intro l
    refine ⟨(C.isOpen_good k).prod isOpen_univ, fun x hx => hx.1, fun J => ?_, ?_⟩
    · simp only [Φ, dirVec, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        _root_.sub_apply, _root_.smul_apply, jetDir_apply, jetSec_apply, jetMix_apply,
        ContinuousLinearMap.proj_apply]
      fun_prop
    · intro x _ y
      have hd := dirVec_ne_zero l x.2.1
      refine ⟨fun _ => (0, linJet (dirVec l x.2.1) y.1 0, mixJet l x.2.1 (y.2 + x.2.2.1 •
        linJet (dirVec l x.2.1) y.1 0 (0, EuclideanSpace.single l.rev 1))),
        fun _ => mixJet_symm _ _ _, ?_⟩
      simp [Φ, linJet_self hd, mixJet_self, mixJet_mixed, jetMix_apply]
  filter_upwards [eventually_all.2 fun l => C.ae_system_countable (hsys l) (by norm_num) (by simp)]
    with c hc
  refine (countable_iUnion hc).mono ?_
  rintro t ⟨x, hx, rfl, v, w, hv, h0, hw, z, β, h⟩
  obtain ⟨l, s, r, hr, rfl⟩ := exists_dirVec hv
  set J := C.jets c k x 0 with hJ
  set d := dirVec l s with hd
  set f : E2 := EuclideanSpace.single l.rev 1 with hf
  have hd0 : J.2.1 (0, d) = 0 := by simpa [linear_plane_smul, hr] using h0
  have hdec : ∀ u : E2, ((0 : ℝ), u) = u l • ((0 : ℝ), d) + (u l.rev - u l * s) • ((0 : ℝ), f) :=
    fun u => by
      have hu := sub_smul_dirVec l s u
      rw [← hd, ← hf, sub_eq_iff_eq_add'] at hu
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
      rw [← hu]
  have hD : ∀ u : E2, J.2.1 (0, u) = (u l.rev - u l * s) • J.2.1 (0, f) := fun u => by
    rw [hdec u, map_add, map_smul, map_smul, hd0, smul_zero, zero_add]
  set μ := w l.rev - w l * s with hμ
  have hμ0 : μ ≠ 0 := fun h' => hw (by rw [jetDir_apply, hD, ← hμ, h', zero_smul])
  have hrμ : r * μ ≠ 0 := mul_ne_zero hr hμ0
  refine mem_iUnion.2 ⟨l, (x, (s, (r * μ)⁻¹ * (z l.rev - z l * s),
    (r * μ)⁻¹ * (β * r ^ 2 - r * w l))), ⟨hx, trivial⟩, rfl, ?_⟩
  have h1 : (r * μ) • J.2.2 (0, d) (0, f) = (z l.rev - z l * s) • J.2.1 (0, f) +
      (β * r ^ 2 - r * w l) • J.2.2 (0, d) (0, d) := by
    rw [jetMix_apply, jetDir_apply, jetSec_apply, hD z, linear_plane_smul, _root_.smul_apply,
      _root_.smul_apply, linear_plane_smul, hdec w, map_add, map_smul, map_smul, ← hμ] at h
    linear_combination (norm := module) h
  have h2 : J.2.2 (0, d) (0, f) = ((r * μ)⁻¹ * (z l.rev - z l * s)) • J.2.1 (0, f) +
      ((r * μ)⁻¹ * (β * r ^ 2 - r * w l)) • J.2.2 (0, d) (0, d) := by
    rw [mul_smul, mul_smul, ← smul_add, ← h1, inv_smul_smul₀ hrμ]
  simp [Φ, ← hJ, ← hd, ← hf, hd0, jetMix_apply, h2]

/-! ### The perturbed family -/

variable {ρ : ContDiffBump (0 : E4)} {c : Coeff} {M : Type*} [TopologicalSpace M] {A : Atlas M}
  {e : Family A} {S : Finset M}

open Family in
/-- The perturbed family is regular at all but countably many of the times of non-zero weight. -/
theorem exists_countable_isRegularAt (h : IsSmall ρ c)
    (hS : ∀ b : M, ∃ a ∈ S, b ∈ (A.chart a).source)
    (hρ : ∀ s b, e.slowed.toFun s b ∈ Metric.closedBall (0 : E4) ρ.rIn)
    (hc : IsGoodCoeff (e.chartData S) c) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ t ∉ bad, pertWeight t ≠ 0 → (e.perturbed h).IsRegularAt t := by
  refine ⟨_, (countable_iUnion hc.alone_countable).union ((countable_iUnion
    hc.double_countable).union ((countable_iUnion hc.triple_countable).union
      (countable_iUnion hc.quadruple_countable))), fun t ht' ht => ?_⟩
  simp only [mem_union, mem_iUnion, not_or, not_exists] at ht'
  obtain ⟨hA, hD, hT3, hQ⟩ := ht'
  have hpair : ∀ {a b}, (e.perturbed h).shadow t b = (e.perturbed h).shadow t a → b ≠ a →
      (e.perturbed h).IsMultiple t ![a, b] := fun {a b} hb hne =>
    ⟨by intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | simp_all,
      by intro i j; fin_cases i <;> fin_cases j <;> simp [hb]⟩
  have halone : ∀ a b, ¬ (e.perturbed h).IsImmersedAt t a →
      (e.perturbed h).shadow t b = (e.perturbed h).shadow t a → b = a := by
    intro a b ha hb
    by_contra hne
    have hp := hpair hb hne
    obtain ⟨k, x, hx, hxt, hm, hT⟩ := exists_config h hS hρ ht _ hp.1
    obtain ⟨T, hT, hd, -⟩ := hT 0
    obtain ⟨v, hv, hv0⟩ : ∃ v, (e.perturbed h).shadowDeriv t a v = 0 ∧ v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact ha ((injective_iff_map_eq_zero _).2 hcon)
    exact hA k ⟨x, hx, hxt, hm hp.2, T v, fun h' => hv0 (hT.1 (h'.trans (map_zero _).symm)),
      by rw [← hd]; simpa using hv⟩
  refine ⟨branches_perturbed h hS hρ hc ht, halone, fun p hp h0' => ?_, fun p hp h0' => ?_,
    fun p hp => ?_⟩
  · have himm : ∀ i, (e.perturbed h).IsImmersedAt t (p i) := fun i => by
      by_contra hi
      exact (by decide : ∀ i : Fin 2, i.rev ≠ i) i (hp.1 (halone _ _ hi (hp.2 i.rev i)))
    obtain ⟨k, x, hx, hxt, hm, hT⟩ := exists_config h hS hρ ht p hp.1
    choose T hT hd _ _ using hT
    have hn : ∀ i, (e.perturbed h).normal t (p i) ≠ 0 := fun i =>
      ((e.perturbed h).isImmersedAt_iff t _).1 (himm i)
    refine hD k ⟨x, hx, hxt, hm hp.2, _, hn 0, fun q v => ?_⟩
    obtain ⟨w, rfl⟩ := (hT q).2 v
    rw [← hd]
    fin_cases q
    · exact (e.perturbed h).inner_normal_shadowDeriv t _ _
    · exact inner_eq_zero_of_cross₃_eq_zero h0' (hn 1)
        ((e.perturbed h).inner_normal_shadowDeriv t _ _)
  · obtain ⟨w, hw0, hw⟩ :=
      exists_dependent_of_det₃_eq_zero (immersed_of_triple h hS hρ hc ht hp) h0'
    obtain ⟨k, x, hx, hxt, hm, hT⟩ := exists_config h hS hρ ht p hp.1
    choose T hT hd _ _ using hT
    refine hT3 k ⟨x, hx, hxt, hm hp.2, fun i => T i (w i),
      ⟨0, 1, by decide, fun h' => hw0 0 ((hT 0).1 (h'.trans (map_zero _).symm)),
        fun h' => hw0 1 ((hT 1).1 (h'.trans (map_zero _).symm))⟩, fun i j => ?_⟩
    rw [← hd, ← hd]
    exact hw i j
  · obtain ⟨k, x, hx, hxt, hm, -⟩ := exists_config h hS hρ ht p hp.1
    exact hQ k ⟨x, hx, hxt, hm hp.2⟩

open Family in
/-- At the remaining times the singular points of the perturbed family are Whitney umbrellas. -/
theorem exists_umbrella_perturbed (h : IsSmall ρ c)
    (hS : ∀ b : M, ∃ a ∈ S, b ∈ (A.chart a).source)
    (hρ : ∀ s b, e.slowed.toFun s b ∈ Metric.closedBall (0 : E4) ρ.rIn)
    (hc : IsGoodCoeff (e.chartData S) c) {t : ℝ} (ht : pertWeight t ≠ 0)
    (hu : ∀ k, t ∉ badTimes (e.chartData S) c k)
    {b : M} (hb : ¬ (e.perturbed h).IsImmersedAt t b) :
    ∃ v w, (e.perturbed h).shadowDeriv t b v = 0 ∧
      LinearIndependent ℝ ![(e.perturbed h).shadowDeriv t b w,
        fderiv ℝ (fderiv ℝ ((e.perturbed h).shadow t ∘ (A.chart b).symm)) (A.chart b b) v v,
        fderiv ℝ (fderiv ℝ ((e.perturbed h).shadow t ∘ (A.chart b).symm)) (A.chart b b) v w] := by
  obtain ⟨hD0, hnd⟩ := branches_perturbed h hS hρ hc ht b hb
  obtain ⟨k, x, hx, hxt, -, hT⟩ := exists_config h hS hρ ht ![b]
    (Function.injective_of_subsingleton _)
  obtain ⟨T, hT, hd, -, hs⟩ := hT 0
  simp only [Matrix.cons_val_zero, shadowSecond_eq] at hd hs hnd
  set D := (e.perturbed h).shadowDeriv t b
  set H := fderiv ℝ (fderiv ℝ ((e.perturbed h).shadow t ∘ (A.chart b).symm)) (A.chart b b)
  set J := (e.chartData S).jets c k x 0 with hJ
  have hHsym : ∀ u u', H u u' = H u' u :=
    ((contDiffAt_shadow_chart t b ((A.chart b).map_source (A.mem_source b))).of_le
      (WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞)).isSymmSndFDerivAt (by simp)
  have hJsym : ∀ u u', J.2.2 u u' = J.2.2 u' u :=
    ((((e.chartData S).contDiffOn_map (k 0) c).contDiffAt
      (((e.chartData S).isOpen_domain (k 0)).mem_nhds (hx.1 0))).of_le
        (WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞)).isSymmSndFDerivAt (by simp)
  obtain ⟨v, hv, hv0⟩ : ∃ v, D v = 0 ∧ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hb ((injective_iff_map_eq_zero _).2 hcon)
  obtain ⟨w, hw⟩ : ∃ w, D w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hD0 (ContinuousLinearMap.ext hcon)
  obtain ⟨u₁, h1⟩ := hs (v + w)
  obtain ⟨u₂, h2⟩ := hs v
  obtain ⟨u₃, h3⟩ := hs w
  set G : E2 →L[ℝ] E3 := J.2.1.comp (ContinuousLinearMap.inr ℝ ℝ E2)
  have hG : ∀ u, jetDir u J = G u := fun u => rfl
  simp only [hG] at hd h1 h2 h3
  have hmix : H v w = jetMix (T v) (T w) J + G ((2 : ℝ)⁻¹ • (u₁ - u₂ - u₃)) := by
    have e1 : jetSec (T (v + w)) J = jetSec (T v) J + (2 : ℝ) • jetMix (T v) (T w) J +
        jetSec (T w) J := by
      simp only [jetSec_apply, jetMix_apply]
      rw [map_add, show ((0 : ℝ), T v + T w) = (0, T v) + (0, T w) by simp]
      simp only [map_add, _root_.add_apply, hJsym (0, T w) (0, T v)]
      module
    have e2 : H (v + w) (v + w) = H v v + (2 : ℝ) • H v w + H w w := by
      simp only [map_add, _root_.add_apply, hHsym w v]
      module
    rw [e1, e2, h2, h3] at h1
    simp only [map_smul, map_sub]
    linear_combination (norm := module) (2 : ℝ)⁻¹ • h1
  refine ⟨v, w, hv, Fintype.linearIndependent_iff.2 fun g hg => ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have hg2 : g 2 = 0 := by
    by_contra hne
    refine hu k ⟨x, hx, hxt, T v, T w, fun h' => hv0 (hT.1 (h'.trans (map_zero _).symm)),
      (hd v).symm.trans hv, fun h' => hw ((hd w).trans h'),
      -(g 0 / g 2) • T w - (g 1 / g 2) • u₂ - (2 : ℝ)⁻¹ • (u₁ - u₂ - u₃), -(g 1 / g 2), ?_⟩
    rw [hd, h2, hmix] at hg
    rw [hG, map_sub, map_sub, map_smul G, map_smul G (g 1 / g 2)]
    linear_combination (norm := skip) (g 2)⁻¹ • hg
    match_scalars <;> field_simp <;> ring
  have hg1 : g 1 = 0 := by
    by_contra hne
    refine hnd v hv0 hv (-(g 0 / g 1) • w) ?_
    rw [hg2, zero_smul, add_zero] at hg
    rw [map_smul]
    linear_combination (norm := skip) -(g 1)⁻¹ • hg
    match_scalars <;> field_simp <;> ring
  have hg0 : g 0 = 0 := by
    rw [hg2, hg1, zero_smul, zero_smul, add_zero, add_zero] at hg
    exact (smul_eq_zero.1 hg).resolve_right hw
  intro i
  fin_cases i <;> assumption

end Checks.GenericSurfaceKnot
