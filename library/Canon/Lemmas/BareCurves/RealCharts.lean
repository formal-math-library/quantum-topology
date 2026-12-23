/-
Charts of a Riemann surface in which an antiholomorphic involution is the conjugation.
-/
import Canon.Lemmas.BareCurves.Basic
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PlaneCoverSurface
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-!
# Real charts

At a fixed point of an antiholomorphic involution `τ` of a Riemann surface there is a holomorphic
chart onto a disc in which `τ` is the conjugation: for a holomorphic function `f` that vanishes at
the point, one of `f + conj (f ∘ τ)` and `i f + conj (i f ∘ τ)` has a derivative that is not zero.
A closed set that together with its image covers the surface, and meets its image in fixed points
only, is one half of such a disc.

## Main definitions

* `BareCurves.IsHalfIn`: halves of open sets.

## Main results

* `BareCurves.IsRealStructure.mdifferentiableAt_conj_comp`: the conjugate of a holomorphic function.
* `BareCurves.IsRealStructure.exists_chart`: the chart.
* `BareCurves.IsHalfIn.subset_or_disjoint`, `BareCurves.IsHalfIn.mem_iff_or`: a half in connected
  sets without fixed points, and in such discs.
-/

open Filter Function Metric Set Topology
open Manifold StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold

namespace BareCurves

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D] {τ : D → D}

namespace IsRealStructure

/-- The conjugate of a holomorphic function after the involution is holomorphic. -/
theorem mdifferentiableAt_conj_comp (hτ : IsRealStructure τ) {f : D → ℂ} {p : D}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (τ p)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun q => conj (f (τ q))) p := by
  have hp := mem_chart_source ℂ (τ p)
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ (chartAt ℂ (τ p)).symm) (chartAt ℂ (τ p) (τ p)) :=
    MDifferentiableAt.comp_of_eq _ hf ((mdifferentiable_chart (τ p)).mdifferentiableAt_symm
      (mem_chart_target ℂ (τ p))) ((chartAt ℂ (τ p)).left_inv hp)
  have h2 := h1.differentiableAt.conj_conj.mdifferentiableAt
  refine (MDifferentiableAt.comp_of_eq _ h2 (hτ.mdifferentiableAt_conj p) rfl).congr_of_eventuallyEq
    ?_
  filter_upwards [hτ.continuous.continuousAt.preimage_mem_nhds
    ((chartAt ℂ (τ p)).open_source.mem_nhds hp)] with q hq
  simp [(chartAt ℂ (τ p)).left_inv hq]

/-- **At a fixed point there is a chart in which the involution is the conjugation.** -/
theorem exists_chart (hτ : IsRealStructure τ) {p : D} (hp : τ p = p) {U : Set D} (hU : U ∈ 𝓝 p) :
    ∃ ζ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D, p ∈ ζ.source ∧ ζ.source ⊆ U ∧ ζ p = 0 ∧
      (∃ r > 0, ζ.target = ball 0 r) ∧ ∀ q ∈ ζ.source, τ q ∈ ζ.source ∧ ζ (τ q) = conj (ζ q) := by
  set φ := chartAt ℂ p
  have hpφ : p ∈ φ.source := mem_chart_source ℂ p
  have hpt : φ p ∈ φ.target := φ.map_source hpφ
  have hinv : φ.symm (φ p) = p := φ.left_inv hpφ
  set f : D → ℂ := fun q => φ q - φ p with hf
  have hfd : ∀ q ∈ φ.source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f q := fun q hq =>
    ((mdifferentiable_chart p).mdifferentiableAt hq).sub mdifferentiableAt_const
  set f' : D → ℂ := fun q => conj (f (τ q)) with hf'
  -- the open set on which both functions are holomorphic, read in the chart
  set W : Set ℂ := φ.target ∩ φ.symm ⁻¹' (τ ⁻¹' φ.source)
  have hWo : IsOpen W := φ.isOpen_inter_preimage_symm (φ.open_source.preimage hτ.continuous)
  have hpW : φ p ∈ W := ⟨hpt, by rwa [mem_preimage, hinv, mem_preimage, hp]⟩
  have hk : DifferentiableOn ℂ (f' ∘ φ.symm) W := fun z hz =>
    (MDifferentiableAt.comp z (hτ.mdifferentiableAt_conj_comp (hfd _ hz.2)) ((mdifferentiable_chart
      p).mdifferentiableAt_symm hz.1)).differentiableAt.differentiableWithinAt
  set c := deriv (f' ∘ φ.symm) (φ p)
  have hc : HasDerivAt (f' ∘ φ.symm) c (φ p) := hk.hasDerivAt (hWo.mem_nhds hpW)
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u + conj u * c ≠ 0 := by
    by_contra! h
    have h1 := h 1
    have h2 := h Complex.I
    simp only [map_one, one_mul, Complex.conj_I] at h1 h2
    have h3 : Complex.I * (1 - c) = 0 := by linear_combination h2
    have h4 : (2 : ℂ) = 0 := by
      linear_combination h1 + (mul_eq_zero.1 h3).resolve_left Complex.I_ne_zero
    exact two_ne_zero h4
  set g : D → ℂ := fun q => u * f q + conj (u * f (τ q)) with hg
  have hgτ : ∀ q, g (τ q) = conj (g q) := fun q => by
    simp only [hg, hτ.involutive q, map_add, Complex.conj_conj, add_comm]
  have hgp : g p = 0 := by simp [hg, hp, hf]
  -- the sum is a local diffeomorphism
  have hh : ∀ z, (g ∘ φ.symm) z = u * f (φ.symm z) + conj u * (f' ∘ φ.symm) z := fun z => by
    simp [hg, hf']
  have hd : HasDerivAt (g ∘ φ.symm) (u + conj u * c) (φ p) := by
    have h1 : HasDerivAt (fun z => f (φ.symm z)) 1 (φ p) := by
      refine ((hasDerivAt_id (φ p)).sub_const (φ p)).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_target.mem_nhds hpt] with z hz
      simp [hf, φ.right_inv hz]
    exact (((h1.const_mul u).add (hc.const_mul (conj u))).congr_deriv
      (by rw [mul_one])).congr_of_eventuallyEq (.of_forall hh)
  have hloc : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω g p := by
    have hG : DifferentiableOn ℂ (g ∘ φ.symm) W := by
      refine DifferentiableOn.congr (f := fun z => u * f (φ.symm z) + conj u * (f' ∘ φ.symm) z) ?_
        fun z _ => hh z
      refine DifferentiableOn.add (DifferentiableOn.const_mul ?_ u) (hk.const_mul _)
      exact ((differentiable_id.sub_const (φ p)).differentiableOn).congr fun z hz => by
        simp [hf, φ.right_inv hz.1]
    have h1 : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (g ∘ φ.symm) (φ p) := by
      refine isLocalDiffeomorphAt_of_deriv_ne_zero ?_ (by rwa [hd.deriv])
      filter_upwards [hWo.mem_nhds hpW] with z hz
      exact (hG.analyticAt (hWo.mem_nhds hz)).contDiffAt
    have h2 : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ p :=
      isLocalDiffeomorphAt_of_symm_contMDiffOn φ contMDiffOn_chart contMDiffOn_chart_symm hpφ
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (h2.comp 𝓘(ℂ) ℂ h1) ?_
    filter_upwards [φ.open_source.mem_nhds hpφ] with q hq
    simp [φ.left_inv hq]
  obtain ⟨Φ, hpΦ, hΦ⟩ := hloc
  -- a disc in the image of an invariant set
  set O : Set D := interior U ∩ Φ.source
  have hOo : IsOpen O := isOpen_interior.inter Φ.open_source
  set S : Set D := O ∩ τ ⁻¹' O
  have hSo : IsOpen S := hOo.inter (hOo.preimage hτ.continuous)
  have hpO : p ∈ O := ⟨mem_interior_iff_mem_nhds.2 hU, hpΦ⟩
  have hpS : p ∈ S := ⟨hpO, by rwa [mem_preimage, hp]⟩
  set e := Φ.toOpenPartialHomeomorph
  have heg : ∀ q ∈ O, e q = g q := fun q hq => (hΦ hq.2).symm
  have hSe : S ⊆ e.source := fun q hq => hq.1.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_image_of_subset_source hSo hSe) 0
    ⟨p, hpS, by rw [heg p hpO, hgp]⟩
  set T : Set D := S ∩ e ⁻¹' ball 0 r
  have hTo : IsOpen T := by
    have h1 := (e.isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := r))).inter hSo
    convert h1 using 1
    ext q
    exact ⟨fun hq => ⟨⟨hSe hq.1, hq.2⟩, hq.1⟩, fun hq => ⟨hq.2, hq.1.2⟩⟩
  have hsource : (e.restrOpen T hTo).source = T := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.2 fun q hq => hSe hq.1
  have hcoe : ∀ q, e.restrOpen T hTo q = e q := fun _ => rfl
  refine ⟨e.restrOpen T hTo, ?_, ?_, ?_, ?_, ⟨r, hr, ?_⟩, ?_⟩
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      (Φ.contMDiffOn_toFun.mono fun q hq => hq.1) (Φ.contMDiffOn_invFun.mono fun q hq => hq.1)
  · rw [hsource]
    exact ⟨hpS, by simp [heg p hpO, hgp, hr]⟩
  · rw [hsource]
    exact fun q hq => interior_subset hq.1.1.1
  · rw [hcoe, heg p hpO, hgp]
  · rw [← OpenPartialHomeomorph.image_source_eq_target, hsource]
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact hq.2
    · obtain ⟨q, hq, rfl⟩ := hball hw
      exact ⟨q, ⟨hq, hw⟩, rfl⟩
  · rw [hsource]
    intro q hq
    have h1 : e (τ q) = conj (e q) := by rw [heg _ hq.1.2, heg _ hq.1.1, hgτ]
    refine ⟨⟨⟨hq.1.2, ?_⟩, ?_⟩, h1⟩
    · rw [mem_preimage, hτ.involutive q]
      exact hq.1.1
    · have h2 := hq.2
      rw [mem_preimage, mem_ball_zero_iff] at h2 ⊢
      rwa [h1, RCLike.norm_conj]

end IsRealStructure

omit [ChartedSpace ℂ D] [RiemannSurface D]

/-- In the invariant set `G` the set `A` is **a half** for the involution `τ`. -/
structure IsHalfIn (τ : D → D) (A G : Set D) : Prop where
  isOpen_diff : IsOpen (G \ A)
  apply_mem : ∀ q ∈ G, τ q ∈ G
  mem_or_mem : ∀ q ∈ G, q ∈ A ∨ τ q ∈ A
  apply_eq : ∀ q ∈ G, q ∈ A → τ q ∈ A → τ q = q

namespace IsHalfIn

variable {A G : Set D}

/-- A connected set without fixed points lies in the half or in its complement. -/
theorem subset_or_disjoint (h : IsHalfIn τ A G) (hτ : Continuous τ) {N : Set D}
    (hN : IsPreconnected N) (hNG : N ⊆ G) (hfix : ∀ q ∈ N, τ q ≠ q) : N ⊆ A ∨ Disjoint N A := by
  have h1 : Disjoint (G \ A) (τ ⁻¹' (G \ A)) := Set.disjoint_left.2 fun q hq hq' =>
    (h.mem_or_mem q hq.1).elim hq.2 hq'.2
  have h2 : N ⊆ G \ A ∪ τ ⁻¹' (G \ A) := fun q hq => by
    by_cases hA : q ∈ A
    · exact Or.inr ⟨h.apply_mem q (hNG hq), fun hA' => hfix q hq (h.apply_eq q (hNG hq) hA hA')⟩
    · exact Or.inl ⟨hNG hq, hA⟩
  rcases hN.subset_or_subset h.isOpen_diff (h.isOpen_diff.preimage hτ) h1 h2 with h3 | h3
  · exact Or.inr (Set.disjoint_left.2 fun q hq => (h3 hq).2)
  · exact Or.inl fun q hq => (h.mem_or_mem q (hNG hq)).resolve_right (h3 hq).2

/-- In a disc in which the involution is the conjugation a half is the upper or the lower half of
the disc. -/
theorem mem_iff_or (h : IsHalfIn τ A G) (hτ : Continuous τ) {ζ : OpenPartialHomeomorph D ℂ}
    (hG : ζ.source ⊆ G) {r : ℝ} (hr : ζ.target = ball 0 r)
    (hζ : ∀ q ∈ ζ.source, τ q ∈ ζ.source ∧ ζ (τ q) = conj (ζ q)) :
    (∀ q ∈ ζ.source, q ∈ A ↔ 0 ≤ (ζ q).im) ∨ ∀ q ∈ ζ.source, q ∈ A ↔ (ζ q).im ≤ 0 := by
  have hfix : ∀ q ∈ ζ.source, τ q = q ↔ (ζ q).im = 0 := fun q hq => by
    rw [← ζ.injOn.eq_iff (hζ q hq).1 hq, (hζ q hq).2, Complex.conj_eq_iff_im]
  have hreal : ∀ q ∈ ζ.source, (ζ q).im = 0 → q ∈ A := fun q hq h0 => by
    have h1 := h.mem_or_mem q (hG hq)
    rwa [(hfix q hq).2 h0, or_self] at h1
  set N : Set D := ζ.symm '' (ball 0 r ∩ {z | 0 < z.im})
  have hmem : ∀ q ∈ ζ.source, 0 < (ζ q).im → q ∈ N := fun q hq h0 =>
    ⟨ζ q, ⟨hr ▸ ζ.map_source hq, h0⟩, ζ.left_inv hq⟩
  have hNs : ∀ q ∈ N, q ∈ ζ.source ∧ 0 < (ζ q).im := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ ζ.target := hr ▸ hz.1
    exact ⟨ζ.map_target hz', (ζ.right_inv hz').symm ▸ hz.2⟩
  have hconj : ∀ q ∈ ζ.source, (ζ q).im < 0 → τ q ∈ N := fun q hq h0 =>
    hmem _ (hζ q hq).1 (by rw [(hζ q hq).2, Complex.conj_im]; linarith)
  have hc : IsPreconnected N :=
    ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
      (ζ.continuousOn_symm.mono fun z hz => hr ▸ hz.1)
  rcases h.subset_or_disjoint hτ hc (fun q hq => hG (hNs q hq).1)
    (fun q hq h0 => (hNs q hq).2.ne' ((hfix q (hNs q hq).1).1 h0)) with h1 | h1
  · refine Or.inl fun q hq => ⟨fun hA => ?_, fun h0 => ?_⟩
    · by_contra! hlt
      exact hlt.ne ((hfix q hq).1 (h.apply_eq q (hG hq) hA (h1 (hconj q hq hlt))))
    · exact h0.eq_or_lt.elim (fun h0 => hreal q hq h0.symm) fun h0 => h1 (hmem q hq h0)
  · refine Or.inr fun q hq => ⟨fun hA => ?_, fun h0 => ?_⟩
    · by_contra! hlt
      exact Set.disjoint_left.1 h1 (hmem q hq hlt) hA
    · exact h0.eq_or_lt.elim (hreal q hq) fun h0 => (h.mem_or_mem q (hG hq)).resolve_right
        (Set.disjoint_left.1 h1 (hconj q hq h0))

end IsHalfIn

end BareCurves
