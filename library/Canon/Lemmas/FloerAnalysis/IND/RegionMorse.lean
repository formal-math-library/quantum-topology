/-
Morse perturbations of a function on a Riemann surface away from its zero set.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.Manifold.MorseGeneric
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Morse perturbations on a Riemann surface

A non-negative smooth function on a compact Riemann surface without critical points near its
zero set, the zeros apart, is changed away from its zero set into one all of whose critical
points off the zero set are non-degenerate.  There are then finitely many of them.

## Main results

* `FloerAnalysis.RegionIndex.exists_morse`: the perturbation.
* `FloerAnalysis.RegionIndex.finite_critical`: finitely many critical points.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The plane as the Euclidean plane. -/
def planeEquiv : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The second derivative of `f` at `p` in the chart at `p` is non-degenerate. -/
def HasRegularHessian (f : S → ℝ) (p : S) : Prop :=
  ∀ u : ℂ, u ≠ 0 →
    ∃ v : ℂ, fderiv ℝ (fderiv ℝ (f ∘ (chartAt ℂ p).symm)) (chartAt ℂ p p) u v ≠ 0

/-- The model of the surface on the Euclidean plane has no boundary. -/
theorem boundaryless_planeEquiv :
    (𝓘(ℝ, ℂ).transContinuousLinearEquiv planeEquiv).Boundaryless :=
  ⟨by rw [ModelWithCorners.transContinuousLinearEquiv_range, modelWithCornersSelf_coe, range_id,
    image_univ, planeEquiv.surjective.range_eq]⟩

/-- Critical points for the real model of the surface on the Euclidean plane. -/
theorem isCriticalPoint_planeEquiv_iff {f : S → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) (p : S) :
    (Manifold.IsCriticalPoint (𝓘(ℝ, ℂ).transContinuousLinearEquiv planeEquiv) f p ↔
      chartGradient f p = 0) ∧
    (Manifold.IsNondegenerateCriticalPointB (𝓘(ℝ, ℂ).transContinuousLinearEquiv planeEquiv) f p →
      HasRegularHessian f p) := by
  set e := planeEquiv with he
  set I' := (𝓘(ℝ, ℂ).transContinuousLinearEquiv e) with hI'
  have hf' : ContMDiff I' 𝓘(ℝ, ℝ) ∞ f :=
    (e.contMDiff_transContinuousLinearEquiv_left (I := 𝓘(ℝ, ℂ))).2 hf
  set φ := chartAt ℂ p with hφ
  have := boundaryless_planeEquiv
  rw [← he, ← hI'] at this
  set y := extChartAt I' p p with hy
  have hys : (extChartAt I' p).symm y = p := (extChartAt I' p).left_inv (mem_extChartAt_source p)
  have hyt : y ∈ interior (extChartAt I' p).target := by
    rw [(isOpen_extChartAt_target (I := I') p).interior_eq]
    exact (extChartAt I' p).map_source (mem_extChartAt_source p)
  have hcomp : f ∘ (extChartAt I' p).symm = (f ∘ φ.symm) ∘ e.symm := by
    rw [hI', ModelWithCorners.coe_extChartAt_transContinuousLinearEquiv_symm]
    ext z
    simp [hφ]
  have hy' : e.symm y = φ p := by
    simp [hy, hI', hφ]
  have hc := contDiffOn_comp_symm (n := ⊤) hf.contMDiffOn (U := univ) (chartAt_mem p)
  have hmem : φ p ∈ φ.target ∩ φ.symm ⁻¹' univ := ⟨φ.map_source (mem_chart_source ℂ p), trivial⟩
  have hd : ContDiffAt ℝ ∞ (f ∘ φ.symm) (φ p) :=
    hc.contDiffAt ((φ.isOpen_inter_preimage_symm isOpen_univ).mem_nhds hmem)
  have h1 : ∀ z, fderiv ℝ ((f ∘ φ.symm) ∘ e.symm) z =
      (fderiv ℝ (f ∘ φ.symm) (e.symm z)).comp (e.symm : _ →L[ℝ] ℂ) := fun z =>
    e.symm.comp_right_fderiv
  refine ⟨?_, fun h => ?_⟩
  · have := Manifold.isCriticalPoint_extChartAt_symm_iff hf' p hyt
    rw [hys, hcomp, h1, hy'] at this
    rw [this, chartGradient, dualVector_eq_zero, ← hφ]
    refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h => by simp [h]⟩
    simpa using DFunLike.congr_fun h (e v)
  · have := Manifold.isNondegenerateCriticalPoint_extChartAt_symm_iff hf' p hyt
    rw [hys, hcomp] at this
    obtain ⟨-, h2⟩ := this.1 h
    intro u hu
    obtain ⟨v, hv⟩ := h2 (e u) (fun h0 => hu (e.injective (by rw [h0, map_zero])))
    refine ⟨e.symm v, fun h0 => hv ?_⟩
    set P := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) ℂ ℝ).flip
      (e.symm : _ →L[ℝ] ℂ) with hP
    have h3 : fderiv ℝ ((f ∘ φ.symm) ∘ e.symm) = fun z => P (fderiv ℝ (f ∘ φ.symm) (e.symm z)) :=
      funext fun z => by rw [h1]; rfl
    have hd2 : HasFDerivAt (fderiv ℝ (f ∘ φ.symm))
        (fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ p)) (e.symm y) := by
      rw [hy']
      exact ((hd.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : ℕ∞ω) ≤ ∞)).differentiableAt one_ne_zero).hasFDerivAt
    have h4 := P.hasFDerivAt.comp y (hd2.comp y e.symm.hasFDerivAt)
    rw [h3]
    change fderiv ℝ (⇑P ∘ fderiv ℝ (f ∘ φ.symm) ∘ ⇑e.symm) y (e u) v = 0
    rw [h4.fderiv]
    simpa [hP, hφ] using h0

/-- **A Morse perturbation away from the zero set.** -/
theorem exists_morse [CompactSpace S] {g : S → ℝ} (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g)
    (hg0 : ∀ x, 0 ≤ g x) {K : Set S} (hK : ∀ x, g x = 0 ↔ x ∈ K) {N : Set S} (hN : IsOpen N)
    (hKN : K ⊆ N) (hcrit : ∀ x ∈ N, x ∉ K → chartGradient g x ≠ 0) :
    ∃ (W : Set S) (f : S → ℝ), IsOpen W ∧ K ⊆ W ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x ∈ W, f x = g x) ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x = 0 ↔ x ∈ K) ∧
      (∀ x ∈ W, x ∉ K → chartGradient f x ≠ 0) ∧
      ∀ x, x ∉ K → chartGradient f x = 0 → HasRegularHessian f x := by
  have hKc : IsClosed K := by
    have : K = g ⁻¹' {0} := by ext x; simp [hK]
    rw [this]
    exact isClosed_singleton.preimage hg.continuous
  obtain ⟨W₂, hW₂, hKW₂, hW₂N⟩ := normal_exists_closure_subset hKc hN hKN
  obtain ⟨W₁, hW₁, hKW₁, hW₁W₂⟩ := normal_exists_closure_subset hKc hW₂ hKW₂
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ, 0 < δ ∧ ∀ x ∉ W₁, δ ≤ g x := by
    rcases eq_empty_or_nonempty W₁ᶜ with h | h
    · exact ⟨1, one_pos, fun x hx => absurd (h ▸ hx : x ∈ (∅ : Set S)) (notMem_empty x)⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hW₁.isClosed_compl.isCompact.exists_isMinOn h hg.continuous.continuousOn
    exact ⟨g x₀, (hg0 x₀).lt_of_ne fun h0 => hx₀ (hKW₁ ((hK x₀).1 h0.symm)), fun x hx => hmin hx⟩
  set I' := (𝓘(ℝ, ℂ).transContinuousLinearEquiv planeEquiv) with hI'
  have := boundaryless_planeEquiv
  rw [← hI'] at this
  have hint : ∀ x : S, I'.IsInteriorPoint x := fun x => by
    rw [ModelWithCorners.isInteriorPoint_iff, (isOpen_extChartAt_target (I := I') x).interior_eq]
    exact (extChartAt I' x).map_source (mem_extChartAt_source x)
  obtain ⟨f, hf', heq, hclose, hmorse⟩ := Manifold.exists_contMDiff_forall_nondegenerate (I := I')
    (f₀ := g) ((planeEquiv.contMDiff_transContinuousLinearEquiv_left (I := 𝓘(ℝ, ℂ))).2 hg)
    (Z₀ := closure W₂ \ W₁) (isClosed_closure.isCompact.diff hW₁) (fun x _ => hint x)
    (fun x hx hc => absurd ((isCriticalPoint_planeEquiv_iff hg x).1.1 hc)
      (hcrit x (hW₂N hx.1) fun h => hx.2 (hKW₁ h)))
    (C := W₂ᶜ) hW₂.isClosed_compl.isCompact (fun x _ => hint x) (S := closure W₁) isClosed_closure
    (disjoint_left.2 fun x hx hx1 => hx (hW₁W₂ hx1)) hδ
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f :=
    (planeEquiv.contMDiff_transContinuousLinearEquiv_left (I := 𝓘(ℝ, ℂ))).1 hf'
  have hfg : ∀ x ∈ W₁, f x = g x := fun x hx => heq x (subset_closure hx)
  have hcritW : ∀ x ∈ W₁, x ∉ K → chartGradient f x ≠ 0 := fun x hx hxK => by
    rw [chartGradient_congr (eventually_of_mem (hW₁.mem_nhds hx) hfg)]
    exact hcrit x (hW₂N (subset_closure (hW₁W₂ (subset_closure hx)))) hxK
  have hpos : ∀ x, (0 ≤ f x) ∧ (f x = 0 ↔ x ∈ K) := fun x => by
    by_cases hx : x ∈ W₁
    · rw [hfg x hx]
      exact ⟨hg0 x, hK x⟩
    · have h1 := hmin x hx
      have h2 := (abs_lt.1 (hclose x)).1
      exact ⟨by linarith, ⟨fun h => by linarith, fun h => absurd (hKW₁ h) hx⟩⟩
  refine ⟨W₁, f, hW₁, hKW₁, hf, hfg, fun x => (hpos x).1, fun x => (hpos x).2, hcritW,
    fun x hxK h0 => ?_⟩
  have hxW : x ∉ W₁ := fun hx => hcritW x hx hxK h0
  refine (isCriticalPoint_planeEquiv_iff hf x).2
    (hmorse x ?_ ((isCriticalPoint_planeEquiv_iff hf x).1.2 h0))
  by_cases hx : x ∈ W₂
  · exact Or.inl ⟨subset_closure hx, hxW⟩
  · exact Or.inr hx

/-- **Non-degenerate critical points in a compact set are finitely many.** -/
theorem finite_critical [CompactSpace S] {f : S → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f)
    {C : Set S} (hC : IsClosed C) (hreg : ∀ x ∈ C, chartGradient f x = 0 → HasRegularHessian f x) :
    {x ∈ C | chartGradient f x = 0}.Finite := by
  have hread : ∀ p q : S, q ∈ (chartAt ℂ p).source → (chartGradient f q = 0 ↔
      fderiv ℝ (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) = 0) := fun p q hq => by
    rw [chartGradient_eq (chartAt_mem p) hq
      (differentiableAt_comp_symm ((hf q).of_le (by simp)) (chartAt_mem p) hq), mul_eq_zero,
      dualVector_eq_zero]
    exact ⟨fun h => h.resolve_left (by simp [toChart_ne_zero (chartAt_mem p) hq]), Or.inr⟩
  have hsub : IsClosed {x ∈ C | chartGradient f x = 0} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    refine ⟨hC.closure_subset (closure_mono (fun y hy => hy.1) hx), ?_⟩
    by_contra hne
    set φ := chartAt ℂ x with hφ
    have hc := (contDiffOn_comp_symm (n := ⊤) hf.contMDiffOn (U := univ) (chartAt_mem x))
    have hcont : ContinuousAt (fun q => fderiv ℝ (f ∘ φ.symm) (φ q)) x := by
      have h1 := (hc.continuousOn_fderiv_of_isOpen (φ.isOpen_inter_preimage_symm isOpen_univ)
        (by simp)).continuousAt ((φ.isOpen_inter_preimage_symm isOpen_univ).mem_nhds
          ⟨φ.map_source (mem_chart_source ℂ x), trivial⟩)
      exact h1.comp (φ.continuousAt (mem_chart_source ℂ x))
    have hne' : fderiv ℝ (f ∘ φ.symm) (φ x) ≠ 0 := fun h =>
      hne ((hread x x (mem_chart_source ℂ x)).2 h)
    obtain ⟨y, ⟨hy, hys⟩, hyC⟩ := mem_closure_iff_nhds.1 hx _
      (inter_mem (hcont.eventually_ne hne') (φ.open_source.mem_nhds (mem_chart_source ℂ x)))
    exact hy ((hread x y hys).1 hyC.2)
  refine hsub.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp => ?_)
  set φ := chartAt ℂ p with hφ
  have hc := contDiffOn_comp_symm (n := ⊤) hf.contMDiffOn (U := univ) (chartAt_mem p)
  have hd : ContDiffAt ℝ ∞ (f ∘ φ.symm) (φ p) := hc.contDiffAt
    ((φ.isOpen_inter_preimage_symm isOpen_univ).mem_nhds
      ⟨φ.map_source (mem_chart_source ℂ p), trivial⟩)
  have hD := ((hd.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : ℕ∞ω) ≤ ∞)).differentiableAt one_ne_zero).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ p)) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra h0
    obtain ⟨v, hv⟩ := hreg p hp.1 hp.2 u h0
    exact hv (by rw [← hφ, hu]; rfl)
  obtain ⟨r, -, hr⟩ := LinearMap.exists_antilipschitzWith
    (fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ p) : ℂ →ₗ[ℝ] ℂ →L[ℝ] ℝ)
    (LinearMap.ker_eq_bot.2 hinj)
  have hev := hD.eventually_ne (c := (0 : ℂ →L[ℝ] ℝ)) ⟨r, hr⟩
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1
    (inter_mem ((φ.continuousAt (mem_chart_source ℂ p)).preimage_mem_nhds hev)
      (φ.open_source.mem_nhds (mem_chart_source ℂ p)))
  refine ⟨V, hVo, Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.2 ⟨hpV, hp⟩)⟩
  by_contra hne
  exact (hV hq.1).1 (fun h => hne (φ.injOn (hV hq.1).2 (mem_chart_source ℂ p) h))
    ((hread p q (hV hq.1).2).1 hq.2.2)

end RegionIndex

end FloerAnalysis

end
