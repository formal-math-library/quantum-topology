import Canon.Lemmas.CobordismLow.Submanifold
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The level zero of a surface invariant along a line

A surface in `ℝ × V` that is invariant under translation along `ℝ` meets the level zero in a
smooth curve. So a framed surface invariant in height is the product of the line with a curve.

## Main results

* `CobordismLow.isSubmanifold_one_slice`
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- A two-dimensional submanifold of `ℝ × V` invariant under translation along `ℝ` meets
`{0} × V` in a one-dimensional submanifold. -/
theorem isSubmanifold_one_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set (ℝ × V)} (hS : IsSubmanifold 2 S)
    (hinv : ∀ (s : ℝ) (v : V), ((0 : ℝ), v) ∈ S → (s, v) ∈ S) :
    IsSubmanifold 1 {v : V | ((0 : ℝ), v) ∈ S} := by
  intro p hp
  obtain ⟨c, hc⟩ := hS _ hp
  have he : ((1 : ℝ), (0 : V)) ∈ Submodule.span ℝ (tangentConeAt ℝ S ((0 : ℝ), p)) := by
    refine Submodule.subset_span ?_
    have := mem_tangentConeAt_of_segment_subset (x := ((0 : ℝ), p))
      (y := ((0 : ℝ), p) + ((1 : ℝ), (0 : V))) (s := S) (by
        rw [segment_eq_image']
        rintro _ ⟨r, -, rfl⟩
        simpa using hinv r p hp)
    simpa using this
  set x₀ := c.coord ((0 : ℝ), p)
  have hx₀ : x₀ ∈ c.domain := c.coord_mem _ hc
  set a := fderiv ℝ c.coord ((0 : ℝ), p) ((1 : ℝ), (0 : V))
  have ha : fderiv ℝ c.param x₀ a = ((1 : ℝ), (0 : V)) := c.fderiv_param_coord ⟨hp, hc⟩ he
  -- the height and a functional killing `a` are coordinates near `x₀`
  set l : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    a 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 -
      a 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  set h : (Fin 2 → ℝ) → ℝ := fun x ↦ (c.param x).1
  have hh : ContDiffOn ℝ ∞ h c.domain := c.contDiffOn_param.fst
  set G : (Fin 2 → ℝ) → ℝ × ℝ := fun x ↦ (h x, l x)
  have hG : ContDiffOn ℝ ∞ G c.domain := hh.prodMk l.contDiff.contDiffOn
  set U := c.domain ∩ (fun x ↦ fderiv ℝ h x a) ⁻¹' {0}ᶜ
  have hU : IsOpen U := ((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp_continuousOn
    (hh.continuousOn_fderiv_of_isOpen c.isOpen_domain (by simp))).isOpen_inter_preimage
      c.isOpen_domain isOpen_compl_singleton
  have hha : fderiv ℝ h x₀ a = 1 := by
    rw [show fderiv ℝ h x₀ = _ from ((c.differentiableAt_param hx₀).hasFDerivAt.fst).fderiv]
    simp [ha]
  have hxU : x₀ ∈ U := ⟨hx₀, by simp [hha]⟩
  have hderiv : ∀ x ∈ U, ∃ T : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ,
      HasFDerivAt G (T : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ) x := by
    rintro x ⟨hx, hxa⟩
    have hd : HasFDerivAt G ((fderiv ℝ h x).prod l) x :=
      ((hh.differentiableOn (by simp)).differentiableAt
        (c.isOpen_domain.mem_nhds hx)).hasFDerivAt.prodMk l.hasFDerivAt
    have hinj : Function.Injective ((fderiv ℝ h x).prod l) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
      replace h2 : a 0 * w 1 = a 1 * w 0 := by simpa [l, sub_eq_zero] using h2
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra hne
        exact hxa (by simp [show a = 0 from funext fun i ↦ by_contra fun hi ↦ hne ⟨i, hi⟩])
      have hw' : w = (w i / a i) • a := by
        funext j
        fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> field_simp <;> linarith
      rw [ContinuousLinearMap.prod_apply, hw', map_smul, smul_eq_mul] at h1
      rw [hw', (mul_eq_zero.1 h1).resolve_right hxa, zero_smul]
    refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq ((fderiv ℝ h x).prod l).toLinearMap hinj
      (by simp)).toContinuousLinearEquiv, ?_⟩
    convert hd using 1
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  obtain ⟨T₀, hT₀⟩ := hderiv x₀ hxU
  have hG₀ : ContDiffAt ℝ ∞ G x₀ := (hG x₀ hx₀).contDiffAt (c.isOpen_domain.mem_nhds hx₀)
  set e := hG₀.toOpenPartialHomeomorph G hT₀ (by simp)
  have hex : x₀ ∈ e.source := hG₀.mem_toOpenPartialHomeomorph_source hT₀ (by simp)
  set D := e.source ∩ U
  set W := e.target ∩ e.symm ⁻¹' D
  have hD : IsOpen D := e.open_source.inter hU
  have hW : IsOpen W := e.symm.isOpen_inter_preimage hD
  have hsymm : ContDiffOn ℝ ∞ e.symm W := fun y hy ↦ by
    obtain ⟨T, hT⟩ := hderiv _ hy.2.2
    exact (e.contDiffAt_symm hy.1 hT
      ((hG _ hy.2.2.1).contDiffAt (c.isOpen_domain.mem_nhds hy.2.2.1))).contDiffWithinAt
  have hι : ContDiff ℝ ∞ fun r : Fin 1 → ℝ ↦ ((0 : ℝ), r 0) :=
    contDiff_const.prodMk (contDiff_apply ℝ ℝ (0 : Fin 1))
  have hj : ContDiff ℝ ∞ fun v : V ↦ ((0 : ℝ), v) := contDiff_const.prodMk contDiff_id
  set ψ : V → Fin 2 → ℝ := fun v ↦ c.coord ((0 : ℝ), v)
  set O := (fun v : V ↦ ((0 : ℝ), v)) ⁻¹' c.source
  have hψ : ContDiffOn ℝ ∞ ψ O := c.contDiffOn_coord.comp hj.contDiffOn fun v hv ↦ hv
  have hline : ∀ r : Fin 1 → ℝ, ((0 : ℝ), r 0) ∈ W →
      ((0 : ℝ), (c.param (e.symm (0, r 0))).2) = c.param (e.symm (0, r 0)) ∧
        l (e.symm (0, r 0)) = r 0 := fun r hr ↦ by
    have := Prod.ext_iff.1 (e.right_inv hr.1)
    exact ⟨Prod.ext this.1.symm rfl, this.2⟩
  refine ⟨{
    domain := (fun r : Fin 1 → ℝ ↦ ((0 : ℝ), r 0)) ⁻¹' W
    source := O ∩ ψ ⁻¹' (D ∩ (fun x ↦ ((0 : ℝ), l x)) ⁻¹' W)
    param := fun r ↦ (c.param (e.symm (0, r 0))).2
    coord := fun v _ ↦ l (ψ v)
    isOpen_domain := hW.preimage hι.continuous
    isOpen_source := hψ.continuousOn.isOpen_inter_preimage (c.isOpen_source.preimage hj.continuous)
      (hD.inter (hW.preimage (continuous_const.prodMk l.continuous)))
    contDiffOn_param := (c.contDiffOn_param.comp (hsymm.comp hι.contDiffOn fun r hr ↦ hr)
      fun r hr ↦ hr.2.2.1).snd
    contDiffOn_coord := contDiffOn_pi.2 fun _ ↦
      l.contDiff.comp_contDiffOn (hψ.mono inter_subset_left)
    param_mem := fun r hr ↦ ?_
    coord_mem := fun v hv ↦ hv.2.2
    coord_param := fun r hr ↦ ?_
    param_coord := fun v hv ↦ ?_ }, ⟨hc, ⟨hex, hxU⟩, ?_⟩⟩
  · obtain ⟨hl, hl'⟩ := hline r hr
    obtain ⟨hS', hsrc⟩ := c.param_mem _ hr.2.2.1
    rw [← hl] at hS' hsrc
    refine ⟨hS', hsrc, ?_⟩
    change c.coord ((0 : ℝ), (c.param (e.symm (0, r 0))).2) ∈ D ∩ (fun x ↦ ((0 : ℝ), l x)) ⁻¹' W
    rw [hl, c.coord_param _ hr.2.2.1]
    exact ⟨hr.2, show ((0 : ℝ), l _) ∈ W by rw [hl']; exact hr⟩
  · funext i
    obtain ⟨hl, hl'⟩ := hline r hr
    rw [Subsingleton.elim i 0]
    change l (c.coord ((0 : ℝ), (c.param (e.symm (0, r 0))).2)) = r 0
    rw [hl, c.coord_param _ hr.2.2.1, hl']
  · obtain ⟨hvS, hvO, hvD, -⟩ := hv
    have hpar : c.param (ψ v) = ((0 : ℝ), v) := c.param_coord _ ⟨hvS, hvO⟩
    have he' : e (ψ v) = (0, l (ψ v)) := show ((c.param (ψ v)).1, l (ψ v)) = _ by rw [hpar]
    change (c.param (e.symm (0, l (ψ v)))).2 = v
    rw [← he', e.left_inv hvD.1, hpar]
  · change ((0 : ℝ), l (ψ p)) ∈ W
    have he' : e x₀ = (0, l x₀) :=
      show ((c.param x₀).1, l x₀) = _ by rw [c.param_coord _ ⟨hp, hc⟩]
    exact he' ▸ ⟨e.map_source hex, by rw [mem_preimage, e.left_inv hex]; exact ⟨hex, hxU⟩⟩

end CobordismLow
