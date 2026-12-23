/-
Stacking arcs and links in the two halves of the unit interval.
-/
import Canon.Lemmas.Skein.RogerYang.Stack.Isotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Stacking in the two halves of an interval

Roger and Yang stack a generalized framed link `α` of `Σ × [0, 1]` over another one, `β`, by
rescaling `α` to `Σ × [1/2, 1]` and `β` to `Σ × [0, 1/2]`. The links of the library have arbitrary
real heights.

* `Checks.ArcStacking.stack_isotopicB`: every way to push one link above another gives the stack of
  the library up to isotopy.
* `Checks.ArcStacking.exists_isotopicB_rescale`: when the heights are identified with the interval
  `(0, 1)`, by any increasing diffeomorphism, the stack of the library is the stack of the source.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RogerYang Skein.TangleStack

namespace Checks.ArcStacking

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- Every way to push one link above another gives the stack up to isotopy: the two changes of
heights have positive derivative, and the values of the first are greater than those of the
second. -/
theorem stack_isotopicB (L₁ L₂ U : Link V) {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁)
    (hd₁ : ∀ t, 0 < deriv g₁ t) (hg₂ : ContDiff ℝ ∞ g₂) (hd₂ : ∀ t, 0 < deriv g₂ t)
    (h : ∀ s t, g₂ s < g₁ t) (hU : U.1 = Prod.map id g₁ '' L₁.1 ∪ Prod.map id g₂ '' L₂.1) :
    (L₁.stack L₂).IsotopicB U := by
  obtain ⟨n₁, m₁, c₁, a₁, ht₁, e₁⟩ := L₁.2
  obtain ⟨n₂, m₂, c₂, a₂, ht₂, e₂⟩ := L₂.2
  have hs (u s t : ℝ) : Height.mix Height.up g₁ u s ≠ Height.mix Height.down g₂ u t := by
    have h₁ := Height.lt_mix (Height.up_pos s) (h (t + 1) s) u
    have h₂ := Height.mix_lt (Height.down_neg t)
      (strictMono_of_deriv_pos hd₂ (lt_add_one t)) u
    exact (h₂.trans h₁).ne'
  obtain ⟨hs, ht⟩ := linkParam_layers_deformation ht₁.isSmoothBandDeformation_const
    (fun _ _ ↦ ht₁) ht₂.isSmoothBandDeformation_const (fun _ _ ↦ ht₂)
    (Height.contDiff_mix Height.contDiff_up hg₁)
    (Height.deriv_mix_pos Height.differentiable_up (hg₁.differentiable (by simp))
      Height.deriv_up_pos hd₁)
    (Height.contDiff_mix Height.contDiff_down hg₂)
    (Height.deriv_mix_pos Height.differentiable_down (hg₂.differentiable (by simp))
      Height.deriv_down_pos hd₂) fun u _ p _ q _ ↦ hs u p.2 q.2
  refine ⟨n₁ + n₂, m₁ + m₂, _, _, hs, ht, ?_, ?_⟩
  · simp only [Link.stack, e₁, e₂, bandSystemSet_append, bandSystemSet_comp,
      show Height.mix Height.up g₁ 0 = Height.up from funext (Height.mix_zero _ _),
      show Height.mix Height.down g₂ 0 = Height.down from funext (Height.mix_zero _ _)]
  · simp only [hU, e₁, e₂, bandSystemSet_append, bandSystemSet_comp,
      show Height.mix Height.up g₁ 1 = g₁ from funext (Height.mix_one _ _),
      show Height.mix Height.down g₂ 1 = g₂ from funext (Height.mix_one _ _)]

/-- An increasing diffeomorphism `φ` of the line onto `(0, 1)` and a map of `(0, 1)` into itself
with positive derivative make a change of heights. -/
theorem exists_conj {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (hr : range φ = Ioo 0 1) {r : ℝ → ℝ} (hr' : ContDiff ℝ ∞ r) (hdr : ∀ t, 0 < deriv r t)
    (hm : MapsTo r (Ioo 0 1) (Ioo 0 1)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ ∀ t, φ (g t) = r (φ t) := by
  have ho : Topology.IsOpenEmbedding φ :=
    ⟨(strictMono_of_deriv_pos hd).isEmbedding_of_ordConnected (by rw [hr]; exact ordConnected_Ioo),
      hr ▸ isOpen_Ioo⟩
  let e := ho.toOpenPartialHomeomorph φ
  have he (t : ℝ) : r (φ t) ∈ e.target := by
    simpa [e, hr] using hm (hr ▸ mem_range_self t : φ t ∈ Ioo 0 1)
  have hφ' (t : ℝ) : HasDerivAt e (deriv φ t) t := (hφ.differentiable (by simp) t).hasDerivAt
  have hd' (t : ℝ) : HasDerivAt (fun t ↦ e.symm (r (φ t)))
      ((deriv φ (e.symm (r (φ t))))⁻¹ * (deriv r (φ t) * deriv φ t)) t :=
    (e.hasDerivAt_symm (he t) (hd _).ne' (hφ' _)).comp t
      ((hr'.differentiable (by simp) _).hasDerivAt.comp t (hφ' t))
  refine ⟨fun t ↦ e.symm (r (φ t)), contDiff_iff_contDiffAt.2 fun t ↦ ?_, fun t ↦ ?_,
    fun t ↦ e.right_inv (he t)⟩
  · exact (e.contDiffAt_symm_deriv (hd _).ne' (he t) (hφ' _) hφ.contDiffAt).comp t
      (hr'.comp hφ).contDiffAt
  · rw [(hd' t).deriv]
    exact mul_pos (inv_pos.2 (hd _)) (mul_pos (hdr _) (hd t))

/-- The stack of the library is the stack of the source when the heights are identified with the
interval `(0, 1)` by an increasing diffeomorphism: it is isotopic to the union of the first link,
rescaled to the heights between `1/2` and `1`, and the second one, rescaled to the heights between
`0` and `1/2`. -/
theorem exists_isotopicB_rescale (L₁ L₂ : Link V) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, 0 < deriv φ t) (hr : range φ = Ioo 0 1) :
    ∃ U : Link V, Prod.map id φ '' U.1 =
        Prod.map id (fun t ↦ (1 + t) / 2) '' (Prod.map id φ '' L₁.1) ∪
          Prod.map id (fun t ↦ t / 2) '' (Prod.map id φ '' L₂.1) ∧
      (L₁.stack L₂).IsotopicB U := by
  have hφ' (t : ℝ) : φ t ∈ Ioo 0 1 := hr ▸ mem_range_self t
  obtain ⟨g₁, hg₁, hd₁, h₁⟩ := exists_conj hφ hd hr (r := fun t ↦ (1 + t) / 2) (by fun_prop)
    (fun t ↦ by simp) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨g₂, hg₂, hd₂, h₂⟩ := exists_conj hφ hd hr (r := fun t ↦ t / 2) (by fun_prop)
    (fun t ↦ by simp) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h (s t : ℝ) : g₂ s < g₁ t := by
    rw [← (strictMono_of_deriv_pos hd).lt_iff_lt, h₁, h₂]
    linarith [(hφ' s).2, (hφ' t).1]
  obtain ⟨n₁, m₁, c₁, a₁, ht₁, e₁⟩ := L₁.2
  obtain ⟨n₂, m₂, c₂, a₂, ht₂, e₂⟩ := L₂.2
  let U : Link V := ⟨Prod.map id g₁ '' L₁.1 ∪ Prod.map id g₂ '' L₂.1, _, _, _, _,
    (ht₁.prodMap_id hg₁ hd₁).append (ht₂.prodMap_id hg₂ hd₂) (by
      rw [bandSystemSet_comp, bandSystemSet_comp, disjoint_left]
      rintro _ ⟨p, _, rfl⟩ ⟨q, _, he⟩
      exact (h q.2 p.2).ne (congrArg Prod.snd he)),
    by rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp, ← e₁, ← e₂]⟩
  refine ⟨U, ?_, stack_isotopicB L₁ L₂ U hg₁ hd₁ hg₂ hd₂ h rfl⟩
  simp only [U, image_union, image_image, id_eq, Prod.map, h₁, h₂]

end Checks.ArcStacking
