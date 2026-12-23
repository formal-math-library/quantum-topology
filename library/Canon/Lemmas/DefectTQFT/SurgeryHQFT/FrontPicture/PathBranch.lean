/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Branches
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# The branch along a path of heights

In a diagram without annuli a continuous path parametrised by its height that runs in the ribbons
where they are not horizontal is a stretch of one ribbon, so it is a branch.

## Main definitions

* `RibbonGraphB.Diagram.Branch.Follows`: a branch along a path of heights, alone at its points.

## Main results

* `RibbonGraphB.Diagram.exists_branch_of_path`: the branch.
* `RibbonGraphB.Diagram.Branch.Follows.deriv_height_ne_zero`: nothing is horizontal on it.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- **A branch follows a path of heights** from `a` to `b`: it shows the path, reaches each of
these heights where it is not horizontal, and all that is at a point of the path is on it. -/
structure Branch.Follows (β : Branch D) (γ : ℝ → ℝ × ℝ × ℝ) (a b : ℝ) : Prop where
  bottom_eq : β.bottom = a
  top_eq : β.top = b
  strand_eq : ∀ s ∈ Icc β.start β.stop, D.strand β.ribbon s = γ (β.height s)
  crosses : ∀ z ∈ Icc a b, β.Crosses z
  unique : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc a b, D.strand r s = γ z →
    r = β.ribbon ∧ s ∈ Icc β.start β.stop

/-- Nothing is horizontal at the points of a path that a branch follows. -/
theorem Branch.Follows.deriv_height_ne_zero {β : Branch D} {γ : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (h : β.Follows γ a b) {r : Fin D.graph.ribbons} {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc a b) (hz' : (D.strand r s).2.2 = z) (e : D.strand r s = γ z) :
    (deriv (D.strand r) s).2.2 ≠ 0 := fun h0 => by
  obtain ⟨rfl, hmem⟩ := h.unique r s hs z hz e
  have := (h.crosses z hz).2 s hmem hz'
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this

/-- **A path of heights in the ribbons is followed by a branch.** -/
theorem exists_branch_of_path (hann : ∀ r, D.graph.annular r = false) {γ : ℝ → ℝ × ℝ × ℝ}
    {a b : ℝ} (hab : a < b) (hγ : ContinuousOn γ (Icc a b)) (hz : ∀ z ∈ Icc a b, (γ z).2.2 = z)
    (hmem : ∀ z ∈ Icc a b, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1,
      D.strand r s = γ z ∧ (deriv (D.strand r) s).2.2 ≠ 0) :
    ∃ β : Branch D, β.Follows γ a b := by
  set f : Fin D.graph.ribbons × Icc (0 : ℝ) 1 → ℝ × ℝ × ℝ := fun x => D.strand x.1 x.2 with hf
  have hfc : Continuous f := continuous_prod_of_discrete_left.2 fun r =>
    (D.strand_contDiff r).continuous.comp continuous_subtype_val
  have hfi : Function.Injective f := fun x y e => by
    obtain ⟨h₁, h₂ | ⟨h₂, -⟩⟩ := D.strand_injective _ _ _ _ x.2.2 y.2.2 e
    · exact Prod.ext h₁ (Subtype.ext h₂)
    · rw [hann] at h₂
      exact absurd h₂ Bool.false_ne_true
  choose r s hs hst hd using hmem
  set g : Icc a b → Fin D.graph.ribbons × Icc (0 : ℝ) 1 := fun z =>
    (r z z.2, ⟨s z z.2, hs z z.2⟩) with hg
  have hfg : f ∘ g = fun z : Icc a b => γ z := funext fun z => hst z z.2
  have hgc : Continuous g := (hfc.isClosedEmbedding hfi).isInducing.continuous_iff.2
    (hfg ▸ hγ.domRestrict)
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  set z₀ : Icc a b := ⟨a, left_mem_Icc.2 hab.le⟩
  set R := (g z₀).1
  have hR : ∀ z, (g z).1 = R := fun z => PreconnectedSpace.constant inferInstance
    (continuous_fst.comp hgc) (x := z) (y := z₀)
  set τ : ℝ → ℝ := fun z => (g (projIcc a b hab.le z)).2 with hτ
  have hτc : Continuous τ :=
    continuous_subtype_val.comp (continuous_snd.comp (hgc.comp continuous_projIcc))
  have hτz : ∀ z ∈ Icc a b, τ z ∈ Icc (0 : ℝ) 1 ∧ D.strand R (τ z) = γ z ∧
      (deriv (D.strand R) (τ z)).2.2 ≠ 0 := fun z hz' => by
    have e : τ z = s z hz' := by simp [hτ, hg, projIcc_of_mem hab.le hz']
    have e' : R = r z hz' := (hR ⟨z, hz'⟩).symm
    rw [e, e']
    exact ⟨hs z hz', hst z hz', hd z hz'⟩
  obtain ⟨u, v, huv, hJ⟩ : ∃ u v, u ≤ v ∧ τ '' Icc a b = Icc u v := by
    refine ⟨_, _, ?_, hτc.continuousOn.image_Icc hab.le⟩
    have h : τ a ∈ τ '' Icc a b := mem_image_of_mem τ (left_mem_Icc.2 hab.le)
    rw [hτc.continuousOn.image_Icc hab.le] at h
    exact h.1.trans h.2
  have hmemJ : ∀ z ∈ Icc a b, τ z ∈ Icc u v := fun z hz' => hJ ▸ mem_image_of_mem τ hz'
  have hof : ∀ t ∈ Icc u v, t ∈ Icc (0 : ℝ) 1 ∧ (D.strand R t).2.2 ∈ Icc a b ∧
      D.strand R t = γ (D.strand R t).2.2 ∧ (deriv (D.strand R) t).2.2 ≠ 0 := fun t ht => by
    rw [← hJ] at ht
    obtain ⟨z, hz', rfl⟩ := ht
    obtain ⟨h₀, h₁, h₂⟩ := hτz z hz'
    rw [h₁, hz z hz']
    exact ⟨h₀, hz', rfl, h₂⟩
  have huv' : u < v := lt_of_le_of_ne huv fun e => hab.ne (by
    have h₀ := hmemJ a (left_mem_Icc.2 hab.le)
    have h₁ := hmemJ b (right_mem_Icc.2 hab.le)
    rw [e, Icc_self, mem_singleton_iff] at h₀ h₁
    rw [← hz a (left_mem_Icc.2 hab.le), ← hz b (right_mem_Icc.2 hab.le),
      ← (hτz a (left_mem_Icc.2 hab.le)).2.1, ← (hτz b (right_mem_Icc.2 hab.le)).2.1, h₀, h₁])
  -- the sign of the velocity is constant
  set w : ℝ → ℝ := fun t => (deriv (D.strand R) t).2.2
  have hwc : ContinuousOn w (Icc u v) := (continuous_snd.comp (continuous_snd.comp
    ((D.strand_contDiff R).continuous_deriv (by simp)))).continuousOn
  have hsign : ∀ t ∈ Icc u v, 0 < outward (decide (0 < w u)) * w t := fun t ht => by
    have hne : ∀ x ∈ Icc u v, w x ≠ 0 := fun x hx => (hof x hx).2.2.2
    have hu := left_mem_Icc.2 huv
    by_cases hpos : 0 < w u
    · rw [decide_eq_true hpos, outward, if_pos rfl, one_mul]
      refine (hne t ht).lt_or_gt.resolve_left fun hlt => ?_
      obtain ⟨x, hx, e⟩ := isPreconnected_Icc.intermediate_value ht hu hwc ⟨hlt.le, hpos.le⟩
      exact hne x hx e
    · rw [decide_eq_false hpos, outward, if_neg Bool.false_ne_true, neg_one_mul, neg_pos]
      refine (hne t ht).lt_or_gt.resolve_right fun hgt => ?_
      obtain ⟨x, hx, e⟩ := isPreconnected_Icc.intermediate_value hu ht hwc
        ⟨not_lt.1 hpos, hgt.le⟩
      exact hne x hx e
  let β : Branch D :=
    { ribbon := R
      start := u
      stop := v
      start_lt_stop := huv'
      subset := fun t ht => (hof t ht).1
      up := decide (0 < w u)
      height_deriv := fun t ht => hsign t (Ioo_subset_Icc_self ht) }
  have hh : ∀ z ∈ Icc a b, τ z ∈ Icc β.start β.stop ∧ β.height (τ z) = z := fun z hz' =>
    ⟨hmemJ z hz', by rw [Branch.height, (hτz z hz').2.1, hz z hz']⟩
  have hrange : β.bottom ∈ Icc a b ∧ β.top ∈ Icc a b := by
    have hu' : β.height u ∈ Icc a b := (hof u (left_mem_Icc.2 huv)).2.1
    have hv' : β.height v ∈ Icc a b := (hof v (right_mem_Icc.2 huv)).2.1
    simp only [Branch.bottom, Branch.top]
    constructor <;> split <;> assumption
  have hext : ∀ z ∈ Icc a b, z ∈ Icc β.bottom β.top := fun z hz' => by
    obtain ⟨h₀, h₁⟩ := hh z hz'
    exact h₁ ▸ β.height_mem h₀
  refine ⟨β, ⟨le_antisymm (hext a (left_mem_Icc.2 hab.le)).1 hrange.1.1,
    le_antisymm hrange.2.2 (hext b (right_mem_Icc.2 hab.le)).2, fun t ht => (hof t ht).2.2.1,
    fun z hz' => ⟨⟨τ z, hh z hz'⟩, fun t ht _ => hsign t ht⟩, fun q t ht z hz' e => ?_⟩⟩
  obtain ⟨rfl, rfl | ⟨h₂, -⟩⟩ := D.strand_injective q R t (τ z) ht (hτz z hz').1
    (e.trans (hτz z hz').2.1.symm)
  · exact ⟨rfl, hmemJ z hz'⟩
  · rw [hann] at h₂
    exact absurd h₂ Bool.false_ne_true

end RibbonGraphB.Diagram

end
