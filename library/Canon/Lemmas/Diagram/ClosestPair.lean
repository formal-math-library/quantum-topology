/-
A shortest segment between two separate parts of a plane diagram.
-/
import Canon.Lemmas.Diagram.MeetsConnected
import Canon.Lemmas.Diagram.PlaneCrossings
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Order.Compact

/-!
# A shortest segment between two parts of a diagram

If a plane diagram is not in one piece, choose a class of components chained by common points and
a shortest segment from it to the other components.  The segment meets the diagram only at its
ends, it is perpendicular to the diagram there, and so neither end is a crossing, for the two
tangent directions at a crossing are independent.

## Main results

* `Diagram.PlaneDiagram.exists_gap`: the segment.
-/

namespace Diagram

namespace PlaneDiagram

open Set

variable {k : ℕ} (D : PlaneDiagram k)

/-- At a parameter of least distance from a point the tangent is perpendicular to the segment to
that point. -/
theorem mul_deriv_add_mul_deriv_eq_zero {i : Fin k} {s : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ v, dist (D i s) y ≤ dist (D i v) y) :
    (y - D i s) 0 * deriv (D i) s 0 + (y - D i s) 1 * deriv (D i) s 1 = 0 := by
  have hd : ∀ m, HasDerivAt (fun v => D i v m) (deriv (D i) s m) s := fun m =>
    (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp_hasDerivAt s
      (((D.contDiff i).differentiable (by norm_num) s).hasDerivAt)
  have hsq : ∀ v, dist (D i v) y ^ 2 = (D i v 0 - y 0) ^ 2 + (D i v 1 - y 1) ^ 2 := fun v => by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  have hf := (((hd 0).sub_const (y 0)).fun_pow 2).fun_add (((hd 1).sub_const (y 1)).fun_pow 2)
  have hmin : IsLocalMin (fun v => (D i v 0 - y 0) ^ 2 + (D i v 1 - y 1) ^ 2) s :=
    Filter.Eventually.of_forall fun v => by
      simp only [← hsq]
      exact pow_le_pow_left₀ dist_nonneg (h v) 2
  have h0 := hmin.hasDerivAt_eq_zero hf
  simp only [PiLp.sub_apply]
  norm_num at h0
  linarith

/-- If every branch through a point is perpendicular to one vector other than `0`, then the point
is no crossing and the branch is transversal to that vector. -/
theorem notMem_crossings_and_planeDet_ne_zero {i : Fin k} {s : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0)
    (h : ∀ l v, D l v = D i s → u 0 * deriv (D l) v 0 + u 1 * deriv (D l) v 1 = 0) :
    D i s ∉ D.crossings ∧ planeDet u (deriv (D i) s) ≠ 0 := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := fun h0 => hu <| by
    ext m
    fin_cases m <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  refine ⟨?_, fun hdet => D.deriv_ne_zero i s ?_⟩
  · rintro ⟨l, m, v, w, hv, hw, hne⟩
    refine D.planeDet_deriv_ne_zero (hv.trans hw.symm) hne ?_
    have e1 := h l v hv
    have e2 := h m w hw
    refine (mul_eq_zero.1 ?_).resolve_left hu'
    unfold planeDet
    linear_combination (u 0 * deriv (D m) w 1 - u 1 * deriv (D m) w 0) * e1 +
      (u 1 * deriv (D l) v 0 - u 0 * deriv (D l) v 1) * e2
  · have e1 := h i s rfl
    unfold planeDet at hdet
    ext m
    refine (mul_eq_zero.1 ?_).resolve_left hu'
    fin_cases m
    · simp only [Fin.zero_eta, Fin.isValue]
      linear_combination u 0 * e1 - u 1 * hdet
    · simp only [Fin.mk_one, Fin.isValue]
      linear_combination u 1 * e1 + u 0 * hdet

/-- The range of a component is compact. -/
theorem isCompact_range_apply (i : Fin k) : IsCompact (range (D i)) := by
  rw [← (D.periodic i).image_Icc (by positivity : (0 : ℝ) < 2 * Real.pi) 0]
  exact isCompact_Icc.image (D.contDiff i).continuous

/-- **A shortest segment between two parts.**  A diagram that is not in one piece has a segment
between two components not chained by common points which meets the diagram only at its two
ends, neither end being a crossing, and is transversal to the diagram at both. -/
theorem exists_gap (hD : ¬ D.MeetsConnected) :
    ∃ (i j : Fin k) (s t : ℝ), ¬ Relation.ReflTransGen D.Meets i j ∧ D j t - D i s ≠ 0 ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ l v, D l v ≠ AffineMap.lineMap (D i s) (D j t) θ) ∧
      D i s ∉ D.crossings ∧ D j t ∉ D.crossings ∧
      planeDet (D j t - D i s) (deriv (D i) s) ≠ 0 ∧
      planeDet (D j t - D i s) (deriv (D j) t) ≠ 0 := by
  simp only [MeetsConnected, not_forall] at hD
  obtain ⟨i₀, j₀, h₀⟩ := hD
  let S : Set (Fin k) := {l | Relation.ReflTransGen D.Meets i₀ l}
  have hcpt : ∀ T : Set (Fin k), IsCompact (⋃ l ∈ T, range (D l)) := fun T =>
    T.toFinite.isCompact_biUnion fun l _ => D.isCompact_range_apply l
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmin⟩ :=
    ((hcpt S).prod (hcpt Sᶜ)).exists_isMinOn
      ⟨(D i₀ 0, D j₀ 0), mem_biUnion (show i₀ ∈ S from Relation.ReflTransGen.refl)
          (mem_range_self 0),
        mem_biUnion (show j₀ ∈ Sᶜ from h₀) (mem_range_self 0)⟩
      continuous_dist.continuousOn
  simp only [mem_iUnion, mem_range] at hx hy
  obtain ⟨i, hi, s, rfl⟩ := hx
  obtain ⟨j, hj, t, rfl⟩ := hy
  have hle : ∀ l v m w, l ∈ S → m ∈ Sᶜ → dist (D i s) (D j t) ≤ dist (D l v) (D m w) :=
    fun l v m w hl hm =>
      isMinOn_iff.1 hmin (D l v, D m w)
        ⟨mem_biUnion hl (mem_range_self v), mem_biUnion hm (mem_range_self w)⟩
  have hne : D i s ≠ D j t := fun he => hj (Relation.ReflTransGen.tail hi ⟨s, t, he⟩)
  have hij : ¬ Relation.ReflTransGen D.Meets i j := fun hh =>
    hj (Relation.ReflTransGen.trans hi hh)
  have hu : D j t - D i s ≠ 0 := sub_ne_zero.2 hne.symm
  obtain ⟨hs, hds⟩ := D.notMem_crossings_and_planeDet_ne_zero hu fun l v hv => by
    have hl : l ∈ S := Relation.ReflTransGen.tail hi ⟨s, v, hv.symm⟩
    rw [← hv]
    exact D.mul_deriv_add_mul_deriv_eq_zero fun w => hv ▸ hle l w j t hl hj
  obtain ⟨ht, hdt⟩ := D.notMem_crossings_and_planeDet_ne_zero hu fun l v hv => by
    have hl : l ∈ Sᶜ := fun hl => hj (Relation.ReflTransGen.tail hl ⟨v, t, hv⟩)
    have := D.mul_deriv_add_mul_deriv_eq_zero (i := l) (s := v) (y := D i s) fun w => by
      rw [hv, dist_comm, dist_comm _ (D i s)]
      exact hle i s l w hi hl
    rw [hv] at this
    simp only [PiLp.sub_apply] at this ⊢
    linarith
  refine ⟨i, j, s, t, hij, hu, fun θ hθ l v hv => ?_, hs, ht, hds, hdt⟩
  have hpos : 0 < dist (D i s) (D j t) := dist_pos.2 hne
  by_cases hl : l ∈ S
  · have h1 := hle l v j t hl hj
    rw [hv, dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (by linarith [hθ.2])] at h1
    nlinarith [hθ.1]
  · have h1 := hle i s l v hi hl
    rw [hv, dist_left_lineMap, Real.norm_eq_abs, abs_of_pos hθ.1] at h1
    nlinarith [hθ.2]

end PlaneDiagram

end Diagram
