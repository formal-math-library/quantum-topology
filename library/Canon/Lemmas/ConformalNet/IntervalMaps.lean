import Canon.ConformalNet.Axioms
import Canon.Lemmas.ConformalNet.IntervalRange
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maps of intervals

Affine identifications of intervals, inclusions, and the straight homotopy from the identity to
an orientation preserving self-embedding.

## Main results

* `ConformalNet.Interval.affine`: the increasing affine bijection between two intervals.
* `ConformalNet.Interval.Emb.exists_homotopy`: the straight homotopy, continuous in the smooth
  topology.
-/

open Filter Topology Set
open scoped ContDiff

noncomputable section

namespace ConformalNet

namespace Interval

variable (I J K : Interval)

/-- The increasing affine bijection from `I` to `J`. -/
def affine : Emb I J :=
  ⟨fun x => ⟨J.lo + (J.hi - J.lo) / (I.hi - I.lo) * ((x : ℝ) - I.lo), by
    have hI := sub_pos.2 I.lt
    have hJ := sub_pos.2 J.lt
    have h0 : 0 ≤ ((x : ℝ) - I.lo) / (I.hi - I.lo) := div_nonneg (sub_nonneg.2 x.2.1) hI.le
    have h1 : ((x : ℝ) - I.lo) / (I.hi - I.lo) ≤ 1 := (div_le_one hI).2 (by linarith [x.2.2])
    constructor
    · rw [div_mul_eq_mul_div, mul_div_assoc]
      nlinarith
    · rw [div_mul_eq_mul_div, mul_div_assoc]
      nlinarith⟩,
    fun t => J.lo + (J.hi - J.lo) / (I.hi - I.lo) * (t - I.lo), by fun_prop,
    fun x => ⟨rfl, by
      have hI := sub_pos.2 I.lt
      have hJ := sub_pos.2 J.lt
      have h : HasDerivAt (fun t : ℝ => J.lo + (J.hi - J.lo) / (I.hi - I.lo) * (t - I.lo))
          ((J.hi - J.lo) / (I.hi - I.lo)) (x : ℝ) := by
        simpa using
          (((hasDerivAt_id (x : ℝ)).sub_const I.lo).const_mul _).const_add J.lo
      rw [h.deriv]
      positivity⟩⟩

/-- The value of the affine bijection. -/
theorem coe_affine_apply (x : I.carrier) :
    (affine I J x : ℝ) = J.lo + (J.hi - J.lo) / (I.hi - I.lo) * ((x : ℝ) - I.lo) :=
  rfl

/-- The affine bijection preserves the orientation. -/
theorem isPreserving_affine : (affine I J).IsPreserving := fun x y hxy => by
  refine Subtype.mk_lt_mk.2 ?_
  have h : 0 < (J.hi - J.lo) / (I.hi - I.lo) := div_pos (sub_pos.2 J.lt) (sub_pos.2 I.lt)
  have hxy' : (x : ℝ) < y := hxy
  nlinarith

/-- The affine bijections compose. -/
theorem affine_comp_affine : (affine J K).comp (affine I J) = affine I K := by
  refine Emb.ext (funext fun x => Subtype.ext ?_)
  show (affine J K (affine I J x) : ℝ) = affine I K x
  rw [coe_affine_apply, coe_affine_apply, coe_affine_apply]
  have hI := (sub_pos.2 I.lt).ne'
  have hJ := (sub_pos.2 J.lt).ne'
  field_simp
  ring

/-- The affine bijection of an interval with itself is the identity. -/
theorem affine_self : affine I I = Emb.id I := by
  refine Emb.ext (funext fun x => Subtype.ext ?_)
  show (affine I I x : ℝ) = x
  rw [coe_affine_apply, div_self (sub_pos.2 I.lt).ne']
  ring

/-- An affine bijection undoes the opposite one. -/
theorem affine_comp_affine_self : (affine J I).comp (affine I J) = Emb.id I := by
  rw [affine_comp_affine, affine_self]

namespace Emb

variable {I J K}

/-- Composition of embeddings is associative. -/
theorem comp_assoc {L : Interval} (h : Emb K L) (g : Emb J K) (f : Emb I J) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  Emb.ext rfl

/-- The identity is a right unit. -/
theorem comp_id (f : Emb I J) : f.comp (Emb.id I) = f := Emb.ext rfl

/-- The identity is a left unit. -/
theorem id_comp (f : Emb I J) : (Emb.id J).comp f = f := Emb.ext rfl

/-- The inclusion of a subinterval preserves the orientation. -/
theorem isPreserving_incl (h₁ : J.lo ≤ I.lo) (h₂ : I.hi ≤ J.hi) :
    (incl (I := I) (J := J) h₁ h₂).IsPreserving :=
  fun _ _ h => h

/-- The image of an inclusion. -/
theorem range_incl (h₁ : J.lo ≤ I.lo) (h₂ : I.hi ≤ J.hi) :
    (incl (I := I) (J := J) h₁ h₂).range = Icc I.lo I.hi :=
  Subtype.range_coe

/-- An embedding lands in every subinterval that contains its image. -/
def corestrict (f : Emb I J) (L : Interval) (hf : f.range ⊆ L.carrier) : Emb I L :=
  ⟨fun x => ⟨f x, hf ⟨x, rfl⟩⟩, f.exists_extension⟩

/-- The image of a corestriction. -/
theorem range_corestrict (f : Emb I J) (L : Interval) (hf : f.range ⊆ L.carrier) :
    (f.corestrict L hf).range = f.range :=
  rfl

/-- A corestriction followed by the inclusion is the embedding. -/
theorem incl_comp_corestrict (f : Emb I J) (L : Interval) (hf : f.range ⊆ L.carrier)
    (h₁ : J.lo ≤ L.lo) (h₂ : L.hi ≤ J.hi) : (incl h₁ h₂).comp (f.corestrict L hf) = f :=
  Emb.ext rfl

/-- The reflection across the left end reverses the orientation. -/
theorem not_isPreserving_reflectLo (J : Interval) : ¬ J.reflectLo.IsPreserving := fun h => by
  have h2 : 2 * J.lo - J.lo < 2 * J.lo - J.hi := h (lo_lt_hi J)
  linarith [J.lt]

/-- An extension of an increasing embedding has positive derivative on the interval. -/
theorem deriv_pos (f : Emb I J) (hf : f.IsPreserving) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFf : ∀ x : I.carrier, F x = f x ∧ deriv F x ≠ 0) (x : I.carrier) : 0 < deriv F x := by
  by_contra hx
  have hlt : deriv F x < 0 := lt_of_le_of_ne (not_lt.1 hx) (hFf x).2
  have hd : ContinuousOn (deriv F) (Icc I.lo I.hi) :=
    (hF.continuous_deriv (by simp)).continuousOn
  have hall : ∀ s ∈ interior (Icc I.lo I.hi), deriv F s < 0 := fun s hs => by
    rcases lt_or_gt_of_ne (hFf ⟨s, interior_subset hs⟩).2 with h | h
    · exact h
    · obtain ⟨c, hc, h0⟩ := isPreconnected_Icc.intermediate_value x.2 (interior_subset hs) hd
        ⟨hlt.le, h.le⟩
      exact absurd h0 (hFf ⟨c, hc⟩).2
  have h2 := strictAntiOn_of_deriv_neg (convex_Icc _ _) hF.continuous.continuousOn hall
    I.lo_mem I.hi_mem I.lt
  rw [(hFf ⟨_, I.lo_mem⟩).1, (hFf ⟨_, I.hi_mem⟩).1] at h2
  exact lt_asymm h2 (Subtype.coe_lt_coe.2 (hf (lo_lt_hi I)))

/-- **The straight homotopy** from the identity to an orientation preserving self-embedding is a
path of embeddings, continuous in the smooth topology. -/
theorem exists_homotopy (f : Emb I I) (hf : f.IsPreserving) :
    ∃ γ : Icc (0 : ℝ) 1 → Emb I I, γ ⟨0, by norm_num⟩ = Emb.id I ∧ γ ⟨1, by norm_num⟩ = f ∧
      ∀ (s : ℕ → Icc (0 : ℝ) 1) (t : Icc (0 : ℝ) 1), Tendsto s atTop (𝓝 t) →
        TendstoSmooth (fun n => γ (s n)) (γ t) := by
  obtain ⟨F, hF, hFf⟩ := f.exists_extension
  let G : ℝ → ℝ → ℝ := fun t u => u + t * (F u - u)
  have hG : ∀ t, ContDiff ℝ ∞ (G t) := fun t => by fun_prop
  have hmem : ∀ (t : Icc (0 : ℝ) 1) (x : I.carrier), G t x ∈ I.carrier := by
    intro t x
    have h1 := (f x).2
    have ht := t.2
    simp only [G, (hFf x).1]
    constructor
    · nlinarith [h1.1, x.2.1, ht.1, ht.2]
    · nlinarith [h1.2, x.2.2, ht.1, ht.2]
  have hderiv : ∀ (t : Icc (0 : ℝ) 1) (x : I.carrier), deriv (G t) x ≠ 0 := by
    intro t x
    have hd := ((hF.differentiable (by simp)) (x : ℝ)).hasDerivAt
    have h : HasDerivAt (G t) (1 + (t : ℝ) * (deriv F x - 1)) (x : ℝ) :=
      (hasDerivAt_id' (x : ℝ)).fun_add ((hd.fun_sub (hasDerivAt_id' (x : ℝ))).const_mul (t : ℝ))
    rw [h.deriv]
    have hp := f.deriv_pos hf hF hFf x
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · rw [← h0]; norm_num
    · have := mul_pos h0 hp
      nlinarith [t.2.2]
  refine ⟨fun t => ⟨fun x => ⟨G t x, hmem t x⟩, G t, hG t, fun x => ⟨rfl, hderiv t x⟩⟩,
    Emb.ext (funext fun x => Subtype.ext (by show G 0 x = x; simp [G])),
    Emb.ext (funext fun x => Subtype.ext (by show G 1 x = f x; simp [G, (hFf x).1])), ?_⟩
  intro s t hst
  refine ⟨fun n => G (s n), G t, fun n => hG _, hG _, fun n x => rfl, fun x => rfl, fun k => ?_⟩
  have hFi : ContDiff ℝ ∞ (fun u => F u - u) := hF.sub contDiff_id
  have hiter : ∀ (r : ℝ) (u : ℝ), iteratedDeriv k (G r) u =
      iteratedDeriv k (fun v : ℝ => v) u + r * iteratedDeriv k (fun v => F v - v) u := by
    intro r u
    have h1 : ContDiffAt ℝ k (fun v : ℝ => v) u := contDiff_id.contDiffAt
    have h2 : ContDiffAt ℝ k (fun v => r * (F v - v)) u :=
      ((contDiff_const.mul hFi).of_le (mod_cast le_top)).contDiffAt
    rw [show G r = fun v => v + r * (F v - v) from rfl, iteratedDeriv_fun_add h1 h2,
      iteratedDeriv_const_mul_field]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc I.lo I.hi)
    (f := iteratedDeriv k fun v => F v - v)
    (hFi.continuous_iteratedDeriv k (mod_cast le_top)).continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hst' : Tendsto (fun n => ((s n : ℝ))) atTop (𝓝 (t : ℝ)) :=
    (continuous_subtype_val.tendsto _).comp hst
  filter_upwards [Metric.tendsto_nhds.1 hst' (ε / (|C| + 1)) (by positivity)] with n hn u hu
  rw [hiter, hiter, Real.dist_eq, add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_sub_comm]
  rw [Real.dist_eq] at hn
  calc |(s n : ℝ) - t| * |iteratedDeriv k (fun v => F v - v) u|
      ≤ |(s n : ℝ) - t| * (|C| + 1) :=
        mul_le_mul_of_nonneg_left (((hC u hu).trans (le_abs_self C)).trans (by linarith))
          (abs_nonneg _)
    _ < ε / (|C| + 1) * (|C| + 1) := mul_lt_mul_of_pos_right hn (by positivity)
    _ = ε := by field_simp

end Emb

end Interval

end ConformalNet
