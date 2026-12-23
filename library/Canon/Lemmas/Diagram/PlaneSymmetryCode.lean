/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.Iso

/-!
# The code of a symmetric plane diagram

A symmetry of a plane diagram is a linear automorphism `R` of the plane that keeps the positive
pairs of vectors, together with a permutation `π` of the components and increasing changes of
parameter `φ i` such that `R` carries the curve `i` to the curve `π i` reparametrized by `φ i`,
keeping the overcrossings.  It induces a relabelling of the code of the diagram.

## Main results

* `Diagram.PlaneDiagram.sameParam_apply_iff`: the changes of parameter keep the parameter points.
* `Diagram.PlaneDiagram.map_mem_crossings_iff`: the symmetry keeps the crossings.
* `Diagram.PD.IsMarking.map`: the symmetry carries a marking to a marking.
* `Diagram.PD.IsMarking.exists_relabelling_map`: the symmetry induces a relabelling of the code
  that lies over it.
-/

open scoped ContDiff

namespace Diagram

variable {k : ℕ} {R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {π : Equiv.Perm (Fin k)} {φ : Fin k → ℝ → ℝ} {D : PlaneDiagram k}

namespace PlaneDiagram

/-- Increasing changes of parameter that shift with the period keep the parameter points. -/
theorem sameParam_apply_iff (π : Equiv.Perm (Fin k)) (hmono : ∀ i, StrictMono (φ i))
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) {i j : Fin k} {s t : ℝ} :
    SameParam (π i) (π j) (φ i s) (φ j t) ↔ SameParam i j s t := by
  have hz : ∀ i (m : ℤ) t, φ i (t + m * (2 * Real.pi)) = φ i t + m * (2 * Real.pi) := by
    intro i m
    induction m using Int.induction_on with
    | zero => intro t; simp
    | succ a ih =>
      intro t
      push_cast at ih ⊢
      rw [add_mul, one_mul, ← add_assoc, hper, ih, add_assoc]
    | pred a ih =>
      intro t
      have h := hper i (t + ((-a : ℤ) - 1 : ℤ) * (2 * Real.pi))
      push_cast at ih h ⊢
      rw [show t + (-(a : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = t + -(a : ℝ) * (2 * Real.pi) by
        ring, ih] at h
      linarith
  constructor
  · rintro ⟨hij, m, hm⟩
    obtain rfl := π.injective hij
    refine ⟨rfl, m, ?_⟩
    have h := hz i m t
    rw [← sub_eq_iff_eq_add'.1 hm] at h
    linarith [(hmono i).injective h]
  · rintro ⟨rfl, m, hm⟩
    refine ⟨rfl, m, ?_⟩
    rw [sub_eq_iff_eq_add'.1 hm, hz]
    ring

/-- The inverse of a change of parameter reaches every parameter. -/
theorem surjective_of_periodic_shift {f : ℝ → ℝ} (hc : Continuous f)
    (hper : ∀ t, f (t + 2 * Real.pi) = f t + 2 * Real.pi) : Function.Surjective f := by
  have h0 : ∀ m : ℕ, f (m * (2 * Real.pi)) = f 0 + m * (2 * Real.pi) ∧
      f (-(m * (2 * Real.pi))) = f 0 - m * (2 * Real.pi) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hper (-((m + 1 : ℕ) * (2 * Real.pi)))
      push_cast at h ⊢
      rw [show -(((m : ℝ) + 1) * (2 * Real.pi)) + 2 * Real.pi = -((m : ℝ) * (2 * Real.pi)) by
        ring, ih.2] at h
      refine ⟨?_, by linarith⟩
      rw [add_mul, one_mul, hper, ih.1]
      ring
  intro y
  obtain ⟨m, hm⟩ := exists_nat_gt (|y - f 0| / (2 * Real.pi))
  rw [div_lt_iff₀ (by positivity)] at hm
  have hn : (0 : ℝ) ≤ m * (2 * Real.pi) := by positivity
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (neg_le_self hn) hc.continuousOn
    (show y ∈ Set.Icc (f (-(m * (2 * Real.pi)))) (f (m * (2 * Real.pi))) by
      rw [(h0 m).1, (h0 m).2]
      exact ⟨by linarith [neg_abs_le (y - f 0)], by linarith [le_abs_self (y - f 0)]⟩)
  exact ⟨t, ht⟩

/-- A symmetry carries crossings to crossings, and nothing else to crossings. -/
theorem map_mem_crossings_iff (hD : ∀ i t, R (D i t) = D (π i) (φ i t))
    (hφ : ∀ i, Continuous (φ i)) (hmono : ∀ i, StrictMono (φ i))
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (x : EuclideanSpace ℝ (Fin 2)) : R x ∈ D.crossings ↔ x ∈ D.crossings := by
  constructor
  · rintro ⟨i, j, s, t, hi, hj, hne⟩
    obtain ⟨i, rfl⟩ := π.surjective i
    obtain ⟨j, rfl⟩ := π.surjective j
    obtain ⟨s, rfl⟩ := surjective_of_periodic_shift (hφ i) (hper i) s
    obtain ⟨t, rfl⟩ := surjective_of_periodic_shift (hφ j) (hper j) t
    rw [← hD] at hi hj
    exact ⟨i, j, s, t, R.injective hi, R.injective hj,
      mt (sameParam_apply_iff π hmono hper).2 hne⟩
  · rintro ⟨i, j, s, t, rfl, hj, hne⟩
    exact ⟨π i, π j, φ i s, φ j t, (hD i s).symm, by rw [← hD, hj],
      mt (sameParam_apply_iff π hmono hper).1 hne⟩

/-- The velocity of the image curve. -/
theorem map_deriv (hD : ∀ i t, R (D i t) = D (π i) (φ i t))
    (hφ : ∀ i, Differentiable ℝ (φ i)) (i : Fin k) (t : ℝ) :
    R (deriv (D i) t) = deriv (φ i) t • deriv (D (π i)) (φ i t) := by
  have h1 : HasDerivAt (fun x => R (D i x)) (R (deriv (D i) t)) t :=
    (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt t
      (((D.contDiff i).differentiable (by simp)) t).hasDerivAt
  have h2 : HasDerivAt (fun x => D (π i) (φ i x))
      (deriv (φ i) t • deriv (D (π i)) (φ i t)) t :=
    (((D.contDiff (π i)).differentiable (by simp)) _).hasDerivAt.scomp t (hφ i t).hasDerivAt
  rw [funext (hD i)] at h1
  exact h1.unique h2

end PlaneDiagram

namespace PD

open PlaneDiagram

variable {P : PD} {o : P.Orientation} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}

/-- A symmetry of a plane diagram carries a marking to a marking. -/
theorem IsMarking.map (h : P.IsMarking o D comp par) (hD : ∀ i t, R (D i t) = D (π i) (φ i t))
    (hR : ∀ u v, 0 < planeDet (R u) (R v) ↔ 0 < planeDet u v)
    (hover : ∀ i t, D.IsOver (π i) (φ i t) ↔ D.IsOver i t)
    (hφ : ∀ i, Differentiable ℝ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    P.IsMarking o D (fun d => π (comp d)) (fun d => φ (comp d) (par d)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hmono : ∀ i, StrictMono (φ i) := fun i => strictMono_of_deriv_pos (hpos i)
  have hcont : ∀ i, Continuous (φ i) := fun i => (hφ i).continuous
  have hx := map_mem_crossings_iff hD hcont hmono hper
  refine ⟨fun d => ?_, fun c => ?_, fun c => ?_, fun c => ?_, ?_, fun d hd => ?_, h7⟩ <;>
    simp only
  · rw [(h1 d).1, (h1 d).2]
    exact ⟨rfl, rfl⟩
  · refine ⟨?_, mt (sameParam_apply_iff π hmono hper).1 (h2 c).2⟩
    rw [← hD, ← hD, (h2 c).1]
  · rw [h3, hover]
  · rw [h4, ← hR, map_deriv hD hφ, map_deriv hD hφ, planeDet_smul_smul,
      mul_pos_iff_of_pos_left (mul_pos (hpos _ _) (hpos _ _))]
  · have he : (fun c => D (π (comp (c, 0))) (φ (comp (c, 0)) (par (c, 0)))) =
        fun c => R (D (comp (c, 0)) (par (c, 0))) := funext fun c => (hD _ _).symm
    rw [he]
    refine ⟨fun c _ => (hx _).2 (h5.mapsTo (Set.mem_univ c)),
      fun c _ c' _ e => h5.injOn (Set.mem_univ c) (Set.mem_univ c') (R.injective e), fun x hx' => ?_⟩
    obtain ⟨y, rfl⟩ := R.surjective x
    obtain ⟨c, -, hc⟩ := h5.surjOn ((hx y).1 hx')
    exact ⟨c, Set.mem_univ c, congrArg R hc⟩
  · obtain ⟨δ, hδ, hs, hfree⟩ := h6 d hd
    refine ⟨φ (comp d) (par d + δ) - φ (comp d) (par d),
      sub_pos.2 (hmono _ (by linarith)), ?_, fun θ hθ => ?_⟩
    · rw [add_sub_cancel]
      exact (sameParam_apply_iff π hmono hper).2 hs
    · obtain ⟨x, hx', hxe⟩ : φ (comp d) (par d) + θ ∈
          φ (comp d) '' Set.Ioo (par d) (par d + δ) :=
        intermediate_value_Ioo (by linarith) (hcont _).continuousOn
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [← hxe, ← hD, hx, show x = par d + (x - par d) by ring]
      exact hfree _ ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

/-- **A symmetry of a plane diagram relabels its code.**  The relabelling keeps the directions
and lies over the inverse of the symmetry: the point of `c` is the image of the point of `e c`. -/
theorem IsMarking.exists_relabelling_map (h : P.IsMarking o D comp par)
    (hD : ∀ i t, R (D i t) = D (π i) (φ i t))
    (hR : ∀ u v, 0 < planeDet (R u) (R v) ↔ 0 < planeDet u v)
    (hover : ∀ i t, D.IsOver (π i) (φ i t) ↔ D.IsOver i t)
    (hφ : ∀ i, Differentiable ℝ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    ∃ (e : Equiv.Perm P.Crossing) (r : P.Crossing → ZMod 4), P.IsIsoVia P e r ∧
      (∀ c i, o.out (e c, i + r c) = o.out (c, i)) ∧
      ∀ c, R (D (comp (e c, 0)) (par (e c, 0))) = D (comp (c, 0)) (par (c, 0)) := by
  obtain ⟨hl, e, r, he, hov, ho, hpt⟩ := exists_relabelling_of_marking_point (P' := P)
    (o' := o) (comp' := fun d => π (comp d)) (par' := fun d => φ (comp d) (par d)) h
    (h.map hD hR hover hφ hpos hper)
  exact ⟨e, r, ⟨hl, he, hov⟩, ho, fun c => (hD _ _).trans (hpt c)⟩

end PD

end Diagram
