import Canon.Virtual.SurfaceLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Generic closed curves on a surface

For Carter, Kamada and Saito (page 2) closed curves on a surface are generic if they are immersed
and their singularities are transverse double points.  `Virtual.SurfaceLink.IsRegular` speaks of
the projection of a link and tells the branches over a point apart by their heights.  The condition
is that of the page for the projected curves alone.

## Main results

* `Checks.VirtualCurves.shadow`: the projected curves, as a map of circles to the surface.
* `Checks.VirtualCurves.isRegular_iff`: the projection is regular exactly when the curves are
  generic.
-/

open Virtual Module

noncomputable section

namespace Checks.VirtualCurves

variable (P : SurfaceLink)

/-- The projection of the link to the surface, as a map defined on the disjoint union of the
circles `ℝ / 2πℤ`. -/
def shadow (q : Fin P.n × Real.Angle) : P.S :=
  Function.Periodic.lift (f := P.proj q.1)
    (fun t => congrArg Prod.fst (P.link.periodic q.1 t)) q.2

/-- On representatives the map is the projection of the parametrised link. -/
theorem shadow_coe (i : Fin P.n) (t : ℝ) : shadow P (i, t) = P.proj i t := rfl

/-- Two points of the circles with one image and one height are equal. -/
theorem coe_eq_of_height_eq {i j : Fin P.n} {s t : ℝ} (h : P.proj i s = P.proj j t)
    (h' : P.height i s = P.height j t) : (i, (s : Real.Angle)) = (j, (t : Real.Angle)) := by
  obtain ⟨rfl, k, hk⟩ := P.link.injective (Prod.ext h (Subtype.ext h'))
  rw [Prod.mk.injEq, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨rfl, k, by rw [hk, mul_comm]⟩

/-- A point of the circles has one height. -/
theorem height_eq_of_coe_eq {i j : Fin P.n} {s t : ℝ}
    (h : (i, (s : Real.Angle)) = (j, (t : Real.Angle))) : P.height i s = P.height j t := by
  obtain ⟨rfl, h'⟩ := Prod.mk.inj h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h'
  have : P.link i s = P.link i t := by
    rw [← (P.link.periodic i).int_mul k t, mul_comm, ← hk, add_sub_cancel]
  exact congrArg (fun x : P.S × unitInterval => (x.2 : ℝ)) this

/-- Two vectors of a tangent plane are independent exactly when they span the plane. -/
theorem linearIndependent_iff_span (x : P.S) (v w : TangentSpace P.model x) :
    LinearIndependent ℝ ![v, w] ↔ Submodule.span ℝ {v, w} = ⊤ := by
  have hdim : finrank ℝ (TangentSpace P.model x) = 2 := P.finrank_eq
  have : FiniteDimensional ℝ (TangentSpace P.model x) :=
    FiniteDimensional.of_finrank_pos (by omega)
  rw [← Matrix.range_cons_cons_empty v w]
  refine ⟨fun h => h.span_eq_top_of_card_eq_finrank' ?_, fun h =>
    linearIndependent_of_top_le_span_of_card_eq_finrank h.ge ?_⟩ <;> simp [hdim]

/-- **Regular projections are generic curves.**  The projection of the link is regular exactly when
the projected curves are immersed, pass every point of the surface at most twice, and at a point
that they pass twice the two tangent lines span the tangent plane. -/
theorem isRegular_iff : P.IsRegular ↔
    (∀ i t, P.tangent i t ≠ 0) ∧ (∀ x, (shadow P ⁻¹' {x}).encard ≤ 2) ∧
      ∀ (i j : Fin P.n) (s t : ℝ), (i, (s : Real.Angle)) ≠ (j, (t : Real.Angle)) →
        P.proj i s = P.proj j t →
          Submodule.span ℝ {P.tangent i s, (P.tangent j t : P.E)} = ⊤ := by
  refine and_congr_right fun _ => and_congr ⟨fun h x => ?_, fun h i j k s t u hst htu => ?_⟩
    ⟨fun h i j s t hne hst => ?_, fun h i j s t hst hne => ?_⟩
  · by_contra hx
    obtain ⟨A, hA, hA3⟩ := Set.exists_subset_encard_eq
      (show (3 : ℕ∞) ≤ (shadow P ⁻¹' {x}).encard from Order.add_one_le_of_lt (not_le.1 hx))
    obtain ⟨⟨i, s⟩, ⟨j, t⟩, ⟨k, u⟩, hij, hik, hjk, rfl⟩ := Set.encard_eq_three.1 hA3
    induction s using Real.Angle.induction_on with | _ s
    induction t using Real.Angle.induction_on with | _ t
    induction u using Real.Angle.induction_on with | _ u
    have hs : P.proj i s = x := hA (.inl rfl)
    have ht : P.proj j t = x := hA (.inr (.inl rfl))
    have hu : P.proj k u = x := hA (.inr (.inr rfl))
    rcases h i j k s t u (hs.trans ht.symm) (ht.trans hu.symm) with e | e | e
    · exact hij (coe_eq_of_height_eq P (hs.trans ht.symm) e)
    · exact hjk (coe_eq_of_height_eq P (ht.trans hu.symm) e)
    · exact hik (coe_eq_of_height_eq P (hs.trans hu.symm) e)
  · by_contra! hne
    have hsub : ({(i, (s : Real.Angle)), (j, (t : Real.Angle)), (k, (u : Real.Angle))} :
        Set (Fin P.n × Real.Angle)) ⊆ shadow P ⁻¹' {P.proj k u} := by
      rintro _ (rfl | rfl | rfl)
      exacts [hst.trans htu, htu, rfl]
    have h3 := (Set.encard_le_encard hsub).trans (h _)
    rw [Set.encard_eq_three.2 ⟨_, _, _, fun e => hne.1 (height_eq_of_coe_eq P e),
      fun e => hne.2.2 (height_eq_of_coe_eq P e),
      fun e => hne.2.1 (height_eq_of_coe_eq P e), rfl⟩] at h3
    exact absurd h3 (by decide)
  · exact (linearIndependent_iff_span P _ _ _).1
      (h i j s t hst fun e => hne (coe_eq_of_height_eq P hst e))
  · exact (linearIndependent_iff_span P _ _ _).2
      (h i j s t (fun e => hne (height_eq_of_coe_eq P e)) hst)

end Checks.VirtualCurves
