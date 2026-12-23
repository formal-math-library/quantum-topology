/-
Integral Jones slopes depend on the complement of the knot only.
-/
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.TubeFlipOrientation
import Canon.Lemmas.FurtherProofs.Slope.Proofs.Reduction
import Canon.FurtherTheorems.GraphKnot.Proofs.IntegralSlopes
import Canon.Slope.Cable.Proofs
import Canon.StandardForms.KnotEncodings.Proofs.Encodings

/-!
# Knots with integral Jones slopes and their complements

The property `FurtherTheorems.HasIntegralJonesSlopes` passes to isotopic knots, to the reversed knot
and to the mirror image, so by the knot complement theorem it passes to every knot whose
complement is homeomorphic to that of the given knot.

## Main results

* `FurtherTheorems.isBoundarySlope_reverse`: the boundary slopes of the reversed knot.
* `FurtherTheorems.HasIntegralJonesSlopes.of_homeomorph_compl`.
-/

open scoped Manifold
open Filter Set

namespace FurtherTheorems

open Diagram LinkPoly

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The reversed tube carries a round set of discs to the same set. -/
theorem rev_image (T : Knot.Tube K) (i : Fin 1) {A : Set ℂ}
    (hA : ∀ w ∈ A, (starRingEnd ℂ) w ∈ A) :
    T.rev i '' (univ ×ˢ A) = T i '' (univ ×ˢ A) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(-t, _), ⟨mem_univ _, hA w hw⟩, rfl⟩
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(-t, _), ⟨mem_univ _, hA w hw⟩, by simp⟩

/-- The reversed tube has the same exterior. -/
theorem exterior_rev (T : Knot.Tube K) : T.rev.exterior = T.exterior :=
  congrArg compl (iUnion_congr fun i => rev_image T i fun w => by simp)

/-- The reversed tube has the same boundary torus. -/
theorem boundaryTorus_rev (T : Knot.Tube K) (i : Fin 1) :
    T.rev.boundaryTorus i = T.boundaryTorus i :=
  rev_image T i fun w => by simp

/-- The reversed knot has the same boundary slopes. -/
theorem isBoundarySlope_reverse {o : Manifold.Orientation (𝓡 3)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {a b : ℤ} (h : Knot.IsBoundarySlope o K a b) :
    Knot.IsBoundarySlope o K.reverse a b := by
  obtain ⟨hab, p, q, hpq, he, T, S, hess, hz, ho, hprop, hne, hcurve⟩ := h
  let e : ↥T.exterior ≃ₜ ↥T.rev.exterior := Homeomorph.setCongr (exterior_rev T).symm
  have himage : Subtype.val '' (e '' S) = Subtype.val '' S := by
    rw [image_image]
    rfl
  refine ⟨hab, -p, -q, hpq.neg_neg, by linear_combination -he, T.rev, e '' S, hess.image e,
    (Knot.Tube.isZeroFramed_rev_iff T).2 hz, ho.rev,
    (TopManifold.isProperSubmanifold_image_homeomorph e).2 hprop, ?_, ?_⟩
  · rwa [himage, boundaryTorus_rev]
  · rw [himage, boundaryTorus_rev]
    intro x hx
    obtain ⟨-, u, v, hu, hv, hu', hv', hinj, hC⟩ := hcurve x hx
    have key : ∀ t, T.rev 0 (-u t, Complex.exp (((-v t : ℝ) : ℂ) * Complex.I)) =
        T 0 (u t, Complex.exp (v t * Complex.I)) := fun t => by
      rw [Knot.Tube.rev_apply, ← Complex.exp_conj]
      simp
    refine ⟨hpq.neg_neg, fun t => -u t, fun t => -v t, hu.neg, hv.neg, fun t => ?_, fun t => ?_,
      fun s t hst => ?_, ?_⟩
    · simp only [hu']
      push_cast
      ring
    · simp only [hv']
      push_cast
      ring
    · rw [key, key] at hst
      exact hinj s t hst
    · rw [hC]
      exact congrArg range (funext fun t => (key t).symm)

/-- The property passes to isotopic knots. -/
theorem HasIntegralJonesSlopes.of_isotopicB (h : HasIntegralJonesSlopes K) (hK : K.IsotopicB K') :
    HasIntegralJonesSlopes K' :=
  h.connectedSum (hasIntegralJonesSlopes_of_isotopicB_unknot (.refl _))
    ((Knot.isSphereConnectedSum_unknot_right K).congr (.refl _) (.refl _) hK)

/-- The property passes to the reversed knot. -/
theorem HasIntegralJonesSlopes.reverse (h : HasIntegralJonesSlopes K) :
    HasIntegralJonesSlopes K.reverse := by
  have key : ∀ {D : PD} {o : D.Orientation}, D.IsDiagramOfSphere o K.reverse →
      ∃ o' : D.Orientation, D.IsDiagramOfSphere o' K ∧
        coloredJones D o = coloredJones D o' := fun {D o} hD => by
    obtain ⟨o', ho'⟩ := o.exists_reverse
    refine ⟨o', by simpa using hD.reverse ho', funext fun n => ?_⟩
    unfold coloredJones coloredJonesAt
    rw [D.writhe_eq_of_out_eq_not ho']
  refine ⟨fun D o hD x hx => ?_, fun hD => ?_, fun hD => ?_⟩
  · obtain ⟨o', hD', e⟩ := key hD
    obtain ⟨a, b, hb, hx, hs⟩ := h.satisfiesSlopeConjecture D o' hD' x (by
      simpa only [Slope.degreeSlopes, Slope.lowerDegreeSlopes, e] using hx)
    exact ⟨a, b, hb, hx, isBoundarySlope_reverse hs⟩
  · obtain ⟨o', hD', e⟩ := key hD
    rw [e]
    exact h.maxQDegree hD'
  · obtain ⟨o', hD', e⟩ := key hD
    rw [e]
    exact h.minQDegree hD'

/-- The property passes to the negative of a sequence. -/
theorem HasIntegralBranches.neg {d : ℕ → ℚ} (hd : HasIntegralBranches d) :
    HasIntegralBranches fun n => -d n := by
  obtain ⟨P, hP, hPa, hPd⟩ := hd
  obtain ⟨pa, pb, pc⟩ := P.periodic_two hP
  refine ⟨⟨fun n => -P.a n, fun n => -P.b n, fun n => -P.c n, 2, two_pos, pa.comp Neg.neg,
    pb.comp Neg.neg, pc.comp Neg.neg⟩, Nat.sInf_le ⟨two_pos, pa.comp Neg.neg, pb.comp Neg.neg,
    pc.comp Neg.neg⟩, fun n => ?_, hPd.mono fun n hn => ?_⟩
  · obtain ⟨k, hk⟩ := hPa n
    exact ⟨-k, by push_cast; linarith⟩
  · simp only [hn, QuadraticQuasiPolynomial.eval]
    ring

/-- Inverting the variable turns the highest power of `q` into minus the lowest one. -/
theorem maxQDegree_toRatFunc_invert (f : LaurentPolynomial ℤ) :
    LinkPoly.maxQDegree (toRatFunc (LaurentPolynomial.invert f)) =
      -LinkPoly.minQDegree (toRatFunc f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [maxQDegree_zero, minQDegree_zero]
  · obtain ⟨a, b, h⟩ := StateSum.exists_extremes_of_ne_zero hf
    rw [(qDegree_toRatFunc (extremes_invert h)).2.1, (qDegree_toRatFunc h).2.2]
    push_cast
    ring

/-- The property passes to the mirror image. -/
theorem HasIntegralJonesSlopes.sphereMirror (h : HasIntegralJonesSlopes K) :
    HasIntegralJonesSlopes K.sphereMirror := by
  have key : ∀ {D : PD} {o : D.Orientation}, D.IsDiagramOfSphere o K.sphereMirror →
      ∃ (E : PD) (u : E.Orientation), E.IsDiagramOfSphere u K ∧ ∀ n,
        LinkPoly.maxQDegree (toRatFunc (coloredJones D o n)) =
          -LinkPoly.minQDegree (toRatFunc (coloredJones E u n)) ∧
        LinkPoly.minQDegree (toRatFunc (coloredJones D o n)) =
          -LinkPoly.maxQDegree (toRatFunc (coloredJones E u n)) := fun {D o} hD => by
    refine ⟨_, _, Knot.isDiagramOfSphere_mirror_of_sphereMirror hD, fun n => ?_⟩
    have hm : coloredJones D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ n =
        LaurentPolynomial.invert (coloredJones D o n) := coloredJonesSum_unit_T_mirror D o _ rfl n
    have h1 := maxQDegree_toRatFunc_invert (coloredJones D o n)
    have h2 := maxQDegree_toRatFunc_invert (LaurentPolynomial.invert (coloredJones D o n))
    rw [LaurentPolynomial.involutive_invert] at h2
    rw [hm]
    constructor <;> linarith
  refine ⟨fun D o hD x hx => ?_, fun hD => ?_, fun hD => ?_⟩
  · obtain ⟨E, u, hE, e⟩ := key hD
    have hneg : ∀ f g : ℕ → ℚ, (∀ n, f n = -g n) →
        MapClusterPt x atTop (fun n : ℕ => 4 / (n : ℝ) ^ 2 * (f n : ℝ)) →
        MapClusterPt (-x) atTop fun n : ℕ => 4 / (n : ℝ) ^ 2 * (g n : ℝ) := fun f g hfg hf => by
      convert hf.continuousAt_comp continuous_neg.continuousAt using 2
      rename_i n
      simp [hfg n]
    obtain ⟨a, b, hb, hx, hs⟩ := h.satisfiesSlopeConjecture E u hE (-x)
      (hx.symm.imp (hneg _ _ fun n => (e n).2) (hneg _ _ fun n => (e n).1))
    exact ⟨-a, b, hb, by rw [← neg_neg x, hx]; push_cast; ring,
      FurtherProofs.isBoundarySlope_sphereMirror hs⟩
  · obtain ⟨E, u, hE, e⟩ := key hD
    simp only [fun n => (e n).1]
    exact (h.minQDegree hE).neg
  · obtain ⟨E, u, hE, e⟩ := key hD
    simp only [fun n => (e n).2]
    exact (h.maxQDegree hE).neg

/-- The property depends on the complement of the knot only. -/
theorem HasIntegralJonesSlopes.of_homeomorph_compl (h : HasIntegralJonesSlopes K)
    (e : ↥K.carrierᶜ ≃ₜ ↥K'.carrierᶜ) : HasIntegralJonesSlopes K' := by
  have iso : ∀ {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      Knot.SmoothAmbientIsotopic (𝓡 3) (L 0) (L' 0) → L.IsotopicB L' := fun {L L'} hL => by
    have hf : ∀ M : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (fun p : Fin 1 × ℝ => M p.1 p.2) = M 0 ∘ Prod.snd :=
      fun M => funext fun p => by rw [Subsingleton.elim p.1 0]; rfl
    refine Knot.Link.isotopic_of_smoothAmbientIsotopic ?_
    rw [hf, hf]
    exact hL.comp_right _
  rcases StandardForms.KnotEncodings.smoothAmbientIsotopic_of_homeomorph_compl K K' ⟨e⟩ with
    hK | hK | hK | hK
  · exact h.of_isotopicB (iso hK)
  · simpa using (h.of_isotopicB (iso hK)).reverse
  · simpa [MortonCromwell.sphereMirror_sphereMirror_eq] using (h.of_isotopicB (iso hK)).sphereMirror
  · simpa [MortonCromwell.sphereMirror_sphereMirror_eq] using
      (h.of_isotopicB (iso hK)).reverse.sphereMirror

end FurtherTheorems
