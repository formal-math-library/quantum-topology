/-
A tube around a ring in the thickened annulus.
-/
import Canon.Lemmas.BareCurves.Tube.RingRoom
import Canon.Lemmas.Homfly.Annulus.LoopTangle
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.Oval

/-!
# The tube around a ring

The ring around the squeezed annulus is an oval, and it has a tube that does not meet the squeezed
annulus.

## Main definitions

* `BareCurves.ringLink R a b`: the ring as a framed knot.

## Main results

* `BareCurves.exists_isTubularFamily_mapsTo`: a framed link in an open set has a tubular family in
  this set.
* `BareCurves.exists_isTubularFamily_ringLink`: the tube around the ring.
-/

noncomputable section

namespace BareCurves

open Homfly hiding thickening
open Filter Function Homfly.Annulus Manifold Set SkeinCount Topology
open Braid.ClosedBraid (cyl)
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **Tubes in an open set.**  A framed link in an open set has a tubular family whose maps have
values in this set. -/
theorem exists_isTubularFamily_mapsTo {k : ℕ} (L : Knot.FramedLink R3 k) {U : Set R3}
    (hU : IsOpen U) (hL : ∀ i t, L.toFun i t ∈ U) :
    ∃ E, IsTubularFamily L E ∧ ∀ i, MapsTo (E i) (Homfly.thickening region) U := by
  obtain ⟨G, W, hWo, hWd, hinj, hcore⟩ := exists_coreCharts L
  let C : Set R3 := range fun θ => cyl (3 / 2, 0) θ
  have hCW : ∀ i, C ⊆ W i ∩ G i ⁻¹' U := by
    rintro i _ ⟨θ, rfl⟩
    obtain ⟨t, ht, h⟩ := Periodic.exists_mem_Ico₀ (f := cyl ((3 / 2 : ℝ), (0 : ℝ)))
      (fun t => by simp [cyl]) Real.two_pi_pos θ
    exact ⟨(hWo i).2 ⟨t, Ico_subset_Icc_self ht, h.symm⟩, by
      rw [mem_preimage, (hcore i θ).1]; exact hL i θ⟩
  have hopen : ∀ i, IsOpen (W i ∩ G i ⁻¹' U) := fun i =>
    ContinuousOn.isOpen_inter_preimage
      (fun p hp => (hWd i p hp).1.continuousAt.continuousWithinAt) (hWo i).1 hU
  obtain ⟨ε, hε, hε1, hεW⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ i, Metric.thickening (3 * ε) C ⊆ W i ∩ G i ⁻¹' U := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, Metric.thickening (3 * ε) C ⊆ W i ∩ G i ⁻¹' U := by
      refine eventually_all.2 fun i => ?_
      obtain ⟨δ, hδ, hδW⟩ := isCompact_core.exists_thickening_subset_open (hopen i) (hCW i)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 3 by positivity)] with ε hε
      exact (Metric.thickening_mono (by linarith [hε.2]) C).trans hδW
    obtain ⟨ε, h1, h2⟩ := (h.and (Ioc_mem_nhdsGT one_pos)).exists
    exact ⟨ε, h2.1, h2.2, h1⟩
  have hσ := fun i p hp => hεW i (coreSqueeze_mem_thickening hε (p := p) hp)
  exact ⟨_, isTubularFamily_comp_coreSqueeze hε hε1 (fun i p hp => (hσ i p hp).1) hWd hinj hcore,
    fun i p hp => (hσ i p hp).2⟩

/-- The derivative of the radii of the ring is positive. -/
theorem hasDerivAt_ringDist (R x : ℝ) : HasDerivAt (fun x => (3 + unitSlope (R * x)) / 2)
    (R * ((1 + (R * x) ^ 2)⁻¹ * (√(1 + (R * x) ^ 2))⁻¹) / 2) x := by
  have h : HasDerivAt (fun x : ℝ => R * x) R x := by simpa using (hasDerivAt_id' x).const_mul R
  exact ((((hasDerivAt_unitSlope _).comp x h).const_add 3).div_const 2).congr_deriv (by ring)

/-- The ring is an oval. -/
theorem ringCurve_add (R t : ℝ) : ringCurve R (t + Real.pi / 2) =
    Knot.oval (fun x => (3 + unitSlope (R * x)) / 2) (fun y => R * y) 0 t := by
  ext i
  fin_cases i <;>
    simp [ringCurve, Knot.oval, unitSlope, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]

/-- The ring as a framed knot. -/
def ringLink {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (b : ℝ) : Knot.FramedLink R3 1 :=
  have hf : ∀ x, 0 < deriv (fun x => (3 + unitSlope (R * x)) / 2) x := fun x => by
    rw [(hasDerivAt_ringDist R x).deriv]; positivity
  have hg : ∀ y, deriv (fun y => R * y) y = R := fun y => by simp
  have hg' : ∀ y, 0 < deriv (fun y => R * y) y := fun y => (hg y).symm ▸ hR
  .ofContDiff (fun _ => Knot.oval (fun x => (3 + unitSlope (R * x)) / 2) (fun y => R * y) 0)
    (fun _ _ => !₂[0, a, b])
    (fun _ => Knot.contDiff_oval ((contDiff_const.add
      (contDiff_unitSlope.comp (contDiff_const.mul contDiff_id))).div_const _)
        (contDiff_const.mul contDiff_id) 0)
    (fun _ => Knot.periodic_oval _ _ _) (fun _ => Knot.deriv_oval_ne_zero hf hg')
    (fun _ _ _ _ h => ⟨Subsingleton.elim _ _, Knot.oval_eq_imp hf hg' h⟩)
    (fun _ => contDiff_const) (fun _ _ => rfl)
    fun _ _ => Knot.ne_smul_deriv_oval hf hg' (by rw [hg]; simpa using mul_pos ha hR)

/-- The points of the ring. -/
theorem ringLink_toFun {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (b : ℝ) (i : Fin 1) :
    (ringLink hR ha b).toFun i =
      Knot.oval (fun x => (3 + unitSlope (R * x)) / 2) (fun y => R * y) 0 :=
  rfl

/-- The field along the ring. -/
theorem ringLink_framing {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (b : ℝ) (i : Fin 1) (t : ℝ) :
    (ringLink hR ha b).framing i t = !₂[0, a, b] :=
  rfl

/-- **The tube around the ring** does not meet the squeezed annulus. -/
theorem exists_isTubularFamily_ringLink {l R a : ℝ} (hR : 0 < R) (ha : 0 < a) (b : ℝ)
    (h : 2 * l ^ 2 < R ^ 2) : ∃ T : R3 → R3, (IsTubularFamily (ringLink hR ha b) fun _ => T) ∧
      MapsTo T (Homfly.thickening region) (ringRoom l) := by
  have hmem : ∀ t, Knot.oval (fun x => (3 + unitSlope (R * x)) / 2) (fun y => R * y) 0 t ∈
      ringRoom l := fun t => by
    have hd := squeezeDist_mem (R * Real.cos t) 2
    rw [squeezeDist, show R * Real.cos t * (2 * 2 - 3) = R * Real.cos t by ring] at hd
    have hx : axisDist (Knot.oval (fun x => (3 + unitSlope (R * x)) / 2) (fun y => R * y) 0 t) =
        (3 + unitSlope (R * Real.cos t)) / 2 := by
      rw [axisDist, ← Real.sqrt_mul_self (zero_lt_one.trans hd.1).le]
      simp [Knot.oval]
    refine ⟨mem_thickening_region_axisDist.2 (hx.symm ▸ hd), ?_⟩
    rw [hx, show 2 * ((3 + unitSlope (R * Real.cos t)) / 2) - 3 = unitSlope (R * Real.cos t) by
      ring, unitSlope_sq, show Knot.oval (fun x => (3 + unitSlope (R * x)) / 2) (fun y => R * y) 0 t
        2 = -(R * Real.sin t) from rfl]
    have h6 : 0 < 1 + (R * Real.cos t) ^ 2 := by positivity
    rw [show 1 - (R * Real.cos t) ^ 2 / (1 + (R * Real.cos t) ^ 2) =
      1 / (1 + (R * Real.cos t) ^ 2) by field_simp; ring, mul_one_div, mul_one_div, ← add_div,
      div_lt_div_iff_of_pos_right h6]
    nlinarith [Real.sin_sq_add_cos_sq t]
  obtain ⟨E, hE, hm⟩ := exists_isTubularFamily_mapsTo (ringLink hR ha b) (isOpen_ringRoom l)
    fun _ t => hmem t
  exact ⟨E 0, (funext fun i => by rw [Subsingleton.elim i 0] : E = fun _ => E 0) ▸ hE, hm 0⟩

end BareCurves
