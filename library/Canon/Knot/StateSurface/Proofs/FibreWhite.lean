/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.StateSurface.Proofs.CodeBridge
import Canon.Knot.StateSurface.Proofs.FibreArms
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Sides

/-!
# The white faces of a drawing

In the projection plane a state surface is the shadow outside the boxes and, in each box, a part
of the two triangles under the band.  Pushing the quadrants out of the triangles carries the
regions off the shadow into the faces of the plane off the surface, so these faces are those of
the code: two marked points are in one face when their slots have one face on the left, and every
face has a marked point.

## Main results

* `SkeinStructure.StateSurface.Drawing.whiteFace_eq_of_leftFace_eq`
* `SkeinStructure.StateSurface.Drawing.exists_mem_whiteFace`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)
open Complex (equivRealProdCLM)

namespace SkeinStructure.StateSurface.Drawing

/-- The triangles of the model square under the band. -/
def underBand : Set (ℝ × ℝ) := {u | u.1 * u.2 ≤ 0 ∧ |u.1 - u.2| ≤ 1}

/-- The push of the open quadrants out of the triangles, fixed on the edge of the square. -/
def pushOut (u : ℝ × ℝ) : ℝ × ℝ :=
  if u.1 * u.2 < 0 then (1 + (1 - max |u.1| |u.2|) / (|u.1| + |u.2|)) • u else u

/-- In the triangles the two coordinates have opposite signs, so the sum of their sizes is the
first band coordinate. -/
theorem abs_sub_eq_add {u : ℝ × ℝ} (h : u.1 * u.2 ≤ 0) : |u.1 - u.2| = |u.1| + |u.2| := by
  rcases le_total u.1 0 with h1 | h1 <;> rcases le_total u.2 0 with h2 | h2 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h1, h2]
  · rcases mul_eq_zero.1 (le_antisymm h (mul_nonneg_of_nonpos_of_nonpos h1 h2)) with e | e <;>
      rw [e] at * <;> simp [abs_of_nonneg, abs_of_nonpos, h1, h2]
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)]; ring
  · rcases mul_eq_zero.1 (le_antisymm h (mul_nonneg h1 h2)) with e | e <;>
      rw [e] at * <;> simp [abs_of_nonneg, abs_of_nonpos, h1, h2]

/-- On the edge of the square nothing is pushed. -/
theorem pushOut_eq_self {u : ℝ × ℝ} (hu : u ∈ square) (h : u ∉ openSquare) : pushOut u = u := by
  have hM : max |u.1| |u.2| = 1 := by
    refine le_antisymm (max_le (abs_le.2 hu.1) (abs_le.2 hu.2)) ?_
    by_contra! hlt
    exact h ⟨abs_lt.1 ((le_max_left _ _).trans_lt hlt), abs_lt.1 ((le_max_right _ _).trans_lt hlt)⟩
  unfold pushOut
  split_ifs <;> simp [hM]

/-- The push keeps the square and the quadrants and leaves the triangles. -/
theorem pushOut_spec {u : ℝ × ℝ} (hu : u ∈ square) (h1 : u.1 ≠ 0) (h2 : u.2 ≠ 0) :
    pushOut u ∈ square ∧ pushOut u ∉ underBand ∧ ∃ k : ℝ, 1 ≤ k ∧ pushOut u = k • u := by
  rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with h | h
  · set M := max |u.1| |u.2|
    set N := |u.1| + |u.2|
    have ha : 0 < |u.1| := abs_pos.2 h1
    have hb : 0 < |u.2| := abs_pos.2 h2
    have hN : 0 < N := by positivity
    have hM1 : M ≤ 1 := max_le (abs_le.2 hu.1) (abs_le.2 hu.2)
    have hMN : M < N := max_lt (by linarith) (by linarith)
    set k : ℝ := 1 + (1 - M) / N
    have hk : 1 ≤ k := le_add_of_nonneg_right (div_nonneg (by linarith) hN.le)
    have hp : pushOut u = k • u := if_pos h
    have hkM : k * M ≤ 1 := by
      have hM0 : 0 ≤ M := ha.le.trans (le_max_left _ _)
      have : k * M = M + (1 - M) * (M / N) := by simp only [k]; ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left ((div_le_one hN).2 hMN.le) (sub_nonneg.2 hM1)]
    refine ⟨?_, ?_, k, hk, hp⟩
    · have e1 : |k * u.1| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by linarith)]
        exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)).trans hkM
      have e2 : |k * u.2| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by linarith)]
        exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)).trans hkM
      rw [hp]
      exact ⟨abs_le.1 e1, abs_le.1 e2⟩
    · rintro ⟨-, hle⟩
      have hkN : k * N = N + (1 - M) := by
        simp only [k]
        rw [add_mul, div_mul_cancel₀ _ hN.ne', one_mul]
      rw [hp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos (show 0 < k by linarith), abs_sub_eq_add h.le, hkN] at hle
      linarith
  · have hp : pushOut u = u := if_neg (not_lt.2 h.le)
    exact ⟨by rwa [hp], fun hle => by rw [hp] at hle; linarith [hle.1], 1, le_rfl, by simp [hp]⟩

/-- The push is continuous off the axes. -/
theorem continuousOn_pushOut : ContinuousOn pushOut {u | u.1 ≠ 0 ∧ u.2 ≠ 0} := by
  intro u ⟨h1, h2⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hm : ContinuousAt (fun v : ℝ × ℝ => v.1 * v.2) u := by fun_prop
  rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with h | h
  · have hne : |u.1| + |u.2| ≠ 0 := by positivity
    refine ContinuousAt.congr (f := fun v : ℝ × ℝ =>
      (1 + (1 - max |v.1| |v.2|) / (|v.1| + |v.2|)) • v) (by fun_prop (disch := exact hne)) ?_
    filter_upwards [hm.eventually (eventually_lt_nhds h)] with v hv
    exact (if_pos hv).symm
  · refine continuousAt_id.congr ?_
    filter_upwards [hm.eventually (eventually_gt_nhds h)] with v hv
    exact (if_neg (not_lt.2 (le_of_lt hv))).symm

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  (d : Drawing L F V) (c : Fin C.numCrossings)

/-- The base of a band lies in the triangles under it. -/
theorem bandBase_mem_underBand {s u : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    bandBase s u ∈ underBand := by
  refine ⟨?_, ?_⟩
  · simp only [bandBase]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hu.2) hu.1) (mul_self_nonneg s)]
  · simp only [bandBase]
    rw [show (1 - u) * s - -(u * s) = s by ring]
    exact abs_le.2 hs

/-- The band coordinates of a point of the triangles off the crossing. -/
theorem exists_bandBase_eq {u : ℝ × ℝ} (hb : u ∈ underBand) (hne : u.1 - u.2 ≠ 0) :
    ∃ v ∈ Icc (0 : ℝ) 1, bandBase (u.1 - u.2) v = u := by
  refine ⟨-(u.2 / (u.1 - u.2)), ?_, ?_⟩
  · rw [← neg_div]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨div_nonneg_of_nonpos (by nlinarith [hb.1]) h.le,
        by rw [div_le_one_of_neg h]; nlinarith [hb.1]⟩
    · exact ⟨div_nonneg (by nlinarith [hb.1]) h.le, by rw [div_le_one h]; nlinarith [hb.1]⟩
  · ext <;> simp only [bandBase] <;> (field_simp; try ring)

/-- A preconnected part of the plane off the surface lies in one face. -/
theorem whiteAt_eq_of_mem {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
    (hsub : ∀ q ∈ S, planeHeightHomeomorph (q, (0 : ℝ)) ∉ F) {a b : ℝ × ℝ} (ha : a ∈ S)
    (hb : b ∈ S) : whiteAt F a = whiteAt F b := by
  refine connectedComponentIn_eq ?_
  refine (hS.image (fun q => planeHeightHomeomorph (q, (0 : ℝ))) (by fun_prop : Continuous fun q =>
    planeHeightHomeomorph (q, (0 : ℝ))).continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ ha) ?_ (mem_image_of_mem _ hb)
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨(groundPoint_planeHeightHomeomorph _).2, hsub q hq⟩

/-- A point of the plane outside the triangles is off the surface, unless it is on the shadow
outside the boxes. -/
theorem lift_notMem {q : ℝ × ℝ}
    (hsh : q ∈ groundPoint '' L.carrier → ∃ c, q ∈ d.box c '' square)
    (hb : ∀ c, ∀ u ∈ square, d.box c u = q → u ∉ underBand) :
    planeHeightHomeomorph (q, (0 : ℝ)) ∉ F := by
  intro h
  replace h := d.surface_eq.subset h
  rcases h with h | h
  · obtain ⟨j, z, hz⟩ := mem_iUnion.1 h
    have hz2 : d.disc j z 2 = 0 := by rw [hz]; exact (groundPoint_planeHeightHomeomorph _).2
    obtain ⟨q', hq', he⟩ :=
      d.rims.subset (mem_iUnion.2 ⟨j, z, (d.disc_height j z).2.1 hz2, rfl⟩)
    obtain rfl : q' = q := (Prod.ext_iff.1 (planeHeightHomeomorph.injective (he.trans hz))).1
    rcases hq' with ⟨hq', hbox⟩ | hq'
    · obtain ⟨c, hc⟩ := hsh hq'
      exact hbox (mem_iUnion.2 ⟨c, hc⟩)
    · obtain ⟨c, _, ⟨s, u, hs, hu, rfl⟩, rfl⟩ := mem_iUnion.1 hq'
      have hs' : s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
      exact hb c _ (bandBase_mem_square hs' hu) rfl (bandBase_mem_underBand hs' hu)
  · obtain ⟨c, w, ⟨hs, hu⟩, he⟩ := mem_iUnion.1 h
    exact hb c _ (bandBase_mem_square hs hu)
      (Prod.ext_iff.1 (planeHeightHomeomorph.injective he)).1 (bandBase_mem_underBand hs hu)

/-- A point of a box outside the triangles is off the surface. -/
theorem box_notMem {u : ℝ × ℝ} (hu : u ∈ square) (hb : u ∉ underBand) :
    planeHeightHomeomorph (d.box c u, (0 : ℝ)) ∉ F := by
  refine lift_notMem d (fun _ => ⟨c, u, hu, rfl⟩) fun c' u' hu' he => ?_
  obtain rfl : c' = c := by
    by_contra hne
    exact disjoint_left.1 (d.disjoint_box hne) ⟨u', hu', rfl⟩ ⟨u, hu, he.symm⟩
  rwa [d.injOn_box c' hu' hu he]

/-- A point under a band where it is not at height zero is off the surface. -/
theorem bandBase_notMem {s u : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (hs0 : s ≠ 0)
    (hu : u ∈ Icc (0 : ℝ) 1) (hz : (1 - u) * d.hi c s + u * d.lo c (-s) ≠ 0) :
    planeHeightHomeomorph (d.box c (bandBase s u), (0 : ℝ)) ∉ F := by
  have hsI : s ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hsq := bandBase_mem_square hsI hu
  have key : ∀ c' v, v ∈ square → d.box c' v = d.box c (bandBase s u) →
      c' = c ∧ v = bandBase s u := fun c' v hv he => by
    obtain rfl : c' = c := by
      by_contra hne
      exact disjoint_left.1 (d.disjoint_box hne) ⟨v, hv, rfl⟩ ⟨_, hsq, he.symm⟩
    exact ⟨rfl, d.injOn_box c' hv hsq he⟩
  intro h
  replace h := d.surface_eq.subset h
  rcases h with h | h
  · obtain ⟨j, z, hz'⟩ := mem_iUnion.1 h
    have hz2 : d.disc j z 2 = 0 := by rw [hz']; exact (groundPoint_planeHeightHomeomorph _).2
    obtain ⟨q', hq', he⟩ :=
      d.rims.subset (mem_iUnion.2 ⟨j, z, (d.disc_height j z).2.1 hz2, rfl⟩)
    obtain rfl : q' = d.box c (bandBase s u) :=
      (Prod.ext_iff.1 (planeHeightHomeomorph.injective (he.trans hz'))).1
    rcases hq' with ⟨-, hbox⟩ | hq'
    · exact hbox (mem_iUnion.2 ⟨c, mem_image_of_mem _ hsq⟩)
    · obtain ⟨c', _, ⟨σ, v, hσ, hv, rfl⟩, he'⟩ := mem_iUnion.1 hq'
      have hσI : σ ∈ Icc (-1 : ℝ) 1 := by rcases hσ with rfl | rfl <;> norm_num
      obtain ⟨-, e⟩ := key c' _ (bandBase_mem_square hσI hv) he'
      have e1 := (Prod.ext_iff.1 e).1
      have e2 := (Prod.ext_iff.1 e).2
      simp only [bandBase] at e1 e2
      rcases hσ with rfl | rfl <;> nlinarith [hs.1, hs.2]
  · obtain ⟨c', w, ⟨hw1, hw2⟩, he⟩ := mem_iUnion.1 h
    obtain ⟨he1, he2⟩ := Prod.ext_iff.1 (planeHeightHomeomorph.injective he)
    obtain ⟨rfl, e⟩ := key c' _ (bandBase_mem_square hw1 hw2) he1
    have e1 := (Prod.ext_iff.1 e).1
    have e2 := (Prod.ext_iff.1 e).2
    simp only [bandBase] at e1 e2
    have hws : w.1 = s := by linarith
    have hwu : w.2 = u := mul_right_cancel₀ hs0 (by rw [hws] at e2; linarith)
    simp only [hws, hwu] at he2
    exact hz he2

/-- Outside the triangles the push of a point is in its face. -/
theorem whiteAt_pushOut {u : ℝ × ℝ} (hu : u ∈ square) (h1 : u.1 ≠ 0) (h2 : u.2 ≠ 0)
    (hb : u ∉ underBand) : whiteAt F (d.box c (pushOut u)) = whiteAt F (d.box c u) := by
  obtain ⟨hv, -, k, hk, hp⟩ := pushOut_spec hu h1 h2
  refine whiteAt_eq_of_mem (S := d.box c '' segment ℝ (pushOut u) u) ?_ ?_
    (mem_image_of_mem _ (left_mem_segment ℝ _ _)) (mem_image_of_mem _ (right_mem_segment ℝ _ _))
  · exact (convex_segment _ _).isPreconnected.image _ (d.continuous_box c).continuousOn
  rintro _ ⟨w, hw, rfl⟩
  refine box_notMem d c (((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset hv hu hw) ?_
  obtain ⟨a, b, ha, hb', hab, rfl⟩ := hw
  rintro ⟨hle, habs⟩
  rw [hp] at hle habs
  simp only [smul_smul, ← add_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hle habs
  have hl : 1 ≤ a * k + b := by nlinarith
  refine hb ⟨?_, ?_⟩
  · by_contra! hpos
    nlinarith [mul_pos (mul_pos (show 0 < a * k + b by linarith) (show 0 < a * k + b by linarith))
      hpos]
  · rw [← mul_sub, abs_mul, abs_of_pos (show 0 < a * k + b by linarith)] at habs
    nlinarith [abs_nonneg (u.1 - u.2)]

open Classical in
/-- The push in all the boxes. -/
def pushPlane (q : ℝ × ℝ) : ℝ × ℝ :=
  if h : ∃ c, q ∈ d.box c '' square then
    d.box h.choose (pushOut (Function.invFunOn (d.box h.choose) square q))
  else q

/-- In a box the push is that of the model square. -/
theorem pushPlane_box {u : ℝ × ℝ} (hu : u ∈ square) :
    d.pushPlane (d.box c u) = d.box c (pushOut u) := by
  have h : ∃ c', d.box c u ∈ d.box c' '' square := ⟨c, u, hu, rfl⟩
  obtain ⟨v, hv, he⟩ := h.choose_spec
  have hc : h.choose = c := by
    by_contra hne
    exact disjoint_left.1 (d.disjoint_box hne) ⟨v, hv, rfl⟩ ⟨u, hu, he.symm⟩
  rw [pushPlane, dif_pos h, hc, boxInv_box d c hu]

/-- Outside the open boxes nothing is pushed. -/
theorem pushPlane_of_notMem {q : ℝ × ℝ} (hq : ∀ c, q ∉ d.box c '' openSquare) :
    d.pushPlane q = q := by
  by_cases h : ∃ c, q ∈ d.box c '' square
  · obtain ⟨c, u, hu, rfl⟩ := h
    rw [pushPlane_box d c hu, pushOut_eq_self hu fun ho => hq c ⟨u, ho, rfl⟩]
  · exact dif_neg h

/-- Off the shadow the push is continuous. -/
theorem continuousOn_pushPlane : ContinuousOn d.pushPlane (groundPoint '' L.carrier)ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  set U : Set (ℝ × ℝ) := (groundPoint '' L.carrier)ᶜ
  let K : Option (Fin C.numCrossings) → Set (ℝ × ℝ) := fun o =>
    o.elim (⋃ c, d.box c '' openSquare)ᶜ fun c => d.box c '' square
  refine LocallyFinite.continuous (f := fun o => (Subtype.val ⁻¹' K o : Set U))
    (locallyFinite_of_finite _) ?_ (fun o => IsClosed.preimage continuous_subtype_val ?_) ?_
  · refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
    by_cases h : (q : ℝ × ℝ) ∈ ⋃ c, d.box c '' openSquare
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact ⟨some c, image_mono openSquare_subset hc⟩
    · exact ⟨none, h⟩
  · cases o
    exacts [(isOpen_iUnion d.isOpen_image_box).isClosed_compl,
      ((isCompact_Icc.prod isCompact_Icc).image (d.continuous_box _)).isClosed]
  intro o
  cases o with
  | none =>
    refine continuous_subtype_val.continuousOn.congr fun q hq => ?_
    exact pushPlane_of_notMem d fun c hc => hq (mem_iUnion.2 ⟨c, hc⟩)
  | some c =>
    have hc : ContinuousOn (fun q => d.box c (pushOut (Function.invFunOn (d.box c) square q)))
        (d.box c '' square ∩ U) := by
      refine (d.continuous_box c).comp_continuousOn (continuousOn_pushOut.comp
        ((continuousOn_boxInv d c).mono inter_subset_left) ?_)
      rintro _ ⟨⟨u, hu, rfl⟩, hU⟩
      rw [mem_ofPred, boxInv_box d c hu, ← not_or, ← box_mem_shadow_iff d c hu]
      exact hU
    refine (hc.comp continuous_subtype_val.continuousOn fun q hq => ⟨hq, q.2⟩).congr ?_
    rintro ⟨_, hqU⟩ ⟨u, hu, rfl⟩
    show d.pushPlane (d.box c u) = d.box c (pushOut (Function.invFunOn (d.box c) square _))
    rw [pushPlane_box d c hu, boxInv_box d c hu]

/-- Off the shadow the push lands off the surface. -/
theorem pushPlane_notMem {q : ℝ × ℝ} (hq : q ∉ groundPoint '' L.carrier) :
    planeHeightHomeomorph (d.pushPlane q, (0 : ℝ)) ∉ F := by
  by_cases h : ∃ c, q ∈ d.box c '' square
  · obtain ⟨c, u, hu, rfl⟩ := h
    rw [box_mem_shadow_iff d c hu, not_or] at hq
    obtain ⟨hv, hb, -⟩ := pushOut_spec hu hq.1 hq.2
    rw [pushPlane_box d c hu]
    exact box_notMem d c hv hb
  · rw [pushPlane_of_notMem d fun c hc => h ⟨c, image_mono openSquare_subset hc⟩]
    exact lift_notMem d (fun h' => absurd h' hq) fun c u hu he => absurd ⟨c, u, hu, he⟩ h

/-- The marked corners of the square lie in the open quadrants, off the triangles. -/
theorem cornerCoord_quadrant (s : Fin 4) : cornerCoord s ∈ square ∧ cornerCoord s ∉ underBand ∧
    0 < (cornerCoord s).1 * (cornerCoord s).1 ∧ 0 < (cornerCoord s).2 * (cornerCoord s).2 := by
  fin_cases s <;> norm_num [cornerCoord, underBand, Diagram.PlaneDiagram.square, mem_prod]

variable {R : C.toUnorientedDiagram.PlaneRealisation} (hR : IsStrandRealisation V R)
  (hsupp : R.support = equivRealProdCLM.symm '' (groundPoint '' L.carrier))

include hR hsupp

/-- The push of the region left of a slot lies in the face of the marked point of the slot. -/
theorem whiteAt_pushPlane {q : ℝ × ℝ} {x : Fin C.numCrossings × Fin 4}
    (hq : equivRealProdCLM.symm q ∈ leftRegion R x) :
    whiteAt F (d.pushPlane q) = d.whiteFace x := by
  obtain ⟨hu, hb, h1, h2⟩ := cornerCoord_quadrant x.2
  have hcorner := box_mem_leftRegion d x.1 hR hsupp x.2 hu h1 h2
  set S : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' leftRegion R x
  have hSsub : S ⊆ (groundPoint '' L.carrier)ᶜ := fun v hv hmem =>
    leftRegion_subset R x hv (hsupp ▸ mem_image_of_mem _ hmem)
  have hS : IsPreconnected S := by
    have : S = equivRealProdCLM '' leftRegion R x := by
      ext v
      refine ⟨fun hv => ⟨_, hv, equivRealProdCLM.apply_symm_apply v⟩, ?_⟩
      rintro ⟨w, hw, rfl⟩
      show equivRealProdCLM.symm (equivRealProdCLM w) ∈ leftRegion R x
      rwa [equivRealProdCLM.symm_apply_apply]
    exact this ▸ (isPreconnected_leftRegion R x).image _ equivRealProdCLM.continuous.continuousOn
  have hne1 : (cornerCoord x.2).1 ≠ 0 := fun h => by simp [h] at h1
  have hne2 : (cornerCoord x.2).2 ≠ 0 := fun h => by simp [h] at h2
  rw [whiteAt_eq_of_mem (hS.image _ ((continuousOn_pushPlane d).mono hSsub))
    (by rintro _ ⟨v, hv, rfl⟩; exact pushPlane_notMem d (hSsub hv))
    (mem_image_of_mem d.pushPlane hq) (mem_image_of_mem d.pushPlane (show _ ∈ S from hcorner)),
    pushPlane_box d x.1 hu, whiteAt_pushOut d x.1 hu hne1 hne2 hb]
  rfl

/-- The face of the marked point of a slot is that of the next slot along the face. -/
theorem whiteFace_edge (c : Fin C.numCrossings) (s : Fin 4) :
    d.whiteFace (C.edge (c, s + 1)) = d.whiteFace (c, s) := by
  obtain ⟨hu, -, h1, h2⟩ := cornerCoord_quadrant s
  have hq := box_mem_leftRegion d c hR hsupp s hu h1 h2
  rw [← whiteAt_pushPlane d hR hsupp hq,
    ← whiteAt_pushPlane d hR hsupp (x := C.edge (c, s + 1)) (leftRegion_edge_turn R c s ▸ hq)]

omit hR hsupp

variable {P : Diagram.PD} {o : P.Orientation} {V : (P.toLinkDiagram o).Visits L.toPeriodOne}

/-- **One face for the slots with one face on the left.** -/
theorem whiteFace_eq_of_leftFace_eq (hc : P.IsConnected) (d : Drawing L F V)
    {x y : Fin (P.toLinkDiagram o).numCrossings × Fin 4}
    (h : (P.toLinkDiagram o).leftFace Finset.univ x = (P.toLinkDiagram o).leftFace Finset.univ y) :
    d.whiteFace x = d.whiteFace y := by
  have hn : P.numCrossings ≠ 0 := fun h0 => Fin.elim0 (h0 ▸ (show Fin P.numCrossings from x.1))
  obtain ⟨R, hR, hsupp⟩ := exists_realisation fun i => exists_comp_eq_of_isConnected hc hn V i
  let r : Fin (P.toLinkDiagram o).numCrossings × Fin 4 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun z => d.whiteFace (z.1, z.2 - 1)
  have key : (P.toLinkDiagram o).faceGlueSetoid Finset.univ ≤ Setoid.ker r := by
    refine Setoid.eqvGen_le ?_
    rintro u v (rfl | ⟨c, hc', -, -⟩)
    · show d.whiteFace (u.1, u.2 - 1) = d.whiteFace ((((P.toLinkDiagram o).edge u).1,
        ((P.toLinkDiagram o).edge u).2 + 1 - 1) : _ × Fin 4)
      rw [add_sub_cancel_right, Prod.mk.eta]
      have := whiteFace_edge d hR hsupp u.1 (u.2 - 1)
      rw [sub_add_cancel, Prod.mk.eta] at this
      exact this.symm
    · exact absurd (Finset.mem_univ c) hc'
  have h' : r ((P.toLinkDiagram o).turn x) = r ((P.toLinkDiagram o).turn y) :=
    key (Quotient.exact h)
  simpa only [r, Canon.UnorientedDiagram.turn, add_sub_cancel_right, Prod.mk.eta] using h'

/-- **Every face has a marked point.** -/
theorem exists_mem_whiteFace (hc : P.IsConnected) (hn : P.numCrossings ≠ 0) (d : Drawing L F V)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ {q : EuclideanSpace ℝ (Fin 3) | q 2 = 0} \ F) :
    ∃ x, p ∈ d.whiteFace x := by
  obtain ⟨R, hR, hsupp⟩ := exists_realisation fun i => exists_comp_eq_of_isConnected hc hn V i
  set q := groundPoint p
  have hpq : planeHeightHomeomorph (q, (0 : ℝ)) = p := by
    rw [← hp.1]; exact planeHeightHomeomorph.apply_symm_apply p
  suffices h : ∃ x, whiteAt F q = d.whiteFace x by
    obtain ⟨x, hx⟩ := h
    refine ⟨x, hx ▸ ?_⟩
    rw [whiteAt, hpq]
    exact mem_connectedComponentIn hp
  have hregion : q ∉ groundPoint '' L.carrier → ∃ x, whiteAt F (d.pushPlane q) = d.whiteFace x :=
    fun hoff => by
      obtain ⟨x, hx⟩ := exists_mem_leftRegion R hn (p := equivRealProdCLM.symm q) fun h => by
        rw [hsupp, equivRealProdCLM.symm.injective.mem_set_image] at h
        exact hoff h
      exact ⟨x, whiteAt_pushPlane d hR hsupp hx⟩
  by_cases hbox : ∃ c, q ∈ d.box c '' square
  swap
  · by_cases hsh : q ∈ groundPoint '' L.carrier
    · refine absurd (d.surface_eq.symm.subset (Or.inl ?_)) hp.2
      obtain ⟨j, hj⟩ := mem_iUnion.1 (d.rims.symm.subset ⟨q, Or.inl ⟨hsh, fun h =>
        hbox (mem_iUnion.1 h)⟩, hpq⟩)
      exact mem_iUnion.2 ⟨j, image_subset_range _ _ hj⟩
    · obtain ⟨x, hx⟩ := hregion hsh
      rw [pushPlane_of_notMem d fun c h => hbox ⟨c, image_mono openSquare_subset h⟩] at hx
      exact ⟨x, hx⟩
  obtain ⟨c, u, hu, hcu⟩ := hbox
  rw [← hcu]
  by_cases hb : u ∈ underBand
  swap
  · have h12 : ¬(u.1 = 0 ∨ u.2 = 0) := by
      rintro (h | h) <;> exact hb ⟨by simp [h], abs_le.2
        (by constructor <;> linarith [hu.1.1, hu.1.2, hu.2.1, hu.2.2])⟩
    obtain ⟨x, hx⟩ := hregion (hcu ▸ fun h => h12 ((box_mem_shadow_iff d c hu).1 h))
    rw [← hcu, pushPlane_box d c hu, whiteAt_pushOut d c hu (not_or.1 h12).1 (not_or.1 h12).2 hb]
      at hx
    exact ⟨x, hx⟩
  set s := u.1 - u.2
  have hband : ∀ v ∈ Icc (0 : ℝ) 1, d.box c (bandBase s v) = q →
      (1 - v) * d.hi c s + v * d.lo c (-s) = 0 → False := fun v hv he hz =>
    hp.2 (d.surface_eq.symm.subset (Or.inr (mem_iUnion.2
      ⟨c, (s, v), ⟨abs_le.1 hb.2, hv⟩, by simp only [he, hz]; exact hpq⟩)))
  have hs0 : s ≠ 0 := by
    intro h0
    obtain ⟨e1, e2⟩ : u.1 = 0 ∧ u.2 = 0 := by
      have h12 : u.1 = u.2 := sub_eq_zero.1 h0
      have := hb.1
      rw [← h12] at this ⊢
      exact ⟨mul_self_eq_zero.1 (le_antisymm this (mul_self_nonneg _)),
        mul_self_eq_zero.1 (le_antisymm this (mul_self_nonneg _))⟩
    have hhi := d.hi_pos c 0 (by norm_num)
    have hlo := d.lo_neg c 0 (by norm_num)
    refine hband (d.hi c 0 / (d.hi c 0 - d.lo c 0)) ⟨div_nonneg hhi.le (by linarith),
      by rw [div_le_one (by linarith)]; linarith⟩ ?_ ?_
    · rw [← hcu]
      congr 1
      ext <;> simp [bandBase, h0, e1, e2]
    · rw [h0, neg_zero, one_sub_div (show d.hi c 0 - d.lo c 0 ≠ 0 by linarith)]
      ring
  obtain ⟨v, hv, hvu⟩ := exists_bandBase_eq hb hs0
  have hs1 : s ∈ Ioo (-1 : ℝ) 1 := by
    refine abs_lt.1 (hb.2.lt_of_ne fun h => ?_)
    have hsE : s = 1 ∨ s = -1 := (abs_eq zero_le_one).1 h
    refine hband v hv (by rw [hvu, hcu]) ?_
    rcases hsE with e | e <;> simp [e, d.hi_end, d.lo_end]
  have hz : (1 - v) * d.hi c s + v * d.lo c (-s) ≠ 0 := fun h => hband v hv (by rw [hvu, hcu]) h
  have hhi := d.hi_pos c s hs1
  have hlo := d.lo_neg c (-s) ⟨by linarith [hs1.2], by linarith [hs1.1]⟩
  -- along the band to an arm and into a quadrant between two bands
  have hcurve : Continuous fun w : ℝ => d.box c (bandBase s w) := by
    have := d.continuous_box c
    unfold bandBase
    fun_prop
  set σ : Fin 4 := if 0 < s then 1 else 3
  obtain ⟨T, hT, hTb, hTu⟩ : ∃ T ∈ Icc (0 : ℝ) 1, (T = 0 ∨ T = 1) ∧
      whiteAt F (d.box c u) = whiteAt F (d.box c (bandBase s T)) := by
    rcases lt_or_gt_of_ne hz with h | h
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inr rfl, hvu ▸ whiteAt_eq_of_mem
        (isPreconnected_Icc.image _ hcurve.continuousOn) ?_
        (mem_image_of_mem _ (show v ∈ Icc v 1 from ⟨le_rfl, hv.2⟩))
        (mem_image_of_mem _ (show (1 : ℝ) ∈ Icc v 1 from ⟨hv.2, le_rfl⟩))⟩
      rintro _ ⟨w, hw, rfl⟩
      exact bandBase_notMem d c hs1 hs0 ⟨hv.1.trans hw.1, hw.2⟩ (by nlinarith [hw.1])
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl rfl, hvu ▸ whiteAt_eq_of_mem
        (isPreconnected_Icc.image _ hcurve.continuousOn) ?_
        (mem_image_of_mem _ (show v ∈ Icc 0 v from ⟨hv.1, le_rfl⟩))
        (mem_image_of_mem _ (show (0 : ℝ) ∈ Icc 0 v from ⟨le_rfl, hv.1⟩))⟩
      rintro _ ⟨w, hw, rfl⟩
      exact bandBase_notMem d c hs1 hs0 ⟨hw.1, hw.2.trans hv.2⟩ (by nlinarith [hw.2])
  refine ⟨(c, if T = 0 then σ else if 0 < s then 3 else 1), ?_⟩
  rw [hTu]
  set τ : Fin 4 := if T = 0 then σ else if 0 < s then 3 else 1
  show _ = whiteAt F (d.box c (cornerCoord τ))
  refine whiteAt_eq_of_mem (S := d.box c '' segment ℝ (bandBase s T) (cornerCoord τ))
    ((convex_segment _ _).isPreconnected.image _ (d.continuous_box c).continuousOn) ?_
    (mem_image_of_mem _ (left_mem_segment ℝ _ _)) (mem_image_of_mem _ (right_mem_segment ℝ _ _))
  rintro _ ⟨w, hw, rfl⟩
  by_cases hwT : w = bandBase s T
  · subst hwT
    refine bandBase_notMem d c hs1 hs0 hT ?_
    rcases hTb with rfl | rfl <;> simp [hhi.ne', hlo.ne]
  refine box_notMem d c (((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset
    (bandBase_mem_square (Ioo_subset_Icc_self hs1) hT) (cornerCoord_quadrant τ).1 hw) fun hle => ?_
  obtain ⟨a, b, ha, hb', hab, rfl⟩ := hw
  have hb0 : 0 < b := hb'.lt_of_ne fun h => hwT (by rw [← h, show a = 1 by linarith]; simp)
  have h1 := hle.1
  rcases hTb with rfl | rfl <;> rcases lt_or_gt_of_ne hs0 with h | h <;>
    simp [τ, σ, cornerCoord, bandBase, h, h.not_gt] at h1 <;>
    nlinarith [mul_pos hb0 hb0, mul_nonneg ha hb']

end SkeinStructure.StateSurface.Drawing
