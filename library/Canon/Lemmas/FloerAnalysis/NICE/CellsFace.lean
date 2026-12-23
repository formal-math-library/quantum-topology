/-
A region that is an open disc has a single boundary circuit.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsDarts
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Metrizable.Urysohn

/-!
# One boundary circuit for a disc region

An open disc has a connected end: outside every compact set it contains a connected annulus.
So open pieces that cover a disc region near its boundary and carry labels which agree where the
pieces meet all carry one label.  For a region of two crossing curve families the pieces are
small quarters and half discs at the points of the curves, labelled by the orbit of
`DartMap.next` of the corner or of the edge; hence all corners of a disc region form one orbit
and every side of its boundary lies on an edge of that orbit.

## Main results

* `FloerAnalysis.Cells.CurvePair.sameCycle_of_isDisc`: the corners of a disc region form one
  orbit.
* `FloerAnalysis.Cells.CurvePair.label_eq_face_of_isDisc`: its sides lie on edges of that orbit.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate Real

namespace FloerAnalysis.Cells

/-- An annulus in the plane is preconnected. -/
theorem isPreconnected_annulus {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
  have hsphere : IsPreconnected (sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _
  have h : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} =
      (fun p : ℝ × ℂ => p.1 • p.2) '' (Ioo r 1 ×ˢ sphere (0 : ℂ) 1) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have hz : ‖z‖ ≠ 0 := (hr.trans_lt h1).ne'
      exact ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨h1, h2⟩, mem_sphere_zero_iff_norm.2
        (norm_smul_inv_norm (norm_ne_zero_iff.1 hz))⟩, by simp [hz]⟩
    · rintro ⟨⟨t, u⟩, ⟨⟨h1, h2⟩, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      simp only [mem_ofPred_eq, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_pos (hr.trans_lt h1)]
      exact ⟨h1, h2⟩
  rw [h]
  exact (isPreconnected_Ioo.prod hsphere).image _ (by fun_prop)

/-- Open pieces of an open disc that cover it outside a compact set and none of which has its
closure in the disc carry one label, if pieces that meet have equal labels. -/
theorem label_eq_of_homeomorph_ball {S : Type*} [TopologicalSpace S] [T2Space S] {R : Set S}
    (e : R ≃ₜ ball (0 : ℂ) 1) {ι L : Type*} (P : ι → Set S) (hPo : ∀ i, IsOpen (P i))
    (hPR : ∀ i, P i ⊆ R) (hK : IsCompact (R \ ⋃ i, P i)) (hend : ∀ i, ¬ closure (P i) ⊆ R)
    (lab : ι → L) (hmeet : ∀ i j, (P i ∩ P j).Nonempty → lab i = lab j) (i j : ι) :
    lab i = lab j := by
  set g : R → ℂ := fun q => (e q : ℂ) with hg
  have hgc : Continuous g := continuous_subtype_val.comp e.continuous
  obtain ⟨r, ⟨hr0, hr1⟩, hKr⟩ : ∃ r ∈ Ioo (0 : ℝ) 1,
      ∀ q : R, (q : S) ∉ ⋃ i, P i → g q ∈ ball (0 : ℂ) r := by
    have hK' : IsCompact (g '' (Subtype.val ⁻¹' (R \ ⋃ i, P i))) := by
      refine IsCompact.image ?_ hgc
      rwa [Subtype.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_self_of_subset_right sdiff_subset]
    obtain ⟨r, hr, h⟩ := exists_pos_lt_subset_ball one_pos hK'.isClosed
      (show g '' (Subtype.val ⁻¹' (R \ ⋃ i, P i)) ⊆ ball 0 1 by
        rintro _ ⟨q, -, rfl⟩; exact (e q).2)
    exact ⟨r, hr, fun q hq => h ⟨q, ⟨q.2, hq⟩, rfl⟩⟩
  set A : Set S := Subtype.val '' (e.symm '' (Subtype.val ⁻¹' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}))
  have hA : IsPreconnected A := by
    refine IsPreconnected.image (IsPreconnected.image ?_ _ e.symm.continuous.continuousOn) _
      continuous_subtype_val.continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right fun z hz => mem_ball_zero_iff.2 hz.2]
    exact isPreconnected_annulus hr0.le
  have hmeetA : ∀ k, (A ∩ P k).Nonempty := by
    intro k
    by_contra hno
    set C : Set S := Subtype.val '' (e.symm '' (Subtype.val ⁻¹' closedBall (0 : ℂ) r))
    have hC : IsCompact C := by
      refine (IsCompact.image ?_ e.symm.continuous).image continuous_subtype_val
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_self_of_subset_right (closedBall_subset_ball hr1)]
      exact isCompact_closedBall _ _
    have hsub : P k ⊆ C := by
      intro q hq
      refine ⟨⟨q, hPR k hq⟩, ⟨e ⟨q, hPR k hq⟩, ?_, e.symm_apply_apply _⟩, rfl⟩
      rw [mem_preimage, mem_closedBall_zero_iff]
      by_contra hlt
      exact hno ⟨q, ⟨⟨q, hPR k hq⟩, ⟨e ⟨q, hPR k hq⟩,
        ⟨not_le.1 hlt, mem_ball_zero_iff.1 (e _).2⟩, e.symm_apply_apply _⟩, rfl⟩, hq⟩
    exact hend k ((closure_minimal hsub hC.isClosed).trans (Subtype.coe_image_subset _ _))
  by_contra hij
  obtain ⟨q, -, h1, h2⟩ := hA (⋃ (k) (_ : lab k = lab i), P k) (⋃ (k) (_ : lab k ≠ lab i), P k)
    (isOpen_iUnion fun k => isOpen_iUnion fun _ => hPo k)
    (isOpen_iUnion fun k => isOpen_iUnion fun _ => hPo k)
    (by
      rintro _ ⟨q, ⟨z, hz, rfl⟩, rfl⟩
      by_cases hq : ((e.symm z : R) : S) ∈ ⋃ k, P k
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hq
        by_cases hl : lab k = lab i
        · exact Or.inl (mem_iUnion₂.2 ⟨k, hl, hk⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨k, hl, hk⟩)
      · exfalso
        have h := hKr _ hq
        simp only [hg, mem_ball_zero_iff, e.apply_symm_apply] at h
        exact lt_asymm h hz.1)
    ((hmeetA i).mono (inter_subset_inter_right _ (subset_iUnion₂_of_subset i rfl subset_rfl)))
    ((hmeetA j).mono (inter_subset_inter_right _
      (subset_iUnion₂_of_subset j (Ne.symm hij) subset_rfl)))
  obtain ⟨k, hk, hqk⟩ := mem_iUnion₂.1 h1
  obtain ⟨l, hl, hql⟩ := mem_iUnion₂.1 h2
  exact hl ((hmeet l k ⟨q, hql, hqk⟩).trans hk)

/-- A point of one of the axes other than the origin points along one of the four directions. -/
theorem exists_eq_mul_dir {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (h0 : z ≠ 0)
    (hax : z.im = 0 ∨ z.re = 0) : ∃ (j : ZMod 4) (s : ℝ), 0 < s ∧ s < 1 ∧ z = (s : ℂ) * dir j := by
  rw [mem_ball_zero_iff] at hz
  have hre := (Complex.abs_re_le_norm z).trans_lt hz
  have him := (Complex.abs_im_le_norm z).trans_lt hz
  rw [abs_lt] at hre him
  rcases hax with h | h
  · have hne : z.re ≠ 0 := fun h' => h0 (Complex.ext h' h)
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨2, -z.re, by linarith, by linarith, by
        apply Complex.ext <;> simp [dir, show (2 : ZMod 4).val = 2 from rfl, h]⟩
    · exact ⟨0, z.re, h', hre.2, by apply Complex.ext <;> simp [dir, h]⟩
  · have hne : z.im ≠ 0 := fun h' => h0 (Complex.ext h h')
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨3, -z.im, by linarith, by linarith, by
        apply Complex.ext <;> simp [dir, show (3 : ZMod 4).val = 3 from rfl, pow_succ, h]⟩
    · exact ⟨1, z.im, h', him.2, by
        apply Complex.ext <;> simp [dir, show (1 : ZMod 4).val = 1 from rfl, h]⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

namespace CurvePair

variable (P : CurvePair S d)

variable [RiemannSurface S]

/-- The orbit of a corner under `next`. -/
def face (e : P.Dart) : Set P.Dart := {a | P.dartMap.next.SameCycle e a}

/-- Corners of one orbit have the same orbit. -/
theorem face_eq_face_iff {e e' : P.Dart} :
    P.face e = P.face e' ↔ P.dartMap.next.SameCycle e e' :=
  ⟨fun h => (h.symm ▸ Equiv.Perm.SameCycle.refl _ _ : e' ∈ P.face e), fun h =>
    Set.ext fun _ => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩⟩

/-- The dart `e` covers the side `v` of the point at the angle `θ` of the curve `i` of the
family `c`: its edge passes there in the direction with that side on its left. -/
def Covers (e : P.Dart) (c : Bool) (i : Fin d) (θ : ℝ) (v : Bool) : Prop :=
  P.family e = c ∧ P.forward e = v ∧ P.curveIndex e = i ∧
    ∃ u ∈ Ioo 0 (P.len e), Circle.exp (P.angleOf e + sgn v * u) = Circle.exp θ

variable {P}

/-- A side is covered by at most one dart. -/
theorem Covers.unique {e e' : P.Dart} {c : Bool} {i : Fin d} {θ : ℝ} {v : Bool}
    (h : P.Covers e c i θ v) (h' : P.Covers e' c i θ v) : e = e' := by
  have key : ∀ a : P.Dart, P.Covers a c i θ v → P.path c i (θ - sgn v * P.gap c i θ (!v)) = a.1 := by
    rintro a ⟨rfl, rfl, rfl, u, hu, he⟩
    have hshift : ∀ w, P.path (P.family a) (P.curveIndex a) (θ + sgn (!P.forward a) * w) =
        P.path (P.family a) (P.curveIndex a) (P.angleOf a + sgn (P.forward a) * (u - w)) :=
      fun w => by
        refine P.path_congr ?_
        rw [Circle.exp_add, ← he, ← Circle.exp_add, sgn_not]
        congr 1
        ring
    have hgap : P.gap (P.family a) (P.curveIndex a) θ (!P.forward a) = u := by
      refine P.gap_eq_of hu.1 ?_ fun w hw => ?_
      · rw [hshift]; simp [P.path_angleOf]
      · rw [hshift]
        exact (P.len_spec a).2.2 _ ⟨by linarith [hw.2], by linarith [hw.1, hu.2]⟩
    have := hshift u
    rw [sub_self, mul_zero, add_zero, P.path_angleOf] at this
    rw [hgap, sub_eq_add_neg, ← neg_mul, ← sgn_not]
    exact this
  exact P.dart_ext ((key e h).symm.trans (key e' h')) (h.1.trans h'.1.symm)
    (h.2.1.trans h'.2.1.symm)

/-- A cover moves along an interval without crossings. -/
theorem Covers.move {e : P.Dart} {c : Bool} {i : Fin d} {θ φ : ℝ} {v : Bool}
    (h : P.Covers e c i θ v) (hfree : ∀ x ∈ uIcc θ φ, P.path c i x ∉ P.crossings) :
    P.Covers e c i φ v := by
  obtain ⟨rfl, rfl, rfl, u, hu, he⟩ := h
  refine ⟨rfl, rfl, rfl, u + sgn (P.forward e) * (φ - θ), ?_, ?_⟩
  · have key : ∀ w, sgn (P.forward e) * (θ - θ) ≤ 0 → P.path (P.family e) (P.curveIndex e)
        (θ + sgn (P.forward e) * (w - u)) =
        P.path (P.family e) (P.curveIndex e) (P.angleOf e + sgn (P.forward e) * w) := fun w _ => by
      refine P.path_congr ?_
      rw [Circle.exp_add, ← he, ← Circle.exp_add]
      congr 1
      ring
    have hin : ∀ w ∈ uIcc u (u + sgn (P.forward e) * (φ - θ)),
        P.path (P.family e) (P.curveIndex e)
          (P.angleOf e + sgn (P.forward e) * w) ∉ P.crossings := fun w hw => by
      rw [← key w (by simp)]
      refine hfree _ ?_
      rcases Bool.eq_false_or_eq_true (P.forward e) with hf | hf <;>
        simp only [hf, sgn_true, sgn_false, one_mul, neg_one_mul, mem_uIcc] at hw ⊢ <;>
          rcases hw with hw | hw <;>
            first
              | exact Or.inl ⟨by linarith, by linarith⟩
              | exact Or.inr ⟨by linarith, by linarith⟩
    constructor
    · by_contra hle
      refine hin 0 (mem_uIcc.2 (Or.inr ⟨not_lt.1 hle, hu.1.le⟩)) ?_
      simp [P.path_angleOf]
    · by_contra hle
      exact hin (P.len e) (mem_uIcc.2 (Or.inl ⟨hu.2.le, not_lt.1 hle⟩)) (P.len_spec e).2.1
  · rw [mul_add, ← mul_assoc, sgn_mul_self, one_mul, ← add_assoc, Circle.exp_add, he,
      ← Circle.exp_add, add_sub_cancel]

variable (P)

/-- The orbit of the edge on the side `v` at the angle `θ` of the curve `i` of the family `c`;
empty on a curve without crossings. -/
def label (c : Bool) (i : Fin d) (θ : ℝ) (v : Bool) : Set P.Dart :=
  {a | ∃ e, P.Covers e c i θ v ∧ a ∈ P.face e}

variable {P}

/-- The orbit of a side is that of its cover. -/
theorem Covers.label_eq {e : P.Dart} {c : Bool} {i : Fin d} {θ : ℝ} {v : Bool}
    (h : P.Covers e c i θ v) : P.label c i θ v = P.face e :=
  Set.ext fun _ => ⟨fun ⟨_, he', ha⟩ => he'.unique h ▸ ha, fun ha => ⟨e, h, ha⟩⟩

variable (P)

/-- Labels are constant along intervals without crossings. -/
theorem label_eq_of_forall {c : Bool} {i : Fin d} {θ φ : ℝ}
    (hfree : ∀ x ∈ uIcc θ φ, P.path c i x ∉ P.crossings) (v : Bool) :
    P.label c i θ v = P.label c i φ v :=
  Set.ext fun _ => ⟨fun ⟨e, he, ha⟩ => ⟨e, he.move hfree, ha⟩,
    fun ⟨e, he, ha⟩ => ⟨e, he.move (by rwa [uIcc_comm]), ha⟩⟩

/-- The two sides of an edge carry the orbits of the two adjacent corners. -/
theorem label_edge (e : P.Dart) {u : ℝ} (hu : u ∈ Ioo 0 (P.len e)) (v : Bool) :
    P.label (P.family e) (P.curveIndex e) (P.angleOf e + sgn (P.forward e) * u) v =
      P.face (if v = P.forward e then e else (e.1, e.2 - 1)) := by
  split_ifs with hv
  · subst hv
    exact Covers.label_eq ⟨rfl, rfl, rfl, u, hu, rfl⟩
  · obtain rfl : v = !P.forward e := Bool.eq_not.2 hv
    obtain ⟨hc, hw, hi, he⟩ := P.flipDart_spec e
    have hcov : P.Covers (P.flipDart e) (P.family e) (P.curveIndex e)
        (P.angleOf e + sgn (P.forward e) * u) (!P.forward e) := by
      refine ⟨hc, hw, hi, P.len e - u, ⟨by linarith [hu.2], ?_⟩, ?_⟩
      · rw [P.len_flipDart]; linarith [hu.1]
      · rw [Circle.exp_add, he, ← Circle.exp_add, farAngle, sgn_not]
        congr 1
        ring
    rw [hcov.label_eq, P.face_eq_face_iff]
    refine ⟨1, ?_⟩
    rw [zpow_one, P.dartMap_next, P.flipDart_flipDart]

/-- No crossing lies on an axis of a frame but its centre. -/
theorem radius_le_len (e : P.Dart) : (P.frame e.1).radius ≤ P.len e := by
  obtain ⟨hl, hmem, -⟩ := P.len_spec e
  set F := P.frame e.1
  by_contra hlt
  have hs0 : 0 < P.len e / F.radius := div_pos hl F.radius_pos
  have hs : |P.len e / F.radius| < 1 := by
    rw [abs_of_pos hs0, div_lt_one F.radius_pos]; exact not_le.1 hlt
  have hz : ((P.len e / F.radius : ℝ) : ℂ) * dir e.2 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa [dir] using hs
  have heq : F.chart.symm (((P.len e / F.radius : ℝ) : ℂ) * dir e.2) =
      P.path (P.family e) (P.curveIndex e) (P.farAngle e) := by
    rw [F.symm_dir e.2 _ hs, farAngle]
    refine congrArg (P.path _ _) ?_
    show P.angleOf e + F.radius * (sgn (P.forward e) * (P.len e / F.radius)) = _
    field_simp [F.radius_pos.ne']
  rw [← heq] at hmem
  obtain ⟨h1, h2⟩ := F.mem_union_iff _ hz
  have h0 : ((P.len e / F.radius : ℝ) : ℂ) * dir e.2 = 0 :=
    Complex.ext (h2.1 hmem.2) (h1.1 hmem.1)
  simp [dir, hl.ne', F.radius_pos.ne'] at h0

omit [RiemannSurface S] in
/-- The side `v` of the real axis of the unit disc. -/
theorem isOpen_halfDisc (v : Bool) :
    IsOpen {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ 0 < sgn v * z.im} :=
  isOpen_ball.inter (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) (g := fun z : ℂ => sgn v * z.im)
    continuous_const (by fun_prop))

omit [RiemannSurface S] in
/-- A side of the real axis in the unit disc is convex. -/
theorem convex_halfDisc (v : Bool) :
    Convex ℝ {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ 0 < sgn v * z.im} :=
  (convex_ball 0 1).inter (convex_halfSpace_gt
    (IsLinearMap.mk (fun x y => by simp [mul_add]) (fun a x => by simp; ring)) (0 : ℝ))

/-- A star at a point of the curves: a chart whose disc is cut by the curves into pieces, each
with the orbit of the edges or of the corner beside it. -/
structure Star (y : S) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph S ℂ
  /-- The pieces with their orbits. -/
  pieces : Set (Set ℂ × Set P.Dart)
  target_eq : chart.target = ball 0 1
  symm_zero : chart.symm 0 = y
  isOpen_fst : ∀ p ∈ pieces, IsOpen p.1
  convex_fst : ∀ p ∈ pieces, Convex ℝ p.1
  subset_ball : ∀ p ∈ pieces, p.1 ⊆ ball 0 1
  zero_mem_closure : ∀ p ∈ pieces, (0 : ℂ) ∈ closure p.1
  disjoint : ∀ p ∈ pieces, ∀ q ∈ pieces, (p.1 ∩ q.1).Nonempty → p = q
  mem_off_iff : ∀ z ∈ ball (0 : ℂ) 1, chart.symm z ∈ P.off ↔ ∃ p ∈ pieces, z ∈ p.1
  eq_of_mem_crossings : ∀ q ∈ chart.source ∩ P.crossings, q = y
  exists_side : ∀ c i θ v, P.path c i θ ∈ chart.source → P.path c i θ ∉ P.crossings →
    ∃ p ∈ pieces, p.2 = P.label c i θ v ∧
      ∀ᶠ ε in 𝓝[>] 0, sidePoint (P.curve c i) θ (sgn v * ε) ∈ chart.symm '' p.1
  side_of_not_crossing : y ∉ P.crossings → ∀ p ∈ pieces, ∃ c i θ v, P.path c i θ = y ∧
    p.2 = P.label c i θ v ∧
      ∀ᶠ ε in 𝓝[>] 0, sidePoint (P.curve c i) θ (sgn v * ε) ∈ chart.symm '' p.1

omit [RiemannSurface S] in
/-- Side points only depend on the point of the curve. -/
theorem sidePoint_congr {c : Bool} {i : Fin d} {θ φ : ℝ} (h : Circle.exp θ = Circle.exp φ)
    (ε : ℝ) : sidePoint (P.curve c i) θ ε = sidePoint (P.curve c i) φ ε := by
  simp [sidePoint, h]

/-- The star at a crossing: its four quarters with their orbits. -/
def crossingStar (p : P.Crossing) : P.Star (p : S) where
  chart := (P.frame p).chart
  pieces := range fun j : ZMod 4 => (sector j, P.face (p, j))
  target_eq := (P.frame p).target_eq
  symm_zero := (P.frame p).symm_zero
  isOpen_fst := by
    rintro _ ⟨j, rfl⟩
    exact (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) (g := fun z : ℂ => (z * (-Complex.I) ^ j.val).re)
          continuous_const (by fun_prop)).inter
        (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) (g := fun z : ℂ => (z * (-Complex.I) ^ j.val).im)
          continuous_const (by fun_prop)))
  convex_fst := by rintro _ ⟨j, rfl⟩; exact Manifold3.convex_sector j
  subset_ball := by rintro _ ⟨j, rfl⟩; exact Manifold3.sector_subset_ball j
  zero_mem_closure := by
    rintro _ ⟨j, rfl⟩
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨z, hz, hzr⟩ := Manifold3.exists_mem_sector_inter_ball j hr
    exact ⟨z, hrN hzr, hz⟩
  disjoint := by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ ⟨z, hz, hz'⟩
    rw [Manifold3.sector_eq_of_mem hz hz']
  mem_off_iff := fun z hz => by
    obtain ⟨h1, h2⟩ := (P.frame p).mem_union_iff z hz
    rw [P.mem_off_iff, Bool.forall_bool, h1, h2]
    simp only [Prod.exists, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨him, hre⟩
      obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz) hre him
      exact ⟨_, _, ⟨j, rfl, rfl⟩, hj⟩
    · rintro ⟨_, _, ⟨j, rfl, rfl⟩, hj⟩
      exact ⟨Manifold3.im_ne_zero_of_mem_sector hj, Manifold3.re_ne_zero_of_mem_sector hj⟩
  eq_of_mem_crossings := by
    rintro q ⟨hq, hqc⟩
    have hz := (P.frame p).target_eq ▸ (P.frame p).chart.map_source hq
    have hsym := (P.frame p).chart.left_inv hq
    rw [← hsym] at hqc ⊢
    obtain ⟨h1, h2⟩ := (P.frame p).mem_union_iff _ hz
    have : (P.frame p).chart q = 0 := Complex.ext (h2.1 hqc.2) (h1.1 hqc.1)
    rw [this, (P.frame p).symm_zero]
  exists_side := fun c i θ v hq hnc => by
    set F := P.frame p
    have hz := F.target_eq ▸ F.chart.map_source hq
    have hsym := F.chart.left_inv hq
    set z := F.chart (P.path c i θ)
    have h0 : z ≠ 0 := fun h => hnc (by rw [← hsym, h, F.symm_zero]; exact p.2)
    obtain ⟨h1, h2⟩ := F.mem_union_iff z hz
    obtain ⟨j, s, hs0, hs1, hzs⟩ := exists_eq_mul_dir hz h0 (by
      have hu := P.path_mem_union c i θ
      rw [← hsym] at hu
      cases c
      exacts [Or.inl (h1.1 hu), Or.inr (h2.1 hu)])
    have hs : |s| < 1 := by rwa [abs_of_pos hs0]
    set u := F.radius * s
    have hu : u ∈ Ioo 0 F.radius :=
      ⟨mul_pos F.radius_pos hs0, mul_lt_of_lt_one_right F.radius_pos hs1⟩
    have hpt : P.path c i θ = P.path (P.family (p, j)) (P.curveIndex (p, j))
        (P.angleOf (p, j) + sgn (P.forward (p, j)) * u) := by
      rw [← hsym, hzs, F.symm_dir j s hs]
      refine congrArg (P.path _ _) ?_
      show F.angle (endFamily j) + F.radius * (sgn (endForward F.sign j) * s) =
        F.angle (endFamily j) + sgn (endForward F.sign j) * (F.radius * s)
      ring
    obtain rfl : c = P.family (p, j) := by
      by_contra hne
      refine hnc (P.path_mem_crossings_iff.2 ?_)
      rw [hpt, ← Bool.eq_not.2 (Ne.symm hne)]
      exact P.path_mem_union _ _ _
    obtain ⟨rfl, hexp⟩ := P.eq_of_path_eq hpt
    refine ⟨_, ⟨(if v = P.forward (p, j) then j else j - 1), rfl⟩, ?_, ?_⟩
    · have hlen : u ∈ Ioo 0 (P.len (p, j)) := ⟨hu.1, hu.2.trans_le (P.radius_le_len (p, j))⟩
      have hl := P.label_edge (p, j) hlen v
      have hc : P.label (P.family (p, j)) (P.curveIndex (p, j)) θ v =
          P.label (P.family (p, j)) (P.curveIndex (p, j))
            (P.angleOf (p, j) + sgn (P.forward (p, j)) * u) v := by
        simp only [label, Covers, hexp]
      rw [hc, hl]
      split_ifs <;> rfl
    · filter_upwards [P.eventually_mem_quarter (p, j) hu v] with ε hε
      rw [P.sidePoint_congr hexp]
      by_cases hv : v = P.forward (p, j)
      · rw [if_pos hv] at hε ⊢; exact hε
      · rw [if_neg hv] at hε ⊢; exact hε
  side_of_not_crossing := fun h => absurd p.2 h

/-- There is a star at every point of one curve off the other family. -/
theorem nonempty_edgeStar {c : Bool} {i : Fin d} {θ : ℝ} (h : P.path c i θ ∉ P.crossings) :
    Nonempty (P.Star (P.path c i θ)) := by
  obtain ⟨χ, ρ, hρ, hχ, htgt, h0, hax, hmem⟩ :=
    P.exists_edge_chart (mt P.path_mem_crossings_iff.2 h)
  set H : Bool → Set ℂ := fun v => {z | z ∈ ball (0 : ℂ) 1 ∧ 0 < sgn v * z.im} with hH
  have hfree : ∀ s : ℝ, |s| < 1 → P.path c i (θ + ρ * s) ∉ P.crossings := fun s hs => by
    rw [P.path_mem_crossings_iff, ← hax s hs]
    exact (hmem _ (by simpa using hs)).2
  have hside : ∀ (v : Bool) (s : ℝ), |s| < 1 →
      P.label c i θ v = P.label c i (θ + ρ * s) v ∧
        ∀ᶠ ε in 𝓝[>] 0, sidePoint (P.curve c i) (θ + ρ * s) (sgn v * ε) ∈ χ.symm '' H v :=
    fun v s hs => by
      refine ⟨P.label_eq_of_forall (fun x hx => ?_) v, ?_⟩
      · have hx' : |(x - θ) / ρ| < 1 := by
          rw [abs_div, abs_of_pos hρ, div_lt_one hρ]
          have := abs_sub_left_of_mem_uIcc hx
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ] at this
          nlinarith
        convert hfree _ hx' using 3
        field_simp
        ring
      · filter_upwards [P.eventually_side_of_axis hχ htgt (u := 1) norm_one hρ.ne'
          (fun t ht => by rw [mul_one]; exact hax t ht) hs v] with ε ⟨z, hz, hzq, hzpos⟩
        refine ⟨z, ⟨hz, ?_⟩, hzq⟩
        rw [map_one, one_mul, mul_right_comm] at hzpos
        exact pos_of_mul_pos_left hzpos (inv_pos.2 hρ).le
  refine ⟨{
    chart := χ
    pieces := range fun v => (H v, P.label c i θ v)
    target_eq := htgt
    symm_zero := h0
    isOpen_fst := by rintro _ ⟨v, rfl⟩; exact isOpen_halfDisc v
    convex_fst := by rintro _ ⟨v, rfl⟩; exact convex_halfDisc v
    subset_ball := by rintro _ ⟨v, rfl⟩; exact sep_subset _ _
    zero_mem_closure := ?_
    disjoint := ?_
    mem_off_iff := fun z hz => ?_
    eq_of_mem_crossings := ?_
    exists_side := fun c' i' θ' v hq hnc => ?_
    side_of_not_crossing := ?_ }⟩
  · rintro _ ⟨v, rfl⟩
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨(sgn v * (min r 1 / 2) : ℝ) * Complex.I, hrN ?_, ?_, ?_⟩
    all_goals
      have h1 : 0 < min r 1 := lt_min hr one_pos
      have h2 := min_le_left r 1
      have h3 := min_le_right r 1
      cases v <;> simp [abs_of_pos h1] <;> linarith
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ ⟨z, hz, hz'⟩
    obtain rfl : v = w := by
      cases v <;> cases w <;> first | rfl | (exfalso; simp [hH] at hz hz'; linarith [hz.2, hz'.2])
    rfl
  · obtain ⟨h1, h2⟩ := hmem z hz
    have : χ.symm z ∈ P.off ↔ z.im ≠ 0 := by
      rw [P.mem_off_iff, Bool.forall_bool]
      cases c <;> simp_all
    rw [this]
    constructor
    · intro him
      obtain ⟨v, hv⟩ := exists_sgn_mul_pos him
      exact ⟨_, ⟨v, rfl⟩, hz, hv⟩
    · rintro ⟨_, ⟨v, rfl⟩, -, hv⟩ h3
      simp [h3] at hv
  · rintro q ⟨hq, hqc⟩
    exfalso
    have hz := htgt ▸ χ.map_source hq
    refine (hmem _ hz).2 ?_
    rw [χ.left_inv hq]
    cases c
    exacts [hqc.2, hqc.1]
  · have hz := htgt ▸ χ.map_source hq
    have hsym := χ.left_inv hq
    set z := χ (P.path c' i' θ')
    obtain rfl : c' = c := by
      by_contra hne
      refine (hmem z hz).2 ?_
      rw [hsym, ← Bool.eq_not.2 hne]
      exact P.path_mem_union _ _ _
    have him : z.im = 0 := (hmem z hz).1.1 (hsym.symm ▸ P.path_mem_union _ _ _)
    have hre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
    have hzz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hzz, hax _ hre] at hsym
    obtain ⟨rfl, hexp⟩ := P.eq_of_path_eq hsym
    obtain ⟨hl, hev⟩ := hside v z.re hre
    refine ⟨_, ⟨v, rfl⟩, hl.trans (by simp only [label, Covers, hexp]), hev.mono fun ε hε => ?_⟩
    rwa [← P.sidePoint_congr hexp]
  · rintro - _ ⟨v, rfl⟩
    refine ⟨c, i, θ, v, rfl, rfl, ?_⟩
    simpa using (hside v 0 (by simp)).2

/-- Every point of the curves has a star. -/
theorem nonempty_star {y : S} (hy : y ∈ P.union false ∪ P.union true) : Nonempty (P.Star y) := by
  by_cases hc : y ∈ P.crossings
  · exact ⟨P.crossingStar ⟨y, hc⟩⟩
  · obtain ⟨c, hy'⟩ : ∃ c, y ∈ P.union c := by
      rcases hy with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    obtain ⟨i, θ, rfl⟩ := P.exists_path_eq hy'
    exact P.nonempty_edgeStar hc

/-- The chosen star at a point of the curves, the four quarters at a crossing. -/
def star (y : ↥(P.union false ∪ P.union true)) : P.Star (y : S) :=
  open Classical in
  if h : (y : S) ∈ P.crossings then P.crossingStar ⟨y, h⟩ else (P.nonempty_star y.2).some

/-- The star at a crossing is the crossing star. -/
theorem star_pieces_of_crossing {p : P.Crossing} :
    (P.star ⟨(p : S), Or.inl p.2.1⟩).pieces = (P.crossingStar p).pieces ∧
      (P.star ⟨(p : S), Or.inl p.2.1⟩).chart = (P.crossingStar p).chart := by
  simp [star, p.2]

variable {P}

/-- The disc is the target of a star. -/
theorem Star.mem_target {y : S} (T : P.Star y) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    z ∈ T.chart.target :=
  T.target_eq.symm ▸ hz

/-- The point of a star lies in its chart. -/
theorem Star.mem_source {y : S} (T : P.Star y) : y ∈ T.chart.source :=
  mem_of_eq_of_mem T.symm_zero.symm (T.chart.map_target (by simp [T.target_eq]))

/-- The point of a star is the centre of its chart. -/
theorem Star.chart_apply {y : S} (T : P.Star y) : T.chart y = 0 :=
  (congrArg T.chart T.symm_zero).symm.trans (T.chart.right_inv (by simp [T.target_eq]))

variable (P)

/-- A point of the boundary of a region lies on a curve. -/
theorem mem_union_of_mem_closure_regionOf {x q : S} (hq : q ∈ closure (P.regionOf x))
    (hq' : q ∉ P.regionOf x) : q ∈ P.union false ∪ P.union true := by
  have := ChartedSpace.locallyConnectedSpace ℂ S
  by_contra hno
  have hoff : q ∈ P.off := hno
  obtain ⟨r, hr, hrx⟩ := mem_closure_iff.1 hq _ (P.isOpen_off.connectedComponentIn)
    (mem_connectedComponentIn hoff)
  refine hq' ?_
  rw [regionOf, connectedComponentIn_eq hrx, ← connectedComponentIn_eq hr]
  exact mem_connectedComponentIn hoff

/-- A region is open. -/
theorem isOpen_regionOf (x : S) : IsOpen (P.regionOf x) :=
  have := ChartedSpace.locallyConnectedSpace ℂ S
  P.isOpen_off.connectedComponentIn

/-- All the ways into a disc region from the curves have one orbit: there is one orbit such
that every corner of the region is in it and every side of the region has it as label. -/
theorem exists_label_of_isDisc [CompactSpace S] {x : S}
    (hR : Nonempty (P.regionOf x ≃ₜ ball (0 : ℂ) 1)) :
    ∃ F : Set P.Dart, (∀ e, P.cornerRegion e = P.regionOf x → P.face e = F) ∧
      ∀ c i θ v, P.path c i θ ∉ P.crossings → P.side c i θ v = P.regionOf x →
        P.label c i θ v = F := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  let _ := TopologicalSpace.metrizableSpaceMetric S
  set R := P.regionOf x with hRdef
  set G := P.union false ∪ P.union true
  have hr : ∀ y : ↥G, ∃ r > 0, ball (y : S) r ⊆ (P.star y).chart.source := fun y =>
    Metric.isOpen_iff.1 (P.star y).chart.open_source _ (P.star y).mem_source
  choose r hr0 hr using hr
  have hδ : ∀ y : ↥G, ∃ δ ∈ Ioc (0 : ℝ) 1,
      MapsTo (P.star y).chart.symm (ball 0 δ) (ball (y : S) (r y / 3)) := fun y => by
    have hcont := (P.star y).chart.continuousAt_symm
      (show (0 : ℂ) ∈ _ by simp [(P.star y).target_eq])
    have hN : (P.star y).chart.symm ⁻¹' ball (y : S) (r y / 3) ∈ 𝓝 (0 : ℂ) :=
      hcont.preimage_mem_nhds (isOpen_ball.mem_nhds (by simp [(P.star y).symm_zero, hr0 y]))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hN
    exact ⟨min δ 1, ⟨lt_min hδ one_pos, min_le_right _ _⟩,
      fun z hz => hsub (ball_subset_ball (min_le_left _ _) hz)⟩
  choose δ hδ hmaps using hδ
  set piece : (y : ↥G) → Set ℂ × Set P.Dart → Set S := fun y p =>
    (P.star y).chart.symm '' (p.1 ∩ ball 0 (δ y)) with hpiece
  have hpre : ∀ y, ∀ p ∈ (P.star y).pieces,
      IsPreconnected (piece y p) ∧ piece y p ⊆ P.off ∧ IsOpen (piece y p) ∧
        (y : S) ∈ closure (piece y p) := fun y p hp => by
    set T := P.star y
    have hsub : p.1 ∩ ball 0 (δ y) ⊆ T.chart.target := by
      rw [T.target_eq]; exact inter_subset_left.trans (T.subset_ball p hp)
    refine ⟨((T.convex_fst p hp).inter (convex_ball 0 _)).isPreconnected.image _
        (T.chart.continuousOn_symm.mono hsub), ?_,
      T.chart.isOpen_image_symm_of_subset_target ((T.isOpen_fst p hp).inter isOpen_ball) hsub, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (T.mem_off_iff z (T.subset_ball p hp hz.1)).2 ⟨p, hp, hz.1⟩
    · have h0 : (0 : ℂ) ∈ closure (p.1 ∩ ball 0 (δ y)) := by
        refine mem_closure_iff_nhds.2 fun N hN => ?_
        obtain ⟨z, hz, hzp⟩ := mem_closure_iff_nhds.1 (T.zero_mem_closure p hp) _
          (inter_mem hN (ball_mem_nhds 0 (hδ y).1))
        exact ⟨z, hz.1, hzp, hz.2⟩
      have hcont := T.chart.continuousAt_symm (show (0 : ℂ) ∈ _ by simp [T.target_eq])
      exact mem_of_eq_of_mem T.symm_zero.symm (mem_closure_image hcont h0)
  -- side points enter the pieces
  have hsideev : ∀ (y : ↥G) c i θ v, P.path c i θ = y → ∀ p ∈ (P.star y).pieces,
      (∀ᶠ ε in 𝓝[>] 0, sidePoint (P.curve c i) θ (sgn v * ε) ∈ (P.star y).chart.symm '' p.1) →
      ∀ᶠ ε in 𝓝[>] 0, sidePoint (P.curve c i) θ (sgn v * ε) ∈ piece y p := by
    intro y c i θ v hyθ p hp hev
    set T := P.star y
    have hcont : ContinuousAt T.chart (y : S) := T.chart.continuousAt T.mem_source
    have hlim := P.tendsto_sidePoint c i θ v
    rw [hyθ] at hlim
    have hy0 : T.chart y = 0 := T.chart_apply
    have hball := (hcont.tendsto.comp hlim).eventually
      (show ball (0 : ℂ) (δ y) ∈ 𝓝 (T.chart y) by rw [hy0]; exact ball_mem_nhds 0 (hδ y).1)
    filter_upwards [hev, hball] with ε ⟨z, hz, hze⟩ hb
    simp only [Function.comp_apply, ← hze,
      T.chart.right_inv (T.mem_target <| T.subset_ball p hp hz)] at hb
    exact ⟨z, ⟨hz, by simpa using hb⟩, hze⟩
  let ι := {k : ↥G × (Set ℂ × Set P.Dart) //
    k.2 ∈ (P.star k.1).pieces ∧ piece k.1 k.2 ⊆ R}
  have hmeet : ∀ k l : ι, (piece k.1.1 k.1.2 ∩ piece l.1.1 l.1.2).Nonempty →
      k.1.2.2 = l.1.2.2 := by
    suffices key : ∀ k l : ι, r l.1.1 ≤ r k.1.1 →
        (piece k.1.1 k.1.2 ∩ piece l.1.1 l.1.2).Nonempty → k.1.2.2 = l.1.2.2 by
      intro k l h
      rcases le_total (r l.1.1) (r k.1.1) with h' | h'
      exacts [key k l h' h, (key l k h' (inter_comm _ _ ▸ h)).symm]
    rintro ⟨⟨y, p⟩, hp, _⟩ ⟨⟨y', p'⟩, hp', _⟩ hle ⟨q, hq, hq'⟩
    dsimp only at hle hq hq' ⊢
    set T := P.star y
    have hqy : dist q (y : S) < r y / 3 := by
      obtain ⟨z, hz, rfl⟩ := hq; exact hmaps y hz.2
    have hball : ∀ q' ∈ piece y' p', dist q' (y' : S) < r y' / 3 := by
      rintro _ ⟨z, hz, rfl⟩; exact hmaps y' hz.2
    have hy' : (y' : S) ∈ T.chart.source := hr y (by
      rw [mem_ball]
      linarith [dist_triangle_left (y' : S) y q, hball q hq', hr0 y])
    have hsub : piece y' p' ⊆ T.chart.source := fun q' hq'' => hr y (by
      rw [mem_ball]
      linarith [dist_triangle4 q' (y' : S) q y, hball q' hq'', hball q hq', dist_comm q (y' : S)])
    have hin : piece y' p' ⊆ T.chart.symm '' p.1 := by
      obtain ⟨hc, hoff, -, -⟩ := hpre y' p' hp'
      have hcov : T.chart '' piece y' p' ⊆ p.1 ∪ ⋃ b ∈ T.pieces, ⋃ (_ : b ≠ p), b.1 := by
        rintro _ ⟨q', hq'', rfl⟩
        obtain ⟨b, hb, hzb⟩ := (T.mem_off_iff _ (T.target_eq ▸ T.chart.map_source (hsub hq''))).1
          (by rw [T.chart.left_inv (hsub hq'')]; exact hoff hq'')
        by_cases hbp : b = p
        · exact Or.inl (hbp ▸ hzb)
        · exact Or.inr (mem_iUnion₂.2 ⟨b, hb, mem_iUnion.2 ⟨hbp, hzb⟩⟩)
      have hconn := hc.image _ (T.chart.continuousOn.mono hsub)
      have hqp : T.chart q ∈ p.1 := by
        obtain ⟨z, hz, rfl⟩ := hq
        rw [T.chart.right_inv (T.mem_target <| T.subset_ball p hp hz.1)]
        exact hz.1
      have hall := hconn.subset_left_of_subset_union (T.isOpen_fst p hp)
        (isOpen_iUnion fun b => isOpen_iUnion fun hb => isOpen_iUnion fun _ => T.isOpen_fst b hb)
        (Set.disjoint_left.2 fun z hz hz' => by
          obtain ⟨b, hb, hz''⟩ := mem_iUnion₂.1 hz'
          obtain ⟨hbp, hzb⟩ := mem_iUnion.1 hz''
          exact hbp (T.disjoint b hb p hp ⟨z, hzb, hz⟩))
        hcov ⟨_, mem_image_of_mem _ hq', hqp⟩
      exact fun q' hq'' => ⟨_, hall (mem_image_of_mem _ hq''), T.chart.left_inv (hsub hq'')⟩
    by_cases hcr : (y' : S) ∈ P.crossings
    · obtain rfl : y' = y := Subtype.ext (T.eq_of_mem_crossings _ ⟨hy', hcr⟩)
      obtain ⟨z, hz, hzq⟩ := hin hq'
      obtain ⟨z', hz', hzq'⟩ := hq'
      obtain rfl := T.chart.symm.injOn (T.mem_target (T.subset_ball p hp hz))
        (T.mem_target (T.subset_ball p' hp' hz'.1)) (hzq.trans hzq'.symm)
      exact congrArg Prod.snd (T.disjoint p hp p' hp' ⟨z, hz, hz'.1⟩)
    · obtain ⟨c, i, θ, v, hθ, hlab, hev⟩ := (P.star y').side_of_not_crossing hcr p' hp'
      obtain ⟨b, hb, hbl, hbev⟩ := T.exists_side c i θ v (hθ.symm ▸ hy') (hθ.symm ▸ hcr)
      obtain ⟨ε, h1, z, hz, hze⟩ := ((hsideev y' c i θ v hθ p' hp' hev).and hbev).exists
      obtain ⟨z', hz', hze'⟩ := hin h1
      obtain rfl := T.chart.symm.injOn (T.mem_target (T.subset_ball b hb hz))
        (T.mem_target (T.subset_ball p hp hz')) (hze.trans hze'.symm)
      rw [hlab, ← hbl, T.disjoint p hp b hb ⟨z, hz', hz⟩]
  have hK : IsCompact (R \ ⋃ k : ι, piece k.1.1 k.1.2) := by
    set U := ⋃ y : ↥G, (P.star y).chart.symm '' ball 0 (δ y)
    have hU : IsOpen U := isOpen_iUnion fun y =>
      (P.star y).chart.isOpen_image_symm_of_subset_target isOpen_ball
        (by rw [(P.star y).target_eq]; exact ball_subset_ball (hδ y).2)
    have heq : R \ ⋃ k : ι, piece k.1.1 k.1.2 = closure R \ U := by
      ext q
      constructor
      · rintro ⟨hqR, hq⟩
        refine ⟨subset_closure hqR, fun hqU => hq ?_⟩
        obtain ⟨y, z, hz, rfl⟩ := mem_iUnion.1 hqU
        have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (hδ y).2 hz
        obtain ⟨p, hp, hzp⟩ :=
          ((P.star y).mem_off_iff z hz1).1 (connectedComponentIn_subset _ _ hqR)
        have hsub : piece y p ⊆ R := by
          rw [hRdef, regionOf, connectedComponentIn_eq hqR]
          exact (hpre y p hp).1.subset_connectedComponentIn ⟨z, ⟨hzp, hz⟩, rfl⟩ (hpre y p hp).2.1
        exact mem_iUnion.2 ⟨⟨(y, p), hp, hsub⟩, z, ⟨hzp, hz⟩, rfl⟩
      · rintro ⟨hq, hqU⟩
        refine ⟨by_contra fun hqR => hqU ?_, fun h => hqU ?_⟩
        · refine mem_iUnion.2 ⟨⟨q, P.mem_union_of_mem_closure_regionOf hq hqR⟩, 0, ?_,
            (P.star _).symm_zero⟩
          exact mem_ball_self (hδ _).1
        · obtain ⟨⟨⟨y, p⟩, hp, _⟩, z, hz, rfl⟩ := mem_iUnion.1 h
          exact mem_iUnion.2 ⟨y, z, hz.2, rfl⟩
    rw [heq]
    exact isClosed_closure.isCompact.diff hU
  have hend : ∀ k : ι, ¬ closure (piece k.1.1 k.1.2) ⊆ R := fun k hsub => by
    have := connectedComponentIn_subset _ _ (hsub (hpre _ _ k.2.1).2.2.2)
    exact this k.1.1.2
  obtain ⟨e₀⟩ := hR
  have hone : ∀ k l : ι, k.1.2.2 = l.1.2.2 := label_eq_of_homeomorph_ball e₀
    (fun k : ι => piece k.1.1 k.1.2) (fun k => (hpre _ _ k.2.1).2.2.1) (fun k => k.2.2) hK hend
    (fun k => k.1.2.2) hmeet
  -- corners and sides of the region give pieces in it
  have hcorner : ∀ e, P.cornerRegion e = R → ∃ k : ι, k.1.2.2 = P.face e := by
    intro e he
    obtain ⟨hpieces, hchart⟩ := P.star_pieces_of_crossing (p := e.1)
    refine ⟨⟨(⟨(e.1 : S), Or.inl e.1.2.1⟩, (sector e.2, P.face e)), ?_, ?_⟩, rfl⟩
    · rw [hpieces]; exact ⟨e.2, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [← he, hchart]
      exact P.quarter_subset_cornerRegion e ⟨z, hz.1, rfl⟩
  have hsides : ∀ c i θ v, P.path c i θ ∉ P.crossings → P.side c i θ v = R →
      ∃ k : ι, k.1.2.2 = P.label c i θ v := by
    intro c i θ v hnc hside
    set y : ↥G := ⟨P.path c i θ, by cases c <;> simp [G, P.path_mem_union]⟩
    set T := P.star y
    obtain ⟨p, hp, hlab, hev⟩ := T.exists_side c i θ v T.mem_source hnc
    obtain ⟨hc, hoff, -, -⟩ := hpre y p hp
    have hev' := hsideev y c i θ v rfl p hp hev
    obtain ⟨ε, hε⟩ := hev'.exists
    refine ⟨⟨(y, p), hp, ?_⟩, hlab⟩
    rw [← hside, P.side_eq hc hoff hε hev']
    exact hc.subset_connectedComponentIn hε hoff
  by_cases hne : Nonempty ι
  · obtain ⟨k₀⟩ := hne
    refine ⟨k₀.1.2.2, fun e he => ?_, fun c i θ v hnc hs => ?_⟩
    · obtain ⟨k, hk⟩ := hcorner e he
      rw [← hk, hone k k₀]
    · obtain ⟨k, hk⟩ := hsides c i θ v hnc hs
      rw [← hk, hone k k₀]
  · refine ⟨∅, fun e he => absurd ?_ hne, fun c i θ v hnc hs => absurd ?_ hne⟩
    exacts [⟨(hcorner e he).choose⟩, ⟨(hsides c i θ v hnc hs).choose⟩]

/-- The corners of a region that is an open disc form one orbit of `next`. -/
theorem sameCycle_of_isDisc [CompactSpace S] {x : S}
    (hR : Nonempty (P.regionOf x ≃ₜ ball (0 : ℂ) 1)) {e e' : P.Dart}
    (he : P.cornerRegion e = P.regionOf x) (he' : P.cornerRegion e' = P.regionOf x) :
    P.dartMap.next.SameCycle e e' := by
  obtain ⟨F, hF, -⟩ := P.exists_label_of_isDisc hR
  rw [← P.face_eq_face_iff, hF e he, hF e' he']

/-- A side of a disc region with a corner lies on an edge of the orbit of that corner. -/
theorem label_eq_face_of_isDisc [CompactSpace S] {x : S}
    (hR : Nonempty (P.regionOf x ≃ₜ ball (0 : ℂ) 1)) {e : P.Dart}
    (he : P.cornerRegion e = P.regionOf x) {c : Bool} {i : Fin d} {θ : ℝ} {v : Bool}
    (hnc : P.path c i θ ∉ P.crossings) (hs : P.side c i θ v = P.regionOf x) :
    P.label c i θ v = P.face e := by
  obtain ⟨F, hF, hF'⟩ := P.exists_label_of_isDisc hR
  rw [hF e he, hF' c i θ v hnc hs]

end CurvePair

end FloerAnalysis.Cells
