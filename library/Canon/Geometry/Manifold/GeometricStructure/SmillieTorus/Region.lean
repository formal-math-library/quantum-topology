import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Dichotomy
import Mathlib.Analysis.Convex.Join

namespace SmillieAffine

open Set Topology

/-- The points whose three barycentric orientations with respect to `p, q, r` have, weakly, the
sign of the orientation of `p, q, r`. -/
def triSet (p q r : ℂ) : Set ℂ :=
  {u | 0 ≤ orient p q r * orient u q r ∧ 0 ≤ orient p q r * orient p u r ∧
    0 ≤ orient p q r * orient p q u}

/-- The barycentric identity: `D² u` is the combination of `p, q, r` with the weights `D` times
the barycentric orientations, `D` the orientation of `p, q, r`. -/
theorem bary_combo (p q r u : ℂ) :
    ((orient p q r * orient p q r : ℝ) : ℂ) * u =
      ((orient p q r * orient u q r : ℝ) : ℂ) * p + ((orient p q r * orient p u r : ℝ) : ℂ) * q +
        ((orient p q r * orient p q u : ℝ) : ℂ) * r := by
  apply Complex.ext <;>
  · simp only [orient, cross, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    ring

/-- The barycentric weights sum to `D²`. -/
theorem bary_sum (p q r u : ℂ) :
    orient p q r * orient u q r + orient p q r * orient p u r + orient p q r * orient p q u =
      orient p q r * orient p q r := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]
  ring

/-- The sign set of a triangle is convex. -/
theorem convex_triSet (p q r : ℂ) : Convex ℝ (triSet p q r) := by
  intro u hu w hw a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have e1 : orient (a • u + (1 - a) • w) q r = a * orient u q r + (1 - a) * orient w q r := by
    simp only [orient, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have e2 : orient p (a • u + (1 - a) • w) r = a * orient p u r + (1 - a) * orient p w r := by
    simp only [orient, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have e3 : orient p q (a • u + (1 - a) • w) = a * orient p q u + (1 - a) * orient p q w := by
    simp only [orient, cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; nlinarith [mul_nonneg ha hu.1, mul_nonneg hb hw.1]
  · rw [e2]; nlinarith [mul_nonneg ha hu.2.1, mul_nonneg hb hw.2.1]
  · rw [e3]; nlinarith [mul_nonneg ha hu.2.2, mul_nonneg hb hw.2.2]

/-- A nondegenerate triangle is its sign set. -/
theorem convexHull_eq_triSet {p q r : ℂ} (hD : orient p q r ≠ 0) :
    convexHull ℝ {p, q, r} = triSet p q r := by
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_triSet p q r)
    intro u hu
    rcases hu with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
      first
        | exact mul_self_nonneg _
        | (apply le_of_eq; simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring)
  · intro u hu
    obtain ⟨h1, h2, h3⟩ := hu
    have hc := bary_combo p q r u
    have hs := bary_sum p q r u
    set D := orient p q r
    set α := D * orient u q r
    set β := D * orient p u r
    set γ := D * orient p q u
    have hDD : 0 < D * D := mul_self_pos.2 hD
    rw [convexHull_insert (by simp : ({q, r} : Set ℂ).Nonempty), convexHull_pair, mem_convexJoin]
    refine ⟨p, mem_singleton p, ?_⟩
    by_cases hβγ : β + γ = 0
    · have hγ : γ = 0 := by linarith
      refine ⟨q, left_mem_segment ℝ q r, mem_segment_of_combo h1 h2 (by linarith) ?_⟩
      rw [show α + β = D * D by linarith, hc, hγ]
      push_cast
      ring
    · have hpos : 0 < β + γ := lt_of_le_of_ne (add_nonneg h2 h3) (Ne.symm hβγ)
      have hne : ((β + γ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      set w : ℂ := ((β + γ : ℝ) : ℂ)⁻¹ * (β * q + γ * r) with hw_def
      have hw : ((β + γ : ℝ) : ℂ) * w = β * q + γ * r := by
        rw [hw_def, mul_inv_cancel_left₀ hne]
      refine ⟨w, mem_segment_of_combo h2 h3 hpos hw, ?_⟩
      refine mem_segment_of_combo h1 hpos.le (by linarith) ?_
      rw [hw, show α + (β + γ) = D * D by linarith, hc]
      ring

/-- A point of the sign set whose first barycentric orientation vanishes lies on `[q, r]`. -/
theorem mem_edge_qr {p q r u : ℂ} (hD : orient p q r ≠ 0) (hu : u ∈ triSet p q r)
    (h0 : orient p q r * orient u q r = 0) : u ∈ segment ℝ q r := by
  have hc := bary_combo p q r u
  have hs := bary_sum p q r u
  have hDD : 0 < orient p q r * orient p q r := mul_self_pos.2 hD
  refine mem_segment_of_combo hu.2.1 hu.2.2 (by linarith) ?_
  rw [show orient p q r * orient p u r + orient p q r * orient p q u =
    orient p q r * orient p q r by linarith, hc, h0]
  push_cast
  ring

/-- A point of the sign set whose second barycentric orientation vanishes lies on `[p, r]`. -/
theorem mem_edge_pr {p q r u : ℂ} (hD : orient p q r ≠ 0) (hu : u ∈ triSet p q r)
    (h0 : orient p q r * orient p u r = 0) : u ∈ segment ℝ p r := by
  have hc := bary_combo p q r u
  have hs := bary_sum p q r u
  have hDD : 0 < orient p q r * orient p q r := mul_self_pos.2 hD
  refine mem_segment_of_combo hu.1 hu.2.2 (by linarith) ?_
  rw [show orient p q r * orient u q r + orient p q r * orient p q u =
    orient p q r * orient p q r by linarith, hc, h0]
  push_cast
  ring

/-- A point of the sign set whose third barycentric orientation vanishes lies on `[p, q]`. -/
theorem mem_edge_pq {p q r u : ℂ} (hD : orient p q r ≠ 0) (hu : u ∈ triSet p q r)
    (h0 : orient p q r * orient p q u = 0) : u ∈ segment ℝ p q := by
  have hc := bary_combo p q r u
  have hs := bary_sum p q r u
  have hDD : 0 < orient p q r * orient p q r := mul_self_pos.2 hD
  refine mem_segment_of_combo hu.1 hu.2.1 (by linarith) ?_
  rw [show orient p q r * orient u q r + orient p q r * orient p u r =
    orient p q r * orient p q r by linarith, hc, h0]
  push_cast
  ring

/-- The orientation is continuous in its first slot. -/
theorem continuous_orient_fst (q r : ℂ) : Continuous fun u => orient u q r := by
  simp only [orient, cross]
  fun_prop

/-- The orientation is continuous in its second slot. -/
theorem continuous_orient_snd (p r : ℂ) : Continuous fun u => orient p u r := by
  simp only [orient, cross]
  fun_prop

/-- The orientation is continuous in its third slot. -/
theorem continuous_orient_thd (p q : ℂ) : Continuous fun u => orient p q u := by
  simp only [orient, cross]
  fun_prop

/-- A point of a nondegenerate triangle off its three edges is an interior point of it. -/
theorem triSet_mem_nhds {p q r z : ℂ} (hD : orient p q r ≠ 0) (hz : z ∈ triSet p q r)
    (h1 : z ∉ segment ℝ q r) (h2 : z ∉ segment ℝ p r) (h3 : z ∉ segment ℝ p q) :
    triSet p q r ∈ 𝓝 z := by
  have a1 : 0 < orient p q r * orient z q r :=
    lt_of_le_of_ne hz.1 fun e => h1 (mem_edge_qr hD hz e.symm)
  have a2 : 0 < orient p q r * orient p z r :=
    lt_of_le_of_ne hz.2.1 fun e => h2 (mem_edge_pr hD hz e.symm)
  have a3 : 0 < orient p q r * orient p q z :=
    lt_of_le_of_ne hz.2.2 fun e => h3 (mem_edge_pq hD hz e.symm)
  have hU : IsOpen {u | 0 < orient p q r * orient u q r ∧ 0 < orient p q r * orient p u r ∧
      0 < orient p q r * orient p q u} :=
    (isOpen_lt continuous_const (continuous_const.mul (continuous_orient_fst q r))).and
      ((isOpen_lt continuous_const (continuous_const.mul (continuous_orient_snd p r))).and
        (isOpen_lt continuous_const (continuous_const.mul (continuous_orient_thd p q))))
  exact Filter.mem_of_superset (hU.mem_nhds ⟨a1, a2, a3⟩)
    fun u hu => ⟨hu.1.le, hu.2.1.le, hu.2.2.le⟩

variable {v : Fin 4 → ℂ}

/-- The edge path lies in the two triangles. -/
theorem edgePath_subset_triangles :
    edgePath v ⊆ convexHull ℝ {v 0, v 1, v 2} ∪ convexHull ℝ {v 0, v 2, v 3} := by
  have e0 : segment ℝ (v 0) (v 1) ⊆ convexHull ℝ {v 0, v 1, v 2} ∪ convexHull ℝ {v 0, v 2, v 3} :=
    (segment_subset_convexHull (by simp) (by simp)).trans subset_union_left
  have e1 : segment ℝ (v 1) (v 2) ⊆ convexHull ℝ {v 0, v 1, v 2} ∪ convexHull ℝ {v 0, v 2, v 3} :=
    (segment_subset_convexHull (by simp) (by simp)).trans subset_union_left
  have e2 : segment ℝ (v 2) (v 3) ⊆ convexHull ℝ {v 0, v 1, v 2} ∪ convexHull ℝ {v 0, v 2, v 3} :=
    (segment_subset_convexHull (by simp) (by simp)).trans subset_union_right
  have e3 : segment ℝ (v 3) (v 0) ⊆ convexHull ℝ {v 0, v 1, v 2} ∪ convexHull ℝ {v 0, v 2, v 3} :=
    (segment_subset_convexHull (by simp) (by simp)).trans subset_union_right
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  fin_cases i
  · exact e0 hi
  · exact e1 hi
  · exact e2 hi
  · exact e3 hi

/-- Under the separation by `[v 0, v 2]`, a point of the two triangles off the edge path is an
interior point of their union. -/
theorem triangles_mem_nhds (h : DiagSep v 0) {z : ℂ}
    (hz : z ∈ convexHull ℝ {v 0, v 1, v 2} ∪ convexHull ℝ {v 0, v 2, v 3})
    (hzE : z ∉ edgePath v) :
    convexHull ℝ {v 0, v 1, v 2} ∪ convexHull ℝ {v 0, v 2, v 3} ∈ 𝓝 z := by
  have hxz := diagSep_zero_iff.1 h
  have e2 : orient (v 2) (v 3) (v 0) = orient (v 0) (v 2) (v 3) := by
    simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
  rw [e2] at hxz
  set x := orient (v 0) (v 1) (v 2)
  set D := orient (v 0) (v 2) (v 3)
  have hx : x ≠ 0 := fun e => by rw [e, zero_mul] at hxz; exact lt_irrefl _ hxz
  have hD : D ≠ 0 := fun e => by rw [e, mul_zero] at hxz; exact lt_irrefl _ hxz
  have n01 : z ∉ segment ℝ (v 0) (v 1) := fun hm => hzE (mem_iUnion.2 ⟨0, hm⟩)
  have n12 : z ∉ segment ℝ (v 1) (v 2) := fun hm => hzE (mem_iUnion.2 ⟨1, hm⟩)
  have n23 : z ∉ segment ℝ (v 2) (v 3) := fun hm => hzE (mem_iUnion.2 ⟨2, hm⟩)
  have n03 : z ∉ segment ℝ (v 0) (v 3) := fun hm =>
    hzE (mem_iUnion.2 ⟨3, show z ∈ segment ℝ (v 3) (v 0) by rw [segment_symm]; exact hm⟩)
  by_cases hd : z ∈ segment ℝ (v 0) (v 2)
  ·
    have z1 : z ∈ triSet (v 0) (v 1) (v 2) := by
      rw [← convexHull_eq_triSet hx]; exact segment_subset_convexHull (by simp) (by simp) hd
    have z2 : z ∈ triSet (v 0) (v 2) (v 3) := by
      rw [← convexHull_eq_triSet hD]; exact segment_subset_convexHull (by simp) (by simp) hd
    have a1 : 0 < x * orient z (v 1) (v 2) :=
      lt_of_le_of_ne z1.1 fun e => n12 (mem_edge_qr hx z1 e.symm)
    have c1 : 0 < x * orient (v 0) (v 1) z :=
      lt_of_le_of_ne z1.2.2 fun e => n01 (mem_edge_pq hx z1 e.symm)
    have a2 : 0 < D * orient z (v 2) (v 3) :=
      lt_of_le_of_ne z2.1 fun e => n23 (mem_edge_qr hD z2 e.symm)
    have b2 : 0 < D * orient (v 0) z (v 3) :=
      lt_of_le_of_ne z2.2.1 fun e => n03 (mem_edge_pr hD z2 e.symm)
    have hU : IsOpen {u | 0 < x * orient u (v 1) (v 2) ∧ 0 < x * orient (v 0) (v 1) u ∧
        0 < D * orient u (v 2) (v 3) ∧ 0 < D * orient (v 0) u (v 3)} :=
      (isOpen_lt continuous_const (continuous_const.mul (continuous_orient_fst _ _))).and
        ((isOpen_lt continuous_const (continuous_const.mul (continuous_orient_thd _ _))).and
          ((isOpen_lt continuous_const (continuous_const.mul (continuous_orient_fst _ _))).and
            (isOpen_lt continuous_const (continuous_const.mul (continuous_orient_snd _ _)))))
    rw [convexHull_eq_triSet hx, convexHull_eq_triSet hD]
    refine Filter.mem_of_superset (hU.mem_nhds ⟨a1, c1, a2, b2⟩) ?_
    rintro u ⟨h1, h3, h4, h5⟩
    by_cases hb : 0 ≤ x * orient (v 0) u (v 2)
    · exact Or.inl ⟨h1.le, hb, h3.le⟩
    · right
      refine ⟨h4.le, h5.le, ?_⟩
      have e : orient (v 0) (v 2) u = -orient (v 0) u (v 2) := by
        simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
      rw [e]
      rw [not_le] at hb
      rcases lt_or_gt_of_ne hx with hxn | hxp
      · have ho : 0 < orient (v 0) u (v 2) := by nlinarith
        have hDn : D < 0 := by nlinarith
        nlinarith
      · have ho : orient (v 0) u (v 2) < 0 := by nlinarith
        have hDp : 0 < D := by nlinarith
        nlinarith
  · rcases hz with hz | hz
    · rw [convexHull_eq_triSet hx] at hz ⊢
      exact Filter.mem_of_superset (triSet_mem_nhds hx hz n12 hd n01) subset_union_left
    · rw [convexHull_eq_triSet hD] at hz ⊢
      exact Filter.mem_of_superset (triSet_mem_nhds hD hz n23 n03 hd) subset_union_right

/-- (G2) Under the separation by `[v 0, v 2]`, the region is the two triangles on the diagonal. -/
theorem regionTriangles (h : DiagSep v 0) : RegionTriangles v := by
  set K := convexHull ℝ {v 0, v 1, v 2} ∪ convexHull ℝ {v 0, v 2, v 3} with hK
  have hEK : edgePath v ⊆ K := edgePath_subset_triangles
  have hKc : IsCompact K :=
    ((toFinite ({v 0, v 1, v 2} : Set ℂ)).isCompact_convexHull (𝕜 := ℝ)).union
      ((toFinite ({v 0, v 2, v 3} : Set ℂ)).isCompact_convexHull (𝕜 := ℝ))
  have hv0 : v 0 ∈ K := Or.inl (subset_convexHull ℝ _ (by simp))
  show edgePath v ∪ {z | z ∉ edgePath v ∧
    Bornology.IsBounded (connectedComponentIn (edgePath v)ᶜ z)} = K
  ext z
  constructor
  · rintro (hz | ⟨hzE, hb⟩)
    · exact hEK hz
    · by_contra hzK
      set R : Set ℂ := (fun s : ℝ => v 0 + (s : ℂ) * (z - v 0)) '' Ici 1 with hR
      have hRK : R ⊆ Kᶜ := by
        rintro _ ⟨s, hs, rfl⟩ hw
        apply hzK
        have hs1 : (1 : ℝ) ≤ s := hs
        have key : ∀ T : Set ℂ, Convex ℝ T → v 0 ∈ T → v 0 + (s : ℂ) * (z - v 0) ∈ T →
            z ∈ T := by
          intro T hT h0 hwT
          refine hT.segment_subset h0 hwT
            (mem_segment_of_combo (s := s - 1) (t := 1) (by linarith) zero_le_one
              (by linarith) ?_)
          push_cast
          ring
        rcases hw with hw | hw
        · exact Or.inl (key _ (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) hw)
        · exact Or.inr (key _ (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) hw)
      have hcont : Continuous fun s : ℝ => v 0 + (s : ℂ) * (z - v 0) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hRC : R ⊆ connectedComponentIn (edgePath v)ᶜ z :=
        (isPreconnected_Ici.image _ hcont.continuousOn).subset_connectedComponentIn
          ⟨1, mem_Ici.2 le_rfl, by simp⟩ fun w hw hwE => hRK hw (hEK hwE)
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hRC)
      have hz0 : z - v 0 ≠ 0 := sub_ne_zero.2 fun e => hzK (e ▸ hv0)
      have hn : 0 < ‖z - v 0‖ := norm_pos_iff.2 hz0
      set s : ℝ := (|M| + ‖v 0‖ + 1) / ‖z - v 0‖ + 1 with hs_def
      have hs1 : 1 ≤ s := by
        have := div_nonneg (by positivity : 0 ≤ |M| + ‖v 0‖ + 1) hn.le
        linarith
      have hw : ‖v 0 + (s : ℂ) * (z - v 0)‖ ≤ M := hM _ ⟨s, hs1, rfl⟩
      have e1 : ‖(s : ℂ) * (z - v 0)‖ = s * ‖z - v 0‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have e2 : s * ‖z - v 0‖ = |M| + ‖v 0‖ + 1 + ‖z - v 0‖ := by
        rw [hs_def, add_mul, div_mul_cancel₀ _ hn.ne', one_mul]
      have e3 := norm_sub_le (v 0 + (s : ℂ) * (z - v 0)) (v 0)
      rw [add_sub_cancel_left, e1, e2] at e3
      have := le_abs_self M
      linarith [norm_nonneg (z - v 0)]
  · intro hz
    by_cases hzE : z ∈ edgePath v
    · exact Or.inl hzE
    · refine Or.inr ⟨hzE, ?_⟩
      have hsub : connectedComponentIn (edgePath v)ᶜ z ⊆ interior K := by
        refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
          hKc.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) ?_
          ⟨z, mem_connectedComponentIn hzE,
            mem_interior_iff_mem_nhds.2 (triangles_mem_nhds h hz hzE)⟩
        intro y hy
        by_cases hyK : y ∈ K
        · exact Or.inl (mem_interior_iff_mem_nhds.2
            (triangles_mem_nhds h hyK (connectedComponentIn_subset _ _ hy)))
        · exact Or.inr hyK
      exact hKc.isBounded.subset (hsub.trans interior_subset)

end SmillieAffine
