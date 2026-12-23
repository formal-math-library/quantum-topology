import Canon.Export.Surface.NormalColouring
import Canon.Export.Skein.LeadingTerm
import Canon.Export.Skein.ShiftedEdgeExponent.Sanity
import Canon.Surface.IdealTriangulation.Witnesses.Square
import Canon.Surface.IdealTriangulation.Witnesses.Triangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of normal colourings

The surface is the triangle with its vertices marked, and the punctured surface is triangulated by
one face.

* The side from the vertex `0` to the vertex `1`, its ends slid into the sides just before them,
  is a shift, with the colouring `(1, 0, 1)`, which is the exponent of the pushed edge.
* In the colouring of every shift of this side the edge ending at the vertex `0` is met; so
  `(1, 1, 0)`, which would be the slide in the other sense, is the colouring of none.
* A diagram has at most one colouring, and it gives the crossing numbers with the edges; a
  diagram that returns to a side has none.
* An arc returning to its side, a point and a closed curve inside the triangle are not normal.
* The empty diagram has the colouring zero and no other; an arc with an unmarked end has no shift.
* A simple loop is a shift of itself; a constant loop is not, being no simple curve.
* In the square cut by a diagonal the chord between the vertical sides has the colouring
  `(1, 0, 1, 0, 1)`, one point on each of the two sides and one on the glued edge.
-/

noncomputable section

open scoped Topology
open Set

namespace Export.NormalColouringSanity

open Skein.HomotopicMulticurves

/-- The punctured surface: the triangle without its vertices. -/
def U : TopologicalSpace.Opens (stdSimplex ℝ (Fin 3)) :=
  ⟨{p | ∀ i, p.1 i ≠ 1}, by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun
      ((continuous_apply i).comp continuous_subtype_val) continuous_const⟩

/-- The ideal triangle is the punctured surface. -/
def homeo : Surface.idealTriangle ≃ₜ U where
  toFun x := ⟨⟨x, x.2.1⟩, x.2.2⟩
  invFun p := ⟨p.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The triangulation with one face. -/
def Δ : Surface.IdealTriangulation U Unit (Fin 3) :=
  Surface.IdealTriangulation.triangle.congr homeo

/-- The barycentric coordinates of a point of the punctured surface. -/
abbrev coord (p : U) : Fin 3 → ℝ := p.1.1

theorem faceMap_eq (f : Unit) (x : Surface.idealTriangle) : Δ.faceMap f x = homeo x := rfl

theorem mem_edgeSet_iff (p : U) (e : Fin 3) : p ∈ Δ.edgeSet e ↔ coord p (e + 2) = 0 := by
  constructor
  · rintro ⟨f, k, x, rfl, hx, rfl⟩
    exact hx
  · intro h
    exact ⟨(), e, homeo.symm p, rfl, h, homeo.apply_symm_apply p⟩

theorem isBoundaryEdge (e : Fin 3) : Δ.IsBoundaryEdge e :=
  ⟨((), e), rfl, fun _ hp => Prod.ext rfl hp⟩

/-- The side from the vertex `0` to the vertex `1`, pushed a little into the triangle. -/
def xv (t : ℝ) : Fin 3 → ℝ := ![(1 - t) * (1 - t / 2), t * (1 + t) / 2, t * (1 - t)]

/-- The same arc, its ends slid into the sides that end at its marked points. -/
def yv (t : ℝ) : Fin 3 → ℝ := ![3 / 4 - t / 2, 3 * t / 4, (1 - t) / 4]

/-- The side `2` near its head, the vertex `0`. -/
def startV (t : ℝ) : Fin 3 → ℝ := ![1 - 3 * t / 4, 0, 3 * t / 4]

/-- The side `0` near its head, the vertex `1`. -/
def endV (t : ℝ) : Fin 3 → ℝ := ![3 * (1 - t) / 4, 1 - 3 * (1 - t) / 4, 0]

/-- The slid arc prolonged to the marked points. -/
def wv (t : ℝ) : Fin 3 → ℝ :=
  if t ≤ 1 / 3 then startV t else if t ≤ 2 / 3 then yv (3 * t - 1) else endV t

theorem mem_simplex {v : Fin 3 → ℝ} (h0 : 0 ≤ v 0) (h1 : 0 ≤ v 1) (h2 : 0 ≤ v 2)
    (hs : v 0 + v 1 + v 2 = 1) : v ∈ stdSimplex ℝ (Fin 3) :=
  ⟨fun i => by fin_cases i <;> assumption, by rw [Fin.sum_univ_three]; exact hs⟩

theorem xv_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : xv t ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨h0, h1⟩ := h
  apply mem_simplex <;> simp [xv] <;> nlinarith

theorem xv_ne_one {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) (i : Fin 3) : xv t i < 1 := by
  obtain ⟨h0, h1⟩ := h
  fin_cases i <;> simp [xv] <;> nlinarith

theorem yv_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : yv t ∈ Surface.idealTriangle := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨mem_simplex ?_ ?_ ?_ ?_, fun i => ne_of_lt ?_⟩
  iterate 4 simp [yv] <;> linarith
  fin_cases i <;> simp [yv] <;> linarith

theorem wv_of_le {t : ℝ} (h : t ≤ 1 / 3) : wv t = startV t := if_pos h

theorem wv_of_mem {t : ℝ} (h : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) : wv t = yv (3 * t - 1) := by
  rcases eq_or_lt_of_le h.1 with rfl | h'
  · rw [wv_of_le le_rfl]
    funext i
    fin_cases i <;> norm_num [startV, yv]
  · rw [wv, if_neg (not_le.2 h'), if_pos h.2]

theorem wv_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : wv t = endV t := by
  rcases eq_or_lt_of_le h with rfl | h'
  · rw [wv_of_mem ⟨by norm_num, le_rfl⟩]
    funext i
    fin_cases i <;> norm_num [endV, yv]
  · rw [wv, if_neg (by linarith), if_neg (not_le.2 h')]

theorem wv_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : wv t ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨h0, h1⟩ := h
  rcases le_total t (1 / 3) with h' | h'
  · rw [wv_of_le h']
    apply mem_simplex <;> simp [startV] <;> linarith
  rcases le_total t (2 / 3) with h'' | h''
  · rw [wv_of_mem ⟨h', h''⟩]
    exact (yv_mem ⟨by linarith, by linarith⟩).1
  · rw [wv_of_ge h'']
    apply mem_simplex <;> simp [endV] <;> linarith

theorem wv_lt_one {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) (i : Fin 3) : wv t i < 1 := by
  obtain ⟨h0, h1⟩ := h
  rcases le_total t (1 / 3) with h' | h'
  · rw [wv_of_le h']
    fin_cases i <;> simp [startV] <;> linarith
  rcases le_total t (2 / 3) with h'' | h''
  · rw [wv_of_mem ⟨h', h''⟩]
    have := yv_mem (t := 3 * t - 1) ⟨by linarith, by linarith⟩
    exact lt_of_le_of_ne (stdSimplex.le_one ⟨_, this.1⟩ i) (this.2 i)
  · rw [wv_of_ge h'']
    fin_cases i <;> simp [endV] <;> linarith

theorem continuous_wv : Continuous wv := by
  have h1 : Continuous fun t : ℝ => if t ≤ 2 / 3 then yv (3 * t - 1) else endV t :=
    Continuous.if_le (by unfold yv; fun_prop) (by unfold endV; fun_prop) continuous_id
      continuous_const fun t ht => by
        subst ht
        funext i
        fin_cases i <;> norm_num [endV, yv]
  exact Continuous.if_le (by unfold startV; fun_prop) h1 continuous_id continuous_const
    fun t ht => by
      subst ht
      funext i
      fin_cases i <;> norm_num [startV, yv]

open Classical in
/-- The point of the surface with the given coordinates. -/
def toS (v : Fin 3 → ℝ) : stdSimplex ℝ (Fin 3) :=
  if h : v ∈ stdSimplex ℝ (Fin 3) then ⟨v, h⟩ else ⟨_, single_mem_stdSimplex ℝ 0⟩

theorem coe_toS {v : Fin 3 → ℝ} (h : v ∈ stdSimplex ℝ (Fin 3)) : (toS v).1 = v := by
  rw [toS, dif_pos h]

open Classical in
/-- The point of the punctured surface with the given coordinates. -/
def toU (v : Fin 3 → ℝ) : U :=
  if h : v ∈ Surface.idealTriangle then homeo ⟨v, h⟩
  else homeo ⟨yv 0, yv_mem ⟨le_rfl, zero_le_one⟩⟩

theorem toU_eq {v : Fin 3 → ℝ} (h : v ∈ Surface.idealTriangle) : toU v = homeo ⟨v, h⟩ := by
  rw [toU, dif_pos h]

theorem coord_toU {v : Fin 3 → ℝ} (h : v ∈ Surface.idealTriangle) : coord (toU v) = v := by
  rw [toU_eq h]
  rfl

/-- The diagram: one arc. -/
def loop : Fin 1 → Bool := fun _ => false

/-- The arc. -/
def x : Fin 1 → ℝ → stdSimplex ℝ (Fin 3) := fun _ t => toS (xv t)

/-- The shifted arc. -/
def y : Fin 1 → ℝ → U := fun _ t => toU (yv t)

theorem domain_loop (i : Fin 1) : MarkedCurve.domain (loop i) = Icc 0 1 := rfl

theorem continuousOn_y (i : Fin 1) : ContinuousOn (y i) (Icc 0 1) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff,
    Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine (show Continuous yv by unfold yv; fun_prop).continuousOn.congr fun t ht => ?_
  exact coord_toU (yv_mem ht)

theorem isBoundaryTail_start : IsBoundaryTail Δ fun t => toS (wv t) := by
  refine ⟨(), 2, fun t => 1 - 3 * t / 4, isBoundaryEdge _, ?_, fun t ht => ?_⟩
  · exact ((show Continuous fun t : ℝ => 1 - 3 * t / 4 by fun_prop).tendsto' 0 1
      (by norm_num)).mono_left nhdsWithin_le_nhds
  · obtain ⟨h0, h1⟩ := ht
    have hm : wv t ∈ Surface.idealTriangle :=
      ⟨wv_mem ⟨h0.le, by linarith⟩, fun i => (wv_lt_one ⟨h0, by linarith⟩ i).ne⟩
    refine ⟨toU (wv t), Subtype.ext (by rw [coe_toS hm.1]; exact coord_toU hm),
      ⟨_, hm⟩, ?_, ?_, ?_⟩
    · simp [wv_of_le h1, startV, show (2 : Fin 3) + 2 = 1 from rfl]
    · simp [wv_of_le h1, startV, show (2 : Fin 3) + 1 = 0 from rfl]
    · rw [faceMap_eq, toU_eq hm]

theorem isBoundaryTail_end : IsBoundaryTail Δ fun t => toS (wv (1 - t)) := by
  refine ⟨(), 0, fun t => 1 - 3 * t / 4, isBoundaryEdge _, ?_, fun t ht => ?_⟩
  · exact ((show Continuous fun t : ℝ => 1 - 3 * t / 4 by fun_prop).tendsto' 0 1
      (by norm_num)).mono_left nhdsWithin_le_nhds
  · obtain ⟨h0, h1⟩ := ht
    have hm : wv (1 - t) ∈ Surface.idealTriangle :=
      ⟨wv_mem ⟨by linarith, by linarith⟩, fun i => (wv_lt_one ⟨by linarith, by linarith⟩ i).ne⟩
    refine ⟨toU (wv (1 - t)), Subtype.ext (by rw [coe_toS hm.1]; exact coord_toU hm),
      ⟨_, hm⟩, ?_, ?_, ?_⟩
    · simp [wv_of_ge (show 2 / 3 ≤ 1 - t by linarith), endV]
    · simp [wv_of_ge (show 2 / 3 ≤ 1 - t by linarith), endV]
    · rw [faceMap_eq, toU_eq hm]

/-- The slid arc is a shift of the arc. -/
theorem isBoundaryShift : IsBoundaryShift Δ loop x y := by
  refine ⟨fun _ _ => ⟨fun h => h 0 ?_, fun h => h 1 ?_⟩, continuousOn_y, ?_,
    fun i h => absurd h Bool.false_ne_true, fun i _ => ?_⟩
  · simp only [x, coe_toS (xv_mem (t := 0) (by simp))]
    simp [xv]
  · simp only [x, coe_toS (xv_mem (t := 1) (by simp))]
    simp [xv]
  · intro i s hs i' t ht h
    refine ⟨Subsingleton.elim _ _, Or.inl ?_⟩
    have h1 := congr_fun (congrArg coord h) 1
    simp only [y, coord_toU (yv_mem hs), coord_toU (yv_mem ht)] at h1
    simp [yv] at h1
    linarith
  · refine ⟨fun t => toS (wv t), fun p => toS ((1 - p.1) • xv p.2 + p.1 • wv p.2), ?_,
      isBoundaryTail_start, isBoundaryTail_end, ?_, ?_, ?_⟩
    · intro t ht
      apply Subtype.ext
      rw [coe_toS (wv_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩), wv_of_mem ht]
      exact (coord_toU (yv_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩)).symm
    · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      have hw := continuous_wv
      refine (show Continuous fun p : ℝ × ℝ => (1 - p.1) • xv p.2 + p.1 • wv p.2 by
        unfold xv; fun_prop).continuousOn.congr fun p hp => ?_
      exact coe_toS (convex_stdSimplex ℝ _ (xv_mem hp.2) (wv_mem hp.2) (by linarith [hp.1.2])
        hp.1.1 (by ring))
    · intro t _
      exact ⟨by simp [x], by simp⟩
    · intro s hs
      refine ⟨?_, ?_, fun t ht i => ?_⟩
      · have h : wv 0 = xv 0 := by
          rw [wv_of_le (by norm_num)]
          funext i
          fin_cases i <;> norm_num [startV, xv]
        simp [x, h, ← add_smul]
      · have h : wv 1 = xv 1 := by
          rw [wv_of_ge (by norm_num)]
          funext i
          fin_cases i <;> norm_num [endV, xv]
        simp [x, h, ← add_smul]
      · have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
        rw [coe_toS (convex_stdSimplex ℝ _ (xv_mem ht') (wv_mem ht') (by linarith [hs.2]) hs.1
          (by ring))]
        have hx := xv_ne_one ht i
        have hw := wv_lt_one ht i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ne_of_lt ?_
        rcases eq_or_lt_of_le hs.1 with h | h
        · rw [← h]
          simpa using hx
        · nlinarith [hs.2]

/-- The slid arc is in normal position. -/
theorem isTriangleNormal : IsTriangleNormal Δ (⋃ i, y i '' MarkedCurve.domain (loop i)) := by
  intro f
  refine ⟨1, fun _ t => ⟨yv t, yv_mem t.2⟩, fun _ => ⟨?_, ?_, ?_, 2, 0, by decide, ?_, ?_⟩,
    Subsingleton.pairwise, ?_⟩
  · exact Continuous.subtype_mk (by unfold yv; fun_prop) _
  · intro s t h
    have h1 := congr_fun (congrArg Subtype.val h) 1
    simp [yv] at h1
    exact Subtype.ext h1
  · intro t h0 h1 j
    have a : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun e => h0 (Subtype.ext e.symm))
    have b : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun e => h1 (Subtype.ext e))
    change 0 < yv t j
    generalize (t : ℝ) = u at a b
    fin_cases j <;> simp [yv] <;> linarith
  · simp [yv, show (2 : Fin 3) + 2 = 1 from rfl]
  · simp [yv]
  · ext p
    simp only [mem_preimage, mem_iUnion, mem_image, domain_loop, faceMap_eq, mem_range]
    constructor
    · rintro ⟨i, t, ht, h⟩
      rw [y, toU_eq (yv_mem ht)] at h
      exact ⟨0, ⟨t, ht⟩, homeo.injective h⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨0, t, t.2, toU_eq (yv_mem t.2)⟩

/-- **Value.** The side from the vertex `0` to the vertex `1` has the colouring `(1, 0, 1)`. -/
theorem isNormalColouring :
    IsNormalColouring Δ loop y ![1, 0, 1] := by
  refine ⟨isTriangleNormal, ?_⟩
  have key : ∀ e : Fin 3, ∀ t ∈ Icc (0 : ℝ) 1, y 0 t ∈ Δ.edgeSet e ↔ yv t (e + 2) = 0 :=
    fun e t ht => by rw [mem_edgeSet_iff, y, coord_toU (yv_mem ht)]
  have hX : (⋃ i, y i '' MarkedCurve.domain (loop i)) = y 0 '' Icc 0 1 := by
    ext p
    simp [domain_loop]
  rw [hX]
  intro e
  obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  · have : y 0 '' Icc 0 1 ∩ Δ.edgeSet 0 = {y 0 1} := by
      ext p
      simp only [mem_inter_iff, mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, h⟩
        rw [key _ t ht] at h
        simp [yv] at h
        rw [show t = 1 by linarith]
      · rintro rfl
        exact ⟨⟨1, by simp, rfl⟩, (key _ 1 (by simp)).2 (by simp [yv])⟩
    simp [this]
  · have : y 0 '' Icc 0 1 ∩ Δ.edgeSet 1 = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨t, ht, rfl⟩ h
      rw [key _ t ht] at h
      simp [yv, show (1 : Fin 3) + 2 = 0 from rfl] at h
      linarith [ht.2]
    simp [this]
  · have : y 0 '' Icc 0 1 ∩ Δ.edgeSet 2 = {y 0 0} := by
      ext p
      simp only [mem_inter_iff, mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, h⟩
        rw [key _ t ht] at h
        simp [yv, show (2 : Fin 3) + 2 = 1 from rfl] at h
        rw [h]
      · rintro rfl
        exact ⟨⟨0, by simp, rfl⟩,
          (key _ 0 (by simp)).2 (by simp [yv, show (2 : Fin 3) + 2 = 1 from rfl])⟩
    simp [this]

/-- **Link.** This colouring is the exponent of the edge pushed off the marked points. -/
theorem colouring_eq_shiftedEdgeExponent (e : Fin 3) :
    ((![1, 0, 1] : Fin 3 → ℕ) e : ℤ) = shiftedEdgeExponent Δ 0 e := by
  rw [show shiftedEdgeExponent Δ 0 = fun j => if j = 0 ∨ j = 0 + 2 then 1 else 0 from
    ShiftedEdgeExponentSanity.triangle_value Δ rfl 0]
  fin_cases e <;> simp

/-- A set in normal position meets every edge in finitely many points. -/
theorem finite_inter_edgeSet {X : Set U} (h : IsTriangleNormal Δ X) (e : Fin 3) :
    (X ∩ Δ.edgeSet e).Finite := by
  obtain ⟨n, γ, hγ, -, hX⟩ := h ()
  refine ((finite_range fun i => Δ.faceMap () (γ i 0)).union
    (finite_range fun i => Δ.faceMap () (γ i 1))).subset ?_
  rintro p ⟨hp, f, k, q, -, hq, rfl⟩
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hX.subset (show q ∈ Δ.faceMap () ⁻¹' X from hp))
  by_cases h0 : t = 0
  · exact Or.inl ⟨i, by rw [h0]⟩
  by_cases h1 : t = 1
  · exact Or.inr ⟨i, by rw [h1]⟩
  exact absurd hq ((hγ i).2.2.1 t h0 h1 (k + 2)).ne'

/-- **Sense of the slide.** The side ending at the vertex `0` is met in the colouring of every
shift. -/
theorem colouring_two_ne_zero {y' : Fin 1 → ℝ → U} (hy : IsBoundaryShift Δ loop x y')
    {c : Fin 3 → ℕ} (h : IsNormalColouring Δ loop y' c) :
    c 2 ≠ 0 := by
  obtain ⟨-, -, -, -, harc⟩ := hy
  obtain ⟨hn, hc⟩ := h
  obtain ⟨w, H, hw, ⟨f, k, s, -, hs, hside⟩, -, hH, hends, hfix⟩ := harc 0 rfl
  have hw0 : w 0 = x 0 0 := by
    rw [← (hends 0 (by simp)).2, (hfix 1 (by simp)).1]
  have hcw : ContinuousOn w (Icc 0 1) := by
    have h1 : ContinuousOn (fun t => H (1, t)) (Icc 0 1) :=
      hH.comp (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ), t)).continuousOn
        fun t ht => ⟨by simp, ht⟩
    exact h1.congr fun t ht => (hends t ht).2.symm
  have hk : k = 2 := by
    have hlim : Filter.Tendsto (fun t => (w t).1 (k + 1)) (𝓝[>] 0)
        (𝓝 ((x 0 0).1 (k + 1))) := by
      rw [← hw0]
      refine ((continuous_apply _).comp continuous_subtype_val).continuousAt.tendsto.comp ?_
      exact (hcw 0 (by simp)).mono_left
        (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self))
    have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), s t = (w t).1 (k + 1) := by
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
      obtain ⟨u, hu, q, -, hq1, rfl⟩ := hside t ht
      rw [← hu, ← hq1]
      rfl
    have h1 := tendsto_nhds_unique (hs.congr' he) hlim
    rw [x, coe_toS (xv_mem (by simp))] at h1
    fin_cases k <;> simp [xv, show (2 : Fin 3) + 1 = 0 from rfl] at h1 ⊢
  subst hk
  obtain ⟨u, hu, q, hq0, -, rfl⟩ := hside (1 / 3) (by norm_num)
  intro hc2
  have hmem : Δ.faceMap f q ∈ (⋃ i, y' i '' MarkedCurve.domain (loop i)) ∩ Δ.edgeSet 2 := by
    refine ⟨mem_iUnion.2 ⟨0, 0, by simp [domain_loop], Subtype.ext ?_⟩, f, 2, q, rfl, hq0, rfl⟩
    rw [hu, hw (1 / 3) (by norm_num)]
    norm_num
  have := (Set.ncard_eq_zero (finite_inter_edgeSet hn 2)).1 ((hc 2).trans hc2)
  rw [this] at hmem
  exact hmem

/-- Slid in the other sense the side would have the colouring `(1, 1, 0)`; it has not. -/
theorem not_isNormalColouring_opposite {y' : Fin 1 → ℝ → U} (hy : IsBoundaryShift Δ loop x y') :
    ¬ IsNormalColouring Δ loop y' ![1, 1, 0] :=
  fun h => colouring_two_ne_zero hy h rfl

/-- **Function.** A diagram has at most one colouring. -/
theorem isNormalColouring_unique {n : ℕ} {l : Fin n → Bool} {z : Fin n → ℝ → U} {c c' : Fin 3 → ℕ}
    (h : IsNormalColouring Δ l z c) (h' : IsNormalColouring Δ l z c') : c = c' :=
  funext fun e => (h.2 e).symm.trans (h'.2 e)

/-- **Link.** The colouring gives the crossing numbers with the edges. -/
theorem edgeCrossingNumbers_eq {n : ℕ} {l : Fin n → Bool} {z : Fin n → ℝ → U} {c : Fin 3 → ℕ}
    (h : IsNormalColouring Δ l z c) (e : Fin 3) :
    edgeCrossingNumbers Δ (⋃ i, z i '' MarkedCurve.domain (l i)) e = c e :=
  congrArg Nat.cast (h.2 e)

/-- An arc through the open triangle with both ends on the side `0`. -/
def returnV (t : ℝ) : Fin 3 → ℝ :=
  ![1 / 4 + t / 2 - t * (1 - t) / 4, 3 / 4 - t / 2 - t * (1 - t) / 4, t * (1 - t) / 2]

theorem returnV_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : returnV t ∈ Surface.idealTriangle := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨mem_simplex ?_ ?_ ?_ ?_, fun i => ne_of_lt ?_⟩
  iterate 4 simp [returnV] <;> nlinarith
  fin_cases i <;> simp [returnV] <;> nlinarith

/-- An arc returning to its side is not normal. -/
theorem not_isTriangleNormal_return :
    ¬ IsTriangleNormal Δ ((fun t => toU (returnV t)) '' Icc 0 1) := by
  intro h
  obtain ⟨n, γ, hγ, -, hX⟩ := h ()
  have key : ∀ q : Surface.idealTriangle, q ∈ ⋃ i, range (γ i) → ∀ k : Fin 3,
      (q : Fin 3 → ℝ) (k + 2) = 0 → k = 0 := by
    intro q hq k hk
    obtain ⟨t, ht, he⟩ := hX.symm.subset hq
    have hq' : (q : Fin 3 → ℝ) = returnV t :=
      (congrArg coord (show toU (returnV t) = homeo q from he)).symm.trans
        (coord_toU (returnV_mem ht))
    obtain ⟨h0, h1⟩ := ht
    rw [hq'] at hk
    fin_cases k <;>
      simp [returnV, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
        at hk ⊢ <;> nlinarith
  obtain ⟨i, -⟩ : ∃ i, (⟨_, returnV_mem (t := 0) (by simp)⟩ : Surface.idealTriangle) ∈
      range (γ i) := mem_iUnion.1 (hX.subset ⟨0, by simp, toU_eq (returnV_mem (by simp))⟩)
  obtain ⟨k, l, hkl, hk, hl⟩ := (hγ i).2.2.2
  exact hkl ((key _ (mem_iUnion.2 ⟨i, 0, rfl⟩) k hk).trans
    (key _ (mem_iUnion.2 ⟨i, 1, rfl⟩) l hl).symm)

/-- Nothing but corner arcs: a set in normal position with all coordinates positive is empty. -/
theorem eq_empty_of_pos {X : Set U} (h : IsTriangleNormal Δ X)
    (hp : ∀ p ∈ X, ∀ j, 0 < coord p j) : X = ∅ := by
  obtain ⟨n, γ, hγ, -, hX⟩ := h ()
  refine eq_empty_of_forall_notMem fun p hp' => ?_
  obtain ⟨i, -⟩ := mem_iUnion.1
    (hX.subset (show homeo.symm p ∈ Δ.faceMap () ⁻¹' X by
      simpa [faceMap_eq] using hp'))
  obtain ⟨k, -, -, hk, -⟩ := (hγ i).2.2.2
  have h0 : Δ.faceMap () (γ i 0) ∈ X := hX.symm.subset (mem_iUnion.2 ⟨i, 0, rfl⟩)
  exact (hp _ h0 (k + 2)).ne' hk

/-- An arc returning to its side has no colouring. -/
theorem not_isNormalColouring_return (c : Fin 3 → ℕ) :
    ¬ IsNormalColouring Δ loop (fun _ t => toU (returnV t)) c :=
  fun h => not_isTriangleNormal_return (by simpa [domain_loop, iUnion_const] using h.1)

/-- The centre of the triangle. -/
def centre : U := toU (fun _ => 1 / 3)

theorem coord_centre : coord centre = fun _ => 1 / 3 :=
  coord_toU ⟨mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun _ => by norm_num⟩

/-- A point is not normal. -/
theorem not_isTriangleNormal_point : ¬ IsTriangleNormal Δ {centre} := fun h =>
  singleton_ne_empty centre (eq_empty_of_pos h fun p hp j => by
    rw [mem_singleton_iff.1 hp, coord_centre]
    norm_num)

/-- A circle round the centre. -/
def circleV (t : ℝ) : Fin 3 → ℝ :=
  ![1 / 3 + Real.cos (2 * Real.pi * t) / 10, 1 / 3 + Real.sin (2 * Real.pi * t) / 10,
    1 / 3 - Real.cos (2 * Real.pi * t) / 10 - Real.sin (2 * Real.pi * t) / 10]

theorem circleV_bound (t : ℝ) (j : Fin 3) : 0 < circleV t j ∧ circleV t j < 1 := by
  have := Real.cos_le_one (2 * Real.pi * t)
  have := Real.neg_one_le_cos (2 * Real.pi * t)
  have := Real.sin_le_one (2 * Real.pi * t)
  have := Real.neg_one_le_sin (2 * Real.pi * t)
  fin_cases j <;> simp [circleV] <;> constructor <;> linarith

theorem circleV_mem (t : ℝ) : circleV t ∈ Surface.idealTriangle :=
  ⟨mem_simplex (circleV_bound t 0).1.le (circleV_bound t 1).1.le (circleV_bound t 2).1.le
    (by simp [circleV]; ring), fun j => (circleV_bound t j).2.ne⟩

/-- A closed curve inside the triangle is not normal. -/
theorem not_isTriangleNormal_circle :
    ¬ IsTriangleNormal Δ (range fun t => toU (circleV t)) := fun h =>
  (range_nonempty fun t => toU (circleV t)).ne_empty (eq_empty_of_pos h fun p hp j => by
    obtain ⟨t, rfl⟩ := hp
    rw [coord_toU (circleV_mem t)]
    exact (circleV_bound t j).1)

/-- A simple loop is a shift of itself. -/
theorem isBoundaryShift_circle :
    IsBoundaryShift Δ (fun _ : Fin 1 => true)
      (fun _ t => (toU (circleV t) : stdSimplex ℝ (Fin 3))) fun _ t => toU (circleV t) := by
  have hc : Continuous fun t => toU (circleV t) := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff,
      Topology.IsInducing.subtypeVal.continuous_iff]
    exact (show Continuous circleV by unfold circleV; fun_prop).congr fun t =>
      (coord_toU (circleV_mem t)).symm
  refine ⟨fun _ h => absurd h.symm Bool.false_ne_true, fun _ => hc.continuousOn, ?_,
    fun _ _ => ⟨fun p => toU (circleV p.2), ?_, ?_⟩,
    fun i h => absurd h.symm Bool.false_ne_true⟩
  · intro i s _ i' t _ h
    refine ⟨Subsingleton.elim _ _, Or.inr ⟨rfl, ?_⟩⟩
    have h' := congrArg coord h
    simp only [coord_toU (circleV_mem s), coord_toU (circleV_mem t)] at h'
    have h0 := congr_fun h' 0
    have h1 := congr_fun h' 1
    simp [circleV] at h0 h1
    obtain ⟨z, hz⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj h0.symm h1.symm)
    exact ⟨z, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
  · exact (hc.comp continuous_snd).continuousOn
  · intro t
    refine ⟨rfl, rfl, fun s _ => congrArg toU ?_⟩
    have e : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    funext j
    fin_cases j <;> simp [circleV, e]

/-- A constant loop is no shift: the shifted curves are simple. -/
theorem not_isBoundaryShift_const :
    ¬ IsBoundaryShift Δ (fun _ : Fin 1 => true)
      (fun _ _ => (centre : stdSimplex ℝ (Fin 3))) fun _ _ => centre := by
  intro h
  obtain h' | ⟨-, z, hz⟩ :=
    (h.2.2.1 0 0 (mem_univ _) 0 (1 / 2) (mem_univ _) rfl).2
  · norm_num at h'
  · have : (2 * z : ℤ) = 1 := by
      have : (2 * z : ℝ) = 1 := by linarith
      exact_mod_cast this
    omega

/-- No curves are a shift of an arc with an unmarked end. -/
theorem not_isBoundaryShift_unmarked (z : Fin 1 → ℝ → U) :
    ¬ IsBoundaryShift Δ loop (fun _ _ => (centre : stdSimplex ℝ (Fin 3))) z :=
  fun h => (h.1 0 rfl).1 centre.2

/-- The empty diagram is normal, and zero is its only colouring. -/
theorem isNormalColouring_empty_iff (c : Fin 3 → ℕ) :
    IsNormalColouring Δ (Fin.elim0 : Fin 0 → Bool) (fun i => Fin.elim0 i) c ↔ c = 0 := by
  constructor
  · intro h
    funext e
    simp [← h.2 e]
  · rintro rfl
    exact ⟨fun f => ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      by simp⟩, fun e => by simp⟩

section GluedEdge

open Surface.IdealTriangulation

/-- The horizontal chord of the square without corners at height one half. -/
def chord (t : ℝ) : (squareCornersᶜ : Set (unitInterval × unitInterval)) :=
  ⟨(projIcc 0 1 zero_le_one t, ⟨1 / 2, by norm_num, by norm_num⟩),
    fun h => by rcases h.2 with h | h <;> norm_num at h⟩

theorem image_chord :
    (⋃ _i : Fin 1, chord '' MarkedCurve.domain false) =
      {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
        ((p : unitInterval × unitInterval).2 : ℝ) = 1 / 2} := by
  ext p
  simp only [MarkedCurve.domain, Bool.false_eq_true, if_false, iUnion_const, mem_image,
    mem_ofPred_eq]
  constructor
  · rintro ⟨t, -, rfl⟩
    rfl
  · intro h
    exact ⟨_, (p : unitInterval × unitInterval).1.2,
      square_ext_real (by simp [chord]) h.symm⟩

/-- The piece of the chord in a face, in barycentric coordinates. -/
def piece (f : Fin 2) (t : ℝ) : Fin 3 → ℝ :=
  if f = 0 then ![(1 - t) / 2, t / 2, 1 / 2] else ![1 / 2, t / 2, (1 - t) / 2]

theorem piece_mem (f : Fin 2) {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    piece f t ∈ Surface.idealTriangle := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨mem_simplex ?_ ?_ ?_ ?_, fun i => ne_of_lt ?_⟩
  iterate 4 fin_cases f <;> simp [piece] <;> linarith
  fin_cases f <;> fin_cases i <;> simp [piece] <;> linarith

/-- **Value with a glued edge.** The chord is normal and meets the two vertical sides and the
diagonal once each. -/
theorem isNormalColouring_chord :
    IsNormalColouring square (fun _ : Fin 1 => false) (fun _ => chord) ![1, 0, 1, 0, 1] := by
  unfold IsNormalColouring
  simp only [image_chord]
  refine ⟨fun f => ⟨1, fun _ t => ⟨piece f t, piece_mem f t.2⟩,
    fun _ => ⟨?_, ?_, ?_, ?_⟩, Subsingleton.pairwise, ?_⟩, fun e => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    unfold piece
    split_ifs <;> fun_prop
  · intro s t h
    have h1 := congr_fun (congrArg Subtype.val h) 1
    fin_cases f <;> simp [piece] at h1 <;> exact Subtype.ext h1
  · intro t h0 h1 j
    have a : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun e => h0 (Subtype.ext e.symm))
    have b : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun e => h1 (Subtype.ext e))
    change 0 < piece f t j
    generalize (t : ℝ) = u at a b
    fin_cases f <;> fin_cases j <;> simp [piece] <;> linarith
  · fin_cases f
    · exact ⟨2, 1, by decide,
        by simp [piece, show (2 : Fin 3) + 2 = 1 from rfl],
        by simp [piece, show (1 : Fin 3) + 2 = 0 from rfl]⟩
    · exact ⟨2, 0, by decide,
        by simp [piece, show (2 : Fin 3) + 2 = 1 from rfl],
        by simp [piece]⟩
  · ext x
    simp only [mem_preimage, mem_ofPred_eq, iUnion_const, mem_range]
    have hc := square_faceMap_coords x
    obtain ⟨a0, a1, a2, as, -⟩ := Surface.idealTriangle_facts x
    constructor
    · intro h
      fin_cases f
      · replace h : (x : Fin 3 → ℝ) 2 = 1 / 2 := hc.2.1.symm.trans h
        refine ⟨⟨2 * (x : Fin 3 → ℝ) 1, by constructor <;> linarith⟩, Subtype.ext (funext ?_)⟩
        intro j
        fin_cases j <;> simp [piece] <;> linarith
      · replace h : (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 / 2 := hc.2.2.2.symm.trans h
        refine ⟨⟨2 * (x : Fin 3 → ℝ) 1, by constructor <;> linarith⟩, Subtype.ext (funext ?_)⟩
        intro j
        fin_cases j <;> simp [piece] <;> linarith
    · rintro ⟨t, rfl⟩
      fin_cases f
      · exact hc.2.1.trans (by simp [piece])
      · exact hc.2.2.2.trans (by simp [piece]; ring)
  · have none' : (∀ a : ℝ, ¬ squareEdgeCond e a (1 / 2)) →
        ({p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
          ((p : unitInterval × unitInterval).2 : ℝ) = 1 / 2} ∩ square.edgeSet e).ncard = 0 := by
      intro hu
      refine (congrArg ncard (eq_empty_iff_forall_notMem.2 fun p hp => ?_)).trans
        (ncard_empty _)
      rw [square_edgeSet] at hp
      obtain ⟨h, h'⟩ := hp
      rw [mem_ofPred_eq] at h h'
      exact hu _ (h ▸ h')
    have one : ∀ u : unitInterval, (∀ a : ℝ, squareEdgeCond e a (1 / 2) ↔ a = u) →
        ({p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
          ((p : unitInterval × unitInterval).2 : ℝ) = 1 / 2} ∩ square.edgeSet e).ncard = 1 := by
      intro u hu
      refine ncard_eq_one.2 ⟨chord u, ?_⟩
      ext p
      rw [square_edgeSet, mem_singleton_iff]
      constructor
      · rintro ⟨h, h'⟩
        rw [mem_ofPred_eq] at h h'
        refine square_ext_real ?_ h
        have h'' := (hu _).1 (h ▸ h')
        simpa [chord] using h''
      · rintro rfl
        exact ⟨rfl, (hu _).2 (by simp [chord])⟩
    fin_cases e
    · exact one ⟨1 / 2, by norm_num, by norm_num⟩ fun a => by simp [squareEdgeCond]
    · exact none' fun a => by simp [squareEdgeCond]
    · exact one 1 fun a => by simp [squareEdgeCond]
    · exact none' fun a => by simp [squareEdgeCond]
    · exact one 0 fun a => by simp [squareEdgeCond]

end GluedEdge

end Export.NormalColouringSanity

end
