import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualMargin
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Exists

/-!
# The coordinates of the kites

A point of the surface has coordinates in the kite of one edge only, read from either of its two
darts, and the rays through the corners are in no kite.  So the bands of different edges are
disjoint, every point off the corners lies in a shrunk polygon or in the strip round an edge, and a
graph off the corners stays away from the ends of all thin strips.

## Main results

* `BordismPresentation.StringNets.eq_or_flip_of_edgeKite_eq`: the coordinates are unique.
* `BordismPresentation.StringNets.disjoint_bandDisc`: the bands of two edges are disjoint.
* `BordismPresentation.StringNets.exists_faceDisc_or_edgeKite`: polygons and strips cover.
* `BordismPresentation.StringNets.eventually_margin`: a graph keeps away from the ends.
-/

namespace BordismPresentation.StringNets

open CategoryTheory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)

/-- The half turn keeps the rhombus. -/
theorem one_sub_mem_edgeRhombus {z : ℂ} (hz : z ∈ edgeRhombus) : 1 - z ∈ edgeRhombus := by
  obtain ⟨h1, h2⟩ := hz
  constructor <;> simp <;> linarith

/-- A point has the same name from the two darts of an edge. -/
theorem edgeKite_flip_sub (d : D) {z : ℂ} (hz : z ∈ edgeRhombus) :
    edgeKite Δ d z = edgeKite Δ (M.flip d) (1 - z) := by
  have key : ∀ (d : D) {z : ℂ}, 0 < z.im → edgeKite Δ (M.flip d) z = edgeKite Δ d (1 - z) := by
    intro d z h
    have e : similarity (-1) 1 (1 - z) = z :=
      Complex.ext (by simp) (by simp)
    rw [edgeKite, edgeMap, if_pos h.le, edgeKite, edgeMap,
      if_neg (show ¬ (0 : ℝ) ≤ (1 - z).im by simp; linarith), e]
  rcases lt_trichotomy z.im 0 with h | h | h
  · simpa using (key d (z := 1 - z) (by simpa using h)).symm
  · obtain ⟨h1, h2⟩ := hz
    rw [h, abs_zero] at h1 h2
    have := edgeKite_flip Δ d (v := 0) (u := 1 - z.re) ⟨le_rfl, by norm_num⟩
      ⟨by linarith, by linarith⟩
    rw [sub_sub_cancel, neg_zero] at this
    rw [show z = ⟨z.re, 0⟩ from Complex.ext rfl h, ← this]
    congr 1
    apply Complex.ext <;> simp
  · have := key (M.flip d) h
    rwa [M.flip_flip] at this

/-- Above the interval a kite is in the open polygon on the left. -/
theorem edgeKite_mem_cell (d : D) {z : ℂ} (h0 : 0 < z.im) (h1 : z.im ≤ z.re)
    (h2 : z.re ≤ 1 - z.im) (h4 : z.im < 1 / 2) :
    edgeKite Δ d z ∈ Δ.cell (M.face d) '' openUnitSquare := by
  have hrim := rim_mem (side_range (base := base) d (show (z.re - z.im) / (1 - 2 * z.im) ∈
    Icc (0 : ℝ) 1 from ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩))
  refine ⟨_, homothety_mem_openUnitSquare (r := 1 - 2 * z.im) ⟨by linarith, by linarith⟩ hrim.1, ?_⟩
  rw [show z = ⟨z.re, z.im⟩ from rfl, edgeKite_eq_faceDisc Δ d h0.le]
  rfl

/-- On the interval a kite is on the skeleton. -/
theorem edgeKite_mem_skeleton (d : D) {z : ℂ} (h0 : z.im = 0) (hz : z.re ∈ Icc (0 : ℝ) 1) :
    edgeKite Δ d z ∈ Δ.skeleton := by
  rw [show z = (z.re : ℂ) from Complex.ext (by simp) (by simp [h0]), edgeKite_real Δ d hz]
  exact .inr (mem_iUnion.2 ⟨d, _, hz, rfl⟩)

/-- **The coordinates in the kites are unique.** -/
theorem eq_or_flip_of_edgeKite_eq {d d' : D} {z w : ℂ} (hz : z ∈ edgeRhombus)
    (hw : w ∈ edgeRhombus)
    (e : edgeKite Δ d z = edgeKite Δ d' w) :
    d = d' ∧ z = w ∨ d' = M.flip d ∧ w = 1 - z := by
  have key : ∀ {d d' : D} {z w : ℂ}, z ∈ edgeRhombus → w ∈ edgeRhombus → 0 ≤ z.im → 0 ≤ w.im →
      edgeKite Δ d z = edgeKite Δ d' w → d = d' ∧ z = w ∨ d' = M.flip d ∧ w = 1 - z := by
    intro d d' z w hz hw hz0 hw0 e
    have hre : ∀ {y : ℂ}, y ∈ edgeRhombus → y.re ∈ Ioo (0 : ℝ) 1 := fun {y} hy =>
      ⟨(abs_nonneg _).trans_lt hy.1, by linarith [(abs_nonneg y.im).trans_lt hy.2]⟩
    have hoff : ∀ {y : ℂ}, y ∈ edgeRhombus → 0 < y.im → ∀ d, edgeKite Δ d y ∉ Δ.skeleton := by
      intro y hy h0 d
      obtain ⟨x, hx, hxe⟩ := edgeKite_mem_cell Δ d h0
        (by linarith [hy.1, le_abs_self y.im]) (by linarith [hy.2, le_abs_self y.im])
        (by linarith [hy.1, hy.2, le_abs_self y.im])
      rw [← hxe]
      exact Δ.cell_notMem _ x hx
    rcases hz0.eq_or_lt with hzi | hzi <;> rcases hw0.eq_or_lt with hwi | hwi
    · have e1 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← hzi])
      have e2 : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← hwi])
      rw [e1, e2, edgeKite_real Δ d (Ioo_subset_Icc_self (hre hz)),
        edgeKite_real Δ d' (Ioo_subset_Icc_self (hre hw))] at e
      have he : M.edge d = M.edge d' := by
        by_contra hne
        exact Δ.arc_disjoint d d' hne _ (hre hz) _ (hre hw) e
      rcases (M.edge_eq_iff d d').1 he with rfl | rfl
      · exact .inl ⟨rfl, by rw [e1, e2, Δ.arc_injOn d' (hre hz) (hre hw) e]⟩
      · rw [Δ.arc_flip d _ (Ioo_subset_Icc_self (hre hw))] at e
        have := Δ.arc_injOn d (hre hz) ⟨by linarith [(hre hw).2], by linarith [(hre hw).1]⟩ e
        exact .inr ⟨rfl, Complex.ext (by simp; linarith) (by simp [← hzi, ← hwi])⟩
    · exact absurd (e ▸ edgeKite_mem_skeleton Δ d hzi.symm (Ioo_subset_Icc_self (hre hz)))
        (hoff hw hwi d')
    · exact absurd (e.symm ▸ edgeKite_mem_skeleton Δ d' hwi.symm (Ioo_subset_Icc_self (hre hw)))
        (hoff hz hzi d)
    · rw [edgeKite_eq_sideCone Δ d hz0, edgeKite_eq_sideCone Δ d' hw0] at e
      have h1 := (rimCone_mem squareCentre_mem (sideStart_mem (base := base) d).1
        (sideStart_mem d).2.1 (sideStart_mem d).2.2 (mem_coneTriangle hz hz0)).2 hzi
      have h2 := (rimCone_mem squareCentre_mem (sideStart_mem (base := base) d').1
        (sideStart_mem d').2.1 (sideStart_mem d').2.2 (mem_coneTriangle hw hw0)).2 hwi
      have hf : M.face d = M.face d' := by
        by_contra hne
        exact Δ.cell_disjoint _ _ hne _ h1 _ h2 e
      rw [← hf] at e
      exact .inl (eq_of_sideCone_eq hf (mem_coneTriangle hz hz0) (mem_coneTriangle hw hw0)
        (Δ.cell_injOn _ h1 h2 e))
  rcases le_total 0 z.im with h | h <;> rcases le_total 0 w.im with h' | h'
  · exact key hz hw h h' e
  · rw [edgeKite_flip_sub Δ d' hw] at e
    rcases key hz (one_sub_mem_edgeRhombus hw) h (by simpa using h') e with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inr ⟨by rw [a, M.flip_flip], by rw [b]; simp⟩
    · exact .inl ⟨by simpa [M.flip_flip] using (congrArg M.flip a).symm,
        (sub_right_injective b).symm⟩
  · rw [edgeKite_flip_sub Δ d hz] at e
    rcases key (one_sub_mem_edgeRhombus hz) hw (by simpa using h) h' e with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inr ⟨a.symm, b.symm⟩
    · exact .inl ⟨by rw [a, M.flip_flip], by rw [b]; simp⟩
  · rw [edgeKite_flip_sub Δ d hz, edgeKite_flip_sub Δ d' hw] at e
    rcases key (one_sub_mem_edgeRhombus hz) (one_sub_mem_edgeRhombus hw) (by simpa using h)
      (by simpa using h') e with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨by simpa [M.flip_flip] using congrArg M.flip a, sub_right_injective b⟩
    · refine .inr ⟨by simpa [M.flip_flip] using congrArg M.flip a, ?_⟩
      linear_combination -b

/-- The rays through the corners are in no kite. -/
theorem edgeKite_ray_ne {d d' : D} {v u : ℝ} (hv : v ∈ Ico (0 : ℝ) (1 / 4))
    (hu : u = v ∨ u = 1 - v) {w : ℂ} (hw : w ∈ edgeRhombus) (hw4 : |w.im| < 1 / 4) :
    edgeKite Δ d ⟨u, v⟩ ≠ edgeKite Δ d' w := by
  wlog hw0 : 0 ≤ w.im generalizing d' w with H
  · rw [edgeKite_flip_sub Δ d' hw]
    exact H (one_sub_mem_edgeRhombus hw)
      (by rwa [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]) (by simp; linarith)
  intro e
  have hd : 0 < 1 - 2 * v := by linarith [hv.2]
  rcases hv.1.eq_or_lt with rfl | h0
  · refine edgeKite_notMem_point Δ d' hw (e ▸ ?_)
    have hu' : u = 0 ∨ u = 1 := hu.imp id fun h => by linarith
    rw [show (⟨u, 0⟩ : ℂ) = (u : ℂ) from Complex.ext (by simp) (by simp),
      edgeKite_real Δ d (by rcases hu' with rfl | rfl <;> norm_num)]
    rcases hu' with rfl | rfl
    · exact ⟨_, (Δ.arc_zero d).symm⟩
    · exact ⟨M.vert (M.flip d), by
        rw [← Δ.arc_zero, Δ.arc_flip d 0 ⟨le_rfl, zero_le_one⟩, sub_zero]⟩
  obtain ⟨x, hx, hxe⟩ := edgeKite_mem_cell Δ d (z := ⟨u, v⟩) h0
    (by rcases hu with rfl | rfl <;> simp <;> linarith [hv.2])
    (by rcases hu with rfl | rfl <;> simp <;> linarith [hv.2]) (by simp; linarith [hv.2])
  have hwi : 0 < w.im := by
    refine hw0.lt_of_ne' fun h => Δ.cell_notMem (M.face d) x hx ?_
    rw [hxe, e]
    exact edgeKite_mem_skeleton Δ d' h
      ⟨((abs_nonneg _).trans_lt hw.1).le, by linarith [(abs_nonneg w.im).trans_lt hw.2]⟩
  rw [edgeKite_eq_sideCone Δ d (z := ⟨u, v⟩) h0.le, edgeKite_eq_sideCone Δ d' hw0] at e
  set s : ℝ := coneTime ⟨u, v⟩ with hs
  have hs01 : s = 0 ∨ s = 1 := by
    rcases hu with rfl | rfl
    · exact .inl (by simp [hs, coneTime])
    · refine .inr ?_
      simp only [hs, coneTime]
      rw [div_eq_one_iff_eq hd.ne']
      ring
  have hsI : s ∈ Icc (0 : ℝ) 1 := by rcases hs01 with h | h <;> simp [h]
  set p := sideStart base d + sideDuration base d * s with hp
  have hpI : p ∈ Icc (0 : ℝ) 1 := side_range d hsI
  have eform : sideCone base d ⟨u, v⟩ = squareCentre + (1 - 2 * v) • (rim p - squareCentre) := by
    simp [sideCone, rimCone, hp, hs]
  rw [eform] at e
  have hm1 : squareCentre + (1 - 2 * v) • (rim p - squareCentre) ∈ openUnitSquare := by
    have := homothety_mem_openUnitSquare (r := 1 - 2 * v) ⟨hd.le, by linarith⟩ (rim_mem hpI).1
    rwa [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm] at this
  obtain ⟨a0, a1, a2⟩ := sideStart_mem (base := base) d'
  have hwt := mem_coneTriangle hw hw0
  have hm2 := (rimCone_mem squareCentre_mem a0 a1 a2 hwt).2 hwi
  have hf : M.face d = M.face d' := by
    by_contra hne
    exact Δ.cell_disjoint _ _ hne _ hm1 _ hm2 e
  rw [← hf] at e
  have e' := Δ.cell_injOn _ hm1 hm2 e
  simp only [rimCone, add_sub_cancel_left, add_right_inj] at e'
  obtain ⟨t1, t2⟩ := cone_time_mem a0 a1 a2 hwt
  rw [add_sub_cancel_left] at t1 t2
  have hpq : rim p = rim (sideStart base d' + sideDuration base d' * coneTime w) :=
    eq_of_sameRay isPiece_unitSquare.convex
      (show squareCentre ∈ interior unitSquare by rw [interior_unitSquare]; exact squareCentre_mem)
      (rim_mem_frontier hpI) (rim_mem_frontier (Ico_subset_Icc_self t2))
      (.inr (.inr ⟨_, _, hd, by linarith [hwt.2.1, hwt.2.2], e'⟩))
  -- a multiple of the duration against a time strictly between two
  have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 (M.face d))).length := by
    exact_mod_cast length_walk_pos (base := base) (M.face d)
  have hlen : ((_root_.StringNet.walk M (base.1 (M.face d'))).length : ℝ) =
      (_root_.StringNet.walk M (base.1 (M.face d))).length := by rw [hf]
  rcases hpI.2.lt_or_eq with hp1 | hp1
  · have := rim_injOn ⟨hpI.1, hp1⟩ t2 hpq
    rw [← this, hp, sideStart, sideDuration, sideStart, sideDuration, hlen] at t1
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ((sideIndex base d : ℕ) : ℝ) + s = j := by
      rcases hs01 with h | h
      · exact ⟨sideIndex base d, by rw [h, add_zero]⟩
      · exact ⟨sideIndex base d + 1, by rw [h]; push_cast; ring⟩
    rw [one_div, inv_mul_eq_div, ← add_div, hj, ← one_div, ← add_div] at t1
    have h1 : ((sideIndex base d' : ℕ) : ℝ) < j := (div_lt_div_iff_of_pos_right hn).1 t1.1
    have h2 : (j : ℝ) < ((sideIndex base d' : ℕ) : ℝ) + 1 := (div_lt_div_iff_of_pos_right hn).1 t1.2
    norm_cast at h1 h2
    omega
  · have h10 : rim 1 = rim 0 := by norm_num [rim, Complex.ext_iff]
    rw [hp1, h10] at hpq
    have := rim_injOn ⟨le_rfl, one_pos⟩ t2 hpq
    linarith [t1.1]

variable {η : ℝ}

/-- The height of a point of a band in its kite. -/
theorem abs_bandAffine_im_le (hη : 0 ≤ η) {z : ℂ} (hz : z ∈ unitSquare) :
    |(bandAffine η z).im| ≤ η := by
  rw [bandAffine_apply]
  simp only
  rw [abs_mul, abs_of_nonneg hη]
  exact mul_le_of_le_one_right hη (abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)

/-- **The bands of different edges are disjoint.** -/
theorem disjoint_bandDisc (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {d d' : D} (h : M.edge d ≠ M.edge d') :
    Disjoint (bandDisc Δ η d '' unitSquare) (bandDisc Δ η d' '' unitSquare) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  rcases eq_or_flip_of_edgeKite_eq Δ (bandAffine_mem hη hw) (bandAffine_mem hη hz) e with
      ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact h rfl
  · exact h ((M.edge_eq_iff _ _).2 (.inr rfl)).symm

/-- **The shrunk polygons and the strips round the edges cover the surface off the corners.** -/
theorem exists_faceDisc_or_edgeKite (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {y : S}
    (hy : y ∉ range Δ.point) :
    (∃ f, y ∈ faceDisc Δ η f '' openUnitSquare) ∨
      ∃ d, ∃ v ∈ Icc (0 : ℝ) η, ∃ u ∈ Icc v (1 - v), y = edgeKite Δ d ⟨u, v⟩ := by
  rcases Δ.cover y with (hp | ha) | hc
  · exact absurd hp hy
  · obtain ⟨d, x, hx, rfl⟩ := mem_iUnion.1 ha
    refine .inr ⟨d, 0, ⟨le_rfl, hη.1.le⟩, x, by simpa using hx, ?_⟩
    rw [show (⟨x, 0⟩ : ℂ) = (x : ℂ) from Complex.ext (by simp) (by simp), edgeKite_real Δ d hx]
  obtain ⟨f, z, hz, rfl⟩ := mem_iUnion.1 hc
  by_cases hin : z ∈ AffineMap.homothety squareCentre (1 - 2 * η) '' openUnitSquare
  · obtain ⟨w, hw, rfl⟩ := hin
    exact .inl ⟨f, w, hw, rfl⟩
  obtain ⟨⟨a, b⟩, c, e⟩ := hz
  set v := min (min z.re (1 - z.re)) (min z.im (1 - z.im)) with hv
  have hv0 : 0 < v := lt_min (lt_min a (by linarith)) (lt_min c (by linarith))
  have hvη : v ≤ η := not_lt.1 fun hlt => hin <| by
    rw [mem_shrunk_iff ⟨hη.1, by linarith [hη.2]⟩]
    simp only [hv, lt_min_iff] at hlt
    exact ⟨⟨hlt.1.1, by linarith [hlt.1.2]⟩, hlt.2.1, by linarith [hlt.2.2]⟩
  have hd : 0 < 1 - 2 * v := by linarith [hη.2]
  have v1 : v ≤ z.re := (min_le_left _ _).trans (min_le_left _ _)
  have v2 : v ≤ 1 - z.re := (min_le_left _ _).trans (min_le_right _ _)
  have v3 : v ≤ z.im := (min_le_right _ _).trans (min_le_left _ _)
  have v4 : v ≤ 1 - z.im := (min_le_right _ _).trans (min_le_right _ _)
  set w : ℂ := ⟨(z.re - v) / (1 - 2 * v), (z.im - v) / (1 - 2 * v)⟩ with hw
  have hwS : w ∈ unitSquare := ⟨⟨div_nonneg (by linarith) hd.le,
    (div_le_one hd).2 (by linarith)⟩, div_nonneg (by linarith) hd.le,
    (div_le_one hd).2 (by linarith)⟩
  have hwo : w ∉ openUnitSquare := fun h => by
    obtain ⟨⟨o1, o2⟩, o3, o4⟩ := h
    rw [hw, lt_div_iff₀ hd, zero_mul] at o1 o3
    rw [hw, div_lt_one hd] at o2 o4
    have : v < v := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    exact lt_irrefl v this
  obtain ⟨t, ht, htw⟩ := exists_rim_eq ⟨hwS, hwo⟩
  obtain ⟨j, s, hs, rfl⟩ := exists_part_time (length_walk_pos (base := base) f) ht
  refine .inr ⟨(_root_.StringNet.walk M (base.1 f)).get j, v, ⟨hv0.le, hvη⟩,
    v + (1 - 2 * v) * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩
  obtain ⟨e₁, e₂⟩ := sideStart_get (base := base) j rfl
  rw [edgeKite_eq_faceDisc Δ _ hv0.le, face_side, sideLinePoint, e₁, e₂, add_sub_cancel_left,
    mul_div_cancel_left₀ _ hd.ne', one_div, inv_mul_eq_div, ← add_div, htw, faceDisc,
    Function.comp_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  congr 1
  apply Complex.ext <;> simp [hw, squareCentre] <;> field_simp <;> ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [T2Space S]

/-- **At all small heights a graph keeps away from the ends of the strips.** -/
theorem eventually_margin (G : ColouredGraph C σ (range Δ.point)ᶜ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, ∀ v ∈ Icc (0 : ℝ) η, ∀ u ∈ Icc v (1 - v),
      edgeKite Δ d ⟨u, v⟩ ∈ G.support → u ∈ Ioo (2 * η) (1 - 2 * η) := by
  obtain ⟨ρ, hρ, hgap⟩ := exists_gap Δ G
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (ρ / 8) (1 / 8) from
    lt_min (by linarith) (by norm_num))] with η hη d v hv u hu hs
  have h1 : η < ρ / 8 := hη.2.trans_le (min_le_left _ _)
  have h2 : η < 1 / 8 := hη.2.trans_le (min_le_right _ _)
  have hd : 0 < 1 - 2 * v := by linarith [hv.2]
  rw [edgeKite_eq_faceDisc Δ d hv.1] at hs
  have hs' : (u - v) / (1 - 2 * v) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hu.1]) hd.le, (div_le_one hd).2 (by linarith [hu.2])⟩
  refine ⟨?_, ?_⟩ <;> by_contra hc <;>
    refine hgap d v ⟨hv.1, by linarith [hv.2]⟩ _ hs' ?_ hs
  · exact .inl ((div_lt_iff₀ hd).2 (by nlinarith [hv.1, hv.2, not_lt.1 hc]))
  · exact .inr ((lt_div_iff₀ hd).2 (by nlinarith [hv.1, hv.2, not_lt.1 hc]))

end BordismPresentation.StringNets
