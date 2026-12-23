/-
A chart of the stratum of the apex in the cone on a join of spheres.
-/
import Canon.Lemmas.DefectTQFT.Bord.ModelFacets
import Canon.Lemmas.DefectTQFT.Bord.Relabel
import Canon.Lemmas.DefectTQFT.SmoothBord.IsoOrientation
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# A chart at the apex of a model

In the cone on the join of the boundary of a `k`-simplex with a sphere, the stratum of the apex is
the cone on that boundary.  The differences of the coordinates of the vertices of the simplex are a
chart of it, of one sign for all simplices.

## Main definition and result

* `DefectTQFT.StratifiedComplex.modelChart`: the chart.
* `DefectTQFT.StratifiedComplex.isOriented_modelChart`: it is oriented.
-/

open Filter Topology SignedModel OrientedStratified Finset
open scoped Manifold

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {k : ℕ}

/-- The vertices of a `k`-simplex around the origin of `ℝ^k`, of sum zero. -/
def simplexVector (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of (Fin.cons (fun _ => -1) fun i j => if i = j then 1 else 0)

theorem det_simplexVector (b : Fin (k + 1)) :
    ((simplexVector k).submatrix b.succAbove id).det = (-1) ^ (b : ℕ) := by
  have h0 : ∑ j, simplexVector k j = 0 := funext fun l =>
    (Finset.sum_apply l univ fun j l => simplexVector k j l).trans
      ((Fin.sum_univ_succ _).trans (by simp [simplexVector]))
  rw [Matrix.submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det _ h0 b 0]
  have h1 : (simplexVector k).submatrix (Fin.succAbove 0) id = 1 := by
    ext i j
    simp [simplexVector, Matrix.one_apply]
  rw [h1, Matrix.det_one]
  simp [Int.negOnePow_def, Units.smul_def]

/-- The non-negative coordinates of `z` for the vertices around the origin, one of them zero. -/
def excess (z : Fin k → ℝ) (j : Fin (k + 1)) : ℝ :=
  (Fin.cons 0 z : Fin (k + 1) → ℝ) j - univ.inf' univ_nonempty (Fin.cons 0 z : Fin (k + 1) → ℝ)

theorem excess_nonneg (z : Fin k → ℝ) (j : Fin (k + 1)) : 0 ≤ excess z j :=
  sub_nonneg.2 (inf'_le _ (mem_univ j))

theorem exists_excess_eq_zero (z : Fin k → ℝ) : ∃ j, excess z j = 0 := by
  obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' univ_nonempty (Fin.cons 0 z : Fin (k + 1) → ℝ)
  exact ⟨j, sub_eq_zero.2 hj.symm⟩

theorem continuous_excess (j : Fin (k + 1)) : Continuous fun z : Fin k → ℝ => excess z j := by
  have h : ∀ j : Fin (k + 1), Continuous fun z : Fin k → ℝ => (Fin.cons 0 z : Fin (k + 1) → ℝ) j :=
    Fin.cases continuous_const fun j => continuous_apply j
  exact (h j).sub (Continuous.finset_inf'_apply _ fun i _ => h i)

/-- The coordinates of `z` for the vertices `0, 2, …, 2 k` of the simplex, cut off where their sum
exceeds one, and the rest for the vertex `2 (k + 1)`. -/
def conePlace (z : Fin k → ℝ) (v : ℕ) : ℝ :=
  (∑ j : Fin (k + 1), if v = 2 * (j : ℕ) then excess z j / max 1 (∑ i, excess z i) else 0) +
    if v = 2 * (k + 1) then 1 - (∑ i, excess z i) / max 1 (∑ i, excess z i) else 0

theorem conePlace_vertex (z : Fin k → ℝ) (j : Fin (k + 1)) :
    conePlace z (2 * j) = excess z j / max 1 (∑ i, excess z i) := by
  rw [conePlace, if_neg (by omega), add_zero, sum_eq_single j fun i _ hij => if_neg ?_]
  · exact if_pos rfl
  · exact fun h => absurd (mem_univ j) h
  · exact fun h => hij (Fin.ext (by omega))

theorem conePlace_apex (z : Fin k → ℝ) :
    conePlace z (2 * (k + 1)) = 1 - (∑ i, excess z i) / max 1 (∑ i, excess z i) := by
  rw [conePlace, if_pos rfl, sum_eq_zero fun i _ => if_neg (by omega), zero_add]

theorem continuous_conePlace : Continuous (conePlace (k := k)) := by
  have h1 : Continuous fun z : Fin k → ℝ => ∑ i, excess z i :=
    continuous_finsetSum _ fun i _ => continuous_excess i
  have h2 : Continuous fun z : Fin k → ℝ => max 1 (∑ i, excess z i) := continuous_const.max h1
  have h3 : ∀ z : Fin k → ℝ, max 1 (∑ i, excess z i) ≠ 0 := fun z =>
    (one_pos.trans_le (le_max_left _ _)).ne'
  refine continuous_pi fun v => (continuous_finsetSum _ fun j _ => ?_).add ?_
  · split_ifs
    · exact (continuous_excess j).div h2 h3
    · exact continuous_const
  · split_ifs
    · exact continuous_const.sub (h1.div h2 h3)
    · exact continuous_const

/-- The vertices `0, 2, …, 2 (k + 1)` except `2 b`. -/
def modelFacet (k b : ℕ) : Finset ℕ := ((range (k + 2)).erase b).image (2 * ·)

theorem card_modelFacet {b : ℕ} (hb : b ≤ k) : (modelFacet k b).card = k + 1 := by
  rw [modelFacet, card_image_of_injective _ fun i j (h : 2 * i = 2 * j) => by omega,
    card_erase_of_mem (mem_range.2 (by omega)), card_range]
  rfl

theorem apex_mem_modelFacet {b : ℕ} (hb : b ≤ k) : 2 * (k + 1) ∈ modelFacet k b :=
  mem_image_of_mem _ (mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩)

theorem two_mul_notMem_modelFacet (k b : ℕ) : 2 * b ∉ modelFacet k b := fun h => by
  obtain ⟨i, hi, hib⟩ := mem_image.1 h
  exact (mem_erase.1 hi).1 (by omega)

theorem orderEmbOfFin_modelFacet {b : ℕ} (hs : (modelFacet k b).card = k + 1) (i : Fin (k + 1)) :
    (modelFacet k b).orderEmbOfFin hs i = 2 * if (i : ℕ) < b then (i : ℕ) else i + 1 := by
  refine (congrFun (orderEmbOfFin_unique hs (f := fun i : Fin (k + 1) =>
    2 * if (i : ℕ) < b then (i : ℕ) else i + 1) (fun i => ?_) fun i j hij => ?_) i).symm
  · refine mem_image_of_mem _ (mem_erase.2 ⟨?_, mem_range.2 ?_⟩) <;> split_ifs <;> omega
  · have : (i : ℕ) < j := hij
    simp only
    split_ifs <;> omega

/-- The differences of coordinates on a facet, as a function of the coordinates of the facet. -/
theorem exists_affine_modelFacet (h0 : 0 < k) {b : ℕ} (hb : b ≤ k)
    (hs : (modelFacet k b).card = k + 1) : ∃ A : (Fin k → ℝ) → Fin k → ℝ,
      (∀ v, HasLocalDegree ((-1) ^ k * (-1) ^ b) A v) ∧ ∀ y : ℕ → ℝ, y (2 * b) = 0 →
        ∑ v ∈ modelFacet k b, y v = 1 →
          (fun j : Fin k => y (2 * (j + 1)) - y 0) = A (simplexCoords hs y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  let B : Fin (k + 2) := ⟨b, Nat.lt_succ_of_le hb⟩
  have hsign (m : ℕ) : sign ((-1) ^ m) * (-1) ^ m = 1 := by
    rw [sign]
    push_cast
    rw [← mul_pow]
    norm_num
  have h1 := hasLocalDegree_affine (σ := (-1) ^ (k + 1))
    (M := (simplexVector (k + 1)).submatrix (Fin.last (k + 1)).succAbove id)
    (by rw [det_simplexVector, Fin.val_last, hsign]; exact one_pos)
    (fun j => if j = 0 then 1 else 0)
  have h2 := hasLocalDegree_affine (σ := (-1) ^ b)
    (M := ((simplexVector (k + 1)).submatrix B.succAbove id).transpose)
    (by rw [Matrix.det_transpose, det_simplexVector, hsign]; exact one_pos) 0
  refine ⟨_, fun v => (h1 v).comp (h2 _), fun y hy hsum => funext fun l => ?_⟩
  have hu : ∀ j : Fin (k + 1), ((simplexVector (k + 1)).submatrix (Fin.last (k + 1)).succAbove
      id).mulVec (simplexCoords hs y) j + (if j = 0 then 1 else 0) =
        y ((modelFacet (k + 1) b).orderEmbOfFin hs j.castSucc) := by
    refine Fin.cases ?_ fun j => ?_
    · have h3 : ∑ i, y ((modelFacet (k + 1) b).orderEmbOfFin hs i) = 1 := by
        rw [← hsum]
        conv_rhs => rw [← map_orderEmbOfFin_univ _ hs, sum_map]
        rfl
      rw [Fin.sum_univ_succ] at h3
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, simplexVector,
        Fin.succAbove_last, Fin.castSucc_zero, Matrix.of_apply, Fin.cons_zero, id, if_pos,
        simplexCoords, neg_mul, one_mul, sum_neg_distrib]
      linarith
    · simp [Matrix.mulVec, dotProduct, simplexVector, simplexCoords]
  have hB : ∀ j : Fin (k + 1), (2 * (B.succAbove j : ℕ)) =
      (modelFacet (k + 1) b).orderEmbOfFin hs j.castSucc := fun j => by
    rw [orderEmbOfFin_modelFacet, Fin.val_castSucc]
    by_cases h : (j : ℕ) < b
    · rw [Fin.succAbove_of_castSucc_lt B j (Fin.lt_def.2 h), if_pos h]
      rfl
    · rw [Fin.succAbove_of_le_castSucc B j (Fin.le_def.2 (not_lt.1 h)), if_neg h]
      rfl
  have h4 := Fin.sum_univ_succAbove
    (fun i : Fin (k + 2) => simplexVector (k + 1) i l * y (2 * (i : ℕ))) B
  rw [Fin.sum_univ_succ] at h4
  have h5 : ∑ i : Fin (k + 1), simplexVector (k + 1) i.succ l * y (2 * (i.succ : ℕ)) =
      y (2 * (l + 1)) := by simp [simplexVector]
  have h6 : ∑ i, simplexVector (k + 1) (B.succAbove i) l * y (2 * (B.succAbove i : ℕ)) =
      y (2 * (l + 1)) - y 0 := by
    rw [h5, hy, mul_zero, zero_add] at h4
    rw [← h4]
    simp [simplexVector]
    ring
  change y (2 * (l + 1)) - y 0 = ∑ i, simplexVector (k + 1) (B.succAbove i) l * _ + 0
  rw [← h6, add_zero]
  exact sum_congr rfl fun j _ => by rw [hB, ← hu]; rfl

section Model

variable {n c : ℕ} {L : Fin (n + 1) → Type u} (x : Σ i, L i) (o : ℤˣ)
  (S : StratifiedComplex L (x.1 + 1))

/-- The cone on the join of the boundary of the `k`-simplex with `S`. -/
abbrev modelCone (hk : k + c = x.1) : StratifiedComplex L c :=
  coneOver (joinSphere (c + 1) x o S) (2 * (k + 1)) x (by omega)

variable {x o S} {hk : k + c = x.1}

theorem label_modelCone_of_subset {b : ℕ} (hb : b ≤ k) {T : Finset ℕ} (hT : T.Nonempty)
    (h : T ⊆ modelFacet k b) : (modelCone x o S hk).label T = some x := by
  have hu : ∀ v ∈ T.erase (2 * (k + 1)), ∃ j < k + 1, j ≠ b ∧ 2 * j = v := fun v hv => by
    obtain ⟨hva, hv⟩ := mem_erase.1 hv
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (h hv)
    obtain ⟨hjb, hj⟩ := mem_erase.1 hj
    have := mem_range.1 hj
    exact ⟨j, by omega, hjb, rfl⟩
  rw [label_coneOver]
  split_ifs with h1
  · rfl
  have hr : (x.1 : ℕ) + 1 - (c + 1) + 1 = k + 1 := by omega
  refine label_joinSphere_of (fun h2 => ((erase_eq_empty_iff _ _).1 h2).elim hT.ne_empty h1) ?_
    (by omega) (.inl ⟨eq_empty_of_forall_notMem fun j hj => ?_, rfl⟩)
  · rw [hr]
    refine (ssubset_iff_of_subset fun j hj => ?_).2 ⟨b, mem_range.2 (by omega), fun hj => ?_⟩
    · obtain ⟨i, hi, -, hij⟩ := hu _ (mem_evenPart.1 hj)
      exact mem_range.2 (by omega)
    · obtain ⟨i, -, hib, hij⟩ := hu _ (mem_evenPart.1 hj)
      exact hib (by omega)
  · obtain ⟨i, -, -, hi⟩ := hu _ (mem_oddPart.1 hj)
    omega

theorem exists_subset_modelFacet {w : (modelCone x o S hk).Space} (ha : 0 < w.1 (2 * (k + 1)))
    (hw : w ∈ (modelCone x o S hk).indexSet x.1) :
    ∃ b ≤ k, (modelCone x o S hk).support w.1 ⊆ modelFacet k b := by
  obtain ⟨y, hy, hyx⟩ := hw
  set T := (modelCone x o S hk).support w.1 with hT
  have haT : 2 * (k + 1) ∈ T := (ne_zero_iff_mem_support w _).1 ha.ne'
  have hy' := (label_coneOver T).symm.trans hy
  split_ifs at hy' with h1
  · refine ⟨0, Nat.zero_le k, ?_⟩
    rw [h1, singleton_subset_iff]
    exact mem_image_of_mem _ (mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩)
  obtain ⟨-, hE, -, ⟨h3, -⟩ | ⟨h3, h4⟩⟩ := label_joinSphere_eq hy'
  · rw [show (x.1 : ℕ) + 1 - (c + 1) + 1 = k + 1 by omega] at hE
    obtain ⟨b, hb, hbn⟩ := exists_of_ssubset hE
    refine ⟨b, Nat.lt_succ_iff.1 (mem_range.1 hb), fun v hv => ?_⟩
    by_cases hva : v = 2 * (k + 1)
    · exact mem_image.2 ⟨k + 1, mem_erase.2 ⟨by have := mem_range.1 hb; omega,
        mem_range.2 (by omega)⟩, hva.symm⟩
    have hv' := mem_erase.2 ⟨hva, hv⟩
    rcases Nat.even_or_odd' v with ⟨j, rfl | rfl⟩
    · have hj := mem_evenPart.2 hv'
      exact mem_image_of_mem _ (mem_erase.2 ⟨fun h => hbn (h ▸ hj),
        mem_range.2 ((mem_range.1 (hE.subset hj)).trans (Nat.lt_succ_self _))⟩)
    · exact absurd (mem_oddPart.2 hv') (by rw [h3]; exact notMem_empty j)
  · have h5 := S.card_le h4
    have := (nonempty_iff_ne_empty.2 h3).card_pos
    omega

theorem isTop_modelFacet {b : ℕ} (hb : b ≤ k) :
    (modelCone x o S hk).IsTop (modelFacet k b) := by
  have hc := card_modelFacet hb
  exact ⟨x, label_modelCone_of_subset hb (card_pos.1 (by omega)) subset_rfl, by omega⟩

theorem orient_modelFacet (h0 : 0 < k) {b : ℕ} (hb : b ≤ k) :
    (modelCone x o S hk).orient (modelFacet k b) = o * (-1) ^ b := by
  have hc := card_modelFacet hb
  have he : (modelFacet k b).erase (2 * (k + 1)) = ((range (k + 1)).erase b).image (2 * ·) := by
    ext v
    simp only [modelFacet, mem_erase, mem_image, mem_range]
    constructor
    · rintro ⟨hv, j, ⟨hjb, hj⟩, rfl⟩
      exact ⟨j, ⟨hjb, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨hjb, hj⟩, rfl⟩
      exact ⟨by omega, j, ⟨hjb, by omega⟩, rfl⟩
  have hev : evenPart (((range (k + 1)).erase b).image (2 * ·)) = (range (k + 1)).erase b := by
    ext j
    rw [mem_evenPart, mem_image]
    exact ⟨fun ⟨i, hi, hij⟩ => (show i = j by omega) ▸ hi, fun h => ⟨j, h, rfl⟩⟩
  have hod : oddPart (((range (k + 1)).erase b).image (2 * ·)) = ∅ :=
    eq_empty_of_forall_notMem fun j hj => by
      obtain ⟨i, -, hi⟩ := mem_image.1 (mem_oddPart.1 hj)
      omega
  have hne : modelFacet k b ≠ {2 * (k + 1)} := fun h => by
    rw [h, card_singleton] at hc
    omega
  have hT := isTop_modelFacet (x := x) (o := o) (S := S) (hk := hk) hb
  have hJ : (joinSphere (c + 1) x o S).IsTop (((range (k + 1)).erase b).image (2 * ·)) := by
    refine ⟨x, ?_, ?_⟩
    · have h1 := label_modelCone_of_subset (x := x) (o := o) (S := S) (hk := hk) hb
        (card_pos.1 (by omega)) subset_rfl
      rwa [label_coneOver, if_neg hne, he] at h1
    · rw [← he, card_erase_of_mem (apex_mem_modelFacet hb), hc]
      omega
  have hr : (x.1 : ℕ) + 1 - (c + 1) + 1 = k + 1 := by omega
  rw [orient_coneOver hT hne, he, orient_joinSphere hJ, hev, hod, hr, if_pos rfl, mul_one,
    image_empty, shuffleSign_singleton_right, filter_false_of_mem fun v hv => ?_,
    sdiff_erase_self (mem_range.2 (by omega)), sum_singleton]
  · simp [shuffleSign]
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
    have := mem_range.1 (mem_of_mem_erase hj)
    omega

theorem sum_modelFacet {b : ℕ} (hb : b ≤ k) {w : ℕ → ℝ} (hw : w (2 * b) = 0) :
    ∑ v ∈ modelFacet k b, w v = ∑ j : Fin (k + 1), w (2 * j) + w (2 * (k + 1)) := by
  rw [modelFacet, sum_image fun i _ j _ (h : 2 * i = 2 * j) => by omega,
    ← add_zero (∑ j ∈ (range (k + 2)).erase b, w (2 * j)), ← hw,
    sum_erase_add _ _ (mem_range.2 (by omega)), sum_range_succ, sum_range]

theorem conePlace_eq_zero {z : Fin k → ℝ} {b : Fin (k + 1)} (hb : excess z b = 0) {v : ℕ}
    (hv : v ∉ modelFacet k b) : conePlace z v = 0 := by
  have hva : v ≠ 2 * (k + 1) := by
    rintro rfl
    exact hv (apex_mem_modelFacet (Nat.lt_succ_iff.1 b.2))
  rw [conePlace, if_neg hva, add_zero]
  refine sum_eq_zero fun j _ => ?_
  split_ifs with h
  · obtain rfl : j = b := by
      by_contra hjb
      exact hv (h ▸ mem_image_of_mem _ (mem_erase.2
        ⟨fun h' => hjb (Fin.ext h'), mem_range.2 (by omega)⟩))
    rw [hb, zero_div]
  · rfl

theorem conePlace_mem_points (z : Fin k → ℝ) : conePlace z ∈ (modelCone x o S hk).points := by
  obtain ⟨b, hb⟩ := exists_excess_eq_zero z
  have hbk : (b : ℕ) ≤ k := Nat.lt_succ_iff.1 b.2
  have hM : 0 < max 1 (∑ i, excess z i) := one_pos.trans_le (le_max_left _ _)
  have hs : 0 ≤ 1 - (∑ i, excess z i) / max 1 (∑ i, excess z i) :=
    sub_nonneg.2 ((div_le_one hM).2 (le_max_right _ _))
  refine mem_points_of_mem_faces (isTop_modelFacet hbk).mem_faces (fun v => ?_)
    (fun v hv => conePlace_eq_zero hb hv) ?_
  · refine add_nonneg (sum_nonneg fun j _ => ?_) ?_
    · split_ifs
      exacts [div_nonneg (excess_nonneg z j) hM.le, le_rfl]
    · split_ifs
      exacts [hs, le_rfl]
  · rw [sum_modelFacet hbk (by rw [conePlace_vertex, hb, zero_div]), conePlace_apex]
    simp only [conePlace_vertex]
    rw [← sum_div]
    ring

variable (x o S hk) in
/-- The point of the stratum of the apex with given coordinates. -/
def conePoint (z : Fin k → ℝ) : (modelCone x o S hk).indexSet x.1 :=
  ⟨⟨conePlace z, conePlace_mem_points z⟩, x, by
    obtain ⟨b, hb⟩ := exists_excess_eq_zero z
    have hw := (conePlace_mem_points (x := x) (o := o) (S := S) (hk := hk) z).2.2.1
    exact label_modelCone_of_subset (Nat.lt_succ_iff.1 b.2) (nonempty_of_mem_faces hw) fun v hv =>
      by_contra fun hv' => (mem_support.1 hv).2 (conePlace_eq_zero hb hv'), rfl⟩

theorem excess_eq {w : (modelCone x o S hk).Space} {b : ℕ} (hb : b ≤ k)
    (hw : (modelCone x o S hk).support w.1 ⊆ modelFacet k b) (j : Fin (k + 1)) :
    excess (fun j : Fin k => w.1 (2 * (j + 1)) - w.1 0) j = w.1 (2 * j) := by
  have hb0 : w.1 (2 * b) = 0 := eq_zero_of_support_subset w hw (two_mul_notMem_modelFacet k b)
  have hy : ∀ j : Fin (k + 1), (Fin.cons 0 fun j : Fin k => w.1 (2 * (j + 1)) - w.1 0 :
      Fin (k + 1) → ℝ) j = w.1 (2 * j) - w.1 0 := Fin.cases (by simp) fun j => by simp
  have hinf : univ.inf' univ_nonempty (Fin.cons 0 fun j : Fin k => w.1 (2 * (j + 1)) - w.1 0 :
      Fin (k + 1) → ℝ) = -w.1 0 := by
    refine le_antisymm ?_ (le_inf' _ _ fun j _ => ?_)
    · refine (inf'_le _ (mem_univ (⟨b, Nat.lt_succ_of_le hb⟩ : Fin (k + 1)))).trans ?_
      rw [hy, hb0, zero_sub]
    · rw [hy]
      linarith [w.2.1 (2 * j)]
  rw [excess, hy, hinf]
  ring

theorem sum_excess_eq {w : (modelCone x o S hk).Space} {b : ℕ} (hb : b ≤ k)
    (hw : (modelCone x o S hk).support w.1 ⊆ modelFacet k b) :
    ∑ j, excess (fun j : Fin k => w.1 (2 * (j + 1)) - w.1 0) j = 1 - w.1 (2 * (k + 1)) := by
  have h1 := sum_eq_one _ w (subset_vertexFinset (isTop_modelFacet hb).mem_faces) hw
  rw [sum_modelFacet hb (eq_zero_of_support_subset w hw (two_mul_notMem_modelFacet k b))] at h1
  simp only [excess_eq hb hw]
  linarith

variable (x o S hk) in
/-- The chart of the stratum of the apex, with the sign `κ`. -/
def modelChart (κ : ℤˣ) :
    OpenPartialHomeomorph ((modelCone x o S hk).indexSet x.1) (SignedModel (fullSpace k)) where
  toFun w := (κ, ⟨fun j => w.1.1 (2 * (j + 1)) - w.1.1 0, Set.mem_univ _⟩)
  invFun p := conePoint x o S hk p.2
  source := {w | 0 < w.1.1 (2 * (k + 1))}
  target := {p | p.1 = κ ∧ ∑ j, excess (p.2 : Fin k → ℝ) j < 1}
  map_source' w hw := by
    obtain ⟨b, hb, hwb⟩ := exists_subset_modelFacet hw w.2
    exact ⟨rfl, (sum_excess_eq hb hwb).trans_lt (sub_lt_self 1 hw)⟩
  map_target' p hp := by
    change 0 < conePlace (p.2 : Fin k → ℝ) (2 * (k + 1))
    rw [conePlace_apex, max_eq_left hp.2.le, div_one]
    exact sub_pos.2 hp.2
  left_inv' w hw := by
    obtain ⟨b, hb, hwb⟩ := exists_subset_modelFacet hw w.2
    have hM : max 1 (∑ j, excess (fun j : Fin k => w.1.1 (2 * (j + 1)) - w.1.1 0) j) = 1 :=
      max_eq_left ((sum_excess_eq hb hwb).trans_le (sub_le_self 1 hw.le))
    refine Subtype.ext (Subtype.ext (funext fun v => ?_))
    change conePlace (fun j : Fin k => w.1.1 (2 * (j + 1)) - w.1.1 0) v = w.1.1 v
    by_cases hv : v ∈ modelFacet k b
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      rcases (Nat.lt_succ_iff.1 (mem_range.1 (mem_of_mem_erase hi))).eq_or_lt with rfl | hik
      · rw [conePlace_apex, hM, sum_excess_eq hb hwb, div_one, sub_sub_cancel]
      · exact (conePlace_vertex _ ⟨i, hik⟩).trans (by rw [hM, div_one, excess_eq hb hwb])
    · rw [eq_zero_of_support_subset w.1 hwb hv]
      refine conePlace_eq_zero (b := ⟨b, Nat.lt_succ_of_le hb⟩) ?_ hv
      rw [excess_eq hb hwb]
      exact eq_zero_of_support_subset w.1 hwb (two_mul_notMem_modelFacet k b)
  right_inv' p hp := by
    refine Prod.ext hp.1.symm (Subtype.ext (funext fun j => ?_))
    have h1 := conePlace_vertex (p.2 : Fin k → ℝ) j.succ
    have h0 := conePlace_vertex (p.2 : Fin k → ℝ) 0
    rw [max_eq_left hp.2.le, div_one] at h0 h1
    exact (congrArg₂ (· - ·) h1 h0).trans (by simp [excess])
  open_source := isOpen_lt continuous_const
    ((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val))
  open_target := ((isOpen_discrete {κ}).preimage continuous_fst).inter (isOpen_lt
    ((continuous_finsetSum _ fun j _ => continuous_excess j).comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const)
  continuousOn_toFun := by
    have h (v : ℕ) : Continuous fun w : (modelCone x o S hk).indexSet x.1 => w.1.1 v :=
      (continuous_apply v).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (continuous_const.prodMk ((continuous_pi fun j => (h _).sub (h 0)).subtype_mk _)
      ).continuousOn
  continuousOn_invFun := (((continuous_conePlace.comp (continuous_subtype_val.comp
    continuous_snd)).subtype_mk _).subtype_mk _).continuousOn

/-- The chart is oriented. -/
theorem isOriented_modelChart (h0 : 0 < k) :
    (modelCone x o S hk).IsOriented Subtype.val (modelChart x o S hk (o * (-1) ^ k)) := by
  intro s hs hsT w hw hws hi
  obtain ⟨b, hb, hwb⟩ := exists_subset_modelFacet hw w.2
  obtain rfl : s = modelFacet k b := eq_of_subset_of_card_le (hws ▸ hwb) (by
    rw [hs, card_modelFacet hb])
  have hf := isPart_subtype (P := modelCone x o S hk) hk
  have hev := hf.eventually_support_eq (z := w) (hws ▸ hsT)
  obtain ⟨U, q, hU, hwU, hc, hinj, hq⟩ := hf.exists_injOn_simplexCoords hw hi hs (hws ▸ hev)
  obtain ⟨ρ, hρ⟩ := exists_hasLocalDegree hU hc hinj hwU
  obtain ⟨A, hA, hAy⟩ := exists_affine_modelFacet h0 hb hs
  refine ⟨q, ?_, hq⟩
  have h1 := ((hρ.comp (hA _)).congr (eventuallyEq_of_chart hw hi (g' := id) (by
    filter_upwards [hq, hws ▸ hev] with y hy hys
    rw [Function.comp_apply, ← hy]
    refine (hAy y.1.1 (eq_zero_of_support_subset y.1 hys.subset (two_mul_notMem_modelFacet k b))
      (sum_eq_one _ y.1 (subset_vertexFinset hsT.mem_faces) hys.subset)).symm))).unique
    (hasLocalDegree_id _)
  convert hρ using 1
  rw [orient_modelFacet h0 hb, ← mul_right_cancel_iff (a := (-1) ^ k * (-1) ^ b), h1]
  change o * (-1) ^ b * (o * (-1) ^ k) * ((-1) ^ k * (-1) ^ b) = 1
  have h2 : ∀ s t : ℤˣ, o * t * (o * s) * (s * t) = 1 := fun s t => by
    rw [show o * t * (o * s) * (s * t) = o * o * (s * s) * (t * t) by ac_rfl]
    simp only [Int.units_mul_self, mul_one]
  exact h2 _ _

end Model

end DefectTQFT.StratifiedComplex
