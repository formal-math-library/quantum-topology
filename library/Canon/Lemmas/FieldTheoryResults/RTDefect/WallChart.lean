/-
Charts at the vertices of walls.
-/
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallJoin
import Canon.Lemmas.DefectTQFT.Bord.Rays

/-!
# Charts at the vertices of walls

Near a vertex of a surface stratum whose link is the join with two points, the complex is a
Euclidean space with the stratum as the hyperplane where the first coordinate vanishes; the sign
of that coordinate is read from the orientations of the simplices.

## Main results

* `FieldTheoryResults.RTDefect.WallModel`: the model of the link of such a vertex.
* `FieldTheoryResults.RTDefect.exists_wallModel`: complexes modelled on a wall have it.
* `FieldTheoryResults.RTDefect.WallModel.chart`: the chart, with the strata and the sides.
-/

open Finset Set Topology Filter

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

open DefectTQFT DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {c : ℕ}

/-- The vertex `v` of `P` lies on a wall of label `y` between the regions `la` and `lb`, its link
being the join of a sphere in the wall with these two. -/
structure WallModel (P : StratifiedComplex L c) (v : ℕ) (y : L 2) (la lb : L 3) where
  /-- One less than the number of vertices of the facets in the wall of the link. -/
  dim : ℕ
  dim_eq : c + dim = 2
  /-- The label of the vertex. -/
  label : P.label {v} = some ⟨2, y⟩
  /-- The transverse sphere. -/
  sphere : StratifiedComplex L 3
  /-- Its negative point. -/
  neg : ℕ
  /-- Its positive point. -/
  pos : ℕ
  isTwoPoints : IsTwoPoints sphere neg pos la lb
  /-- The sign of the sphere in the wall. -/
  sign : ℤˣ
  /-- The identification of the link. -/
  iso : Iso (P.link v) (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) sign sphere)

/-- A complex modelled on adjacency maps that put two points around a wall has a model at every
vertex of the wall. -/
theorem exists_wallModel {adj : ∀ i : Fin 3, L i.castSucc → ℤˣ → Class L (i + 1)}
    {P : StratifiedComplex L c} {v : ℕ} (h : IsModelledAt adj P v) {y : L 2} {la lb : L 3}
    (hy : P.label {v} = some ⟨2, y⟩) (hadj : adj 2 y 1 = Class.mk (twoPointSphere la lb))
    (hc : c ≤ 2) : Nonempty (WallModel P v y la lb) := by
  obtain ⟨x, o, hx, -, h⟩ := h
  obtain rfl : x = ⟨2, y⟩ := Option.some.inj (hx.symm.trans hy)
  rcases h with ⟨h, -, -⟩ | ⟨i, z, ε, S, hz, hS, -, hε, -, ⟨e⟩⟩
  · exact absurd h (show (2 : Fin 4) ≠ Fin.last 3 by decide)
  · obtain rfl : i = 2 := Fin.castSucc_injective _ (congrArg Sigma.fst hz).symm
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hz).2
    rw [hε (by decide), hadj] at hS
    obtain ⟨qn, qp, h2⟩ :=
      exists_twoPoints (equivalence_equivalent.eqvGen_iff.1 (Quot.eqvGen_exact hS.symm))
    exact ⟨⟨2 - c, by omega, hy, S, qn, qp, h2, o, e⟩⟩

variable {P : StratifiedComplex L c} {v : ℕ} {y : L 2} {la lb : L 3}

/-- The point of the link below a point of the open star. -/
def linkBase (w : P.Space) (hv : 0 < w.1 v) (hw : w.1 v < 1) : (P.link v).Space :=
  ⟨fun p => if p = v then 0 else w.1 p / (1 - w.1 v), by
    classical
    have hpos : 0 < 1 - w.1 v := by linarith
    have hvs : v ∈ P.support w.1 := (ne_zero_iff_mem_support w v).1 hv.ne'
    have hsum : ∑ p ∈ P.support w.1, w.1 p = 1 :=
      sum_eq_one P w (filter_subset _ _) subset_rfl
    rw [← add_sum_erase _ _ hvs] at hsum
    have hne : ((P.support w.1).erase v).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he, sum_empty] at hsum
      linarith
    refine mem_points_of_mem_faces (s := (P.support w.1).erase v) ?_ (fun p => ?_) (fun p hp => ?_)
      ?_
    · rw [mem_faces]
      change (if _ then none else P.label _).isSome
      rw [if_neg (not_or.2 ⟨notMem_erase v _, hne.ne_empty⟩), insert_erase hvs]
      exact w.2.2.2.1
    · split_ifs
      · exact le_rfl
      · exact div_nonneg (w.2.1 p) hpos.le
    · split_ifs with h
      · rfl
      · rw [eq_zero_of_support_subset w subset_rfl fun h' => hp (mem_erase.2 ⟨h, h'⟩), zero_div]
    · rw [Finset.sum_congr rfl fun p hp => if_neg (mem_erase.1 hp).1, ← sum_div,
        div_eq_one_iff_eq hpos.ne']
      exact eq_sub_of_add_eq' hsum⟩

/-- A point of the open star is on the ray through the point of the link below it. -/
theorem eq_ray_linkBase (w : P.Space) (hv : 0 < w.1 v) (hw : w.1 v < 1) :
    w.1 = ray v (1 - w.1 v) (linkBase w hv hw).1 := by
  funext p
  rcases eq_or_ne p v with rfl | hp
  · rw [ray_self (show (linkBase w hv hw).1 p = 0 from if_pos rfl), sub_sub_cancel]
  · rw [ray_of_ne hp, show (linkBase w hv hw).1 p = w.1 p / (1 - w.1 v) from if_neg hp,
      mul_div_cancel₀ _ (by linarith)]

/-- The point of the link below a point lies in the same stratum. -/
theorem labelAt_linkBase (w : P.Space) (hv : 0 < w.1 v) (hw : w.1 v < 1) :
    (P.link v).labelAt (linkBase w hv hw) = P.labelAt w := by
  classical
  have hvs : v ∈ P.support w.1 := (ne_zero_iff_mem_support w v).1 hv.ne'
  have hsupp : (P.link v).support (linkBase w hv hw).1 = (P.support w.1).erase v := by
    ext p
    rw [← ne_zero_iff_mem_support, mem_erase, ← ne_zero_iff_mem_support]
    show (if p = v then 0 else w.1 p / (1 - w.1 v)) ≠ 0 ↔ _
    split_ifs with h
    · simp [h]
    · simp [h, sub_ne_zero.2 hw.ne']
  have hne : ((P.support w.1).erase v).Nonempty :=
    hsupp ▸ nonempty_of_mem_faces (linkBase w hv hw).2.2.2.1
  rw [labelAt, labelAt, hsupp]
  change (if _ then none else P.label _) = _
  rw [if_neg (not_or.2 ⟨notMem_erase v _, hne.ne_empty⟩), insert_erase hvs]

/-- Over every point of the link of a vertex lie points of every height in its open star. -/
theorem exists_ray_point (hvP : {v} ∈ P.faces) (z : (P.link v).Space) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) : ∃ w : P.Space, w.1 = ray v r z.1 ∧ w.1 v = 1 - r ∧ z.1 v = 0 ∧
      (0 < r → r < 1 → P.support w.1 = insert v ((P.link v).support z.1)) := by
  classical
  set s := (P.link v).support z.1
  have hz : (if v ∈ s ∨ s = ∅ then none else P.label (insert v s)).isSome := z.2.2.2.1
  split_ifs at hz with h
  · simp at hz
  obtain ⟨hvs, hne⟩ := not_or.1 h
  have hzv : z.1 v = 0 := eq_zero_of_support_subset z subset_rfl hvs
  have hsf : insert v s ∈ P.faces := mem_faces.2 hz
  have hz0 : ∀ p ∉ s, z.1 p = 0 := fun p hp => eq_zero_of_support_subset z subset_rfl hp
  have hw : ray v r z.1 ∈ P.points := by
    refine mem_points_of_mem_faces hsf (fun p => ?_) (fun p hp => ?_) ?_
    · rcases eq_or_ne p v with rfl | hp
      · rw [ray_self hzv]; linarith
      · rw [ray_of_ne hp]; exact mul_nonneg h0 (z.2.1 p)
    · rw [Finset.mem_insert, not_or] at hp
      rw [ray_of_ne hp.1, hz0 p hp.2, mul_zero]
    · rw [sum_insert hvs, ray_self hzv,
        Finset.sum_congr rfl fun p hp => ray_of_ne (ne_of_mem_of_not_mem hp hvs) r z.1, ← mul_sum,
        sum_eq_one (P.link v) z (s := s) (filter_subset _ _) subset_rfl]
      ring
  refine ⟨⟨_, hw⟩, rfl, ray_self hzv r, hzv, fun hr hr1 => ?_⟩
  ext p
  rw [← ne_zero_iff_mem_support (⟨_, hw⟩ : P.Space), Finset.mem_insert]
  rcases eq_or_ne p v with rfl | hp
  · simp [ray_self hzv, sub_ne_zero.2 hr1.ne']
  · show ray v r z.1 p ≠ 0 ↔ _
    rw [ray_of_ne hp, mul_ne_zero_iff, ne_zero_iff_mem_support z]
    simp [hp, hr.ne', s]

namespace WallModel

variable (M : WallModel P v y la lb)

/-- The plain coordinates of a point of the link. -/
def linkCoord (z : (P.link v).Space) : EuclideanSpace ℝ (Fin (M.dim + 1)) :=
  planeCoord M.dim M.neg M.pos (M.iso.toHomeomorph z).1

/-- The coordinates of a point of the open star. -/
def coord (w : P.Space) : EuclideanSpace ℝ (Fin (M.dim + 1)) :=
  if h : 0 < w.1 v ∧ w.1 v < 1 then (1 - w.1 v) • M.linkCoord (linkBase w h.1 h.2) else 0

theorem continuous_linkCoord : Continuous M.linkCoord :=
  continuous_planeCoord.comp (continuous_subtype_val.comp M.iso.toHomeomorph.continuous)

theorem linkCoord_ne_zero (z : (P.link v).Space) : M.linkCoord z ≠ 0 := fun h => by
  have h0 : M.linkCoord z = (0 : ℝ) • M.linkCoord z := by rw [zero_smul, h]
  have e := congrArg (planeInv M.dim M.neg M.pos) h0
  rw [planeInv_smul le_rfl, linkCoord, planeInv_join M.dim_eq M.isTwoPoints, zero_smul] at e
  exact one_ne_zero ((M.iso.toHomeomorph z).2.2.2.2.symm.trans (by simp [e]))

/-- The coordinates of two points of the link on one ray are those of one point. -/
theorem eq_of_smul_linkCoord {z z' : (P.link v).Space} {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (h : s • M.linkCoord z = s' • M.linkCoord z') : s = s' ∧ z = z' := by
  classical
  have e := congrArg (planeInv M.dim M.neg M.pos) h
  rw [planeInv_smul hs.le, planeInv_smul hs'.le, linkCoord, linkCoord,
    planeInv_join M.dim_eq M.isTwoPoints, planeInv_join M.dim_eq M.isTwoPoints] at e
  have hsum := congrArg (fun f : ℕ → ℝ =>
    ∑ p ∈ (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) M.sign M.sphere).vertexFinset, f p) e
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, (M.iso.toHomeomorph z).2.2.2.2,
    (M.iso.toHomeomorph z').2.2.2.2, mul_one] at hsum
  subst hsum
  exact ⟨rfl, M.iso.toHomeomorph.injective
    (Subtype.ext (smul_right_injective (ℕ → ℝ) hs.ne' e))⟩

theorem coord_of_lt {w : P.Space} (hv : 0 < w.1 v) (hw : w.1 v < 1) :
    M.coord w = (1 - w.1 v) • M.linkCoord (linkBase w hv hw) :=
  dif_pos ⟨hv, hw⟩

theorem coord_of_eq_one {w : P.Space} (hw : w.1 v = 1) : M.coord w = 0 :=
  dif_neg fun h => h.2.ne hw

theorem weight_le_one (w : P.Space) : w.1 v ≤ 1 := IsConeAt.apex_weight_le_one w

theorem continuousOn_coord : ContinuousOn M.coord {w | 0 < w.1 v} := by
  intro w hw
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn M.continuous_linkCoord.continuousOn
  rcases (weight_le_one w).lt_or_eq with h1 | h1
  · have hU : IsOpen {q : P.Space | 0 < q.1 v ∧ q.1 v < 1} :=
      (isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)).inter
        (isOpen_lt ((continuous_apply v).comp continuous_subtype_val) continuous_const)
    refine ContinuousAt.continuousWithinAt ((continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
      (hU.mem_nhds ⟨hw, h1⟩))
    have hq : Continuous fun q : {q : P.Space | 0 < q.1 v ∧ q.1 v < 1} => q.1.1 v :=
      (continuous_apply v).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hb : Continuous fun q : {q : P.Space | 0 < q.1 v ∧ q.1 v < 1} =>
        linkBase q.1 q.2.1 q.2.2 := by
      refine Continuous.subtype_mk (continuous_pi fun p => ?_) _
      split_ifs
      · exact continuous_const
      · exact ((continuous_apply p).comp (continuous_subtype_val.comp continuous_subtype_val)).div
          (continuous_const.sub hq) fun q => sub_ne_zero.2 q.2.2.ne'
    convert (continuous_const.sub hq).smul (M.continuous_linkCoord.comp hb) using 1
    funext q
    exact M.coord_of_lt q.2.1 q.2.2
  · rw [ContinuousWithinAt, M.coord_of_eq_one h1]
    have hlim : Tendsto (fun q : P.Space => (1 - q.1 v) * |B|) (𝓝[{q | 0 < q.1 v}] w) (𝓝 0) := by
      have : Continuous fun q : P.Space => (1 - q.1 v) * |B| :=
        (continuous_const.sub ((continuous_apply v).comp continuous_subtype_val)).mul
          continuous_const
      simpa [ContinuousWithinAt, h1] using
        this.continuousWithinAt (s := {q : P.Space | 0 < q.1 v}) (x := w)
    refine squeeze_zero_norm (fun q => ?_) hlim
    by_cases h : 0 < q.1 v ∧ q.1 v < 1
    · rw [M.coord_of_lt h.1 h.2, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [h.2])]
      exact mul_le_mul_of_nonneg_left ((hB _ (Set.mem_univ _)).trans (le_abs_self B))
        (by linarith [h.2])
    · rw [show M.coord q = 0 from dif_neg h, norm_zero]
      exact mul_nonneg (sub_nonneg.2 (weight_le_one q)) (abs_nonneg B)

theorem injOn_coord : InjOn M.coord {w | 0 < w.1 v} := by
  have key : ∀ q : P.Space, q.1 v = 1 → q.1 = Pi.single v 1 := fun q hq => by
    classical
    refine funext fun p => ?_
    rcases eq_or_ne p v with rfl | hp
    · simp [hq]
    rw [Pi.single_eq_of_ne hp]
    by_contra hne
    have hvs : v ∈ P.support q.1 := (ne_zero_iff_mem_support q v).1 (by simp [hq])
    have hps : p ∈ P.support q.1 := (ne_zero_iff_mem_support q p).1 hne
    have := sum_le_sum_of_subset_of_nonneg (s := ({p, v} : Finset ℕ)) (t := P.support q.1)
      (f := q.1) (Finset.insert_subset hps (Finset.singleton_subset_iff.2 hvs)) fun i _ _ => q.2.1 i
    rw [sum_pair hp, sum_eq_one P q (s := P.support q.1) (filter_subset _ _) subset_rfl, hq] at this
    exact hne (le_antisymm (by linarith) (q.2.1 p))
  intro w hw w' hw' h
  rcases (weight_le_one w).lt_or_eq with h1 | h1 <;> rcases (weight_le_one w').lt_or_eq with h2 | h2
  · rw [M.coord_of_lt hw h1, M.coord_of_lt hw' h2] at h
    obtain ⟨e1, e2⟩ := M.eq_of_smul_linkCoord (sub_pos.2 h1) (sub_pos.2 h2) h
    apply Subtype.ext
    rw [eq_ray_linkBase w hw h1, eq_ray_linkBase w' hw' h2, e1, e2]
  · rw [M.coord_of_lt hw h1, M.coord_of_eq_one h2, smul_eq_zero] at h
    exact absurd h (not_or.2 ⟨(sub_pos.2 h1).ne', M.linkCoord_ne_zero _⟩)
  · rw [M.coord_of_lt hw' h2, M.coord_of_eq_one h1, eq_comm, smul_eq_zero] at h
    exact absurd h (not_or.2 ⟨(sub_pos.2 h2).ne', M.linkCoord_ne_zero _⟩)
  · exact Subtype.ext ((key w h1).trans (key w' h2).symm)

/-- The side coordinate tells the stratum. -/
theorem labelAt_coord (w : P.Space) (hw : 0 < w.1 v) :
    (M.coord w 0 = 0 ∧ P.labelAt w = some ⟨2, y⟩) ∨
      (M.coord w 0 < 0 ∧ P.labelAt w = some ⟨3, la⟩) ∨
      (0 < M.coord w 0 ∧ P.labelAt w = some ⟨3, lb⟩) := by
  rcases (weight_le_one w).lt_or_eq with h1 | h1
  · have hl : (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) M.sign M.sphere).labelAt
        (M.iso.toHomeomorph (linkBase w hw h1)) = P.labelAt w :=
      (M.iso.labelAt_eq _).trans (labelAt_linkBase w hw h1)
    rw [M.coord_of_lt hw h1, PiLp.smul_apply, smul_eq_mul]
    have hpos : 0 < 1 - w.1 v := sub_pos.2 h1
    rcases labelAt_join M.dim_eq M.isTwoPoints (M.iso.toHomeomorph (linkBase w hw h1)) with
      ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [hl] at h'
    · exact .inl ⟨mul_eq_zero_of_right _ h, h'⟩
    · exact .inr (.inl ⟨mul_neg_of_pos_of_neg hpos h, h'⟩)
    · exact .inr (.inr ⟨mul_pos hpos h, h'⟩)
  · refine .inl ⟨by rw [M.coord_of_eq_one h1]; rfl, ?_⟩
    classical
    have : P.support w.1 = {v} := by
      refine subset_antisymm (fun p hp => Finset.mem_singleton.2 (by_contra fun hne => ?_))
        (Finset.singleton_subset_iff.2 ((ne_zero_iff_mem_support w v).1 hw.ne'))
      have := sum_le_sum_of_subset_of_nonneg (s := ({p, v} : Finset ℕ)) (t := P.support w.1)
        (f := w.1) (Finset.insert_subset hp (Finset.singleton_subset_iff.2
          ((ne_zero_iff_mem_support w v).1 hw.ne'))) fun i _ _ => w.2.1 i
      rw [sum_pair hne, sum_eq_one P w (s := P.support w.1) (filter_subset _ _) subset_rfl, h1] at this
      exact ((ne_zero_iff_mem_support w p).2 hp) (le_antisymm (by linarith) (w.2.1 p))
    rw [labelAt, this, M.label]

/-- The height of coordinates in the open star. -/
def gauge (x : EuclideanSpace ℝ (Fin (M.dim + 1))) : ℝ :=
  ∑ p ∈ (joinSphere (c + 1) (⟨2, y⟩ : Σ i, L i) M.sign M.sphere).vertexFinset,
    planeInv M.dim M.neg M.pos x p

theorem continuous_gauge : Continuous M.gauge :=
  continuous_finsetSum _ fun p _ => continuous_planeInv p

theorem gauge_smul_linkCoord {t : ℝ} (ht : 0 ≤ t) (z : (P.link v).Space) :
    M.gauge (t • M.linkCoord z) = t := by
  rw [gauge, planeInv_smul ht, linkCoord, planeInv_join M.dim_eq M.isTwoPoints]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, (M.iso.toHomeomorph z).2.2.2.2, mul_one]

theorem gauge_coord {w : P.Space} (hw : 0 < w.1 v) : M.gauge (M.coord w) = 1 - w.1 v := by
  rcases (weight_le_one w).lt_or_eq with h1 | h1
  · rw [M.coord_of_lt hw h1, M.gauge_smul_linkCoord (sub_pos.2 h1).le]
  · obtain ⟨z, -, -, -⟩ := exists_join_point (y := y) (o := M.sign) M.dim_eq M.isTwoPoints
      (v := EuclideanSpace.single (0 : Fin (M.dim + 1)) (1 : ℝ))
      (fun h => by simpa using congrArg (fun x : EuclideanSpace ℝ _ => x 0) h)
    rw [M.coord_of_eq_one h1, h1, sub_self, ← zero_smul ℝ (M.linkCoord (M.iso.toHomeomorph.symm z)),
      M.gauge_smul_linkCoord le_rfl]

/-- Every point of the coordinate space of height below one is attained. -/
theorem exists_coord_eq {x : EuclideanSpace ℝ (Fin (M.dim + 1))} (hx : M.gauge x < 1) :
    ∃ w : P.Space, 0 < w.1 v ∧ M.coord w = x := by
  have hvP : ({v} : Finset ℕ) ∈ P.faces := mem_faces.2 (by rw [M.label]; rfl)
  by_cases h0 : x = 0
  · let w : P.Space := ⟨Pi.single v 1, single_mem_points hvP⟩
    have h1 : w.1 v = 1 := by simp [w]
    exact ⟨w, by rw [h1]; norm_num, by rw [M.coord_of_eq_one h1, h0]⟩
  obtain ⟨z, t, ht, hxz⟩ := exists_join_point (y := y) (o := M.sign) M.dim_eq M.isTwoPoints h0
  set z' := M.iso.toHomeomorph.symm z
  have hz' : M.linkCoord z' = planeCoord M.dim M.neg M.pos z.1 := by
    rw [linkCoord, Homeomorph.apply_symm_apply]
  rw [← hz'] at hxz
  rw [hxz, M.gauge_smul_linkCoord ht.le] at hx
  obtain ⟨w, hw, hwv, hzv, -⟩ := exists_ray_point hvP z' ht.le hx.le
  have h1 : w.1 v < 1 := by linarith
  have h2 : 0 < w.1 v := by linarith
  refine ⟨w, h2, ?_⟩
  have hbase : linkBase w h2 h1 = z' := by
    apply Subtype.ext
    funext p
    show (if p = v then 0 else w.1 p / (1 - w.1 v)) = _
    split_ifs with hp
    · rw [hp, hzv]
    · rw [hwv, sub_sub_cancel, hw, ray_of_ne hp, mul_div_cancel_left₀ _ ht.ne']
  rw [M.coord_of_lt h2 h1, hbase, hwv, sub_sub_cancel, hxz]

/-- **The charts at a vertex of a wall.**  The open star of the vertex, cut off at any positive
weight, is an open piece of Euclidean space in the coordinates of the model. -/
theorem exists_chart {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : OpenPartialHomeomorph P.Space (EuclideanSpace ℝ (Fin (M.dim + 1))),
      φ.source = {w | δ < w.1 v} ∧ (φ : P.Space → EuclideanSpace ℝ _) = M.coord := by
  set U : Set P.Space := {w | δ < w.1 v}
  have hU : IsOpen U :=
    isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
  have hU0 : U ⊆ {w | 0 < w.1 v} := fun w (hw : δ < w.1 v) => show 0 < w.1 v from hδ.trans hw
  have himg : M.coord '' U = {x | M.gauge x < min 1 (1 - δ)} := by
    ext x
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun hx => ?_⟩
    · subst e
      show M.gauge _ < _
      rw [M.gauge_coord (hU0 hw)]
      exact lt_min (sub_lt_self _ (hU0 hw)) (sub_lt_sub_left hw 1)
    · obtain ⟨w, hw, e⟩ := M.exists_coord_eq ((Set.mem_ofPred_eq ▸ hx).trans_le (min_le_left _ _))
      refine ⟨w, ?_, e⟩
      have h := lt_of_lt_of_le (Set.mem_ofPred_eq ▸ hx) (min_le_right _ _)
      rw [← e, M.gauge_coord hw] at h
      show δ < w.1 v
      linarith
  set K : Set P.Space := {w | δ ≤ w.1 v}
  have hK : IsCompact K := (isClosed_le continuous_const
    ((continuous_apply v).comp continuous_subtype_val)).isCompact
  have hKs : K ⊆ {w | 0 < w.1 v} := fun w (hw : δ ≤ w.1 v) => show 0 < w.1 v from hδ.trans_le hw
  have hUK : U ⊆ K := fun w (hw : δ < w.1 v) => show δ ≤ w.1 v from hw.le
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hemb : IsClosedEmbedding (K.domRestrict M.coord) :=
    Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1
      (M.continuousOn_coord.mono hKs))
      fun a b h => Subtype.ext (M.injOn_coord (hKs a.2) (hKs b.2) h)
  have : Nonempty P.Space :=
    ⟨⟨Pi.single v 1, single_mem_points (mem_faces.2 (by rw [M.label]; rfl))⟩⟩
  have hinv : ContinuousOn (Function.invFunOn M.coord U) (M.coord '' U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfac : (M.coord '' U).domRestrict (Function.invFunOn M.coord U) = fun x =>
        ((hemb.isEmbedding.toHomeomorph.symm
          ⟨x.1, by obtain ⟨w, hw, e⟩ := x.2; exact ⟨⟨w, hUK hw⟩, e⟩⟩ : K) : P.Space) := by
      funext ⟨x, w, hw, e⟩
      have h1 := (M.injOn_coord.mono ((hUK.trans hKs))).leftInvOn_invFunOn hw
      subst e
      show Function.invFunOn M.coord U (M.coord w) = _
      rw [h1]
      exact (congrArg Subtype.val
        (hemb.isEmbedding.toHomeomorph.symm_apply_apply ⟨w, hUK hw⟩)).symm
    rw [hfac]
    exact continuous_subtype_val.comp (hemb.isEmbedding.toHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))
  exact ⟨{
    toPartialEquiv := (M.injOn_coord.mono (hUK.trans hKs)).toPartialEquiv M.coord U
    open_source := hU
    open_target := show IsOpen (M.coord '' U) by
      rw [himg]; exact isOpen_lt M.continuous_gauge continuous_const
    continuousOn_toFun := M.continuousOn_coord.mono (hUK.trans hKs)
    continuousOn_invFun := hinv }, rfl, rfl⟩

/-- Beside the top simplices of the wall the sign of the side coordinate is that of the side. -/
theorem coord_pos_iff {r : Finset ℕ} {d : ℕ} {z : L 3} (hv : v ∈ r)
    (hr : P.label r = some ⟨2, y⟩) (hrc : r.card + c = 3) (hc : c ≤ 1) (hd : d ∉ r)
    (hz : P.label (insert d r) = some ⟨3, z⟩) {w : P.Space} (hw : P.support w.1 = insert d r) :
    0 < M.coord w 0 ↔ sideSign P r d = (-1) ^ c := by
  classical
  have hca := M.dim_eq
  have hrv : (r.erase v).card + 1 = r.card := card_erase_add_one hv
  have hne : (r.erase v).Nonempty := Finset.card_pos.1 (by omega)
  have hdv : d ≠ v := fun h => hd (h ▸ hv)
  have hr' : (P.link v).label (r.erase v) = some ⟨2, y⟩ := by
    change (if _ then none else P.label _) = _
    rw [if_neg (not_or.2 ⟨notMem_erase v _, hne.ne_empty⟩), insert_erase hv, hr]
  have hd' : d ∉ r.erase v := fun h => hd (erase_subset _ _ h)
  have hz' : (P.link v).label (insert d (r.erase v)) = some ⟨3, z⟩ := by
    change (if _ then none else P.label _) = _
    rw [if_neg (not_or.2 ⟨by simp [hdv.symm], (Finset.insert_nonempty _ _).ne_empty⟩),
      Finset.insert_comm, insert_erase hv, hz]
  have hc2 : c ≤ 2 := by omega
  obtain ⟨u', b', a₁, hu', hu'c, hb', hub', ha₁, ha₁', hsign⟩ :=
    exists_sideSign_of_iso M.iso hr' (by simp; omega) hd' hz' (by simp; omega)
  obtain ⟨q, rfl, hq, -, hsq⟩ :=
    sideSign_join (a := M.dim) hca M.isTwoPoints hu' (by omega) hb' hub'
  rw [sideSign_link hr (by simpa using hrc) hd hz (by simp; omega) hv hne] at hsign
  rw [hsign, neg_inj] at hsq
  have hpar : ((-1 : ℤˣ)) ^ M.dim = (-1) ^ c := by
    calc ((-1 : ℤˣ)) ^ M.dim = (-1) ^ M.dim * ((-1) ^ c * (-1) ^ c) := by
          rw [Int.units_mul_self, mul_one]
      _ = (-1) ^ (c + M.dim) * (-1) ^ c := by rw [pow_add, mul_comm ((-1 : ℤˣ) ^ c) ((-1) ^ M.dim), mul_assoc]
      _ = (-1) ^ c := by rw [hca]; simp
  rw [hpar] at hsq
  have hside : sideSign P r d = (-1) ^ c ↔ q = M.pos := by
    rw [hsq]
    rcases hq with rfl | rfl
    · rw [M.isTwoPoints.orient_neg, neg_one_mul]
      refine ⟨fun h => ?_, fun h => absurd h M.isTwoPoints.ne⟩
      exact absurd h (units_ne_neg_self _).symm
    · simp [M.isTwoPoints.orient_pos]
  obtain ⟨w₁, hw₁, hw₁v, -, hw₁s⟩ := exists_ray_point
    (mem_faces.2 (by rw [M.label]; rfl)) a₁ (r := 1 / 2) (by norm_num) (by norm_num)
  have hw₁T : P.support w₁.1 = insert d r := by
    rw [hw₁s (by norm_num) (by norm_num), ha₁, Finset.insert_comm, insert_erase hv]
  have hw₁0 : 0 < w₁.1 v := by rw [hw₁v]; norm_num
  have hw₁1 : w₁.1 v < 1 := by rw [hw₁v]; norm_num
  have hbase : linkBase w₁ hw₁0 hw₁1 = a₁ := by
    apply Subtype.ext
    funext p
    show (if p = v then 0 else w₁.1 p / (1 - w₁.1 v)) = _
    split_ifs with hp
    · rw [hp]
      refine (eq_zero_of_support_subset a₁ ha₁.le ?_).symm
      simp [hdv.symm]
    · rw [hw₁v, sub_sub_cancel, hw₁, ray_of_ne hp,
        mul_div_cancel_left₀ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hw₁c : 0 < M.coord w₁ 0 ↔ q = M.pos := by
    rw [M.coord_of_lt hw₁0 hw₁1, hbase, PiLp.smul_apply, smul_eq_mul,
      mul_pos_iff_of_pos_left (sub_pos.2 hw₁1), linkCoord, planeCoord_zero]
    have hmem : ∀ p, (M.iso.toHomeomorph a₁).1 p ≠ 0 ↔ p ∈ insert (2 * q + 1) u' :=
      fun p => by rw [ne_zero_iff_mem_support, ha₁']
    obtain ⟨-, -, -, hO⟩ := label_joinSphere_eq hu'
    have hu'odd : oddPart u' = ∅ := by
      rcases hO with h | ⟨-, h⟩
      · exact h.1
      · rcases M.isTwoPoints.faces _ (mem_faces.2 (by rw [h]; rfl)) with e | e <;> rw [e] at h
        · rw [M.isTwoPoints.label_neg] at h; simp at h
        · rw [M.isTwoPoints.label_pos] at h; simp at h
    have hnot : ∀ p, 2 * p + 1 ∉ u' := fun p hp => Finset.notMem_empty p
      (hu'odd ▸ mem_image.2 ⟨_, mem_filter.2 ⟨hp, by omega⟩, by omega⟩)
    have hzero : ∀ p, p ≠ q → (M.iso.toHomeomorph a₁).1 (2 * p + 1) = 0 := fun p hp =>
      not_not.1 fun h => by
        rcases Finset.mem_insert.1 ((hmem _).1 h) with e | e
        · exact hp (by omega)
        · exact hnot p e
    have hqp : 0 < (M.iso.toHomeomorph a₁).1 (2 * q + 1) :=
      ((M.iso.toHomeomorph a₁).2.1 _).lt_of_ne' ((hmem _).2 (Finset.mem_insert_self _ _))
    rcases hq with rfl | rfl
    · rw [hzero _ M.isTwoPoints.ne.symm]
      exact ⟨fun h => absurd h (by linarith), fun h => absurd h M.isTwoPoints.ne⟩
    · rw [hzero _ M.isTwoPoints.ne, sub_zero]
      exact iff_of_true hqp rfl
  have hsame : 0 < M.coord w 0 ↔ 0 < M.coord w₁ 0 := by
    have hf : insert d r ∈ P.faces := mem_faces.2 (by rw [hz]; rfl)
    let γ : unitInterval → P.Space := fun t => ⟨(1 - (t : ℝ)) • w.1 + (t : ℝ) • w₁.1,
      mem_points_of_mem_faces hf
        (fun p => add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (w.2.1 p))
          (mul_nonneg t.2.1 (w₁.2.1 p)))
        (fun p hp => by
          simp [eq_zero_of_support_subset w hw.le hp, eq_zero_of_support_subset w₁ hw₁T.le hp])
        (by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
            sum_eq_one P w (subset_vertexFinset hf) hw.le,
            sum_eq_one P w₁ (subset_vertexFinset hf) hw₁T.le]
          ring)⟩
    have hγs : ∀ t, ∀ p ∈ insert d r, 0 < (γ t).1 p := fun t p hp => by
      have h1 : 0 < w.1 p := (w.2.1 p).lt_of_ne' ((ne_zero_iff_mem_support w p).2 (hw ▸ hp))
      have h2 : 0 < w₁.1 p := (w₁.2.1 p).lt_of_ne' ((ne_zero_iff_mem_support w₁ p).2 (hw₁T ▸ hp))
      show 0 < (1 - (t : ℝ)) * w.1 p + (t : ℝ) * w₁.1 p
      rcases eq_or_lt_of_le t.2.1 with h | h
      · rw [← h]; simpa using h1
      · have := mul_nonneg (sub_nonneg.2 t.2.2) h1.le
        nlinarith
    have hsupp : ∀ t, P.support (γ t).1 = insert d r := fun t => by
      refine subset_antisymm (fun p hp => by_contra fun hp' => (mem_support.1 hp).2 ?_) fun p hp =>
        (ne_zero_iff_mem_support (γ t) p).1 (hγs t p hp).ne'
      simp [γ, eq_zero_of_support_subset w hw.le hp', eq_zero_of_support_subset w₁ hw₁T.le hp']
    have hcont : Continuous fun t => M.coord (γ t) 0 := by
      refine (PiLp.continuous_apply 2 _ 0).comp (M.continuousOn_coord.comp_continuous ?_ fun t =>
        hγs t v (Finset.mem_insert_of_mem hv))
      refine Continuous.subtype_mk ?_ _
      fun_prop
    have hne0 : ∀ t, M.coord (γ t) 0 ≠ 0 := fun t h0 => by
      have hl : P.labelAt (γ t) = some ⟨3, z⟩ := by rw [labelAt, hsupp, hz]
      rcases M.labelAt_coord (γ t) (hγs t v (Finset.mem_insert_of_mem hv)) with
        ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [hl] at h
        simp at h
      · exact h.ne h0
      · exact h.ne' h0
    have hγ0 : γ 0 = w := Subtype.ext (by simp [γ])
    have hγ1 : γ 1 = w₁ := Subtype.ext (by simp [γ])
    constructor <;> intro h <;> by_contra h'
    · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont (c := (0 : ℝ))
        ⟨1, by rw [hγ1]; exact not_lt.1 h'⟩ ⟨0, by rw [hγ0]; exact h.le⟩
      exact hne0 t ht
    · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont (c := (0 : ℝ))
        ⟨0, by rw [hγ0]; exact not_lt.1 h'⟩ ⟨1, by rw [hγ1]; exact h.le⟩
      exact hne0 t ht
  rw [hsame, hw₁c, hside]

end WallModel

end FieldTheoryResults.RTDefect
