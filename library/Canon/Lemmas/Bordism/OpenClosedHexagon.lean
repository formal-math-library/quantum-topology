import Canon.Geometry.Manifold.Bordism.OpenClosed
import Canon.Lemmas.Manifold.CornerWall
import Canon.Lemmas.Bordism.UnitSquareOrientation

/-!
# A hexagon as a surface with six corners

The convex hexagon of the plane with the vertices `(1, 0)`, `(2, 0)`, `(3, 1)`, `(2, 2)`,
`(1, 2)`, `(0, 1)` is a disc with six corners. In the neighbourhood of the corner between two
consecutive sides the two side functions are coordinates with values in the quadrant; these six
affine charts make it a `⟨2⟩`-manifold whose face `∂₀` consists of every second side, starting
with the bottom one. The orientation is that of the plane.

* `OpenClosedHexagon.Hex`: the hexagon with its six charts.
* `OpenClosedHexagon.faces`: its `⟨2⟩`-structure.
* `OpenClosedHexagon.orientation`: the orientation of the plane.
-/

open Set Topology Manifold ChartedSpace Filter
open scoped ContDiff

noncomputable section

namespace OpenClosedHexagon

/-- The first coefficient of the function that vanishes on the side `k`. -/
def coeffX : Fin 6 → ℝ := ![0, -1, -1, 0, 1, 1]

/-- The second coefficient of the function that vanishes on the side `k`. -/
def coeffY : Fin 6 → ℝ := ![1, 1, -1, -1, -1, 1]

/-- The constant of the function that vanishes on the side `k`. -/
def coeffOne : Fin 6 → ℝ := ![0, 2, 4, 2, 1, -1]

/-- The affine function that vanishes on the side `k` and is positive inside. The sides are
counted counterclockwise from the bottom one. -/
def side (k : Fin 6) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  coeffX k * p 0 + coeffY k * p 1 + coeffOne k

/-- The closed hexagon. -/
def Hex : Type := {p : EuclideanSpace ℝ (Fin 2) // ∀ k, 0 ≤ side k p}

/-- The topology of the hexagon as a subspace of the plane. -/
instance : TopologicalSpace Hex :=
  inferInstanceAs (TopologicalSpace {p : EuclideanSpace ℝ (Fin 2) // ∀ k, 0 ≤ side k p})

/-- The hexagon is Hausdorff. -/
instance : T2Space Hex :=
  inferInstanceAs (T2Space {p : EuclideanSpace ℝ (Fin 2) // ∀ k, 0 ≤ side k p})

/-- The hexagon is second countable. -/
instance : SecondCountableTopology Hex :=
  inferInstanceAs (SecondCountableTopology {p : EuclideanSpace ℝ (Fin 2) // ∀ k, 0 ≤ side k p})

/-- The point of the plane underlying a point of the hexagon. -/
def val (x : Hex) : EuclideanSpace ℝ (Fin 2) := Subtype.val x

/-- The six inequalities at a point of the hexagon. -/
theorem side_nonneg (k : Fin 6) (x : Hex) : 0 ≤ side k (val x) := x.2 k

/-- A point of the plane that satisfies the six inequalities, as a point of the hexagon. -/
def mk (p : EuclideanSpace ℝ (Fin 2)) (h : ∀ k, 0 ≤ side k p) : Hex := ⟨p, h⟩

/-- The inclusion of the hexagon is continuous. -/
theorem continuous_val : Continuous val := continuous_subtype_val

/-- The side functions are continuous. -/
theorem continuous_side (k : Fin 6) : Continuous (side k) := by
  unfold side
  fun_prop

/-- A side function is affine: it respects barycentric combinations. -/
theorem side_combination (k : Fin 6) (p q : EuclideanSpace ℝ (Fin 2)) {s t : ℝ}
    (h : s + t = 1) : side k (s • p + t • q) = s * side k p + t * side k q := by
  simp [side]
  linear_combination (-(coeffOne k)) * h

/-- The hexagon is compact. -/
instance : CompactSpace Hex := by
  suffices h : IsCompact {p : EuclideanSpace ℝ (Fin 2) | ∀ k, 0 ≤ side k p} from
    isCompact_iff_compactSpace.1 h
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [show {p : EuclideanSpace ℝ (Fin 2) | ∀ k, 0 ≤ side k p} =
      ⋂ k, {p | 0 ≤ side k p} from by ext p; simp]
    exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_side k)
  · refine (Metric.isBounded_closedBall (x := 0) (r := 8)).subset fun p hp => ?_
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
    have h3 := hp 3; have h4 := hp 4; have h5 := hp 5
    simp [side, coeffX, coeffY, coeffOne] at h0 h1 h2 h3 h4 h5
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith

/-- A linear map of the plane given by its four entries. -/
def mat (p q r s : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (p • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      q • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (r • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      s • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The value of `mat`. -/
theorem mat_apply (p q r s : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    mat p q r s w = !₂[p * w 0 + q * w 1, r * w 0 + s * w 1] := by
  ext i
  fin_cases i <;> simp [mat]

/-- The determinant of the linear parts of two consecutive side functions. -/
def minor (k : Fin 6) : ℝ := coeffX k * coeffY (k + 1) - coeffY k * coeffX (k + 1)

/-- Every such determinant is positive: the sides turn counterclockwise. -/
theorem minor_pos (k : Fin 6) : 0 < minor k := by
  fin_cases k <;> norm_num [minor, coeffX, coeffY, Fin.ext_iff] <;> simp [Fin.add_def]

/-- The linear part of the coordinates at the corner after the side `k`. -/
def lin (k : Fin 6) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mat (coeffX k) (coeffY k) (coeffX (k + 1)) (coeffY (k + 1))

/-- The inverse of `lin k`. -/
def linInv (k : Fin 6) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mat (coeffY (k + 1) / minor k) (-coeffY k / minor k) (-coeffX (k + 1) / minor k)
    (coeffX k / minor k)

/-- The constant part of the coordinates at the corner after the side `k`. -/
def cst (k : Fin 6) : EuclideanSpace ℝ (Fin 2) := !₂[coeffOne k, coeffOne (k + 1)]

/-- `linInv k` is left inverse to `lin k`. -/
theorem linInv_lin (k : Fin 6) (w : EuclideanSpace ℝ (Fin 2)) : linInv k (lin k w) = w := by
  have h := (minor_pos k).ne'
  rw [lin, linInv, mat_apply, mat_apply]
  ext i
  fin_cases i <;> simp <;> field_simp <;> simp [minor] <;> ring

/-- `linInv k` is right inverse to `lin k`. -/
theorem lin_linInv (k : Fin 6) (w : EuclideanSpace ℝ (Fin 2)) : lin k (linInv k w) = w := by
  have h := (minor_pos k).ne'
  rw [lin, linInv, mat_apply, mat_apply]
  ext i
  fin_cases i <;> simp <;> field_simp <;> simp [minor] <;> ring

/-- The two consecutive side functions, as coordinates of the plane. -/
def coord (k : Fin 6) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  lin k p + cst k

/-- The inverse of `coord k`. -/
def coordInv (k : Fin 6) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  linInv k (v - cst k)

/-- `coordInv k` is left inverse to `coord k`. -/
theorem coordInv_coord (k : Fin 6) (p : EuclideanSpace ℝ (Fin 2)) :
    coordInv k (coord k p) = p := by
  rw [coordInv, coord, add_sub_cancel_right, linInv_lin]

/-- `coordInv k` is right inverse to `coord k`. -/
theorem coord_coordInv (k : Fin 6) (v : EuclideanSpace ℝ (Fin 2)) :
    coord k (coordInv k v) = v := by
  rw [coordInv, coord, lin_linInv, sub_add_cancel]

/-- The first coordinate is the function of the side `k`. -/
theorem coord_zero (k : Fin 6) (p : EuclideanSpace ℝ (Fin 2)) : coord k p 0 = side k p := by
  simp [coord, lin, mat_apply, cst, side]

/-- The second coordinate is the function of the side `k + 1`. -/
theorem coord_one (k : Fin 6) (p : EuclideanSpace ℝ (Fin 2)) :
    coord k p 1 = side (k + 1) p := by
  simp [coord, lin, mat_apply, cst, side]

/-- The domain of the chart of a corner: off the four other sides. -/
def dom (k : Fin 6) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∀ i, i ≠ k → i ≠ k + 1 → 0 < side i p}

/-- The domains are open. -/
theorem isOpen_dom (k : Fin 6) : IsOpen (dom k) := by
  simp only [dom, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_side i)

/-- A point of a domain with non-negative coordinates lies in the hexagon. -/
theorem mem_hex_of_coord_nonneg {k : Fin 6} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ dom k)
    (h : ∀ i, 0 ≤ coord k p i) (i : Fin 6) : 0 ≤ side i p := by
  by_cases h0 : i = k
  · exact h0 ▸ coord_zero k p ▸ h 0
  by_cases h1 : i = k + 1
  · exact h1 ▸ coord_one k p ▸ h 1
  exact (hp i h0 h1).le

/-- A point inside the hexagon, the value of a chart's inverse off its target. -/
def centre : Hex := ⟨!₂[(3 : ℝ) / 2, 1], fun k => by
  fin_cases k <;> simp [side, coeffX, coeffY, coeffOne] <;> norm_num⟩

/-- A point of the plane as a point of the hexagon, when it is one. -/
def toHex (p : EuclideanSpace ℝ (Fin 2)) : Hex :=
  open Classical in if h : ∀ k, 0 ≤ side k p then mk p h else centre

/-- `toHex` is the identity on the hexagon. -/
theorem val_toHex {p : EuclideanSpace ℝ (Fin 2)} (h : ∀ k, 0 ≤ side k p) :
    val (toHex p) = p := by
  rw [toHex, dif_pos h]
  rfl

/-- The coordinates of a point of the hexagon, in the quadrant. -/
def quadCoord (k : Fin 6) (x : Hex) : EuclideanQuadrant 2 :=
  ⟨coord k (val x), fun i => by
    fin_cases i
    · simpa [coord_zero] using side_nonneg k x
    · simpa [coord_one] using side_nonneg (k + 1) x⟩

/-- The chart of the corner after the side `k`. -/
def cornerChart (k : Fin 6) : OpenPartialHomeomorph Hex (EuclideanQuadrant 2) where
  toFun := quadCoord k
  invFun v := toHex (coordInv k v.1)
  source := {x | val x ∈ dom k}
  target := {v | coordInv k v.1 ∈ dom k}
  map_source' x hx := by
    show coordInv k (coord k (val x)) ∈ dom k
    rw [coordInv_coord]
    exact hx
  map_target' v hv := by
    show val (toHex (coordInv k v.1)) ∈ dom k
    rwa [val_toHex (mem_hex_of_coord_nonneg hv fun i => by rw [coord_coordInv]; exact v.2 i)]
  left_inv' x _ := by
    refine Subtype.ext ?_
    show val (toHex (coordInv k (coord k (val x)))) = val x
    rw [coordInv_coord, val_toHex fun i => side_nonneg i x]
  right_inv' v hv := by
    refine Subtype.ext ?_
    show coord k (val (toHex (coordInv k v.1))) = v.1
    rw [val_toHex (mem_hex_of_coord_nonneg hv fun i => by rw [coord_coordInv]; exact v.2 i),
      coord_coordInv]
  open_source := (isOpen_dom k).preimage continuous_val
  open_target := (isOpen_dom k).preimage
    (by unfold coordInv; fun_prop)
  continuousOn_toFun := by
    refine (Continuous.subtype_mk ?_ _).continuousOn
    unfold coord
    exact ((lin k).continuous.comp continuous_val).add continuous_const
  continuousOn_invFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ContinuousOn.congr (f := fun v : EuclideanQuadrant 2 => coordInv k v.1)
      (by unfold coordInv; fun_prop) fun v hv => ?_
    exact val_toHex (mem_hex_of_coord_nonneg hv fun i => by rw [coord_coordInv]; exact v.2 i)

/-- Two sides that meet are equal or consecutive. -/
theorem eq_or_adjacent {x : Hex} {i j : Fin 6} (hi : side i (val x) = 0)
    (hj : side j (val x) = 0) : j = i ∨ j = i + 1 ∨ i = j + 1 := by
  have h0 := side_nonneg 0 x; have h1 := side_nonneg 1 x; have h2 := side_nonneg 2 x
  have h3 := side_nonneg 3 x; have h4 := side_nonneg 4 x; have h5 := side_nonneg 5 x
  fin_cases i <;> fin_cases j <;> simp [side, coeffX, coeffY, coeffOne] at * <;>
    first | decide | (exfalso; linarith)

/-- Every point lies in the domain of a chart. -/
theorem exists_mem_dom (x : Hex) : ∃ k, val x ∈ dom k := by
  have hpos : ∀ i, side i (val x) ≠ 0 → 0 < side i (val x) := fun i h =>
    lt_of_le_of_ne (side_nonneg i x) (Ne.symm h)
  by_cases h : ∃ i, side i (val x) = 0
  · obtain ⟨i, hi⟩ := h
    by_cases hn : side (i + 1) (val x) = 0
    · refine ⟨i, fun j hj hj' => hpos j fun hz => ?_⟩
      rcases eq_or_adjacent hi hz with e | e | e
      · exact hj e
      · exact hj' e
      · rcases eq_or_adjacent hn hz with e' | e' | e'
        · exact hj' e'
        · subst e'
          exact absurd e ((by decide : ∀ i : Fin 6, i ≠ i + 1 + 1 + 1) i)
        · exact hj (add_right_cancel e').symm
    · refine ⟨i - 1, fun j hj hj' => hpos j fun hz => ?_⟩
      rw [sub_add_cancel] at hj'
      rcases eq_or_adjacent hi hz with e | e | e
      · exact hj' e
      · exact hn (e ▸ hz)
      · exact hj (eq_sub_of_add_eq e.symm)
  · exact ⟨0, fun j _ _ => hpos j fun hz => h ⟨j, hz⟩⟩

/-- The corner of the chart used at a point. -/
def chartCorner (x : Hex) : Fin 6 := (exists_mem_dom x).choose

/-- The point lies in the domain of its chart. -/
theorem mem_dom_chartCorner (x : Hex) : val x ∈ dom (chartCorner x) :=
  (exists_mem_dom x).choose_spec

/-- The hexagon is charted on the quadrant by its six corner charts. -/
instance : ChartedSpace (EuclideanQuadrant 2) Hex where
  atlas := range cornerChart
  chartAt x := cornerChart (chartCorner x)
  mem_chart_source := mem_dom_chartCorner
  chart_mem_atlas x := ⟨chartCorner x, rfl⟩

/-- Changes of charts are affine. -/
theorem coord_coordInv_eq (k l : Fin 6) (v : EuclideanSpace ℝ (Fin 2)) :
    coord l (coordInv k v) = ((lin l).comp (linInv k)) v + (cst l - lin l (linInv k (cst k))) := by
  rw [coord, coordInv, map_sub, map_sub]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  abel

/-- The hexagon is a smooth manifold with corners. -/
instance isManifold : IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ Hex := by
  refine isManifold_of_contDiffOn (modelWithCornersEuclideanQuadrant 2) ∞ Hex ?_
  rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
  refine ContDiffOn.congr (f := fun v => coord l (coordInv k v))
    (by unfold coord coordInv; fun_prop) ?_
  rintro v ⟨⟨hv, -⟩, hr⟩
  obtain ⟨w, rfl⟩ := hr
  rw [ModelWithCorners.left_inv] at hv
  show coord l (val (toHex (coordInv k ((modelWithCornersEuclideanQuadrant 2).symm
    ((modelWithCornersEuclideanQuadrant 2) w)).1))) = _
  rw [ModelWithCorners.left_inv, val_toHex]
  · rfl
  · exact mem_hex_of_coord_nonneg hv fun i => by rw [coord_coordInv]; exact w.2 i

/-- The sides through a point. -/
def zeros (x : Hex) : Finset (Fin 6) :=
  open Classical in Finset.univ.filter fun i => side i (val x) = 0

/-- The corner index is the number of sides through the point. -/
theorem cornerIndex_eq_card_zeros (x : Hex) :
    cornerIndex (m := 2) x = (zeros x).card := by
  set k := chartCorner x
  have hd := mem_dom_chartCorner x
  have hk : k ≠ k + 1 := by
    have : ∀ k : Fin 6, k ≠ k + 1 := by decide
    exact this k
  have hz : zeros x ⊆ {k, k + 1} := by
    intro i hi
    simp only [zeros, Finset.mem_filter] at hi
    by_contra hne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    exact (hd i hne.1 hne.2).ne' hi.2
  have hc : zeros x = ({k, k + 1} : Finset (Fin 6)).filter fun i => side i (val x) = 0 := by
    ext i
    simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨hz (by simp [zeros, h]), h⟩, fun h => h.2⟩
  rw [hc, Finset.card_filter, Finset.sum_pair hk]
  show (Finset.univ.filter fun i : Fin 2 => (quadCoord k x).1 i = 0).card = _
  rw [Finset.card_filter, Fin.sum_univ_two]
  simp only [quadCoord, coord_zero, coord_one]

/-- A side of the hexagon. -/
def edge (i : Fin 6) : Set Hex := {x | side i (val x) = 0}

/-- A side without its two ends. -/
def openEdge (i : Fin 6) : Set Hex :=
  {x | side i (val x) = 0 ∧ ∀ j, j ≠ i → 0 < side j (val x)}

/-- The midpoints of the sides, as points of the plane. -/
def mid : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[3 / 2, 0], !₂[5 / 2, 1 / 2], !₂[5 / 2, 3 / 2], !₂[3 / 2, 2], !₂[1 / 2, 3 / 2],
    !₂[1 / 2, 1 / 2]]

/-- The midpoint of a side lies on this side alone. -/
theorem side_mid (i : Fin 6) : side i (mid i) = 0 ∧ ∀ j, j ≠ i → 0 < side j (mid i) := by
  refine ⟨?_, fun j hj => ?_⟩
  · fin_cases i <;> simp [side, mid, coeffX, coeffY, coeffOne] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [side, mid, coeffX, coeffY, coeffOne] at hj ⊢ <;>
      norm_num

/-- The midpoint of a side, as a point of the hexagon. -/
def midPt (i : Fin 6) : Hex := ⟨mid i, fun j => by
  by_cases h : j = i
  · exact h ▸ (side_mid i).1.ge
  · exact ((side_mid i).2 j h).le⟩

/-- The midpoint lies on the open side. -/
theorem midPt_mem_openEdge (i : Fin 6) : midPt i ∈ openEdge i := side_mid i

/-- The corner index is one exactly on the open sides. -/
theorem cornerIndex_eq_one_iff (x : Hex) :
    cornerIndex (m := 2) x = 1 ↔ ∃ i, x ∈ openEdge i := by
  rw [cornerIndex_eq_card_zeros, Finset.card_eq_one]
  refine exists_congr fun i => ?_
  simp only [Finset.ext_iff, zeros, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  exact ⟨fun h => ⟨(h i).2 rfl, fun j hj =>
      lt_of_le_of_ne (side_nonneg j x) fun e => hj ((h j).1 e.symm)⟩,
    fun h j => ⟨fun e => by_contra fun hj => (h.2 j hj).ne' e, fun e => e ▸ h.1⟩⟩

/-- A side of the hexagon is convex in the plane, and so is an open side. -/
theorem convex_val_image_openEdge (i : Fin 6) : Convex ℝ (val '' openEdge i) := by
  have h : val '' openEdge i = {p | side i p = 0 ∧ ∀ j, j ≠ i → 0 < side j p} := by
    ext p
    refine ⟨?_, fun hp => ⟨⟨p, fun j => ?_⟩, hp, rfl⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · by_cases hj : j = i
      · exact hj ▸ hp.1.ge
      · exact (hp.2 j hj).le
  rw [h]
  rintro p hp q hq s t hs ht hst
  refine ⟨by rw [side_combination i p q hst, hp.1, hq.1]; ring, fun j hj => ?_⟩
  rw [side_combination j p q hst]
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add] at hst
    subst hst
    simpa using hq.2 j hj
  · have := mul_pos hs (hp.2 j hj)
    have := mul_nonneg ht (hq.2 j hj).le
    linarith

/-- An open side is preconnected. -/
theorem isPreconnected_openEdge (i : Fin 6) : IsPreconnected (openEdge i) :=
  (Topology.IsInducing.subtypeVal.isPreconnected_image).1
    (convex_val_image_openEdge i).isPreconnected

/-- The component of a point of an open side among the points of corner index one is that open
side. -/
theorem connectedComponentIn_openEdge {i : Fin 6} {x : Hex} (hx : x ∈ openEdge i) :
    connectedComponentIn {y : Hex | cornerIndex (m := 2) y = 1} x = openEdge i := by
  have hsub : openEdge i ⊆ {y : Hex | cornerIndex (m := 2) y = 1} := fun y hy =>
    (cornerIndex_eq_one_iff y).2 ⟨i, hy⟩
  refine Subset.antisymm ?_ ((isPreconnected_openEdge i).subset_connectedComponentIn hx hsub)
  set U : Set Hex := ⋂ j, ⋂ _ : j ≠ i, {y | 0 < side j (val y)}
  set V : Set Hex := {y | 0 < side i (val y)}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const ((continuous_side j).comp continuous_val)
  have hV : IsOpen V := isOpen_lt continuous_const ((continuous_side i).comp continuous_val)
  have hkey : ∀ y : Hex, cornerIndex (m := 2) y = 1 →
      y ∈ openEdge i ∧ y ∉ V ∨ y ∈ V ∧ y ∉ U := by
    intro y hy
    obtain ⟨j, hj⟩ := (cornerIndex_eq_one_iff y).1 hy
    by_cases h : j = i
    · subst h
      exact Or.inl ⟨hj, hj.1.not_gt⟩
    · refine Or.inr ⟨hj.2 i (Ne.symm h), fun hu => ?_⟩
      exact (mem_iInter₂.1 hu j h).ne' hj.1
  have hsub' := connectedComponentIn_subset {y : Hex | cornerIndex (m := 2) y = 1} x
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn U V hU hV
      (fun y hy => (hkey y (hsub' hy)).elim (fun h => Or.inl (mem_iInter₂.2 h.1.2))
        fun h => Or.inr h.1)
      (eq_empty_of_forall_notMem fun y hy => (hkey y (hsub' hy.1)).elim (fun h => h.2 hy.2.2)
        fun h => h.2 hy.2.1) with h | h
  · exact fun y hy => (hkey y (hsub' hy)).elim (fun e => e.1) fun e => absurd (h hy) e.2
  · exact absurd (h (mem_connectedComponentIn (hsub hx))) hx.1.not_gt

/-- The closure of an open side is the side. -/
theorem closure_openEdge (i : Fin 6) : closure (openEdge i) = edge i := by
  refine Subset.antisymm (closure_minimal (fun y hy => hy.1)
    (isClosed_eq ((continuous_side i).comp continuous_val) continuous_const)) fun y hy => ?_
  refine closure_subtype.2 ?_
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • val y + t • mid i ∈ val '' openEdge i := by
    intro t ht
    have hp : ∀ j, side j ((1 - t) • val y + t • mid i) =
        (1 - t) * side j (val y) + t * side j (mid i) :=
      fun j => side_combination j _ _ (by ring)
    have hi : side i ((1 - t) • val y + t • mid i) = 0 := by
      rw [hp, show side i (val y) = 0 from hy, (side_mid i).1]; ring
    have hj : ∀ j, j ≠ i → 0 < side j ((1 - t) • val y + t • mid i) := fun j hj => by
      rw [hp]
      have := mul_nonneg (sub_nonneg.2 ht.2.le) (side_nonneg j y)
      have := mul_pos ht.1 ((side_mid i).2 j hj)
      linarith
    refine ⟨⟨_, fun j => ?_⟩, ⟨hi, hj⟩, rfl⟩
    by_cases h : j = i
    · exact h ▸ hi.ge
    · exact (hj j h).le
  have hlim : Tendsto (fun t : ℝ => (1 - t) • val y + t • mid i) (𝓝[>] 0) (𝓝 (val y)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun t : ℝ => (1 - t) • val y + t • mid i := by fun_prop
    simpa using this.tendsto 0
  exact mem_closure_of_tendsto hlim
    (eventually_of_mem (Ioo_mem_nhdsGT one_pos) hmem)

/-- The connected faces are the six sides. -/
theorem connectedFaces_eq : connectedFaces (m := 2) Hex = range edge := by
  ext F
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := (cornerIndex_eq_one_iff x).1 hx
    exact ⟨i, by rw [connectedComponentIn_openEdge hi, closure_openEdge]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨midPt i, (cornerIndex_eq_one_iff _).2 ⟨i, midPt_mem_openEdge i⟩,
      by rw [connectedComponentIn_openEdge (midPt_mem_openEdge i), closure_openEdge]⟩

/-- Different sides are different sets. -/
theorem edge_injective : Function.Injective edge := fun i j h => by
  by_contra hne
  have : midPt i ∈ edge j := h ▸ (side_mid i).1
  exact ((side_mid i).2 j (Ne.symm hne)).ne' this

/-- The two faces: the even sides and the odd sides. -/
def face (a : Fin 2) : Set Hex := ⋃ i ∈ {i : Fin 6 | (i : ℕ) % 2 = a.val}, edge i

/-- Membership in a face. -/
theorem mem_face {a : Fin 2} {x : Hex} :
    x ∈ face a ↔ ∃ i : Fin 6, (i : ℕ) % 2 = a.val ∧ side i (val x) = 0 := by
  simp [face, edge]

/-- Two different sides of the same parity are disjoint. -/
theorem disjoint_edge {i j : Fin 6} (h : i ≠ j) (hp : (i : ℕ) % 2 = (j : ℕ) % 2) :
    Disjoint (edge i) (edge j) := disjoint_left.2 fun x hi hj => by
  have key : ∀ i j : Fin 6, (i : ℕ) % 2 = (j : ℕ) % 2 → j = i + 1 → False := by decide
  rcases eq_or_adjacent hi hj with e | e | e
  · exact h e.symm
  · exact key i j hp e
  · exact key j i hp.symm e

/-- The hexagon as a `⟨2⟩`-manifold. -/
def faces : JanichStructure (m := 2) Hex 2 :=
  JanichStructure.ofNotSubsetInter face
    (fun x => by
      rw [connectedFaces_eq, cornerIndex_eq_card_zeros,
        show {F ∈ range edge | x ∈ F} = edge '' (zeros x : Set (Fin 6)) from by
          ext F
          constructor
          · rintro ⟨⟨i, rfl⟩, hi⟩
            exact ⟨i, by simpa [zeros, edge] using hi, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨⟨i, rfl⟩, by simpa [zeros, edge] using hi⟩,
        edge_injective.injOn.encard_image, encard_coe_eq_coe_finsetCard])
    (fun a => ⟨edge '' {i : Fin 6 | (i : ℕ) % 2 = a.val},
      connectedFaces_eq ▸ image_subset_range _ _,
      fun _ ⟨i, hi, hF⟩ _ ⟨j, hj, hG⟩ hne => by
        subst hF hG
        exact disjoint_edge (fun e => hne (e ▸ rfl)) (hi.trans hj.symm),
      by rw [sUnion_image]; rfl⟩)
    (by
      ext x
      simp only [mem_iUnion, mem_face]
      change _ ↔ (modelWithCornersEuclideanQuadrant 2).IsBoundaryPoint x
      rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
        ModelWithCorners.IsInteriorPoint]
      change _ ↔ coord (chartCorner x) (val x) ∈
        interior (range (Subtype.val : EuclideanQuadrant 2 → _))
      rw [range_euclideanQuadrant, interior_euclideanQuadrant]
      simp only [mem_ofPred_eq, Fin.forall_fin_two, coord_zero, coord_one]
      constructor
      · intro h
        have key : ∀ i, 0 < side i (val x) := fun i =>
          lt_of_le_of_ne (side_nonneg i x) fun e => h
            ⟨⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩, i, rfl, e.symm⟩
        exact ⟨key _, key _⟩
      · rintro ⟨h0, h1⟩ ⟨a, i, -, hi⟩
        by_cases e0 : i = chartCorner x
        · exact h0.ne' (e0 ▸ hi)
        by_cases e1 : i = chartCorner x + 1
        · exact h1.ne' (e1 ▸ hi)
        exact (mem_dom_chartCorner x i e0 e1).ne' hi)
    (fun a b hab F hF hsub => by
      rw [connectedFaces_eq] at hF
      obtain ⟨i, rfl⟩ := hF
      obtain ⟨ha, hb⟩ := hsub (show midPt i ∈ edge i from (side_mid i).1)
      obtain ⟨j, hj, hj0⟩ := mem_face.1 ha
      obtain ⟨l, hl, hl0⟩ := mem_face.1 hb
      have ej : j = i := by_contra fun e => ((side_mid i).2 j e).ne' hj0
      have el : l = i := by_contra fun e => ((side_mid i).2 l e).ne' hl0
      exact hab (Fin.ext (by rw [← hj, ← hl, ej, el])))

/-- The derivative of a change of charts. -/
theorem fderivWithin_transition (k l : Fin 6) {x : Hex} (hk : val x ∈ dom k) :
    fderivWithin ℝ
        ((cornerChart l).extend (modelWithCornersEuclideanQuadrant 2) ∘
          ((cornerChart k).extend (modelWithCornersEuclideanQuadrant 2)).symm)
        (range (modelWithCornersEuclideanQuadrant 2)) (coord k (val x)) =
      (lin l).comp (linInv k) := by
  have hmem : coord k (val x) ∈ range (modelWithCornersEuclideanQuadrant 2) :=
    ⟨quadCoord k x, rfl⟩
  have hev : ((cornerChart l).extend (modelWithCornersEuclideanQuadrant 2) ∘
      ((cornerChart k).extend (modelWithCornersEuclideanQuadrant 2)).symm)
      =ᶠ[𝓝[range (modelWithCornersEuclideanQuadrant 2)] (coord k (val x))]
      fun v => coord l (coordInv k v) := by
    have ho : IsOpen ((coordInv k) ⁻¹' dom k) :=
      (isOpen_dom k).preimage (by unfold coordInv; fun_prop)
    filter_upwards [inter_mem_nhdsWithin _ (ho.mem_nhds
      (by rw [mem_preimage, coordInv_coord]; exact hk))] with v hv
    obtain ⟨⟨w, rfl⟩, hv⟩ := hv
    show coord l (val (toHex (coordInv k ((modelWithCornersEuclideanQuadrant 2).symm
      ((modelWithCornersEuclideanQuadrant 2) w)).1))) = _
    rw [ModelWithCorners.left_inv, val_toHex]
    · rfl
    · exact mem_hex_of_coord_nonneg hv fun i => by rw [coord_coordInv]; exact w.2 i
  rw [hev.fderivWithin_eq_of_mem hmem,
    funext (coord_coordInv_eq k l)]
  exact (((lin l).comp (linInv k)).hasFDerivAt.add_const _).hasFDerivWithinAt.fderivWithin
    ((modelWithCornersEuclideanQuadrant 2).uniqueDiffOn _ hmem)

/-- The orientation of the plane, which each chart preserves. -/
def orientation : TangentOrientation (modelWithCornersEuclideanQuadrant 2) Hex 2 where
  toFun _ := ColouredUnitSquare.stdBasis.orientation
  exists_frame x₀ := by
    set T := trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (modelWithCornersEuclideanQuadrant 2)) x₀
    have hB : T.baseSet = (cornerChart (chartCorner x₀)).source := rfl
    refine ⟨T.baseSet, hB ▸ (cornerChart (chartCorner x₀)).open_source.mem_nhds
        (mem_dom_chartCorner x₀),
      fun i x => ⟨x, T.symm x (ColouredUnitSquare.stdBasis i)⟩, fun i => ?_, true,
      fun x hx => ?_⟩
    · exact (T.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn fun x hx => T.mem_target.2 hx).congr
        fun x hx => T.mk_symm hx (ColouredUnitSquare.stdBasis i)
    · set k := chartCorner x
      set l := chartCorner x₀
      have hsymm : ∀ w, T.symm x w = lin k (linInv l w) := by
        intro w
        have h2 : (T ⟨x, lin k (linInv l w)⟩).2 = w := by
          rw [TangentBundle.trivializationAt_apply]
          refine Eq.trans (congrArg (fun D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
            D (lin k (linInv l w))) (fderivWithin_transition k l (mem_dom_chartCorner x))) ?_
          show lin l (linInv k (lin k (linInv l w))) = w
          rw [linInv_lin, lin_linInv]
        conv_lhs => rw [← h2]
        exact T.symm_apply_apply_mk hx _
      let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun w => lin k (linInv l w)
          invFun := fun w => lin l (linInv k w)
          map_add' := fun a b => by simp
          map_smul' := fun c a => by simp
          left_inv := fun w => by simp [linInv_lin, lin_linInv]
          right_inv := fun w => by simp [linInv_lin, lin_linInv] }
      refine ⟨ColouredUnitSquare.stdBasis.map A, fun i => ⟨rfl, (hsymm _).symm⟩, ?_⟩
      refine iff_of_true ?_ rfl
      refine Eq.symm ((Module.Basis.orientation_eq_iff_det_pos ColouredUnitSquare.stdBasis
        (ColouredUnitSquare.stdBasis.map A)).2 ?_)
      rw [ColouredUnitSquare.det_stdBasis]
      have hl := minor_pos l
      have hk := minor_pos k
      refine lt_of_lt_of_eq (div_pos hk hl) ?_
      simp [A, ColouredUnitSquare.stdBasis, lin, linInv, mat_apply]
      field_simp
      simp [minor]
      ring

end OpenClosedHexagon
