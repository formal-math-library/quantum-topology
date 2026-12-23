import Canon.CobordismSingularities.Cone
import Canon.CobordismSingularities.LinkEvaluation
import Canon.CobordismSingularities.Structured.OfFramed
import Canon.CobordismSingularities.Structured.Datum.Sanity
import Canon.Lemmas.CobordismSingularities.DomainWall
import Canon.Lemmas.CobordismSingularities.HalfIntervalEndValue
import Canon.Lemmas.CobordismSingularities.IntervalDatum
import Canon.Lemmas.CobordismSingularities.Structured.DiscreteLabels
import Canon.Lemmas.CobordismSingularities.MarkedCircles
import Canon.Lemmas.CobordismSingularities.Structured.LengthZero

/-!
# Tests for framed data as structured ones

The data.

* The spaces of labels are discrete with the same points and the bundles trivial; a datum with a
  circle of labels is not the structured datum of a framed one.
* Read through the coordinate frame at a label, a link is the framed link at that label; framed
  shapes are data by the same laws as their structured shapes, and their tuples the same.
* Of the end of the half-interval the value at the radial component `b` and the vector `v` of
  the stratum is `(v, b)`; of the two sides of a domain wall the positive one has `(v, b)`, the
  negative one `(v, -b)`.
* The radial direction is that in which the cone is a morphism and the link is not, and it is the
  same in every frame at a label.
* At both ends of an interval the wall is the end itself, the link there being a point.
* A wall inside a link has the coordinates of the point of its link where these are put and those
  of the stratum in the coordinates of the stratum; at a marked point of a circle the branch at
  the place one is at the first body coordinate.

The bordisms.

* The intervals and strata are kept, so the map is injective on every level; its image is the
  bordisms whose walls are the products, and in length zero it is bijective.
* The identification of a wall puts the point and vector of the link among the coordinates free at
  the stratum and keeps those of the stratum.
* The cone on the link of a domain wall has a wall over both sides.
-/

namespace CobordismSingularities.OfFramedSanity

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

/-! ### The data -/

section Data

variable {n k : ℕ}

/-- The spaces of labels are discrete and have the labels as points. -/
theorem bundle_discrete (X : SingularityDatum n k) (j : Fin (k + 1)) :
    DiscreteTopology (X.toStructured.bundle j).Base ∧
      Nonempty ((X.toStructured.bundle j).Base ≃ X.Label j) :=
  ⟨inferInstanceAs (DiscreteTopology (WithDiscreteTopology (X.Label j))),
    ⟨⟨fun x => x.ofTopology, fun x => WithTopology.toTopology ⊥ x, fun _ => rfl,
      fun _ => rfl⟩⟩⟩

/-- The bundles are trivial: the total spaces are the products of the labels with `ℝ^(n - j)`,
over the labels, and every fibre is that Euclidean space. -/
theorem bundle_trivial (X : SingularityDatum n k) (j : Fin (k + 1)) :
    (∃ h : (X.toStructured.bundle j).Total ≃ₜ
        WithDiscreteTopology (X.Label j) × EuclideanSpace ℝ (Fin (n - j)),
      ∀ t, (h t).1 = t.proj) ∧
      ∀ x, Nonempty ((X.toStructured.bundle j).Fiber x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - j))) :=
  ⟨⟨Bundle.Trivial.homeomorphProd (WithDiscreteTopology (X.Label j))
      (EuclideanSpace ℝ (Fin (n - j))), fun _ => rfl⟩,
    fun _ => ⟨LinearIsometryEquiv.refl ℝ _⟩⟩

/-- **Non-example.** A circle of labels with empty links is a structured datum of no framed
datum. -/
theorem exists_not_framed :
    ∃ Y : StructuredSingularityDatum 2 1, ∀ X : SingularityDatum 2 1, X.toStructured ≠ Y := by
  refine ⟨StructuredDatumSanity.emptyData (Nat.le_succ 1)
    fun j => StructuredDatumSanity.spaceBundle Circle _, fun X h => ?_⟩
  have hd : DiscreteTopology Circle :=
    (congrArg (fun Y : StructuredSingularityDatum 2 1 => DiscreteTopology (Y.bundle 1).Base)
      h).mp (bundle_discrete X 1).1
  have : ConnectedSpace Circle := inferInstance
  obtain ⟨z, hz⟩ : ∃ z : Circle, z ≠ 1 := ⟨Circle.exp Real.pi, fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    simp [Circle.coe_exp] at this
    norm_num at this⟩
  exact hz (PreconnectedSpace.constant (Y := Circle) inferInstance continuous_id)

/-- Read through the coordinate frame at a label, a link is the framed link at that label. -/
theorem frameCylinder_standard (X : SingularityDatum n k) (i : Fin k) (x : X.Label i.succ)
    (j : Fin ((i : ℕ) + 1)) :
    X.toStructured.toStructuredShape.frameCylinder i
        (⟨WithTopology.toTopology ⊥ x, EuclideanSpace.basisFun (Fin (n - ((i : ℕ) + 1))) ℝ⟩ :
          OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.toStructured.bundle i.succ).Fiber) j =
      X.link i x j := by
  have hL := X.isLink i x
  ext z
  constructor
  · rintro ⟨hbox, hl, b, v, hzv, zF, hF, hq, hv, h4⟩
    refine Set.mem_of_eq_of_mem ?_ (hL.mem_of_time hF hbox hl)
    exact Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst hq :).symm rfl)
      (Prod.ext (congrArg Prod.snd hq :).symm (hzv.trans hv.symm))) h4.symm
  · intro hz
    obtain ⟨b, v, hzv⟩ := exists_eq_linkDirection fun d hd => ((hL.2 j z hz).1 d hd).2
    exact ⟨((hL.1.1 j).subset_box 0 hz :), fun d hd => ((hL.2 j z hz).1 d hd).1, b, v, hzv, z,
      hz, rfl, hzv, rfl⟩

/-- **The end of the half-interval.** In the framed variation of Example 4.3.22, the value at the
vector `v` of the stratum and the radial component `b` is `(v, b)`, as in `ζ_x ⊕ ℝ`: first the
stratum, last the radial direction; and all `b`, `v` occur. -/
theorem halfIntervalEnd_value (n : ℕ) :
    (∀ q ∈ (halfIntervalEnd n).datum.toStructured.link 0 0,
      let w : EuclideanSpace ℝ (Fin (n + 1)) := q.2.snd
      (∀ e : Fin n, w e.castSucc = (show EuclideanSpace ℝ (Fin n) from q.1.2.2.snd) e) ∧
        w (Fin.last n) = q.1.2.1) ∧
    ∀ (b : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1 - (0 + 1)))),
      ∃ q ∈ (halfIntervalEnd n).datum.toStructured.link 0 0, q.1.2.1 = b ∧ q.1.2.2.snd = v := by
  obtain ⟨-, g2, -⟩ := (Link.baseDatum (n := n + 1) 0).baseInclusion_graphs
    (Link.regularLabel 0) _ (halfIntervalEnd n).cell
  constructor
  · rintro q ⟨z, hz, -, hv, hq⟩ w
    obtain ⟨hl, he⟩ := halfIntervalEnd_link_value n q.1.2.2.proj.ofTopology (z := z) hz
    refine ⟨fun e => ?_, ?_⟩
    · refine ((congrArg (fun u => (show EuclideanSpace ℝ (Fin (n + 1)) from u) e.castSucc)
        (congrArg TotalSpace.snd hq :)).symm.trans (he e)).trans ?_
      simp [hv, linkDirection]
    · refine ((congrArg (fun u => (show EuclideanSpace ℝ (Fin (n + 1)) from u) (Fin.last n))
        (congrArg TotalSpace.snd hq :)).symm.trans hl).trans ?_
      simp [hv, linkDirection]
  · intro b v
    obtain ⟨⟨t, u⟩, ht, -⟩ := exists_linkTime (n + 1) 0
    let y : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0 :=
      (((0, (t, u)), (0, linkDirection (n + 1) 0 b v)),
        ⟨PUnit.unit, (CobordismProgram.halfIntervalFrame n).repr.symm
          (WithLp.toLp 2 (linkDirection (n + 1) 0 b v))⟩)
    have hy : y ∈ (halfIntervalEnd n).cell.1.2 (0 : Fin 1) :=
      (StrSimplex.mem_graphInf_box _ _ _ y).2 ⟨rfl, ht, rfl, rfl⟩
    let z := (Link.baseDatum (n := n + 1) 0).baseGraph (Link.regularLabel 0) y
    have hz : z ∈ (halfIntervalEnd n).regularCell.1.2 0 0 := by
      rw [show (halfIntervalEnd n).regularCell.1.2 0 0 = _ from congrFun g2 0]
      exact ⟨y, hy, rfl⟩
    exact ⟨(((z.1.1.1, z.1.2.1), (b, ⟨WithTopology.toTopology ⊥
        ((halfIntervalEnd n).singularLabel), v⟩)), z.2), ⟨z, hz, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- **A domain wall.** In the framed variation of Example 4.3.23 the value is `(v, b)` on the
positive side and `(v, -b)` on the negative one. -/
theorem wallDatum_value (n : ℕ) :
    ∀ q ∈ (wallDatum n).toStructured.link 0 0,
      let w : EuclideanSpace ℝ (Fin (n + 1)) := q.2.snd
      (∀ e : Fin n, w e.castSucc = (show EuclideanSpace ℝ (Fin n) from q.1.2.2.snd) e) ∧
        w (Fin.last n) = bif q.2.proj.ofTopology then q.1.2.1 else -q.1.2.1 := by
  rintro q ⟨z, hz, -, hv, hq⟩ w
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨-, -, -, h4⟩ := mem_wallPoints.1 hβ
  have hs : q.2.proj.ofTopology = wallPointSide β := by rw [← hq, h4]
  obtain ⟨hl, he⟩ := halfIntervalFrame_apply n fun d : Fin (n + 1) =>
    (if wallPointSide β = false ∧ d = 0 then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ)
      (z.1.2.2 d)
  have hw : w = wallFrame n (wallPointSide β) z.1.2.2 :=
    (congrArg TotalSpace.snd hq).symm.trans (congrArg TotalSpace.snd h4 :)
  refine ⟨fun e => ?_, ?_⟩
  · rw [hw]
    refine (he e).trans ?_
    simp [hv, linkDirection, Fin.succ_ne_zero]
  · rw [hw, hs]
    refine hl.trans ?_
    cases wallPointSide β <;> simp [hv, linkDirection]

/-- The spaces of the framed variation of Example 4.3.22 are points in the codimensions `0` and
`1`, in place of `BO(n + 1)` and `BO(n)`. -/
theorem halfIntervalEnd_bundle (n : ℕ) (j : Fin ((0 : Fin (n + 1)).val + 2)) :
    Nonempty (((halfIntervalEnd n).datum.toStructured.bundle j).Base ≃ PUnit.{1}) := by
  have h : (j : ℕ) = 0 ∨ (j : ℕ) = (0 : Fin (n + 1)).val + 1 := by
    have := j.isLt
    simp only [Fin.val_zero] at this ⊢
    omega
  exact ⟨⟨fun _ => PUnit.unit, fun _ => WithTopology.toTopology ⊥ (Link.Label.ofEq h),
    fun _ => rfl, fun _ => rfl⟩⟩

/-- **The radial direction** is the direction in which the cone is a morphism and its link is
not: there a vector of a link has the radial component, in the looped directions `0`, and, if its
part in the bundle of the stratum vanishes, `0` in the directions in which the cone is none. -/
theorem radial_direction (X : SingularityDatum n k) (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    ∀ q ∈ X.toStructured.link i j, ∃ z ∈ X.link i q.1.2.2.proj.ofTopology j, z.2 = q.2 ∧
      (∀ d, morphismIndex n (i : ℕ) d = ⦋1⦌ → z.1.2.2 d = 0) ∧
      (∀ d, morphismIndex n ((i : ℕ) + 1) d = ⦋1⦌ → morphismIndex n (i : ℕ) d = ⦋0⦌ →
        z.1.2.2 d = q.1.2.1) ∧
      (q.1.2.2.snd = 0 → ∀ d, morphismIndex n ((i : ℕ) + 1) d = ⦋0⦌ → z.1.2.2 d = 0) := by
  rintro q ⟨z, hz, -, hv, hq⟩
  have h01 : (⦋1⦌ : SimplexCategory) ≠ ⦋0⦌ := fun h =>
    absurd (congrArg SimplexCategory.len h) (by simp)
  refine ⟨z, hz, hq, fun d hd => ?_, fun d hd hd' => ?_, fun h0 d hd => ?_⟩
  · have : (d : ℕ) < i := by
      by_contra h
      exact h01 (hd.symm.trans (morphismIndex_of_le (not_lt.1 h)))
    simp [hv, linkDirection, this.ne, not_lt.2 this.le]
  · have h1 : ¬ (d : ℕ) < i := fun h => h01 ((morphismIndex_of_lt h).symm.trans hd')
    have h2 : (d : ℕ) < i + 1 := by
      by_contra h
      exact h01 (hd.symm.trans (morphismIndex_of_le (not_lt.1 h)))
    have : (d : ℕ) = i := by omega
    simp [hv, linkDirection, this]
  · have h1 : (i : ℕ) < d := by
      by_contra h
      exact h01 ((morphismIndex_of_lt (by omega)).symm.trans hd)
    rw [hv, linkDirection, dif_pos h1, h0]
    rfl

/-- **The radial direction does not depend on the frame**, as `O(n - k)` fixes the inward
direction: read through any orthonormal frame at a label, the vectors without a component in the
directions of the stratum are those of the framed link. -/
theorem radial_any_frame (X : SingularityDatum n k) (i : Fin k)
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.toStructured.bundle i.succ).Fiber)
    (j : Fin ((i : ℕ) + 1)) (z : (X.toStructured.toStructuredShape.truncate i i.isLt.le).Graph j 0)
    (hz : ∀ d : Fin n, (i : ℕ) < d → z.1.2.2 d = 0) :
    z ∈ X.toStructured.toStructuredShape.frameCylinder i α j ↔
      z ∈ X.link i α.proj.ofTopology j := by
  have hL := X.isLink i α.proj.ofTopology
  have h0 : ∀ {b : ℝ} {v : EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1)))},
      z.1.2.2 = linkDirection n i b v → v = 0 := by
    intro b v h
    ext e
    have := hz ⟨(i : ℕ) + 1 + e, by omega⟩ (show (i : ℕ) < (i : ℕ) + 1 + e by omega)
    rw [h, linkDirection, dif_pos (show (i : ℕ) < (i : ℕ) + 1 + e by omega)] at this
    simpa using this
  constructor
  · rintro ⟨hbox, hl, b, v, hzv, zF, hF, hq, hv, h4⟩
    refine Set.mem_of_eq_of_mem ?_ (hL.mem_of_time hF hbox hl)
    have e : linkDirection n i b v = zF.1.2.2 := by
      rw [hv, h0 hzv]
      simp
      rfl
    exact Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst hq :).symm rfl)
      (Prod.ext (congrArg Prod.snd hq :).symm (hzv.trans e))) h4.symm
  · intro hm
    obtain ⟨b, v, hzv⟩ := exists_eq_linkDirection fun d hd => ((hL.2 j z hm).1 d hd).2
    refine ⟨((hL.1.1 j).subset_box 0 hm :), fun d hd => ((hL.2 j z hm).1 d hd).1, b, v, hzv, z,
      hm, rfl, hzv.trans ?_, rfl⟩
    rw [h0 hzv]
    simp
    rfl

/-- **Two sides.** Over a point of a wall both sides occur at every radial component `b`, with
last component `b` on the positive and `-b` on the negative side. -/
theorem wall_value (n : ℕ) (s : Bool) (b : ℝ) :
    ∃ q ∈ (wallDatum n).toStructured.link 0 0, q.1.2.1 = b ∧ q.2.proj.ofTopology = s ∧
      (show EuclideanSpace ℝ (Fin (n + 1)) from q.2.snd) (Fin.last n) = if s then b else -b := by
  obtain ⟨⟨t, u⟩, ht, -⟩ := exists_linkTime (n + 1) 0
  obtain rfl : u = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  obtain ⟨z, hz, hs, -, hv, -, hb⟩ := wallDatum_exists_point s ht (linkDirection (n + 1) 0 b 0)
  refine ⟨(((z.1.1.1, z.1.2.1), (b, ⟨WithTopology.toTopology ⊥ PUnit.unit,
      (0 : EuclideanSpace ℝ (Fin (n + 1 - (0 + 1))))⟩)),
      z.2),
    ⟨z, hz, rfl, hv, rfl⟩, rfl, hs, hb.trans ?_⟩
  simp [linkDirection]

/-- **Ends of an interval.** Over either end the wall inside the link is the end itself, whose
link is a point. -/
theorem interval_wall (n : ℕ) (a : ℝ) (ha : a = 1 ∨ a = -1) :
    ∃ w ∈ (intervalDatum n).toStructured.linkWall 1 ⟨0, Nat.zero_lt_one⟩ 0,
      w.1.1.2.1 2 = a ∧ w.2 = w.1.1.2 := by
  let x : (intervalDatum n).Label (Fin.succ 1) := PUnit.unit
  obtain ⟨zS, hS, h2⟩ := (intervalDatum_link_ends n x).2 a ha
  obtain ⟨t, ht, -⟩ := exists_linkTime (n + 2) 0
  let zE : StratumGraph (n + 2) 0 PUnit 0 :=
    (((0, t), (0, 0)), ⟨WithTopology.toTopology ⊥ PUnit.unit,
      (WithLp.toLp 2 (0 : Fin (n + 2) → ℝ) : EuclideanSpace ℝ (Fin (n + 2)))⟩)
  refine ⟨(((WithTopology.toTopology ⊥ x, (zS.1.1.1, zS.1.2.1)), (0, 0)),
    (zS.1.1.1, zS.1.2.1)), ⟨zS, hS, rfl, zE, ⟨rfl, ht, rfl, rfl⟩, rfl, ?_⟩, h2, rfl⟩
  simp [productPoint, linkEmb_zero]

/-- **The walls inside links are products.** At the coordinates where the smaller link is put a
point and vector of a wall have its components, at those of the stratum the components of the
stratum, and at the radial coordinate of the wall nothing. -/
theorem linkWall_coordinates (X : SingularityDatum n k) (i : Fin k) (i' : Fin (i : ℕ))
    (j : Fin ((i' : ℕ) + 1)) :
    ∀ w ∈ X.toStructured.linkWall i i' j,
      (∀ q, w.2.1 (linkCoord i i' q) = w.1.2.1 q ∧ w.2.2 (linkCoord i i' q) = w.1.2.2 q) ∧
        ∀ q ∈ stratumCoords i ((i' : ℕ) + 1),
          w.2.1 q = w.1.1.2.1 q ∧ w.2.2 q = w.1.1.2.2 q := by
  rintro w ⟨zS, hS, hq, zE, -, -, hp⟩
  have hs := (X.isLink i w.1.1.1.ofTopology).1.2.1 i'.succ 0 zS hS
  rw [hp, ← hq]
  refine ⟨fun q => ?_, fun q hqm => ?_⟩
  · obtain ⟨hx, hv⟩ := hs _ (linkCoord_notMem_stratumCoords i'.isLt (Nat.lt_succ_self _) q)
    simp [productPoint, linkEmb_apply_linkCoord i'.isLt.le, hx, hv]
  · have h0 : ∀ r, linkCoord i i' r ≠ q := fun r hr =>
      linkCoord_notMem_stratumCoords i'.isLt (Nat.lt_succ_self _) r (hr ▸ hqm)
    simp [productPoint, linkEmb_eq_zero h0]

/-- **A marked point of a circle.** Over it the branch at the place one lies in the link at the
first body coordinate, the stratum keeping the second. -/
theorem markedCircle_wall (n r : ℕ) (hr : 0 < r) :
    ∃ w ∈ (markedCirclesDatum n r).toStructured.linkWall 1 ⟨0, Nat.zero_lt_one⟩ 0,
      w.1.2.1 0 = 1 ∧ w.2.1 1 = 1 ∧ w.2.1 2 = 0 := by
  let x : (markedCirclesDatum n r).Label (Fin.succ 1) := PUnit.unit
  obtain ⟨zS, hS, hx⟩ := (markedCirclesDatum_singular n r x).symm.subset ⟨0, hr, rfl⟩
  obtain ⟨t, ht, -⟩ := exists_linkTime (n + 2) 0
  let zE : StratumGraph (n + 2) 0 PUnit 0 :=
    (((shiftInf (((1 : Fin 2) : ℕ) : ℝ) 0, t), (shiftInf 0 0, 0)),
      ⟨WithTopology.toTopology ⊥ PUnit.unit, branchFrame n 1 0⟩)
  let w : ((((markedCirclesDatum n r).toStructured.bundle (Fin.succ 1)).Base × PointVector) ×
      PointVector) × PointVector :=
    (((WithTopology.toTopology ⊥ x, (zS.1.1.1, zS.1.2.1)), (zE.1.1.1, zE.1.2.1)),
      productPoint 1 0 (zS.1.1.1, zS.1.2.1) (zE.1.1.1, zE.1.2.1))
  have hw : w ∈ (markedCirclesDatum n r).toStructured.linkWall 1 ⟨0, Nat.zero_lt_one⟩ 0 :=
    ⟨zS, hS, rfl, zE, Set.mem_iUnion.2 ⟨1, mem_branchGraphs.2 ⟨rfl, ht, rfl, rfl⟩⟩, rfl, rfl⟩
  obtain ⟨hc, hs⟩ := linkWall_coordinates (markedCirclesDatum n r) 1 ⟨0, Nat.zero_lt_one⟩ 0 w hw
  have h0 : zE.1.1.1 0 = 1 := by simp [zE, shiftInf]
  refine ⟨w, hw, h0, ?_, ?_⟩
  · have h := (hc 0).1
    simp only [linkCoord, linkBody] at h
    exact h.trans h0
  · refine (hs 2 (Or.inr ⟨by norm_num, by norm_num⟩)).1.trans ?_
    show zS.1.1.1 2 = 0
    rw [show zS.1.1.1 = extendZero 3 ![0, 0, ((0 : ℕ) : ℝ)] from hx]
    simp [extendZero]

end Data

/-! ### The bordisms -/

section Bordisms

variable {n k : ℕ} (X : SingularityDatum n k) {m : SegalGamma}
  {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The intervals and the strata are kept. -/
theorem strata_kept (p : ((X.bord.obj m).obj K).obj L) :
    (((X.toStructuredBord.app m).app K).app L p).1.1 = p.1.1 ∧
      (((X.toStructuredBord.app m).app K).app L p).1.2.1 = p.1.2 :=
  ⟨rfl, rfl⟩

/-- Different framed bordisms are different structured ones. -/
theorem injective :
    Function.Injective fun p : ((X.bord.obj m).obj K).obj L =>
      ((X.toStructuredBord.app m).app K).app L p := fun _ _ h =>
  Subtype.ext (Prod.ext (congrArg (fun t => t.1.1) h :) (congrArg (fun t => t.1.2.1) h :))

/-- The structured bordisms that come from framed ones are those whose walls are the products. -/
theorem range_iff (p : ((X.toStructured.bord.obj m).obj K).obj L) :
    (∃ q, ((X.toStructuredBord.app m).app K).app L q = p) ↔
      p.1.2.2 = X.toShape.productWalls p.1.2.1 := by
  constructor
  · rintro ⟨q, rfl⟩
    rfl
  · intro h
    refine ⟨⟨(p.1.1, p.1.2.1), fun j => p.2.1 j, ⟨p.2.2.1, fun i j β => ?_⟩, X.isLink,
      X.length_le⟩,
      Subtype.ext (Prod.ext rfl (Prod.ext rfl h.symm))⟩
    obtain ⟨ε, hc, hpos, hcol⟩ := p.2.2.2.2.1 i j β
    refine ⟨ε, hc, hpos, fun z hz => ?_⟩
    refine (hcol z hz).trans ?_
    rw [h]
    exact Set.ext_iff.1 (SingularityShape.coneGraph_productWalls i j β) z

/-- At the coordinates free at the stratum a point and vector of a wall have the components of the
link, and at those of the stratum the components of the stratum. -/
theorem wall_coordinates (p : ((X.bord.obj m).obj K).obj L) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) {w : WallGraph n L.unop.len}
    (hw : w ∈ (((X.toStructuredBord.app m).app K).app L p).1.2.2 i j β) :
    (∀ q, w.2.1 (linkCoord k i q) = w.1.2.1 q ∧ w.2.2 (linkCoord k i q) = w.1.2.2 q) ∧
      ∀ q ∈ stratumCoords k ((i : ℕ) + 1),
        w.2.1 q = w.1.1.1.1 q ∧ w.2.2 q = w.1.1.2.1 q := by
  obtain ⟨hd, hp⟩ := SingularityShape.mem_productWalls.1 hw
  obtain ⟨zS, hS, zE, hE, hx, hq⟩ := id hd
  have hs := p.2.2.1 i.succ β zS hS
  have h1 : w.1.1 = zS.1 := congrArg Prod.fst hq
  rw [hp, h1]
  refine ⟨fun q => ?_, fun q hqm => ?_⟩
  · obtain ⟨hx, hv⟩ := hs _ (linkCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _) q)
    simp [productPoint, linkEmb_apply_linkCoord i.isLt.le, hx, hv]
  · have h0 : ∀ r, linkCoord k i r ≠ q := fun r hr =>
      linkCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _) r (hr ▸ hqm)
    simp [productPoint, linkEmb_eq_zero h0]

end Bordisms

/-- **One notion of tuple.** The strata of a framed bordism are those of a structured one whose
walls are the products. -/
theorem isTuple_iff {n k m l : ℕ} (X : SingularityDatum n k) {K : Fin n → ℕ}
    (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ j : Fin (k + 1), Fin m → Set (X.toShape.Graph j l)) :
    X.toShape.IsTuple I G ↔
      X.toStructured.toStructuredShape.IsTuple I G (X.toShape.productWalls G) := by
  refine ⟨fun h => (SingularityShape.isStratified_productWalls X.isLink h).isTuple
    X.toStructured.isDatumShape, fun p =>
      ⟨fun j => p.1 j, ⟨p.2.1, fun i j β => ?_⟩, X.isLink, X.length_le⟩⟩
  obtain ⟨ε, hc, hpos, hcol⟩ := p.2.2.2.1 i j β
  refine ⟨ε, hc, hpos, fun z hz => ?_⟩
  refine (hcol z hz).trans ?_
  exact Set.ext_iff.1 (SingularityShape.coneGraph_productWalls i j β) z

/-- **One datum law.** If every link is read back through the coordinate frame, the structured shape
of a framed one is a datum when the length is at most the dimension and the framed links are
links, and only then. -/
theorem isDatumShape_iff {n k : ℕ} (X : SingularityShape n k)
    (hcyl : ∀ i x j, X.toStructured.frameCylinder i
      (coordinateFrame _ (WithTopology.toTopology ⊥ x)) j = X.link i x j) :
    X.toStructured.IsDatumShape ↔ k ≤ n ∧ ∀ i x, X.IsLink i x := by
  refine ⟨fun ⟨hk, hl, _⟩ => ⟨hk, ?_⟩, fun ⟨hk, h⟩ => ⟨hk,
    SingularityShape.isLinkFibre_toStructured h, SingularityShape.isLinkBundle_toStructured h⟩⟩
  obtain ⟨F, ⟨hF, he⟩, -⟩ := SingularityShape.existsUnique_toStructured_eq hk X.Label
    X.toStructured.link X.toStructured.linkWall (fun i x => hl i (coordinateFrame _ x))
    (by rintro i i' j w ⟨zS, -, -, zE, -, -, h⟩; exact h)
  have hlink : ∀ i j,
      (SingularityShape.toStructured (⟨X.Label, F⟩ : SingularityShape n k)).link i j =
      X.toStructured.link i j := fun i j =>
    congrFun (congrFun (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj he).2) :) i) j
  have hFX : F = X.2 := by
    funext i x j
    show F i x j = X.link i x j
    refine ((hF i x).frameCylinder_coordinates j).symm.trans ?_
    refine Eq.trans ?_ (hcyl i x j)
    ext z
    constructor
    · rintro ⟨hbox, hlo, b, v, hzv, hz⟩
      exact ⟨hbox, hlo, b, v, hzv, (Set.ext_iff.1 (hlink i j) _).1 hz⟩
    · rintro ⟨hbox, hlo, b, v, hzv, hz⟩
      exact ⟨hbox, hlo, b, v, hzv, (Set.ext_iff.1 (hlink i j) _).2 hz⟩
  subst hFX
  exact hF

/-- **Length zero.** Without singular strata the structured bordisms of a framed datum are the
framed ones. -/
theorem bijective_zero {n : ℕ} (X : SingularityDatum n 0) {m : SegalGamma}
    {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} :
    Function.Bijective fun p : ((X.bord.obj m).obj K).obj L =>
      ((X.toStructuredBord.app m).app K).app L p :=
  ⟨injective X, fun p => ⟨⟨(p.1.1, p.1.2.1), fun j => p.2.1 j, ⟨p.2.2.1, fun i => i.elim0⟩,
    fun i => i.elim0, Nat.zero_le n⟩,
    Subtype.ext (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0)))⟩⟩

/-- **A bordism with a wall.** The cone on the link of a domain wall has a wall, over both
sides. -/
theorem cone_wall (n : ℕ) (s : Bool) :
    ∃ p : ((((wallDatum n).bord.obj (1 : ℕ)).obj
        (op (morphismIndex (n + 1) 1))).obj (op ⦋0⦌)),
      ∃ w ∈ ((((wallDatum n).toStructuredBord.app (1 : ℕ)).app
          (op (morphismIndex (n + 1) 1))).app (op ⦋0⦌) p).1.2.2 0 0 0,
        w.1.2.1 0 = if s then 0 else 1 := by
  let x : (wallDatum n).Label (Fin.last 1) := PUnit.unit
  obtain ⟨⟨t, u⟩, ht, -⟩ := exists_linkTime (n + 1) 0
  obtain rfl : u = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  obtain ⟨zE, hE, -, -, hv, h0, -⟩ :=
    wallDatum_exists_point s ht (linkDirection (n + 1) 0 0 0)
  let zS : (wallDatum n).toShape.Graph (Fin.last 1) 0 :=
    (((0, ((fun _ => 1 / 2), ExtSimplex.vertex 0)), (0, 0)),
      ⟨WithTopology.toTopology ⊥ x, vertexFrame (wallDatum n).length_le 0⟩)
  have hS : zS ∈ ((wallDatum n).cone x).1.2 (Fin.last 1) 0 := by
    refine (Set.ext_iff.1 (SingularityDatum.coneGraphs_last (wallDatum n) x 0) zS).2 ?_
    refine ⟨rfl, fun d => ?_, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩
    rw [(SingularityDatum.coneIntervals_span d _).1, (SingularityDatum.coneIntervals_span d _).2]
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  refine ⟨(wallDatum n).cone x,
    ((zS.1, (zE.1.1.1, zE.1.2.1)), productPoint 1 0 (zS.1.1.1, zS.1.2.1) (zE.1.1.1, zE.1.2.1)),
    SingularityShape.mem_productWalls.2 ⟨⟨zS, hS,
      (((zE.1.1.1, zE.1.2.1), (0, ⟨WithTopology.toTopology ⊥ x,
        (0 : EuclideanSpace ℝ (Fin (n + 1 - (0 + 1))))⟩)), zE.2),
      ⟨zE, hE, rfl, hv, rfl⟩, rfl, rfl⟩, rfl⟩, h0⟩

end CobordismSingularities.OfFramedSanity
