import Canon.Lemmas.Bordism.OpenClosedStrip

/-!
# Straight paths in the unit square

The straight paths `r ↦ (m₁ r + n₁, m₂ r + n₂)` of the unit square `[0, 1]²` are smooth, and
their velocity, read in the chart at the point that they pass, is `(± m₁, ± m₂)`, with a sign
`-1` for each coordinate of the point that is `1`.  This file also computes when a basis of a
tangent plane of the square is positive, which vectors point out of the square at a point of its
lower or upper edge, and the connected components of the black boundary of the square, which
are these two edges.

* `ColouredUnitSquare.linePath`: the straight path.
* `ColouredUnitSquare.mfderivWithin_linePath`: its velocity.
* `ColouredUnitSquare.orientation_eq_iff`: the positive bases of the square.
* `ColouredUnitSquare.orientation_outward_velocity_iff`: when an outward vector followed by the
  velocity of a path along the lower or the upper edge is a positive basis.
* `ColouredUnitSquare.tEdge_eq_image_connectedComponent`: the components of the black boundary.
-/

open Set Topology Manifold SquareTwoBordism
open scoped ContDiff

noncomputable section

namespace ColouredUnitSquare

/-- The straight path `r ↦ (m₁ r + n₁, m₂ r + n₂)` in the unit square, clamped to the square. -/
def linePath (m₁ n₁ m₂ n₂ r : ℝ) : Sq :=
  pt (projIcc 0 1 zero_le_one (m₁ * r + n₁)) (projIcc 0 1 zero_le_one (m₂ * r + n₂))

/-- A straight path is continuous. -/
theorem continuous_linePath (m₁ n₁ m₂ n₂ : ℝ) : Continuous (linePath m₁ n₁ m₂ n₂) :=
  (continuous_projIcc.comp ((continuous_const.mul continuous_id).add continuous_const)).prodMk
    (continuous_projIcc.comp ((continuous_const.mul continuous_id).add continuous_const))

/-- Where it is not clamped, the first coordinate of a straight path is `m₁ r + n₁`. -/
theorem sc_linePath {m₁ n₁ : ℝ} (m₂ n₂ : ℝ) {r : ℝ} (h : m₁ * r + n₁ ∈ Icc (0 : ℝ) 1) :
    (sc (linePath m₁ n₁ m₂ n₂ r) : ℝ) = m₁ * r + n₁ := by
  show ((projIcc (0 : ℝ) 1 zero_le_one (m₁ * r + n₁) : unitInterval) : ℝ) = _
  rw [projIcc_of_mem _ h]

/-- Where it is not clamped, the second coordinate of a straight path is `m₂ r + n₂`. -/
theorem tc_linePath (m₁ n₁ : ℝ) {m₂ n₂ : ℝ} {r : ℝ} (h : m₂ * r + n₂ ∈ Icc (0 : ℝ) 1) :
    (tc (linePath m₁ n₁ m₂ n₂ r) : ℝ) = m₂ * r + n₂ := by
  show ((projIcc (0 : ℝ) 1 zero_le_one (m₂ * r + n₂) : unitInterval) : ℝ) = _
  rw [projIcc_of_mem _ h]

/-- In the chart of the square at `x`, a straight path is an affine curve of the plane whose
direction is `(± m₁, ± m₂)`, with the signs of the chart. -/
theorem toLp_chartCoord_affine (x : Sq) (m₁ n₁ m₂ n₂ r : ℝ) :
    (WithLp.toLp 2 ![chartCoord (sc x) (m₁ * r + n₁), chartCoord (tc x) (m₂ * r + n₂)] :
        EuclideanSpace ℝ (Fin 2)) =
      r • (WithLp.toLp 2 ![((chartSign (sc x) : ℝˣ) : ℝ) * m₁,
          ((chartSign (tc x) : ℝˣ) : ℝ) * m₂] : EuclideanSpace ℝ (Fin 2)) +
        WithLp.toLp 2 ![chartCoord (sc x) n₁, chartCoord (tc x) n₂] := by
  ext i
  fin_cases i
  · simp only [chartCoord, chartSign]
    split_ifs <;> simp <;> ring
  · simp only [chartCoord, chartSign]
    split_ifs <;> simp <;> ring

/-- A straight path, read in the chart of the square at `x`, where it is not clamped. -/
theorem extChartAt_linePath (x : Sq) {m₁ n₁ m₂ n₂ r : ℝ} (h₁ : m₁ * r + n₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : m₂ * r + n₂ ∈ Icc (0 : ℝ) 1) :
    extChartAt (modelWithCornersEuclideanQuadrant 2) x (linePath m₁ n₁ m₂ n₂ r) =
      r • (WithLp.toLp 2 ![((chartSign (sc x) : ℝˣ) : ℝ) * m₁,
          ((chartSign (tc x) : ℝˣ) : ℝ) * m₂] : EuclideanSpace ℝ (Fin 2)) +
        WithLp.toLp 2 ![chartCoord (sc x) n₁, chartCoord (tc x) n₂] := by
  show (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2)
    (linePath m₁ n₁ m₂ n₂ r) = _
  rw [extend_chartAt_apply, sc_linePath m₂ n₂ h₁, tc_linePath m₁ n₁ h₂, toLp_chartCoord_affine]

/-- A straight path that stays in the square during `[0, 1]` is smooth on `[0, 1]`. -/
theorem contMDiffOn_linePath {m₁ n₁ m₂ n₂ : ℝ}
    (h₁ : ∀ r ∈ Icc (0 : ℝ) 1, m₁ * r + n₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : ∀ r ∈ Icc (0 : ℝ) 1, m₂ * r + n₂ ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) ∞ (linePath m₁ n₁ m₂ n₂)
      (Icc 0 1) := by
  intro t ht
  rw [contMDiffWithinAt_iff_target]
  refine ⟨(continuous_linePath m₁ n₁ m₂ n₂).continuousWithinAt, ?_⟩
  have hA : ContDiff ℝ ∞ fun r : ℝ =>
      r • (WithLp.toLp 2 ![((chartSign (sc (linePath m₁ n₁ m₂ n₂ t)) : ℝˣ) : ℝ) * m₁,
          ((chartSign (tc (linePath m₁ n₁ m₂ n₂ t)) : ℝˣ) : ℝ) * m₂] :
            EuclideanSpace ℝ (Fin 2)) +
        WithLp.toLp 2 ![chartCoord (sc (linePath m₁ n₁ m₂ n₂ t)) n₁,
          chartCoord (tc (linePath m₁ n₁ m₂ n₂ t)) n₂] :=
    (contDiff_id.smul contDiff_const).add contDiff_const
  exact hA.contMDiff.contMDiffAt.contMDiffWithinAt.congr
    (fun r hr => extChartAt_linePath _ (h₁ r hr) (h₂ r hr))
    (extChartAt_linePath _ (h₁ t ht) (h₂ t ht))

/-- The velocity of a straight path that stays in the square during `[0, 1]`, read in the chart
at the point that it passes: `(± m₁, ± m₂)`, with the signs of the chart. -/
theorem mfderivWithin_linePath {m₁ n₁ m₂ n₂ : ℝ}
    (h₁ : ∀ r ∈ Icc (0 : ℝ) 1, m₁ * r + n₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : ∀ r ∈ Icc (0 : ℝ) 1, m₂ * r + n₂ ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) (linePath m₁ n₁ m₂ n₂)
        (Icc 0 1) t (1 : ℝ) =
      (WithLp.toLp 2 ![((chartSign (sc (linePath m₁ n₁ m₂ n₂ t)) : ℝˣ) : ℝ) * m₁,
        ((chartSign (tc (linePath m₁ n₁ m₂ n₂ t)) : ℝˣ) : ℝ) * m₂] :
          EuclideanSpace ℝ (Fin 2)) := by
  set v : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![((chartSign (sc (linePath m₁ n₁ m₂ n₂ t)) : ℝˣ) : ℝ) * m₁,
      ((chartSign (tc (linePath m₁ n₁ m₂ n₂ t)) : ℝˣ) : ℝ) * m₂] with hv
  set w : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![chartCoord (sc (linePath m₁ n₁ m₂ n₂ t)) n₁,
      chartCoord (tc (linePath m₁ n₁ m₂ n₂ t)) n₂] with hw
  have hset : (extChartAt 𝓘(ℝ, ℝ) t).symm ⁻¹' Icc (0 : ℝ) 1 ∩ range 𝓘(ℝ, ℝ) = Icc (0 : ℝ) 1 := by
    simp [chartAt_self_eq]
  have hW : ∀ r ∈ Icc (0 : ℝ) 1, writtenInExtChartAt 𝓘(ℝ, ℝ)
      (modelWithCornersEuclideanQuadrant 2) t (linePath m₁ n₁ m₂ n₂) r = r • v + w :=
    fun r hr => extChartAt_linePath _ (h₁ r hr) (h₂ r hr)
  have hD : HasDerivAt (fun r : ℝ => r • v + w) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).add_const w
  have hA : HasDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℝ)
      (modelWithCornersEuclideanQuadrant 2) t (linePath m₁ n₁ m₂ n₂)) v (Icc 0 1) t :=
    hD.hasDerivWithinAt.congr hW (hW t ht)
  have hM : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2)
      (linePath m₁ n₁ m₂ n₂) (Icc 0 1) t ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
    refine ⟨(continuous_linePath m₁ n₁ m₂ n₂).continuousWithinAt, ?_⟩
    rw [hset]
    exact hA
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht)
  rw [hM.mfderivWithin hU]
  exact one_smul ℝ v

/-- A basis `(e₀, e₁)` of the tangent plane of the square at `x`, read in the chart at `x`, is
positive exactly when its determinant has the sign of the chart: the product of the signs of
the chart in its two coordinates. -/
theorem orientation_eq_iff (x : Sq) (e : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    e.orientation = orientation.toFun x ↔
      0 < ((chartSign (sc x) : ℝˣ) : ℝ) * ((chartSign (tc x) : ℝˣ) : ℝ) *
        (e 0 0 * e 1 1 - e 1 0 * e 0 1) := by
  show e.orientation = (stdBasis.unitsSMul (chartSigns x)).orientation ↔ _
  rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_unitsSMul,
    AlternatingMap.smul_apply, det_stdBasis]
  simp only [Fin.prod_univ_two, chartSigns, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold chartSign
  split_ifs <;> simp

/-- At a point of the lower or upper edge of the square that is no corner, a vector points out
of the square exactly when its second coordinate in the chart is negative. -/
theorem isOutward_iff_of_tc (x : Sq) (h0 : 0 < (sc x : ℝ)) (h1 : (sc x : ℝ) < 1)
    (ht : tc x = 0 ∨ tc x = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanQuadrant.IsOutward (extChartAt (modelWithCornersEuclideanQuadrant 2) x x) v ↔
      v 1 < 0 := by
  have hz : extChartAt (modelWithCornersEuclideanQuadrant 2) x x =
      WithLp.toLp 2 ![chartCoord (sc x) (sc x), chartCoord (tc x) (tc x)] :=
    extend_chartAt_apply x x
  have hs : chartCoord (sc x) (sc x) = sc x := by rw [chartCoord, if_pos h1]
  have hc : chartCoord (tc x) (tc x) = 0 := by
    rcases ht with h | h <;> rw [h] <;> simp [chartCoord]
  rw [hz]
  constructor
  · rintro ⟨i, hi, hv⟩
    fin_cases i
    · have : chartCoord (sc x) (sc x) = 0 := hi
      linarith
    · exact hv
  · intro hv
    exact ⟨1, hc, hv⟩

/-- At a corner of the square a vector points out of the square exactly when one of its two
coordinates in the chart is negative. -/
theorem isOutward_iff_of_corner (x : Sq) (hs : sc x = 0 ∨ sc x = 1) (ht : tc x = 0 ∨ tc x = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanQuadrant.IsOutward (extChartAt (modelWithCornersEuclideanQuadrant 2) x x) v ↔
      v 0 < 0 ∨ v 1 < 0 := by
  have hz : extChartAt (modelWithCornersEuclideanQuadrant 2) x x =
      WithLp.toLp 2 ![chartCoord (sc x) (sc x), chartCoord (tc x) (tc x)] :=
    extend_chartAt_apply x x
  have h0 : chartCoord (sc x) (sc x) = 0 := by
    rcases hs with h | h <;> rw [h] <;> simp [chartCoord]
  have h1 : chartCoord (tc x) (tc x) = 0 := by
    rcases ht with h | h <;> rw [h] <;> simp [chartCoord]
  rw [hz]
  constructor
  · rintro ⟨i, -, hv⟩
    fin_cases i
    · exact Or.inl hv
    · exact Or.inr hv
  · rintro (hv | hv)
    · exact ⟨0, h0, hv⟩
    · exact ⟨1, h1, hv⟩

/-- At a point of the square off its boundary no vector points out of the square. -/
theorem not_isOutward_of_interior (x : Sq) (h0 : 0 < (sc x : ℝ)) (h1 : (sc x : ℝ) < 1)
    (h0' : 0 < (tc x : ℝ)) (h1' : (tc x : ℝ) < 1) (v : EuclideanSpace ℝ (Fin 2)) :
    ¬EuclideanQuadrant.IsOutward (extChartAt (modelWithCornersEuclideanQuadrant 2) x x) v := by
  have hz : extChartAt (modelWithCornersEuclideanQuadrant 2) x x =
      WithLp.toLp 2 ![chartCoord (sc x) (sc x), chartCoord (tc x) (tc x)] :=
    extend_chartAt_apply x x
  have hs : chartCoord (sc x) (sc x) = sc x := by rw [chartCoord, if_pos h1]
  have hc : chartCoord (tc x) (tc x) = tc x := by rw [chartCoord, if_pos h1']
  rw [hz]
  rintro ⟨i, hi, -⟩
  fin_cases i
  · have : chartCoord (sc x) (sc x) = 0 := hi
    linarith
  · have : chartCoord (tc x) (tc x) = 0 := hi
    linarith

/-- On the black boundary `{t = 0} ∪ {t = 1}` of the square, the side of a point: `true` on the
lower edge `{t = 0}`, `false` on the upper edge `{t = 1}`. -/
def blackSide (p : janichStructure.face 0) : Bool := decide ((tc p.1 : ℝ) < 1 / 2)

/-- A point of the black boundary of the square has `t = 0` or `t = 1`. -/
theorem tc_eq_zero_or_one (p : janichStructure.face 0) : tc p.1 = 0 ∨ tc p.1 = 1 := p.2

/-- The side map of the black boundary (`true` below, `false` above) is continuous. -/
theorem continuous_blackSide : Continuous blackSide := by
  have hs : Continuous fun p : janichStructure.face 0 => (tc p.1 : ℝ) :=
    continuous_tc.comp continuous_subtype_val
  rw [continuous_discrete_rng]
  intro v
  have h1 : blackSide ⁻¹' {true} = {p | (tc p.1 : ℝ) < 1 / 2} := by
    ext p
    simp [blackSide]
  have h2 : blackSide ⁻¹' {false} = {p | 1 / 2 < (tc p.1 : ℝ)} := by
    ext p
    simp only [blackSide, mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt,
      mem_ofPred_eq]
    rcases tc_eq_zero_or_one p with h | h <;> rw [h] <;> norm_num
  cases v
  · rw [h2]
    exact isOpen_lt continuous_const hs
  · rw [h1]
    exact isOpen_lt hs continuous_const

/-- A point of the black boundary of the square is on the lower side exactly when it lies on
the lower edge. -/
theorem blackSide_eq_true_iff (p : janichStructure.face 0) : blackSide p = true ↔ tc p.1 = 0 := by
  have h10 : (1 : unitInterval) ≠ 0 := fun e => by
    have := congrArg Subtype.val e
    norm_num at this
  rcases tc_eq_zero_or_one p with h | h
  · simp [blackSide, h]
  · simp [blackSide, h, h10]
    norm_num

/-- A point of the black boundary of the square is on the upper side exactly when it lies on
the upper edge. -/
theorem blackSide_eq_false_iff (p : janichStructure.face 0) :
    blackSide p = false ↔ tc p.1 = 1 := by
  have h10 : (1 : unitInterval) ≠ 0 := fun e => by
    have := congrArg Subtype.val e
    norm_num at this
  rw [← Bool.not_eq_true, blackSide_eq_true_iff]
  rcases tc_eq_zero_or_one p with h | h
  · simp [h, h10.symm]
  · simp [h, h10]

/-- The lower edge and the upper edge of the square are the connected components of its black
boundary: each is the component of any of its points. -/
theorem tEdge_eq_image_connectedComponent {c : unitInterval} (hc : c = 0 ∨ c = 1)
    (x : janichStructure.face 0) (hx : tc x.1 = c) :
    tEdge c = Subtype.val '' connectedComponent x := by
  have hmem : ∀ s : unitInterval, pt s c ∈ janichStructure.face 0 := fun s => by
    rcases hc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  let g : unitInterval → janichStructure.face 0 := fun s => ⟨pt s c, hmem s⟩
  have hg : Continuous g := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
  have hpre : IsPreconnected (range g) := isPreconnected_range hg
  have hxg : g (sc x.1) = x := Subtype.ext (ext_coord rfl (by rw [hx]; rfl))
  ext y
  constructor
  · intro hy
    have hy' : pt (sc y) c = y := ext_coord rfl (congrArg Subtype.val (hy : tc y = c).symm)
    exact ⟨g (sc y), hpre.subset_connectedComponent ⟨sc x.1, hxg⟩ (mem_range_self _), hy'⟩
  · rintro ⟨z, hz, rfl⟩
    have hconst : blackSide z = blackSide x :=
      ((isPreconnected_connectedComponent (x := x)).image blackSide
        continuous_blackSide.continuousOn).subsingleton ⟨z, hz, rfl⟩
          ⟨x, mem_connectedComponent, rfl⟩
    have h10 : (1 : unitInterval) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      norm_num at this
    have hiff : tc z.1 = 0 ↔ tc x.1 = 0 := by
      rw [← blackSide_eq_true_iff z, ← blackSide_eq_true_iff x, hconst]
    show tc z.1 = c
    rw [← hx]
    rcases tc_eq_zero_or_one z with h | h
    · rw [h, hiff.1 h]
    · rcases tc_eq_zero_or_one x with h' | h'
      · exact absurd (h.symm.trans (hiff.2 h')) h10
      · rw [h, h']

/-- The two affine maps `r ↦ r` and `r ↦ 1 - r` send `[0, 1]` into itself. -/
theorem horizontal_mem {m n : ℝ} (hm : m = 1 ∧ n = 0 ∨ m = -1 ∧ n = 1) :
    ∀ r ∈ Icc (0 : ℝ) 1, m * r + n ∈ Icc (0 : ℝ) 1 := by
  rintro r ⟨h0, h1⟩
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith

/-- A constant map with value in `[0, 1]` sends `[0, 1]` into itself. -/
theorem const_mem (c : unitInterval) : ∀ r ∈ Icc (0 : ℝ) 1, (0 : ℝ) * r + c ∈ Icc (0 : ℝ) 1 :=
  fun r _ => by
    rw [zero_mul, zero_add]
    exact c.2

/-- The first coordinate of a path along a horizontal edge. -/
theorem sc_linePath_horizontal {m n : ℝ} (hm : m = 1 ∧ n = 0 ∨ m = -1 ∧ n = 1)
    (c : unitInterval) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u : unitInterval}
    (hu : m * t + n = u) : sc (linePath m n 0 c t) = u :=
  Subtype.ext ((sc_linePath 0 c (horizontal_mem hm t ht)).trans hu)

/-- The second coordinate of a path along a horizontal edge. -/
theorem tc_linePath_horizontal (m n : ℝ) (c : unitInterval) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tc (linePath m n 0 c t) = c :=
  Subtype.ext ((tc_linePath m n (const_mem c t ht)).trans (by ring))

/-- Strictly between its end points a path along a horizontal edge passes no corner. -/
theorem sc_linePath_horizontal_mem_Ioo {m n : ℝ} (hm : m = 1 ∧ n = 0 ∨ m = -1 ∧ n = 1)
    (c : unitInterval) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (sc (linePath m n 0 c t) : ℝ) ∧ (sc (linePath m n 0 c t) : ℝ) < 1 := by
  rw [sc_linePath 0 c (horizontal_mem hm t (Ioo_subset_Icc_self ht))]
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith [ht.1, ht.2]

/-- A path along a horizontal edge, forwards or backwards, runs through the whole edge. -/
theorem image_linePath_horizontal {m n : ℝ} (hm : m = 1 ∧ n = 0 ∨ m = -1 ∧ n = 1)
    (c : unitInterval) : linePath m n 0 c '' Icc 0 1 = tEdge c := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact tc_linePath_horizontal m n c hr
  · intro hx
    have hs := (sc x).2
    refine ⟨m * (sc x : ℝ) + n, horizontal_mem hm _ hs, ext_coord ?_ ?_⟩
    · rw [sc_linePath 0 c (horizontal_mem hm _ (horizontal_mem hm _ hs))]
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    · rw [tc_linePath_horizontal m n c (horizontal_mem hm _ hs), show tc x = c from hx]

/-- The first coordinate, read through the same affine map, undoes a path along a horizontal
edge. -/
theorem linePath_horizontal_inverse {m n : ℝ} (hm : m = 1 ∧ n = 0 ∨ m = -1 ∧ n = 1)
    (c : unitInterval) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    m * (sc (linePath m n 0 c t) : ℝ) + n = t := by
  rw [sc_linePath 0 c (horizontal_mem hm t ht)]
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

/-- An affine function of the first coordinate of the square is smooth. -/
theorem contMDiff_affine_sc (m n : ℝ) :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞
      fun x : Sq => m * (sc x : ℝ) + n :=
  ((contDiff_const.mul contDiff_id).add contDiff_const :
    ContDiff ℝ ∞ fun s : ℝ => m * s + n).contMDiff.comp OpenClosedStrip.contMDiff_sc

/-- The velocity of a path along a horizontal edge, strictly between its end points, is
`(m, 0)` in the chart at the point that it passes. -/
theorem mfderivWithin_linePath_horizontal {m n : ℝ} (hm : m = 1 ∧ n = 0 ∨ m = -1 ∧ n = 1)
    (c : unitInterval) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) (linePath m n 0 c)
        (Icc 0 1) t (1 : ℝ) = (WithLp.toLp 2 ![m, 0] : EuclideanSpace ℝ (Fin 2)) := by
  rw [mfderivWithin_linePath (horizontal_mem hm) (const_mem c) (Ioo_subset_Icc_self ht)]
  have h1 := (sc_linePath_horizontal_mem_Ioo hm c ht).2
  simp [chartSign, h1]
  rfl

/-- At a point of a horizontal edge that a path along the edge passes strictly between its
end points, a basis is positive exactly when its determinant has the sign of the chart in
the second coordinate. -/
theorem orientation_linePath_horizontal_iff {m n : ℝ} (hm : m = 1 ∧ n = 0 ∨ m = -1 ∧ n = 1)
    (c : unitInterval) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (e : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    e.orientation = orientation.toFun (linePath m n 0 c t) ↔
      0 < ((chartSign c : ℝˣ) : ℝ) * (e 0 0 * e 1 1 - e 1 0 * e 0 1) := by
  have h1 := (sc_linePath_horizontal_mem_Ioo hm c ht).2
  rw [orientation_eq_iff, tc_linePath_horizontal m n c (Ioo_subset_Icc_self ht)]
  simp [chartSign, h1]

/-- An outward vector followed by the velocity of a path along a horizontal edge is a positive
basis exactly when the path runs forwards along the lower edge or backwards along the upper
edge. -/
theorem orientation_outward_velocity_iff {m n : ℝ} (hm : m = 1 ∧ n = 0 ∨ m = -1 ∧ n = 1)
    {c : unitInterval} (hc : c = 0 ∨ c = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (e : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hout : EuclideanQuadrant.IsOutward (extChartAt (modelWithCornersEuclideanQuadrant 2)
      (linePath m n 0 c t) (linePath m n 0 c t)) (e 0))
    (hvel : e 1 = mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2)
      (linePath m n 0 c) (Icc 0 1) t (1 : ℝ)) :
    e.orientation = orientation.toFun (linePath m n 0 c t) ↔
      0 < ((chartSign c : ℝˣ) : ℝ) * m := by
  have hx := sc_linePath_horizontal_mem_Ioo hm c ht
  have he : e 0 1 < 0 := (isOutward_iff_of_tc _ hx.1 hx.2
    (by rw [tc_linePath_horizontal m n c (Ioo_subset_Icc_self ht)]; exact hc) _).1 hout
  rw [orientation_linePath_horizontal_iff hm c ht, hvel,
    mfderivWithin_linePath_horizontal hm c ht]
  have hσ : ((chartSign c : ℝˣ) : ℝ) = 1 ∨ ((chartSign c : ℝˣ) : ℝ) = -1 := by
    unfold chartSign
    split_ifs <;> simp
  have hm' : m = 1 ∨ m = -1 := hm.imp And.left And.left
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub]
  rcases hσ with h | h <;> rcases hm' with rfl | rfl <;> rw [h] <;> constructor <;> intro _ <;>
    linarith

/-- An outward vector followed by the velocity of a path that runs backwards along the lower
edge or forwards along the upper edge is a negative basis. -/
theorem orientation_eq_neg_of_outward_velocity {m n : ℝ}
    (hm : m = 1 ∧ n = 0 ∨ m = -1 ∧ n = 1) {c : unitInterval} (hc : c = 0 ∨ c = 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (e : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hout : EuclideanQuadrant.IsOutward (extChartAt (modelWithCornersEuclideanQuadrant 2)
      (linePath m n 0 c t) (linePath m n 0 c t)) (e 0))
    (hvel : e 1 = mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2)
      (linePath m n 0 c) (Icc 0 1) t (1 : ℝ))
    (hneg : ((chartSign c : ℝˣ) : ℝ) * m < 0) :
    e.orientation = -orientation.toFun (linePath m n 0 c t) :=
  (Orientation.ne_iff_eq_neg _ _ (Module.finrank_eq_card_basis e).symm).1 fun h =>
    absurd ((orientation_outward_velocity_iff hm hc ht e hout hvel).1 h) (not_lt.2 hneg.le)

/-- The velocity of a path along a horizontal edge followed by an outward vector is a positive
basis exactly when the path runs backwards along the lower edge or forwards along the upper
edge. -/
theorem orientation_velocity_outward_iff {m n : ℝ} (hm : m = 1 ∧ n = 0 ∨ m = -1 ∧ n = 1)
    {c : unitInterval} (hc : c = 0 ∨ c = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (e : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hvel : e 0 = mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2)
      (linePath m n 0 c) (Icc 0 1) t (1 : ℝ))
    (hout : EuclideanQuadrant.IsOutward (extChartAt (modelWithCornersEuclideanQuadrant 2)
      (linePath m n 0 c t) (linePath m n 0 c t)) (e 1)) :
    e.orientation = orientation.toFun (linePath m n 0 c t) ↔
      ((chartSign c : ℝˣ) : ℝ) * m < 0 := by
  have hx := sc_linePath_horizontal_mem_Ioo hm c ht
  have he : e 1 1 < 0 := (isOutward_iff_of_tc _ hx.1 hx.2
    (by rw [tc_linePath_horizontal m n c (Ioo_subset_Icc_self ht)]; exact hc) _).1 hout
  rw [orientation_linePath_horizontal_iff hm c ht, hvel,
    mfderivWithin_linePath_horizontal hm c ht]
  have hσ : ((chartSign c : ℝˣ) : ℝ) = 1 ∨ ((chartSign c : ℝˣ) : ℝ) = -1 := by
    unfold chartSign
    split_ifs <;> simp
  have hm' : m = 1 ∨ m = -1 := hm.imp And.left And.left
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
  rcases hσ with h | h <;> rcases hm' with rfl | rfl <;> rw [h] <;> constructor <;> intro _ <;>
    linarith

end ColouredUnitSquare
