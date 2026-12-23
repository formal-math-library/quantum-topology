/-
The column round the coupon of a filling with a row.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapColumn
import Canon.DGGPR.StateSpace.Proofs.Model.RowFigure
import Canon.DGGPR.StateSpace.Proofs.Twists.ColumnPlaces

/-!
# The column round the coupon of a filling with a row

Below the ordinate `-1246/1000` a filling with a row is the coupon and straight ribbons over the
points of the row and over the feet of the loops.  So a column that takes the places of a row with
these ends to these abscissae shows the expression of the coupon followed by straight ribbons, and
the rest of the graph is outside it.

## Main definitions

* `FieldTheoryResults.DGGPR.fillingLegs`: the abscissae of the ends on the coupon.
* `FieldTheoryResults.DGGPR.columnRest`: the ribbons outside a column.

## Main results

* `FieldTheoryResults.DGGPR.rowFigure_eq_column`: the graph is the rest and what the column shows.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function DGGPR
open DGGPR.StateSpace DGGPR.Spanning
open Canon.HandlebodyProfile (edge factor)
open DefectTQFT.HandlebodyModel (layer layer_pos loopColours cubeToSpace cubeToSpace_xinv
  contDiff_cubeToSpace hasFDerivAt_cubeToSpace footAbscissa footLabel loop_low
  continuous_loopOrdinate)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} {s : Shrink}

/-- Below the bend and near the middle plane the bent cube is flat, stretched along the abscissa. -/
theorem rowMap_eventuallyEq {p : ℝ × ℝ × ℝ} (hy : p.2.1 = 1 / 2) (ht : p.2.2 < 9 / 10) :
    rowMap g s =ᶠ[𝓝 p] fun q => (s.extend (cubeToSpace g q).1, (cubeToSpace g q).2) := by
  have hc : Continuous fun q : ℝ × ℝ × ℝ => -(layer * (q.2.1 - 1 / 2)) := by fun_prop
  have hlt : -(layer * (p.2.1 - 1 / 2)) < bendHeight g / 20 := by
    rw [hy]
    linarith [bendHeight_pos g]
  filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.2)
    continuous_const).mem_nhds ht,
    (isOpen_lt hc continuous_const).mem_nhds hlt] with q hq hq'
  change q.2.2 < 9 / 10 at hq
  have hA : deriv Handlebody.bendAlong q.2.2 = 6 := by
    rw [Handlebody.deriv_bendAlong, Handlebody.deriv_bendShare_eq_zero (Or.inl hq),
      Handlebody.bendShare_of_le hq.le]
    ring
  have hB : deriv (Handlebody.bendUp (bendHeight g)) q.2.2 = 0 := by
    rw [Handlebody.deriv_bendUp, Handlebody.deriv_bendShare_eq_zero (Or.inl hq),
      Handlebody.bendShare_of_le hq.le]
    ring
  have e : rowOffset q * 6 = -(layer * (q.2.1 - 1 / 2)) := by rw [rowOffset]; ring
  simp only [rowMap, bentMap, Handlebody.bendMap, hA, hB, mul_zero, sub_zero,
    Handlebody.bendUp_of_le _ hq.le, Handlebody.bendAlong_of_le hq.le, zero_add, e,
    raiseBy_of_le g hq'.le, cubeToSpace]
  ring_nf

/-- Away from the window of the shrinking it is the flat cube. -/
theorem rowMap_eventuallyEq_flat {p : ℝ × ℝ × ℝ} (hy : p.2.1 = 1 / 2) (ht : p.2.2 < 9 / 10)
    (hx : 11 / 10 < |(cubeToSpace g p).1|) : rowMap g s =ᶠ[𝓝 p] cubeToSpace g := by
  filter_upwards [rowMap_eventuallyEq (g := g) (s := s) hy ht,
    (isOpen_lt continuous_const (contDiff_cubeToSpace g).continuous.fst.abs).mem_nhds hx]
    with q h1 h2
  rw [h1, s.extend_of_le_abs (le_of_lt h2)]

/-- On the ribbon to a point of the row below the bend. -/
theorem rowMap_rowStrand (n : ℕ) (i : Fin n) {t : ℝ} (ht : 1 / 6 + 5 / 6 * t < 9 / 10) :
    rowMap g s (Handlebody.rowStrand g n i t) = ((rowSpot s n i).1, -2 + 5 * t, 0) ∧
      fderiv ℝ (rowMap g s) (Handlebody.rowStrand g n i t) (0, 0, 5 / 6) = (0, 5, 0) ∧
      fderiv ℝ (rowMap g s) (Handlebody.rowStrand g n i t) (0, -1, 0) = (0, 0, layer) := by
  set p := Handlebody.rowStrand g n i t
  have hx : (cubeToSpace g p).1 = Handlebody.rowPlace n i := by
    simp only [p, Handlebody.rowStrand, cubeToSpace_xinv]
  have hev := rowMap_eventuallyEq (g := g) (s := s) (p := p) rfl ht
  have he := (s.contDiff_extend.differentiable (by simp) (cubeToSpace g p).1).hasDerivAt
  have h1 := (hasFDerivAt_fst.comp p (hasFDerivAt_cubeToSpace g p))
  have h2 := (hasFDerivAt_snd.comp p (hasFDerivAt_cubeToSpace g p))
  have hd := ((he.comp_hasFDerivAt p h1).prodMk h2).congr_of_eventuallyEq hev
  refine ⟨?_, ?_, ?_⟩
  · rw [hev.eq_of_nhds, hx, s.extend_of_abs_le (abs_rowPlace_lt n i).le]
    simp [p, Handlebody.rowStrand, cubeToSpace, rowSpot]
    ring
  all_goals
    rw [hd.fderiv]
    simp
  norm_num

variable {C : Type u}

variable (g s) in
/-- The abscissae of the ends on the coupon of a filling, with the ends. -/
def fillingLegs (row : List (C × Bool)) (X : Fin (g + 1) → C) : List (ℝ × C × Bool) :=
  (List.ofFn fun i : Fin row.length => ((rowSpot s row.length i).1, row.get i)) ++
    (List.range (2 * (g + 1))).map fun n => (footAbscissa n, footLabel X n)

theorem abs_rowSpot_le (n : ℕ) (i : Fin n) : |(rowSpot s n i).1| ≤ 9 / 10 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_rowPlace_lt n i)
  obtain ⟨h3, h4⟩ := abs_le.1 s.abs_shift_le
  have := s.scale_pos
  exact abs_le.2 ⟨by simp only [rowSpot]; nlinarith, by simp only [rowSpot]; nlinarith⟩

theorem fillingLegs_mem {row : List (C × Bool)} {X : Fin (g + 1) → C} {a : ℝ × C × Bool}
    (ha : a ∈ fillingLegs g s row X) : a.1 ∈ Ioo (-(6 / 5) : ℝ) (3 * g + 447 / 100) := by
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_rowSpot_le (s := s) row.length i)
    exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) g]⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := DefectTQFT.HandlebodyModel.footAbscissa_mem (g := g) (List.mem_range.1 hn)
    exact ⟨by linarith, h2⟩

/-- Two squares through one map with increasing coordinates of the same ends are one coupon. -/
theorem isSameCoupon_of_increasing {Z : Type*} (P : ℝ → ℝ → Z) {a b a' b' : ℝ → ℝ}
    (ha : StrictMono a) (ha' : StrictMono a') (hb : StrictMono b) (hb' : StrictMono b')
    (hac : Continuous a) (hac' : Continuous a') (hbc : Continuous b) (hbc' : Continuous b')
    (e : a 0 = a' 0 ∧ a 1 = a' 1 ∧ b 0 = b' 0 ∧ b 1 = b' 1) :
    IsSameCoupon (fun q : unitSquare => P (a (q : ℝ × ℝ).1) (b (q : ℝ × ℝ).2))
      (fun q : unitSquare => P (a' (q : ℝ × ℝ).1) (b' (q : ℝ × ℝ).2)) := by
  obtain ⟨a0, a1, b0, b1⟩ := e
  have solve : ∀ {f f' : ℝ → ℝ}, StrictMono f → StrictMono f' → Continuous f → Continuous f' →
      f 0 = f' 0 → f 1 = f' 1 → ∃ r : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1, Continuous r ∧
        Function.Bijective r ∧ StrictMono r ∧ ∀ x : Icc (0 : ℝ) 1, f (r x) = f' x := by
    intro f f' hf hf' hfc hfc' h0 h1
    have hex : ∀ x : Icc (0 : ℝ) 1, ∃ y : Icc (0 : ℝ) 1, f y = f' x := fun x => by
      obtain ⟨y, hy, e⟩ := intermediate_value_Icc zero_le_one hfc.continuousOn
        (show f' x ∈ Icc (f 0) (f 1) by
          rw [h0, h1]; exact ⟨hf'.monotone x.2.1, hf'.monotone x.2.2⟩)
      exact ⟨⟨y, hy⟩, e⟩
    choose r hr using hex
    have hmono : StrictMono r := fun x y h =>
      Subtype.coe_lt_coe.1 (hf.lt_iff_lt.1 (by rw [hr, hr]; exact hf' h))
    have hsurj : Function.Surjective r := fun y => by
      obtain ⟨x, hx, e⟩ := intermediate_value_Icc zero_le_one hfc'.continuousOn
        (show f y ∈ Icc (f' 0) (f' 1) by
          rw [← h0, ← h1]; exact ⟨hf.monotone y.2.1, hf.monotone y.2.2⟩)
      exact ⟨⟨x, hx⟩, Subtype.ext (hf.injective ((hr _).trans e))⟩
    exact ⟨r, (StrictMono.orderIsoOfSurjective r hmono hsurj).continuous, ⟨hmono.injective, hsurj⟩,
      hmono, hr⟩
  obtain ⟨r₁, c₁, i₁, m₁, e₁⟩ := solve ha ha' hac hac' a0 a1
  obtain ⟨r₂, c₂, i₂, m₂, e₂⟩ := solve hb hb' hbc hbc' b0 b1
  have r0 : r₂ ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩ :=
    Subtype.ext (hb.injective ((e₂ _).trans b0.symm))
  have r1 : r₂ ⟨1, zero_le_one, le_rfl⟩ = ⟨1, zero_le_one, le_rfl⟩ :=
    Subtype.ext (hb.injective ((e₂ _).trans b1.symm))
  let ρ : unitSquare → unitSquare := fun q =>
    ⟨((r₁ ⟨_, q.2.1⟩ : ℝ), (r₂ ⟨_, q.2.2⟩ : ℝ)), (r₁ _).2, (r₂ _).2⟩
  have hbij : Function.Bijective ρ := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (congrArg Subtype.val (i₁.1 (Subtype.ext h1)))
        (congrArg Subtype.val (i₂.1 (Subtype.ext h2))))
    · obtain ⟨x, hx⟩ := i₁.2 ⟨_, q.2.1⟩
      obtain ⟨y, hy⟩ := i₂.2 ⟨_, q.2.2⟩
      exact ⟨⟨(x, y), x.2, y.2⟩, Subtype.ext (Prod.ext (congrArg Subtype.val hx)
        (congrArg Subtype.val hy))⟩
  have : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hρ : Continuous ρ := by fun_prop
  refine ⟨hρ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρ hbij), fun q => ?_,
    fun q => ⟨?_, ?_⟩, fun p q _ _ h => m₁.monotone h⟩
  · show P (a' _) (b' _) = P (a (r₁ ⟨_, q.2.1⟩ : ℝ)) (b (r₂ ⟨_, q.2.2⟩ : ℝ))
    rw [e₁ ⟨_, q.2.1⟩, e₂ ⟨_, q.2.2⟩]
  · show (r₂ ⟨_, q.2.2⟩ : ℝ) = 0 ↔ _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact congrArg Subtype.val (i₂.1 ((Subtype.ext h).trans r0.symm))
    · exact congrArg Subtype.val ((congrArg r₂ (Subtype.ext h)).trans r0)
  · show (r₂ ⟨_, q.2.2⟩ : ℝ) = 1 ↔ _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact congrArg Subtype.val (i₂.1 ((Subtype.ext h).trans r1.symm))
    · exact congrArg Subtype.val ((congrArg r₂ (Subtype.ext h)).trans r1)

/-! ### The column in the handlebody -/

variable {A h : ℝ → ℝ}

theorem IsColumn.strictMono_abscissa (hc : IsColumn g A h) : StrictMono A :=
  strictMono_of_deriv_pos hc.deriv_abscissa_pos

theorem IsColumn.strictMono_level (hc : IsColumn g A h) : StrictMono h :=
  strictMono_of_deriv_pos hc.deriv_level_pos

/-- The column lies inside the handlebody. -/
theorem IsColumn.mapsTo_openSolid (hc : IsColumn g A h) :
    MapsTo (couponColumn A h) column (Handlebody.openSolid g) := fun p hp => by
  obtain ⟨⟨ha, hb⟩, hd⟩ := hp
  obtain ⟨hs, hs'⟩ := shearPlace_mem hb
  obtain ⟨x0, -, -, x1⟩ := hc.abscissa_values
  obtain ⟨y0, -, -, -, -, y1⟩ := hc.level_values
  have hx := hc.strictMono_abscissa.monotone hs
  have hx' := hc.strictMono_abscissa.monotone hs'
  have hy := hc.strictMono_level.monotone hd.1
  have hy' := hc.strictMono_level.monotone hd.2
  rw [x0] at hx
  rw [x1] at hx'
  rw [y0] at hy
  rw [y1] at hy'
  have hg := Nat.cast_nonneg (α := ℝ) g
  refine mem_openSolid_of_flat g (fun k => ?_) ?_
  · have hy2 : (1246 / 1000 : ℝ) ^ 2 ≤ h p.2.2 ^ 2 ∧ h p.2.2 ^ 2 ≤ (2109 / 1000 : ℝ) ^ 2 :=
      ⟨by nlinarith, by nlinarith⟩
    cases k with
    | none =>
      simp [factor, couponColumn, Skein.ofCoords3_apply]
      have h2 : A (shearPlace p) ^ 2 ≤ (3 * (g : ℝ) + 4471 / 1000) ^ 2 :=
        sq_le_sq' (by linarith) hx'
      nlinarith
    | some i =>
      simp [factor, couponColumn, Skein.ofCoords3_apply]
      nlinarith [sq_nonneg (A (shearPlace p) - 3 * (((i : ℕ) : ℝ) + 1))]
  · have hl : layer = √edge / 2 := rfl
    have hE := Real.sqrt_pos.2 Canon.HandlebodyProfile.edge_pos
    have h1 : |4 / 5 * layer * (p.1 - 1 / 2)| ≤ √edge / 5 := by
      rw [abs_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4 / 5) layer_pos), hl]
      have : |p.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
      nlinarith [abs_nonneg (p.1 - 1 / 2)]
    refine lt_of_le_of_lt h1 ?_
    rw [collarHeightAt, Canon.DoubleModel.collarLevel_zero,
      Real.lt_sqrt (by positivity), div_pow, Real.sq_sqrt Canon.HandlebodyProfile.edge_pos.le]
    linarith [DefectTQFT.HandlebodyModel.middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos]

/-- The middle plane over the coupon, in the column. -/
theorem IsColumn.mem_image_slab (hc : IsColumn g A h) {x o : ℝ}
    (hx : x ∈ Icc (-(6 / 5) : ℝ) (3 * g + 447 / 100))
    (ho : o ∈ Ioo (-(2109 / 1000) : ℝ) (-(1246 / 1000))) :
    ((x, o, 0) : ℝ × ℝ × ℝ) ∈ couponColumn A h '' columnSlab := by
  obtain ⟨-, x0, x1, -⟩ := hc.abscissa_values
  obtain ⟨y0, -, -, -, -, y1⟩ := hc.level_values
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 2 by norm_num)
    hc.contDiff_level.continuous.continuousOn (show o ∈ Ioo (h (-1)) (h 2) by rwa [y0, y1])
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hc.contDiff_abscissa.continuous.continuousOn (show x ∈ Icc (A 0) (A 1) by rwa [x0, x1])
  have hd := shear_denom_pos t
  obtain ⟨hw0, hw1⟩ := legBend_mem t
  refine ⟨(1 / 2, legBend t / 4 + (1 - legBend t / 2) * u, t),
    ⟨⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩, ht⟩, ?_⟩
  · nlinarith [hu.1]
  · nlinarith [hu.2]
  · have e : shearPlace (1 / 2, legBend t / 4 + (1 - legBend t / 2) * u, t) = u := by
      rw [shearPlace, div_eq_iff hd.ne']
      ring
    show ((A (shearPlace _), h t, 4 / 5 * layer * (1 / 2 - 1 / 2)) : ℝ × ℝ × ℝ) = _
    rw [e]
    simp

/-! ### The graph -/

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {row : List (C × Bool)} {X : Fin (g + 1) → C} {φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)}

/-- A loop in space. -/
theorem rowMap_loopStrand (i : Fin (g + 1)) (t : ℝ) :
    rowMap g s =ᶠ[𝓝 (Handlebody.loopStrand g i t)] cubeToSpace g := by
  refine rowMap_eventuallyEq_flat rfl ?_ ?_
  · simp only [Handlebody.loopStrand, Handlebody.loopHeight]
    linarith [Real.sin_le_one (Real.pi * t)]
  · rw [Handlebody.loopStrand, cubeToSpace_xinv]
    refine lt_abs.2 (Or.inl ?_)
    linarith [(Handlebody.loopPlace_mem g i t).1, Nat.cast_nonneg (α := ℝ) (i : ℕ)]

/-- The ribbons in the cube of a filling with a row. -/
theorem mem_rowCubeFigure {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (rowCubeFigure g row X φ).1 ↔
      (∃ i : Fin row.length, ∃ t ∈ Ico (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (Handlebody.rowStrand g row.length i t,
          (a * outward (row.get i).2) • ((0, 0, 5 / 6) : ℝ × ℝ × ℝ),
          b • ((0, -1, 0) : ℝ × ℝ × ℝ) + c • ((0, 0, 5 / 6) : ℝ × ℝ × ℝ), (row.get i).1)) ∨
      ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (Handlebody.loopStrand g i t, (-a) • deriv (Handlebody.loopStrand g i) t,
          b • ((0, -1, 0) : ℝ × ℝ × ℝ) + c • deriv (Handlebody.loopStrand g i) t, X i) := by
  constructor
  · rintro ⟨⟨r, t, ht, a, ha, b, hb, c, rfl⟩, hmem⟩
    induction r using Fin.addCases with
    | left i =>
      refine Or.inl ⟨i, t, ⟨ht.1, ?_⟩, a, ha, b, hb, c, ?_⟩
      · have h1 := hmem.2.2
        simp only [Handlebody.handleDiagram, Handlebody.handleStrand, Fin.addCases_left,
          Handlebody.rowStrand] at h1
        linarith
      · simp only [Handlebody.handleDiagram, Handlebody.handleStrand, Handlebody.handleColouring,
          Handlebody.handleColour, Handlebody.handleGraph, Fin.addCases_left,
          (Handlebody.hasDerivAt_rowStrand g row.length i t).deriv]
    | right i =>
      refine Or.inr ⟨i, t, ht, a, ha, b, hb, c, ?_⟩
      simp only [Handlebody.handleDiagram, Handlebody.handleStrand, Handlebody.handleColouring,
        Handlebody.handleColour, Handlebody.handleGraph, Fin.addCases_right, loopColours, outward,
        Bool.false_eq_true, if_false, mul_neg, mul_one]
  · rintro (⟨i, t, ht, a, ha, b, hb, c, rfl⟩ | ⟨i, t, ht, a, ha, b, hb, c, rfl⟩)
    · refine ⟨⟨Fin.castAdd _ i, t, Ico_subset_Icc_self ht, a, ha, b, hb, c, ?_⟩, ?_⟩
      · simp only [Handlebody.handleDiagram, Handlebody.handleStrand, Handlebody.handleColouring,
          Handlebody.handleColour, Handlebody.handleGraph, Fin.addCases_left,
          (Handlebody.hasDerivAt_rowStrand g row.length i t).deriv]
      · exact ⟨⟨Handlebody.rowPlace_mem_cube g _ i, by simp only [Handlebody.rowStrand]; norm_num,
          by simp only [Handlebody.rowStrand]; norm_num⟩,
          by simp only [Handlebody.rowStrand]; linarith [ht.1],
          by simp only [Handlebody.rowStrand]; linarith [ht.2]⟩
    · refine ⟨⟨Fin.natAdd _ i, t, ht, a, ha, b, hb, c, ?_⟩, ?_⟩
      · simp only [Handlebody.handleDiagram, Handlebody.handleStrand, Handlebody.handleColouring,
          Handlebody.handleColour, Handlebody.handleGraph, Fin.addCases_right, loopColours,
          outward, Bool.false_eq_true, if_false, mul_neg, mul_one]
      · obtain ⟨h0, h1⟩ := Handlebody.sin_pi_mul_mem ht
        exact ⟨⟨Handlebody.loopPlace_mem_cube g i t, by simp only [Handlebody.loopStrand]; norm_num,
          by simp only [Handlebody.loopStrand]; norm_num⟩,
          by simp only [Handlebody.loopStrand, Handlebody.loopHeight]; linarith,
          by simp only [Handlebody.loopStrand, Handlebody.loopHeight]; linarith⟩

/-- **Below `-1246/1000` the graph is straight.** -/
theorem mem_rowFigure_low {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    (z ∈ ((rowCubeFigure g row X φ).map (rowMap g s)).1 ∧ z.1.2.1 < -(1246 / 1000)) ↔
      z ∈ straightPoints (fillingLegs g s row X) (Ico (-2) (-(1246 / 1000))) := by
  have hl := layer_pos
  constructor
  · rintro ⟨⟨z₀, hz₀, rfl⟩, hlow⟩
    dsimp only at hlow
    rcases mem_rowCubeFigure.1 hz₀ with ⟨i, t, ht, a, ha, b, hb, c, rfl⟩ |
      ⟨i, t, ht, a, ha, b, hb, c, rfl⟩
    · have ht' : 1 / 6 + 5 / 6 * t < 9 / 10 := by
        by_contra hge
        have hbend : 12 / 5 ≤ Handlebody.bendAlong (1 / 6 + 5 / 6 * t) := by
          have h0 : 0 ≤ Handlebody.bendShare (1 / 6 + 5 / 6 * t) :=
            Real.smoothTransition.nonneg _
          have h1 : Handlebody.bendShare (1 / 6 + 5 / 6 * t) ≤ 1 :=
            Real.smoothTransition.le_one _
          rw [Handlebody.bendAlong]
          nlinarith [not_lt.1 hge]
        simp [rowMap, bentMap, Handlebody.bendMap, rowOffset, Handlebody.rowStrand] at hlow
        linarith
      obtain ⟨e1, e2, e3⟩ := rowMap_rowStrand (g := g) (s := s) row.length i ht'
      rw [e1] at hlow
      refine ⟨((rowSpot s row.length i).1, row.get i), List.mem_append_left _
        (List.mem_ofFn.2 ⟨i, rfl⟩), -2 + 5 * t, ⟨by linarith [ht.1], hlow⟩, a * 5,
        by positivity, b * layer, mul_pos hb hl, c * 5, ?_⟩
      simp only [map_add, map_smul, e1, e2, e3]
      simp [mul_right_comm]
    · have e := rowMap_loopStrand (s := s) i t
      rw [e.eq_of_nhds] at hlow
      have hy : 6 * Handlebody.loopHeight t - 3 < -(1246 / 1000) := by
        simpa [Handlebody.loopStrand, cubeToSpace] using hlow
      obtain ⟨e', m, hm, hL, hd, hlab⟩ := loop_low (X := X) i ht (by linarith)
      have hn : 2 * (i : ℕ) + e'.toNat < 2 * (g + 1) := by
        have := i.2; have := Bool.toNat_le e'; omega
      have hdc : fderiv ℝ (cubeToSpace g) (Handlebody.loopStrand g i t)
          (deriv (Handlebody.loopStrand g i) t) = (0, -outward e' * m, 0) := by
        rw [← hd, fderiv_comp_deriv t ((contDiff_cubeToSpace g).differentiable (by simp) _)
          ((Handlebody.contDiff_loopStrand g i).differentiable (by simp) _)]
      have hfr : fderiv ℝ (cubeToSpace g) (Handlebody.loopStrand g i t) (0, -1, 0) =
          (0, 0, layer) := by
        rw [(hasFDerivAt_cubeToSpace g _).fderiv]; simp
      refine ⟨(footAbscissa (2 * i + e'.toNat), footLabel X (2 * i + e'.toNat)),
        List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 hn, rfl⟩),
        6 * Handlebody.loopHeight t - 3, ⟨?_, hy⟩, a * m, mul_pos ha hm, b * layer,
        mul_pos hb hl, -(c * outward e' * m), ?_⟩
      · rw [Handlebody.loopHeight]
        linarith [(Handlebody.sin_pi_mul_mem ht).1]
      · simp only [e.fderiv_eq, e.eq_of_nhds, map_add, map_smul, hfr, hdc, hL, hlab]
        simp [mul_assoc]
        exact Or.inl (mul_comm _ _)
  · rintro ⟨a, ha, o, ho, x, hx, y, hy, w, rfl⟩
    refine ⟨?_, ho.2⟩
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
      set t := (o + 2) / 5
      have ht : t ∈ Ico (0 : ℝ) 1 := ⟨by simp only [t]; linarith [ho.1],
        by simp only [t]; linarith [ho.2]⟩
      obtain ⟨e1, e2, e3⟩ := rowMap_rowStrand (g := g) (s := s) row.length i (t := t)
        (by simp only [t]; linarith [ho.2])
      refine ⟨_, mem_rowCubeFigure.2 (Or.inl ⟨i, t, ht, x / 5, by positivity, y / layer,
        div_pos hy hl, w / 5, rfl⟩), ?_⟩
      simp only [map_add, map_smul, e1, e2, e3]
      simp [t]
      exact ⟨by ring, by ring, div_mul_cancel₀ _ hl.ne'⟩
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
      have hn' := List.mem_range.1 hn
      obtain ⟨i, e, rfl⟩ : ∃ (i : Fin (g + 1)) (e : Bool), n = 2 * (i : ℕ) + e.toNat := by
        refine ⟨⟨n / 2, by omega⟩, decide (n % 2 = 1), ?_⟩
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega
      have hmid : -(1246 / 1000) < 6 * Handlebody.loopHeight (1 / 2) - 3 := by
        rw [Handlebody.loopHeight, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
          Real.sin_pi_div_two]
        norm_num
      have hend : ∀ u : ℝ, Real.sin (Real.pi * u) = 0 →
          6 * Handlebody.loopHeight u - 3 = -2 := fun u hu => by
        rw [Handlebody.loopHeight, hu]; norm_num
      obtain ⟨t, ht, hte, hbr⟩ : ∃ t ∈ Icc (0 : ℝ) 1, 6 * Handlebody.loopHeight t - 3 = o ∧
          if e then 1 / 2 < t else t < 1 / 2 := by
        cases e
        · obtain ⟨t, ht, e⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
            continuous_loopOrdinate.continuousOn
            (show o ∈ Icc _ _ from ⟨(hend 0 (by simp)).le.trans ho.1, by linarith [ho.2]⟩)
          exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, e,
            lt_of_le_of_ne ht.2 fun h' => by subst h'; linarith [ho.2]⟩
        · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' (show (1 / 2 : ℝ) ≤ 1 by norm_num)
            continuous_loopOrdinate.continuousOn
            (show o ∈ Icc _ _ from ⟨(hend 1 (by simp)).le.trans ho.1, by linarith [ho.2]⟩)
          exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, e,
            lt_of_le_of_ne ht.1 fun h' => by subst h'; linarith [ho.2]⟩
      obtain ⟨e', m, hm, hL, hd, hlab⟩ := loop_low (X := X) i ht (by linarith [ho.2])
      obtain rfl : e = e' := by
        have hx := congrArg Prod.fst hL
        rw [Handlebody.loopStrand, cubeToSpace_xinv] at hx
        cases e <;> cases e' <;>
          simp only [Bool.false_eq_true, if_false, if_true, Bool.toNat_false, Bool.toNat_true,
            add_zero, DefectTQFT.HandlebodyModel.footAbscissa_two_mul,
            DefectTQFT.HandlebodyModel.footAbscissa_two_mul_add_one, Handlebody.loopPlace,
            reduceCtorEq] at hbr hx ⊢
        · linarith [Handlebody.loopProfile_pos ht.1 hbr]
        · linarith [Handlebody.loopProfile_neg hbr ht.2]
      have ev := rowMap_loopStrand (s := s) i t
      have hdc : fderiv ℝ (cubeToSpace g) (Handlebody.loopStrand g i t)
          (deriv (Handlebody.loopStrand g i) t) = (0, -outward e * m, 0) := by
        rw [← hd, fderiv_comp_deriv t ((contDiff_cubeToSpace g).differentiable (by simp) _)
          ((Handlebody.contDiff_loopStrand g i).differentiable (by simp) _)]
      have hfr : fderiv ℝ (cubeToSpace g) (Handlebody.loopStrand g i t) (0, -1, 0) =
          (0, 0, layer) := by
        rw [(hasFDerivAt_cubeToSpace g _).fderiv]; simp
      refine ⟨_, mem_rowCubeFigure.2 (Or.inr ⟨i, t, ht, x / m, div_pos hx hm, y / layer,
        div_pos hy hl, -(w * outward e) / m, rfl⟩), ?_⟩
      simp only [ev.fderiv_eq, ev.eq_of_nhds, map_add, map_smul, hfr, hdc, hL, hlab, hte]
      have := RibbonGraphB.outward_mul_self e
      refine Prod.ext rfl (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
        (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl)) <;> simp <;>
        first
          | (field_simp; done)
          | (field_simp; linear_combination w * this)

variable (g s row X φ) in
/-- The ribbons of a filling outside a column. -/
def columnRest (A h : ℝ → ℝ) : Figure C :=
  ({z ∈ ((rowCubeFigure g row X φ).map (rowMap g s)).1 | z.1 ∉ couponColumn A h '' columnSlab}, ∅)

/-- **The graph is the rest and straight ribbons in the column.** -/
theorem fst_rowFigure_eq_column (hc : IsColumn g A h) :
    ((rowCubeFigure g row X φ).map (rowMap g s)).1 =
      (columnRest g s row X φ A h).1 ∪
        straightPoints (fillingLegs g s row X) (Ico (-2) (-(1246 / 1000))) := by
  refine Set.ext fun z => ⟨fun hz => ?_, ?_⟩
  · by_cases hin : z.1 ∈ couponColumn A h '' columnSlab
    swap
    · exact Or.inl ⟨hz, hin⟩
    refine Or.inr (mem_rowFigure_low.1 ⟨hz, ?_⟩)
    obtain ⟨p, hp, e⟩ := hin
    rw [← e]
    obtain ⟨-, -, -, -, -, y1⟩ := hc.level_values
    show h p.2.2 < _
    exact y1 ▸ hc.strictMono_level hp.2.2
  · rintro (hz | hz)
    · exact hz.1
    · exact (mem_rowFigure_low.2 hz).1

/-- **The graph of a filling is the rest and the coupon followed by straight ribbons**, shown in a
column that takes the places of a row to the abscissae of the ends. -/
theorem rowFigure_eq_column (hc : IsColumn g A h) (Y : FreeMonoidalCategory (C × Bool))
    (hY : RibbonDiagramB.ends Y = fillingRow g row X)
    (hA : (rowSpots Y).map (fun b => (A b.1, b.2)) = fillingLegs g s row X) :
    Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) ((rowCubeFigure g row X φ).map (rowMap g s)) =
      Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) (columnRest g s row X φ A h) ⊔
        Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
          ((columnFigure ((RibbonDiagramB.coupon FreeMonoidalCategory.unit Y
            (φ ≫ (rowObjIso Y hY).hom)).comp (RibbonDiagramB.id Y))).map (couponColumn A h)) := by
  obtain ⟨-, y1, y2, -, -, y5⟩ := hc.level_values
  obtain ⟨-, x0, x1, -⟩ := hc.abscissa_values
  refine Prod.ext ?_ ?_
  · show _ '' _ = _ '' _ ∪ _ '' _
    rw [map_couponColumn hc.contDiff_abscissa hc.contDiff_level hc.deriv_level_pos, hA, y2, y5,
      fst_rowFigure_eq_column hc, image_union]
  · set w₁ : unitSquare → ℝ × ℝ × ℝ := fun q => rowMap g s (Handlebody.handleSquare g q)
    set w₂ : unitSquare → ℝ × ℝ × ℝ := fun q =>
      couponColumn A h (squeeze false (RibbonDiagramB.square q))
    have hsame : IsSameCoupon w₁ w₂ := by
      have e1 : w₁ = fun q : unitSquare =>
          (fun a b => ((a, b, 0) : ℝ × ℝ × ℝ))
            (s.extend (-(6 / 5) + (q : ℝ × ℝ).1 * (3 * g + 567 / 100)))
            (-(21 / 10) + (q : ℝ × ℝ).2 / 10) := funext fun q => by
        have hq := q.2.2
        simp only [w₁]
        rw [rowMap_of_le g s (p := Handlebody.handleSquare g q) rfl
          (by simp only [Handlebody.handleSquare]; linarith [hq.2])]
        refine Prod.ext (congrArg s.extend ?_)
          (Prod.ext (by simp [Handlebody.handleSquare]; ring) rfl)
        simp only [Handlebody.handleSquare]
        rw [Handlebody.xinv]
        field_simp
        ring
      have e2 : w₂ = fun q : unitSquare => (fun a b => ((a, b, 0) : ℝ × ℝ × ℝ))
          (A (q : ℝ × ℝ).1) (h (1 / 6 + (q : ℝ × ℝ).2 / 6)) := funext fun q => by
        have hb : legBend ((level false + (1 / 3 + (q : ℝ × ℝ).2 / 3)) / 2) = 1 :=
          legBend_of_le (by simp [level]; linarith [q.2.2.2])
        simp only [w₂, couponColumn, shearPlace, squeeze, RibbonDiagramB.square, hb, Prod.mk.injEq]
        refine ⟨congrArg A (by ring), congrArg h (by simp [level]; ring), by ring⟩
      rw [e1, e2]
      have hW : (0 : ℝ) < 3 * g + 567 / 100 := by positivity
      refine isSameCoupon_of_increasing (fun a b => ((a, b, 0) : ℝ × ℝ × ℝ))
        (a := fun x => s.extend (-(6 / 5) + x * (3 * g + 567 / 100)))
        (b := fun x => -(21 / 10) + x / 10) (b' := fun x => h (1 / 6 + x / 6))
        (fun x y hxy => s.strictMono_extend (by nlinarith)) hc.strictMono_abscissa
        (fun x y hxy => by simp only; linarith)
        (fun x y hxy => hc.strictMono_level (by linarith))
        (s.contDiff_extend.continuous.comp (by fun_prop)) hc.contDiff_abscissa.continuous
        (by fun_prop) (hc.contDiff_level.continuous.comp (by fun_prop)) ⟨?_, ?_, ?_, ?_⟩
      · rw [zero_mul, add_zero, x0, s.extend_of_le_abs (by norm_num)]
      · rw [one_mul, x1, s.extend_of_le_abs
          (le_abs.2 (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) g])))]
        ring
      · norm_num [y1]
      · norm_num [y2]
    have hs := hsame.comp_left (Handlebody.ofSpace g)
    have hArr : Arrow.mk ((Handlebody.handleColouring g φ).coupon (0 : Fin 1)) =
        Arrow.mk ((RibbonDiagramB.rowIso FreeMonoidalCategory.unit).hom ≫
          (φ ≫ (rowObjIso Y hY).hom) ≫ (RibbonDiagramB.rowIso Y).inv) :=
      (Handlebody.arrow_handleColouring g φ _).trans (arrow_rowObjIso Y hY φ).symm
    ext w
    simp only [Prod.snd_sup, sup_eq_union, Set.mem_union, Figure.image, Figure.map, columnRest,
      columnFigure, RibbonDiagramB.figure, Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion, mem_image,
      mem_ofPred_eq, mem_empty_iff_false, false_and, exists_false, false_or, or_false,
      RibbonDiagramB.legFigure, mem_singleton_iff, rowCubeFigure, Boundary.cylinder,
      exists_exists_and_eq_and, exists_eq_left, Diagram.figure, Diagram.couponFigure, mem_range,
      exists_exists_eq_and]
    constructor
    · rintro ⟨⟨c, hclt⟩, hc1, hc2⟩
      obtain rfl : c = 0 := Nat.lt_one_iff.1 hclt
      exact ⟨_, rfl, hc1.trans hArr, hs.symm.trans hc2⟩
    · rintro ⟨_, rfl, hc1, hc2⟩
      exact ⟨(0 : Fin 1), hc1.trans hArr.symm, hs.trans hc2⟩

end FieldTheoryResults.DGGPR

end
