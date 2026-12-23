import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.ExchangeFaces
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CurveMap
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowLists
import Canon.Lemmas.CobordismLow.LineCoordinate

/-!
# The curves on the levels of the sheets of an exchange

On a level other than zero the sheets over lines right of the saddle are cut in curves without
compact piece.  The height is a real coordinate on them, in which their colour is a path.

## Main definitions

* `CobordismLow.Slices.heightColour`: a curve coloured by its first coordinate.
* `CobordismLow.Slices.levelCurve`, `rowHeights`, `rowPoint`: the curve and its points.
* `CobordismLow.Slices.foldColour`: the colour of the fold at a height.

## Main results

* `CobordismLow.Slices.mem_part_levelCurve`, `value_levelCurve`, `isCrossing_levelCurve`,
  `hasNoCompactPiece_levelCurve`, `colour_levelCurve`.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism Set
open CobordismLow.Sites.Exchange
open CobordismLow.DimensionOne (openFieldBord openFieldι toListBord HasNoCompactPiece memberAt
  IsCrossing crossingPos crossingPts crossingFamily)
open CobordismLow.DimensionTwo

noncomputable section

namespace CobordismLow.Slices

/-- The height as a name of a point: the first coordinate. -/
def heightName (y : ℝ) : DimensionOne.Lists.Name := Pi.single 0 y

/-- The first time of the point of height `y` on the level `c` of the member of the sign `e`. -/
def levelX (e c y : ℝ) : ℝ := c / y - y ^ 2 - e * y

/-- The points of a level are those with this first time. -/
theorem time_eq_iff {e c x y : ℝ} (hy : y ≠ 0) : time 1 e x y = c ↔ x = levelX e c y := by
  unfold time levelX
  constructor
  · intro h
    field_simp
    linarith
  · rintro rfl
    field_simp
    ring

/-- A level other than zero does not pass the height zero. -/
theorem ne_zero_of_time_eq {e c x y : ℝ} (hc : c ≠ 0) (h : time 1 e x y = c) : y ≠ 0 := by
  rintro rfl
  exact hc (h.symm.trans (by simp [time]))

/-- The level at an index. -/
def levelValue (i : Fin 2) : ℝ := (![-3 / 1600, 3 / 1600] : Fin 2 → ℝ) i

/-- The levels are not zero and lie in the strip. -/
theorem levelValue_bounds (i : Fin 2) : levelValue i ≠ 0 ∧ |levelValue i| < 1 / 400 := by
  fin_cases i <;> norm_num [levelValue, abs_lt]

/-- The first time on a level is continuous off the height zero. -/
theorem continuousOn_levelX (e c : ℝ) : ContinuousOn (levelX e c) {y | y ≠ 0} :=
  ((continuousOn_const.div continuousOn_id fun _ h ↦ h).sub (continuousOn_id.pow 2)).sub
    (continuousOn_const.mul continuousOn_id)

/-- A nonzero functional does not vanish on both vectors of an independent pair. -/
theorem apply_pair_ne_zero {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v)
    {T : (Fin 2 → ℝ) →L[ℝ] ℝ} (hT : T ≠ 0) : (fun k ↦ T (v k)) ≠ 0 := fun h ↦ by
  refine hT (ContinuousLinearMap.coe_injective (LinearMap.ext_on (s := range v) ?_ ?_))
  · exact hv.span_eq_top_of_card_eq_finrank' (by simp)
  · rintro _ ⟨k, rfl⟩
    exact congrFun h k

variable {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j : Fin 2) (i : Fin 2)

/-- The height with the turned height kept below minus one twentieth. -/
def foldHeight (y : ℝ) : ℝ := endSign j * min (endSign j * y) (-1 / 20)

/-- The kept height is below minus one twentieth, turned. -/
theorem turn_foldHeight (y : ℝ) : endSign j * foldHeight j y = min (endSign j * y) (-1 / 20) := by
  rw [foldHeight, ← mul_assoc]
  rcases endSign_eq j with h | h <;> simp [h]

/-- The kept height is not zero. -/
theorem foldHeight_ne_zero (y : ℝ) : foldHeight j y ≠ 0 := fun h ↦ by
  have := turn_foldHeight j y
  rw [h, mul_zero] at this
  linarith [min_le_right (endSign j * y) (-1 / 20)]

/-- The kept height is continuous. -/
theorem continuous_foldHeight : Continuous (foldHeight j) := by
  unfold foldHeight
  fun_prop

/-- Below minus one twentieth the height is kept. -/
theorem foldHeight_eq {y : ℝ} (h : endSign j * y < -1 / 20) : foldHeight j y = y := by
  rw [foldHeight, min_eq_left h.le, ← mul_assoc]
  rcases endSign_eq j with h | h <;> simp [h]

/-- The point of a level at the kept height. -/
def elbowPoint (y : ℝ) : Fin 2 → ℝ :=
  ![levelX (endSign j) (levelValue i) (foldHeight j y), foldHeight j y]

/-- The colour of the fold at a height: the last times of the two frame vectors. -/
def foldColour : C(ℝ, Directions) :=
  ⟨fun y ↦ ⟨fun k ↦ slope 1 (endSign j) (elbowPoint j i y) (v k),
      apply_pair_ne_zero hv fun h ↦ foldHeight_ne_zero j y
        (congrFun (eq_zero_of_slope_eq_zero h) 1)⟩, by
    have hy := continuous_foldHeight j
    have hx : Continuous fun y ↦ levelX (endSign j) (levelValue i) (foldHeight j y) :=
      (continuousOn_levelX _ _).comp_continuous hy (foldHeight_ne_zero j)
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    simp only [Sites.Exchange.slope, elbowPoint, Sites.Exchange.slopeY, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    fun_prop⟩

section Heights

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}

/-- A coloured curve with the first coordinate as its colour. -/
def heightColour (σ : StructuredFamily (fieldStructure (colouredFrameType Directions)) m k a) :
    StructuredFamily (fieldStructure (colouredFrameType ℝ)) m k a :=
  ⟨σ.family, ({
    value := fun p ↦ ((Opens.value σ p).1, p.1.1.1 0)
    continuous_value := Continuous.prodMk
      (continuous_fst.comp (σ.str : TangentField _ σ.family.total).continuous_value)
      ((continuous_apply 0).comp
        (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
    isAdmissible := fun p ↦
      ⟨((σ.str : TangentField _ σ.family.total).isAdmissible p).1, trivial⟩ } :
    TangentField (colouredFrameType ℝ) σ.family.total)⟩

/-- Colouring by the first coordinate commutes with maps of indices. -/
theorem map_heightColour {d d' : DimensionOne.Index} (u : d ⟶ d')
    (σ : ((Opens.fieldBord (colouredFrameType Directions)).obj d) _⦋0⦌) :
    ((Opens.fieldBord (colouredFrameType ℝ)).map u).app (op ⦋0⦌) (heightColour σ) =
      heightColour (((Opens.fieldBord (colouredFrameType Directions)).map u).app (op ⦋0⦌) σ) := by
  refine (Opens.fieldBord_map_apply u (heightColour σ)).trans ?_
  refine Eq.trans ?_ (congrArg heightColour (Opens.fieldBord_map_apply u σ)).symm
  exact StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ Prod.ext rfl rfl

end Heights

/-- A coloured curve whose colour is a function of the first coordinate is the image of the curve
coloured by that coordinate. -/
theorem eq_recolour_heightColour {d : DimensionOne.Index}
    (σ : ((Opens.fieldBord (colouredFrameType Directions)).obj d) _⦋0⦌) (f : C(ℝ, Directions))
    (hno : HasNoCompactPiece σ.1)
    (hf : ∀ p, (Opens.value (D := colouredFrameType Directions) σ p).2 = f (p.1.1.1 0)) :
    σ = ((openFieldι (colouredFrameType ℝ) ≫ recolour f).app d).app (op ⦋0⦌)
      ⟨heightColour σ, hno⟩ :=
  StructuredFamily.eq_of_value_eq rfl fun p hp _ ↦ Prod.ext rfl (hf ⟨p, hp⟩)

/-! ### Levels of kept sheets -/

/-- The grid of a level over some of the lines. -/
abbrev rowGrid {k : ℕ} (l : Fin (k + 1) →o Fin 3) :
    MovingGrid (Canon.TopologicalSimplex 0) fun d ↦ (DualPart.cellIndex k 0 d).len :=
  strandGrid (k := fun d ↦ (DualPart.cellIndex k 0 d).len) (sideSign 0 j) (atStart 0) (atStart 0)
    l l (OrderHom.const _ i)

section Row

variable {m k : ℕ} [NeZero m] {l : Fin (k + 1) →o Fin 3} {lo hi : ℝ}
  {f : Fin 3 → Option (Fin m)}
  (h : IsAdmissible (ContinuousMap.const _ 1) (sideSign 0 j) (ContinuousMap.const _ v)
    (rowGrid j i l) (kept (sideSign 0 j) lo hi f))
  (hz : Generation.noCriticalSub.Mem
    (keptMember (K := DualPart.cellIndex k 0) h (abs_sideSign_le j)).1)

/-- The curve on the level of kept sheets. -/
abbrev levelCurve : ((Opens.fieldBord (colouredFrameType Directions)).obj
    (forgetLast.obj (Local.Index.mk m (DualPart.cellIndex k 0)))) _⦋0⦌ :=
  (curveSlice (Local.Index.mk m (DualPart.cellIndex k 0))).app (op ⦋0⦌)
    ⟨(keptMember h (abs_sideSign_le j)).1, hz⟩

omit [NeZero m] in
/-- The lines of the level. -/
theorem rowGrid_line (b : Fin (k + 1)) (s : Canon.TopologicalSimplex 0) :
    (rowGrid j i l).lo 0 b s = lineLo (l b) ∧ (rowGrid j i l).hi 0 b s = lineHi (l b) :=
  line_eq (k := fun d ↦ (DualPart.cellIndex k 0 d).len) b

/-- The middle of the level. -/
theorem middle_row (s : Canon.TopologicalSimplex 0) :
    middle ((rowGrid j i l).grid (ContinuousMap.id _)) s = levelValue i := by
  show ((centre (sideSign 0 j) (atStart 0) i s - 1 / 1600) +
    (centre (sideSign 0 j) (atStart 0) i s + 1 / 1600)) / 2 = _
  show ((1 - (0 : ℝ)) * levelValue i + 0 * _ - 1 / 1600 +
    ((1 - (0 : ℝ)) * levelValue i + 0 * _ + 1 / 1600)) / 2 = _
  ring

/-- The middle of a line of the level. -/
theorem mid_levelCurve (b : Fin (k + 1)) (s : Canon.TopologicalSimplex 0) :
    ((levelCurve j i h hz).1.intervals 0).midTime b s = (lineLo (l b) + lineHi (l b)) / 2 := by
  refine (congrArg (fun F : BordismFamily 1 m (fun i : Fin 1 ↦
    (DualPart.cellIndex k 0 i.castSucc).len) 0 ↦ (F.intervals 0).midTime b s)
      (family_curveSlice _)).trans ?_
  show ((rowGrid j i l).lo 0 b s + (rowGrid j i l).hi 0 b s) / 2 = _
  exact congrArg₂ (fun x y : ℝ ↦ (x + y) / 2) (rowGrid_line j i b s).1 (rowGrid_line j i b s).2

/-- The heights whose point of the level lies on a kept sheet over the lines. -/
def rowHeights (β : Option (Fin m)) : Set ℝ :=
  {y | y ≠ 0 ∧ levelX (endSign j) (levelValue i) y ∈ Ioo (lineLo (l 0)) (lineHi (l (Fin.last k))) ∧
    ∃ b, endSign j * y ∈ cutLine lo hi b ∧ f b ≠ none ∧ (β = none ∨ f b = β)}

/-- The point of the level at a height. -/
def rowPoint (y : ℝ) : Ambient 1 := (heightName y, fun _ ↦ levelX (endSign j) (levelValue i) y)

/-- A point of a kept sheet on the level, read by its height. -/
theorem point_eq_levelPoint_iff {u : Fin 2 → ℝ} {p : Point 1 0} :
    inclLinear 2 1 (fun _ ↦ u 1, ![u 0, time 1 (endSign j) (u 0) (u 1)]) =
        (p.1.1, Fin.snoc p.1.2 (levelValue i)) ↔
      u 1 ≠ 0 ∧ u 0 = levelX (endSign j) (levelValue i) (u 1) ∧ p.1 = rowPoint j i (u 1) := by
  have hfst : (inclLinear 2 1 ((fun _ ↦ u 1), ![u 0, time 1 (endSign j) (u 0) (u 1)])).1 =
      heightName (u 1) := funext fun n ↦ by
    rcases n with _ | n <;> simp [inclLinear, heightName]
  constructor
  · intro e
    have e₁ := congrArg Prod.fst e
    have e₂ : ![u 0, time 1 (endSign j) (u 0) (u 1)] = Fin.snoc p.1.2 (levelValue i) :=
      congrArg Prod.snd e
    have ht : time 1 (endSign j) (u 0) (u 1) = levelValue i := by
      simpa [Fin.snoc] using congrFun e₂ 1
    have hy := ne_zero_of_time_eq (levelValue_bounds i).1 ht
    refine ⟨hy, (time_eq_iff hy).1 ht, Prod.ext (e₁.symm.trans hfst) (funext fun n ↦ ?_)⟩
    obtain rfl : n = 0 := Subsingleton.elim _ _
    rw [rowPoint, ← (time_eq_iff hy).1 ht]
    simpa [Fin.snoc] using (congrFun e₂ 0).symm
  · rintro ⟨hy, hx, hp⟩
    refine Prod.ext (hfst.trans (by rw [hp]; rfl))
      (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · simpa [inclLinear, Fin.snoc, hp, rowPoint] using hx
    · simpa [inclLinear, Fin.snoc] using (time_eq_iff hy).2 hx

/-- The points of a label on the level. -/
theorem mem_part_levelCurve {p : Point 1 0} {β : Fin m} :
    p ∈ (levelCurve j i h hz).1.part β ↔
      ∃ y ∈ rowHeights (l := l) (lo := lo) (hi := hi) (f := f) j i (some β),
        p.1 = rowPoint j i y := by
  refine (Set.ext_iff.1 (congrArg (fun F : BordismFamily 1 m (fun i : Fin 1 ↦
    (DualPart.cellIndex k 0 i.castSucc).len) 0 ↦ F.part β) (family_curveSlice _)) p).trans ?_
  refine ((patches (ContinuousMap.const _ 1) (sideSign 0 j) (ContinuousMap.const _ v)
    (rowGrid j i l) (kept (sideSign 0 j) lo hi f) (fun b ↦ (f b).getD 0)).mem_piece_iff
      (ContinuousMap.id _)
      (fun b ↦ (f b).getD 0 = β)
      (levelPoint (middle ((rowGrid j i l).grid (ContinuousMap.id _))) p)).trans ?_
  constructor
  · rintro ⟨b, u, hb, ⟨hspan, hband, hf⟩, e⟩
    change inclLinear 2 1 ((fun _ ↦ u 1), ![u 0, time 1 (endSign j) (u 0) (u 1)]) =
      (p.1.1, Fin.snoc p.1.2 (middle ((rowGrid j i l).grid (ContinuousMap.id _)) p.2)) at e
    rw [middle_row] at e
    obtain ⟨hy, hx, hp⟩ := (point_eq_levelPoint_iff j i).1 e
    obtain ⟨hlo, hhi⟩ := hspan 0
    refine ⟨u 1, ⟨hy, hx ▸ ⟨(rowGrid_line j i 0 _).1.symm.trans_lt hlo,
      hhi.trans_eq (rowGrid_line j i (Fin.last k) _).2⟩, b, hband, hf, Or.inr ?_⟩, hp⟩
    obtain ⟨x, hx'⟩ := Option.ne_none_iff_exists'.1 hf
    simpa [hx'] using hb
  · rintro ⟨y, ⟨hy, ⟨hlo, hhi⟩, b, hband, hf, hb⟩, hp⟩
    have ht := (time_eq_iff hy).2 (rfl : levelX (endSign j) (levelValue i) y = _)
    refine ⟨b, ![levelX (endSign j) (levelValue i) y, y], ?_,
      ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, hband, hf⟩, ?_⟩
    · simp [hb.resolve_left (Option.some_ne_none β)]
    · exact ⟨(rowGrid_line j i 0 _).1.trans_lt hlo,
        hhi.trans_eq (rowGrid_line j i (Fin.last k) _).2.symm⟩
    · show centre (sideSign 0 j) (atStart 0) i _ - 1 / 1600 <
          time 1 (endSign j) (levelX (endSign j) (levelValue i) y) y ∧
        time 1 (endSign j) (levelX (endSign j) (levelValue i) y) y <
          centre (sideSign 0 j) (atStart 0) i _ + 1 / 1600
      rw [ht]
      show (1 - (0 : ℝ)) * levelValue i + 0 * _ - 1 / 1600 < _ ∧
        _ < (1 - (0 : ℝ)) * levelValue i + 0 * _ + 1 / 1600
      constructor <;> linarith
    · show inclLinear 2 1 ((fun _ ↦ y), ![levelX (endSign j) (levelValue i) y,
          time 1 (endSign j) (levelX (endSign j) (levelValue i) y) y]) =
        (p.1.1, Fin.snoc p.1.2 (middle ((rowGrid j i l).grid (ContinuousMap.id _)) p.2))
      rw [middle_row]
      exact (point_eq_levelPoint_iff j i (u := ![levelX (endSign j) (levelValue i) y, y])).2
        ⟨hy, rfl, hp⟩

/-- The points of the level. -/
theorem mem_total_levelCurve {p : Point 1 0} :
    p ∈ (levelCurve j i h hz).1.total ↔
      ∃ y ∈ rowHeights (l := l) (lo := lo) (hi := hi) (f := f) j i none,
        p.1 = rowPoint j i y := by
  refine Set.mem_iUnion.trans ⟨?_, ?_⟩
  · rintro ⟨β, hβ⟩
    obtain ⟨y, ⟨hy, hx, b, hb, hf, -⟩, hp⟩ := (mem_part_levelCurve j i h hz).1 hβ
    exact ⟨y, ⟨hy, hx, b, hb, hf, Or.inl rfl⟩, hp⟩
  · rintro ⟨y, ⟨hy, hx, b, hb, hf, -⟩, hp⟩
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 hf
    exact ⟨β, (mem_part_levelCurve j i h hz).2 ⟨y, ⟨hy, hx, b, hb, hf, Or.inr hβ⟩, hp⟩⟩

/-- The level has no compact piece: the height is a coordinate on it. -/
theorem hasNoCompactPiece_levelCurve : HasNoCompactPiece (levelCurve j i h hz).1 := by
  intro s U hU hc
  let S := rowHeights (l := l) (lo := lo) (hi := hi) (f := f) j i none
  have hS : IsOpen S := by
    have h₀ : IsOpen ({(0 : ℝ)}ᶜ) := isOpen_compl_singleton
    have he : S = ({y | y ≠ 0} ∩ levelX (endSign j) (levelValue i) ⁻¹'
        Ioo (lineLo (l 0)) (lineHi (l (Fin.last k)))) ∩
          ⋃ b ∈ {b | f b ≠ none}, (endSign j * ·) ⁻¹' cutLine lo hi b := by
      ext y
      simp only [S, rowHeights, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iUnion, exists_prop,
        true_or, and_true]
      exact ⟨fun ⟨a, b, c, d, e⟩ ↦ ⟨⟨a, b⟩, c, e, d⟩, fun ⟨⟨a, b⟩, c, e, d⟩ ↦ ⟨a, b, c, d, e⟩⟩
    rw [he]
    exact ((continuousOn_levelX _ _).isOpen_inter_preimage h₀ isOpen_Ioo).inter
      (isOpen_biUnion fun b _ ↦ (isOpen_cutLine lo hi b).preimage (continuous_const_mul _))
  refine eq_empty_of_isCompact_coordinate (R := fun e : Ambient 1 ↦ e.1 0) (P := rowPoint j i)
    (by fun_prop) hS ?_ (fun e ↦ (mem_total_levelCurve j i h hz (p := (e, s))).trans
      (exists_congr fun y ↦ and_congr_right fun _ ↦ eq_comm)) (fun y _ ↦ ?_) hU hc
  · show ContinuousOn (fun y ↦ ((Pi.single 0 y : ℕ → ℝ),
      fun _ : Fin 1 ↦ levelX (endSign j) (levelValue i) y)) S
    exact ((continuous_single (A := fun _ : ℕ ↦ ℝ) 0).continuousOn).prodMk
      (continuousOn_pi.2 fun _ ↦ (continuousOn_levelX (endSign j) (levelValue i)).mono
        fun y (hy : y ∈ S) ↦ hy.1)
  · simp [rowPoint, heightName]

/-- The framing and the colour at a point of the level. -/
theorem value_levelCurve (p : (levelCurve j i h hz).1.total) {y : ℝ}
    (hp : p.1.1 = rowPoint j i y) :
    ((Opens.value (D := colouredFrameType Directions) (levelCurve j i h hz) p).1 0).2 0 =
        slopeY 1 (endSign j) (levelX (endSign j) (levelValue i) y) y *
          (v 0 0 * v 1 1 - v 0 1 * v 1 0) ∧
      (Opens.value (D := colouredFrameType Directions) (levelCurve j i h hz) p).2.1 =
        fun n ↦ slope 1 (endSign j) ![levelX (endSign j) (levelValue i) y, y] (v n) := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  have hβ' : levelPoint (middle _) p.1 ∈ (keptMember h (abs_sideSign_le j)).1.1.part β :=
    (Set.ext_iff.1 (congrArg (fun F : BordismFamily 1 m (fun i : Fin 1 ↦
      (DualPart.cellIndex k 0 i.castSucc).len) 0 ↦ F.part β) (family_curveSlice _)) p.1).1 hβ
  have hq := BordismFamily.mem_total_of_mem_part _ hβ'
  obtain ⟨h₁, h₂⟩ := value_curveSlice (d := Local.Index.mk m (DualPart.cellIndex k 0))
    ⟨(keptMember h (abs_sideSign_le j)).1, hz⟩ p ⟨_, hq⟩ rfl
  obtain ⟨b, u, hu, e⟩ := ((h.isPlaced (label := fun b ↦ (f b).getD 0)).mem_total_family_iff
    (ContinuousMap.id _) _).1 hq
  have hval := (h.isPlaced (label := fun b ↦ (f b).getD 0)).value_labelled
    (tag := fun _ ↦ tag (ContinuousMap.const _ v)) (fun _ ↦ (continuous_tag _).continuousOn)
    (ContinuousMap.id _) ⟨_, hq⟩ hu e
  change inclLinear 2 1 ((fun _ ↦ u 1), ![u 0, time 1 (endSign j) (u 0) (u 1)]) =
    (p.1.1.1, Fin.snoc p.1.1.2 (middle ((rowGrid j i l).grid (ContinuousMap.id _)) p.1.2)) at e
  rw [middle_row] at e
  obtain ⟨-, hx, hp'⟩ := (point_eq_levelPoint_iff j i).1 e
  have hy : u 1 = y := by
    have := congrFun (congrArg Prod.fst (hp'.symm.trans hp)) 0
    simpa [rowPoint, heightName] using this
  obtain rfl : u = ![levelX (endSign j) (levelValue i) y, y] :=
    funext (Fin.forall_fin_two.2 ⟨by rw [hx, hy]; rfl, hy⟩)
  have hd := deriv_patches (r := ContinuousMap.const _ 1) (s := sideSign 0 j)
    (M := ContinuousMap.const _ v) (D := rowGrid j i l) (R := kept (sideSign 0 j) lo hi f)
    (label := fun b ↦ (f b).getD 0) b (![levelX (endSign j) (levelValue i) y, y], p.1.2)
  have hw : ∀ n, ((Opens.value (D := Framed.labelType) (keptMember h (abs_sideSign_le j)).1
      ⟨_, hq⟩).1 n).2 = ![v n 0,
        Sites.Exchange.slope 1 (endSign j) ![levelX (endSign j) (levelValue i) y, y] (v n)] :=
    fun n ↦ (congrArg (fun w : (Fin 2 → Ambient 2) × (ℝ × ℝ) ↦ (w.1 n).2) hval).trans
      (congrArg Prod.snd (hd (v n)))
  rw [h₁, h₂]
  constructor
  · simp only [sliceVector, hw, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [Sites.Exchange.slope]
    ring
  · funext n
    simp only [hw, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- The crossings of a line of the level. -/
theorem isCrossing_levelCurve {φ : Framing (levelCurve j i h hz).1.total}
    (hφ : ∀ p, φ.vec p = (Opens.value (D := colouredFrameType Directions)
      (levelCurve j i h hz) p).1) {s : Canon.TopologicalSimplex 0}
    {p : DimensionOne.Lists.Pt k} :
    IsCrossing (levelCurve j i h hz).1 φ s p ↔
      ∃ y ∈ rowHeights (l := l) (lo := lo) (hi := hi) (f := f) j i none,
        levelX (endSign j) (levelValue i) y = (lineLo (l p.1.1) + lineHi (l p.1.1)) / 2 ∧
          p.2 = heightName y ∧
            p.1.2 = decide (0 < slopeY 1 (endSign j) (levelX (endSign j) (levelValue i) y) y *
              (v 0 0 * v 1 1 - v 0 1 * v 1 0)) := by
  have hpos : ∀ hm : crossingPos (levelCurve j i h hz).1 s p ∈ (levelCurve j i h hz).1.total,
      ∀ y, (crossingPos (levelCurve j i h hz).1 s p).1 = rowPoint j i y →
        DimensionOne.isPositive φ ⟨_, hm⟩ =
          decide (0 < slopeY 1 (endSign j) (levelX (endSign j) (levelValue i) y) y *
            (v 0 0 * v 1 1 - v 0 1 * v 1 0)) := fun hm y hy ↦ by
    simp only [DimensionOne.isPositive, hφ, (value_levelCurve j i h hz ⟨_, hm⟩ hy).1]
  have hmid := mid_levelCurve j i h hz p.1.1 s
  constructor
  · rintro ⟨hm, hs⟩
    obtain ⟨y, hy, he⟩ := (mem_total_levelCurve j i h hz).1 hm
    exact ⟨y, hy, hmid ▸ (congrFun (congrArg Prod.snd he) 0).symm,
      congrArg Prod.fst he, hs.trans (hpos hm y he)⟩
  · rintro ⟨y, hy, hx, hn, hs⟩
    have he : (crossingPos (levelCurve j i h hz).1 s p).1 = rowPoint j i y :=
      Prod.ext hn (funext fun _ ↦ hmid.trans hx.symm)
    exact ⟨(mem_total_levelCurve j i h hz).2 ⟨y, hy, he⟩, hs.trans (hpos _ y he).symm⟩

omit hz in
/-- The origin is not over lines from the cut on, so sheets over them have no critical point. -/
theorem mem_noCriticalSub_of_one_le (hl : 1 ≤ l 0) :
    Generation.noCriticalSub.Mem
      (keptMember (K := DualPart.cellIndex k 0) h (abs_sideSign_le j)).1 :=
  h.hasCriticalPointsIn (a := ⦋0⦌) (label := fun b ↦ (f b).getD 0) (Q := fun _ ↦ False)
      (ContinuousMap.id _) fun p _ hq _ ↦ by
    have h₀ : lineLo (l 0) < (0 : ℝ) :=
      (rowGrid_line (l := l) j i 0 p).1.symm.trans_lt (hq (0 : Fin 2)).1
    have h₁ := monotone_lines.1 hl
    norm_num [lineLo] at h₀ h₁
    linarith

include hv in
/-- With only sheets below minus one twentieth kept, the colour of the level is that of the fold. -/
theorem colour_levelCurve (hle : lo ≤ hi) (hhi : hi = -1 / 20) (hf : f 2 = none)
    (p : (levelCurve j i h hz).1.total) :
    (Opens.value (D := colouredFrameType Directions) (levelCurve j i h hz) p).2 =
      foldColour hv j i (p.1.1.1 0) := by
  obtain ⟨y, ⟨-, -, b, hb, hfb, -⟩, hp⟩ := (mem_total_levelCurve j i h hz).1 p.2
  have hy : p.1.1.1 0 = y := by
    rw [hp]
    simp [rowPoint, heightName]
  have hlt : endSign j * y < -1 / 20 := by
    subst hhi
    fin_cases b
    exacts [lt_of_lt_of_le hb hle, hb.2, (hfb hf).elim]
  refine Subtype.ext ((value_levelCurve j i h hz p hp).2.trans ?_)
  rw [hy]
  show _ = fun n ↦ Sites.Exchange.slope 1 (endSign j) (elbowPoint j i y) (v n)
  rw [elbowPoint, foldHeight_eq j hlt]

end Row

end CobordismLow.Slices
