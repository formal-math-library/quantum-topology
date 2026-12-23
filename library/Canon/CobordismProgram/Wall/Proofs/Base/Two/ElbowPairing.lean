import Canon.CobordismProgram.Wall.Proofs.Base.BaseTilt
import Canon.CobordismProgram.Wall.Proofs.Base.Two.ElbowTop
import Canon.CobordismProgram.Wall.Proofs.Base.Two.RisingPairing

/-!
# The piece of the elbow above the cut is a universal pairing

Above the cut the elbow is a curve off the wall with positive height.  Its framed curve rises on
the left of the turn and falls on the right, where the label zero is, so theories of both halves
send the pairing it gives to universal pairings.

## Main definitions

* `CobordismProgram.Walls.elbowPairing`: the piece above the cut with its ends.

## Main results

* `CobordismProgram.Walls.isUniversalPairing_elbowPairing`
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Sub Local.model Local.elementMap_comp)
open CobordismLow.Opens (value fieldBord_map_apply)
open CobordismLow.DimensionOne (Index.mk dualBase openBord framesFieldIso memberAt
  HasNoCompactPiece IsCrossing crossingPos crossingFamily isPositive)
open CobordismLow.DimensionOne.Lists (Name Family Pt upAt downAt capFamily IsEnd)
open CobordismLow.Sites (mem_total_regridFamily_iff)
open CobordismGeneral.Slices (slicedType)
open CobordismGeneral.Values (Height partType ofPart isIso_ofPart height_map)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

/-- **The framed bordism of rising values**: the same family framed by all parts but the height. -/
theorem sideFrame_apply {k : ℕ} {r : ℝ} {d : CobordismLow.Local.Index (k + 1)}
    {L : SimplexCategoryᵒᵖ} (x : ((risingHalf k r).toDiagram.obj d).obj L) :
    let y : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1))) _ _ _ :=
      ((sideFrame k r).app d).app L x
    let z : StructuredFamily (fieldStructure (slicedType (k + 1))) _ _ _ := x.1
    y.family = z.family ∧ ∀ p (hp : p ∈ y.family.total) (hp' : p ∈ z.family.total) a,
      (value y ⟨p, hp⟩) a = (value z ⟨p, hp'⟩).1 (heightSwap k a.castSucc) := by
  intro y z
  have := isIso_ofPart (slicedType (k + 1)) (Height 1) (height_map 1) (Height 1) fun _ h ↦ h
  let O := ofPart (slicedType (k + 1)) (Height 1) (height_map 1) (Height 1)
  have h := congrArg Subtype.val (congrArg
    (fun f ↦ (f.app d).app L (((risingSwap k r).app d).app L x)) (IsIso.inv_hom_id O))
  refine ⟨congrArg StructuredFamily.family h, fun p hp hp' a ↦ ?_⟩
  exact congrArg (fun v : (slicedType (k + 1)).Value ↦ v.1 a.castSucc)
    (StructuredFamily.value_congr h hp hp')

/-- The upper half of the positive side is in both halves. -/
theorem sideHalf_le_inBothHalves :
    sideHalf 0 1 1 ≤ slicedWallSubOn (InBothHalves (k := 0)) :=
  fun _ _ _ h ↦
    have h' := slicedWallSubOn_side_eq.ge _ h
    ⟨h'.1, h'.2.1, fun q ↦ ⟨(h'.2.2 q).1.2, Or.inl (h'.2.2 q).1.1⟩⟩

/-- The piece above the cut as a family. -/
abbrev topFamily : StructuredFamily (fieldStructure (slicedType 1)) 1 (fun _ : Fin 1 ↦ 1) ⦋0⦌ :=
  elbowTop.1

/-- The points at the cut as a family. -/
abbrev topEnds : StructuredFamily (fieldStructure (slicedType 1)) 2 (fun _ : Fin 1 ↦ 0) ⦋0⦌ :=
  (elbowPoints 1).1

/-- **The points above the cut**: the moved circle above seven eighths. -/
theorem mem_total_elbowTop {p : Point 1 0} :
    p ∈ topFamily.family.total ↔
      ∃ x t, x * x + t * t = 1 ∧ 7 / 8 < t ∧ p.1 = planePoint (x + 3 / 5) t := by
  rw [show topFamily = _ from fieldBord_map_apply _ _]
  constructor
  · intro hp
    obtain ⟨hbox, β', -, -, hp'⟩ := exists_of_mem_total_reindex_self hp
    obtain ⟨x, t, h, -, he⟩ :=
      mem_total_circleFamily.1 (BordismFamily.mem_total_of_mem_part _ hp'.2)
    refine ⟨x, t, h, ?_, he⟩
    have h7 : (7 / 8 : ℝ) < p.1.2 0 := (mem_box_iff.1 hbox).1
    rwa [he] at h7
  · rintro ⟨x, t, h, ht, he⟩
    have ht' : p.1.2 0 = t := by rw [he]; rfl
    have h1 : t ≤ 1 := by nlinarith [mul_self_nonneg x]
    refine BordismFamily.mem_total_of_mem_part _ (mem_part_reindex_self.2
      ⟨mem_box_iff.2 ?_, (0 : Fin 1), rfl, mem_box_iff.2 ?_, ?_⟩)
    · change (7 / 8 : ℝ) < p.1.2 0 ∧ p.1.2 0 < 3
      rw [ht']
      exact ⟨ht, by linarith⟩
    · change -(1 / 2 : ℝ) < p.1.2 0 ∧ p.1.2 0 < 3
      rw [ht']
      exact ⟨by linarith, by linarith⟩
    · exact (CobordismGeneral.Values.mem_total_iff_mem_part _ _).1
        (mem_total_circleFamily.2 ⟨x, t, h, by linarith, he⟩)

/-- The values above the cut are those of the circle. -/
theorem value_elbowTop (p : topFamily.family.total) :
    value topFamily p = circleValue (p.1.1.1 0 - 3 / 5) (p.1.1.2 0) := by
  have e := fieldBord_map_apply
    (CobordismLow.DimensionOne.vertexIndex 1 (SimplexCategory.δ (0 : Fin 3))) elbowCut.1
  obtain ⟨p, hp⟩ := p
  have hp' := (congrArg (fun σ : StructuredFamily (fieldStructure (slicedType 1)) _ _ _ ↦
    σ.family.total) e).le hp
  refine (StructuredFamily.value_congr e hp hp').trans ?_
  let y := CobordismLow.Opens.basePoint elbowCutFamily _ _ _ ⟨p, hp'⟩
  exact value_circleFamily (c := ContinuousMap.const (Canon.TopologicalSimplex 0) (3 / 5))
    ⟨y.1, ((mem_total_regridFamily_iff isRegridding_elbow).1 y.2).2⟩

/-- **The points at the cut**: the two legs between seven eighths and fifteen sixteenths. -/
theorem mem_part_topEnds {β : Fin 2} {p : Point 1 0} :
    p ∈ topEnds.family.part β ↔ p.1.2 0 ∈ Ioo (7 / 8 : ℝ) (15 / 16) ∧
      p.1.1 = Pi.single 0 (3 / 5 + legSide β * circleRoot (p.1.2 0)) := by
  rw [show topEnds = _ from fieldBord_map_apply _ _]
  refine mem_part_reindex_self.trans ⟨?_, fun ⟨hb, hx⟩ ↦ ⟨mem_box_iff.2 hb, β, ?_,
    (elbowGraphs.mem_part_member _).2 ⟨mem_span_legsIntervals.2 ⟨by linarith [hb.1], hb.2⟩, hx⟩⟩⟩
  · rintro ⟨hbox, β', hβ, h⟩
    obtain rfl : β' = β := by
      have hid : ∀ i : Fin 2, (Bridge.toCanonGamma.map (CobordismLow.DimensionOne.vertexIndex 2
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).1).toFun i = some i := fun i ↦ by
        fin_cases i <;> rfl
      exact Option.some_injective _ ((hid β').symm.trans hβ)
    exact ⟨mem_box_iff.1 hbox, ((elbowGraphs.mem_part_member _).1 h).2⟩
  · fin_cases β <;> rfl

/-- The values at the cut are those of the circle. -/
theorem value_topEnds (p : topEnds.family.total) :
    value topEnds p = circleValue (p.1.1.1 0 - 3 / 5) (p.1.1.2 0) := by
  have e := fieldBord_map_apply (CobordismLow.DimensionOne.vertexIndex 2
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) elbowLegs.1
  obtain ⟨p, hp⟩ := p
  have hp' := (congrArg (fun σ : StructuredFamily (fieldStructure (slicedType 1)) _ _ _ ↦
    σ.family.total) e).le hp
  refine (StructuredFamily.value_congr e hp hp').trans ?_
  let y := CobordismLow.Opens.basePoint
    (elbowGraphs.member (a := ⦋0⦌) (ContinuousMap.const _ 0)) _ _ _ ⟨p, hp'⟩
  obtain ⟨hu, i, hi⟩ := (elbowGraphs.mem_total_member _).1 y.2
  refine (elbowGraphs.value_member _ y hi).trans ((patchValue_elbowGraphs i hu).trans ?_)
  have hx : p.1.1 = Pi.single 0 (3 / 5 + legSide i * circleRoot (p.1.2 0)) := hi
  change circleValue (legSide i * circleRoot (p.1.2 0)) (p.1.2 0) =
    circleValue (p.1.1 0 - 3 / 5) (p.1.2 0)
  rw [hx]
  simp

/-- A point with the values of the circle is rising on the positive side. -/
theorem isRising_circle {e : Ambient 1} {v : (slicedType 1).Value}
    (hv : v = circleValue (e.1 0 - 3 / 5) (e.2 0)) (hx : 0 < e.1 0) (ht : 7 / 8 < e.2 0) :
    0 < 1 * wallCoord e ∧ 0 < v.2.1 (heightIndex 0) := by
  refine ⟨by rw [one_mul]; exact hx, ?_⟩
  rw [hv]
  change 0 < (nonzeroTimes ![e.2 0, e.1 0 - 3 / 5]).1 (heightIndex 0)
  rw [nonzeroTimes_val fun h ↦ by have := congrFun h 0; simp at this; linarith]
  show 0 < e.2 0
  linarith

/-- Above seven eighths the moved circle is on the positive side. -/
theorem pos_of_circle {x t : ℝ} (h : x * x + t * t = 1) (ht : 7 / 8 < t) : 0 < x + 3 / 5 := by
  nlinarith

/-- The piece above the cut rises on the positive side. -/
theorem mem_risingHalf_elbowTop : (risingHalf 0 1).Mem elbowTop.1 := by
  refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩ <;>
    obtain ⟨x, t, h, ht, he⟩ := mem_total_elbowTop.1 q.2 <;>
    have := isRising_circle (value_elbowTop q) (by
      rw [he]; simpa [planePoint] using pos_of_circle h ht)
      (by rw [he]; exact ht)
  exacts [this.1, this.2]

/-- The points at the cut rise on the positive side. -/
theorem mem_risingHalf_elbowPoints : (risingHalf 0 1).Mem (elbowPoints 1).1 := by
  refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩ <;>
    obtain ⟨β, hq⟩ := mem_iUnion.1 q.2 <;>
    obtain ⟨ht, hx⟩ := mem_part_topEnds.1 hq <;>
    have := isRising_circle (value_topEnds q) (by
      have hr : (q.1.1.2 0) ∈ legRange := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have := circleRoot_mul_self hr
      have := circleRoot_pos hr
      rw [hx, Pi.single_eq_same]
      nlinarith [legSide_mul_self β, ht.1]) ht.1
  exacts [this.1, this.2]

/-- There is nothing in the unit. -/
theorem mem_risingHalf_elbowUnit : (risingHalf 0 1).Mem elbowUnit.1 := by
  refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩ <;>
    exact (mem_iUnion.1 q.2).choose.elim0

/-- **The piece above the cut and its ends, as a pairing.** -/
def elbowPairing : dualBase ⟶ (slicedWallSubOn (InBothHalves (k := 0))).toDiagram :=
  pairingOf elbowTop (elbowPoints 1) elbowUnit map_endArrow_one_elbowTop
    map_endArrow_zero_elbowTop

/-- The name of a point at height twenty nine thirty seconds on the side of a leg. -/
def legName (β : Fin 2) : Name :=
  Pi.single 0 (3 / 5 + legSide β * circleRoot (29 / 32))

/-- The two legs have different names. -/
theorem legName_one_ne_zero : legName 1 ≠ legName 0 := fun h ↦ by
  have h0 := congrFun h 0
  have := circleRoot_pos (t := 29 / 32) ⟨by norm_num, by norm_num⟩
  simp [legName, legSide] at h0
  linarith

section Frames

variable {m : ℕ} {k : Fin 1 → ℕ} {σ : BordismFamily 1 m k 0} {φ : Framing σ.total}
  {s : Canon.TopologicalSimplex 0}

/-- With the frames of the circle, a crossing at the middle of the cut is upwards exactly on the
second leg. -/
theorem isCrossing_legs_iff (hφ : ∀ p : σ.total, (φ.vec p 0).2 0 =
      -(p.1.1.2 0) * (p.1.1.1 0 - 3 / 5))
    {p : Pt (k 0)} (hmid : (σ.intervals 0).midTime p.1.1 s = 29 / 32)
    (htot : crossingPos σ s p ∈ σ.total ↔ ∃ β, p.2 = legName β) :
    IsCrossing σ φ s p ↔ p.2 = legName (bif p.1.2 then 1 else 0) := by
  have hr := circleRoot_pos (t := 29 / 32) ⟨by norm_num, by norm_num⟩
  have hpos : ∀ h β, p.2 = legName β →
      isPositive φ ⟨crossingPos σ s p, h⟩ = decide (β = 1) := fun h β hβ ↦ by
    simp only [isPositive, hφ]
    change decide (0 < -((σ.intervals 0).midTime p.1.1 s) * (p.2 0 - 3 / 5)) = _
    rw [hmid, hβ]
    fin_cases β <;> simp [legName, legSide] <;> linarith
  constructor
  · rintro ⟨h, hs⟩
    obtain ⟨β, hβ⟩ := htot.1 h
    rw [hpos h β hβ] at hs
    rw [hβ, hs]
    fin_cases β <;> rfl
  · intro h
    refine ⟨htot.2 ⟨_, h⟩, ?_⟩
    rw [hpos _ _ h]
    cases p.1.2 <;> rfl

end Frames

/-- The curve above the cut has no compact piece. -/
theorem hasNoCompactPiece_elbowTop : HasNoCompactPiece topFamily.family := by
  intro s U hU hc
  let P : ℝ → Ambient 1 := fun x ↦ planePoint (x + 3 / 5) (circleRoot x)
  let R : Ambient 1 → ℝ := fun e ↦ e.1 0 - 3 / 5
  have hP : Continuous P := ((continuous_single (A := fun _ : ℕ ↦ ℝ) 0).comp
    (continuous_id.add continuous_const)).prodMk (continuous_pi fun _ ↦
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.mul continuous_id))))
  have hM : ∀ e, e ∈ memberAt topFamily.family s ↔ 7 / 8 < circleRoot (R e) ∧ P (R e) = e := by
    intro e
    refine mem_total_elbowTop.trans ⟨?_, fun ⟨h, he⟩ ↦ ⟨R e, circleRoot (R e), ?_, h, he.symm⟩⟩
    · rintro ⟨x, t, h, ht, he : e = planePoint (x + 3 / 5) t⟩
      have hx : R e = x := by rw [he]; simp [R, planePoint]
      have hroot : circleRoot x = t := by
        rw [circleRoot, show 1 - x * x = t * t by linarith, Real.sqrt_mul_self (by linarith)]
      exact ⟨by rwa [hx, hroot], by rw [hx, he]; simp only [P, hroot]⟩
    · have h0 : 0 ≤ 1 - R e * R e := by
        by_contra hn
        rw [circleRoot, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hn)] at h
        norm_num at h
      rw [circleRoot, Real.mul_self_sqrt h0]
      ring
  have hRP : ∀ x, R (P x) = x := fun x ↦ by simp [R, P, planePoint]
  have e : R '' (U ∩ memberAt topFamily.family s) = P ⁻¹' U ∩ {x | 7 / 8 < circleRoot x} := by
    ext x
    refine ⟨?_, fun ⟨hu, ht⟩ ↦
      ⟨P x, ⟨hu, (hM _).2 ⟨by rwa [hRP], by rw [hRP]⟩⟩, hRP x⟩⟩
    rintro ⟨e, ⟨hu, he⟩, rfl⟩
    obtain ⟨ht, he'⟩ := (hM e).1 he
    exact ⟨by rw [mem_preimage, he']; exact hu, ht⟩
  have hS : IsCompact (R '' (U ∩ memberAt topFamily.family s)) :=
    hc.image (((continuous_apply 0).comp continuous_fst).sub continuous_const)
  have ho : IsOpen (R '' (U ∩ memberAt topFamily.family s)) := e ▸ (hU.preimage hP).inter
    (isOpen_lt continuous_const
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.mul continuous_id))))
  rcases isClopen_iff.1 ⟨hS.isClosed, ho⟩ with h | h
  · exact image_eq_empty.1 h
  · exact absurd (h ▸ hS) (noncompact_univ ℝ)

/-- The points at the cut have no compact piece. -/
theorem hasNoCompactPiece_elbowPoints : HasNoCompactPiece topEnds.family := by
  intro s U hU hc
  let P : Fin 2 → ℝ → Ambient 1 := fun β t ↦ planePoint (3 / 5 + legSide β * circleRoot t) t
  have hP : ∀ β, Continuous (P β) := fun β ↦ ((continuous_single (A := fun _ : ℕ ↦ ℝ) 0).comp
    (continuous_const.add (continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_id.mul continuous_id)))))).prodMk
        (continuous_pi fun _ ↦ continuous_id)
  have e : (fun e : Ambient 1 ↦ e.2 0) '' (U ∩ memberAt topEnds.family s) =
      ⋃ β, P β ⁻¹' U ∩ Ioo (7 / 8) (15 / 16) := by
    ext t
    simp only [mem_iUnion]
    constructor
    · rintro ⟨e, ⟨hu, he⟩, rfl⟩
      obtain ⟨β, hβ⟩ := mem_iUnion.1 he
      obtain ⟨ht, hx⟩ := mem_part_topEnds.1 hβ
      refine ⟨β, ?_, ht⟩
      show P β (e.2 0) ∈ U
      exact mem_of_eq_of_mem (eq_planePoint_iff.2 ⟨hx, rfl⟩ : e = P β (e.2 0)).symm hu
    · rintro ⟨β, hu, ht⟩
      exact ⟨P β t, ⟨hu, mem_iUnion.2 ⟨β, mem_part_topEnds.2 ⟨ht, rfl⟩⟩⟩, rfl⟩
  have hS : IsCompact ((fun e : Ambient 1 ↦ e.2 0) '' (U ∩ memberAt topEnds.family s)) :=
    hc.image ((continuous_apply 0).comp continuous_snd)
  have ho : IsOpen ((fun e : Ambient 1 ↦ e.2 0) '' (U ∩ memberAt topEnds.family s)) :=
    e ▸ isOpen_iUnion fun β ↦ (hU.preimage (hP β)).inter isOpen_Ioo
  rcases isClopen_iff.1 ⟨hS.isClosed, ho⟩ with h | h
  · exact image_eq_empty.1 h
  · exact absurd (h ▸ hS) (noncompact_univ ℝ)

/-- The curve above the cut rises at the second name and falls at the first. -/
theorem crossingFamily_elbowTop {σ : BordismFamily 1 1 (fun _ ↦ 1) 0} (hσ : σ = topFamily.family)
    (hn : HasNoCompactPiece σ) {φ : Framing σ.total}
    (hφ : ∀ p : σ.total, (φ.vec p 0).2 0 = -(p.1.1.2 0) * (p.1.1.1 0 - 3 / 5)) (s) :
    crossingFamily hn φ s = capFamily legName_one_ne_zero := by
  subst hσ
  have key : ∀ p : Pt 1, IsCrossing topFamily.family φ s p ↔
      p = upAt 0 (legName 1) ∨ p = downAt 0 (legName 0) := by
    rintro ⟨⟨j, b⟩, x⟩
    fin_cases j
    · have hmid : (topFamily.family.intervals 0).midTime 0 s = 29 / 32 := by
        show ((7 / 8 : ℝ) + 15 / 16) / 2 = _
        norm_num
      refine (isCrossing_legs_iff (p := ((0, b), x)) hφ hmid ?_).trans
        (by cases b <;> simp)
      refine mem_total_elbowTop.trans ⟨?_, ?_⟩
      · rintro ⟨y, t, h, -, he⟩
        obtain ⟨hx, ht⟩ := eq_planePoint_iff.1 he
        change (topFamily.family.intervals 0).midTime 0 s = t at ht
        rw [hmid] at ht
        subst ht
        have hr := circleRoot_mul_self (t := 29 / 32) ⟨by norm_num, by norm_num⟩
        rcases mul_self_eq_mul_self_iff.1 (show y * y = circleRoot (29 / 32) * circleRoot (29 / 32)
          by linarith) with rfl | rfl
        · exact ⟨0, hx.trans (congrArg (Pi.single 0) (by simp [legSide]; ring))⟩
        · exact ⟨1, hx.trans (congrArg (Pi.single 0) (by simp [legSide]; ring))⟩
      · rintro ⟨β, rfl⟩
        refine ⟨legSide β * circleRoot (29 / 32), 29 / 32, ?_, by norm_num,
          eq_planePoint_iff.2 ⟨congrArg (Pi.single 0) (add_comm _ _), hmid⟩⟩
        rw [mul_mul_mul_comm, legSide_mul_self, one_mul,
          circleRoot_mul_self ⟨by norm_num, by norm_num⟩]
        ring
    · refine iff_of_false (fun h ↦ ?_) (by simp)
      obtain ⟨y, t, h', -, he⟩ := mem_total_elbowTop.1 h.1
      have ht : ((2 : ℝ) + 3) / 2 = t := (eq_planePoint_iff.1 he).2
      nlinarith
  exact CobordismLow.Slices.crossingFamily_eq_pair hn key (by simp [IsEnd])

/-- At the cut the first point falls and the second rises. -/
theorem crossingFamily_elbowPoints {σ : BordismFamily 1 2 (fun _ ↦ 0) 0}
    (hσ : σ = topEnds.family) (hn : HasNoCompactPiece σ) {φ : Framing σ.total}
    (hφ : ∀ p : σ.total, (φ.vec p 0).2 0 = -(p.1.1.2 0) * (p.1.1.1 0 - 3 / 5)) {hv hs} (s) :
    crossingFamily hn φ s =
      Family.ofVec ![[downAt 0 (legName 0)], [upAt 0 (legName 1)]] hv hs := by
  subst hσ
  have hmid : ∀ j, (topEnds.family.intervals 0).midTime j s = 29 / 32 := fun j ↦ by
    obtain rfl : j = 0 := Fin.eq_zero j
    show ((7 / 8 : ℝ) + 15 / 16) / 2 = _
    norm_num
  have hpart : ∀ (p : Pt 0) β, crossingPos topEnds.family s p ∈ topEnds.family.part β ↔
      p.2 = legName β := fun p β ↦ by
    refine mem_part_topEnds.trans ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
    · exact h.2.trans (by
        rw [show (crossingPos topEnds.family s p).1.2 0 = 29 / 32 from hmid _]; rfl)
    · rw [show (crossingPos topEnds.family s p).1.2 0 = 29 / 32 from hmid _]
      norm_num
    · rw [show (crossingPos topEnds.family s p).1.2 0 = 29 / 32 from hmid _]
      exact h
  have key : ∀ p : Pt 0, IsCrossing topEnds.family φ s p ↔
      p = downAt 0 (legName 0) ∨ p = upAt 0 (legName 1) := by
    rintro ⟨⟨j, b⟩, x⟩
    obtain rfl : j = 0 := Fin.eq_zero j
    refine (isCrossing_legs_iff hφ (hmid _) ?_).trans (by cases b <;> simp)
    exact mem_iUnion.trans (exists_congr fun β ↦ hpart _ β)
  let pt : Fin 2 → Pt 0 := ![downAt 0 (legName 0), upAt 0 (legName 1)]
  refine CobordismLow.Slices.crossingFamily_eq_points hn pt
    (fun p ↦ (key p).trans (by simp [pt, Fin.exists_fin_two])) (fun β ↦ ?_)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hc : IsCrossing topEnds.family φ s (pt β) := (key _).2 (by fin_cases β <;> simp [pt])
  refine hc.crossingLab_eq.trans (congrArg some (CobordismLow.DimensionOne.crossingLabel_eq _ ?_))
  exact (hpart _ _).2 (by fin_cases β <;> rfl)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- **Theories of both halves send the piece above the cut to universal pairings.** -/
theorem isUniversalPairing_elbowPairing (hC : IsSymmetricMonoidalComplete C)
    (Z : (mapSpace (slicedWallSubOn (InBothHalves (k := 0))).toDiagram (Local.model C)) _⦋0⦌) :
    IsUniversalPairing hC
      ((mapSpace.precomp elbowPairing (Local.model C)).app (op ⦋0⦌) Z) := by
  let ι := Local.Sub.homOfLE (risingHalf_le_sideHalf 0 1) ≫
    Local.Sub.homOfLE sideHalf_le_inBothHalves
  let T : ((risingHalf 0 1).toDiagram.obj (Index.mk 1 1)) _⦋0⦌ :=
    ⟨elbowTop.1, mem_risingHalf_elbowTop⟩
  let P : ((risingHalf 0 1).toDiagram.obj (Index.mk 2 0)) _⦋0⦌ :=
    ⟨(elbowPoints 1).1, mem_risingHalf_elbowPoints⟩
  let U : ((risingHalf 0 1).toDiagram.obj (Index.mk 0 0)) _⦋0⦌ :=
    ⟨elbowUnit.1, mem_risingHalf_elbowUnit⟩
  have hs : ((risingHalf 0 1).toDiagram.map (CobordismLow.DimensionOne.endArrow 1)).app _ T =
      ((risingHalf 0 1).toDiagram.map CobordismLow.DimensionOne.foldTwo).app _ P :=
    Subtype.ext (congrArg Subtype.val map_endArrow_one_elbowTop :)
  have ht : ((risingHalf 0 1).toDiagram.map (CobordismLow.DimensionOne.endArrow 0)).app _ T =
      ((risingHalf 0 1).toDiagram.map CobordismLow.DimensionOne.unitArrow).app _ U :=
    Subtype.ext (congrArg Subtype.val map_endArrow_zero_elbowTop :)
  have e : pairingOf T P U hs ht ≫ ι = elbowPairing := by
    refine dualBase_hom_ext ?_ ?_ ?_ <;>
      rw [← Category.assoc, elbowPairing]
    · rw [arrow_pairingOf, arrow_pairingOf, Local.elementMap_comp]; rfl
    · rw [points_pairingOf, points_pairingOf, Local.elementMap_comp]; rfl
    · rw [unit_pairingOf, unit_pairingOf, Local.elementMap_comp]; rfl
  -- the framed curves
  obtain ⟨fT, vT⟩ := sideFrame_apply T
  obtain ⟨φT, eT, hφT⟩ := exists_framing (((sideFrame 0 1).app _).app _ T)
  obtain ⟨fP, vP⟩ := sideFrame_apply P
  obtain ⟨φP, eP, hφP⟩ := exists_framing (((sideFrame 0 1).app _).app _ P)
  let σ : (openBord.obj (Index.mk 1 1)) _⦋0⦌ :=
    ⟨⟨_, φT⟩, (congrArg HasNoCompactPiece fT).mpr hasNoCompactPiece_elbowTop⟩
  let π : (openBord.obj (Index.mk 2 0)) _⦋0⦌ :=
    ⟨⟨_, φP⟩, (congrArg HasNoCompactPiece fP).mpr hasNoCompactPiece_elbowPoints⟩
  let υ : (openBord.obj (Index.mk 0 0)) _⦋0⦌ :=
    ⟨((sideFrame 0 1 ≫ framesFieldIso.inv).app _).app _ U, fun s V hV hK ↦
      eq_empty_of_forall_notMem fun x hx ↦ (mem_iUnion.1 hx.2).choose.elim0⟩
  have key : ∀ (x t : ℝ), ((circleValue x t).1 (heightSwap 0 (Fin.castSucc 0))).2 0 =
      -t * x := fun x t ↦ by
    rw [show heightSwap 0 (Fin.castSucc 0) = (1 : Fin 2) from Equiv.swap_apply_left _ _]
    simp [circleValue, lineTuple, planePoint]
  have hT : ∀ p, (φT.vec p 0).2 0 = -(p.1.1.2 0) * (p.1.1.1 0 - 3 / 5) := fun p ↦ by
    rw [hφT, vT p.1 p.2 (fT ▸ p.2) 0]
    exact (congrArg (fun v : (slicedType 1).Value ↦ (v.1 _).2 0) (value_elbowTop _)).trans
      (key _ _)
  have hP : ∀ p, (φP.vec p 0).2 0 = -(p.1.1.2 0) * (p.1.1.1 0 - 3 / 5) := fun p ↦ by
    rw [hφP, vP p.1 p.2 (fP ▸ p.2) 0]
    exact (congrArg (fun v : (slicedType 1).Value ↦ (v.1 _).2 0) (value_topEnds _)).trans
      (key _ _)
  have h := isUniversalPairing_of_crossingFamily hC one_ne_zero hs ht legName_one_ne_zero σ π υ
    eT eP rfl (fun s ↦ crossingFamily_elbowTop fT _ hT s)
    (hv := Fin.forall_fin_two.2 ⟨⟨⟨1, 0, by decide, by decide, rfl, rfl⟩, rfl⟩,
      ⟨⟨0, 1, by decide, by decide, rfl, rfl⟩, rfl⟩⟩)
    (hv' := by simp [CobordismLow.DimensionOne.Lists.site, legName_one_ne_zero.symm])
    (fun s ↦ crossingFamily_elbowPoints fP _ hP s)
    ((mapSpace.precomp (Local.Sub.homOfLE sideHalf_le_inBothHalves) (Local.model C)).app (op ⦋0⦌) Z)
  rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, Category.assoc] at h
  rw [← e]
  exact h

end CobordismProgram.Walls
