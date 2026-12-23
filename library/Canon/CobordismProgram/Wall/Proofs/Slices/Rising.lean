import Canon.CobordismProgram.Strata.Proofs.WallShear.Local
import Canon.CobordismProgram.Wall.Proofs.Slices.Tilt

/-!
# Walls crossed by the last time can be made to rise

Among the surfaces whose walls are crossed by the last time, those whose walls also rise include by
a weak equivalence at every index.  A family is straightened in the last time, which scales the
rise towards nothing and moves everything into a compact part of the box, and from the middle of
the way on it is tilted by a small multiple of the last time, which makes the rise positive at the
end and keeps it positive where it was.

## Main definitions

* `CobordismProgram.Walls.risingSweep x hx hN ε w`: the deformation.
* `CobordismProgram.Walls.IsTiltBound x B ε`: tilts up to `ε` are small enough.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_risingSide`, `isLocal_risingSide`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value Local.Index)
open CobordismLow.Slices (IsRegular middle)
open CobordismLow.DimensionOne (pullField pullFamily pullPoint gapBump)
open CobordismLow.Generic (Move IsChartBound)
open CobordismProgram.Excision
open CobordismGeneral.Slices (lastTimes straightTime straightGrid rate bottom top straightTime_last
  straightTime_castSucc straightGrid_castSucc straightGrid_last width_pos bottom_lt_top)
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {U : Set (Fin 2 → ℝ)} {hU : IsOpen U} {m N : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory}
  {x : StructuredFamily (fieldStructure (frameType 2 2)) m k b}

/-- A pullback of a crossed surface is crossed. -/
theorem isAdmissible_pullField (hx : IsAdmissible (crossingSide hU) x)
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)) :
    IsAdmissible (crossingSide hU) (pullField u x) :=
  hx.piece_top (CobordismLow.Stage.isPiece_pullField 2 x u)

variable (x) in
/-- **The deformation.** The family straightened to the stage and tilted by the amount there. -/
def risingSweep (hx : IsAdmissible (crossingSide hU) x) (hN : IsChartBound x.family (N + 1))
    (ε : ℝ) (w : C(Canon.TopologicalSimplex a.len, I × Canon.TopologicalSimplex b.len)) :
    StructuredFamily (fieldStructure (frameType 2 2)) m k a :=
  Move.moveField
    (straightenFrames (pullField (ContinuousMap.snd.comp w) x)
      (isRegular_of_isAdmissible (isAdmissible_pullField hx _)) (ContinuousMap.fst.comp w))
    (fits_tiltMove (x.family.intervals 0) N ε w
      (isChartBound_straightenFrames _ _ _ (hN.pull _)))

/-- The first times of a frame at a stage of straightening with rate `r`. -/
def straightenedRow (v : Fin 2 → Ambient 2) (r : ℝ) : Fin 2 → ℝ :=
  timesRow 0 v + ((r - 1) * (lastTimes v ⬝ᵥ timesRow 0 v) / (lastTimes v ⬝ᵥ lastTimes v)) •
    lastTimes v

/-- The first coordinates of a frame at a stage of straightening with rate `r`. -/
def straightenedDiff (v : Fin 2 → Ambient 2) (r : ℝ) : Fin 2 → ℝ :=
  wallDiff v + ((r - 1) * (lastTimes v ⬝ᵥ wallDiff v) / (lastTimes v ⬝ᵥ lastTimes v)) •
    lastTimes v

/-- The first coordinates of a straightened frame tilted by `A`, where the arctangent and its
derivative are `g` and `g'` and the bump and its derivative are `φ` and `φ'`. -/
def tiltedDiff (v : Fin 2 → Ambient 2) (r A g g' φ φ' : ℝ) : Fin 2 → ℝ :=
  straightenedDiff v r + A • ((g' * φ) • lastTimes v + (g * φ') • straightenedRow v r)

/-- The rise after straightening and tilting. -/
theorem planeDet_tiltedDiff {v : Fin 2 → Ambient 2} (hv : lastTimes v ≠ 0) (r A g g' φ φ' : ℝ) :
    planeDet (straightenedRow v r) (tiltedDiff v r A g g' φ φ') =
      r * planeDet (timesRow 0 v) (wallDiff v) +
        A * (g' * φ) * planeDet (timesRow 0 v) (lastTimes v) := by
  have e₁ := planeDet_shrink (x := timesRow 0 v) (y := wallDiff v) hv r
  have e₂ : planeDet (straightenedRow v r) (lastTimes v) =
      planeDet (timesRow 0 v) (lastTimes v) := planeDet_add_smul _ _ _
  rw [← e₁, ← e₂]
  simp only [tiltedDiff, straightenedDiff, straightenedRow, planeDet, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- A point of the deformation and the point of the family it comes from. -/
structure SweepPoint (hx : IsAdmissible (crossingSide hU) x) (hN : IsChartBound x.family (N + 1))
    (ε : ℝ) (w : C(Canon.TopologicalSimplex a.len, I × Canon.TopologicalSimplex b.len))
    (p : (risingSweep x hx hN ε w).family.total) (p₀ : x.family.total) (r : ℝ) : Prop where
  /-- The parameters correspond. -/
  param_eq : p₀.1.2 = (w p.1.2).2
  /-- The first times agree. -/
  time_eq : p₀.1.1.2 0 = p.1.1.2 0
  /-- The first coordinate is tilted. -/
  wallCoord_eq : wallCoord p.1.1 = wallCoord p₀.1.1 + tiltAmount ε (w p.1.2).1 *
    (Real.arctan (p.1.1.2 1) * gapBump (x.family.intervals 0) (p₀.1.1.2 0, p₀.1.2))
  /-- The last times are kept. -/
  lastTimes_eq : lastTimes (Opens.value (risingSweep x hx hN ε w) p) =
    lastTimes (Opens.value x p₀)
  /-- The first times are straightened. -/
  timesRow_eq : timesRow 0 (Opens.value (risingSweep x hx hN ε w) p) =
    straightenedRow (Opens.value x p₀) r
  /-- The first coordinates are straightened and tilted. -/
  wallDiff_eq : wallDiff (Opens.value (risingSweep x hx hN ε w) p) =
    tiltedDiff (Opens.value x p₀) r (tiltAmount ε (w p.1.2).1) (Real.arctan (p.1.1.2 1))
      (1 / (1 + p.1.1.2 1 ^ 2)) (gapBump (x.family.intervals 0) (p₀.1.1.2 0, p₀.1.2))
      (deriv (fun t ↦ gapBump (x.family.intervals 0) (t, p₀.1.2)) (p₀.1.1.2 0))
  /-- The rate lies in the unit interval. -/
  rate_mem : r ∈ Icc (0 : ℝ) 1
  /-- It is positive before the last stage. -/
  rate_pos : ((w p.1.2).1 : ℝ) < 1 → 0 < r
  /-- It vanishes at the last stage. -/
  rate_eq_zero : ((w p.1.2).1 : ℝ) = 1 → r = 0
  /-- From the middle of the way on the point comes from the middle half of the box. -/
  time_mem : (1 / 2 : ℝ) ≤ (w p.1.2).1 →
    |p₀.1.1.2 1 - middle x.family.intervals p₀.1.2| ≤
      (top x.family.intervals p₀.1.2 - bottom x.family.intervals p₀.1.2) / 4

/-- From the middle of the way on the straightened time lies in the middle half. -/
theorem abs_straightTime_sub_middle {l : ℕ} (J : IntervalGrid k l)
    (u : C(Canon.TopologicalSimplex l, I)) {y : (Fin 2 → ℝ) × Canon.TopologicalSimplex l}
    (hy : y ∈ (straightGrid J u).box) (hu : (1 / 2 : ℝ) ≤ u y.2) :
    |straightTime J u y (Fin.last 1) - middle J y.2| ≤ (top J y.2 - bottom J y.2) / 4 := by
  have h := hy (Fin.last 1)
  rw [straightGrid_last] at h
  obtain ⟨hlo, hhi⟩ := h
  simp only [IntervalFamily.combine, CobordismLow.Slices.unitIntervals] at hlo hhi
  change (1 - (u y.2 : ℝ)) * bottom J y.2 + _ < _ at hlo
  change _ < (1 - (u y.2 : ℝ)) * top J y.2 + _ at hhi
  have hlt := bottom_lt_top J y.2
  have hm : middle J y.2 = (bottom J y.2 + top J y.2) / 2 := rfl
  have hr : rate J u y.2 * ((1 - (u y.2 : ℝ)) * (top J y.2 - bottom J y.2) + u y.2) =
      (1 - (u y.2 : ℝ)) * (top J y.2 - bottom J y.2) := div_mul_cancel₀ _ (width_pos J u y.2).ne'
  have hr0 := (rate_mem_Icc J u y.2).1
  rw [straightTime_last, CobordismGeneral.Slices.offset, abs_le]
  obtain ⟨h₀, h₁⟩ := (u y.2).2
  constructor <;> nlinarith

/-- Every point of the deformation comes from a point of the family. -/
theorem exists_sweepPoint (hx : IsAdmissible (crossingSide hU) x)
    (hN : IsChartBound x.family (N + 1)) (ε : ℝ)
    (w : C(Canon.TopologicalSimplex a.len, I × Canon.TopologicalSimplex b.len))
    (p : (risingSweep x hx hN ε w).family.total) :
    ∃ p₀ r, SweepPoint hx hN ε w p p₀ r := by
  let s : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len) :=
    ContinuousMap.snd.comp w
  let u : C(Canon.TopologicalSimplex a.len, I) := ContinuousMap.fst.comp w
  let y := pullField s x
  have hy : IsRegular y.family := isRegular_of_isAdmissible (isAdmissible_pullField hx s)
  let T := straightenFrames y hy u
  let F := (tiltMove (x.family.intervals 0) N ε).pull w
  have hF : F.Fits T.1 := fits_tiltMove _ N ε w (isChartBound_straightenFrames _ _ _ (hN.pull _))
  let q : T.family.total := hF.oldPoint p
  have hq : F.apply q.1 = p.1 := F.homeo.apply_symm_apply p.1
  have hq2 : q.1.2 = p.1.2 := (congrArg Prod.snd hq :)
  have hqt : q.1.1.2 = p.1.1.2 := (time_tiltMove _ N ε w q.1).symm.trans (congrArg (·.1.2) hq)
  let q₀ : y.family.total := ⟨_, timePoint_mem_of_straightenFrames y hy u q⟩
  let p₀ : x.family.total := pullPoint s x.family q₀
  let v := Opens.value x p₀
  have hb : lastTimes v ≠ 0 := lastTimes_ne_zero_of_planeDet_pos (hx.1 p₀).1.1
  have hs : SurjectsOntoTimesFrom (Submodule.span ℝ (range v)) (Fin.last 1) := by
    have e := ((toFraming y).str : Framing (toFraming y).family.total).span_eq q₀
    change Submodule.span ℝ (range v) = _ at e
    rw [e]
    exact hy q₀.1 q₀.2
  set r := rate y.family.intervals u q.1.2 with hr
  have hT : Opens.value T q =
      upperFrame (straightTime y.family.intervals u) (Fin.last 1) v (timeParam q.1) :=
    value_straightenFrames y hy u q
  obtain ⟨hTb, hTd⟩ := upperFrame_straightTime_pair y.family.intervals u hb hs (timeParam q.1)
  have hTa := timesRow_zero_straightened y.family.intervals u hb hs (timeParam q.1)
  rw [← hT] at hTb hTd hTa
  have hp : Opens.value (risingSweep x hx hN ε w) p = F.tangentMap q.1 ∘ Opens.value T q := rfl
  have hkeep : ∀ i j, (F.tangentMap q.1 (Opens.value T q j)).2 i = (Opens.value T q j).2 i :=
    fun i j ↦ congrFun (time_tangentMap_tiltMove _ N ε w q.1 _) i
  have ht0 : p₀.1.1.2 0 = p.1.1.2 0 := by
    rw [← hqt]
    exact straightTime_castSucc y.family.intervals u (timeParam q.1) 0
  have hp₀ : p₀.1.2 = (w p.1.2).2 := by
    rw [← hq2]
    rfl
  refine ⟨p₀, r, hp₀, ht0, ?_, ?_, ?_, ?_, rate_mem_Icc _ _ _, fun hlt ↦ ?_, fun he ↦ ?_,
    fun hle ↦ ?_⟩
  · conv_lhs => rw [← hq]
    rw [wallCoord_tiltMove, hq2, hqt, ht0, hp₀]
    rfl
  · rw [hp]
    refine Eq.trans (funext fun j ↦ hkeep _ j) ?_
    exact hTb
  · rw [hp]
    exact Eq.trans (funext fun j ↦ hkeep _ j) hTa
  · rw [hp]
    refine (wallDiff_tiltMove _ N ε w q.1 _).trans ?_
    rw [hTb, hTd, hTa, hq2, hqt, ht0, hp₀]
    rfl
  · have hlt' : (u q.1.2 : ℝ) < 1 := by rw [hq2]; exact hlt
    exact div_pos (mul_pos (by linarith) (sub_pos.2 (bottom_lt_top _ _)))
      (width_pos y.family.intervals u q.1.2)
  · have he' : (u q.1.2 : ℝ) = 1 := by rw [hq2]; exact he
    simp [hr, rate, he']
  · have hqb : timeParam q.1 ∈ (straightGrid y.family.intervals u).box :=
      T.family.isBordismFamily_total.mem_box q.1 q.2
    refine le_of_eq_of_le ?_ (abs_straightTime_sub_middle y.family.intervals u hqb
      (show (1 / 2 : ℝ) ≤ (w q.1.2).1 by rw [hq2]; exact hle))
    rfl

/-- Tilts up to `ε` keep the walls crossed at the points over the gaps of the first time in the
middle half of the box, and over `B` they make wall points only of rising ones. -/
def IsTiltBound (x : StructuredFamily (fieldStructure (frameType 2 2)) m k b)
    (B : Set (Canon.TopologicalSimplex b.len)) (ε : ℝ) : Prop :=
  ∀ p : x.family.total,
    p.1.1.2 0 ∈ Ioo ((x.family.intervals 0).hi 0 p.1.2)
      ((x.family.intervals 0).lo (Fin.last _) p.1.2) →
    |p.1.1.2 1 - middle x.family.intervals p.1.2| ≤
      (top x.family.intervals p.1.2 - bottom x.family.intervals p.1.2) / 4 →
    ∀ r g g' A : ℝ, r ∈ Icc (0 : ℝ) 1 → g ∈ Icc (-2 : ℝ) 2 → g' ∈ Icc (0 : ℝ) 1 →
      A ∈ Icc 0 ε →
      wallCoord p.1.1 + A * (g * gapBump (x.family.intervals 0) (p.1.1.2 0, p.1.2)) = 0 →
      IsRegularPair (lastTimes (Opens.value x p))
          (tiltedDiff (Opens.value x p) r A g g'
            (gapBump (x.family.intervals 0) (p.1.1.2 0, p.1.2))
            (deriv (fun t ↦ gapBump (x.family.intervals 0) (t, p.1.2)) (p.1.1.2 0))) ∧
        (p.1.2 ∈ B → 0 < planeDet (timesRow 0 (Opens.value x p)) (wallDiff (Opens.value x p)))

/-- **A bound on tilting.** Over a compact part of the family, small tilts keep the walls crossed,
and over a closed set of parameters with rising walls they come only from points that rise. -/
theorem exists_tiltBound (hx : IsAdmissible (crossingSide hU) x)
    {B : Set (Canon.TopologicalSimplex b.len)} (hB : IsClosed B)
    (hrise : ∀ p : x.family.total, p.1.2 ∈ B → risingPoint x p) :
    ∃ ε > 0, IsTiltBound x B ε := by
  set J := x.family.intervals
  have : CompactSpace (Canon.TopologicalSimplex b.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (b.len + 1)))
  obtain ⟨K, hK, hKbox, hKmem⟩ := CobordismLow.DimensionOne.exists_isCompact_band (J 0)
  -- the part of the box
  let f : (ℝ × Canon.TopologicalSimplex b.len) × ℝ →
      (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len := fun z ↦
    (![z.1.1, middle J z.1.2 + z.2 * (top J z.1.2 - bottom J z.1.2)], z.1.2)
  have hf : Continuous f := by
    have h₁ : Continuous (bottom J) := (J _).continuous_lo 0
    have h₂ : Continuous (top J) := (J _).continuous_hi _
    have h₃ : Continuous (middle J) := CobordismLow.Slices.continuous_middle J
    refine (continuous_pi (Fin.forall_fin_two.2 ⟨continuous_fst.fst, ?_⟩)).prodMk
      continuous_fst.snd
    exact (h₃.comp continuous_fst.snd).add (continuous_snd.mul
      ((h₂.comp continuous_fst.snd).sub (h₁.comp continuous_fst.snd)))
  let L := f '' (K ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4))
  have hL : IsCompact L := (hK.prod isCompact_Icc).image hf
  have hLbox : L ⊆ J.box := by
    rintro _ ⟨⟨⟨t, s⟩, c⟩, ⟨ht, hc⟩, rfl⟩
    refine Fin.forall_fin_two.2 ⟨hKbox _ ht, ?_⟩
    have hlt := bottom_lt_top J s
    have hm : middle J s = (bottom J s + top J s) / 2 := rfl
    change middle J s + c * (top J s - bottom J s) ∈ Ioo (bottom J s) (top J s)
    constructor <;> nlinarith [hc.1, hc.2]
  let C : Set x.family.total := {p | timeParam p.1 ∈ L}
  have hC : IsCompact C := by
    rw [Subtype.isCompact_iff]
    convert x.family.isBordismFamily_total.proper L hL hLbox using 1
    ext p
    exact ⟨fun ⟨q, hq, he⟩ ↦ he ▸ ⟨q.2, hq⟩, fun hp ↦ ⟨⟨p, hp.1⟩, hp.2, rfl⟩⟩
  -- the open condition
  let φ : x.family.total → ℝ := fun p ↦ gapBump (J 0) (p.1.1.2 0, p.1.2)
  let φ' : x.family.total → ℝ := fun p ↦
    deriv (fun t ↦ gapBump (J 0) (t, p.1.2)) (p.1.1.2 0)
  let v : x.family.total → Fin 2 → Ambient 2 := Opens.value x
  have hcv : Continuous v :=
    (x.str : TangentField (frameType 2 2) x.family.total).continuous_value
  have hb : ∀ p, lastTimes (v p) ≠ 0 := fun p ↦
    lastTimes_ne_zero_of_planeDet_pos (hx.1 p).1.1
  have hcb : Continuous fun p ↦ lastTimes (v p) := (continuous_timesRow (Fin.last 1)).comp hcv
  have hct : Continuous fun p : x.family.total ↦ (p.1.1.2 0, p.1.2) := by fun_prop
  have hcφ : Continuous φ := (CobordismLow.DimensionOne.continuous_gapBump _).comp hct
  have hcφ' : Continuous φ' :=
    (CobordismLow.DimensionOne.continuous_deriv_gapBump (J 0)).comp hct
  let Z := (x.family.total × ℝ × ℝ × ℝ) × ℝ
  have hrow : ∀ z : x.family.total × ℝ × ℝ × ℝ,
      lastTimes (v z.1) ⬝ᵥ lastTimes (v z.1) ≠ 0 := fun z h ↦
    hb z.1 (dotProduct_self_eq_zero.1 h)
  have hshrink : ∀ ρ : x.family.total → Fin 2 → ℝ, Continuous ρ →
      Continuous fun z : Z ↦ ρ z.1.1 + ((z.1.2.1 - 1) * (lastTimes (v z.1.1) ⬝ᵥ ρ z.1.1) /
        (lastTimes (v z.1.1) ⬝ᵥ lastTimes (v z.1.1))) • lastTimes (v z.1.1) := fun ρ hρ ↦ by
    have h₁ := hρ.comp (continuous_fst.fst : Continuous fun z : Z ↦ z.1.1)
    have h₂ := hcb.comp (continuous_fst.fst : Continuous fun z : Z ↦ z.1.1)
    exact h₁.add (((((continuous_fst.snd.fst).sub continuous_const).mul
      (h₂.dotProduct h₁)).div (h₂.dotProduct h₂) fun z ↦ hrow z.1).smul h₂)
  have hrowc : Continuous fun z : Z ↦ straightenedRow (v z.1.1) z.1.2.1 :=
    hshrink _ ((continuous_timesRow 0).comp hcv)
  have hdiffc : Continuous fun z : Z ↦
      tiltedDiff (v z.1.1) z.1.2.1 z.2 z.1.2.2.1 z.1.2.2.2 (φ z.1.1) (φ' z.1.1) :=
    (hshrink _ (continuous_wallDiff.comp hcv)).add (continuous_snd.smul
      (((continuous_fst.snd.snd.snd).mul (hcφ.comp continuous_fst.fst)).smul
        (hcb.comp continuous_fst.fst) |>.add
      (((continuous_fst.snd.snd.fst).mul (hcφ'.comp continuous_fst.fst)).smul hrowc)))
  let G : Set Z := {z | wallCoord z.1.1.1.1 + z.2 * (z.1.2.2.1 * φ z.1.1) = 0 →
    IsRegularPair (lastTimes (v z.1.1))
        (tiltedDiff (v z.1.1) z.1.2.1 z.2 z.1.2.2.1 z.1.2.2.2 (φ z.1.1) (φ' z.1.1)) ∧
      (z.1.1.1.2 ∈ B → 0 < planeDet (timesRow 0 (v z.1.1)) (wallDiff (v z.1.1)))}
  have hG : IsOpen G := by
    refine isOpen_setOf_imp ?_ (IsOpen.inter ?_ ?_)
    · exact (continuous_wallCoord.comp (continuous_fst.fst.subtype_val.fst)).add
        (continuous_snd.mul (continuous_fst.snd.snd.fst.mul (hcφ.comp continuous_fst.fst)))
    · exact isOpen_setOf_isRegularPair.preimage ((hcb.comp continuous_fst.fst).prodMk hdiffc)
    · simp only [imp_iff_not_or]
      exact (hB.preimage (continuous_snd.comp continuous_subtype_val |>.comp
        continuous_fst.fst)).isOpen_compl.union (isOpen_lt continuous_const
          (continuous_planeDet.comp ((((continuous_timesRow 0).comp hcv).prodMk
            (continuous_wallDiff.comp hcv)).comp continuous_fst.fst)))
  let S : Set (x.family.total × ℝ × ℝ × ℝ) :=
    C ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1
  have hS : IsCompact S := hC.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hsub : S ×ˢ ({0} : Set ℝ) ⊆ G := by
    rintro ⟨z, A⟩ ⟨⟨-, hr, -⟩, rfl : A = 0⟩ h0
    have h0' : wallCoord z.1.1.1 = 0 := by simpa using h0
    refine ⟨?_, fun hzB ↦ hrise z.1 hzB h0'⟩
    simpa [tiltedDiff, straightenedDiff] using
      ((hx.1 z.1).2 h0').shrink hr
  obtain ⟨P, Q, -, hQ, hSP, h0Q, hPQ⟩ := generalized_tube_lemma hS isCompact_singleton hG hsub
  obtain ⟨ε, hε, hεQ⟩ := Metric.isOpen_iff.1 hQ 0 (h0Q rfl)
  refine ⟨ε / 2, half_pos hε, fun p ht₀ ht₁ r g g' A hr hg hg' hA ↦ ?_⟩
  refine fun h0 ↦ hPQ (mk_mem_prod (hSP (show (p, r, g, g') ∈ S from ⟨?_, hr, hg, hg'⟩))
    (hεQ (a := A) ?_)) h0
  · have hw : 0 < top J p.1.2 - bottom J p.1.2 := sub_pos.2 (bottom_lt_top J p.1.2)
    refine ⟨((p.1.1.2 0, p.1.2),
      (p.1.1.2 1 - middle J p.1.2) / (top J p.1.2 - bottom J p.1.2)),
      ⟨hKmem _ _ ht₀, abs_le.1 ?_⟩, Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)) rfl⟩
    · rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
      linarith
    · simp [f, timeParam, div_mul_cancel₀ _ hw.ne']
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hA.1]
    linarith [hA.2]

/-- Over an interval of the first time the bump vanishes, and outside those it is positive. -/
theorem gapBump_pos_of_notMem {l : ℕ} (J : IntervalGrid k l) {t : Fin 2 → ℝ}
    {s : Canon.TopologicalSimplex l} (ht : (t, s) ∈ J.box)
    (h : ∀ j, t 0 ∉ Icc ((J 0).lo j s) ((J 0).hi j s)) :
    t 0 ∈ Ioo ((J 0).hi 0 s) ((J 0).lo (Fin.last _) s) ∧ 0 < gapBump (J 0) (t 0, s) := by
  have h₀ := h 0
  have h₁ := h (Fin.last _)
  obtain ⟨hlo, hhi⟩ := ht 0
  have hmem : t 0 ∈ Ioo ((J 0).hi 0 s) ((J 0).lo (Fin.last _) s) :=
    ⟨not_le.1 fun e ↦ h₀ ⟨hlo.le, e⟩, not_le.1 fun e ↦ h₁ ⟨e, hhi.le⟩⟩
  exact ⟨hmem, CobordismLow.DimensionOne.gapBump_pos _ hmem h⟩

variable (hx : IsAdmissible (crossingSide hU) x) (hN : IsChartBound x.family (N + 1)) {ε : ℝ}
  (hε : 0 < ε) {B : Set (Canon.TopologicalSimplex b.len)}
  (hbound : IsTiltBound x B ε)
  (hrise : ∀ p : x.family.total, p.1.2 ∈ B → risingPoint x p)
  (w : C(Canon.TopologicalSimplex a.len, I × Canon.TopologicalSimplex b.len))

/-- On the wall of the deformation the first time lies over no cut. -/
theorem notMem_of_mem_wall {p : (risingSweep x hx hN ε w).family.total} {p₀ : x.family.total}
    {r : ℝ} (h : SweepPoint hx hN ε w p p₀ r) (h0 : wallCoord p.1.1 = 0) (j : Fin (k 0 + 1)) :
    p₀.1.1.2 0 ∉ Icc ((x.family.intervals 0).lo j p₀.1.2) ((x.family.intervals 0).hi j p₀.1.2) :=
  fun hj ↦ hx.2 0 j p₀ hj rfl (by
    have := h.wallCoord_eq
    rw [h0, CobordismLow.DimensionOne.gapBump_eq_zero _ (Or.inr ⟨j, hj⟩), mul_zero, mul_zero,
      add_zero] at this
    exact this.symm)

include hε hbound in
/-- The deformation stays among the crossed surfaces. -/
theorem isAdmissible_risingSweep : IsAdmissible (crossingSide hU) (risingSweep x hx hN ε w) := by
  refine ⟨fun p ↦ ?_, fun i j p hp hi h0 ↦ ?_⟩ <;>
    obtain ⟨p₀, r, h⟩ := exists_sweepPoint hx hN ε w p
  · refine ⟨?_, fun h0 ↦ ?_⟩
    · rw [h.lastTimes_eq, h.timesRow_eq]
      exact ⟨(hx.1 p₀).1.1.trans_eq (planeDet_add_smul _ _ _).symm, (hx.1 p₀).1.2⟩
    · rw [h.lastTimes_eq, h.wallDiff_eq]
      have hw := h.wallCoord_eq
      rw [show wallCoord p.1.1 = 0 from h0] at hw
      rcases le_total (1 / 2 : ℝ) (w p.1.2).1 with hu | hu
      · exact (hbound p₀ (gapBump_pos_of_notMem x.family.intervals
            (x.family.isBordismFamily_total.mem_box p₀.1 p₀.2)
            (notMem_of_mem_wall hx hN w h h0)).1 (h.time_mem hu) r _ _ _ h.rate_mem
          ⟨by linarith [Real.neg_pi_div_two_lt_arctan (p.1.1.2 1), Real.pi_le_four],
            by linarith [Real.arctan_lt_pi_div_two (p.1.1.2 1), Real.pi_le_four]⟩
          ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [sq_nonneg (p.1.1.2 1)])⟩
          (tiltAmount_mem_Icc hε.le _) hw.symm).1
      · have hA : tiltAmount ε (w p.1.2).1 = 0 := by
          rw [tiltAmount, max_eq_left (by linarith), mul_zero]
        rw [hA, zero_mul, add_zero] at hw
        simpa [hA, tiltedDiff, straightenedDiff] using ((hx.1 p₀).2 hw.symm).shrink h.rate_mem
  · obtain rfl := hi
    refine notMem_of_mem_wall hx hN w h h0 j ?_
    change p.1.1.2 0 ∈ Icc ((straightGrid (pullFamily (ContinuousMap.snd.comp w) x.family).intervals
      (ContinuousMap.fst.comp w) (Fin.castSucc 0)).lo j p.1.2) ((straightGrid (pullFamily
        (ContinuousMap.snd.comp w) x.family).intervals (ContinuousMap.fst.comp w)
          (Fin.castSucc 0)).hi j p.1.2) at hp
    rw [straightGrid_castSucc] at hp
    rw [h.time_eq, h.param_eq]
    exact hp

include hε hbound hrise in
/-- At the last stage and over rising parameters the deformed walls rise. -/
theorem isAdmissible_risingSweep_rising (hw : ∀ s, (w s).1 = 1 ∨ (w s).2 ∈ B) :
    IsAdmissible (risingSide hU) (risingSweep x hx hN ε w) := by
  have hadm := isAdmissible_risingSweep hx hN hε hbound w
  refine ⟨fun p ↦ ⟨hadm.1 p, fun h0 ↦ ?_⟩, hadm.2⟩
  obtain ⟨p₀, r, h⟩ := exists_sweepPoint hx hN ε w p
  rw [h.timesRow_eq, h.wallDiff_eq,
    planeDet_tiltedDiff (lastTimes_ne_zero_of_planeDet_pos (hx.1 p₀).1.1)]
  have hdet := (hx.1 p₀).1.1
  obtain ⟨-, hφ⟩ := gapBump_pos_of_notMem x.family.intervals
    (x.family.isBordismFamily_total.mem_box p₀.1 p₀.2) (notMem_of_mem_wall hx hN w h h0)
  have hg' : 0 < 1 / (1 + p.1.1.2 1 ^ 2) * gapBump (x.family.intervals 0)
      (p₀.1.1.2 0, p₀.1.2) := mul_pos (by positivity) hφ
  have hA := (tiltAmount_mem_Icc hε.le (w p.1.2).1).1
  rcases hw p.1.2 with h₁ | h₁
  · have hA₁ : tiltAmount ε (w p.1.2).1 = ε := by
      rw [tiltAmount, h₁]
      norm_num
    have hκ : r * planeDet (timesRow 0 (Opens.value x p₀)) (wallDiff (Opens.value x p₀)) = 0 := by
      rw [h.rate_eq_zero (congrArg Subtype.val h₁), zero_mul]
    rw [hκ, zero_add, hA₁]
    positivity
  · have hw0 := h.wallCoord_eq
    rw [show wallCoord p.1.1 = 0 from h0] at hw0
    have hB : p₀.1.2 ∈ B := h.param_eq ▸ h₁
    have hκ : 0 < planeDet (timesRow 0 (Opens.value x p₀)) (wallDiff (Opens.value x p₀)) := by
      rcases le_total (1 / 2 : ℝ) (w p.1.2).1 with hu | hu
      · exact (hbound p₀ (gapBump_pos_of_notMem x.family.intervals
            (x.family.isBordismFamily_total.mem_box p₀.1 p₀.2)
            (notMem_of_mem_wall hx hN w h h0)).1 (h.time_mem hu) r _ _ _ h.rate_mem
          ⟨by linarith [Real.neg_pi_div_two_lt_arctan (p.1.1.2 1), Real.pi_le_four],
            by linarith [Real.arctan_lt_pi_div_two (p.1.1.2 1), Real.pi_le_four]⟩
          ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [sq_nonneg (p.1.1.2 1)])⟩
          (tiltAmount_mem_Icc hε.le _) hw0.symm).2 hB
      · have hA₀ : tiltAmount ε (w p.1.2).1 = 0 := by
          rw [tiltAmount, max_eq_left (by linarith), mul_zero]
        rw [hA₀, zero_mul, add_zero] at hw0
        exact hrise p₀ hB hw0.symm
    rcases eq_or_lt_of_le (w p.1.2).1.2.2 with hu | hu
    · have hA₁ : tiltAmount ε (w p.1.2).1 = ε := by
        rw [tiltAmount, hu]
        norm_num
      rw [hA₁]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h.rate_mem.1 hκ.le) (by positivity)
    · exact add_pos_of_pos_of_nonneg (mul_pos (h.rate_pos hu) hκ) (by positivity)

section Natural

variable {c : SimplexCategory}

/-- Straightened families of equal families are equal. -/
theorem straightenFrames_congr {y z : StructuredFamily (fieldStructure (frameType 2 2)) m k c}
    (e : y = z) (hy : IsRegular y.family) (hz : IsRegular z.family)
    (u : C(Canon.TopologicalSimplex c.len, I)) :
    straightenFrames y hy u = straightenFrames z hz u := by
  subst e
  rfl

/-- Moved families of equal families are equal. -/
theorem moveField_congr {y z : StructuredFamily (fieldStructure (frameType 2 2)) m k c} (e : y = z)
    {F : Move 2 N (Canon.TopologicalSimplex c.len)} (hy : F.Fits y.1) (hz : F.Fits z.1) :
    Move.moveField y hy = Move.moveField z hz := by
  subst e
  rfl

variable (hx : IsAdmissible (crossingSide hU) x) (hN : IsChartBound x.family (N + 1)) (ε : ℝ)

/-- The deformation is natural in simplices. -/
theorem pullField_risingSweep
    (w : C(Canon.TopologicalSimplex a.len, I × Canon.TopologicalSimplex b.len)) (f : c ⟶ a) :
    pullField (Canon.TopologicalSimplex.map f) (risingSweep x hx hN ε w) =
      risingSweep x hx hN ε (w.comp (Canon.TopologicalSimplex.map f)) := by
  rw [risingSweep, CobordismLow.Generic.pullField_moveField]
  refine moveField_congr ?_ _ _
  rw [CobordismLow.DimensionOne.pullField_map, straightenFrames_reindex]
  exact straightenFrames_congr (CobordismLow.DimensionOne.pullField_map f _).symm _ _ _

/-- The deformation starts at the family. -/
theorem risingSweep_zero
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)) :
    risingSweep x hx hN ε ((ContinuousMap.const _ (0 : I)).prodMk u) = pullField u x := by
  refine (CobordismLow.Generic.moveField_eq_self _ _ fun q ↦ ?_).trans
    (straightenFrames_eq_self _ _ _ fun _ ↦ rfl)
  simp [Move.pull, tiltMove, tiltChange, tiltAmount]

end Natural

/-- Rising is decided at each parameter. -/
theorem risingPoint_of_atParam (p : x.family.total)
    (h : IsAdmissible (risingSide hU) (CobordismLow.Generic.atParam x p.1.2)) :
    risingPoint x p := by
  have hmem : ((p.1.1, stdSimplex.vertex 0) : Point 2 0) ∈
      (CobordismLow.Generic.atParam x p.1.2).family.total := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    exact mem_iUnion.2 ⟨β, hβ⟩
  exact (isPointProperty_risingPoint.congr (CobordismLow.Tower.isAlikeAt_of_isPiece
    (CobordismLow.Stage.isPiece_pullField 0 x (ContinuousMap.const _ p.1.2)) ⟨_, hmem⟩)).1
      (h.1 ⟨_, hmem⟩).2

variable (hU) in
/-- **Walls crossed by the last time can be made to rise**, at every index. -/
theorem isWeakEquivalence_risingSide (d : Local.Index 2) :
    HigherCat.IsWeakEquivalence
      ((CobordismLow.Local.Sub.homOfLE (sideSub_risingSide_le hU)).app d) := by
  have := CobordismProgram.Strata.kanComplex_sideSub (crossingSide hU) d
  have := CobordismProgram.Strata.kanComplex_sideSub (risingSide hU) d
  refine (CobordismLow.Stage.fieldPullbacks
    (frameType 2 2)).isWeakEquivalence_homOfLE_of_deformations (sideSub_risingSide_le hU)
    (fun {_ _ _} u {_} h ↦ mem_pull_sideSub _ u h) fun {l} x hxS hx ↦ ?_
  let x' : StructuredFamily (fieldStructure (frameType 2 2)) _ _ ⦋l⦌ := x
  let B : Set (Canon.TopologicalSimplex l) := {s | ∃ i, s i = 0}
  have hB : IsClosed B := by
    rw [show B = ⋃ i, {s | s i = 0} by ext; simp [B]]
    exact isClosed_iUnion_of_finite fun i ↦ isClosed_eq
      ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have hrise : ∀ p : x'.family.total, p.1.2 ∈ B → risingPoint x' p := fun p hp ↦
    risingPoint_of_atParam p (CobordismProgram.Strata.atParam_mem_of_boundary
      (fun {_ _ _} u {_} h ↦ mem_pull_sideSub (risingSide hU) u h) x hx p.1.2 hp)
  obtain ⟨N, hN⟩ := CobordismLow.Generic.exists_isChartBound x'.family
  have hN' : IsChartBound x'.family (N + 1) := hN.mono (Nat.le_succ N)
  obtain ⟨ε, hε, hbound⟩ := exists_tiltBound hxS hB hrise
  refine ⟨fun {a} w ↦ risingSweep (a := ⦋a⦌) x' hxS hN' ε w,
    fun {a a'} α w ↦ ?_, fun u ↦ risingSweep_zero hxS hN' ε u,
    fun {a} w ↦ isAdmissible_risingSweep hxS hN' hε hbound w,
    fun {a} w hw ↦ isAdmissible_risingSweep_rising hxS hN' hε hbound hrise w hw⟩
  exact ((CobordismLow.Stage.fieldPullbacks (frameType 2 2)).pull_map α _).symm.trans
    (pullField_risingSweep hxS hN' ε w α)

variable (hU) in
/-- The rising surfaces include locally in the crossed ones. -/
theorem isLocal_risingSide :
    CobordismLow.Local.IsLocal (CobordismLow.Local.Sub.homOfLE (sideSub_risingSide_le hU)) :=
  CobordismLow.Local.isLocal_of_levelwise (isWeakEquivalence_risingSide hU)

end CobordismProgram.Walls
