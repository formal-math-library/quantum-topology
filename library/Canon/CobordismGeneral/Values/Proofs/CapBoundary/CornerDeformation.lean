import Canon.CobordismGeneral.Generation.Proofs.Models.BirthMap
import Canon.CobordismGeneral.Generation.Proofs.Models.Pair
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.CornerModels
import Canon.CobordismGeneral.Values.Proofs.Classes.FramingComponents
import Canon.CobordismGeneral.Assembly.Proofs.CornerPairs
import Canon.CobordismGeneral.Values.Proofs.Pairs.Homotopy
import Canon.CobordismGeneral.Values.Proofs.StepPath.PairEnd
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.CornerPath

/-!
# The standard cap moved to a round cap with a cut equator

In two stages the profile of the cap of a pair of indices zero and one becomes a parabola and
then, with the framing halved and the intervals moved, the profile of the paraboloid whose time
before the last is half its first coordinate.  The caps stay without critical points over the
boundary of the corner, so the pairs form passes along the stages.

## Main definitions

* `CobordismGeneral.Values.flattenProfile`, `roundProfile`, `roundGrid`, `roundFraming`: the data.
* `CobordismGeneral.Values.cornerModelPath`: the path of caps of such data.
* `CobordismGeneral.Values.roundCap`: the cap at the end.

## Main results

* `CobordismGeneral.Values.isCornerProfile_flatten`, `isCornerProfile_round`.
* `CobordismGeneral.Values.IsPairsForm.to_roundCap`: **pairs with the standard cap are pairs with
  the round cap.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix HigherCat Canon Canon.Bordism
open CobordismLow
open CobordismLow.Local (Index part part_mono Sub Sub.homOfLE insertParam pairIndex)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (regularSub)
open CobordismLow.Sites (pairGrid pairProfile intervalReading)
open CobordismGeneral.Generation
open CobordismGeneral.Assembly (frameCorner IsCornerPairsForm)
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismGeneral.Values

/-! ### The profiles and intervals -/

/-- The profile from the standard cubic to a parabola with the same minimum. -/
def flattenProfile (q : ℝ × I) : ℝ :=
  (1 - (q.2 : ℝ)) * pairProfile 0 q.1 + (q.2 : ℝ) * ((9 / 10 * q.1 - 9 / 10) ^ 2 - 1)

/-- The parabola moved to the one centred at zero. -/
def roundProfile (q : ℝ × I) : ℝ :=
  ((9 / 10 + 11 / 10 * (q.2 : ℝ)) * q.1 - 9 / 10 * (1 - (q.2 : ℝ))) ^ 2 - 1

/-- The standard cubic with its minimum fits the intervals of a pair through the first stage. -/
theorem isCornerProfile_flatten : IsCornerProfile (pairGrid I) flattenProfile where
  smooth := IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ℝ × ℝ ↦
      (1 - z.2) * pairProfile 0 z.1 + z.2 * ((9 / 10 * z.1 - 9 / 10) ^ 2 - 1))
    (by unfold pairProfile; fun_prop) continuous_subtype_val univ
  side s x hx X hX := by
    have hs := s.2
    change (1 / 8 : ℝ) ≤ flattenProfile (X, s)
    rcases hx with rfl | rfl
    · obtain ⟨a, b⟩ : X ∈ Icc (-5 / 8 : ℝ) (-3 / 8) := hX
      have h₁ : (1 / 8 : ℝ) ≤ pairProfile 0 X := by
        unfold pairProfile
        nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b), sq_nonneg X]
      have h₂ : (1 / 8 : ℝ) ≤ (9 / 10 * X - 9 / 10) ^ 2 - 1 := by nlinarith
      unfold flattenProfile
      nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hs.2),
        mul_le_mul_of_nonneg_left h₂ hs.1]
    · obtain ⟨a, b⟩ : X ∈ Icc (3 : ℝ) 4 := hX
      have h₁ : (1 / 8 : ℝ) ≤ pairProfile 0 X := by
        unfold pairProfile
        nlinarith [mul_le_mul a a (by norm_num) (by linarith)]
      have h₂ : (1 / 8 : ℝ) ≤ (9 / 10 * X - 9 / 10) ^ 2 - 1 := by nlinarith
      unfold flattenProfile
      nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hs.2),
        mul_le_mul_of_nonneg_left h₂ hs.1]
  middle s X hX := by
    have hs := s.2
    obtain ⟨a, b⟩ : X ∈ Icc (-1 / 32 : ℝ) (-1 / 64) := hX
    change flattenProfile (X, s) ≤ (1 / 16 : ℝ)
    have h₁ : pairProfile 0 X ≤ 1 / 16 := by
      unfold pairProfile
      nlinarith [sq_nonneg X, mul_nonneg (sub_nonneg.2 a) (sq_nonneg X),
        mul_nonneg (sub_nonneg.2 b) (sq_nonneg X)]
    have h₂ : (9 / 10 * X - 9 / 10) ^ 2 - 1 ≤ 1 / 16 := by nlinarith
    unfold flattenProfile
    nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hs.2),
      mul_le_mul_of_nonneg_left h₂ hs.1]
  critical s X hX hd := by
    have hs := s.2
    obtain ⟨a, -⟩ : X ∈ Ioo (-5 / 8 : ℝ) 4 := hX
    have e : HasDerivAt (fun t ↦ flattenProfile (t, s))
        ((X - 1) * ((1 - (s : ℝ)) * (3 / 2) * (X + 1) + (s : ℝ) * (81 / 50))) X := by
      have h₁ := (CobordismLow.Sites.hasDerivAt_pairProfile 0 X).const_mul (1 - (s : ℝ))
      have h₂ := (((((hasDerivAt_id X).const_mul (9 / 10 : ℝ)).sub_const (9 / 10)).pow 2).sub_const
        (1 : ℝ)).const_mul (s : ℝ)
      exact (h₁.fun_add h₂).congr_deriv (by simp; ring)
    rw [e.deriv] at hd
    have hpos : 0 < (1 - (s : ℝ)) * (3 / 2) * (X + 1) + (s : ℝ) * (81 / 50) := by
      obtain ⟨h₀, h₁⟩ := hs
      nlinarith [mul_nonneg (sub_nonneg.2 h₁) (show (0 : ℝ) ≤ X + 5 / 8 by linarith)]
    obtain rfl : X = 1 := by linarith [(mul_eq_zero.1 hd).resolve_right hpos.ne']
    unfold flattenProfile pairProfile
    ring
  bottom _ := by change (-2 : ℝ) < -1; norm_num
  top _ := by change (-1 : ℝ) < 1 / 16; norm_num

/-- The left ends of the intervals moving to those of the round cap. -/
def roundLo (s : ℝ) (r : Fin 2) : Fin ((pairIndex r).len + 1) → ℝ :=
  match r with
  | 0 => (![-4, -5 / 8 - 11 / 8 * s, -1 / 32 - 3 / 32 * s, 3 - 2 * s] : Fin 4 → ℝ)
  | 1 => (![-3, 1 / 16 - 9 / 16 * s, 2] : Fin 3 → ℝ)

/-- The right ends of the intervals moving to those of the round cap. -/
def roundHi (s : ℝ) (r : Fin 2) : Fin ((pairIndex r).len + 1) → ℝ :=
  match r with
  | 0 => (![-3, -3 / 8 - 5 / 8 * s, -1 / 64 + 9 / 64 * s, 4 - 2 * s] : Fin 4 → ℝ)
  | 1 => (![-2, 1 / 8 + 3 / 8 * s, 3] : Fin 3 → ℝ)

/-- **The intervals moving to those of the round cap.** -/
def roundGrid : MovingGrid I fun r ↦ (pairIndex r).len where
  lo r x := ⟨fun s ↦ roundLo s r x, by
    match r with
    | 0 => change Fin 4 at x; fin_cases x <;> simp [roundLo] <;> fun_prop
    | 1 => change Fin 3 at x; fin_cases x <;> simp [roundLo] <;> fun_prop⟩
  hi r x := ⟨fun s ↦ roundHi s r x, by
    match r with
    | 0 => change Fin 4 at x; fin_cases x <;> simp [roundHi] <;> fun_prop
    | 1 => change Fin 3 at x; fin_cases x <;> simp [roundHi] <;> fun_prop⟩
  lo_lt_hi r x s := by
    change roundLo s r x < roundHi s r x
    obtain ⟨h₀, h₁⟩ := s.2
    match r with
    | 0 => change Fin 4 at x; fin_cases x <;> simp [roundLo, roundHi] <;> linarith
    | 1 => change Fin 3 at x; fin_cases x <;> simp [roundLo, roundHi] <;> linarith
  monotone_lo r s := by
    obtain ⟨h₀, h₁⟩ := s.2
    match r with
    | 0 => exact CobordismLow.Sites.monotone_quad (by linarith) (by linarith) (by linarith)
    | 1 => exact CobordismLow.Sites.Exchange.monotone_triple (by linarith) (by linarith)
  monotone_hi r s := by
    obtain ⟨h₀, h₁⟩ := s.2
    match r with
    | 0 => exact CobordismLow.Sites.monotone_quad (by linarith) (by linarith) (by linarith)
    | 1 => exact CobordismLow.Sites.Exchange.monotone_triple (by linarith) (by linarith)

/-- The parabola fits the moving intervals. -/
theorem isCornerProfile_round : IsCornerProfile roundGrid roundProfile where
  smooth := IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ℝ × ℝ ↦ ((9 / 10 + 11 / 10 * z.2) * z.1 - 9 / 10 * (1 - z.2)) ^ 2 - 1)
    (by fun_prop) continuous_subtype_val univ
  side s x hx X hX := by
    obtain ⟨h₀, h₁⟩ := s.2
    change 1 / 8 + 3 / 8 * (s : ℝ) ≤ roundProfile (X, s)
    unfold roundProfile
    rcases hx with rfl | rfl
    · obtain ⟨a, b⟩ : X ∈ Icc (-5 / 8 - 11 / 8 * (s : ℝ)) (-3 / 8 - 5 / 8 * (s : ℝ)) := hX
      have : (1237 / 1000 : ℝ) ≤
          9 / 10 * (1 - (s : ℝ)) - (9 / 10 + 11 / 10 * (s : ℝ)) * X := by
        nlinarith [mul_le_mul_of_nonneg_left b
          (show (0 : ℝ) ≤ 9 / 10 + 11 / 10 * (s : ℝ) by linarith)]
      nlinarith
    · obtain ⟨a, b⟩ : X ∈ Icc (3 - 2 * (s : ℝ)) (4 - 2 * (s : ℝ)) := hX
      have : (9 / 5 : ℝ) ≤ (9 / 10 + 11 / 10 * (s : ℝ)) * X - 9 / 10 * (1 - (s : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left a
          (show (0 : ℝ) ≤ 9 / 10 + 11 / 10 * (s : ℝ) by linarith)]
      nlinarith
  middle s X hX := by
    obtain ⟨h₀, h₁⟩ := s.2
    obtain ⟨a, b⟩ : X ∈ Icc (-1 / 32 - 3 / 32 * (s : ℝ)) (-1 / 64 + 9 / 64 * (s : ℝ)) := hX
    change roundProfile (X, s) ≤ 1 / 16 - 9 / 16 * (s : ℝ)
    unfold roundProfile
    have hu : (9 / 10 + 11 / 10 * (s : ℝ)) * X - 9 / 10 * (1 - (s : ℝ)) ≤ 1 / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left b
        (show (0 : ℝ) ≤ 9 / 10 + 11 / 10 * (s : ℝ) by linarith)]
    have hl : -((1 - (s : ℝ)) * (24 / 25) + (s : ℝ) * (1 / 4)) ≤
        (9 / 10 + 11 / 10 * (s : ℝ)) * X - 9 / 10 * (1 - (s : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left a
        (show (0 : ℝ) ≤ 9 / 10 + 11 / 10 * (s : ℝ) by linarith)]
    have hw : (9 / 10 + 11 / 10 * (s : ℝ)) * X - 9 / 10 * (1 - (s : ℝ)) ≤
        (1 - (s : ℝ)) * (24 / 25) + (s : ℝ) * (1 / 4) := by linarith
    nlinarith [sq_le_sq' hl hw, mul_nonneg h₀ (sub_nonneg.2 h₁)]
  critical s X _ hd := by
    obtain ⟨h₀, h₁⟩ := s.2
    have e : HasDerivAt (fun t ↦ roundProfile (t, s))
        (2 * ((9 / 10 + 11 / 10 * (s : ℝ)) * X - 9 / 10 * (1 - (s : ℝ))) *
          (9 / 10 + 11 / 10 * (s : ℝ))) X :=
      (((((hasDerivAt_id X).const_mul (9 / 10 + 11 / 10 * (s : ℝ))).sub_const
        (9 / 10 * (1 - (s : ℝ)))).pow 2).sub_const (1 : ℝ)).congr_deriv (by simp)
    rw [e.deriv] at hd
    have hl : (0 : ℝ) < 9 / 10 + 11 / 10 * (s : ℝ) := by linarith
    have h0 : (9 / 10 + 11 / 10 * (s : ℝ)) * X - 9 / 10 * (1 - (s : ℝ)) = 0 := by
      linarith [(mul_eq_zero.1 hd).resolve_right hl.ne']
    change ((9 / 10 + 11 / 10 * (s : ℝ)) * X - 9 / 10 * (1 - (s : ℝ))) ^ 2 - 1 = -1
    rw [h0]
    norm_num
  bottom _ := by change (-2 : ℝ) < -1; norm_num
  top s := by
    change (-1 : ℝ) < 1 / 16 - 9 / 16 * (s : ℝ)
    linarith [s.2.2]

/-- The framing by the first vector, halved along the second stage. -/
def roundFraming (j : ℕ) : C(I, FramingSpace 1 (j + 2)) where
  toFun s := ⟨fun _ ↦ (1 - (s : ℝ) / 2) • (Pi.single 0 1 : Coord (j + 2)),
    LinearIndependent.of_subsingleton 0 (smul_ne_zero (by linarith [s.2.2] : _ ≠ (0 : ℝ))
      (by simp [funext_iff, Pi.single_apply]))⟩
  continuous_toFun := (continuous_pi fun _ ↦
    (continuous_const.sub (continuous_subtype_val.div_const 2)).smul continuous_const).subtype_mk _

/-! ### Models of births at one parameter -/

section Congr

variable {j kk : ℕ} {P P' : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace P']
  [T2Space P'] {B : C(P, FramingSpace kk (j + 2))} {B' : C(P', FramingSpace kk (j + 2))}
  {k : Fin (j + 2) → SimplexCategory} {D : MovingGrid P fun r ↦ (k r).len}
  {D' : MovingGrid P' fun r ↦ (k r).len} {μ : ℝ × P → ℝ} {μ' : ℝ × P' → ℝ}
  {X X' : Local.Diagram (j + 2)} {ρ : X ⟶ Local.corep (Index.mk 1 k)}
  {ρ' : X' ⟶ Local.corep (Index.mk 1 k)}
  {hρ : ∀ {c : Index (j + 2)} {l : SimplexCategoryᵒᵖ} (x : (X.obj c).obj l),
    IsBirthModel kk (faceGrid (k := k) D ((ρ.app c).app l x : Index.mk 1 k ⟶ c)) μ
      (colour (k := k) ((ρ.app c).app l x : Index.mk 1 k ⟶ c))}
  {hρ' : ∀ {c : Index (j + 2)} {l : SimplexCategoryᵒᵖ} (x : (X'.obj c).obj l),
    IsBirthModel kk (faceGrid (k := k) D' ((ρ'.app c).app l x : Index.mk 1 k ⟶ c)) μ'
      (colour (k := k) ((ρ'.app c).app l x : Index.mk 1 k ⟶ c))}
  {S S' : SSet.{0}} {Rd : DimensionOne.SimplexReading S P}
  {Rd' : DimensionOne.SimplexReading S' P'}

/-- **Maps of models of births agree at parameters with the same data.** -/
theorem insertParam_birthMap_congr (h1 : 1 ≤ kk) (h2 : kk ≤ j + 2) {φ : X ⟶ X'}
    (hφ : φ ≫ ρ' = ρ) {s : S _⦋0⦌} {s' : S' _⦋0⦌} {p : P} {p' : P'}
    (hs : Rd.read s = ContinuousMap.const _ p) (hs' : Rd'.read s' = ContinuousMap.const _ p')
    (hB : (B p).1 = (B' p').1) (hlo : ∀ r i, D.lo r i p = D'.lo r i p')
    (hhi : ∀ r i, D.hi r i p = D'.hi r i p') (hμ : ∀ x, μ (x, p) = μ' (x, p')) :
    insertParam X s ≫ birthMap B h1 h2 ρ hρ Rd =
      φ ≫ insertParam X' s' ≫ birthMap B' h1 h2 ρ' hρ' Rd' := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  have e : ((ρ'.app d).app l ((φ.app d).app l z) : Index.mk 1 k ⟶ d) =
      ((ρ.app d).app l z : Index.mk 1 k ⟶ d) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hφ d) l) z
  have hp : ∀ x, Rd.read (S.map (SimplexCategory.const l.unop ⦋0⦌ 0).op s) x = p := fun x ↦ by
    rw [Rd.read_map, hs]
    rfl
  have hp' : ∀ x, Rd'.read (S'.map (SimplexCategory.const l.unop ⦋0⦌ 0).op s') x = p' := fun x ↦ by
    rw [Rd'.read_map, hs']
    rfl
  refine IsProfileModel.family_congr ((hρ z).isProfileModel_standardFrame B h1 h2)
    (framingLabel B).continuous.continuousOn
    (Rd.read (S.map (SimplexCategory.const l.unop ⦋0⦌ 0).op s))
    ((hρ' ((φ.app d).app l z)).isProfileModel_standardFrame B' h1 h2)
    (framingLabel B').continuous.continuousOn
    (Rd'.read (S'.map (SimplexCategory.const l.unop ⦋0⦌ 0).op s'))
    ?_ ?_ (fun u x ↦ ?_) fun u x _ ↦ ⟨rfl, ?_⟩
  · rw [e]
  · refine funext fun r ↦ IntervalFamily.ext (funext fun i ↦ funext fun x ↦ ?_)
      (funext fun i ↦ funext fun x ↦ ?_)
    · change D.lo r _ (Rd.read _ x) = D'.lo r _ (Rd'.read _ x)
      rw [hp x, hp' x, e]
      exact hlo r _
    · change D.hi r _ (Rd.read _ x) = D'.hi r _ (Rd'.read _ x)
      rw [hp x, hp' x, e]
      exact hhi r _
  · have hr : timedRows B p = timedRows B' p' := congrArg timedRow hB
    have hf : modelForm B (kk - 1) p = modelForm B' (kk - 1) p' :=
      congrArg (modelBilin (kk - 1)) hB
    refine funext fun r ↦ ?_
    show profileTimes (timedRows B') _ _ (u, Rd'.read _ x) r =
      profileTimes (timedRows B) _ _ (u, Rd.read _ x) r
    cases r using Fin.lastCases with
    | last =>
      simp only [profileTimes_last, foldProfile]
      rw [hp x, hp' x, hμ, hr, hf]
    | cast r =>
      simp only [profileTimes_castSucc]
      rw [hp x, hp' x, hr]
  · change framingLabel B' (u, Rd'.read _ x) = framingLabel B (u, Rd.read _ x)
    rw [hp x, hp' x]
    funext i
    simp only [framingLabel, ContinuousMap.coe_mk, hB]

end Congr

/-! ### The path of caps -/

section Path

variable {j : ℕ} (B : C(I, FramingSpace 1 (j + 2))) {E : MovingGrid I fun r ↦ (pairIndex r).len}
  {μ : ℝ × I → ℝ} (h : IsCornerProfile E μ) (c : C(I, I))

/-- **The path of caps of a profile fitting the corner.** -/
def cornerModelPath : (part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    fieldBord (frameType (j + 2) (j + 2)) :=
  birthMap B le_rfl (by omega) (part (cubeCorner j)).ι
      (fun x ↦ h.isBirthModel (c := c) _ x.2) intervalReading ≫ forgetLabels (j + 2)

/-- Over the boundary of the corner these caps have no critical points. -/
def cornerModelBoundary : (part (cubeCornerBoundary j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).toDiagram :=
  Sub.lift (Functor.whiskerRight (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) _ ≫
    cornerModelPath B h c) _ fun {_ _} y ↦ by
    have hM := h.isBirthModel (c := c) _ (cubeCornerBoundary_le j y.1.2)
    have hf : HasCriticalPointsIn (fun J ↦ J.IsInFiltration 0)
        ((hM.isProfileModel_standardFrame B le_rfl (by omega)).family
          (framingLabel B).continuous.continuousOn (intervalReading.read y.2)) :=
      IsProfileModel.hasCriticalPointsIn_of_axis_zero B
        (hM.isProfileModel_standardFrame B le_rfl (by omega)) h.smooth _
        fun ho _ _ hlow hX hT hd _ _ _ ↦ absurd hd (h.deriv_ne_zero _ y.1.2 ho hlow hX hT)
    exact (filtration_zero_eq.le _ hf :)

/-- The boundary is that of the caps. -/
theorem cornerModelBoundary_ι :
    cornerModelBoundary B h c ≫ (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι =
      Functor.whiskerRight (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) _ ≫
        cornerModelPath B h c :=
  rfl

end Path

/-- The ends of the interval are read as the constants. -/
theorem intervalReading_read :
    intervalReading.read (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) =
        ContinuousMap.const _ 0 ∧
      intervalReading.read (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) =
        ContinuousMap.const _ 1 :=
  ⟨ContinuousMap.ext fun x ↦ Subtype.ext ((edgeParam_const (L := op ⦋0⦌) 0 x).trans (by simp)),
    ContinuousMap.ext fun x ↦ Subtype.ext ((edgeParam_const (L := op ⦋0⦌) 1 x).trans (by simp))⟩

variable {j : ℕ}

/-- The framing of the first stage. -/
abbrev flatFraming (j : ℕ) : C(I, FramingSpace 1 (j + 2)) :=
  ContinuousMap.const _ (roundFraming j 0)

/-- The first stage. -/
abbrev flattenPath (j : ℕ) :=
  cornerModelPath (flatFraming j) isCornerProfile_flatten (ContinuousMap.const I (0 : I))

/-- The second stage. -/
abbrev roundPath (j : ℕ) :=
  cornerModelPath (roundFraming j) isCornerProfile_round (ContinuousMap.id I)

/-- **The round cap with a cut equator.** -/
def roundCap (j : ℕ) : (part (cubeCorner j)).toDiagram ⟶ fieldBord (frameType (j + 2) (j + 2)) :=
  insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ roundPath j

/-- The boundary of the round cap. -/
def roundCapBoundary (j : ℕ) : (part (cubeCornerBoundary j)).toDiagram ⟶
    (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).toDiagram :=
  insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
    cornerModelBoundary (roundFraming j) isCornerProfile_round (ContinuousMap.id I)

/-- The first stage starts at the standard cap. -/
theorem flattenPath_start :
    insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ flattenPath j =
      frameCorner j := by
  have h := insertParam_birthMap_congr (B := flatFraming j) (B' := pairFraming j 0)
    (D := cubeSqueezeGrid (pairGrid I) (ContinuousMap.const I (0 : I)) j)
    (D' := pairCubeGrid (FramingSpace 1 (j + 2)) j) (μ := flattenProfile)
    (μ' := fun q ↦ pairProfile 0 q.1) (ρ := (part (cubeCorner j)).ι)
    (ρ' := (part (cubeRegion j)).ι)
    (hρ := fun x ↦ isCornerProfile_flatten.isBirthModel (c := ContinuousMap.const I (0 : I)) _ x.2)
    (hρ' := isBirthModel_pairFamilies j 0) (Rd := intervalReading)
    (Rd' := CobordismLow.Sites.singReading (FramingSpace 1 (j + 2)))
    le_rfl (Nat.le_add_left 1 (j + 1)) (φ := Sub.homOfLE (part_mono (cubeCorner_le_region j))) rfl
    (s := SSet.stdSimplex.obj₀Equiv.symm 0)
    (s' := coordinateFraming (Nat.le_add_left 1 (j + 1))) intervalReading_read.1
    (p' := ⟨coordinateTuple (Nat.le_add_left 1 (j + 1)),
      coordinateTuple_mem (Nat.le_add_left 1 (j + 1))⟩)
    (ContinuousMap.ext fun _ ↦ rfl) ?_ ?_ ?_ ?_
  · exact congrArg (· ≫ forgetLabels (j + 2)) h
  · refine Eq.trans ?_ (congrArg Subtype.val
      (orthLast_coordinateFraming (Nat.le_add_left 1 (j + 1)))).symm
    funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    change (1 - ((0 : I) : ℝ) / 2) • (Pi.single 0 1 : Coord (j + 2)) =
      coordinateTuple (Nat.le_add_left 1 (j + 1)) 0
    simp [coordinateTuple]
  · intro r i
    refine Eq.trans ?_ (pairCubeGrid_eq (P := FramingSpace 1 (j + 2)) (Q := I) 0 _ j r i).1
    change (if _ then _ else _) = _
    split_ifs <;> first | rfl | (simp [squeezeFactor]; rfl)
  · intro r i
    refine Eq.trans ?_ (pairCubeGrid_eq (P := FramingSpace 1 (j + 2)) (Q := I) 0 _ j r i).2
    change (if _ then _ else _) = _
    split_ifs <;> first | rfl | (simp [squeezeFactor]; rfl)
  · intro x
    simp [flattenProfile]

/-- The intervals of a pair are those of the second stage at its start. -/
theorem pairGrid_eq_roundGrid (r : Fin 2) (x : Fin ((pairIndex r).len + 1)) :
    (pairGrid I).lo r x 1 = roundGrid.lo r x 0 ∧ (pairGrid I).hi r x 1 = roundGrid.hi r x 0 := by
  change (pairGrid I).lo r x 1 = roundLo (0 : ℝ) r x ∧ (pairGrid I).hi r x 1 = roundHi (0 : ℝ) r x
  match r with
  | 0 =>
    change Fin 4 at x
    fin_cases x <;> simp [roundLo, roundHi, pairGrid, CobordismLow.Sites.Exchange.boxGrid]
  | 1 =>
    change Fin 3 at x
    fin_cases x <;> simp [roundLo, roundHi, pairGrid, CobordismLow.Sites.Exchange.boxGrid]

/-- The second stage starts where the first ends. -/
theorem roundPath_start :
    insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ flattenPath j =
      insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ roundPath j := by
  have h := insertParam_birthMap_congr (B := flatFraming j) (B' := roundFraming j)
    (D := cubeSqueezeGrid (pairGrid I) (ContinuousMap.const I (0 : I)) j)
    (D' := cubeSqueezeGrid roundGrid (ContinuousMap.id I) j) (μ := flattenProfile)
    (μ' := roundProfile)
    (ρ := (part (cubeCorner j)).ι) (ρ' := (part (cubeCorner j)).ι)
    (hρ := fun x ↦ isCornerProfile_flatten.isBirthModel (c := ContinuousMap.const I (0 : I)) _ x.2)
    (hρ' := fun x ↦ isCornerProfile_round.isBirthModel (c := ContinuousMap.id I) _ x.2)
    (Rd := intervalReading) (Rd' := intervalReading)
    le_rfl (Nat.le_add_left 1 (j + 1)) (φ := 𝟙 _) (Category.id_comp _)
    (s := SSet.stdSimplex.obj₀Equiv.symm 1) (s' := SSet.stdSimplex.obj₀Equiv.symm 0)
    intervalReading_read.2 intervalReading_read.1 ?_ ?_ ?_ ?_
  · exact (congrArg (· ≫ forgetLabels (j + 2)) h).trans
      (congrArg (· ≫ forgetLabels (j + 2)) (Category.id_comp _))
  · rfl
  · intro r i
    change (if _ then _ else _) = (if _ then _ else _)
    rw [(prefixGrid_congr pairGrid_eq_roundGrid j r i).1]
    rfl
  · intro r i
    change (if _ then _ else _) = (if _ then _ else _)
    rw [(prefixGrid_congr pairGrid_eq_roundGrid j r i).2]
    rfl
  · intro x
    simp [flattenProfile, roundProfile]

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}

/-- **Pairs with the standard cap are pairs with the round cap.** -/
theorem IsPairsForm.to_roundCap (hC : IsSymmetricMonoidalComplete C)
    (hP : IsCornerPairsForm j C hC) :
    IsPairsForm (Z := Local.model C)
      (v := roundCapBoundary j) (i := Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))
      (a := (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι) (c := roundCap j)
      (w := by rw [roundCapBoundary, Category.assoc, cornerModelBoundary_ι,
        ← Category.assoc, ← Local.insertParam_naturality, Category.assoc]; rfl)
      (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j)) := by
  have hf : insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
      cornerModelBoundary (flatFraming j) isCornerProfile_flatten (ContinuousMap.const I (0 : I)) ≫
        (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι =
      Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ frameCorner j := by
    rw [cornerModelBoundary_ι, ← Category.assoc, ← Local.insertParam_naturality, Category.assoc,
      flattenPath_start]
  have h₀ := hP (insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
    cornerModelBoundary (flatFraming j) isCornerProfile_flatten (ContinuousMap.const I (0 : I)))
    ((Category.assoc _ _ _).trans hf)
  have step (B : C(I, FramingSpace 1 (j + 2))) {E : MovingGrid I fun r ↦ (pairIndex r).len}
      {μ : ℝ × I → ℝ} (h : IsCornerProfile E μ) (c : C(I, I)) {c₀}
      {v₀ : (part (cubeCornerBoundary j)).toDiagram ⟶
        (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).toDiagram}
      {w₀ : v₀ ≫ (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι =
        Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ c₀}
      (hc : insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        cornerModelPath B h c = c₀)
      (hP₀ : IsPairsForm (Z := Local.model C) w₀
        (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j)))
      (w₁ : (insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
          cornerModelBoundary B h c) ≫
            (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι =
        Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫
          insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
            cornerModelPath B h c) :
      IsPairsForm (Z := Local.model C) w₁
        (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j)) := by
    subst hc
    obtain rfl : v₀ = insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        cornerModelBoundary B h c :=
      (cancel_mono (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι).1 (w₀.trans (by
        rw [Category.assoc, cornerModelBoundary_ι, ← Category.assoc,
          Local.insertParam_naturality, Category.assoc]))
    exact IsPairsForm.of_path hC (cornerModelPath B h c) (cornerModelBoundary B h c)
      (cornerModelBoundary_ι B h c) _ _ hP₀ w₁
  have w' : ∀ (B : C(I, FramingSpace 1 (j + 2))) {E : MovingGrid I fun r ↦ (pairIndex r).len}
      {μ : ℝ × I → ℝ} (h : IsCornerProfile E μ) (c : C(I, I)),
      (insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
          cornerModelBoundary B h c) ≫
            (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι =
        Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫
          insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
            cornerModelPath B h c := fun B _ _ h c ↦ by
    rw [Category.assoc, cornerModelBoundary_ι, ← Category.assoc,
      ← Local.insertParam_naturality, Category.assoc]
  exact step _ isCornerProfile_round _ roundPath_start.symm
    (step _ isCornerProfile_flatten _ flattenPath_start h₀ (w' _ _ _)) _

end CobordismGeneral.Values
