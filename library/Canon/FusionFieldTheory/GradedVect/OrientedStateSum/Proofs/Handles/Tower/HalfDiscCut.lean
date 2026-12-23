/-
The upper half of a slab at a cut level, cut at the middle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.HalfDiscFraming
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.OuterParts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlabHalves

/-!
# A cut bridge at its level

In the band of a level at which a bridge is cut, no point of the upper half of the slab is over
the middle of the slab. So that half is the long face of a vertex cut also there, with empty
middle slice, and a closed cell. Each of its two sides, the death one before the middle and the
birth one past it, shares a component with its stabilised half disc: retiming joins it to the
product of the level with the interval of the band, and `exists_stabilisedHalfDisc` that product to
the half disc.

## Main definitions

* `FusionFieldTheory.Handles.Tower.halfIntervals`: the intervals of an upper half at one level.
* `FusionFieldTheory.Handles.Tower.sideIntervals`: those of the square of either half disc.
* `FusionFieldTheory.Handles.Tower.halfBandFace`, `FusionFieldTheory.Handles.Tower.cutFace`,
  `FusionFieldTheory.Handles.Tower.middleSliceFace`: the faces.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_cutMargin`: nothing of the band is over the middle.
* `FusionFieldTheory.Handles.Tower.exists_cutHalf`: **the upper half cut at the middle.**
* `FusionFieldTheory.Handles.Tower.isHalfDiscGrid_birth`,
  `FusionFieldTheory.Handles.Tower.isHalfDiscGrid_death`,
  `FusionFieldTheory.Handles.Tower.exists_sideDisc`: the squares of the two half discs.
* `FusionFieldTheory.Handles.Tower.π₀_mk_stabilised_side`: **either side is its stabilised half
  disc.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace Surface.StandardModel
open scoped ContDiff Topology Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The multi-index of an upper half cut at the middle. -/
abbrev cutHalfIndex : Fin 3 → SimplexCategory :=
  loopIndex 1 ((consFunctor 1).obj (⦋2⦌, zeroIndex 1))

/-- The two values of the first direction at an upper half. -/
def upperValues : Fin 2 → ℝ := ![0, 4]

/-- The two values increase. -/
theorem monotone_upperValues : Monotone upperValues := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [upperValues]

/-- The intervals of an upper half with the values `xs` of the second direction at the level
`t`. -/
def halfIntervals {m : ℕ} (xs : Fin (m + 1) → ℝ) (hxs : Monotone xs) (t : ℝ) {r : ℝ}
    (hr : 0 < r) :
    ∀ j : Fin 3, IntSimplex ((loopIndex 1 ((consFunctor 1).obj (⦋m⦌, zeroIndex 1))) j).len 0 :=
  fun j =>
    match j with
    | 0 => levelIntervals upperValues monotone_upperValues hr
    | 1 => levelIntervals xs hxs hr
    | 2 => levelIntervals (fun _ : Fin 1 => t) monotone_const hr

/-- The face of a cut slab at its upper half and its first level. -/
def halfBandFace : partObjIndex ⟶ slabIndex := fun j =>
  match j with
  | 0 => SimplexCategory.mkOfLe (1 : Fin 3) 2 (by decide)
  | 1 => 𝟙 ⦋1⦌
  | 2 => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0

/-- The face of a cut upper half at two values of the second direction. -/
def cutFace (d : ⦋1⦌ ⟶ ⦋2⦌) : partObjIndex ⟶ cutHalfIndex := fun j =>
  match j with
  | 0 => 𝟙 ⦋1⦌
  | 1 => d
  | 2 => 𝟙 ⦋0⦌

/-- The middle slice of a cut upper half. -/
def middleSliceFace : sliceObjIndex ⟶ cutHalfIndex := fun j =>
  match j with
  | 0 => 𝟙 ⦋1⦌
  | 1 => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1
  | 2 => 𝟙 ⦋0⦌

variable {g : ℕ}

/-- The middle and the ends of a slab increase. -/
theorem monotone_cutValues (i : Fin g) :
    Monotone ![centre g i - halfWidth g, centre g i, centre g i + halfWidth g] := by
  have ha := halfWidth_pos i
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all <;> linarith

/-- The direction of either side: the death side `0` descends along `-x`, the birth side along
`x`. -/
def sideSign (k : Fin 2) : ℝ := ![-1, 1] k

/-- A direction is a sign. -/
theorem sideSign_eq (k : Fin 2) : sideSign k = 1 ∨ sideSign k = -1 := by
  fin_cases k <;> simp [sideSign]

/-- The values of the second direction at either side. -/
def sideValues (i : Fin g) (k : Fin 2) : Fin 2 → ℝ :=
  ![![centre g i - halfWidth g, centre g i, centre g i + halfWidth g] k.castSucc,
    ![centre g i - halfWidth g, centre g i, centre g i + halfWidth g] k.succ]

/-- The values of either side increase. -/
theorem monotone_sideValues (i : Fin g) (k : Fin 2) : Monotone (sideValues i k) := by
  have h := monotone_cutValues i (Fin.castSucc_lt_succ (i := k)).le
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [sideValues]

/-- The values of a side are the ends and the middle of the slab. -/
theorem sideValues_cases (i : Fin g) (k j : Fin 2) :
    sideValues i k j = centre g i - halfWidth g ∨ sideValues i k j = centre g i ∨
      sideValues i k j = centre g i + halfWidth g := by
  fin_cases k <;> fin_cases j <;> simp [sideValues]

/-- The intervals of the square of the half disc of either side. -/
def sideIntervals (i : Fin g) (k : Fin 2) {r : ℝ} (hr : 0 < r) : ∀ _ : Fin 2, IntSimplex 1 0 :=
  ![levelIntervals upperValues monotone_upperValues hr,
    levelIntervals _ (monotone_sideValues i k) hr]

/-- The faces of a cut upper half at its two sides. -/
def sideFace (k : Fin 2) : partObjIndex ⟶ cutHalfIndex :=
  cutFace (SimplexCategory.mkOfLe k.castSucc k.succ (Fin.castSucc_lt_succ (i := k)).le)

/-- With a margin, no point of the band of a level at which a bridge is cut is over the middle
of its slab in the upper half, and the band stays in the sublevel of zero. -/
theorem exists_cutMargin {lam : Fin g → ℝ} (hlam : ∀ j, 0 ≤ lam j) {i : Fin g} {t : ℝ}
    (ht : t < 0)
    (hslab : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0 - centre g i| ≤ halfWidth g →
      height g lam q ≤ 0 → halfWidth g < |q 1|)
    (hcut : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 = centre g i → height g lam q ≤ t → q 1 ≤ 0) :
    ∃ η > 0, t + η ≤ 0 ∧ ∀ q : EuclideanSpace ℝ (Fin 3), |q 0 - centre g i| ≤ η →
      height g lam q ≤ t + η → q 1 ≤ 0 := by
  have hx : ∀ j : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j => by fun_prop
  obtain ⟨η, hη, hmin⟩ := ((isCompact_height_le hlam 0).inter_right
      (isClosed_le continuous_const (hx 1) (f := fun _ => (0 : ℝ)))).exists_forall_le' (a := 0)
    (f := fun q : EuclideanSpace ℝ (Fin 3) => max |q 0 - centre g i| (height g lam q - t))
    (((hx 0).sub continuous_const).abs.max
      ((contDiff_height hlam).continuous.sub continuous_const)).continuousOn fun q hq => by
    by_contra h
    obtain ⟨h0, h1⟩ := max_le_iff.1 (not_lt.1 h)
    have hy : (0 : ℝ) ≤ q 1 := hq.2
    have h2 := hcut q (sub_eq_zero.1 (abs_nonpos_iff.1 h0)) (sub_nonpos.1 h1)
    have ha := halfWidth_pos i
    have h3 := hslab q (h0.trans ha.le) hq.1
    rw [abs_of_nonneg hy] at h3
    linarith
  have h1 : min (η / 2) (-t) ≤ η / 2 := min_le_left _ _
  have h2 : min (η / 2) (-t) ≤ -t := min_le_right _ _
  refine ⟨min (η / 2) (-t), lt_min (half_pos hη) (neg_pos.2 ht), by linarith, fun q hq hT => ?_⟩
  by_contra hy
  have h := hmin q ⟨show height g lam q ≤ 0 by linarith, (not_le.1 hy).le⟩
  linarith [max_le (hq.trans h1) (show height g lam q - t ≤ η / 2 by linarith)]

variable {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {r : ℝ}

/-- **The upper half cut at the middle.** When no point of the band of the lower level is over
the middle of the slab in the upper half, that half is, at this band, the long face of a vertex
that is a closed cell and has an empty middle slice. -/
theorem exists_cutHalf {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) (hr : 0 < r)
    {ks : Fin 2 → ℝ} (hks : Monotone ks)
    (hK : IsCompact {q | |T q - ks 0| ≤ r}) (hregion : ∀ q, |T q - ks 0| ≤ r → |q 1| < 2)
    {i : Fin g}
    (hmid : ∀ q, |T q - ks 0| ≤ r → |q 0 - centre g i| ≤ halfWidth g + r → r < |q 1|)
    (hmiddle : ∀ q, |T q - ks 0| ≤ r → |q 0 - centre g i| ≤ r → q 1 ≤ 0)
    (hslice : ∀ q, |T q - ks 0| ≤ r → |(|q 0 - centre g i|) - halfWidth g| ≤ r →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hreg : ∀ q, |T q - ks 0| ≤ r → fderiv ℝ T q ≠ 0)
    (hab : Monotone ![centre g i - halfWidth g, centre g i + halfWidth g])
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧ T q < ks 1 + r},
      OrthonormalFrameB 3 E))
    {s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op slabIndex)) _⦋0⦌}
    (hsI : s.1.1 = slabIntervals _ hab ks hks hr)
    (hsG : s.1.2 0 = heightGraph T e ∩
      {w | w.1.1.2 ∈ boxFamily (slabIntervals _ hab ks hks hr)}) :
    ∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op cutHalfIndex)) _⦋0⦌,
      p.1.1 = halfIntervals _ (monotone_cutValues i) (ks 0) hr ∧
      p.1.2 0 = heightGraph T e ∩
        {w | w.1.1.2 ∈ boxFamily (halfIntervals _ (monotone_cutValues i) (ks 0) hr)} ∧
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (cutFace (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide))).op).app (op ⦋0⦌) p =
        (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map halfBandFace.op).app
          (op ⦋0⦌) s ∧
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          middleSliceFace.op).app (op ⦋0⦌) p).1.2 0 = ∅ ∧
      AvoidsIntervals (k := 1) (m := 2) p := by
  let I := halfIntervals _ (monotone_cutValues i) (ks 0) hr
  have hk : ks 0 ≤ ks 1 := hks (Fin.zero_le _)
  have ha := halfWidth_pos i
  have hband : ∀ q, ks 0 - r < T q → T q < ks 0 + r → |T q - ks 0| ≤ r := fun q h1 h2 =>
    abs_le.2 ⟨by linarith, by linarith⟩
  -- the points in the boxes
  have hpts : ∀ q, |T q - ks 0| ≤ r → -r < q 1 → centre g i - halfWidth g - r < q 0 →
      q 0 < centre g i + halfWidth g + r → r < q 1 ∧ q 1 < 2 := by
    intro q hq h1 h2 h3
    have h := hmid q hq (abs_le.2 ⟨by linarith, by linarith⟩)
    rcases lt_abs.1 h with h | h
    · exact ⟨h, (abs_lt.1 (hregion q hq)).2⟩
    · linarith
  have hbox : ∀ q, (heightPoint T q).2 ∈ boxFamily I →
      (-r < q 1 ∧ centre g i - halfWidth g - r < q 0 ∧ q 0 < centre g i + halfWidth g + r) ∧
        |T q - ks 0| ≤ r := fun q hb =>
    ⟨⟨(show 0 - r < q 1 from (hb 0).1).trans_le' (zero_sub r).ge,
      (hb 1).1, (hb 1).2⟩, hband q (hb 2).1 (hb 2).2⟩
  have havoid : ∀ q, (heightPoint T q).2 ∈ boxFamily I → ∀ j,
      q 1 < upperValues j - r ∨ upperValues j + r < q 1 := fun q hb j => by
    obtain ⟨⟨h1, h2, h3⟩, hq⟩ := hbox q hb
    obtain ⟨h4, h5⟩ := hpts q hq h1 h2 h3
    fin_cases j
    · exact Or.inr (show 0 + r < q 1 by linarith)
    · exact Or.inl (show q 1 < 4 - r by linarith)
  obtain ⟨p, hI, hS, hG⟩ := exists_boxedSlabVertex hT I
    (hK.of_isClosed_subset (isClosed_Icc.preimage hT.continuous) fun q hq => by
      have h1 : ks 0 - r ≤ T q := hq.1
      have h2 : T q ≤ ks 0 + r := hq.2
      show |T q - ks 0| ≤ r
      exact abs_le.2 ⟨by linarith, by linarith⟩)
    (fun q _ _ hb j => havoid q hb j)
    (fun q _ _ hb j h3 h4 => by
      obtain ⟨⟨h1, h2, h2'⟩, hq⟩ := hbox q hb
      fin_cases j
      · have h3 : centre g i - halfWidth g - r ≤ q 0 := h3
        have h4 : q 0 ≤ centre g i - halfWidth g + r := h4
        refine hslice q hq (le_trans ?_ (abs_le.2 (⟨by linarith, by linarith⟩ :
          -r ≤ q 0 - (centre g i - halfWidth g) ∧ q 0 - (centre g i - halfWidth g) ≤ r)))
        have h := abs_abs_sub_abs_le_abs_sub (q 0 - centre g i) (-halfWidth g)
        rwa [abs_neg, abs_of_nonneg ha.le, show q 0 - centre g i - -halfWidth g =
          q 0 - (centre g i - halfWidth g) by ring] at h
      · have h3 : centre g i - r ≤ q 0 := h3
        have h4 : q 0 ≤ centre g i + r := h4
        have h := hmiddle q hq (abs_le.2 ⟨by linarith, by linarith⟩)
        linarith [(hpts q hq h1 h2 h2').1]
      · have h3 : centre g i + halfWidth g - r ≤ q 0 := h3
        have h4 : q 0 ≤ centre g i + halfWidth g + r := h4
        refine hslice q hq (le_trans ?_ (abs_le.2 (⟨by linarith, by linarith⟩ :
          -r ≤ q 0 - (centre g i + halfWidth g) ∧ q 0 - (centre g i + halfWidth g) ≤ r)))
        have h := abs_abs_sub_abs_le_abs_sub (q 0 - centre g i) (halfWidth g)
        rwa [abs_of_nonneg ha.le, sub_sub] at h)
    (fun q j h1 h2 => hreg q (abs_le.2
      ⟨by linarith [show ks 0 - r ≤ T q from h1], by linarith [show T q ≤ ks 0 + r from h2]⟩))
    (e.comp ⟨fun q => ⟨q.1, q.2.1, (show T q.1 < ks 0 + r from q.2.2).trans_le (by linarith)⟩,
      continuous_subtype_val.subtype_mk _⟩)
  have hG' : p.1.2 0 = heightGraph T e ∩ {w | w.1.1.2 ∈ boxFamily I} := hG.trans <| by
    ext w
    constructor
    · rintro ⟨⟨q, u, rfl⟩, hb⟩
      exact ⟨⟨⟨q.1, q.2.1, (show T q.1 < ks 0 + r from q.2.2).trans_le (by linarith)⟩, u, rfl⟩,
        hb⟩
    · rintro ⟨⟨q, u, rfl⟩, hb⟩
      exact ⟨⟨⟨q.1, (hb 2).1, (hb 2).2⟩, u, rfl⟩, hb⟩
  refine ⟨p, hI, hG', ?_, ?_, ?_⟩
  · refine Subtype.ext (Prod.ext ?_ (funext fun β => ?_))
    · show (fun l => (p.1.1 l).reindex _) = fun l => (s.1.1 l).reindex _
      rw [hI, hsI]
      funext l
      fin_cases l <;>
        refine IntSimplex.ext (funext₂ fun k _ => ?_) (funext₂ fun k _ => ?_) <;>
        fin_cases k <;> rfl
    · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      show p.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun l => (p.1.1 l).reindex _} =
        s.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun l => (s.1.1 l).reindex (halfBandFace l).toOrderHom}
      rw [hG', hI, hsG, hsI, inter_assoc, inter_assoc]
      have hface : ∀ z, z ∈ boxFamily (fun l => (I l).reindex
          (cutFace (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)) l).toOrderHom) ↔
          z ∈ boxFamily fun l => (slabIntervals _ hab ks hks hr l).reindex
            (halfBandFace l).toOrderHom := fun z =>
        forall_congr' fun l => by fin_cases l <;> exact Iff.rfl
      refine congrArg (heightGraph T e ∩ ·) (Set.ext fun w => ⟨fun h => ⟨fun l => ?_,
        (hface _).1 h.2⟩, fun h => ⟨fun l => ?_, (hface _).2 h.2⟩⟩)
      · have hl := ((hface _).1 h.2) l
        exact ⟨((slabIntervals _ hab ks hks hr l).a_mono 0 _ (Fin.zero_le _) _).trans_lt hl.1,
          hl.2.trans_le ((slabIntervals _ hab ks hks hr l).b_mono _ _ (Fin.le_last _) _)⟩
      · have hl := ((hface _).2 h.2) l
        exact ⟨((I l).a_mono 0 _ (Fin.zero_le _) _).trans_lt hl.1,
          hl.2.trans_le ((I l).b_mono _ _ (Fin.le_last _) _)⟩
  · refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    have hz' : z ∈ p.1.2 0 ∩
        {w | w.1.1.2 ∈ boxFamily fun l => (p.1.1 l).reindex (middleSliceFace l).toOrderHom} := hz
    rw [hG', hI] at hz'
    obtain ⟨⟨⟨q, u, rfl⟩, hb⟩, hb'⟩ := hz'
    obtain ⟨⟨h1, h2, h3⟩, hq⟩ := hbox q.1 hb
    have hx : centre g i - r < q.1 0 ∧ q.1 0 < centre g i + r := hb' 1
    have h := hmiddle q.1 hq (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    linarith [(hpts q.1 hq h1 h2 h3).1]
  · intro y hy a ha j
    obtain rfl : a = 0 := Fin.ext (Nat.lt_one_iff.1 ha)
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hG'] at hw
    obtain ⟨⟨q, u, rfl⟩, hb⟩ := hw
    rw [hI]
    exact (havoid q.1 hb j).imp le_of_lt le_of_lt

variable {lam : Fin g → ℝ} {i : Fin g} {t x₀ y₀ η : ℝ}

/-- The points of the level in the square of a side lie over `y > a` on that side. -/
theorem IsHalfDisc.mem_side {k : Fin 2} (h : IsHalfDisc g lam i t (sideSign k) x₀ y₀ η)
    (hr : 0 < r) (hrη : r ≤ η)
    (hmid : ∀ q, height g lam q = t → |q 0 - centre g i| ≤ halfWidth g + r → r < |q 1|)
    (hmiddle : ∀ q, height g lam q = t → |q 0 - centre g i| ≤ r → q 1 ≤ 0)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : height g lam q = t)
    (hb : (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily (sideIntervals i k hr)) :
    r < q 1 ∧ halfWidth g < q 1 ∧ q 1 < 2 ∧ r < sideSign k * (q 0 - centre g i) ∧
      |q 0 - centre g i| ≤ halfWidth g + η := by
  have h0 : 0 - r < q 1 := (hb 0).1
  have h1 : sideValues i k 0 - r < q 0 ∧ q 0 < sideValues i k 1 + r := hb 1
  have ha := halfWidth_pos i
  have habs : |q 0 - centre g i| ≤ halfWidth g + r := by
    fin_cases k <;> simp [sideValues] at h1 <;> rw [abs_le] <;> constructor <;>
      linarith [h1.1, h1.2]
  have hy : r < q 1 := by
    rcases lt_abs.1 (hmid q hq habs) with h' | h' <;> linarith
  have hside : r < sideSign k * (q 0 - centre g i) := by
    by_contra hle
    refine absurd (hmiddle q hq ?_) (by linarith)
    fin_cases k <;> simp [sideValues] at h1 <;> simp [sideSign] at hle <;> rw [abs_le] <;>
      constructor <;> linarith [h1.1, h1.2]
  obtain ⟨hlo, hhi⟩ := h.region q (habs.trans (by linarith)) hq
  rw [abs_of_pos (hr.trans hy)] at hlo hhi
  exact ⟨hy, hlo, hhi, hside, habs.trans (by linarith)⟩

/-- The square of a side suits its half disc. -/
theorem IsHalfDisc.isHalfDiscBox_side {k : Fin 2}
    (h : IsHalfDisc g lam i t (sideSign k) x₀ y₀ η) (hr : 0 < r) (hrη : r ≤ η)
    (hmid : ∀ q, height g lam q = t → |q 0 - centre g i| ≤ halfWidth g + r → r < |q 1|)
    (hmiddle : ∀ q, height g lam q = t → |q 0 - centre g i| ≤ r → q 1 ≤ 0)
    (hx₀ : r < sideSign k * (x₀ - centre g i))
    (hx₀' : sideSign k * (x₀ - centre g i) < halfWidth g - r) :
    IsHalfDiscBox g lam t (sideSign k) (sideIntervals i k hr) ∧
      IsHalfDiscBox g lam t (sideSign k)
        fun j : Fin 2 => halfIntervals _ (monotone_sideValues i k) t hr j.castSucc := by
  have hmem := fun {q} => h.mem_side hr hrη hmid hmiddle (q := q)
  have hbox : ∀ z, z ∈ boxFamily (fun j : Fin 2 =>
      halfIntervals _ (monotone_sideValues i k) t hr j.castSucc) ↔
        z ∈ boxFamily (sideIntervals i k hr) :=
    fun z => forall_congr' fun j => by fin_cases j <;> exact Iff.rfl
  have hB : IsHalfDiscBox g lam t (sideSign k) (sideIntervals i k hr) := by
    refine ⟨h.lam_nonneg, sideSign_eq k, fun q hq hb => (hmem hq hb).2.1.le, fun q hq hb => ?_,
      fun q hq hb => ?_, fun q hq hb j => ?_, fun q hq hb j hja hjb => ?_⟩
    · obtain ⟨h1, -, -, h4, h5⟩ := hmem hq hb
      exact (h.lt_length hq (hr.trans h1) (hr.trans h4).le h5).1
    · obtain ⟨h1, -, -, h4, h5⟩ := hmem hq hb
      exact (h.lt_length hq (hr.trans h1) (hr.trans h4).le h5).2
    · obtain ⟨h1, -, h3, -, -⟩ := hmem hq hb
      fin_cases j
      · exact Or.inr (show 0 + r < q 1 by linarith)
      · exact Or.inl (show q 1 < 4 - r by linarith)
    · obtain ⟨h1, -, -, h4, h5⟩ := hmem hq hb
      have hja : sideValues i k j - r ≤ q 0 := hja
      have hjb : q 0 ≤ sideValues i k j + r := hjb
      by_contra hd
      simp only [not_or, not_not] at hd
      obtain rfl := h.eq_of_partial_eq_zero hq (hr.trans h1) (hr.trans h4).le h5 hd.1 hd.2
      fin_cases k <;> fin_cases j <;> simp [sideValues] at hja hjb <;>
        simp [sideSign] at hx₀ hx₀' <;> linarith
  exact ⟨hB, hB.lam_nonneg, hB.sign, fun q hq hb => hB.above q hq ((hbox _).1 hb),
    fun q hq hb => hB.ne_zero q hq ((hbox _).1 hb),
    fun q hq hb => hB.lt_length q hq ((hbox _).1 hb),
    fun q hq hb => hB.avoid q hq ((hbox _).1 hb),
    fun q hq hb => hB.slice q hq ((hbox _).1 hb)⟩

/-- The square past the middle suits the birth half disc when the radius is small and no point of
the level is over the middle, and its points are over `y > 0`. -/
theorem isHalfDiscGrid_birth (h : IsHalfDisc g lam i t (sideSign 1) x₀ y₀ η) (hr : 0 < r)
    (hrη : r ≤ η)
    (hmid : ∀ q, height g lam q = t → |q 0 - centre g i| ≤ halfWidth g + r → r < |q 1|)
    (hmiddle : ∀ q, height g lam q = t → |q 0 - centre g i| ≤ r → q 1 ≤ 0)
    (hx₀ : r < sideSign 1 * (x₀ - centre g i))
    (hx₀' : sideSign 1 * (x₀ - centre g i) < halfWidth g - r) :
    IsHalfDiscGrid g lam i t 0 1 x₀ η (toGrid (sideIntervals i 1 hr)) ∧
      ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
        (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily (sideIntervals i 1 hr) → 0 < q 1 := by
  have ha : halfWidth g < 2 := by
    have := h.region !₂[x₀, y₀, 0] (show |x₀ - centre g i| ≤ halfWidth g + η from
      (abs_le.2 ⟨by simp [sideSign] at hx₀; linarith [halfWidth_pos i],
        by simp [sideSign] at hx₀'; linarith⟩)) h.level
    exact this.1.trans this.2
  simp only [sideSign, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hx₀ hx₀'
  refine ⟨⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
    fun q _ hq hq₁ hlow => ?_⟩, fun q hq hb => hr.trans (h.mem_side hr hrη hmid hmiddle hq hb).1⟩
  · show 0 + r ≤ halfWidth g
    linarith
  · show 2 ≤ 4 - r
    linarith
  · show centre g i + r < x₀
    linarith
  · show x₀ < centre g i + halfWidth g - r
    linarith
  · show centre g i + halfWidth g + r ≤ 1 * (centre g i - 0) + (halfWidth g + η)
    linarith
  · have hlow : centre g i - r < 1 * (q 0 - 0) := hlow
    by_contra hneg
    have := hmiddle q hq (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith

/-- The square before the middle suits the death half disc once the last time is reflected, and
its points are over `y > 0`. -/
theorem isHalfDiscGrid_death (h : IsHalfDisc g lam i t (sideSign 0) x₀ y₀ η) (hr : 0 < r)
    (hr1 : r ≤ 1) (hrη : r ≤ η)
    (hmid : ∀ q, height g lam q = t → |q 0 - centre g i| ≤ halfWidth g + r → r < |q 1|)
    (hmiddle : ∀ q, height g lam q = t → |q 0 - centre g i| ≤ r → q 1 ≤ 0)
    (hx₀ : r < sideSign 0 * (x₀ - centre g i))
    (hx₀' : sideSign 0 * (x₀ - centre g i) < halfWidth g - r) :
    IsHalfDiscGrid g lam i t 0 (-1) (-x₀) η
        (CobordismGeneral.Values.reverseGrid (1 : Fin 2) (toGrid (sideIntervals i 0 hr))) ∧
      ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
        (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily (sideIntervals i 0 hr) → 0 < q 1 := by
  simp only [sideSign, Matrix.cons_val_zero, neg_one_mul] at hx₀ hx₀'
  refine ⟨⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
    fun q _ hq hq₁ hlow => ?_⟩, fun q hq hb => hr.trans (h.mem_side hr hrη hmid hmiddle hq hb).1⟩
  · show 0 + r ≤ halfWidth g
    linarith
  · show 2 ≤ 4 - r
    linarith
  · show -(centre g i - r) < -x₀
    linarith
  · show -x₀ < -(centre g i - halfWidth g + r)
    linarith
  · show -(centre g i - halfWidth g - r) ≤ -1 * (centre g i - 0) + (halfWidth g + η)
    linarith
  · have hlow : -(centre g i + r) < -1 * (q 0 - 0) := hlow
    by_contra hneg
    have := hmiddle q hq (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith

/-- **The half disc of either side over its square**, also read in the first two directions of an
upper half. -/
theorem exists_sideDisc {k : Fin 2} (h : IsHalfDisc g lam i t (sideSign k) x₀ y₀ η) (hr : 0 < r)
    (hrη : r ≤ η)
    (hmid : ∀ q, height g lam q = t → |q 0 - centre g i| ≤ halfWidth g + r → r < |q 1|)
    (hmiddle : ∀ q, height g lam q = t → |q 0 - centre g i| ≤ r → q 1 ≤ 0)
    (hx₀ : r < sideSign k * (x₀ - centre g i))
    (hx₀' : sideSign k * (x₀ - centre g i) < halfWidth g - r) :
    ∃ (b₀ : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op CobordismLow.Local.unitIndex)) _⦋0⦌)
      (b : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj
        (op fun j : Fin 2 => partObjIndex j.castSucc)) _⦋0⦌),
      b₀.1.1 = sideIntervals i k hr ∧
      b₀.1.2 0 = halfDiscGraph g lam t (sideSign k) b₀.1.1 ∧
      b.1.1 = (fun j : Fin 2 => halfIntervals _ (monotone_sideValues i k) t hr j.castSucc) ∧
      b.1.2 0 = halfDiscGraph g lam t (sideSign k) b.1.1 ∧ HEq b₀ b := by
  obtain ⟨hB₀, hB⟩ := h.isHalfDiscBox_side hr hrη hmid hmiddle hx₀ hx₀'
  obtain ⟨b₀, h₀, hG₀⟩ := exists_framedHalfDisc (L := CobordismLow.Local.unitIndex) hB₀
  obtain ⟨b, h₁, hG₁⟩ := exists_framedHalfDisc (L := fun j : Fin 2 => partObjIndex j.castSucc) hB
  refine ⟨b₀, b, h₀, h₀.symm ▸ hG₀, h₁, h₁.symm ▸ hG₁, ?_⟩
  have key : ∀ {L L' : Fin 2 → SimplexCategory}
      (p : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op L)) _⦋0⦌)
      (p' : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op L')) _⦋0⦌), L = L' → HEq p.1.1 p'.1.1 →
      p.1.2 0 = halfDiscGraph g lam t (sideSign k) p.1.1 →
      p'.1.2 0 = halfDiscGraph g lam t (sideSign k) p'.1.1 → HEq p p' := by
    rintro L _ p p' rfl hI hp hp'
    refine heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq hI) (funext fun β => ?_)))
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [hp, hp', eq_of_heq hI]
  refine key b₀ b (funext fun j => by fin_cases j <;> rfl) ?_ (h₀.symm ▸ hG₀) (h₁.symm ▸ hG₁)
  rw [h₀, h₁]
  exact Function.hfunext rfl fun j j' hj => by
    obtain rfl := eq_of_heq hj
    fin_cases j <;> rfl

section Stabilised

variable {X' : Type} [TopologicalSpace X']
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E']
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E' × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E}

/-- **Either side of a cut upper half is its stabilised half disc**: they share a component when
the frames extend over a convex set that contains the part of the level in that side, to some in
the path component of the stabilised frame. -/
theorem π₀_mk_stabilised_side {k : Fin 2} (hΦ : Stabilise.IsStabilisingIso Φ)
    {β : OrthonormalFrameB 2 E'} {β' : OrthonormalFrameB 3 E}
    (hβ : Stabilise.IsStabilisedFrame Φ β β') {ks : Fin 2 → ℝ}
    (hks : Monotone ks) (h : IsHalfDisc g lam i (ks 0) (sideSign k) x₀ y₀ η) (hr : 0 < r)
    (hrη : r ≤ η)
    (hK : IsCompact {q | |height g lam q - ks 0| ≤ r})
    (hregion : ∀ q, |height g lam q - ks 0| ≤ r → |q 1| < 2)
    (hmid : ∀ q, |height g lam q - ks 0| ≤ r → |q 0 - centre g i| ≤ halfWidth g + r → r < |q 1|)
    (hmiddle : ∀ q, |height g lam q - ks 0| ≤ r → |q 0 - centre g i| ≤ r → q 1 ≤ 0)
    (hslice : ∀ q, |height g lam q - ks 0| ≤ r → |(|q 0 - centre g i|) - halfWidth g| ≤ r →
      fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0)
    (hreg : ∀ q, |height g lam q - ks 0| ≤ r → fderiv ℝ (height g lam) q ≠ 0)
    (hx₀ : r < sideSign k * (x₀ - centre g i))
    (hx₀' : sideSign k * (x₀ - centre g i) < halfWidth g - r)
    (e : C({q : EuclideanSpace ℝ (Fin 3) //
      ks 0 - r < height g lam q ∧ height g lam q < ks 1 + r}, OrthonormalFrameB 3 E))
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Convex ℝ S)
    (hQ : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = ks 0 →
      (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily (sideIntervals i k hr) → q ∈ S)
    {f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E} (hf : ContinuousOn f S)
    (hef : ∀ q, q.1 ∈ S → e q = f q) {q₀ : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ ∈ S)
    (hjoin : Joined (f q₀) β')
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op cutHalfIndex)) _⦋0⦌}
    (hpI : p.1.1 = halfIntervals _ (monotone_cutValues i) (ks 0) hr)
    (hpG : p.1.2 0 = heightGraph (height g lam) e ∩
      {w | w.1.1.2 ∈ boxFamily (halfIntervals _ (monotone_cutValues i) (ks 0) hr)})
    (b : StableStrTuple (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) 2 2 1
      (fun j : Fin 2 => (partObjIndex j.castSucc).len) 0)
    (hbI : b.1.1 = fun j : Fin 2 => halfIntervals _ (monotone_sideValues i k) (ks 0) hr j.castSucc)
    (hbG : b.1.2 0 = halfDiscGraph g lam (ks 0) (sideSign k) b.1.1) :
    SSet.π₀.mk (X := ((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op partObjIndex))
        (Stabilise.stabiliseTuple (k := fun j => (partObjIndex j).len) Φ hΦ
          (StableStrTuple.frame (ContinuousMap.const (ExtSimplex 0) β) b)) =
      SSet.π₀.mk ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
        (sideFace k).op).app (op ⦋0⦌) p) := by
  let T := height g lam
  have hT : ContDiff ℝ ∞ T := contDiff_height h.lam_nonneg
  have hk : ks 0 ≤ ks 1 := hks (Fin.zero_le _)
  let I := halfIntervals _ (monotone_sideValues i k) (ks 0) hr
  have hlevel : ∀ q, T q = ks 0 → |T q - ks 0| ≤ r := fun q hq => by
    rw [hq, sub_self, abs_zero]
    exact hr.le
  let e' : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧ T q < ks 0 + r},
      OrthonormalFrameB 3 E) :=
    e.comp ⟨fun q => ⟨q.1, q.2.1, q.2.2.trans_le (by linarith)⟩,
      continuous_subtype_val.subtype_mk _⟩
  -- the retiming
  have hx : ∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun j => (I j).segment (I j)) →
      T (heightSpace 1 x.toAmbient) ∈ Icc (ks 0 - r) (ks 0 + r) →
      |T (heightSpace 1 x.toAmbient) - ks 0| ≤ r ∧ r < x.2.1 0 ∧ x.2.1 0 < 2 := by
    intro x hx hTx
    have hq : |T (heightSpace 1 x.toAmbient) - ks 0| ≤ r :=
      abs_le.2 ⟨by linarith [hTx.1], by linarith [hTx.2]⟩
    have h0 : 0 - r < x.2.1 0 := (segment_self_apply (I 0) 0 x.2.2).1.symm.trans_lt (hx 0).1
    have h1 : sideValues i k 0 - r < x.2.1 1 ∧ x.2.1 1 < sideValues i k 1 + r :=
      ⟨(segment_self_apply (I 1) 0 x.2.2).1.symm.trans_lt (hx 1).1,
        (hx 1).2.trans_eq (segment_self_apply (I 1) _ x.2.2).2⟩
    refine ⟨hq, ?_⟩
    have hy : (heightSpace 1 x.toAmbient) 1 = x.2.1 0 := rfl
    have hz : (heightSpace 1 x.toAmbient) 0 = x.2.1 1 := rfl
    have ha := halfWidth_pos i
    have h2 := hmid _ hq (by
      rw [hz]
      fin_cases k <;> simp [sideValues] at h1 <;> rw [abs_le] <;> constructor <;>
        linarith [h1.1, h1.2])
    rw [hy] at h2
    rcases lt_abs.1 h2 with h2 | h2
    · exact ⟨h2, hy ▸ (abs_lt.1 (hregion _ hq)).2⟩
    · linarith
  obtain ⟨σ, -, -, hσ0, hσ1, -, hσG0, hσG1⟩ := exists_retimedEdge hT I I (c := ks 0) (a := ks 0 - r)
    (b := ks 0 + r) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨by linarith, by linarith⟩
    (hK.of_isClosed_subset (isClosed_Icc.preimage hT.continuous) fun q hq => by
      have h1 : ks 0 - r ≤ T q := hq.1
      have h2 : T q ≤ ks 0 + r := hq.2
      show |T q - ks 0| ≤ r
      exact abs_le.2 ⟨by linarith, by linarith⟩)
    (fun x hxb hTx => hreg _ (hx x hxb hTx).1)
    (fun x hxb hTx a j h1 h2 => by
      obtain ⟨hq, hy1, hy2⟩ := hx x hxb hTx
      rw [(segment_self_apply (I a) j _).1] at h1
      rw [(segment_self_apply (I a) j _).2] at h2
      fin_cases a
      · fin_cases j
        · exact absurd (show x.2.1 0 ≤ 0 + r from h2) (by linarith)
        · exact absurd (show 4 - r ≤ x.2.1 0 from h1) (by linarith)
      · have h1 : sideValues i k j - r ≤ x.2.1 1 := h1
        have h2 : x.2.1 1 ≤ sideValues i k j + r := h2
        rcases sideValues_cases i k j with hv | hv | hv <;> rw [hv] at h1 h2
        · refine exists_cutVector (hslice _ hq (le_trans ?_ (abs_le.2 (⟨by linarith, by linarith⟩ :
            -r ≤ x.2.1 1 - (centre g i - halfWidth g) ∧
              x.2.1 1 - (centre g i - halfWidth g) ≤ r)))) (by decide)
          have h := abs_abs_sub_abs_le_abs_sub (x.2.1 1 - centre g i) (-halfWidth g)
          rwa [abs_neg, abs_of_nonneg (halfWidth_pos i).le,
            show x.2.1 1 - centre g i - -halfWidth g =
              x.2.1 1 - (centre g i - halfWidth g) by ring] at h
        · have := hmiddle _ hq (show |x.2.1 1 - centre g i| ≤ r from
            abs_le.2 ⟨by linarith, by linarith⟩)
          linarith [show (heightSpace 1 x.toAmbient) 1 = x.2.1 0 from rfl]
        · refine exists_cutVector (hslice _ hq (le_trans ?_ (abs_le.2 (⟨by linarith, by linarith⟩ :
            -r ≤ x.2.1 1 - (centre g i + halfWidth g) ∧
              x.2.1 1 - (centre g i + halfWidth g) ≤ r)))) (by decide)
          have h := abs_abs_sub_abs_le_abs_sub (x.2.1 1 - centre g i) (halfWidth g)
          rwa [abs_of_nonneg (halfWidth_pos i).le, sub_sub] at h
      · obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ T (heightSpace 1 x.toAmbient) u ≠ 0 := by
          by_contra! h0
          exact hreg _ hq (ContinuousLinearMap.ext h0)
        exact ⟨u, hu, fun a' ha' => by rw [le_antisymm (Fin.le_last a') ha']; rfl⟩)
    e'
  let B := ((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op partObjIndex)
  -- the side
  have hside : B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op σ =
      (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
        (sideFace k).op).app (op ⦋0⦌) p := by
    refine Subtype.ext (Prod.ext ?_ (funext fun γ => ?_))
    · refine hσ0.trans ?_
      show I = fun l => (p.1.1 l).reindex _
      rw [hpI]
      funext l
      fin_cases k <;> fin_cases l <;>
        refine IntSimplex.ext (funext₂ fun n _ => ?_) (funext₂ fun n _ => ?_) <;>
        fin_cases n <;> rfl
    · obtain rfl : γ = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine hσG0.trans ?_
      show _ = p.1.2 0 ∩ {w | w.1.1.2 ∈ boxFamily fun l => (p.1.1 l).reindex
        (sideFace k l).toOrderHom}
      rw [hpG, hpI]
      have hface : ∀ z, z ∈ boxFamily (fun l =>
          (halfIntervals _ (monotone_cutValues i) (ks 0) hr l).reindex
            (sideFace k l).toOrderHom) ↔
          z ∈ boxFamily I := fun z =>
        forall_congr' fun l => by fin_cases k <;> fin_cases l <;> exact Iff.rfl
      ext w
      constructor
      · rintro ⟨q, u, hb, rfl⟩
        refine ⟨⟨⟨⟨q.1, q.2.1, q.2.2.trans_le (by linarith)⟩, u, rfl⟩, fun l => ?_⟩,
          (hface _).2 hb⟩
        have hl := ((hface _).2 hb) l
        exact ⟨((halfIntervals _ (monotone_cutValues i) (ks 0) hr l).a_mono 0 _
            (Fin.zero_le _) _).trans_lt hl.1,
          hl.2.trans_le ((halfIntervals _ (monotone_cutValues i) (ks 0) hr l).b_mono _ _
            (Fin.le_last _) _)⟩
      · rintro ⟨⟨⟨q, u, rfl⟩, -⟩, hb⟩
        have hb := (hface _).1 hb
        exact ⟨⟨q.1, (hb 2).1, (hb 2).2⟩, u, hb, rfl⟩
  -- the product
  have hbox2 : ∀ z, z ∈ boxFamily b.1.1 ↔ z ∈ boxFamily (sideIntervals i k hr) := fun z => by
    rw [hbI]
    exact forall_congr' fun j => by fin_cases j <;> exact Iff.rfl
  obtain ⟨p₁, hI₁, hG₁, hp₁⟩ := exists_stabilisedHalfDisc hΦ hβ b
    (hbI.symm ▸ (h.isHalfDiscBox_side hr hrη (fun q hq => hmid q (hlevel q hq))
      (fun q hq => hmiddle q (hlevel q hq)) hx₀ hx₀').2)
    hbG I (fun j => (congrFun hbI j).symm) e' hS
    (fun q hq hqb => ⟨⟨by linarith, by linarith⟩, hQ q hq ((hbox2 _).1 hqb)⟩)
    hf (fun q hq => hef ⟨q.1, q.2.1, q.2.2.trans_le (by linarith)⟩ hq) hq₀ hjoin
  have hend : B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op σ = p₁ := by
    refine Subtype.ext (Prod.ext (hσ1.trans hI₁.symm) (funext fun γ => ?_))
    obtain rfl : γ = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hσG1.trans hG₁.symm
  refine hp₁.trans (Eq.symm ?_)
  rw [← hside, ← hend]
  have hδ : ∀ k : Fin 2, SimplexCategory.δ (k.rev) = SimplexCategory.const ⦋0⦌ ⦋1⦌ k := fun k =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => by
      fin_cases k <;> fin_cases a <;> rfl))
  have h₀ : B.δ 1 σ = B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op σ := by
    rw [← hδ 0]
    rfl
  have h₁ : B.δ 0 σ = B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op σ := by
    rw [← hδ 1]
    rfl
  exact SSet.π₀.sound (SSet.Edge.mk (X := B) σ h₀ h₁)

end Stabilised

end FusionFieldTheory.Handles.Tower
