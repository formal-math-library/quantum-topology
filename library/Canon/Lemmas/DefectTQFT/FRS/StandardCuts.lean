/-
The standard cuts of the round sphere and of the flat disc.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.DefectTQFT.FRS.FlatCut
import Canon.Lemmas.DefectTQFT.FRS.RoundCut

/-!
# Standard cuts

The sphere with two bulk insertions cut along its equator, and the disc with two boundary
insertions cut along its horizontal diameter.

## Main definitions

* `DefectTQFT.RoundSheets.roundCut`: the cut sphere, two spheres.
* `DefectTQFT.FlatDisc.flatCut`: the cut disc, two discs.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set
open DefectTQFT.RoundSphere DefectTQFT.FRS
open scoped Manifold ContDiff Topology

namespace DefectTQFT.RoundSheets

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
  (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

theorem coord_ne_zero {x : Sheet} (hx : x ∉ spaceMap '' equator) : (coord x).2.2 ≠ 0 :=
  fun h => hx ⟨coord x, ⟨sqLength_coord x, h⟩, spaceMap_coord x⟩

theorem notMem_equator {x : Sheet} (hx : (coord x).2.2 ≠ 0) : x ∉ spaceMap '' equator := by
  rintro ⟨p, hp, rfl⟩
  exact hx ((congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (coord_spaceMap hp.1)).trans hp.2)

theorem polePt_notMem_equator (b : Bool) : toSheet (polePt b) ∉ spaceMap '' equator := by
  refine notMem_equator ?_
  rw [← spaceMap_pole, coord_spaceMap (by cases b <;> norm_num [sqLength, heightSign])]
  cases b <;> norm_num [heightSign]

theorem restMap_polePt (b : Bool) :
    restMap (toSheet (polePt b)) = compMap (!b) (toSheet (polePt b)) := by
  have e : (coord (toSheet (polePt b))).2.2 = heightSign b := by
    rw [← spaceMap_pole, coord_spaceMap (by cases b <;> norm_num [sqLength, heightSign])]
  cases b <;> simp [restMap, e, heightSign, compMap]

variable (i j i' j' : C)

/-- The objects `U` on the two spheres. -/
def cutLeft (l : Bool → C) (i i' : C) : Bool × Bool → C
  | (true, true) => i
  | (true, false) => l false
  | (false, true) => l true
  | (false, false) => i'

variable {i j i' j'} (φ₁ : bulkFields k A i j) (φ₂ : bulkFields k A i' j')

/-- The fields on the two spheres: the old ones at the old poles, `φ₁` and `φ₂` at the new. -/
def cutField : ∀ c, (cutLeft l i i' c ⊗ A) ⊗ cutLeft r j j' c ⟶ A
  | (true, true) => φ₁.1
  | (true, false) => φ false
  | (false, true) => φ true
  | (false, false) => φ₂.1

include hφ in
theorem cutField_mem : ∀ c, cutField φ φ₁ φ₂ c ∈
    bulkFields k A (cutLeft l i i' c) (cutLeft r j j' c)
  | (true, true) => φ₁.2
  | (true, false) => hφ false
  | (false, true) => hφ true
  | (false, false) => φ₂.2

/-- The old insertions and the two new ones among the poles of the two spheres. -/
def cutBulk : Bool ⊕ Bool ≃ Bool × Bool where
  toFun := Sum.elim (fun b => (!b, b)) fun b => (b, b)
  invFun c := if c.1 = c.2 then Sum.inr c.2 else Sum.inl c.2
  left_inv := by rintro (b | b) <;> cases b <;> rfl
  right_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- The radial projection is a collar of the equator of the two-point sphere. -/
theorem isCircleCollar_spherePair :
    IsCircleCollar (spherePair φ hφ) spaceMap (1 / 2) where
  width := by norm_num
  contMDiffOn := ⟨{p | 0 < sqLength p}, isOpen_sqLength_pos,
    fun p hp => lt_of_lt_of_eq one_pos hp.1.symm,
    fun p hp => (contMDiffAt_spaceMap hp).contMDiffWithinAt⟩
  injOn p hp q hq h := spaceMap_injOn hp.1 hq.1 h
  positive p hp v w _ _ h := isPositivePair_spaceMap (lt_of_lt_of_eq one_pos hp.1.symm) h
  interior := by
    rintro _ ⟨p, -, rfl⟩
    exact (BoundarylessManifold.isInteriorPoint (I := 𝓡∂ 2) (M := Sheet) (x := spaceMap p) :)
  bulk_notMem b := by
    rintro ⟨p, hp, h⟩
    have h' : spaceMap p = spaceMap (0, 0, heightSign b) := h.trans (spaceMap_pole b).symm
    have e := spaceMap_injOn hp.1 (by cases b <;> norm_num [sqLength, heightSign]) h'
    have hz : p.2.2 = 0 := hp.2
    rw [e] at hz
    cases b <;> norm_num [heightSign] at hz

/-- Real example: the two-point sphere cut along the equator is two two-point spheres. -/
def roundCut : CircleCut (spherePair φ hφ) spaceMap (1 / 2) i j i' j' φ₁ φ₂ where
  collar := isCircleCollar_spherePair φ hφ
  sheet := spherePairs (cutField φ φ₁ φ₂) (cutField_mem φ hφ φ₁ φ₂)
  rest := restMap
  cap := capMap
  rest_smooth x hx := ⟨contMDiffAt_restMap (coord_ne_zero hx),
    preservesAt_restMap (coord_ne_zero hx),
    iff_of_false (notMem_boundary_pairs _) (notMem_boundary_sheet x)⟩
  rest_injOn x hx y hy h := restMap_injOn (coord_ne_zero hx) (coord_ne_zero hy) h
  cap_smooth b := ⟨{p | 0 < sqLength p}, isOpen_sqLength_pos,
    fun p hp => lt_of_lt_of_eq one_pos hp.1.symm,
    fun p hp => (contMDiffAt_capMap b hp).contMDiffWithinAt⟩
  cap_positive b p hp := ⟨mem_interior_pairs _,
    fun v w _ _ h => isPositivePair_capMap b (lt_of_lt_of_eq one_pos hp.1.symm) h⟩
  cap_injective b c p q hp hq h := capMap_injective hp.1 hq.1 h
  overlap x hx b p hp := restMap_eq_capMap_iff (coord_ne_zero hx) hp.1
  cover y := by
    rcases cover_pairs y with ⟨x, hx, h⟩ | ⟨b, p, hp, h0, h⟩
    · exact Or.inl ⟨x, notMem_equator hx, h⟩
    · exact Or.inr ⟨b, p, ⟨hp, lt_of_lt_of_le (by norm_num) h0⟩, h⟩
  bulkEquiv := cutBulk
  bdryEquiv := Equiv.refl Empty
  bulk_old b := by
    refine ⟨(restMap_polePt b).symm, ⟨1, one_pos, ?_⟩, ?_, ?_, ?_⟩
    · refine Eq.trans ?_ (one_smul ℝ _).symm
      exact (mfderiv_restMap (coord_ne_zero (polePt_notMem_equator b)) _).symm
    all_goals cases b <;> rfl
  bulk_new b := by
    refine ⟨(congrArg (compMap b) (spaceMap_pole b)).symm, 1 / 2, by norm_num, ?_⟩
    exact (mfderiv_spaceMap_pole b _).trans
      (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => (1 / 2 : ℝ) • z) (mfderiv_capMap b _ _).symm)
  upper_field := ⟨rfl, rfl, rfl⟩
  lower_field := ⟨rfl, rfl, rfl⟩
  bdry_old b := b.elim
  segment_old x := absurd x.2.1 (notMem_boundary_sheet x.1)

end DefectTQFT.RoundSheets

namespace DefectTQFT.FlatDisc

open DefectTQFT.RoundSheets (cutBulk)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {ms : Bool → Mod C A} {c : Bool → C}
  (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
  (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b))

theorem halfDisc_eq (ε : ℝ) (b : Bool) :
    FRS.discCap ε b = disc ∩ {p : ℝ × ℝ | -ε < side b * p.2} := rfl

theorem isOpen_halfPlane (ε : ℝ) (b : Bool) : IsOpen {p : ℝ × ℝ | -ε < side b * p.2} :=
  isOpen_lt continuous_const (continuous_const.mul continuous_snd)

theorem flatCoord_ne_zero {x : Carrier} (hx : x ∉ flatPt '' chord) : (flatCoord x).2 ≠ 0 :=
  fun h => hx ⟨flatCoord x, ⟨flatCoord_mem x, h⟩, flatPt_flatCoord x⟩

theorem notMem_chord {x : Carrier} (hx : (flatCoord x).2 ≠ 0) : x ∉ flatPt '' chord := by
  rintro ⟨p, hp, rfl⟩
  exact hx ((congrArg (fun q : ℝ × ℝ => q.2) (flatCoord_flatPt hp.1)).trans hp.2)

theorem end_notMem_chord (b : Bool) : rimPath (endAngle b) ∉ flatPt '' chord := by
  refine notMem_chord ?_
  rw [flatCoord_end]
  cases b <;> norm_num [heightSign]

variable {U U' : C} (ψ₁ : boundaryFields k (ms true) (ms false) U)
  (ψ₂ : boundaryFields k (ms false) (ms true) U')

/-- The objects at the ends of the two discs. -/
def discsColour (c : Bool → C) (U U' : C) : Bool × Bool → C
  | (true, true) => U
  | (true, false) => c false
  | (false, true) => c true
  | (false, false) => U'

/-- The fields on the two discs. -/
def discsField : ∀ q : Bool × Bool, (ms q.2).X ⊗ discsColour c U U' q ⟶ (ms (!q.2)).X
  | (true, true) => ψ₁.1
  | (true, false) => ψ false
  | (false, true) => ψ true
  | (false, false) => ψ₂.1

include hψ in
theorem discsField_mem : ∀ q : Bool × Bool, discsField ψ ψ₁ ψ₂ q ∈
    boundaryFields k (ms q.2) (ms (!q.2)) (discsColour c U U' q)
  | (true, true) => ψ₁.2
  | (true, false) => hψ false
  | (false, true) => hψ true
  | (false, false) => ψ₂.2

include hψ in
/-- The flat coordinates give a collar of the horizontal diameter of the disc with two boundary
insertions. -/
theorem isIntervalCollar_discPair :
    IsIntervalCollar (discPair ms ψ hψ) flatPt (1 / 2) (ms true) (ms false) where
  width := by norm_num
  contMDiffOn := contMDiffOn_flatPt.mono fun p hp => hp.1
  injOn p hp q hq h := flatPt_injOn hp.1 hq.1 h
  positive p hp v w h := by
    rw [show discStrip (1 / 2) = disc ∩ {p : ℝ × ℝ | |p.2| < 1 / 2} from rfl]
    exact isPositivePair_flatPt hp.1 (isOpen_lt continuous_snd.abs continuous_const) hp.2 h
  boundary p hp := flatPt_mem_boundary_iff hp.1
  bulk_notMem b := b.elim
  bdry_notMem b := end_notMem_chord b
  left_label x hx := by
    refine if_pos ?_
    rw [hx, flatCoord_flatPt (by norm_num [disc])]
    norm_num
  right_label x hx := by
    refine if_neg ?_
    rw [hx, flatCoord_flatPt (by norm_num [disc])]
    norm_num

/-- Real example: the disc with two boundary insertions cut along the diameter is two discs. -/
def flatCut : IntervalCut (discPair ms ψ hψ) flatPt (1 / 2) (ms true) (ms false) U U' ψ₁ ψ₂ where
  collar := isIntervalCollar_discPair ψ hψ
  sheet := discPairs ms (discsField ψ ψ₁ ψ₂) (discsField_mem ψ hψ ψ₁ ψ₂)
  rest := discRest
  cap := discCapMap
  rest_smooth x hx := ⟨contMDiffAt_discRest (flatCoord_ne_zero hx),
    preservesAt_discRest (flatCoord_ne_zero hx), discRest_mem_boundary_iff (flatCoord_ne_zero hx)⟩
  rest_injOn x hx y hy h := discRest_injOn (flatCoord_ne_zero hx) (flatCoord_ne_zero hy) h
  cap_smooth b := (contMDiffOn_discCapMap b).mono fun p hp => hp.1
  cap_positive b p hp := ⟨discCapMap_mem_boundary_iff b hp.1, fun v w h => by
    rw [halfDisc_eq]
    exact isPositivePair_discCapMap b hp.1 (isOpen_halfPlane _ b) hp.2 h⟩
  cap_injective b c p q hp hq h := discCapMap_injective hp.1 hq.1 h
  overlap x hx b p hp := discRest_eq_discCapMap_iff (flatCoord_ne_zero hx) hp.1
  cover y := by
    rcases cover_discs y with ⟨x, hx, h⟩ | ⟨b, p, hp, h0, h⟩
    · exact Or.inl ⟨x, notMem_chord hx, h⟩
    · exact Or.inr ⟨b, p, ⟨hp, lt_of_lt_of_le (by norm_num) h0⟩, h⟩
  bulkEquiv := Equiv.refl Empty
  bdryEquiv := cutBulk
  bulk_old b := b.elim
  bdry_old b := by
    refine ⟨(discRest_end b).symm, ⟨1, one_pos, ?_⟩, ?_, ?_, ?_, ?_⟩
    · refine Eq.trans ?_ (one_smul ℝ _).symm
      exact (mfderiv_discRest (flatCoord_ne_zero (end_notMem_chord b)) _).symm
    all_goals cases b <;> rfl
  bdry_new b := ⟨(congrArg (discComp b) (flatPt_pole b)).symm,
    (isBoundaryPositive_discComp_iff b).2 (isBoundaryPositive_endVec b)⟩
  upper_field := ⟨rfl, rfl, rfl, rfl⟩
  lower_field := ⟨rfl, rfl, rfl, rfl⟩
  segment_old x y _ h := by
    have hy : sidesLabel ms y.1 = sideLabel ms x.1 := by
      rw [← h]
      unfold discRest
      split_ifs <;> rfl
    exact hy

end DefectTQFT.FlatDisc

end
