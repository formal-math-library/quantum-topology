/-
Tests for oriented gluing data.
-/
import Canon.Geometry.Manifold.Bordism.OrientedGluing
import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Bicategory
import Mathlib.Logic.Equiv.Bool
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Convex.Topology

/-!
# Tests for oriented gluing data

* `Bordism.OrientedGluingData`: a region is glued to itself by the identity, the bijection from
  `j` to `i` is the inverse of the one from `i` to `j`, and around a triple intersection the
  composite of the three bijections is the identity.  Around a circle of three regions without a
  triple intersection the composite need not be the identity (`circle`); where the three regions
  have a common point, no gluing data exchange the sheets once around.  Two connected regions of
  the plane which overlap in two half planes may be glued by the identity over one and by the
  exchange over the other (`slit`), which gives the connected double cover of the punctured
  plane.  A positive sheet is never glued to a negative sheet.  For a curve over the real line
  with a valley and a peak and three charts, the sheets `c⁺`, `a⁺`, `b⁻` are glued on the two
  overlaps (`zigzag`).  For signed sheet sets they are the gluing data of the unsigned sheets
  which keep the signs (`signedEquiv`); over a cover of the plane by connected regions these are
  the same as gluing data of sheet data for the empty graphic (`sheetGlueEquiv`, `toSheetData`,
  `exists_stripSheetData`).
* `Bordism.OrientedFoldSheetData`: the set `T = {t₊, t₋}` has exactly two elements; forgetting
  the signs gives the unoriented fold sheet data `(S₊ ⊔ S₋, T)` of `GenericMap.FoldSheetData`;
  the quadruples are the oriented sheet data at one fold arc of
  `GenericMap.OrientedFoldsSheetData`.  Their sets of sheets are finite: none has the natural
  numbers as positive or as negative sheets (`not_exists_pos_nat`).
* `Bordism.OrientedFoldSheetData.IsOrientedGluing`: the identity is oriented, and inverses and
  composites of oriented gluing data are oriented.  Fold gluing data are oriented exactly when
  they keep the signs of the sheets and send `t₊` to `t̄₊`; the matching of the fold sheets is
  then determined, so that oriented gluing data are the same as pairs of bijections,
  `|S₊|! * |S₋|!` of them from a quadruple to itself (both sets of sheets are finite).  The exchange of
  a positive and a negative sheet is not oriented.  Gluing data of the unoriented fold sheet data
  (`GenericMap.FoldGluingData`) which keep the signs of the sheets are oriented exactly when
  they fix `t₊`; the exchange of `t₊` and `t₋` is such a datum of `boolFold` which is not
  oriented.
-/

namespace Bordism

namespace OrientedGluingData

universe u v w

variable {X : Type u} [TopologicalSpace X] {ι : Type v} {U : ι → Set X} {Pos Neg : ι → Type w}

/-- A region is glued to itself by the identity of its positive sheets, on every component. -/
theorem pos_self (g : OrientedGluingData U Pos Neg) (i : ι)
    (c : ConnectedComponents ↥(U i ∩ U i)) : g.pos i i c = Equiv.refl (Pos i) := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  exact Equiv.ext fun x => (g.pos i i (.mk ⟨y, hy⟩)).injective
    (congrArg (fun e => e x) (g.pos_cocycle i i i y hy.1 hy.1 hy.1))

/-- A region is glued to itself by the identity of its negative sheets, on every component. -/
theorem neg_self (g : OrientedGluingData U Pos Neg) (i : ι)
    (c : ConnectedComponents ↥(U i ∩ U i)) : g.neg i i c = Equiv.refl (Neg i) := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  exact Equiv.ext fun x => (g.neg i i (.mk ⟨y, hy⟩)).injective
    (congrArg (fun e => e x) (g.neg_cocycle i i i y hy.1 hy.1 hy.1))

/-- Near a point of the overlap the bijection from the region `j` to the region `i` is the
inverse of the bijection from `i` to `j`. -/
theorem pos_symm (g : OrientedGluingData U Pos Neg) (i j : ι) (y : X) (hi : y ∈ U i)
    (hj : y ∈ U j) : (g.pos i j (.mk ⟨y, hi, hj⟩)).symm = g.pos j i (.mk ⟨y, hj, hi⟩) := by
  have hc := g.pos_cocycle i j i y hi hj hi
  rw [pos_self] at hc
  exact Equiv.ext fun x => by
    simpa using
      (congrArg (fun e => e ((g.pos i j (.mk ⟨y, hi, hj⟩)).symm x)) hc).symm

/-- Around a point of three regions the composite of the three bijections is the identity. -/
theorem trans_trans_eq_refl (g : OrientedGluingData U Pos Neg) (i j k : ι) (y : X)
    (hi : y ∈ U i) (hj : y ∈ U j) (hk : y ∈ U k) :
    (g.pos i j (.mk ⟨y, hi, hj⟩)).trans ((g.pos j k (.mk ⟨y, hj, hk⟩)).trans
      (g.pos k i (.mk ⟨y, hk, hi⟩))) = Equiv.refl (Pos i) := by
  rw [← Equiv.trans_assoc, g.pos_cocycle i j k y hi hj hk, ← pos_symm g i k y hi hk]
  exact Equiv.self_trans_symm _

/-- The bijection of all sheets `S₊ i ⊔ S₋ i ≅ S₊ j ⊔ S₋ j` which oriented gluing data give on
a component of an overlap: gluing data of the sheet data without signs. -/
def toSum (g : OrientedGluingData U Pos Neg) (i j : ι) (c : ConnectedComponents ↥(U i ∩ U j)) :
    Pos i ⊕ Neg i ≃ Pos j ⊕ Neg j :=
  Equiv.sumCongr (g.pos i j c) (g.neg i j c)

/-- A positive sheet is glued to a positive sheet and a negative sheet to a negative sheet. -/
theorem isLeft_toSum (g : OrientedGluingData U Pos Neg) (i j : ι)
    (c : ConnectedComponents ↥(U i ∩ U j)) (s : Pos i ⊕ Neg i) :
    (g.toSum i j c s).isLeft = s.isLeft := by
  cases s <;> rfl

/-- The bijections of all sheets satisfy the cocycle condition at the points of three regions. -/
theorem toSum_cocycle (g : OrientedGluingData U Pos Neg) (i j k : ι) (y : X)
    (hi : y ∈ U i) (hj : y ∈ U j) (hk : y ∈ U k) :
    (g.toSum i j (.mk ⟨y, hi, hj⟩)).trans (g.toSum j k (.mk ⟨y, hj, hk⟩)) =
      g.toSum i k (.mk ⟨y, hi, hk⟩) := by
  rw [toSum, toSum, toSum, ← g.pos_cocycle i j k y hi hj hk,
    ← g.neg_cocycle i j k y hi hj hk]
  exact Equiv.ext fun s => by cases s <;> rfl

/-- The oriented gluing data which glue constant sheet data by identities. -/
def const (U : ι → Set X) (P N : Type w) : OrientedGluingData U (fun _ => P) (fun _ => N) where
  pos _ _ _ := Equiv.refl P
  neg _ _ _ := Equiv.refl N
  pos_cocycle _ _ _ _ _ _ _ := rfl
  neg_cocycle _ _ _ _ _ _ _ := rfl

/-- Three regions around a circle of three points: the region `i` holds the points `i` and
`i + 1`.  Any two of them overlap, and no point lies in all three. -/
def circleCover : Fin 3 → Set (Fin 3) := fun i => {i, i + 1}

/-- Any two regions of the circle overlap. -/
theorem circleCover_inter (i j : Fin 3) : (circleCover i ∩ circleCover j).Nonempty := by
  fin_cases i <;> fin_cases j <;> simp [circleCover, Set.Nonempty]

/-- No point of the circle lies in all three regions. -/
theorem circleCover_triple : circleCover 0 ∩ circleCover 1 ∩ circleCover 2 = ∅ := by
  ext x
  fin_cases x <;> simp [circleCover]

/-- The transition between the regions `i` and `j` of the circle: the exchange of the two
positive sheets between the regions `0` and `2`, the identity otherwise. -/
def circleTransition (i j : Fin 3) : Bool ≃ Bool :=
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then Equiv.boolNot else Equiv.refl Bool

/-- Oriented gluing data around the circle, for two positive sheets and no negative sheet over
each region, with the two sheets exchanged once around the circle: the sheet data of the
connected double cover of the circle. -/
def circle : OrientedGluingData circleCover (fun _ => Bool) (fun _ => Empty) where
  pos i j _ := circleTransition i j
  neg _ _ _ := Equiv.refl Empty
  pos_cocycle i j k y hi hj hk := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | (ext b; cases b <;> rfl)
      | (exfalso; fin_cases y <;> simp [circleCover] at hi hj hk)
  neg_cocycle _ _ _ _ _ _ _ := rfl

/-- Without a triple intersection the composite of the three bijections around the circle need
not be the identity: some oriented gluing data exchange the two sheets once around. -/
theorem exists_circle_exchange :
    ∃ g : OrientedGluingData circleCover (fun _ => Bool) (fun _ => Empty),
      (g.pos 0 1 (.mk ⟨1, by simp [circleCover], by simp [circleCover]⟩)).trans
        ((g.pos 1 2 (.mk ⟨2, by simp [circleCover], by simp [circleCover]⟩)).trans
          (g.pos 2 0 (.mk ⟨0, by simp [circleCover], by simp [circleCover]⟩))) =
        Equiv.boolNot :=
  ⟨circle, Equiv.ext fun b => by cases b <;> rfl⟩

/-- Where three regions have a common point, no oriented gluing data exchange two sheets once
around: the cocycle condition forbids it. -/
theorem not_exists_exchange_of_triple :
    ¬ ∃ g : OrientedGluingData (fun _ : Fin 3 => (Set.univ : Set Unit)) (fun _ => Bool)
        (fun _ => Empty),
      (g.pos 0 1 (.mk ⟨(), trivial, trivial⟩)).trans
        ((g.pos 1 2 (.mk ⟨(), trivial, trivial⟩)).trans
          (g.pos 2 0 (.mk ⟨(), trivial, trivial⟩))) =
        Equiv.boolNot := by
  rintro ⟨g, hg⟩
  have h := trans_trans_eq_refl g 0 1 2 () trivial trivial trivial
  exact absurd (congrArg (fun e => e true) (h.symm.trans hg)) (by decide)

/-- Two regions of the plane: without the closed ray to the left of the origin, and without
the closed ray to the right of it.  Their overlap is the two open half planes off the axis. -/
def slitCover (b : Bool) : Set (Fin 2 → ℝ) :=
  {p | (if b then 0 < p 0 else p 0 < 0) ∨ p 1 ≠ 0}

/-- Both slit regions are connected. -/
theorem isConnected_slitCover (b : Bool) : IsConnected (slitCover b) := by
  have hlin : ∀ k : Fin 2, IsLinearMap ℝ fun v : Fin 2 → ℝ => v k :=
    fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let A : Set (Fin 2 → ℝ) := {p | if b then 0 < p 0 else p 0 < 0}
  have hA : IsPreconnected A := by
    cases b
    · exact ((convex_Iio (0 : ℝ)).is_linear_preimage (hlin 0)).isPreconnected
    · exact ((convex_Ioi (0 : ℝ)).is_linear_preimage (hlin 0)).isPreconnected
  let s : ℝ := if b then 1 else -1
  have hs : ∀ t : ℝ, ![s, t] ∈ A := fun t => by cases b <;> simp [A, s]
  have hUp := ((convex_Ioi (0 : ℝ)).is_linear_preimage (hlin 1)).isPreconnected
  have hDown := ((convex_Iio (0 : ℝ)).is_linear_preimage (hlin 1)).isPreconnected
  have h₁ := hA.union ![s, 1] (hs 1) (show (0 : ℝ) < 1 by norm_num) hUp
  have h₂ := h₁.union ![s, -1] (Or.inl (hs (-1))) (show (-1 : ℝ) < 0 by norm_num) hDown
  refine ⟨⟨![s, 1], Or.inr (by simp)⟩, ?_⟩
  convert h₂ using 1
  ext p
  simp only [slitCover, A, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi,
    Set.mem_Iio, ne_iff_lt_or_gt]
  tauto

/-- Whether a point of an overlap of slit regions is a point of two different regions in the
lower half plane. -/
noncomputable def slitSide (a b : Bool) (x : ↥(slitCover a ∩ slitCover b)) : Bool :=
  decide (a ≠ b) && decide (x.1 1 < 0)

/-- The side is locally constant. -/
theorem continuous_slitSide (a b : Bool) : Continuous (slitSide a b) := by
  rw [continuous_discrete_rng]
  intro t
  by_cases hab : a = b
  · have : slitSide a b = fun _ => false := funext fun x => by simp [slitSide, hab]
    rw [this]
    exact isOpen_const
  have hne : ∀ x : ↥(slitCover a ∩ slitCover b), x.1 1 ≠ 0 := fun x h => by
    have h₁ := x.2.1
    have h₂ := x.2.2
    cases a <;> cases b <;> simp_all [slitCover] <;> linarith
  have hc : Continuous fun x : ↥(slitCover a ∩ slitCover b) => x.1 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  cases t
  · convert isOpen_lt (continuous_const (y := (0 : ℝ))) hc using 1
    ext x
    simp [slitSide, hab]
    exact ⟨fun h => lt_of_le_of_ne h (hne x).symm, le_of_lt⟩
  · convert isOpen_lt hc (continuous_const (y := (0 : ℝ))) using 1
    ext x
    simp [slitSide, hab]

/-- The double cover of the punctured plane: two positive sheets, glued by the identity over the
upper and by the exchange over the lower component of the overlap of the two regions. -/
noncomputable def slit : OrientedGluingData slitCover (fun _ => Bool) (fun _ => Empty) where
  pos a b c := if (continuous_slitSide a b).connectedComponentsLift c then Equiv.boolNot
    else Equiv.refl Bool
  neg _ _ _ := Equiv.refl Empty
  pos_cocycle a b c y ha hb hc := by
    simp only [Continuous.connectedComponentsLift_apply_coe, slitSide]
    by_cases h : y 1 < 0 <;> cases a <;> cases b <;> cases c <;> ext x <;> cases x <;> simp [h]
  neg_cocycle _ _ _ _ _ _ _ := rfl

/-- An overlap is glued component by component: two connected regions may be glued by the
identity over one component of their overlap and by the exchange over another. -/
theorem exists_slit_exchange :
    ∃ g : OrientedGluingData slitCover (fun _ => Bool) (fun _ => Empty),
      g.pos false true (.mk ⟨![0, 1], Or.inr (by simp), Or.inr (by simp)⟩) = Equiv.refl Bool ∧
      g.pos false true (.mk ⟨![0, -1], Or.inr (by simp), Or.inr (by simp)⟩) = Equiv.boolNot :=
  ⟨slit, by simp [slit, slitSide], by simp [slit, slitSide]⟩

/-- Three charts of the real line, for a curve over it with a valley at `0` and a peak at `3`:
the chart `(-∞, 1)` of the valley, the chart `(0, 3)` without singularities and the chart
`(2, ∞)` of the peak. -/
def zigzagCover : Fin 3 → Set ℝ
  | 0 => Set.Iio 1
  | 1 => Set.Ioo 0 3
  | 2 => Set.Ioi 2

/-- The chart without singularities overlaps the chart of the valley and the chart of the peak,
and these two do not overlap. -/
theorem zigzagCover_inter :
    (zigzagCover 0 ∩ zigzagCover 1).Nonempty ∧ (zigzagCover 1 ∩ zigzagCover 2).Nonempty ∧
      ¬ (zigzagCover 0 ∩ zigzagCover 2).Nonempty := by
  refine ⟨⟨1 / 2, ?_⟩, ⟨5 / 2, ?_⟩, ?_⟩
  · norm_num [zigzagCover]
  · norm_num [zigzagCover]
  · rintro ⟨x, h₁, h₂⟩
    exact absurd (lt_trans (show (2 : ℝ) < x from h₂) (show x < 1 from h₁)) (by norm_num)

/-- The positive sheets of the curve over the overlaps of the three charts.  Over the chart
without singularities they are the two sheets `c⁺ = true` and `a⁺ = false`; over the chart of
the valley and over the chart of the peak they are `S₊ ⊔ {t₊}`, one sheet of `S₊` and the
positive sheet `t₊` of the fold. -/
def zigzagPos : Fin 3 → Type
  | 0 => Unit ⊕ Unit
  | 1 => Bool
  | 2 => Unit ⊕ Unit

/-- The bijection `{s} ⊔ {t} ≅ Bool` which sends `s` to `b` and `t` to the other truth value. -/
def sumUnitEquivBool (b : Bool) : Unit ⊕ Unit ≃ Bool where
  toFun := Sum.elim (fun _ => b) (fun _ => !b)
  invFun x := if x = b then .inl () else .inr ()
  left_inv := by rintro (⟨⟩ | ⟨⟩) <;> cases b <;> rfl
  right_inv x := by cases x <;> cases b <;> rfl

/-- The positive sheets over each chart as sheets `c⁺`, `a⁺` of the curve: at the valley the
sheet of `S₊` is `c⁺` and the fold sheet `t₊` is `a⁺`; at the peak the sheet of `S₊` is `a⁺` and
the fold sheet `t₊` is `c⁺`. -/
def zigzagSheet : ∀ i, zigzagPos i ≃ Bool
  | 0 => sumUnitEquivBool true
  | 1 => Equiv.refl Bool
  | 2 => sumUnitEquivBool false

/-- Oriented gluing data on the overlaps of the three charts of a curve with a valley and a
peak, with positive sheets `c⁺`, `a⁺` and one negative sheet `b⁻`: on each overlap the sheets
are glued as sheets of the curve. -/
def zigzag : OrientedGluingData zigzagCover zigzagPos (fun _ => Unit) where
  pos i j _ := (zigzagSheet i).trans (zigzagSheet j).symm
  neg _ _ _ := Equiv.refl Unit
  pos_cocycle i j k _ _ _ _ := by
    ext x
    simp
  neg_cocycle _ _ _ _ _ _ _ := rfl

/-- From the chart of the valley through the chart without singularities to the chart of the
peak, the sheet of `S₊` at the valley is glued to the fold sheet `t₊` of the peak, and the fold
sheet `t₊` of the valley to the sheet of `S₊` at the peak. -/
theorem zigzag_pos_trans (c : ConnectedComponents ↥(zigzagCover 0 ∩ zigzagCover 1))
    (d : ConnectedComponents ↥(zigzagCover 1 ∩ zigzagCover 2)) :
    (zigzag.pos 0 1 c).trans (zigzag.pos 1 2 d) = Equiv.sumComm Unit Unit :=
  Equiv.ext fun x => by rcases x with ⟨⟩ | ⟨⟩ <;> rfl

/-! ### Covers of the plane with finite signed sheet sets -/

section Signed

variable {S : ι → Type} (sgn : ∀ i, S i → ℤˣ)

/-- Gluing data of sheet data without signs on overlaps without singularities, keeping the sign
`sgn` of every sheet: a bijection `S i ≅ S j` for every component of every overlap, with the
cocycle condition. -/
def SignedGluing (U : ι → Set X) (sgn : ∀ i, S i → ℤˣ) :=
  {φ : ∀ i j, ConnectedComponents ↥(U i ∩ U j) → (S i ≃ S j) //
    (∀ i j c s, sgn j (φ i j c s) = sgn i s) ∧
      ∀ i j k y (hi : y ∈ U i) (hj : y ∈ U j) (hk : y ∈ U k),
        (φ i j (.mk ⟨y, hi, hj⟩)).trans (φ j k (.mk ⟨y, hj, hk⟩)) = φ i k (.mk ⟨y, hi, hk⟩)}

/-- The sheets are the positive sheets and the negative sheets. -/
def signSplit (i : ι) : {s // sgn i s = 1} ⊕ {s // sgn i s = -1} ≃ S i where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun s := if h : sgn i s = 1 then .inl ⟨s, h⟩ else
    .inr ⟨s, (Int.units_eq_one_or _).resolve_left h⟩
  left_inv := by
    rintro (⟨s, h⟩ | ⟨s, h⟩)
    · simp [h]
    · simp [h]
  right_inv s := by
    by_cases h : sgn i s = 1 <;> simp [h]

/-- With `S₊ i` and `S₋ i` the sheets of sign `1` and `-1`, oriented gluing data are the same as
gluing data of the unsigned sheet sets which keep the signs. -/
def signedEquiv :
    SignedGluing U sgn ≃
      OrientedGluingData U (fun i => {s // sgn i s = 1}) (fun i => {s // sgn i s = -1}) where
  toFun φ :=
    { pos := fun i j c => (φ.1 i j c).subtypeEquiv fun s => by rw [φ.2.1 i j c s]
      neg := fun i j c => (φ.1 i j c).subtypeEquiv fun s => by rw [φ.2.1 i j c s]
      pos_cocycle := fun i j k y hi hj hk => Equiv.ext fun s =>
        Subtype.ext (congrArg (fun e => e s.1) (φ.2.2 i j k y hi hj hk))
      neg_cocycle := fun i j k y hi hj hk => Equiv.ext fun s =>
        Subtype.ext (congrArg (fun e => e s.1) (φ.2.2 i j k y hi hj hk)) }
  invFun g :=
    ⟨fun i j c => (signSplit sgn i).symm.trans ((g.toSum i j c).trans (signSplit sgn j)),
      fun i j c s => by
        obtain ⟨a, rfl⟩ := (signSplit sgn i).surjective s
        rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
        rcases a with a | a
        · exact (g.pos i j c a).2.trans a.2.symm
        · exact (g.neg i j c a).2.trans a.2.symm,
      fun i j k y hi hj hk => Equiv.ext fun s => by
        simp [← congrArg (fun e => e ((signSplit sgn i).symm s))
          (toSum_cocycle g i j k y hi hj hk)]⟩
  left_inv φ := Subtype.ext <| funext fun i => funext fun j => funext fun c => Equiv.ext fun s => by
    obtain ⟨a, rfl⟩ := (signSplit sgn i).surjective s
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
    rcases a with a | a <;> rfl
  right_inv g := by
    obtain ⟨pos, neg, hp, hn⟩ := g
    simp only [OrientedGluingData.mk.injEq]
    constructor <;> funext i j c <;> refine Equiv.ext fun a => Subtype.ext ?_
    · simp [toSum, signSplit, a.2]
    · simp [toSum, signSplit, a.2]

/-- Without a singular locus, sign-keeping gluing data are the same as the bijections on the
components of `(U i ∩ U j) ∖ ∅` with the cocycle law, the gluing part of sheet data, which keep
the signs. -/
def sheetGlueEquiv {X : Type} [TopologicalSpace X] {U : ι → Set X} :
    SignedGluing U sgn ≃
      {glue : ∀ i j, ConnectedComponents ↥((U i ∩ U j) \ ∅) → (S i ≃ S j) //
        (∀ i j c s, sgn j (glue i j c s) = sgn i s) ∧
          ∀ i j k (y : X) (h : y ∈ (U i ∩ U j ∩ U k) \ ∅),
            (glue i j (.mk ⟨y, h.1.1, h.2⟩)).trans (glue j k (.mk ⟨y, ⟨h.1.1.2, h.1.2⟩, h.2⟩)) =
              glue i k (.mk ⟨y, ⟨h.1.1.1, h.1.2⟩, h.2⟩)} where
  toFun φ := ⟨fun i j c => φ.1 i j (GenericMap.componentsIncl Set.sdiff_subset c),
    fun i j c s => φ.2.1 i j _ s, fun i j k y h => φ.2.2 i j k y h.1.1.1 h.1.1.2 h.1.2⟩
  invFun D := ⟨fun i j c => D.1 i j (GenericMap.componentsIncl
      (fun _ hx => ⟨hx, Set.notMem_empty _⟩) c),
    fun i j c s => D.2.1 i j _ s,
    fun i j k y hi hj hk => D.2.2 i j k y ⟨⟨⟨hi, hj⟩, hk⟩, Set.notMem_empty _⟩⟩
  left_inv φ := Subtype.ext <| funext fun i => funext fun j => funext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  right_inv D := Subtype.ext <| funext fun i => funext fun j => funext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

end Signed

/-- The local datum with the finite sheet set `S` and no arc. -/
def noArc (S : Type) [Finite S] : GenericMap.FoldsSheetData 0 where
  S := S
  T := Fin.elim0
  card_T k := k.elim0

/-- Without arcs the sheets over the one region are the set `S`. -/
def noArcEquiv (S : Type) [Finite S] (r : Fin 0 → Bool) : (noArc S).Region r ≃ S :=
  haveI : IsEmpty {k : Fin 0 // r k = true} := ⟨fun k => k.1.elim0⟩
  Equiv.sumEmpty _ _

/-- On a cover of the plane by connected regions, with finitely many signed sheets over each and
no singularity, sign-keeping gluing data are gluing data of sheet data for the empty graphic. -/
noncomputable def toSheetData {ι : Type} {U : ι → Set (Fin 2 → ℝ)} {S : ι → Type}
    [∀ i, Finite (S i)] {sgn : ∀ i, S i → ℤˣ} (φ : SignedGluing U sgn)
    (hU : ∀ i, IsConnected (U i)) :
    GenericMap.SheetData (∅ : Set (Fin 2 → ℝ)) (fun _ => .folds 0) U where
  loc i := .folds (noArc (S i))
  kind_loc _ := rfl
  region i :=
    haveI : PreconnectedSpace ↥(U i \ ∅) :=
      Subtype.preconnectedSpace (by simpa using (hU i).isPreconnected)
    haveI : Nonempty ↥(U i \ ∅) := ((hU i).nonempty.mono (by simp)).to_subtype
    haveI : Nonempty (ConnectedComponents ↥(U i \ ∅)) :=
      ⟨ConnectedComponents.mk (Classical.arbitrary _)⟩
    haveI : Unique (ConnectedComponents ↥(U i \ ∅)) := uniqueOfSubsingleton (Classical.arbitrary _)
    Equiv.ofUnique _ (Fin 0 → Bool)
  glue i j c := (noArcEquiv (S i) _).trans
    (((sheetGlueEquiv sgn φ).1 i j c).trans (noArcEquiv (S j) _).symm)
  cocycle i j k y h := Equiv.ext fun s => by
    refine Eq.trans ?_ (congrArg (fun e => (noArcEquiv (S k) _).symm (e (noArcEquiv (S i) _ s)))
      ((sheetGlueEquiv sgn φ).2.2 i j k y h))
    simp only [Equiv.trans_apply]
    exact congrArg (fun t => (noArcEquiv (S k) _).symm ((sheetGlueEquiv sgn φ).1 j k _ t))
      ((noArcEquiv (S j) _).apply_symm_apply _)

/-- On each component of an overlap the gluing of the sheet data is the given bijection. -/
theorem toSheetData_glue {ι : Type} {U : ι → Set (Fin 2 → ℝ)} {S : ι → Type}
    [∀ i, Finite (S i)] {sgn : ∀ i, S i → ℤˣ} (φ : SignedGluing U sgn)
    (hU : ∀ i, IsConnected (U i)) (i j : ι) (x : Fin 2 → ℝ) (h : x ∈ (U i ∩ U j) \ ∅)
    (s : S i) :
    noArcEquiv (S j) _ ((toSheetData φ hU).glue i j (.mk ⟨x, h⟩) ((noArcEquiv (S i) _).symm s)) =
      φ.1 i j (.mk ⟨x, h.1⟩) s :=
  ((noArcEquiv (S j) _).apply_symm_apply _).trans
    (congrArg (φ.1 i j (.mk ⟨x, h.1⟩)) ((noArcEquiv (S i) _).apply_symm_apply s))

/-- The three strips of the plane over the charts of the line. -/
def stripCover (i : Fin 3) : Set (Fin 2 → ℝ) := (fun v => v 0) ⁻¹' zigzagCover i

/-- Each strip is connected. -/
theorem isConnected_stripCover (i : Fin 3) : IsConnected (stripCover i) := by
  have hlin : IsLinearMap ℝ fun v : Fin 2 → ℝ => v 0 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  fin_cases i
  · exact ⟨⟨fun _ => 0, by norm_num [stripCover, zigzagCover]⟩,
      ((convex_Iio (1 : ℝ)).is_linear_preimage hlin).isPreconnected⟩
  · exact ⟨⟨fun _ => 1, by norm_num [stripCover, zigzagCover]⟩,
      ((convex_Ioo (0 : ℝ) 3).is_linear_preimage hlin).isPreconnected⟩
  · exact ⟨⟨fun _ => 3, by norm_num [stripCover, zigzagCover]⟩,
      ((convex_Ioi (2 : ℝ)).is_linear_preimage hlin).isPreconnected⟩

/-- Over three strips of the plane, each with a positive and a negative sheet, sign-keeping gluing
data exist and give sheet data for the empty graphic. -/
theorem exists_stripSheetData :
    Nonempty (SignedGluing stripCover fun (_ : Fin 3) (b : Bool) => if b then 1 else -1) ∧
      Nonempty (GenericMap.SheetData (∅ : Set (Fin 2 → ℝ)) (fun _ => .folds 0) stripCover) :=
  let φ : SignedGluing stripCover fun (_ : Fin 3) (b : Bool) => if b then 1 else -1 :=
    ⟨fun _ _ _ => Equiv.refl Bool, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  ⟨⟨φ⟩, ⟨toSheetData φ isConnected_stripCover⟩⟩

end OrientedGluingData

namespace OrientedFoldSheetData

universe u

/-- The quadruple `(S₊, S₋, {t₊}, {t₋})` with `S₊ = {0}`, `S₋ = {1}` and `T = Bool`, where
`t₊ = true` and `t₋ = false`. -/
def boolFold : OrientedFoldSheetData.{0} where
  Pos := ({0} : Set ℕ)
  Neg := ({1} : Set ℕ)
  Fold := Bool
  tPos := true
  tNeg := false
  tPos_ne_tNeg := Bool.noConfusion
  eq_tPos_or_eq_tNeg t := by cases t <;> simp

/-- The bijection of `T = {t₊, t₋}` with the truth values which sends `t₊` to `true` and `t₋` to
`false`. -/
noncomputable def foldEquivBool (F : OrientedFoldSheetData.{u}) : F.Fold ≃ Bool where
  toFun t := @decide (t = F.tPos) (Classical.propDecidable _)
  invFun b := if b then F.tPos else F.tNeg
  left_inv t := by
    rcases F.eq_tPos_or_eq_tNeg t with rfl | rfl
    · simp
    · simp [F.tPos_ne_tNeg.symm]
  right_inv b := by
    cases b
    · simp [F.tPos_ne_tNeg.symm]
    · simp

/-- The bijection of `T` with the truth values sends `t₊` to `true`. -/
theorem foldEquivBool_tPos (F : OrientedFoldSheetData.{u}) : F.foldEquivBool F.tPos = true := by
  simp [foldEquivBool]

/-- The bijection of `T` with the truth values sends `t₋` to `false`. -/
theorem foldEquivBool_tNeg (F : OrientedFoldSheetData.{u}) : F.foldEquivBool F.tNeg = false := by
  simp [foldEquivBool, F.tPos_ne_tNeg.symm]

/-- The set `T = {t₊, t₋}` has exactly two elements. -/
theorem card_fold (F : OrientedFoldSheetData.{u}) : Nat.card F.Fold = 2 := by
  rw [Nat.card_congr F.foldEquivBool, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- No quadruple has a set `T` of three elements, or of one element. -/
theorem card_fold_ne (F : OrientedFoldSheetData.{u}) :
    Nat.card F.Fold ≠ 3 ∧ Nat.card F.Fold ≠ 1 := by
  rw [card_fold]
  exact ⟨by decide, by decide⟩

/-- The sheets are finitely many: no quadruple has the natural numbers as its positive sheets,
or as its negative sheets. -/
theorem not_exists_pos_nat :
    ¬ ∃ F : OrientedFoldSheetData.{0}, Nonempty (F.Pos ≃ ℕ) ∨ Nonempty (F.Neg ≃ ℕ) := by
  rintro ⟨F, h | h⟩
  · exact h.elim fun e => not_finite_iff_infinite.2 inferInstance (Finite.of_equiv _ e)
  · exact h.elim fun e => not_finite_iff_infinite.2 inferInstance (Finite.of_equiv _ e)

/-- Forgetting the signs: the unoriented fold sheet data `(S₊ ⊔ S₋, {t₊, t₋})`. -/
def toFoldSheetData (F : OrientedFoldSheetData.{0}) :
    GenericMap.FoldSheetData where
  S := F.Pos ⊕ F.Neg
  T _ := F.Fold
  card_T _ := F.card_fold

/-- The bijection of the truth values with the two signs: `true` is `1` and `false` is `-1`. -/
def boolSign : Bool ≃ ℤˣ where
  toFun b := if b then 1 else -1
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by rcases Int.units_eq_one_or x with rfl | rfl <;> decide

/-- The oriented sheet data at one fold arc which a quadruple gives: the positive sheets have
sign `1`, the negative sheets sign `-1`, and `t₊`, `t₋` the signs `1`, `-1`. -/
noncomputable def toOrientedFoldsSheetData (F : OrientedFoldSheetData.{0}) :
    GenericMap.OrientedFoldsSheetData 1 where
  toFoldsSheetData := F.toFoldSheetData
  sign := Sum.elim (fun _ => 1) (fun _ => -1)
  signT _ := F.foldEquivBool.trans boolSign

/-- The quadruple which oriented sheet data at one fold arc give: `S₊` and `S₋` are the sheets
of sign `1` and `-1`, and `t₊`, `t₋` the two sheets of the fold of sign `1` and `-1`. -/
def ofOrientedFoldsSheetData (D : GenericMap.OrientedFoldsSheetData 1) :
    OrientedFoldSheetData.{0} where
  Pos := {s : D.S // D.sign s = 1}
  Neg := {s : D.S // D.sign s = -1}
  finite_pos := haveI := D.finite; Subtype.finite
  finite_neg := haveI := D.finite; Subtype.finite
  Fold := D.T 0
  tPos := (D.signT 0).symm 1
  tNeg := (D.signT 0).symm (-1)
  tPos_ne_tNeg h := absurd ((D.signT 0).symm.injective h) (by decide)
  eq_tPos_or_eq_tNeg t := by
    rcases Int.units_eq_one_or (D.signT 0 t) with h | h
    · exact .inl ((Equiv.eq_symm_apply _).2 h)
    · exact .inr ((Equiv.eq_symm_apply _).2 h)

/-- A quadruple is recovered from the oriented sheet data which it gives: the fold sheets are
the same, with the same `t₊` and `t₋`, and the positive and the negative sheets correspond. -/
theorem ofOrientedFoldsSheetData_toOrientedFoldsSheetData (F : OrientedFoldSheetData.{0}) :
    (ofOrientedFoldsSheetData F.toOrientedFoldsSheetData).Fold = F.Fold ∧
      (ofOrientedFoldsSheetData F.toOrientedFoldsSheetData).tPos = F.tPos ∧
      (ofOrientedFoldsSheetData F.toOrientedFoldsSheetData).tNeg = F.tNeg ∧
      Nonempty ((ofOrientedFoldsSheetData F.toOrientedFoldsSheetData).Pos ≃ F.Pos) ∧
      Nonempty ((ofOrientedFoldsSheetData F.toOrientedFoldsSheetData).Neg ≃ F.Neg) := by
  refine ⟨rfl, ?_, ?_, ⟨?_⟩, ⟨?_⟩⟩
  · show (F.foldEquivBool.trans boolSign).symm 1 = F.tPos
    rw [Equiv.symm_apply_eq]
    simp [foldEquivBool_tPos, boolSign]
  · show (F.foldEquivBool.trans boolSign).symm (-1) = F.tNeg
    rw [Equiv.symm_apply_eq]
    simp [foldEquivBool_tNeg, boolSign]
  · exact
      { toFun := fun s => match s with
          | ⟨.inl x, _⟩ => x
          | ⟨.inr _, h⟩ => absurd h (show ¬ ((-1 : ℤˣ) = 1) by decide)
        invFun := fun x => ⟨.inl x, rfl⟩
        left_inv := fun s => by
          rcases s with ⟨x | x, h⟩
          · rfl
          · exact absurd h (show ¬ ((-1 : ℤˣ) = 1) by decide)
        right_inv := fun _ => rfl }
  · exact
      { toFun := fun s => match s with
          | ⟨.inr x, _⟩ => x
          | ⟨.inl _, h⟩ => absurd h (show ¬ ((1 : ℤˣ) = -1) by decide)
        invFun := fun x => ⟨.inr x, rfl⟩
        left_inv := fun s => by
          rcases s with ⟨x | x, h⟩
          · exact absurd h (show ¬ ((1 : ℤˣ) = -1) by decide)
          · rfl
        right_inv := fun _ => rfl }

/-- A bijection of disjoint unions which keeps the two parts is the disjoint union of two
bijections. -/
theorem exists_eq_sumCongr_of_isLeft {A B A' B' : Type u} (φ : A ⊕ B ≃ A' ⊕ B')
    (h : ∀ s, (φ s).isLeft = s.isLeft) :
    ∃ (p : A ≃ A') (n : B ≃ B'), φ = Equiv.sumCongr p n := by
  have hs : ∀ s, (φ.symm s).isLeft = s.isLeft := fun s => by
    rw [← h, Equiv.apply_symm_apply]
  have hr : ∀ s, (φ s).isRight = s.isRight := fun s => by
    have h' := h s
    generalize φ s = y at h'
    cases y <;> cases s <;> simp_all
  have hsr : ∀ s, (φ.symm s).isRight = s.isRight := fun s => by
    have h' := hs s
    generalize φ.symm s = y at h'
    cases y <;> cases s <;> simp_all
  refine ⟨
    { toFun := fun a => (φ (.inl a)).getLeft (by rw [h]; rfl)
      invFun := fun a => (φ.symm (.inl a)).getLeft (by rw [hs]; rfl)
      left_inv := fun a => by simp
      right_inv := fun a => by simp },
    { toFun := fun a => (φ (.inr a)).getRight (by rw [hr]; rfl)
      invFun := fun a => (φ.symm (.inr a)).getRight (by rw [hsr]; rfl)
      left_inv := fun a => by simp
      right_inv := fun a => by simp }, Equiv.ext fun s => ?_⟩
  cases s <;> simp

variable {F G H : OrientedFoldSheetData.{u}}

/-- The matching of the fold sheets is determined by the two quadruples: a bijection of `T` with
`T̄` which sends `t₊` to `t̄₊` sends `t₋` to `t̄₋`, and there is exactly one. -/
theorem fold_eq_of_apply_tPos (e : F.Fold ≃ G.Fold) (h : e F.tPos = G.tPos) :
    e = F.foldEquivBool.trans G.foldEquivBool.symm := by
  ext t
  rcases F.eq_tPos_or_eq_tNeg t with rfl | rfl
  · rw [Equiv.trans_apply, foldEquivBool_tPos, h]
    rfl
  · have h₁ : e F.tNeg ≠ G.tPos := fun h' => F.tPos_ne_tNeg (e.injective (h.trans h'.symm))
    rw [Equiv.trans_apply, foldEquivBool_tNeg, (G.eq_tPos_or_eq_tNeg _).resolve_left h₁]
    rfl

/-! ### Oriented gluing data at a fold -/

/-- The identity of the sheets and of the fold sheets is oriented gluing data from a quadruple
to itself. -/
theorem isOrientedGluing_refl (F : OrientedFoldSheetData.{u}) :
    F.IsOrientedGluing F (Equiv.refl _) (Equiv.refl _) :=
  ⟨⟨Equiv.refl _, Equiv.refl _, Equiv.ext fun s => by cases s <;> rfl⟩, rfl, rfl⟩

/-- The inverse of oriented gluing data is oriented gluing data. -/
theorem IsOrientedGluing.symm {φ : F.Pos ⊕ F.Neg ≃ G.Pos ⊕ G.Neg} {ψ : F.Fold ≃ G.Fold}
    (h : F.IsOrientedGluing G φ ψ) : G.IsOrientedGluing F φ.symm ψ.symm := by
  obtain ⟨⟨p, n, rfl⟩, h₁, h₂⟩ := h
  exact ⟨⟨p.symm, n.symm, rfl⟩, by rw [Equiv.symm_apply_eq, h₁], by rw [Equiv.symm_apply_eq, h₂]⟩

/-- The composite of oriented gluing data is oriented gluing data. -/
theorem IsOrientedGluing.trans {φ : F.Pos ⊕ F.Neg ≃ G.Pos ⊕ G.Neg} {ψ : F.Fold ≃ G.Fold}
    {φ' : G.Pos ⊕ G.Neg ≃ H.Pos ⊕ H.Neg} {ψ' : G.Fold ≃ H.Fold}
    (h : F.IsOrientedGluing G φ ψ) (h' : G.IsOrientedGluing H φ' ψ') :
    F.IsOrientedGluing H (φ.trans φ') (ψ.trans ψ') := by
  obtain ⟨⟨p, n, rfl⟩, h₁, h₂⟩ := h
  obtain ⟨⟨p', n', rfl⟩, h₁', h₂'⟩ := h'
  exact ⟨⟨p.trans p', n.trans n', Equiv.ext fun s => by cases s <;> rfl⟩,
    by rw [Equiv.trans_apply, h₁, h₁'], by rw [Equiv.trans_apply, h₂, h₂']⟩

/-- Fold gluing data `(φ, ψ)` are oriented gluing data exactly when `φ` sends positive sheets to
positive sheets and negative sheets to negative sheets, and `ψ` sends `t₊` to `t̄₊`. -/
theorem isOrientedGluing_iff (φ : F.Pos ⊕ F.Neg ≃ G.Pos ⊕ G.Neg) (ψ : F.Fold ≃ G.Fold) :
    F.IsOrientedGluing G φ ψ ↔ (∀ s, (φ s).isLeft = s.isLeft) ∧ ψ F.tPos = G.tPos := by
  constructor
  · rintro ⟨⟨p, n, rfl⟩, h₁, -⟩
    exact ⟨fun s => by cases s <;> rfl, h₁⟩
  · rintro ⟨h, ht⟩
    refine ⟨exists_eq_sumCongr_of_isLeft φ h, ht, ?_⟩
    rw [fold_eq_of_apply_tPos ψ ht, Equiv.trans_apply, foldEquivBool_tNeg]
    rfl

/-- In oriented gluing data the matching of the fold sheets is determined by the two
quadruples: it is no datum. -/
theorem IsOrientedGluing.fold_eq {φ : F.Pos ⊕ F.Neg ≃ G.Pos ⊕ G.Neg} {ψ ψ' : F.Fold ≃ G.Fold}
    (h : F.IsOrientedGluing G φ ψ) (h' : F.IsOrientedGluing G φ ψ') : ψ = ψ' :=
  (fold_eq_of_apply_tPos ψ h.apply_tPos).trans (fold_eq_of_apply_tPos ψ' h'.apply_tPos).symm

/-- Oriented gluing data from `F` to `G` are the same as pairs of bijections `S₊ ≅ S̄₊`,
`S₋ ≅ S̄₋`. -/
noncomputable def equivProd :
    {g : (F.Pos ⊕ F.Neg ≃ G.Pos ⊕ G.Neg) × (F.Fold ≃ G.Fold) // F.IsOrientedGluing G g.1 g.2} ≃
      (F.Pos ≃ G.Pos) × (F.Neg ≃ G.Neg) where
  toFun g := (g.2.exists_eq_sumCongr.choose, g.2.exists_eq_sumCongr.choose_spec.choose)
  invFun p := ⟨(Equiv.sumCongr p.1 p.2, F.foldEquivBool.trans G.foldEquivBool.symm),
    ⟨p.1, p.2, rfl⟩, by
      rw [Equiv.trans_apply, foldEquivBool_tPos]
      rfl, by
      rw [Equiv.trans_apply, foldEquivBool_tNeg]
      rfl⟩
  left_inv g := by
    obtain ⟨⟨φ, ψ⟩, hg⟩ := g
    have h := hg.exists_eq_sumCongr.choose_spec.choose_spec
    exact Subtype.ext (Prod.ext h.symm (fold_eq_of_apply_tPos ψ hg.apply_tPos).symm)
  right_inv p := by
    obtain ⟨p₁, p₂⟩ := p
    have hg : F.IsOrientedGluing G (Equiv.sumCongr p₁ p₂)
        (F.foldEquivBool.trans G.foldEquivBool.symm) :=
      ⟨⟨p₁, p₂, rfl⟩, by
        rw [Equiv.trans_apply, foldEquivBool_tPos]
        rfl, by
        rw [Equiv.trans_apply, foldEquivBool_tNeg]
        rfl⟩
    have h := hg.exists_eq_sumCongr.choose_spec.choose_spec
    refine Prod.ext (Equiv.ext fun x => ?_) (Equiv.ext fun x => ?_)
    · exact (Sum.inl.inj (congrArg (fun e => e (Sum.inl x)) h)).symm
    · exact (Sum.inr.inj (congrArg (fun e => e (Sum.inr x)) h)).symm

/-- A quadruple has `|S₊|! * |S₋|!` oriented gluing data to itself: the
permutations of the positive sheets and of the negative sheets, and nothing for the fold
sheets. -/
theorem card_isOrientedGluing_self (F : OrientedFoldSheetData.{u}) :
    Nat.card {g : (F.Pos ⊕ F.Neg ≃ F.Pos ⊕ F.Neg) × (F.Fold ≃ F.Fold) //
        F.IsOrientedGluing F g.1 g.2} =
      (Nat.card F.Pos).factorial * (Nat.card F.Neg).factorial := by
  rw [Nat.card_congr equivProd, Nat.card_prod]
  exact congrArg₂ _ Nat.card_perm Nat.card_perm

/-- The quadruple `boolFold`, with one positive and one negative sheet, has exactly one oriented
gluing datum to itself. -/
theorem card_isOrientedGluing_boolFold :
    Nat.card {g : (boolFold.Pos ⊕ boolFold.Neg ≃ boolFold.Pos ⊕ boolFold.Neg) ×
        (boolFold.Fold ≃ boolFold.Fold) // boolFold.IsOrientedGluing boolFold g.1 g.2} = 1 := by
  rw [Nat.card_congr equivProd, Nat.card_prod]
  have h₀ : Nat.card (boolFold.Pos ≃ boolFold.Pos) = 1 := by
    have : Unique boolFold.Pos := Set.uniqueSingleton 0
    exact Nat.card_unique
  have h₁ : Nat.card (boolFold.Neg ≃ boolFold.Neg) = 1 := by
    have : Unique boolFold.Neg := Set.uniqueSingleton 1
    exact Nat.card_unique
  rw [h₀, h₁]

/-- The quadruple with one positive sheet, one negative sheet and the truth values as fold
sheets, `t₊ = true`. -/
def unitFold : OrientedFoldSheetData.{0} where
  Pos := Unit
  Neg := Unit
  Fold := Bool
  tPos := true
  tNeg := false
  tPos_ne_tNeg := Bool.noConfusion
  eq_tPos_or_eq_tNeg t := by cases t <;> simp

/-- The exchange of the positive and the negative sheet, with the identity of the fold sheets,
is fold gluing data which are not oriented: a positive sheet is not glued to a negative
sheet. -/
theorem not_isOrientedGluing_sumComm :
    ¬ unitFold.IsOrientedGluing unitFold (Equiv.sumComm Unit Unit) (Equiv.refl Bool) := fun h =>
  absurd (((isOrientedGluing_iff _ _).1 h).1 (Sum.inl ())) (by decide)

/-! ### Gluing data of the unoriented fold sheet data -/

/-- Gluing data `(φ, ψ)` of the unoriented fold sheet data `(S₊ ⊔ S₋, T)` are oriented exactly
when they keep the signs of the sheets and fix `t₊`; otherwise `ψ` exchanges the fold sheets or
`φ` changes a sign. -/
theorem foldGluingData_not_isOrientedGluing_iff {F G : OrientedFoldSheetData.{0}}
    (g : GenericMap.FoldGluingData F.toFoldSheetData G.toFoldSheetData)
    (h : ∀ s : F.Pos ⊕ F.Neg, (g.1 s).isLeft = s.isLeft) :
    ¬ F.IsOrientedGluing G g.1 g.2 ↔ g.2 F.tPos = G.tNeg :=
  ⟨fun hn => (G.eq_tPos_or_eq_tNeg _).resolve_left fun ht =>
      hn ((isOrientedGluing_iff g.1 g.2).2 ⟨h, ht⟩),
    fun ht hg => G.tPos_ne_tNeg (hg.apply_tPos.symm.trans ht)⟩

/-- The exchange of `t₊` and `t₋` is gluing data of the unoriented fold sheet data of
`boolFold` which keep the signs of the sheets and are not oriented. -/
theorem foldGluingData_boolNot :
    ∃ g : GenericMap.FoldGluingData (toFoldSheetData boolFold) (toFoldSheetData boolFold),
      g.2 = Equiv.boolNot ∧ (∀ s : boolFold.Pos ⊕ boolFold.Neg, (g.1 s).isLeft = s.isLeft) ∧
        ¬ boolFold.IsOrientedGluing boolFold g.1 g.2 :=
  ⟨(Equiv.refl _, Equiv.boolNot), rfl, fun _ => rfl,
    fun h => absurd (show false = true from h.apply_tPos) (by decide)⟩

end OrientedFoldSheetData

end Bordism
