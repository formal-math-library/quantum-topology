import Canon.AlgebraicTopology.StableHomotopy.AndersonDual.Sanity
import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann.Sanity
import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmannTower.Sanity
import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive
import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann.Sanity
import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift.Sanity
import Canon.Lemmas.CategoryTheory.PositivitySpanClasses
import Canon.Lemmas.CategoryTheory.PositivitySpanSquares
import Canon.Lemmas.StableHomotopy.FundamentalLoopsIso
import Canon.Lemmas.StableHomotopy.HomotopicHomeomorph
import Canon.Lemmas.StableHomotopy.ShiftCollapse
import Canon.Lemmas.StableHomotopy.SignLoopAdditive
import Canon.Lemmas.StableHomotopy.SpherePinch
import Canon.Lemmas.StableHomotopy.UniversalBundleEquivalence
import Canon.Lemmas.SymmetryType.JoinRetraction
import Canon.Lemmas.SymmetryType.SpanProjection
import Canon.Lemmas.SymmetryType.StableSpanInclusion
import Canon.Lemmas.SymmetryType.StableSpanProjection

/-!
# Tests for the stabilization spans

Points of the Thom spectra are classes `[e, A, v]` of a point of a universal bundle, a frame `A`
and a vector `v` of the unit disc orthogonal to it.

* `lowerToStable` appends four coordinate vectors to a frame, commutes with stabilization and
  sends no class with `|v| < 1` to the base point; given a lift it presents `MTH` as the colimit
  on homotopy groups. For the groups `SO` it keeps the orientation of a point, and the first of
  its sources is the sphere spectrum, with `π_0` not trivial.
* The left leg of the span takes `[(e, s), A, v]` to the class of the image of `e` under the
  splitting, with the same sign, frame and vector. The right leg takes it to the loop
  `t ↦ [pr e, (a_j)_{j < n}, v + s (2t - 1)√(1 - |v|²) a_n]`: it is the point `v` at the middle
  time, the reflection reverses it, and on the sheet `s = 1` of the frames with the last vector
  appended it is the unit `X → Ω (X ∧ S¹)` followed by the circle as a new coordinate; it is a weak
  equivalence at every stage of every lift.
* The maps of spans put the new coordinate vector in front, are closed embeddings and commute with
  the maps to the colimits; the legs of the stable span restrict to those of the spans of finite
  dimension and both are weak equivalences for every lift (Proposition 8.2).
* A class of spans has two projections whose restrictions to the boundary agree in the homotopy
  category of Borel `ℤ/2`-spectra, and the class of a map of spans projects to its components.
* For `SO(m)` in dimension one the left leg of the span is a weak equivalence and the circle as a
  new coordinate is of degree one on `π_1`.
-/

namespace SymmetryType.ReflectionPositiveSanity

open Matrix CategoryTheory StiefelThom SymmetryType.Stabilization
open scoped unitInterval

noncomputable section

/-! ### The spans -/

section Formulas

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The disc bundle of `Σ^{n+k-1} MTH_{n+k-1}` in degree `q`. -/
abbrev LowerDisc (k q : ℕ) : Type :=
  Disc (MilnorJoin (T.lowerGroup k)) true q (m + k) (m + k)

/-- The class `[e, A, v]` in `Σ^{n+k-1} MTH_{n+k-1}`. -/
abbrev lowerMk (k q : ℕ) (x : LowerDisc T k q) : (T.lowerSpectrum k).space q :=
  Space.mk (T.lowerRep k).toMonoidHom x

/-- The disc bundle of the stage `n + k` of `MTH` in degree `q`. -/
abbrev StableDisc (k q : ℕ) : Type :=
  Disc (MilnorJoin (T.group k)) true q (m + 1 + k) (m + 1 + k)

/-- The class `[e, A, v]` in `MTH`. -/
abbrev stableMk (k q : ℕ) (x : StableDisc T k q) : T.madsenTillmann.space q :=
  SequentialSpectrum.Hom.app (T.stabilization k) q (Space.mk (T.ρ k) x)

/-- `lowerToStable` appends the last coordinate vectors to the frame and puts zeros at the end of
the vectors, at the stage `n + k + 3`. -/
theorem lowerToStable_mk (k q : ℕ) (x : LowerDisc T k q) :
    ∃ y : StableDisc T (k + 3) q,
      y.1.1 = MilnorJoin.mapFun (T.lowerToGroup k) x.1.1 ∧
      (∀ (i : Fin q) (j : Fin (m + k)),
        y.1.2.1 (Sum.inl i) (Fin.castLE (by omega) j) = x.1.2.1 (Sum.inl i) j) ∧
      (∀ i j : Fin (m + k), y.1.2.1 (Sum.inr (Fin.castLE (by omega) i)) (Fin.castLE (by omega) j) =
        x.1.2.1 (Sum.inr i) j) ∧
      (∀ c : Fin (m + 1 + (k + 3)), m + k ≤ (c : ℕ) →
        y.1.2.1ᵀ c = Pi.single (Sum.inr c) 1 ∧ y.1.2.2 (Sum.inr c) = 0) ∧
      (∀ i : Fin q, y.1.2.2 (Sum.inl i) = x.1.2.2 (Sum.inl i)) ∧
      (∀ i : Fin (m + k), y.1.2.2 (Sum.inr (Fin.castLE (by omega) i)) = x.1.2.2 (Sum.inr i)) ∧
      SequentialSpectrum.Hom.app (T.lowerToStable k) q (lowerMk T k q x) =
        stableMk T (k + 3) q y := by
  have h : m + k ≤ m + 1 + (k + 3) := by omega
  refine ⟨Disc.extend h (MilnorJoin.mapFun (T.lowerToGroup k)) x, rfl, fun i j => ?_, fun i j => ?_,
    fun c hc => ⟨transpose_extendFrame_of_le h _ c hc, ?_⟩, fun _ => rfl, fun i => ?_, rfl⟩
  · show extendFrame h x.1.2.1 _ _ = _
    simp [extendFrame]
  · show extendFrame h x.1.2.1 _ _ = _
    simp [extendFrame]
  · show extendZero h x.1.2.2 (Sum.inr c) = 0
    simp [extendZero, dif_neg (show ¬ (c : ℕ) < m + k by omega)]
  · exact extendZero_inr_castLE h _ i

/-- The map to `MTH` collapses no class with `|v| < 1`. -/
theorem lowerToStable_mk_ne_base (k q : ℕ) (x : LowerDisc T k q) (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) :
    SequentialSpectrum.Hom.app (T.lowerToStable k) q (lowerMk T k q x) ≠
      T.madsenTillmann.base q := by
  have h : m + k ≤ m + 1 + (k + 3) := by omega
  intro e
  refine hx ?_
  have e' : Space.mk (T.ρ (k + 3)) (Disc.extend h (MilnorJoin.mapFun (T.lowerToGroup k)) x) =
      Space.base _ :=
    (stabilization_app_eq_base_iff T (k + 3) q _).1 e
  exact (extendZero_dotProduct h _ _).symm.trans (Space.mk_eq_base_iff.1 e')

/-- The maps to `MTH` form a compatible family for the stabilization maps, which put the new
coordinate vector in front. -/
theorem lowerMap_comp (k q : ℕ) (x : LowerDisc T k q) :
    T.lowerMap k ≫ T.lowerToStable (k + 1) = T.lowerToStable k ∧
    ∃ y : LowerDisc T (k + 1) q,
      y.1 = (MilnorJoin.mapFun (T.lowerIncl k).toMonoidHom x.1.1,
        consFrame x.1.2.1, cons x.1.2.2 0) ∧
      SequentialSpectrum.Hom.app (T.lowerMap k) q (lowerMk T k q x) = lowerMk T (k + 1) q y :=
  ⟨T.lowerMap_lowerToStable k, Disc.stab (MilnorJoin.mapFun (T.lowerIncl k).toMonoidHom) x,
    rfl, rfl⟩

variable {T} (L : T.ReflectionLift)

include L in
/-- With a reflection lift the maps to `MTH` present it as the colimit on homotopy groups: every
class comes from some stage, and a class that dies in `MTH` dies at a later stage. -/
theorem lowerToStable_colimit (p : ℤ) :
    (∀ z : T.madsenTillmann.homotopyGroup p,
        ∃ k y, (T.lowerToStable k).homotopyGroupMap p y = z) ∧
      ∀ k (y : (T.lowerSpectrum k).homotopyGroup p),
        (T.lowerToStable k).homotopyGroupMap p y = 1 →
          ∃ d, (SequentialSpectrum.toStage T.lowerSpectrum T.lowerMap (k + 1) d).homotopyGroupMap p
            ((T.lowerMap k).homotopyGroupMap p y) = 1 :=
  ⟨L.exists_lowerToStable_eq p, fun k y => L.exists_lowerStage_eq_one k p y⟩

/-- The disc bundle of the middle spectrum of the span. -/
abbrev SplitDisc (k q : ℕ) : Type :=
  Disc (ReflectionJoin (sign (L.splittingRep k))
    (ContinuousMonoidHom.id (T.lowerGroup k × ℤˣ)).toMonoidHom) true q (m + 1 + k) (m + 1 + k)

/-- The class `[(e, s), A, v]` in the middle spectrum of the span. -/
abbrev splitMk (k q : ℕ) (x : SplitDisc L k q) : (L.span k).boundary.space q :=
  Space.mk (rotation (L.splittingRep k)) x

/-- The loop that the right leg assigns to a point of the middle spectrum. -/
abbrev projLoop (k q : ℕ) (z : (L.span k).boundary.space q) :
    Path ((T.lowerSpectrum k).shiftOne.base q) ((T.lowerSpectrum k).shiftOne.base q) :=
  SequentialSpectrum.Hom.app (L.span k).proj.hom q z

/-- The ends of the span are `Σ^{n+k} MTH_{n+k}^β` and `Σ^{n+k-1} MTH_{n+k-1}[1]`. -/
theorem span_ends (k : ℕ) :
    (L.span k).bulk = T.equivariantMadsenTillmannSuspension k ∧
      (L.span k).positive = (T.lowerSpectrum k).shiftOne :=
  ⟨rfl, rfl⟩

/-- The left leg maps the universal bundle through the splitting homomorphism and keeps the sign,
the frame and the vector. -/
theorem span_incl_mk (k q : ℕ) (x : SplitDisc L k q) :
    ∃ y : StabilizationSanity.TowerDisc T k q,
      y.1 = ((MilnorJoin.mapFun
          ((T.extendedEmbedding k).comp (L.splitting k)).toMonoidHom x.1.1.1, x.1.1.2), x.1.2) ∧
      SequentialSpectrum.Hom.app (L.span k).incl.hom q (splitMk L k q x) =
        StabilizationSanity.towerMk T k q y :=
  ⟨Disc.map (ReflectionJoin.map (sign (L.splittingRep k)) (ContinuousMonoidHom.id _).toMonoidHom
      (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom
      ((T.extendedEmbedding k).comp (L.splitting k)).toMonoidHom) x, rfl, rfl⟩

/-- The left leg collapses no class with `|v| < 1`. -/
theorem span_incl_mk_ne_base (k q : ℕ) (x : SplitDisc L k q) (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) :
    SequentialSpectrum.Hom.app (L.span k).incl.hom q (splitMk L k q x) ≠
      (L.span k).bulk.base q := by
  obtain ⟨y, hy, h⟩ := span_incl_mk L k q x
  rw [h]
  intro e
  have := (StabilizationSanity.towerMk_eq_base_iff T k q y).1 e
  rw [show y.1.2.2 = x.1.2.2 from congrArg (fun a => a.2.2) hy] at this
  exact hx this

/-- The loop of the right leg: with `w = v + s h a_n` and `h = (2t - 1)√(1 - |v|²)`, at the time
`t` it is the class of the first `n - 1` vectors of the frame and of `w`, the last coordinate
moved to the front. -/
theorem span_proj_mk (k q : ℕ) (x : SplitDisc L k q) (t : I) :
    let r : Fin (m + 1 + k) := ⟨m + k, by omega⟩
    let w := x.1.2.2 + (((x.1.1.2 : ℤ) : ℝ) * ((2 * (t : ℝ) - 1) *
      √(1 - x.1.2.2 ⬝ᵥ x.1.2.2))) • x.1.2.1ᵀ r
    ∃ y : LowerDisc T k (q + 1),
      y.1.1 = MilnorJoin.mapFun (MonoidHom.fst (T.lowerGroup k) ℤˣ) x.1.1.1 ∧
      (∀ j : Fin (m + k),
        y.1.2.1 (Sum.inl 0) j = x.1.2.1 (Sum.inr r) (Fin.castLE (by omega) j) ∧
        (∀ i : Fin q, y.1.2.1 (Sum.inl i.succ) j =
          x.1.2.1 (Sum.inl i) (Fin.castLE (by omega) j)) ∧
        ∀ i : Fin (m + k), y.1.2.1 (Sum.inr i) j =
          x.1.2.1 (Sum.inr (Fin.castLE (by omega) i)) (Fin.castLE (by omega) j)) ∧
      y.1.2.2 (Sum.inl 0) = w (Sum.inr r) ∧
      (∀ i : Fin q, y.1.2.2 (Sum.inl i.succ) = w (Sum.inl i)) ∧
      (∀ i : Fin (m + k), y.1.2.2 (Sum.inr i) = w (Sum.inr (Fin.castLE (by omega) i))) ∧
      projLoop L k q (splitMk L k q x) t =
        lowerMk T k (q + 1) y :=
  ⟨Disc.splitLine (by omega) (fun p : ReflectionJoin (sign (L.splittingRep k))
      (ContinuousMonoidHom.id (T.lowerGroup k × ℤˣ)).toMonoidHom =>
        MilnorJoin.mapFun (MonoidHom.fst (T.lowerGroup k) ℤˣ) p.1)
      (fun p => p.2) t x, rfl, fun _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩, rfl, fun _ => rfl,
    fun _ => rfl, rfl⟩

/-- At the middle time the loop of the right leg is not at the base point, for `|v| < 1`. -/
theorem span_proj_mk_half_ne_base (k q : ℕ) (x : SplitDisc L k q)
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) (t : I) (ht : (t : ℝ) = 1 / 2) :
    projLoop L k q (splitMk L k q x) t ≠ (T.lowerSpectrum k).shiftOne.base q := by
  obtain ⟨y, -, -, hv0, hvs, hvr, hy⟩ := span_proj_mk L k q x t
  rw [hy]
  intro e
  have e' : y.1.2.2 ⬝ᵥ y.1.2.2 = 1 := Space.mk_eq_base_iff.1 e
  have hy' : y.1.2.2 = splitLast (by omega : m + 1 + k = m + k + 1) x.1.2.2 := by
    funext i
    rcases i with i | b
    · induction i using Fin.cases with
      | zero => simp [hv0, ht, splitLast]
      | succ i => simp [hvs, ht, splitLast]
    · simp [hvr, ht, splitLast]
  rw [hy', splitLast_dotProduct] at e'
  exact hx e'

/-- The reflection reverses the loops of the right leg. -/
theorem span_proj_act_neg_one (k q : ℕ) (z : (L.span k).boundary.space q) (t : I) :
    projLoop L k q ((L.span k).boundary.act q (-1) z) t =
      projLoop L k q z (unitInterval.symm t) :=
  congrArg (fun p : Path ((T.lowerSpectrum k).shiftOne.base q)
    ((T.lowerSpectrum k).shiftOne.base q) => p t) ((L.span k).proj.hom_act q (-1) z)

/-- The sheet `s = 1` of the middle spectrum, with the last coordinate vector appended. -/
abbrev sheet (k : ℕ) : T.lowerSpectrum k ⟶ (L.span k).boundary.toSequentialSpectrum :=
  L.sheet k

/-- On the sheet `s = 1` the right leg is the unit `X → Ω(X ∧ S¹)` followed by the map that makes
the circle a new coordinate: the span is a model of the twist by `γ`. -/
theorem sheet_proj (k : ℕ) :
    sheet L k ≫ (L.span k).proj.hom =
      (T.lowerSpectrum k).loopUnit ≫ SequentialSpectrum.loopMap
        (suspensionToShift (MilnorJoin (T.lowerGroup k)) true (T.lowerRep k).toMonoidHom) :=
  L.sheet_proj k

/-- The right leg is a weak equivalence on the sheet `s = 1`: the sheet followed by it is the
unit `X → Ω (X ∧ S¹)` and a weak equivalence, so the right leg reaches every homotopy class of the
twist by `γ`. -/
theorem weakEquivalences_sheet_proj (k : ℕ) :
    SequentialSpectrum.weakEquivalences (sheet L k ≫ (L.span k).proj.hom) := by
  rw [sheet_proj]
  exact SequentialSpectrum.weakEquivalences.comp_mem _ _
    (SequentialSpectrum.weakEquivalences_loopUnit _)
    ((SequentialSpectrum.weakEquivalences_loopMap_iff (f := _)).2
      (weakEquivalences_suspensionToShift _))

/-- The right leg of every span is a weak equivalence: the middle spectrum is the twist by `γ` of
`Σ^{n+k-1} MTH_{n+k-1}`, and nothing more. -/
theorem borelWeakEquivalences_span_proj (k : ℕ) :
    GSpectrum.borelWeakEquivalences ℤˣ (L.span k).proj :=
  L.borelWeakEquivalences_span_proj k

/-- The maps of spans are the stabilization maps of the bulk and of the positive objects. -/
theorem spanMap_components (k : ℕ) :
    (L.spanMap k).bulk = T.equivariantSuspensionMap k ∧
    (L.spanMap k).positive = SequentialSpectrum.shiftOneMap (T.lowerMap k) :=
  ⟨rfl, rfl⟩

/-- On the middle spectrum the new coordinate vector, and not its negative, becomes the first
vector of a frame, the other vectors and `v` get coordinate `0` there, and the sign is kept. -/
theorem spanMap_boundary_mk (k q : ℕ) (x : SplitDisc L k q) :
    ∃ y : SplitDisc L (k + 1) q,
      y.1 = ((MilnorJoin.mapFun (T.splitIncl k).toMonoidHom x.1.1.1, x.1.1.2),
        consFrame x.1.2.1, cons x.1.2.2 0) ∧
      SequentialSpectrum.Hom.app (L.spanMap k).boundary.hom q (splitMk L k q x) =
        splitMk L (k + 1) q y :=
  ⟨Disc.stab (ReflectionJoin.map (sign (L.splittingRep k))
    (ContinuousMonoidHom.id _).toMonoidHom (sign (L.splittingRep (k + 1)))
    (ContinuousMonoidHom.id _).toMonoidHom (T.splitIncl k).toMonoidHom) x, rfl, rfl⟩

/-- The maps of spans collapse no class with `|v| < 1` of the middle spectrum. -/
theorem spanMap_mk_ne_base (k q : ℕ) (x : SplitDisc L k q) (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) :
    SequentialSpectrum.Hom.app (L.spanMap k).boundary.hom q (splitMk L k q x) ≠
      (L.span (k + 1)).boundary.base q := by
  obtain ⟨y, hy, h⟩ := spanMap_boundary_mk L k q x
  intro e
  rw [h] at e
  have e' : y.1.2.2 ⬝ᵥ y.1.2.2 = 1 :=
    (Space.mk_eq_base_iff (ρ := rotation (L.splittingRep (k + 1))) (x := y)).1 e
  have hy' : y.1.2.2 = cons x.1.2.2 0 := congrArg (fun a => a.2.2) hy
  refine hx (Eq.trans ?_ ((congrArg (fun w => w ⬝ᵥ w) hy').symm.trans e'))
  exact ((cons_dotProduct x.1.2.2 x.1.2.2 0 0).trans (by simp only [mul_zero, add_zero])).symm

/-- Neither is the map of the bulks, or that of the positive objects, constant: the image of the
class of a point with `|v| < 1` is not the base point. -/
theorem spanMap_bulk_positive_ne_base (k q : ℕ) (x : SplitDisc L k q)
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) (z : LowerDisc T k (q + 1)) (hz : z.1.2.2 ⬝ᵥ z.1.2.2 ≠ 1) :
    SequentialSpectrum.Hom.app (L.spanMap k).bulk.hom q
        (SequentialSpectrum.Hom.app (L.span k).incl.hom q (splitMk L k q x)) ≠
      (L.span (k + 1)).bulk.base q ∧
    SequentialSpectrum.Hom.app (L.spanMap k).positive q (lowerMk T k (q + 1) z) ≠
      (L.span (k + 1)).positive.base q := by
  constructor
  · obtain ⟨y, hy, h⟩ := spanMap_boundary_mk L k q x
    have e : SequentialSpectrum.Hom.app (L.spanMap k).bulk.hom q
        (SequentialSpectrum.Hom.app (L.span k).incl.hom q (splitMk L k q x)) =
          SequentialSpectrum.Hom.app (L.span (k + 1)).incl.hom q
            (SequentialSpectrum.Hom.app (L.spanMap k).boundary.hom q (splitMk L k q x)) :=
      congrArg (fun f => SequentialSpectrum.Hom.app (GSpectrum.Hom.hom f) q (splitMk L k q x))
        (L.spanMap k).incl_comm
    rw [e, h]
    refine span_incl_mk_ne_base L (k + 1) q y ?_
    rw [show y.1.2.2 = cons x.1.2.2 0 from congrArg (fun a => a.2.2) hy, cons_dotProduct]
    simpa using hx
  · obtain ⟨-, y, hy, h⟩ := lowerMap_comp T k (q + 1) z
    show SequentialSpectrum.Hom.app (T.lowerMap k) (q + 1) (lowerMk T k (q + 1) z) ≠ _
    rw [h]
    intro e
    have e' : y.1.2.2 ⬝ᵥ y.1.2.2 = 1 := Space.mk_eq_base_iff.1 e
    rw [show y.1.2.2 = cons z.1.2.2 0 from congrArg (fun a => a.2.2) hy, cons_dotProduct] at e'
    exact hz (by simpa using e')

/-! ### The stable span -/

/-- The loop that the right leg of the stable span assigns to a point of its middle spectrum. -/
abbrev stableProjLoop (q : ℕ) (z : L.stableSpan.boundary.space q) :
    Path (T.madsenTillmann.shiftOne.base q) (T.madsenTillmann.shiftOne.base q) :=
  SequentialSpectrum.Hom.app L.stableSpan.proj.hom q z

/-- The ends of the stable span are `MTH^β` and `MTH[1]`, and its legs restrict to those of the
spans of finite dimension, followed by the maps to the colimits. -/
theorem stableSpan_legs (k : ℕ) :
    L.stableSpan.bulk = T.equivariantMadsenTillmann ∧
    L.stableSpan.positive = T.madsenTillmann.shiftOne ∧
    GSpectrum.colimitIncl _ (fun k => (L.spanMap k).boundary) k ≫ L.stableSpan.incl =
      (L.span k).incl ≫ T.toEquivariantMadsenTillmann k ∧
    GSpectrum.colimitIncl _ (fun k => (L.spanMap k).boundary) k ≫ L.stableSpan.proj =
      (L.span k).proj ≫
        GSpectrum.signLoopFunctor.map (SequentialSpectrum.shiftOneMap (T.lowerToStable k)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- At the middle time the loop that the stable span assigns to the image of a class with `|v| < 1`
of a finite stage is not at the base point. -/
theorem stableSpan_proj_mk_ne_base (k q : ℕ) (x : SplitDisc L k q)
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1) (t : I) (ht : (t : ℝ) = 1 / 2) :
    stableProjLoop L q (SequentialSpectrum.Hom.app
        (GSpectrum.colimitIncl _ (fun k => (L.spanMap k).boundary) k).hom q (splitMk L k q x)) t ≠
      T.madsenTillmann.shiftOne.base q := by
  have h : ∀ z : (T.lowerSpectrum k).space (q + 1), z ≠ (T.lowerSpectrum k).base (q + 1) →
      SequentialSpectrum.Hom.app (T.lowerToStable k) (q + 1) z ≠
        T.madsenTillmann.base (q + 1) := by
    intro z hz
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with y | u
      · exact lowerToStable_mk_ne_base T k (q + 1) y fun e => hz (Space.mk_eq_base_iff.2 e)
      · exact absurd rfl hz
  exact h _ (span_proj_mk_half_ne_base L k q x hx t ht)

/-- The right leg of the stable span is a weak equivalence: the middle spectrum is the twist of
`MTH` by `γ`. -/
theorem borelWeakEquivalences_stableSpan_proj :
    GSpectrum.borelWeakEquivalences ℤˣ L.stableSpan.proj :=
  L.borelWeakEquivalences_stableSpan_proj

/-- Proposition 8.2: the left leg of the stable span is a weak equivalence, so the stable
splittings identify the twist of `MTH` by `γ` with `MTH^β`. -/
theorem borelWeakEquivalences_stableSpan_incl :
    GSpectrum.borelWeakEquivalences ℤˣ L.stableSpan.incl :=
  L.borelWeakEquivalences_stableSpan_incl

/-- Every point of the middle of the stable span comes from a finite stage. -/
theorem exists_stableSpan_boundary_eq (q : ℕ) (z : L.stableSpan.boundary.space q) :
    ∃ (k : ℕ) (x : (L.span k).boundary.space q),
      SequentialSpectrum.Hom.app
        (GSpectrum.colimitIncl _ (fun k => (L.spanMap k).boundary) k).hom q x = z :=
  GSpectrum.exists_colimitIncl_app_eq (fun k => (L.span k).boundary)
    (fun k => (L.spanMap k).boundary) q z

/-- The middle of the stable span is the colimit of the Thom spectra of `H_{n+k-1} × {±1}` along
the stabilization maps. -/
theorem stableSpan_boundary :
    L.stableSpan.boundary = GSpectrum.colimit L.splitSpectrum L.splitMap :=
  rfl

/-- On the sheet `s = 1` the map of the middle spectra is the stabilization of
`Σ^{n+k-1} MTH_{n+k-1}`: forgetting the reflection, the sequence of spans is the tower. -/
theorem spanMap_sheet (k : ℕ) :
    sheet L k ≫ (L.spanMap k).boundary.hom = T.lowerMap k ≫ sheet L (k + 1) :=
  L.sheet_comp_splitMap k

/-- The maps of spans are closed embeddings on the bulk and on the middle, space by space, as the
inclusions of the groups are: the colimit is a union of the stages. -/
theorem spanMap_isClosedEmbedding (k q : ℕ) :
    Topology.IsClosedEmbedding (SequentialSpectrum.Hom.app (L.spanMap k).bulk.hom q) ∧
      Topology.IsClosedEmbedding (SequentialSpectrum.Hom.app (L.spanMap k).boundary.hom q) :=
  ⟨T.isClosedEmbedding_equivariantSuspensionMap_app k q, L.isClosedEmbedding_splitMap_app k q⟩

/-- The maps of spans commute with the maps to the stable span: they are the transition maps of a
sequence with the colimits `MTH^β` and `MTH[1]`. -/
theorem spanMap_toColimit (k : ℕ) :
    (L.spanMap k).bulk ≫ T.toEquivariantMadsenTillmann (k + 1) =
        T.toEquivariantMadsenTillmann k ∧
      (L.spanMap k).boundary ≫ GSpectrum.colimitIncl _ (fun k => (L.spanMap k).boundary) (k + 1) =
        GSpectrum.colimitIncl _ (fun k => (L.spanMap k).boundary) k ∧
      (L.spanMap k).positive ≫ SequentialSpectrum.shiftOneMap (T.lowerToStable (k + 1)) =
        SequentialSpectrum.shiftOneMap (T.lowerToStable k) :=
  ⟨GSpectrum.colimitIncl_comp _ _ k, GSpectrum.colimitIncl_comp _ _ k,
    congrArg SequentialSpectrum.shiftOneMap (T.lowerMap_lowerToStable k)⟩

include L in
/-- The maps `lowerToStable` are the inclusions of the stages of `MTH`: weak equivalences
`Σ^{n+j} MTH_{n+j} → Σ^{n+j} MTH_{n+j}` onto the models with an auxiliary last coordinate commute
with the stabilizations, which put new coordinates first, and carry each stage's inclusion into
`MTH` to `lowerToStable`, up to homotopy and so on homotopy groups. -/
theorem lowerToStable_eq_stabilization :
    ∃ θ : ∀ j, T.madsenTillmannSuspension j ⟶ T.lowerSpectrum (j + 1),
      (∀ j, SequentialSpectrum.weakEquivalences (θ j)) ∧
      (∀ j, θ j ≫ T.lowerMap (j + 1) = T.suspensionMap j ≫ θ (j + 1)) ∧
      (∀ j, SequentialSpectrum.toHomotopyCategory.map (θ j ≫ T.lowerToStable (j + 1)) =
        SequentialSpectrum.toHomotopyCategory.map (T.stabilization j)) ∧
      ∀ j p (x : (T.madsenTillmannSuspension j).homotopyGroup p),
        (T.lowerToStable (j + 1)).homotopyGroupMap p ((θ j).homotopyGroupMap p x) =
          (T.stabilization j).homotopyGroupMap p x := by
  obtain ⟨h, hh, hj, hc⟩ := L.exists_conjugators
  exact ⟨fun j => (hh j).spectrumHom, fun j => (hh j).weakEquivalences_spectrumHom,
    fun j => (hh j).spectrumHom_comp_lowerMap (hh (j + 1)) (hc j),
    fun j => (hh j).map_spectrumHom_lowerToStable (hj j),
    fun j => (hh j).homotopyGroupMap_spectrumHom_lowerToStable (hj j)⟩

/-- The action of `-1` on the middle spectrum flips the sign and keeps frame and vector. -/
theorem span_boundary_act_neg_one (k q : ℕ) (x : SplitDisc L k q) :
    ∃ y : SplitDisc L k q, y.1.1.2 = -x.1.1.2 ∧ y.1.2 = x.1.2 ∧
      (L.span k).boundary.act q (-1) (splitMk L k q x) = splitMk L k q y :=
  ⟨Disc.map (ReflectionJoin.translate _ _ (-1)) x, neg_one_mul _, rfl, rfl⟩

end Formulas

/-! ### Collapse loops -/

section Collapse

/-- The suspension of a loop that collapses exactly the boundary of the cube is one, in a spectrum
with fundamental loops. -/
theorem collapse_suspendLoop {A : SequentialSpectrum.{0}} (F : A.FundamentalLoops)
    (hA : ∀ k (t t' : I) (z z' : A.space k), A.structMap k (t, z) = A.structMap k (t', z') →
      (t = t' ∧ z = z') ∨ ((t = 0 ∨ t = 1 ∨ z = A.base k) ∧ (t' = 0 ∨ t' = 1 ∨ z' = A.base k)))
    {k d : ℕ} (hd : 0 < d) (γ : GenLoop (Fin d) (A.space k) (A.base k))
    (hs : Function.Surjective γ)
    (hi : ∀ v v', γ v = γ v' → (v ∈ Cube.boundary (Fin d) ∧ v' ∈ Cube.boundary (Fin d)) ∨ v = v') :
    Function.Surjective (A.suspendLoop k d γ) ∧ ∀ v v', A.suspendLoop k d γ v = A.suspendLoop k d γ v' →
      (v ∈ Cube.boundary (Fin (d + 1)) ∧ v' ∈ Cube.boundary (Fin (d + 1))) ∨ v = v' := by
  have hb : ∀ v, γ v = A.base k → v ∈ Cube.boundary (Fin d) := fun v hv => by
    have h0 : (fun _ => 0 : Fin d → I) ∈ Cube.boundary (Fin d) := ⟨⟨0, hd⟩, Or.inl rfl⟩
    rcases hi v (fun _ => 0) (hv.trans (γ.2 _ h0).symm) with h | rfl
    exacts [h.1, h0]
  refine ⟨fun z => ?_, fun v v' h => ?_⟩
  · obtain ⟨w, rfl⟩ := F.surjective (k + 1) (Nat.succ_pos k) z
    obtain ⟨u, hu⟩ := hs (F.loop k fun i => w i.succ)
    refine ⟨Fin.cons (w 0) u, ?_⟩
    rw [SequentialSpectrum.suspendLoop_apply]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hu, F.structMap_loop]
    congr 1
    funext i
    induction i using Fin.cases <;> rfl
  · rw [SequentialSpectrum.suspendLoop_apply, SequentialSpectrum.suspendLoop_apply] at h
    have hbd : ∀ y : Fin (d + 1) → I, (y 0 = 0 ∨ y 0 = 1 ∨ γ (fun i => y i.succ) = A.base k) →
        y ∈ Cube.boundary (Fin (d + 1)) := by
      rintro y (e | e | e)
      · exact ⟨0, Or.inl e⟩
      · exact ⟨0, Or.inr e⟩
      · obtain ⟨i, hi'⟩ := hb _ e
        exact ⟨i.succ, hi'⟩
    rcases hA k _ _ _ _ h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rcases hi _ _ h1 with ⟨⟨i, e⟩, ⟨j, e'⟩⟩ | e
      · exact Or.inl ⟨⟨i.succ, e⟩, ⟨j.succ, e'⟩⟩
      · refine Or.inr (funext fun i => ?_)
        induction i using Fin.cases with
        | zero => exact h0
        | succ i => exact congrFun e i
    · exact Or.inl ⟨hbd v h0, hbd v' h1⟩

/-- The Thom spectrum over a point. -/
abbrev pointSpectrum : SequentialSpectrum.{0} :=
  spectrum (1 : Unit →* orthogonalGroup (Fin 0) ℝ) Unit true 0

instance : MulAction.IsPretransitive Unit Unit := ⟨fun _ _ => ⟨1, Subsingleton.elim _ _⟩⟩

/-- The fundamental loops of the Thom spectrum over a point. -/
abbrev pointLoops : pointSpectrum.FundamentalLoops :=
  thomFundamentalLoops _ () true

theorem pointSpectrum_structMap_eq (k : ℕ) (t t' : I) (z z' : pointSpectrum.space k)
    (h : pointSpectrum.structMap k (t, z) = pointSpectrum.structMap k (t', z')) :
    (t = t' ∧ z = z') ∨
      ((t = 0 ∨ t = 1 ∨ z = pointSpectrum.base k) ∧ (t' = 0 ∨ t' = 1 ∨ z' = pointSpectrum.base k)) := by
  by_cases hb : Space.structFun (1 : Unit →* orthogonalGroup (Fin 0) ℝ) (t, z) = Space.base _
  · exact Or.inr ⟨(structFun_eq_base_iff _ t z).1 hb,
      (structFun_eq_base_iff _ t' z').1 (h.symm.trans hb)⟩
  · exact Or.inl (eq_of_structFun_eq _ h hb)

/-- The cube `I³` onto the third space of the point spectrum: a point of the plane and the height of
the last coordinate over it, on a line in front. -/
def lineLoop : GenLoop (Fin 3) (pointSpectrum.space 3) (pointSpectrum.base 3) :=
  ⟨(⟨Space.insertLine _, Space.continuous_insertLine _⟩ :
      C(pointSpectrum.space 2 × I, pointSpectrum.space 3)).comp
    ⟨fun y => (pointLoops.loop 2 (fun i => y i.castSucc), y (Fin.last 2)),
      ((pointLoops.loop 2).1.continuous.comp (continuous_pi fun i : Fin 2 => continuous_apply i.castSucc)).prodMk
        (continuous_apply _)⟩, fun y ⟨i, hi⟩ => by
    show Space.insertLine (1 : Unit →* orthogonalGroup (Fin 0) ℝ)
      (pointLoops.loop 2 (fun j => y j.castSucc), y (Fin.last 2)) = Space.base _
    refine Space.insertLine_eq_base _ _ _ ?_
    induction i using Fin.lastCases with
    | last => exact Or.inr (by simpa using hi)
    | cast i => exact Or.inl ((pointLoops.loop 2).2 _ ⟨i, hi⟩)⟩

theorem lineLoop_apply (y : Fin 3 → I) :
    lineLoop y = Space.mk _ (Disc.insertLine (y (Fin.last 2))
      (Disc.ofCube () true 2 fun i => y i.castSucc)) := by
  show Space.insertLine _ (thomLoop _ () true 2 _, _) = _
  rw [thomLoop_apply]
  rfl

theorem lineLoop_collapse : Function.Surjective lineLoop ∧ ∀ v v', lineLoop v = lineLoop v' →
    (v ∈ Cube.boundary (Fin 3) ∧ v' ∈ Cube.boundary (Fin 3)) ∨ v = v' := by
  have hbd : ∀ (t : I) (u : Fin 2 → I),
      (Disc.insertLine t (Disc.ofCube () true 2 u)).1.2.2 ⬝ᵥ
          (Disc.insertLine t (Disc.ofCube () true 2 u)).1.2.2 = 1 →
        (t = 0 ∨ t = 1) ∨ u ∈ Cube.boundary (Fin 2) := by
    intro t u h
    set w := (Disc.ofCube () true 2 u).1.2.2
    have hw : w ⬝ᵥ w ≤ 1 := (Disc.ofCube () true 2 u).2.2.2
    have h' : (consLeft w (lineHeight t w)) ⬝ᵥ consLeft w (lineHeight t w) = 1 := h
    rw [consLeft_dotProduct, lineHeight_mul_self t hw] at h'
    have h2 : ((2 * (t : ℝ) - 1) ^ 2 - 1) * (1 - w ⬝ᵥ w) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with e | e
    · exact Or.inl ((sq_two_mul_sub_one_eq_one_iff t).1 (sub_eq_zero.1 e))
    · exact Or.inr ((Disc.ofCube_dotProduct_eq_one_iff () true 2 u).1 (by linarith))
  refine ⟨fun z => ?_, fun v v' h => ?_⟩
  · rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
    · set f := x.1.2.2
      by_cases hf : f ⬝ᵥ f = 1
      · refine ⟨fun _ => 0, ?_⟩
        rw [Space.mk_eq_base hf]
        exact lineLoop.2 _ ⟨0, Or.inl rfl⟩
      · have hle : f ⬝ᵥ f ≤ 1 := x.2.2.2
        let w : Fin 2 ⊕ Fin 0 → ℝ := fun i => f (Sum.map Fin.succ id i)
        let h0 : ℝ := f (Sum.inl 0)
        have hfw : f = consLeft w h0 := by
          funext i
          rcases i with i | i
          · induction i using Fin.cases <;> rfl
          · exact i.elim0
        have hdot : f ⬝ᵥ f = w ⬝ᵥ w + h0 * h0 := by rw [hfw, consLeft_dotProduct]
        have hpos : 0 < 1 - w ⬝ᵥ w := by
          rcases lt_or_eq_of_le hle with e | e
          · nlinarith [mul_self_nonneg h0]
          · exact absurd e hf
        obtain ⟨u, hu⟩ := Disc.exists_ofCube_vector_eq () true 2 w (by linarith)
        have hs : 0 < √(1 - w ⬝ᵥ w) := Real.sqrt_pos.2 hpos
        have hsq : √(1 - w ⬝ᵥ w) * √(1 - w ⬝ᵥ w) = 1 - w ⬝ᵥ w := Real.mul_self_sqrt hpos.le
        have hb : -√(1 - w ⬝ᵥ w) ≤ h0 ∧ h0 ≤ √(1 - w ⬝ᵥ w) := by
          constructor <;> nlinarith
        let t : I := ⟨(h0 / √(1 - w ⬝ᵥ w) + 1) / 2, by
          constructor
          · have : -1 ≤ h0 / √(1 - w ⬝ᵥ w) := by rw [le_div_iff₀ hs]; linarith [hb.1]
            linarith
          · have : h0 / √(1 - w ⬝ᵥ w) ≤ 1 := by rw [div_le_iff₀ hs]; linarith [hb.2]
            linarith⟩
        have hh : lineHeight t w = h0 := by
          rw [lineHeight]
          show (2 * ((h0 / √(1 - w ⬝ᵥ w) + 1) / 2) - 1) * √(1 - w ⬝ᵥ w) = h0
          field_simp
          ring
        refine ⟨Fin.snoc u t, ?_⟩
        rw [lineLoop_apply]
        refine congrArg (Space.mk _) (Subtype.ext (Prod.ext (Subsingleton.elim _ _)
          (Prod.ext (funext fun i => funext fun j => j.elim0) ?_)))
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        show consLeft _ (lineHeight t _) = f
        rw [hu, hh, hfw]
    · exact ⟨fun _ => 0, lineLoop.2 _ ⟨0, Or.inl rfl⟩⟩
  · rw [lineLoop_apply, lineLoop_apply] at h
    have hv : ∀ y : Fin 3 → I, (y (Fin.last 2) = 0 ∨ y (Fin.last 2) = 1) ∨
        (fun i : Fin 2 => y i.castSucc) ∈ Cube.boundary (Fin 2) → y ∈ Cube.boundary (Fin 3) := by
      rintro y (e | ⟨i, e⟩)
      exacts [⟨_, e⟩, ⟨i.castSucc, e⟩]
    by_cases hc : (Disc.insertLine (v (Fin.last 2)) (Disc.ofCube () true 2 fun i => v i.castSucc)).1.2.2
        ⬝ᵥ (Disc.insertLine (v (Fin.last 2)) (Disc.ofCube () true 2 fun i => v i.castSucc)).1.2.2 = 1
    · rw [Space.mk_eq_base hc] at h
      exact Or.inl ⟨hv v (hbd _ _ hc), hv v' (hbd _ _ (Space.mk_eq_base_iff.1 h.symm))⟩
    · rcases Space.mk_eq_mk_iff.1 h with ⟨e, -⟩ | ⟨g, e⟩
      · exact absurd e hc
      · have ev := congrArg (fun d => d.1.2.2) e
        set w := (Disc.ofCube () true 2 fun i => v i.castSucc).1.2.2 with hwd
        set w' := (Disc.ofCube () true 2 fun i => v' i.castSucc).1.2.2 with hwd'
        have ev' : consLeft w (lineHeight (v (Fin.last 2)) w) =
            consLeft w' (lineHeight (v' (Fin.last 2)) w') := ev
        have ew : w = w' := funext fun i => by
          rcases i with i | i
          · exact congrFun ev' (Sum.inl i.succ)
          · exact i.elim0
        have et : lineHeight (v (Fin.last 2)) w = lineHeight (v' (Fin.last 2)) w := by
          have := congrFun ev' (Sum.inl 0)
          rw [← ew] at this
          exact this
        by_cases hw1 : w ⬝ᵥ w = 1
        · exact Or.inl ⟨hv v (Or.inr ((Disc.ofCube_dotProduct_eq_one_iff () true 2 _).1 hw1)),
            hv v' (Or.inr ((Disc.ofCube_dotProduct_eq_one_iff () true 2 _).1 (by
              show w' ⬝ᵥ w' = 1
              rw [← ew]; exact hw1)))⟩
        · have hle : w ⬝ᵥ w ≤ 1 := (Disc.ofCube () true 2 fun i => v i.castSucc).2.2.2
          have hne : √(1 - w ⬝ᵥ w) ≠ 0 :=
            (Real.sqrt_pos.2 (sub_pos.2 (lt_of_le_of_ne hle hw1))).ne'
          have et' : v (Fin.last 2) = v' (Fin.last 2) := by
            have := mul_right_cancel₀ hne et
            exact Subtype.ext (by linarith)
          rcases Disc.eq_of_ofCube_vector_eq () () true 2 _ _ ew with ⟨e1, e2⟩ | e1
          · exact Or.inl ⟨hv v (Or.inr e1), hv v' (Or.inr e2)⟩
          · refine Or.inr (funext fun i => ?_)
            induction i using Fin.lastCases with
            | last => exact et'
            | cast i => exact congrFun e1 i

/-- The line loop as a loop of the stage `0` of `π_1` of `P[1]`. -/
def lineStage : GenLoop (Fin (1 + 2 + 0)) (pointSpectrum.shiftOne.space (2 + 0))
    (pointSpectrum.shiftOne.base (2 + 0)) :=
  lineLoop

/-- The class of the line loop in `π_1` of `P[1]`. -/
def lineClass : pointSpectrum.shiftOne.homotopyGroup 1 :=
  pointSpectrum.shiftOne.homotopyGroupOf 1 0 (Quotient.mk _ lineStage)

theorem lineClass_ne_one : lineClass ≠ 1 := by
  intro h
  obtain ⟨k, _, e⟩ := (pointSpectrum.shiftOne.homotopyGroupOf_eq_one_iff 1 0 _).1 h
  suffices H : ∀ j, ∃ γ : GenLoop (Fin (1 + 2 + j)) (pointSpectrum.shiftOne.space (2 + j))
      (pointSpectrum.shiftOne.base (2 + j)),
      pointSpectrum.shiftOne.bonding 1 2 0 j (Nat.zero_le j) (Quotient.mk _ lineStage) =
        Quotient.mk _ γ ∧ Function.Surjective γ ∧ ∀ v v', γ v = γ v' →
          (v ∈ Cube.boundary _ ∧ v' ∈ Cube.boundary _) ∨ v = v' by
    obtain ⟨γ, hγ, hs, hi⟩ := H k
    have : T2Space (pointSpectrum.shiftOne.space (2 + k)) :=
      pointLoops.t2Space _ (Nat.succ_pos _)
    have hd : (0 : ℕ) < 1 + 2 + k := by omega
    refine GenLoop.not_homotopic_const_of_collapse hd γ hs hi ?_
    exact Quotient.exact ((hγ.symm.trans e).trans HomotopyGroup.one_def)
  intro j
  induction j with
  | zero =>
    exact ⟨lineStage, SequentialSpectrum.bonding_self _ 1 2 0 _, lineLoop_collapse⟩
  | succ j ih =>
    obtain ⟨γ, hγ, hs, hi⟩ := ih
    obtain ⟨hs', hi'⟩ := collapse_suspendLoop pointLoops pointSpectrum_structMap_eq
      (k := 2 + j + 1) (d := 1 + 2 + j) (by omega) γ hs hi
    refine ⟨pointSpectrum.shiftOne.suspendLoop (2 + j) (1 + 2 + j) γ, ?_, hs', hi'⟩
    exact (SequentialSpectrum.bonding_succ _ 1 2 (Nat.zero_le j) _).trans
      (congrArg (pointSpectrum.shiftOne.suspensionHom (2 + j) (1 + 2 + j)) hγ)

end Collapse
/-! ### Classes of maps of spans -/

section Spans

/-- The zero map of spans. -/
def zeroHom (X Y : PositivitySpan GSpectrum.signLoopFunctor) : X ⟶ Y where
  bulk := 0
  boundary := 0
  positive := 0
  incl_comm := by simp
  proj_comm := by
    rw [show GSpectrum.signLoopFunctor.map (0 : X.positive ⟶ Y.positive) = 0 from
      GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun _ _ => Path.ext (funext fun _ => rfl))]
    simp

/-- The class of the zero map of spans. -/
abbrev zeroClass (X Y : PositivitySpan GSpectrum.signLoopFunctor) :
    PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences
      X Y :=
  (PositivitySpan.weakEquivalences _ _ _).Q.map (zeroHom X Y)

theorem suspensionMap_zero (X Y : SequentialSpectrum.{0}) :
    SequentialSpectrum.suspensionMap (0 : X ⟶ Y) = 0 := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quot.ind with
  | _ p => exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

theorem borelWeakEquivalences_id (X : GSpectrum.{0} ℤˣ) :
    GSpectrum.borelWeakEquivalences ℤˣ (𝟙 X) :=
  SequentialSpectrum.weakEquivalences.id_mem X.toSequentialSpectrum

theorem borelWeakEquivalences_signLoopFunctor_map {X Y : SequentialSpectrum.{0}} (w : X ⟶ Y)
    (hw : SequentialSpectrum.weakEquivalences w) :
    GSpectrum.borelWeakEquivalences ℤˣ (GSpectrum.signLoopFunctor.map w) :=
  (SequentialSpectrum.weakEquivalences_loopMap_iff (f := w)).2 hw

/-- Restricting a class composes its positive component with that of the map of spans. -/
theorem toPositive_restrict {C : Type*} [Category C] {D : Type*} [Category D] {F : D ⥤ C}
    {WC : MorphismProperty C} {WD : MorphismProperty D} {X Y Z : PositivitySpan F} (r : Y ⟶ X)
    (x : PositivitySpan.Classes WC WD X Z) :
    PositivitySpan.toPositive (PositivitySpan.restrict r x) =
      WD.Q.map r.positive ≫ PositivitySpan.toPositive x := by
  rw [PositivitySpan.toPositive, PositivitySpan.toPositive, PositivitySpan.restrict,
    Functor.map_comp]
  rfl

/-- Restricting a class composes its bulk component with that of the map of spans. -/
theorem toBulk_restrict {C : Type*} [Category C] {D : Type*} [Category D] {F : D ⥤ C}
    {WC : MorphismProperty C} {WD : MorphismProperty D} {X Y Z : PositivitySpan F} (r : Y ⟶ X)
    (x : PositivitySpan.Classes WC WD X Z) :
    PositivitySpan.toBulk (PositivitySpan.restrict r x) =
      WC.Q.map r.bulk ≫ PositivitySpan.toBulk x := by
  rw [PositivitySpan.toBulk, PositivitySpan.toBulk, PositivitySpan.restrict, Functor.map_comp]
  rfl

/-- A commutative square of maps gives one of classes, followed by any class. -/
theorem map_comp_comp_eq {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {X A B Y : C}
    (f₁ : X ⟶ A) (f₂ : A ⟶ Y) (g₁ : X ⟶ B) (g₂ : B ⟶ Y) (h : f₁ ≫ f₂ = g₁ ≫ g₂) {W : D}
    (k : F.obj Y ⟶ W) : F.map f₁ ≫ F.map f₂ ≫ k = F.map g₁ ≫ F.map g₂ ≫ k := by
  rw [← F.map_comp_assoc, h, F.map_comp_assoc]

/-- A map with the class of the zero map is trivial on homotopy groups. -/
theorem homotopyGroupMap_eq_one_of_map_eq {X Y : SequentialSpectrum.{0}} (f : X ⟶ Y)
    (h : SequentialSpectrum.toHomotopyCategory.map f = SequentialSpectrum.toHomotopyCategory.map 0)
    (n : ℤ) (z : X.homotopyGroup n) : f.homotopyGroupMap n z = 1 := by
  have h' := congrArg (fun φ => (SequentialSpectrum.hoHomotopyGroupCommGrp n).map φ) h
  have h'' := DFunLike.congr_fun (congrArg CommGrpCat.Hom.hom h') z
  exact h''.trans (SequentialSpectrum.homotopyGroupMap_zero_apply n z)

/-- The class of a map of spans has its components as projections. -/
theorem toBulk_toPositive_map {X Y : PositivitySpan GSpectrum.signLoopFunctor} (f : X ⟶ Y) :
    let x : PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences X Y := (PositivitySpan.weakEquivalences _ _ _).Q.map f
    PositivitySpan.toBulk x = (GSpectrum.borelWeakEquivalences ℤˣ).Q.map f.bulk ∧
      PositivitySpan.toPositive x = SequentialSpectrum.toHomotopyCategory.map f.positive :=
  ⟨rfl, rfl⟩

/-- The two projections of a class agree on the boundary in the homotopy category of Borel
`ℤ/2`-spectra: a class is a point over the Hermitian theories on the boundary. -/
theorem toBulk_toPositive_compatible {X Y : PositivitySpan GSpectrum.signLoopFunctor}
    (x : PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
      SequentialSpectrum.weakEquivalences X Y) :
    ∃ b : (GSpectrum.borelWeakEquivalences ℤˣ).Q.obj X.boundary ⟶
        (GSpectrum.borelWeakEquivalences ℤˣ).Q.obj Y.boundary,
      (GSpectrum.borelWeakEquivalences ℤˣ).Q.map X.incl ≫ PositivitySpan.toBulk x =
          b ≫ (GSpectrum.borelWeakEquivalences ℤˣ).Q.map Y.incl ∧
      (GSpectrum.borelWeakEquivalences ℤˣ).Q.map X.proj ≫
          GSpectrum.hoSignLoop.map (PositivitySpan.toPositive x) =
        b ≫ (GSpectrum.borelWeakEquivalences ℤˣ).Q.map Y.proj := by
  obtain ⟨b, h₁, h₂⟩ := PositivitySpan.exists_boundary (WC := GSpectrum.borelWeakEquivalences ℤˣ)
    (WD := SequentialSpectrum.weakEquivalences)
    (fun _ _ f hf => (GSpectrum.borelWeakEquivalences ℤˣ).Q_inverts _
      (borelWeakEquivalences_signLoopFunctor_map f hf)) x
  exact ⟨b, h₁, h₂.symm⟩

end Spans

/-! ### The circle as a new coordinate -/

section Comparison

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

variable (T) in
/-- The map `Σ^{n+k-1} MTH_{n+k-1} ∧ S¹ → Σ^{n+k-1} MTH_{n+k-1}[1]` that makes the circle a new
coordinate. -/
abbrev lowerShift (k : ℕ) : (T.lowerSpectrum k).suspension ⟶ (T.lowerSpectrum k).shiftOne :=
  suspensionToShift (MilnorJoin (T.lowerGroup k)) true (T.lowerRep k).toMonoidHom

/-- The circle as a new coordinate commutes with the maps to `MTH`. -/
theorem suspensionMap_lowerToStable_madsenTillmannShift (k : ℕ) :
    SequentialSpectrum.suspensionMap (T.lowerToStable k) ≫ T.madsenTillmannShift =
      lowerShift T k ≫
        SequentialSpectrum.shiftOneMap (T.lowerToStable k) :=
  suspensionMap_lowerToStable_comp_shift k

/-- On every stage of the tower it is the circle as a new coordinate. -/
theorem madsenTillmannShift_stage (j : ℕ) :
    SequentialSpectrum.suspensionMap (T.stabilization j) ≫ T.madsenTillmannShift =
      suspensionToShift (MilnorJoin (T.group j)) true (T.ρ j) ≫
        SequentialSpectrum.shiftOneMap (T.stabilization j) :=
  SequentialSpectrum.hom_ext fun q z => by
    induction z using Quot.ind with
    | _ a => rfl

variable (T) in
/-- In level `0` the map `MTH ∧ S¹ → MTH[1]` is the structure map `S¹ ∧ MTH_0 → MTH_1` of the
spectrum: there is one coordinate only, so no permutation, and the circle runs the same way. -/
theorem madsenTillmannShift_level_zero (z : T.madsenTillmann.space 0) (t : I) :
    SequentialSpectrum.Hom.app T.madsenTillmannShift 0
        (T.madsenTillmann.suspensionMk 0 (z, t)) = T.madsenTillmann.structMap 0 (t, z) := by
  induction z using Quot.ind with
  | _ a =>
    obtain ⟨k, z⟩ := a
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · refine congrArg (fun d => Quot.mk (T.StageRel 1) ⟨k, Space.mk (T.ρ k) d⟩) ?_
        refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
        · ext i j
          rcases i with i | i
          · obtain rfl : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            exact (snocRow_last x.1.2.1 j).symm
          · rfl
        · funext i
          show consLeft x.1.2.2 (lineHeight t x.1.2.2) i =
            snoc (fun j => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 j) (2 * (t : ℝ) - 1) i
          rcases i with i | i
          · obtain rfl : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            simp [lineHeight, snoc, Disc.vec_eq_zero x, Fin.snoc]
          · simp [snoc, Disc.vec_eq_zero x]
      · exact (T.stageRel_base 1 k).trans (T.stageRel_base 1 k).symm

variable (T) in
/-- In every level the time becomes the first coordinate of the vector: negative before the middle
time and positive after it, with the other coordinates and the frame kept. -/
theorem madsenTillmannShift_mk (k q : ℕ) (t : I) (x : StableDisc T k q)
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 < 1) :
    ∃ y : StableDisc T k (q + 1),
      y.1.1 = x.1.1 ∧
      (∀ i j, y.1.2.1 (Sum.inl i.succ) j = x.1.2.1 (Sum.inl i) j) ∧
      (∀ i j, y.1.2.1 (Sum.inr i) j = x.1.2.1 (Sum.inr i) j) ∧
      (∀ i, y.1.2.2 (Sum.inl i.succ) = x.1.2.2 (Sum.inl i)) ∧
      (∀ i, y.1.2.2 (Sum.inr i) = x.1.2.2 (Sum.inr i)) ∧
      ((0 < y.1.2.2 (Sum.inl 0)) ↔ 1 / 2 < (t : ℝ)) ∧
      ((y.1.2.2 (Sum.inl 0) < 0) ↔ (t : ℝ) < 1 / 2) ∧
      SequentialSpectrum.Hom.app T.madsenTillmannShift q
          (T.madsenTillmann.suspensionMk q (stableMk T k q x, t)) =
        stableMk T k (q + 1) y := by
  have hs : 0 < √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) := Real.sqrt_pos.2 (sub_pos.2 hx)
  refine ⟨Disc.insertLine t x, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    ?_, ?_, rfl⟩
  · show 0 < (2 * (t : ℝ) - 1) * _ ↔ _
    rw [mul_pos_iff_of_pos_right hs]
    constructor <;> intro <;> linarith
  · show (2 * (t : ℝ) - 1) * _ < 0 ↔ _
    rw [mul_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith
    · intro h
      exact Or.inr ⟨by linarith, hs⟩

variable (T) in
/-- The circle as a new coordinate is a weak equivalence `MTH ∧ S¹ → MTH[1]`: suspension and shift
of `MTH` agree. -/
theorem madsenTillmannShift_isEquivalence :
    SequentialSpectrum.weakEquivalences T.madsenTillmannShift :=
  T.weakEquivalences_madsenTillmannShift

/-- On the sheet `s = 1` of every stage the leg of the stable span to the twist is the inclusion
into `MTH`, the unit `X → Ω(X ∧ S¹)` and the circle as a new coordinate. -/
theorem stableSheet_proj (k : ℕ) :
    sheet L k ≫ (GSpectrum.colimitIncl _ (fun k => (L.spanMap k).boundary) k).hom ≫ L.stableSpan.proj.hom =
      T.lowerToStable k ≫ T.madsenTillmann.loopUnit ≫
        SequentialSpectrum.loopMap T.madsenTillmannShift :=
  L.sheet_stableSpan_proj k

/-- The factorisation in (8.1) and Proposition 8.2: some isomorphism `MTH^β ≅ Ω^σ (MTH[1])` in
the Borel homotopy category carries, for every `k`, the first map, read on the middle of the span
of dimension `n + k`, to the twist of the defining inclusion. By `lowerToStable_eq_stabilization`
these inclusions are those of the stages of `MTH`, so in the colimit their composite is the
identity. -/
theorem exists_factorisation_of_twisted_inclusion :
    ∃ e : (GSpectrum.toBorelHomotopyCategory ℤˣ).obj L.stableSpan.bulk ⟶
        (GSpectrum.toBorelHomotopyCategory ℤˣ).obj
          (GSpectrum.signLoopFunctor.obj L.stableSpan.positive),
      IsIso e ∧ ∀ k, (GSpectrum.toBorelHomotopyCategory ℤˣ).map
          ((L.span k).incl ≫ T.toEquivariantMadsenTillmann k) ≫ e =
        (GSpectrum.toBorelHomotopyCategory ℤˣ).map ((L.span k).proj ≫
          GSpectrum.signLoopFunctor.map (SequentialSpectrum.shiftOneMap (T.lowerToStable k))) := by
  let i := Localization.Construction.wIso L.stableSpan.incl
    L.borelWeakEquivalences_stableSpan_incl
  let p := Localization.Construction.wIso L.stableSpan.proj
    L.borelWeakEquivalences_stableSpan_proj
  refine ⟨i.inv ≫ p.hom, inferInstance, fun k => ?_⟩
  obtain ⟨-, -, hi, hp⟩ := stableSpan_legs L k
  let Q := GSpectrum.toBorelHomotopyCategory ℤˣ
  refine (congrArg (fun f => Q.map f ≫ i.inv ≫ p.hom) hi.symm).trans ?_
  refine ((congrArg (· ≫ i.inv ≫ p.hom) (Q.map_comp _ _)).trans ?_).trans (congrArg Q.map hp)
  refine ((Category.assoc _ _ _).trans (congrArg (Q.map _ ≫ ·)
    (i.hom_inv_id_assoc p.hom))).trans (Q.map_comp _ _).symm

/-- The factorisation in (8.1) on the sheet `s = 1`, where the twist `S^{1-σ}` is a plain
suspension. Let `c` be the map from the bulk to `MTH` that on the kernel of the sign of `Ĥ_{n+k}`,
whose sheet is the whole bulk up to weak equivalence, is the inclusion of that kernel in `MTH`. In
the homotopy category the first map, read from the positive end of the span to its bulk, followed
by `c` and the suspension isomorphism is the identity of the circle smashed with the defining
inclusion of `Σ^{n+k-1} MTH_{n+k-1}`. -/
theorem exists_factorisation_on_sheet (k : ℕ) :
    ∃ c : SequentialSpectrum.toHomotopyCategory.obj (L.span k).bulk.toSequentialSpectrum ⟶
        SequentialSpectrum.toHomotopyCategory.obj T.madsenTillmann,
      SequentialSpectrum.toHomotopyCategory.map (T.kernelSheet k) ≫ c =
          SequentialSpectrum.toHomotopyCategory.map (T.kernelToStable k) ∧
        SequentialSpectrum.toHomotopyCategory.map (sheet L k ≫ (L.span k).incl.hom) ≫ c ≫
            SequentialSpectrum.toHomotopyCategory.map
              (T.madsenTillmann.loopUnit ≫ SequentialSpectrum.loopMap T.madsenTillmannShift) =
          SequentialSpectrum.toHomotopyCategory.map ((sheet L k ≫ (L.span k).proj.hom) ≫
            SequentialSpectrum.loopMap (SequentialSpectrum.shiftOneMap (T.lowerToStable k))) := by
  let i := Localization.Construction.wIso (T.kernelSheet k)
    (T.weakEquivalences_kernelSheet k (L.surjective_sign_extendedRep k))
  let Q := SequentialSpectrum.toHomotopyCategory
  have hp : (sheet L k ≫ (L.span k).proj.hom) ≫
      SequentialSpectrum.loopMap (SequentialSpectrum.shiftOneMap (T.lowerToStable k)) =
      T.lowerToStable k ≫ T.madsenTillmann.loopUnit ≫
        SequentialSpectrum.loopMap T.madsenTillmannShift :=
    (Category.assoc _ _ _).trans (stableSheet_proj L k)
  have hk : Q.map (T.kernelSheet k) ≫ i.inv ≫ Q.map (T.kernelToStable k) =
      Q.map (T.kernelToStable k) := i.hom_inv_id_assoc _
  refine ⟨i.inv ≫ Q.map (T.kernelToStable k), hk, ?_⟩
  rw [hp]
  refine Eq.trans ?_ (Q.map_comp _ _).symm
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (congrArg (fun f => Q.map f ≫ _) (L.sheet_comp_splitToBulk k)).trans ?_
  refine ((congrArg (· ≫ _) (Q.map_comp _ _)).trans (Category.assoc _ _ _)).trans ?_
  refine (congrArg (Q.map (T.lowerToKernel k) ≫ ·) hk).trans ?_
  exact (Q.map_comp _ _).symm.trans (congrArg Q.map (T.lowerToKernel_kernelToStable k))

end Comparison

/-! ### The tower of the groups `SO(m)` -/

section Special

/-- In dimension one the rotations of the splitting have determinant one. -/
theorem det_rotations_zero :
    (quarterTurn 0).det = 1 ∧ (halfTurn 0).det = 1 ∧ (planeSwap 0).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ReflectionLiftSanity.quarterTurn_zero]
    simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  · rw [ReflectionLiftSanity.halfTurn_zero, det_diagonal]
    simp [Fin.prod_univ_succ]
  · have h : planeSwap 0 = !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [planeSwap, signedPerm_apply, splittingCoord, Equiv.swap_apply_def, Fin.ext_iff]
    rw [h]
    simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- For the tower of the groups `SO(m)`, `m ≥ 1`, a lift of the reflection exists. -/
theorem nonempty_reflectionLift_special :
    Nonempty (Stabilization.special (0 + 1)).ReflectionLift := by
  obtain ⟨ht, hf, hs⟩ := ReflectionLiftSanity.mem_orthogonalGroup_rotations 0
  obtain ⟨dt, df, ds⟩ := det_rotations_zero
  have hker : ∀ (a : (Stabilization.special (0 + 1)).group 3),
      ((Stabilization.special (0 + 1)).ρ 3).CentralisesKer a := fun a z hz => by
    rw [show z = 1 from Subtype.ext (show z.1 = 1 from congrArg Subtype.val hz)]
    exact Commute.one_right _
  exact ⟨ReflectionLift.ofLifts ⟨quarterTurn 0, mem_specialOrthogonalGroup_iff.2 ⟨ht, dt⟩⟩
    ⟨halfTurn 0, mem_specialOrthogonalGroup_iff.2 ⟨hf, df⟩⟩
    ⟨planeSwap 0, mem_specialOrthogonalGroup_iff.2 ⟨hs, ds⟩⟩ rfl rfl rfl
    (hker _) (hker _) (hker _)⟩

/-- For the tower of the groups `SO(m)` in dimension one the left leg of the span is a weak
equivalence: the splitting is an isomorphism `{±1} → O(1)`. -/
theorem borelWeakEquivalences_span_incl_special
    (L : (Stabilization.special (0 + 1)).ReflectionLift) :
    GSpectrum.borelWeakEquivalences ℤˣ (L.span 0).incl := by
  let T := Stabilization.special (0 + 1)
  let Γ := T.lowerGroup 0 × ℤˣ
  have hinj := (ExtendedSanity.bijective_extendedHom_snd_special (0 + 1) 0).1
  have ext1 : ∀ a b : T.extendedGroup 0, (T.extendedHom 0 a).1 = (T.extendedHom 0 b).1 → a = b := by
    intro a b hab
    refine hinj (Subtype.ext ?_)
    have h := ExtendedSanity.extendedHom_fst_special (0 + 1) 0 a
    rw [hab, ExtendedSanity.extendedHom_fst_special (0 + 1) 0 b, det_fin_one, det_fin_one] at h
    ext i j
    rw [Subsingleton.elim (α := Fin 1) i 0, Subsingleton.elim (α := Fin 1) j 0]
    exact h.symm
  let φ : Γ →* T.extendedGroup 0 := (L.splitting 0).toMonoidHom
  let ψ : T.extendedGroup 0 →* Γ := MonoidHom.prod 1 (sign (T.extendedRep 0))
  have hψ : ∀ γ, ψ (φ γ) = γ := fun γ => Prod.ext
    (Subtype.ext (ext1 1 γ.1.1 (by rw [map_one, γ.1.2.1]; rfl)))
    (L.extendedHom_splitting 0 γ).1
  have hφ : ∀ g, φ (ψ g) = g := fun g => ext1 _ _ (L.extendedHom_splitting 0 (ψ g)).1
  obtain ⟨r, hr⟩ := T.exists_joinRetraction 0
  let ι := (T.extendedEmbedding 0).toMonoidHom
  let F := ((T.extendedEmbedding 0).comp (L.splitting 0)).toMonoidHom
  have hψc : Continuous ψ := continuous_const.prodMk
    (continuous_fst.comp (T.extendedRep 0).continuous_toFun)
  have hfc : Continuous (MilnorJoin.mapFun F) :=
    MilnorJoin.continuous_mapFun ((T.extendedEmbedding 0).comp (L.splitting 0)).continuous_toFun
  have hgc : Continuous fun e => MilnorJoin.mapFun ψ (r e) :=
    (MilnorJoin.continuous_mapFun hψc).comp r.continuous
  have hg : ∀ (g : T.extendedGroup 0) (e : MilnorJoin.Point (T.extendedGroup (0 + 1))),
      MilnorJoin.mapFun ψ (r (ι g • e)) = ψ g • MilnorJoin.mapFun ψ (r e) := fun g e =>
    (congrArg (MilnorJoin.mapFun ψ) (hr g e)).trans (MilnorJoin.mapFun_smul ψ g _)
  obtain ⟨h, hhc, hh, h0, h1⟩ := MilnorJoin.exists_equivariant_homotopy (P := MilnorJoin.Point Γ)
    (MonoidHom.id Γ) (hgc.comp hfc) continuous_id
    (fun γ e => ((congrArg (fun y => MilnorJoin.mapFun ψ (r y))
      (MilnorJoin.mapFun_smul F γ e)).trans (hg (φ γ) _)).trans
        (congrArg (· • MilnorJoin.mapFun ψ (r (MilnorJoin.mapFun F e))) (hψ γ)))
    fun _ _ => rfl
  let : MulAction (T.extendedGroup 0) (MilnorJoin.Point (T.extendedGroup (0 + 1))) :=
    MulAction.compHom _ ι
  obtain ⟨h', hhc', hh', h0', h1'⟩ := MilnorJoin.exists_equivariant_homotopy
    (P := MilnorJoin.Point (T.extendedGroup (0 + 1))) ι (hfc.comp hgc) continuous_id
    (fun g e => ((congrArg (MilnorJoin.mapFun F) (hg g e)).trans
      (MilnorJoin.mapFun_smul F (ψ g) _)).trans
        (congrArg (fun a => ι a • MilnorJoin.mapFun F (MilnorJoin.mapFun ψ (r e))) (hφ g)))
    fun _ _ => rfl
  exact weakEquivalences_spectrumMap
    (P := ReflectionJoin (sign (L.splittingRep 0)) (ContinuousMonoidHom.id Γ).toMonoidHom)
    (P' := ReflectionJoin (sign (T.extendedRep 0)) ι)
    (φ := φ) (ψ := ψ) hψ hφ (fun _ => rfl)
    (f := ReflectionJoin.map (sign (L.splittingRep 0)) (ContinuousMonoidHom.id Γ).toMonoidHom
      (sign (T.extendedRep 0)) ι F)
    (ReflectionJoin.map_smul (fun _ => rfl) fun _ => rfl)
    (ReflectionJoin.continuous_map ((T.extendedEmbedding 0).comp (L.splitting 0)).continuous_toFun)
    (g := fun p => (MilnorJoin.mapFun ψ (r p.1), p.2))
    (fun g p => Prod.ext (hg g p.1) (congrArg (· * p.2)
      ((L.extendedHom_splitting 0 (ψ g)).1).symm))
    ((hgc.comp continuous_fst).prodMk continuous_snd)
    (h := fun a => (h (a.1.1, a.2), a.1.2)) (fun t γ p => Prod.ext (hh t γ p.1) rfl)
    ((hhc.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)
    (fun p => Prod.ext (h0 p.1) rfl) (fun p => Prod.ext (h1 p.1) rfl)
    (h' := fun a => (h' (a.1.1, a.2), a.1.2)) (fun t γ p => Prod.ext (hh' t γ p.1) rfl)
    ((hhc'.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)
    (fun p => Prod.ext (h0' p.1) rfl) (fun p => Prod.ext (h1' p.1) rfl) true

/-- The circle as a new coordinate is not the zero class on `Σ^{n-1} MTH_{n-1}`, for `n = 1`. -/
theorem suspensionToShift_class_ne_zero :
    SequentialSpectrum.toHomotopyCategory.map (lowerShift (Stabilization.special (0 + 1)) 0) ≠
      SequentialSpectrum.toHomotopyCategory.map
        (0 : ((Stabilization.special (0 + 1)).lowerSpectrum 0).suspension ⟶
          ((Stabilization.special (0 + 1)).lowerSpectrum 0).shiftOne) := by
  let T := Stabilization.special (0 + 1)
  intro h
  let g : T.lowerSpectrum 0 ⟶ pointSpectrum :=
    spectrumMap (φ := (1 : T.lowerGroup 0 →* Unit))
      (fun _ => Subtype.ext (Matrix.ext fun i => i.elim0)) (f := fun _ => ()) (fun _ _ => rfl)
      continuous_const true
  let p : MilnorJoin (T.lowerGroup 0) := MilnorJoin.vertex 1
  let c : GenLoop (Fin (1 + 2 + 0)) ((T.lowerSpectrum 0).suspension.space (2 + 0))
      ((T.lowerSpectrum 0).suspension.base (2 + 0)) :=
    ⟨((T.lowerSpectrum 0).suspensionMk 2).comp
      ⟨fun y : Fin 3 → I => (thomLoop _ p true 2 (fun i => y i.castSucc), y (Fin.last 2)),
        ((thomLoop _ p true 2).1.continuous.comp
          (continuous_pi fun i : Fin 2 => continuous_apply i.castSucc)).prodMk
          (continuous_apply _)⟩, fun (y : Fin 3 → I) ⟨(i : Fin 3), hi⟩ => by
      refine SequentialSpectrum.suspensionMk_eq_base _ ?_
      induction i using Fin.lastCases with
      | last => exact Or.inr (by simpa using hi)
      | cast i => exact Or.inl ((thomLoop _ p true 2).2 _ ⟨i, hi⟩)⟩
  let f := lowerShift T 0
  let ξ := (T.lowerSpectrum 0).suspension.homotopyGroupOf 1 0 (Quotient.mk _ c)
  have e : (f ≫ SequentialSpectrum.shiftOneMap g).homotopyGroupMap 1 ξ = lineClass := by
    refine congrArg (pointSpectrum.shiftOne.homotopyGroupOf 1 0)
      (congrArg (Quotient.mk _) (GenLoop.ext _ _ fun (y : Fin 3 → I) => ?_))
    show SequentialSpectrum.Hom.app g 3
      (Space.insertLine (T.lowerRep 0).toMonoidHom (thomLoop _ p true 2 (fun i => y i.castSucc),
        y (Fin.last 2))) = lineLoop y
    refine (congrArg (fun z => SequentialSpectrum.Hom.app g 3
      (Space.insertLine (T.lowerRep 0).toMonoidHom (z, y (Fin.last 2))))
        (thomLoop_apply (T.lowerRep 0).toMonoidHom p true 2 fun i => y i.castSucc)).trans ?_
    refine (congrArg (fun d => Space.mk (1 : Unit →* orthogonalGroup (Fin 0) ℝ)
      (Disc.insertLine (y (Fin.last 2)) d))
        (Disc.map_ofCube (fun _ => ()) p true 2 fun i => y i.castSucc)).trans ?_
    exact (lineLoop_apply y).symm
  refine lineClass_ne_one (e.symm.trans ?_)
  have h1 : f.homotopyGroupMap 1 ξ = 1 := homotopyGroupMap_eq_one_of_map_eq f h 1 ξ
  rw [SequentialSpectrum.Hom.homotopyGroupMap_comp, h1, map_one]

/-- For the tower of the groups `SO(m)` in dimension one `H_0` is trivial. -/
theorem subsingleton_lowerGroup_special :
    Subsingleton ((Stabilization.special (0 + 1)).lowerGroup 0) := by
  let T := Stabilization.special (0 + 1)
  refine ⟨fun a b => Subtype.ext ?_⟩
  have hinj := (ExtendedSanity.bijective_extendedHom_snd_special (0 + 1) 0).1
  refine hinj (Subtype.ext ?_)
  have ha := ExtendedSanity.extendedHom_fst_special (0 + 1) 0 a.1
  have hb := ExtendedSanity.extendedHom_fst_special (0 + 1) 0 b.1
  rw [det_fin_one, a.2.1] at ha
  rw [det_fin_one, b.2.1] at hb
  ext i j
  rw [Subsingleton.elim (α := Fin 1) i 0, Subsingleton.elim (α := Fin 1) j 0]
  exact ha.symm.trans hb

/-- The collapse of the bundle over `H_0` to a point, one level up, is a weak equivalence. -/
theorem exists_weakEquivalence_shiftOne_pointSpectrum :
    ∃ g : ((Stabilization.special (0 + 1)).lowerSpectrum 0).shiftOne ⟶ pointSpectrum.shiftOne,
      SequentialSpectrum.weakEquivalences g := by
  let T := Stabilization.special (0 + 1)
  have := subsingleton_lowerGroup_special
  let ρ := (T.lowerRep 0).toMonoidHom
  let g : T.lowerSpectrum 0 ⟶ pointSpectrum :=
    spectrumMap (φ := (1 : T.lowerGroup 0 →* Unit))
      (fun _ => Subtype.ext (Matrix.ext fun i => i.elim0)) (f := fun _ => ()) (fun _ _ => rfl)
      continuous_const true
  have hv : ∀ (γ : T.lowerGroup 0) (p : MilnorJoin.Point (T.lowerGroup 0)), γ • p = p := fun γ p => by
    rw [Subsingleton.elim γ 1, one_smul]
  let k : pointSpectrum ⟶ T.lowerSpectrum 0 :=
    spectrumMap (φ := (1 : Unit →* T.lowerGroup 0))
      (fun _ => Subtype.ext (Matrix.ext fun i => i.elim0))
      (f := fun _ => MilnorJoin.vertex 1) (fun _ _ => (hv _ _).symm) continuous_const true
  obtain ⟨h, hhc, hh, h0, h1⟩ := MilnorJoin.exists_equivariant_homotopy
    (P := MilnorJoin.Point (T.lowerGroup 0)) (MonoidHom.id (T.lowerGroup 0))
    (f₀ := fun _ => MilnorJoin.vertex 1) (f₁ := id) continuous_const continuous_id
    (fun γ _ => (hv γ _).symm) fun _ _ => rfl
  have e₁ : SequentialSpectrum.toHomotopyCategory.map
      (SequentialSpectrum.shiftOneMap g ≫ SequentialSpectrum.shiftOneMap k) =
      SequentialSpectrum.toHomotopyCategory.map (𝟙 _) := by
    refine (SequentialSpectrum.Homotopy.ofLevelwise
      (fun q => ⟨fun z => Space.map (ρ := ρ) (ρ' := ρ) (φ := MonoidHom.id _) (fun _ => rfl)
          (f := fun p => h (p, z.2)) (hh z.2) z.1,
        Space.continuous_map_family (φ := MonoidHom.id _) (fun _ => rfl) hh hhc true (q + 1)⟩)
      (fun _ _ => rfl) ?_ ?_ ?_).eq_in_ho
    · intro q s x r
      induction x using Quotient.inductionOn with
      | _ a => rcases a with x | u <;> rfl
    · intro q x
      induction x using Quotient.inductionOn with
      | _ a =>
        rcases a with x | u
        · exact congrArg (Space.mk ρ) (Subtype.ext (Prod.ext (h0 _) rfl))
        · rfl
    · intro q x
      induction x using Quotient.inductionOn with
      | _ a =>
        rcases a with x | u
        · exact congrArg (Space.mk ρ) (Subtype.ext (Prod.ext (h1 _) rfl))
        · rfl
  have e₂ : SequentialSpectrum.shiftOneMap k ≫ SequentialSpectrum.shiftOneMap g = 𝟙 _ := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  refine ⟨SequentialSpectrum.shiftOneMap g, (SequentialSpectrum.weakEquivalences_iff_isIso _).2
    ⟨SequentialSpectrum.toHomotopyCategory.map (SequentialSpectrum.shiftOneMap k), ?_, ?_⟩⟩
  · rw [← Functor.map_comp, e₁, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, e₂, CategoryTheory.Functor.map_id]

/-- The circle as a new coordinate, over a point. -/
abbrev pointShift : pointSpectrum.suspension ⟶ pointSpectrum.shiftOne :=
  suspensionToShift Unit true (1 : Unit →* orthogonalGroup (Fin 0) ℝ)

/-- Over a point the circle as a new coordinate is bijective in every level. -/
theorem bijective_pointShift (q : ℕ) :
    Function.Bijective (SequentialSpectrum.Hom.app pointShift q) := by
  let ρ : Unit →* orthogonalGroup (Fin 0) ℝ := 1
  have hmk : ∀ x y : Disc Unit true q 0 0, x.1.2.2 = y.1.2.2 → x = y := fun x y e =>
    Subtype.ext (Prod.ext rfl (Prod.ext (funext fun i => funext fun j => j.elim0) e))
  have key : ∀ (x : Disc Unit true q 0 0) (t : I),
      (Disc.insertLine t x).1.2.2 ⬝ᵥ (Disc.insertLine t x).1.2.2 = 1 →
        (t = 0 ∨ t = 1) ∨ x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := fun x t h => by
    have h' : consLeft x.1.2.2 (lineHeight t x.1.2.2) ⬝ᵥ
        consLeft x.1.2.2 (lineHeight t x.1.2.2) = 1 := h
    rw [consLeft_dotProduct, lineHeight_mul_self t x.2.2.2] at h'
    rcases mul_eq_zero.1 (show ((2 * (t : ℝ) - 1) ^ 2 - 1) * (1 - x.1.2.2 ⬝ᵥ x.1.2.2) = 0 by
      linarith) with e | e
    · exact Or.inl ((sq_two_mul_sub_one_eq_one_iff t).1 (sub_eq_zero.1 e))
    · exact Or.inr (by linarith)
  have hbase : ∀ (z : pointSpectrum.space q) (t : I),
      Space.insertLine ρ (z, t) = Space.base ρ →
        pointSpectrum.suspensionMk q (z, t) = pointSpectrum.suspension.base q := by
    intro z t h
    refine pointSpectrum.suspensionMk_eq_base ?_
    rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
    · rcases key x t (Space.mk_eq_base_iff.1 h) with e | e
      exacts [Or.inr (by simpa using e), Or.inl (Space.mk_eq_base e)]
    · exact Or.inl rfl
  refine ⟨fun a b h => ?_, fun z => ?_⟩
  · induction a using Quot.ind with
    | _ a =>
      induction b using Quot.ind with
      | _ b =>
        obtain ⟨z, t⟩ := a
        obtain ⟨z', t'⟩ := b
        have h' : Space.insertLine ρ (z, t) = Space.insertLine ρ (z', t') := h
        by_cases hb : Space.insertLine ρ (z, t) = Space.base ρ
        · exact (hbase z t hb).trans (hbase z' t' (h'.symm.trans hb)).symm
        rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
        swap
        · exact absurd rfl hb
        rcases Space.exists_mk_or_eq_base z' with ⟨y, rfl⟩ | rfl
        swap
        · exact absurd h' hb
        rcases Space.mk_eq_mk_iff.1 h' with ⟨e, -⟩ | ⟨γ, e⟩
        · exact absurd (Space.mk_eq_base e) hb
        · have ev : consLeft x.1.2.2 (lineHeight t x.1.2.2) =
              consLeft y.1.2.2 (lineHeight t' y.1.2.2) := congrArg (fun d => d.1.2.2) e
          have ew : x.1.2.2 = y.1.2.2 := funext fun i => by
            rcases i with i | i
            · exact congrFun ev (Sum.inl i.succ)
            · exact i.elim0
          obtain rfl := hmk x y ew
          have et : lineHeight t x.1.2.2 = lineHeight t' x.1.2.2 := congrFun ev (Sum.inl 0)
          have hne : √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) ≠ 0 := by
            refine (Real.sqrt_pos.2 (sub_pos.2 (lt_of_le_of_ne x.2.2.2 fun e1 => hb ?_))).ne'
            exact Space.mk_eq_base (Disc.insertLine_isCollapsed t x (Or.inr (Or.inr e1)))
          rw [show t = t' from Subtype.ext (by have := mul_right_cancel₀ hne et; linarith)]
  · rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
    swap
    · exact ⟨pointSpectrum.suspension.base q, pointShift.app_base q⟩
    by_cases hf : x.1.2.2 ⬝ᵥ x.1.2.2 = 1
    · exact ⟨pointSpectrum.suspension.base q, (pointShift.app_base q).trans (Space.mk_eq_base hf).symm⟩
    let w : Fin q ⊕ Fin 0 → ℝ := fun i => x.1.2.2 (Sum.map Fin.succ id i)
    let h0 : ℝ := x.1.2.2 (Sum.inl 0)
    have hfw : x.1.2.2 = consLeft w h0 := funext fun i => by
      rcases i with i | i
      · induction i using Fin.cases <;> rfl
      · exact i.elim0
    have hdot : x.1.2.2 ⬝ᵥ x.1.2.2 = w ⬝ᵥ w + h0 * h0 := by rw [hfw, consLeft_dotProduct]
    have hlt : x.1.2.2 ⬝ᵥ x.1.2.2 < 1 := lt_of_le_of_ne x.2.2.2 hf
    have hpos : 0 < 1 - w ⬝ᵥ w := by nlinarith [mul_self_nonneg h0]
    let v : Disc Unit true q 0 0 := ⟨((), Matrix.of fun _ j => j.elim0, w),
      Matrix.ext fun i => i.elim0, fun _ => funext fun i => i.elim0, by linarith⟩
    have hs : 0 < √(1 - w ⬝ᵥ w) := Real.sqrt_pos.2 hpos
    have hb : -√(1 - w ⬝ᵥ w) ≤ h0 ∧ h0 ≤ √(1 - w ⬝ᵥ w) := by
      have := Real.mul_self_sqrt hpos.le
      constructor <;> nlinarith
    let t : I := ⟨(h0 / √(1 - w ⬝ᵥ w) + 1) / 2, by
      constructor
      · have : -1 ≤ h0 / √(1 - w ⬝ᵥ w) := by rw [le_div_iff₀ hs]; linarith [hb.1]
        linarith
      · have : h0 / √(1 - w ⬝ᵥ w) ≤ 1 := by rw [div_le_iff₀ hs]; linarith [hb.2]
        linarith⟩
    have hh : lineHeight t w = h0 := by
      show (2 * ((h0 / √(1 - w ⬝ᵥ w) + 1) / 2) - 1) * √(1 - w ⬝ᵥ w) = h0
      field_simp
      ring
    refine ⟨pointSpectrum.suspensionMk q (Space.mk ρ v, t), congrArg (Space.mk ρ) (Subtype.ext
      (Prod.ext rfl (Prod.ext (funext fun i => funext fun j => j.elim0) ?_)))⟩
    show consLeft w (lineHeight t w) = x.1.2.2
    rw [hh, hfw]

/-- Over a point the circle as a new coordinate is a weak equivalence. -/
theorem weakEquivalences_pointShift : SequentialSpectrum.weakEquivalences pointShift := by
  have hc : ∀ q, CompactSpace (pointSpectrum.suspension.space q) := fun q => by
    have : CompactSpace (pointSpectrum.space q) := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · have : CompactSpace (Disc Unit true 0 0 0) := by
          have : Subsingleton (Disc Unit true 0 0 0) := ⟨fun x y => Subtype.ext (Prod.ext rfl
            (Prod.ext (funext fun i => funext fun j => j.elim0) (Subsingleton.elim _ _)))⟩
          exact Finite.compactSpace
        exact Quotient.compactSpace
      · exact (pointLoops.surjective q hq).compactSpace (pointLoops.loop q).1.continuous
    exact (show Function.Surjective (pointSpectrum.suspensionMk q) from Quot.mk_surjective).compactSpace
      (pointSpectrum.suspensionMk q).continuous
  have ht : ∀ q, T2Space (pointSpectrum.shiftOne.space q) := fun q =>
    pointLoops.t2Space (q + 1) (Nat.succ_pos q)
  let e : ∀ q, pointSpectrum.suspension.space q ≃ₜ pointSpectrum.shiftOne.space q := fun q =>
    haveI := hc q
    haveI := ht q
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_pointShift q))
      (SequentialSpectrum.Hom.app pointShift q).continuous
  exact SequentialSpectrum.weakEquivalences_of_homotopic_homeomorph pointShift e
    (fun q => (SequentialSpectrum.Hom.app pointShift q).comp ⟨Prod.fst, continuous_fst⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) fun q _ => pointShift.app_base q

end Special

end

/-! ### The spans of concrete lifts -/

section Concrete

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- The standard frame of `ℝ^{N}` in `ℝ^{q+N}` with the vector `0`, over a point `p`. -/
def standardDisc {P : Type} (p : P) (q N : ℕ) : Disc P true q N N :=
  ⟨(p, Matrix.of (Sum.elim (fun _ _ => 0) fun i j => if i = j then 1 else 0), 0), by
    refine ⟨?_, fun _ => mulVec_zero _, by simp⟩
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply, eq_comm]⟩

/-- The middle of a span has points off the base point. -/
theorem exists_splitDisc (L : T.ReflectionLift) (k q : ℕ) :
    ∃ x : SplitDisc L k q, x.1.2.2 ⬝ᵥ x.1.2.2 ≠ 1 :=
  ⟨standardDisc (MilnorJoin.vertex 1, 1) q _, by simp [standardDisc]⟩

/-- For the tower of the groups `O(m)`, in every dimension, the lift exists and its spans are not
trivial: neither leg of a span nor of the stable span, nor the map of spans collapses everything. -/
theorem exists_span_ne_base_full (m k q : ℕ) :
    ∃ (L : (Stabilization.full (m + 1)).ReflectionLift) (x : SplitDisc L k q) (t : I),
      SequentialSpectrum.Hom.app (L.span k).incl.hom q (splitMk L k q x) ≠ (L.span k).bulk.base q ∧
      projLoop L k q (splitMk L k q x) t ≠
        ((Stabilization.full (m + 1)).lowerSpectrum k).shiftOne.base q ∧
      SequentialSpectrum.Hom.app (L.spanMap k).boundary.hom q (splitMk L k q x) ≠
        (L.span (k + 1)).boundary.base q ∧
      stableProjLoop L q (SequentialSpectrum.Hom.app
          (GSpectrum.colimitIncl _ (fun k => (L.spanMap k).boundary) k).hom q (splitMk L k q x)) t ≠
        (Stabilization.full (m + 1)).madsenTillmann.shiftOne.base q := by
  obtain ⟨L⟩ := ReflectionLiftSanity.nonempty_reflectionLift_full m
  obtain ⟨x, hx⟩ := exists_splitDisc L k q
  let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
  exact ⟨L, x, t, span_incl_mk_ne_base L k q x hx,
    span_proj_mk_half_ne_base L k q x hx t rfl, spanMap_mk_ne_base L k q x hx,
    stableSpan_proj_mk_ne_base L k q x hx t rfl⟩

/-- For the tower of the groups `SO(m)`, the symmetry type of bosons, in dimension one the lift
exists, the left leg of its span is a weak equivalence, on the sheet `s = 1` the right legs are
weak equivalences in every dimension, and the stable span and the maps of spans are not constant. -/
theorem exists_span_special :
    ∃ L : (Stabilization.special (0 + 1)).ReflectionLift,
      GSpectrum.borelWeakEquivalences ℤˣ (L.span 0).incl ∧
      (∀ k, SequentialSpectrum.weakEquivalences (sheet L k ≫ (L.span k).proj.hom)) ∧
      ∀ k q, ∃ (x : SplitDisc L k q) (t : I),
        SequentialSpectrum.Hom.app (L.spanMap k).boundary.hom q (splitMk L k q x) ≠
          (L.span (k + 1)).boundary.base q ∧
        stableProjLoop L q (SequentialSpectrum.Hom.app
            (GSpectrum.colimitIncl _ (fun k => (L.spanMap k).boundary) k).hom q
              (splitMk L k q x)) t ≠
          (Stabilization.special (0 + 1)).madsenTillmann.shiftOne.base q := by
  obtain ⟨L⟩ := nonempty_reflectionLift_special
  refine ⟨L, borelWeakEquivalences_span_incl_special L, weakEquivalences_sheet_proj L,
    fun k q => ?_⟩
  obtain ⟨x, hx⟩ := exists_splitDisc L k q
  let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
  exact ⟨x, t, spanMap_mk_ne_base L k q x hx,
    stableSpan_proj_mk_ne_base L k q x hx t rfl⟩

/-- The homomorphism to `H_{n+k+3}` that `lowerToStable` is induced by is injective. -/
theorem injective_lowerToGroup (T : S.Stabilization) (k : ℕ) :
    Function.Injective (T.lowerToGroup k) :=
  (T.extendedFst_injective k).comp Subtype.coe_injective

end Concrete

/-! ### Orientations -/

section Orientation

open SymmetryType.Stabilization

/-- A frame of all of `ℝ^n` keeps its determinant when coordinate vectors are appended. -/
theorem det_extendFrame {n N : ℕ} (h : n ≤ N) (A : Matrix (Fin 0 ⊕ Fin n) (Fin n) ℝ) :
    ((extendFrame h A).submatrix Sum.inr id).det = (A.submatrix Sum.inr id).det := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : ((extendFrame h A).submatrix Sum.inr id).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (A.submatrix Sum.inr id) 0 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [extendFrame, extendZero, one_apply, Fin.ext_iff]
    · omega
  rw [← det_submatrix_equiv_self finSumFinEquiv, e, det_fromBlocks_zero₁₂, det_one, mul_one]

/-- The groups `SO` act on frames with determinant one. -/
theorem det_ρ_special (n j : ℕ) (γ : (Stabilization.special n).group j) :
    ((Stabilization.special n).ρ j γ : Matrix (Fin (n + j)) (Fin (n + j)) ℝ).det = 1 :=
  (mem_specialOrthogonalGroup_iff.1 (Subtype.mem γ)).2

/-- For the tower of the groups `SO` a point of degree `0` is a frame of the whole space, an
oriented point, and its class in `MTH` has one orientation. The map `lowerToStable` takes every
such point to one with the same orientation. -/
theorem lowerToStable_orientation (n k : ℕ) (x : LowerDisc (Stabilization.special (n + 1)) k 0) :
    (∃ y : StableDisc (Stabilization.special (n + 1)) (k + 3) 0,
      SequentialSpectrum.Hom.app ((Stabilization.special (n + 1)).lowerToStable k) 0
          (lowerMk (Stabilization.special (n + 1)) k 0 x) =
        stableMk (Stabilization.special (n + 1)) (k + 3) 0 y) ∧
    ∀ y : StableDisc (Stabilization.special (n + 1)) (k + 3) 0,
      SequentialSpectrum.Hom.app ((Stabilization.special (n + 1)).lowerToStable k) 0
          (lowerMk (Stabilization.special (n + 1)) k 0 x) =
        stableMk (Stabilization.special (n + 1)) (k + 3) 0 y →
      (y.1.2.1.submatrix Sum.inr id).det = (x.1.2.1.submatrix Sum.inr id).det := by
  let T := Stabilization.special (n + 1)
  have h : n + k ≤ n + 1 + (k + 3) := by omega
  refine ⟨⟨Disc.extend h (MilnorJoin.mapFun (T.lowerToGroup k)) x, rfl⟩, fun y e => ?_⟩
  have e' : Space.mk (T.ρ (k + 3)) (Disc.extend h (MilnorJoin.mapFun (T.lowerToGroup k)) x) =
      Space.mk (T.ρ (k + 3)) y := stabilization_app_injective T (k + 3) 0 e
  rcases Space.mk_eq_mk_iff.1 e' with ⟨h1, -⟩ | ⟨γ, hγ⟩
  · refine absurd ((extendZero_dotProduct h _ _).symm.trans h1) ?_
    rw [Disc.vec_eq_zero x, zero_dotProduct]
    exact zero_ne_one
  · rw [← det_extendFrame h x.1.2.1, ← hγ]
    show ((extendFrame h x.1.2.1 * (T.ρ (k + 3) γ⁻¹).1).submatrix Sum.inr id).det = _
    refine (congrArg det (submatrix_mul _ _ Sum.inr id id Function.bijective_id)).trans ?_
    refine (det_mul _ _).trans ?_
    exact (congrArg₂ (· * ·) rfl (det_ρ_special (n + 1) (k + 3) γ⁻¹)).trans (mul_one _)

/-- For `n = 1` the source `Σ⁰ MTH_0` of the first map is the sphere spectrum, as `MTO_0` is in
Freed–Hopkins, Remark 7.5, so its group `π_0` is not trivial. -/
theorem lowerSpectrum_zero_special :
    Nonempty (SequentialSpectrum.toHomotopyCategory.obj
          ((Stabilization.special (0 + 1)).lowerSpectrum 0) ≅
        SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{0}) ∧
      Nontrivial (((Stabilization.special (0 + 1)).lowerSpectrum 0).homotopyGroup 0) := by
  have := subsingleton_lowerGroup_special
  exact ⟨StiefelThom.nonempty_madsenTillmannSuspension_iso_sphereSpectrum _,
    nontrivial_homotopyGroup_zero_madsenTillmannSuspension _⟩

end Orientation

end SymmetryType.ReflectionPositiveSanity
