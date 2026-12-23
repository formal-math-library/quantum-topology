import Canon.CobordismLow.Structured.Proofs.Tower.Robust
import Canon.CobordismProgram.Fold.Proofs.Frame
import Canon.CobordismProgram.Strata.Proofs.WallShear.Deformation
import Canon.CobordismProgram.Wall.Proofs.Folded.Flatten

/-!
# Families straightened along the wall

A family with labelled frames is pulled back along the flattening of the first position, its last
time is raised and it is cut to half its intervals.  When the rise is small against the gaps so
left, and near the wall the members leave the levels of the first position inside the intervals,
this is again a family with labelled frames; the frame is the pulled back one, moved by the rise.
The construction commutes with pullbacks along maps of parameters.

## Main definitions

* `CobordismProgram.Folded.source δ r p`: the point a straightened point comes from.
* `CobordismProgram.Folded.IsStraightenable x δ`: the conditions.
* `CobordismProgram.Folded.straighten x h r`: the straightened family.

## Main results

* `CobordismProgram.Folded.pullField_straighten`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType)
open CobordismLow (Opens.value)
open CobordismLow.Generic (Move)
open CobordismLow.DimensionOne (pullField pullFamily pullPoint)
open CobordismLow.Tower (trimGrid halfScale trimGrid_refines)
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Folded

variable {n m l : ℕ} {k : Fin (n + 1) → ℕ} {δ : ℝ}

/-- The point with the last time lowered by the rise there. -/
def lower (δ : ℝ) (r : C(TopologicalSimplex l, I)) (p : Point (n + 1) l) : Point (n + 1) l :=
  ((p.1.1, p.1.2 - Pi.single (Fin.last n)
    (raiseAmount (r p.2) * raiseProfile δ (p.1.1 0))), p.2)

/-- The point a straightened point comes from. -/
def source (δ : ℝ) (r : C(TopologicalSimplex l, I)) (p : Point (n + 1) l) : Point (n + 1) l :=
  Fold.positionPoint (flatChange r) (lower δ r p)

/-- Lowering is continuous. -/
theorem continuous_lower (δ : ℝ) (r : C(TopologicalSimplex l, I)) :
    Continuous (lower (n := n) δ r) := by
  have h₁ : Continuous fun p : Point (n + 1) l ↦ raiseProfile δ (p.1.1 0) :=
    (contDiff_raiseProfile δ).continuous.comp (by fun_prop)
  have h₂ : Continuous fun p : Point (n + 1) l ↦ raiseAmount (r p.2) := by
    unfold raiseAmount
    fun_prop
  exact (continuous_fst.fst.prodMk (continuous_fst.snd.sub
    ((continuous_single (Fin.last n)).comp (h₂.mul h₁)))).prodMk continuous_snd

/-- The source is continuous. -/
theorem continuous_source (δ : ℝ) (r : C(TopologicalSimplex l, I)) :
    Continuous (source (n := n) δ r) :=
  (Fold.continuous_positionPoint (IsSmoothAlongFibres.of_contDiff_param contDiff_flatten
    (continuous_subtype_val.comp r.continuous) univ)).comp (continuous_lower δ r)

/-- Lowering undoes raising. -/
theorem lower_apply_raiseMove {N : ℕ} (hδ : 0 < δ) (r : C(TopologicalSimplex l, I))
    (p : Point (n + 1) l) : lower δ r ((raiseMove n N δ r hδ).apply p) = p := by
  simp [apply_raiseMove, lower]

/-- Raising undoes lowering. -/
theorem apply_raiseMove_lower {N : ℕ} (hδ : 0 < δ) (r : C(TopologicalSimplex l, I))
    (p : Point (n + 1) l) : (raiseMove n N δ r hδ).apply (lower δ r p) = p := by
  simp [apply_raiseMove, lower]

/-- A vector moved by the rise. -/
abbrev raiseTangent (hδ : 0 < δ) (r : C(TopologicalSimplex l, I)) (p : Point (n + 1) l) :
    Ambient (n + 1) →L[ℝ] Ambient (n + 1) :=
  (raiseMove n 0 δ r hδ).tangentMap p

/-- The grid cut to half the intervals. -/
abbrev halved (G : IntervalGrid k l) : IntervalGrid k l :=
  trimGrid (halfScale l) G

/-- The straightened set. -/
def straightSet (δ : ℝ) (r : C(TopologicalSimplex l, I)) (G : IntervalGrid k l)
    (M : Set (Point (n + 1) l)) : Set (Point (n + 1) l) :=
  {p | timeParam p ∈ (halved G).box ∧ source δ r p ∈ M}

/-- The rise is small against the gaps left by halving. -/
def HasMargins (δ : ℝ) (G : IntervalGrid k l) : Prop :=
  ∀ i j s, (G i).lo j s + 4 * δ ^ 2 ≤ (halved G i).lo j s ∧
    (halved G i).hi j s + 4 * δ ^ 2 ≤ (G i).hi j s

/-- Near the wall the set leaves the levels of the first position inside the intervals. -/
def LeavesLevels (δ : ℝ) (G : IntervalGrid k l) (M : Set (Point (n + 1) l)) : Prop :=
  ∀ q ∈ M, |q.1.1 0| ≤ 2 * δ → ∀ τ ∈ Icc (0 : ℝ) (4 * δ ^ 2),
    ((q.1.2 + Pi.single (Fin.last n) τ, q.2) : _ × TopologicalSimplex l) ∈ (halved G).box →
      ∀ i j, q.1.2 i ∈ Icc ((G i).lo j q.2) ((G i).hi j q.2) → ∀ w : Fin (n + 1) → ℝ,
        ∃ e ∈ verticalTangent M q, e.1 0 = 0 ∧ ∀ i', i ≤ i' → e.2 i' = w i'

/-- The rise stays in `[0, 4δ²]`. -/
theorem rise_mem (hδ : 0 < δ) (r : I) (y : ℝ) :
    raiseAmount r * raiseProfile δ y ∈ Icc (0 : ℝ) (4 * δ ^ 2) :=
  ⟨mul_nonneg (raiseAmount_mem r).1 (raiseProfile_nonneg _ _),
    (mul_le_of_le_one_left (raiseProfile_nonneg _ _) (raiseAmount_mem r).2).trans
      (raiseProfile_le hδ y)⟩

/-- A time of the halved grid, lowered in the last direction, stays in the same interval. -/
theorem mem_Icc_of_halved {G : IntervalGrid k l} (hI : HasMargins δ G) {t : Fin (n + 1) → ℝ}
    {s : TopologicalSimplex l} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (4 * δ ^ 2)) {i : Fin (n + 1)} {j}
    (h : t i ∈ Icc ((halved G i).lo j s) ((halved G i).hi j s)) :
    (t - Pi.single (Fin.last n) τ : Fin (n + 1) → ℝ) i ∈ Icc ((G i).lo j s) ((G i).hi j s) := by
  obtain ⟨h₁, h₂⟩ := hI i j s
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · simp only [Pi.sub_apply, Pi.single_eq_same]
    constructor <;> linarith [h.1, h.2, hτ.1, hτ.2]
  · simp only [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero]
    constructor <;> nlinarith [h.1, h.2, sq_nonneg δ]

/-- A time of the halved box, lowered in the last direction, stays in the box. -/
theorem mem_box_of_halved {G : IntervalGrid k l} (hI : HasMargins δ G) {t : Fin (n + 1) → ℝ}
    {s : TopologicalSimplex l} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (4 * δ ^ 2))
    (h : (t, s) ∈ (halved G).box) : (t - Pi.single (Fin.last n) τ, s) ∈ G.box := fun i ↦ by
  obtain ⟨h₁, -⟩ := hI i 0 s
  obtain ⟨-, h₂⟩ := hI i (Fin.last (k i)) s
  obtain ⟨h₃, h₄⟩ := h i
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · simp only [Pi.sub_apply, Pi.single_eq_same]
    constructor <;> linarith [hτ.1, hτ.2]
  · simp only [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero]
    constructor <;> nlinarith [sq_nonneg δ]

section Set

variable {G : IntervalGrid k l} {M : Set (Point (n + 1) l)} {r : C(TopologicalSimplex l, I)}

/-- In finitely many coordinates the straightened set is the raised pullback, near each point. -/
theorem exists_chart_straightSet (hM : IsBordismFamily G M) (hδ : 0 < δ)
    (hr : Fold.IsPositionChange (flatChange r) G M) :
    ∃ N : ℕ, (∀ p ∈ straightSet δ r G M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold (n + 1) (inclPoint N ⁻¹' straightSet δ r G M) ∧
      ∀ p ∈ straightSet δ r G M, verticalTangent (straightSet δ r G M) p =
        (Fold.positionTangent (flatChange r) M (lower δ r p)).map
          (raiseTangent hδ r (lower δ r p)).toLinearMap := by
  obtain ⟨N₀, hN₀⟩ := (Fold.isBordismFamily_positionPullback hM hr).exists_chart_le
  obtain ⟨hN, hfam⟩ := hN₀ (N₀ + 1) N₀.le_succ
  set pre := Fold.positionPoint (flatChange r) ⁻¹' M with hpre
  let F := raiseMove n N₀ δ r hδ
  have himage : ∀ p, p ∈ F.apply '' pre ↔ source δ r p ∈ M := fun p ↦
    ⟨fun ⟨q, hq, hqp⟩ ↦ by
      rw [← hqp, source, lower_apply_raiseMove hδ r q]
      exact hq,
      fun hp ↦ ⟨lower δ r p, hp, apply_raiseMove_lower hδ r p⟩⟩
  have hbox : IsOpen (timeParam ⁻¹' (halved G).box : Set (Point (n + 1) l)) :=
    (halved G).isOpen_box.preimage continuous_timeParam
  refine ⟨N₀ + 1, fun p hp ↦ F.zero_image hN p ((himage p).2 hp.2),
    IsFibrewiseSubmanifold.of_local fun q hq ↦ ⟨_, inclPoint (N₀ + 1) ⁻¹'
      (timeParam ⁻¹' (halved G).box), F.isFibrewiseSubmanifold_image hN hfam,
      (himage _).2 hq.2, hbox.preimage (continuous_inclPoint _), hq.1,
      fun z hz ↦ ⟨fun h ↦ (himage _).2 h.2, fun h ↦ ⟨hz, (himage _).1 h⟩⟩⟩, fun p hp ↦ ?_⟩
  have hlow : lower δ r p ∈ pre := hp.2
  have h := F.map_verticalTangent hN hfam hlow
  rw [apply_raiseMove_lower hδ r p, Fold.verticalTangent_positionPullback hM hr hlow] at h
  have hloc : verticalTangent (straightSet δ r G M) p = verticalTangent (F.apply '' pre) p := by
    unfold verticalTangent
    congr 1
    refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2 ?_))
    filter_upwards [(Continuous.prodMk_left (X := Ambient (n + 1))
      p.2).continuousAt.preimage_mem_nhds (hbox.mem_nhds hp.1)] with e he
    exact ⟨fun h ↦ (himage (e, p.2)).2 h.2, fun h ↦ ⟨he, (himage (e, p.2)).1 h⟩⟩
  rw [hloc, ← h]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  show (raiseMove n N₀ δ r hδ).tangentMap _ v = (raiseMove n 0 δ r hδ).tangentMap _ v
  rw [tangentMap_raiseMove, tangentMap_raiseMove]

/-- The straightened set is a family of bordisms over the halved grid. -/
theorem isBordismFamily_straightSet (hM : IsBordismFamily G M) (hδ : 0 < δ)
    (hI : HasMargins δ G) (hr : Fold.IsPositionChange (flatChange r) G M)
    (hleave : LeavesLevels δ G M) :
    IsBordismFamily (halved G) (straightSet δ r G M) := by
  obtain ⟨N, hN, hfam, htan⟩ := exists_chart_straightSet hM hδ hr
  have hpos := Fold.isBordismFamily_positionPullback hM hr
  have hclosed : ∀ p ∈ closure (straightSet δ r G M), timeParam p ∈ (halved G).box →
      p ∈ straightSet δ r G M := fun p hp hb ↦ by
    refine ⟨hb, hpos.isClosed (lower δ r p)
      (map_mem_closure (continuous_lower δ r) hp fun q hq ↦ hq.2) ?_⟩
    exact mem_box_of_halved hI (rise_mem hδ _ _) hb
  have hbdd : Bornology.IsBounded
      ((fun p : Point (n + 1) l ↦ p.1.1) '' straightSet δ r G M) := by
    refine hpos.bounded.subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨lower δ r p, hp.2, rfl⟩
  refine
    { mem_box := fun p hp ↦ hp.1
      exists_chart := ⟨N, hN, hfam⟩
      isClosed := hclosed
      proper := fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKb
      bounded := hbdd
      submersive := fun p hp i j hij w ↦ ?_ }
  rw [htan p hp]
  set q := lower δ r p with hqdef
  have hτ := rise_mem (δ := δ) hδ (r p.2) (p.1.1 0)
  have hqi : q.1.2 i ∈ Icc ((G i).lo j q.2) ((G i).hi j q.2) := mem_Icc_of_halved hI hτ hij
  rcases le_total (2 * δ) |p.1.1 0| with hfar | hnear
  · obtain ⟨e, he, hew⟩ := hpos.submersive q hp.2 i j hqi w
    rw [Fold.verticalTangent_positionPullback hM hr hp.2] at he
    refine ⟨_, ⟨e, he, rfl⟩, fun i' hi' ↦ ?_⟩
    have h0 : deriv (raiseProfile δ) (q.1.1 0) = 0 := deriv_raiseProfile_of_le_abs hδ hfar
    show ((raiseMove n 0 δ r hδ).tangentMap q e).2 i' = w i'
    simp [tangentMap_raiseMove, h0, hew i' hi']
  · obtain ⟨e, he, he0, hew⟩ := hleave (source δ r p) hp.2
      (by
        have h : (source δ r p).1.1 0 = flatten (r p.2) (p.1.1 0) := by
          simp [source, Fold.positionPoint, flatChange, lower]
        rw [h]
        exact (abs_flatten_le _ _).trans hnear)
      _ hτ (by simpa [source, Fold.positionPoint, lower, timeParam] using hp.1) i j hqi w
    refine ⟨_, ⟨e, ?_, rfl⟩, fun i' hi' ↦ ?_⟩
    · show Fold.positionLinear (n + 1) _ e ∈ verticalTangent M _
      rw [show Fold.positionLinear (n + 1) (Fold.positionRate (flatChange r) q) e = e from
        Prod.ext (funext fun j ↦ by
          rcases eq_or_ne j 0 with rfl | hj <;> simp [Fold.positionLinear_apply, *]) rfl]
      exact he
    · show ((raiseMove n 0 δ r hδ).tangentMap q e).2 i' = w i'
      simp [tangentMap_raiseMove, he0, hew i' hi']

end Set

/-! ### Families -/

variable {a b c : SimplexCategory} {L : Type} [TopologicalSpace L]

/-- A family with labelled frames can be straightened: its wall is transverse, the last vectors
point to the positive side on it, and the rise is small. -/
structure IsStraightenable (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a)
    (δ : ℝ) : Prop where
  /-- The rise is positive. -/
  pos : 0 < δ
  /-- It is made where the flattening is linear. -/
  le_one : δ ≤ 1
  /-- The wall is transverse. -/
  transverse : Strata.IsWallTransverse x.family
  /-- On the wall the last vectors point to the positive side. -/
  inward : ∀ p : x.family.total, p.1.1.1 0 = 0 →
    0 < Fold.height ((Opens.value x p).1 (Fin.last n))
  /-- It is small against the gaps. -/
  margins : HasMargins δ x.family.intervals
  /-- It is made where the members leave the levels. -/
  leaves : LeavesLevels δ x.family.intervals x.family.total

variable {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}

/-- Pullbacks of straightenable families are straightenable. -/
theorem IsStraightenable.pull (h : IsStraightenable x δ)
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    IsStraightenable (pullField u x) δ where
  pos := h.pos
  le_one := h.le_one
  transverse := h.transverse.pullFamily u
  inward p hp := h.inward (pullPoint u x.family p) hp
  margins i j s := h.margins i j (u s)
  leaves q hq hq0 τ hτ hbox i j hij w := by
    rw [show (pullField u x).family = pullFamily u x.family from rfl,
      Strata.verticalTangent_total_pullFamily]
    exact h.leaves (q.1, u q.2) (pullPoint u x.family ⟨q, hq⟩).2 hq0 τ hτ (fun i' ↦ hbox i')
      i j hij w

/-- The parts may be straightened one by one. -/
theorem IsStraightenable.leaves_part (h : IsStraightenable x δ) (β : Fin m) :
    LeavesLevels δ x.family.intervals (x.family.part β) := fun q hq hq0 τ hτ hb i j hij w ↦ by
  rw [x.family.verticalTangent_part hq]
  exact h.leaves q (mem_iUnion.2 ⟨β, hq⟩) hq0 τ hτ hb i j hij w

/-- The straightened family of bordisms. -/
def straightFamily (h : IsStraightenable x δ) (r : C(TopologicalSimplex b.len, I)) :
    BordismFamily (n + 1) m k b.len where
  intervals := halved x.family.intervals
  part β := straightSet δ r x.family.intervals (x.family.part β)
  isBordismFamily β := isBordismFamily_straightSet (x.family.isBordismFamily β) h.pos h.margins
    ((isPositionChange_flatten x.family h.transverse r).part β) (h.leaves_part β)
  disjoint _ _ hne := Set.disjoint_left.2 fun _ h₁ h₂ ↦
    Set.disjoint_left.1 (x.family.disjoint hne) h₁.2 h₂.2

/-- Its union is the straightened union. -/
theorem total_straightFamily (h : IsStraightenable x δ) (r : C(TopologicalSimplex b.len, I)) :
    (straightFamily h r).total = straightSet δ r x.family.intervals x.family.total := by
  ext p
  simp only [BordismFamily.total, straightFamily, straightSet, mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ⟨β, hb, hp⟩ ↦ ⟨hb, β, hp⟩, fun ⟨hb, β, hp⟩ ↦ ⟨β, hb, hp⟩⟩

/-- The rate at a straightened point. -/
def rateAt (r : C(TopologicalSimplex l, I)) (p : Point (n + 1) l) : ℝ :=
  deriv (flatten (r p.2)) (p.1.1 0)

/-- The rate is continuous. -/
theorem continuous_rateAt (r : C(TopologicalSimplex l, I)) :
    Continuous (rateAt (n := n) r) := by
  have hs : IsSmoothAlongFibres (flatChange r) univ := IsSmoothAlongFibres.of_contDiff_param
    contDiff_flatten (continuous_subtype_val.comp r.continuous) univ
  exact (((continuousOn_univ.1 (hs.fibreDeriv isOpen_univ).continuousOn).comp
    (by fun_prop : Continuous fun p : Point (n + 1) l ↦ (p.1.1 0, p.2))).clm_apply
      (continuous_const (y := (1 : ℝ))))

/-- The point of the family under a straightened point. -/
def sourcePoint (h : IsStraightenable x δ) (r : C(TopologicalSimplex b.len, I))
    (p : (straightFamily h r).total) : x.family.total :=
  ⟨source δ r p.1, ((total_straightFamily h r).subset p.2).2⟩

/-- Where the rate vanishes the last vector at the source points to the positive side. -/
theorem rateAt_ne_zero_or (h : IsStraightenable x δ) (r : C(TopologicalSimplex b.len, I))
    (p : (straightFamily h r).total) :
    rateAt r p.1 ≠ 0 ∨
      0 < Fold.height ((Opens.value x (sourcePoint h r p)).1 (Fin.last n)) :=
  or_iff_not_imp_left.2 fun hc ↦ h.inward _ (by
    simpa [sourcePoint, source, Fold.positionPoint, flatChange, lower] using
      flatten_eq_zero_of_deriv_eq_zero (r p.1.2) (not_not.1 hc))

/-- The straightened field: the pulled back frame moved by the rise, and the label. -/
def straightField (h : IsStraightenable x δ) (r : C(TopologicalSimplex b.len, I)) :
    TangentField (labelType (n + 1) L) (straightFamily h r).total where
  value p := (fun i ↦ raiseTangent h.pos r (lower δ r p.1)
    (Fold.foldFrame (rateAt r p.1) (Opens.value x (sourcePoint h r p)).1 i),
      (Opens.value x (sourcePoint h r p)).2)
  continuous_value := by
    have hs : Continuous fun p : (straightFamily h r).total ↦
        Opens.value x (sourcePoint h r p) :=
      (x.str : TangentField (labelType (n + 1) L) x.family.total).continuous_value.comp
        (((continuous_source δ r).comp continuous_subtype_val).subtype_mk _)
    have hf := Fold.continuousOn_foldFrame.comp_continuous
      (((continuous_rateAt r).comp continuous_subtype_val).prodMk (continuous_fst.comp hs))
      (rateAt_ne_zero_or h r)
    exact (continuous_pi fun i ↦ (raiseMove n 0 δ r h.pos).continuous_tangentMap
      ((continuous_lower δ r).comp continuous_subtype_val) ((continuous_apply i).comp hf)).prodMk
        (continuous_snd.comp hs)
  isAdmissible p := by
    have hp := (total_straightFamily h r).subset p.2
    obtain ⟨_, _, _, htan⟩ := exists_chart_straightSet x.family.isBordismFamily_total h.pos
      (isPositionChange_flatten x.family h.transverse r) (G := x.family.intervals)
    have he := ((x.str : TangentField (labelType (n + 1) L) x.family.total).isAdmissible
      (sourcePoint h r p))
    have := (frameType (n + 1) (n + 1)).isAdmissible_map
      (Fold.isAdmissible_foldFrame (rateAt_ne_zero_or h r p) he)
      (L := (raiseTangent h.pos r (lower δ r p.1)).toLinearMap)
      ((Move.tangentMap_injective _ _).injOn)
    rw [show verticalTangent (straightFamily h r).total p.1 = _ from
      (congrArg (fun M ↦ verticalTangent M p.1) (total_straightFamily h r)).trans (htan p.1 hp)]
    exact this

/-- **The straightened family.** -/
def straighten (h : IsStraightenable x δ) (r : C(TopologicalSimplex b.len, I)) :
    StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b :=
  ⟨straightFamily h r, straightField h r⟩

/-- **Straightening commutes with pullbacks.** -/
theorem pullField_straighten (h : IsStraightenable x δ) (r : C(TopologicalSimplex b.len, I))
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    pullField u (straighten h r) = straighten (h.pull u) (r.comp u) :=
  StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun _ ↦ Set.ext fun _ ↦ Iff.rfl))
    fun _ _ _ ↦ rfl

end CobordismProgram.Folded
