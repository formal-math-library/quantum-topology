import Canon.AlgebraicTopology.SimpleHomotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Set Metric Real Topology RelCWComplex

universe u

noncomputable section

namespace Topology.SimpleHomotopySanity

/-- A finite discrete space is a finite CW complex with only `0`-cells. -/
@[instance_reducible]
def finiteCWSpaceOfDiscrete (Y : Type) [TopologicalSpace Y] [DiscreteTopology Y] [Finite Y] :
    FiniteCWSpace Y :=
  let _ : CWComplex (univ : Set Y) := CWComplex.ofDiscreteTopology
  have : RelCWComplex.FiniteDimensional (univ : Set Y) :=
    ⟨Filter.eventually_atTop.2 ⟨1, fun m hm ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact (inferInstance : IsEmpty PEmpty)⟩⟩
  have : RelCWComplex.FiniteType (univ : Set Y) :=
    ⟨fun m ↦ by
      cases m with
      | zero => exact (Set.finite_univ (α := Y)).to_subtype
      | succ k =>
        exact Finite.intro (n := 0)
          ⟨fun i ↦ PEmpty.elim i, Fin.elim0, fun i ↦ PEmpty.elim i, fun i ↦ Fin.elim0 i⟩⟩
  have := RelCWComplex.finite_of_finiteDimensional_finiteType (univ : Set Y)
  { }

instance : FiniteCWSpace Unit := finiteCWSpaceOfDiscrete Unit

instance : FiniteCWSpace Empty := finiteCWSpaceOfDiscrete Empty

/-- The subcomplex `skeletonLT univ ⊤` is the whole complex. -/
theorem coe_skeletonLT_top {X : Type*} [TopologicalSpace X] [CWSpace X] :
    (skeletonLT (univ : Set X) ⊤ : Set X) = univ := by
  simp only [coe_skeletonLT, ENat.natCast_lt_top, iUnion_true, empty_union]
  exact CWComplex.union

/-- A relative CW complex with an `n`-cell has dimension at least `n`.
Catalogue: ht-def-dimension-of-a-cw-complex. -/
theorem le_relDimension {X : Type*} [TopologicalSpace X] (C : Set X) {D : Set X}
    [RelCWComplex C D] (n : ℕ) (i : cell C n) : (n : ℕ∞) ≤ relDimension C :=
  le_iSup₂_of_le (f := fun (m : ℕ) (_ : Nonempty (cell C m)) ↦ (m : ℕ∞)) n ⟨i⟩ le_rfl

/-- The dimension of `(C, D)` is at most `n` iff no cells of dimension above `n` are attached.
Catalogue: ht-def-dimension-of-a-cw-complex. -/
theorem relDimension_le_iff {X : Type*} [TopologicalSpace X] (C : Set X) {D : Set X}
    [RelCWComplex C D] (n : ℕ) : relDimension C ≤ n ↔ ∀ m, n < m → IsEmpty (cell C m) := by
  rw [relDimension, iSup₂_le_iff]
  constructor
  · intro h m hm
    refine not_nonempty_iff.1 fun hne ↦ ?_
    have : m ≤ n := by exact_mod_cast h m hne
    exact absurd this (not_le.2 hm)
  · intro h m hne
    by_contra hlt
    have hlt' : n < m := by exact_mod_cast not_le.1 hlt
    exact (h m hlt').false hne.some

/-- The point, with its one `0`-cell, has dimension `0`.
Catalogue: ht-def-dimension-of-a-cw-complex. -/
theorem relDimension_unit : relDimension (univ : Set Unit) = 0 := by
  have h := (relDimension_le_iff (univ : Set Unit) 0).2 fun m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact (inferInstance : IsEmpty PEmpty)
  exact le_antisymm (by exact_mod_cast h) zero_le

/-- The target of an elementary collapse is nonempty: the face `D₋` of the disk maps into it.
Catalogue: ht-def-elementary-collapse. -/
theorem nonempty_of_isElementaryCollapse {X : Type*} [TopologicalSpace X] [CWSpace X]
    {K L : Subcomplex (univ : Set X)} (h : Subcomplex.IsElementaryCollapse K L) :
    (L : Set X).Nonempty := by
  obtain ⟨-, n, i, j, -, φ, -, -, -, -, -, -, -, hD⟩ := h
  refine ⟨φ (fun _ ↦ -1), hD ⟨?_, Or.inr rfl⟩⟩
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp

/-- No subcomplex collapses elementarily onto itself: two cells must be removed.
Catalogue: ht-def-elementary-collapse. -/
theorem not_isElementaryCollapse_self {X : Type*} [TopologicalSpace X] [CWSpace X]
    (K : Subcomplex (univ : Set X)) : ¬ Subcomplex.IsElementaryCollapse K K := by
  rintro ⟨-, n, i, j, hc, -⟩
  have : (⟨n, i⟩ : Σ m, cell (univ : Set X) m) ∈
      {c : Σ m, cell (univ : Set X) m | c.2 ∈ K.I c.1 ∧ c.2 ∉ K.I c.1} := by
    rw [hc]; exact mem_insert _ _
  exact this.2 this.1

abbrev IntervalD1 : Type := Icc (-1 : ℝ) 1

theorem neg_one_le_one' : (-1 : ℝ) ≤ 1 := by norm_num

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- A point of the unit sphere of `ℝ¹` has `|x 0| = 1`. -/
theorem abs_eq_one_of_mem_sphere {x : Fin 1 → ℝ} (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
    |x 0| = 1 := by
  have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  exact le_antisymm (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
    (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_closedBall_self zero_le_one

/-- The source of a `0`-dimensional point map is the ball of `ℝ⁰`. -/
theorem single_source_eq {Y : Type*} (y : Y) :
    (PartialEquiv.single (![] : Fin 0 → ℝ) y).source = ball 0 1 := by
  ext x
  simp [Subsingleton.elim x ![], Subsingleton.elim (0 : Fin 0 → ℝ) ![]]

/-- The endpoint `1` (for `true`) or `-1` (for `false`) of `D¹`. -/
def intervalEnd (b : Bool) : IntervalD1 := projIcc (-1) 1 neg_one_le_one' (if b then 1 else -1)

theorem abs_intervalEnd (b : Bool) : |(intervalEnd b : ℝ)| = 1 := by
  cases b <;> simp [intervalEnd, projIcc]

/-- The open `1`-cell of `D¹`: `x ↦ x₀`, clamped to `[-1, 1]` off the closed cube. -/
def intervalCellMap : PartialEquiv (Fin 1 → ℝ) IntervalD1 where
  toFun x := projIcc (-1) 1 neg_one_le_one' (x 0)
  invFun y := fun _ ↦ y.1
  source := ball 0 1
  target := {y | |y.1| < 1}
  map_source' x hx := by
    have h := mem_ball_fin_one.1 hx
    change |(projIcc (-1) 1 neg_one_le_one' (x 0) : ℝ)| < 1
    rw [projIcc_of_mem _ (abs_le.1 h.le)]
    exact h
  map_target' y hy := mem_ball_fin_one.2 hy
  left_inv' x hx := by
    funext i
    rw [Fin.fin_one_eq_zero i, projIcc_of_mem _ (abs_le.1 (mem_ball_fin_one.1 hx).le)]
  right_inv' y _ := projIcc_val _ y

theorem intervalCellMap_val {x : Fin 1 → ℝ} (hx : x ∈ closedBall (0 : Fin 1 → ℝ) 1) :
    (intervalCellMap x : ℝ) = x 0 := by
  change (projIcc (-1) 1 neg_one_le_one' (x 0) : ℝ) = x 0
  rw [projIcc_of_mem _ (abs_le.1 (mem_closedBall_fin_one.1 hx))]

theorem continuous_intervalCellMap : Continuous intervalCellMap :=
  show Continuous fun x : Fin 1 → ℝ ↦ projIcc (-1) 1 neg_one_le_one' (x 0) from
    (continuous_projIcc (h := neg_one_le_one')).comp (continuous_apply 0)

/-- The cells of `D¹`: two `0`-cells `±1`, one `1`-cell. -/
def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of `D¹ = e⁰ ∪ e⁰ ∪ e¹`. -/
def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) IntervalD1
  | 0, b => PartialEquiv.single ![] (intervalEnd b)
  | 1, _ => intervalCellMap
  | _ + 2, i => PEmpty.elim i

/-- The CW structure `D¹ = e⁰ ∪ e⁰ ∪ e¹` on `[-1, 1]`. -/
@[instance_reducible]
def intervalCWComplex : _root_.Topology.CWComplex (univ : Set IntervalD1) :=
  _root_.Topology.CWComplex.mkFinite univ intervalCell intervalMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Bool)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => single_source_eq _
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => continuous_intervalCellMap.continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦ continuous_subtype_val).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, -, hba⟩
        refine hne ?_
        change Bool at i j
        have h : intervalEnd j = intervalEnd i := hba
        cases i <;> cases j <;> first | rfl | (simp [intervalEnd, projIcc] at h; linarith)
      · change Bool at i
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : |(intervalCellMap b : ℝ)| < 1 := intervalCellMap.map_source hb
        change intervalCellMap b = intervalEnd i at hba
        rw [hba, abs_intervalEnd] at h
        exact lt_irrefl _ h
      · exact PEmpty.elim j
      · change Bool at j
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : |(intervalCellMap b : ℝ)| < 1 := intervalCellMap.map_source hb
        change intervalEnd j = intervalCellMap b at hab
        rw [← hab, abs_intervalEnd] at h
        exact lt_irrefl _ h
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have h1 := abs_eq_one_of_mem_sphere hx
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show intervalCell 0 from decide (0 < x 0)), ![],
          mem_zero_closedBall, ?_⟩
        change intervalEnd _ = intervalCellMap x
        apply Subtype.ext
        rw [intervalCellMap_val (mem_closedBall_fin_one.2 h1.le)]
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;> norm_num [intervalEnd, projIcc, h]
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine eq_univ_of_forall fun y ↦ ?_
      simp only [mem_iUnion, mem_image]
      exact ⟨1, (show intervalCell 1 from ()), fun _ ↦ y.1,
        mem_closedBall_fin_one.2 (abs_le.2 ⟨y.2.1, y.2.2⟩), projIcc_val neg_one_le_one' y⟩)

/-- `D¹ = e⁰ ∪ e⁰ ∪ e¹` as a finite CW complex. -/
instance : FiniteCWSpace IntervalD1 :=
  let _ : CWComplex (univ : Set IntervalD1) := intervalCWComplex
  have : RelCWComplex.FiniteDimensional (univ : Set IntervalD1) :=
    ⟨Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩⟩
  have : RelCWComplex.FiniteType (univ : Set IntervalD1) :=
    ⟨fun n ↦ match n with
      | 0 => (inferInstance : Finite Bool)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1})⟩
  have := RelCWComplex.finite_of_finiteDimensional_finiteType (univ : Set IntervalD1)
  { toT2Space := inferInstance, toCWComplex := intervalCWComplex }

/-- The subcomplex `{-1}` of `D¹`: the `0`-cell `-1` alone. -/
def intervalLeft : Subcomplex (univ : Set IntervalD1) where
  carrier := {intervalEnd false}
  I n := match n with
    | 0 => ({false} : Set Bool)
    | _ + 1 => ∅
  closed' := isClosed_singleton
  union' := by
    ext y
    simp only [empty_union, mem_iUnion, mem_singleton_iff]
    constructor
    · rintro ⟨n, ⟨j, hj⟩, hy⟩
      cases n with
      | zero =>
        have hj' : @Eq Bool j false := hj
        rw [openCell_zero_eq_singleton, mem_singleton_iff] at hy
        rw [hy]
        exact congrArg intervalEnd hj'
      | succ n => exact (show False from hj).elim
    · rintro rfl
      exact ⟨0, ⟨false, rfl⟩, by rw [openCell_zero_eq_singleton]; rfl⟩

/-- The point `(y, 1)` of the top face of `D¹ = [-1, 1]` for `y ∈ D⁰` is `1`. -/
theorem snoc_one (a : Fin 0 → ℝ) : (Fin.snoc a 1 : Fin 1 → ℝ) = fun _ ↦ 1 := by
  funext i
  rw [Fin.fin_one_eq_zero i]
  exact Fin.snoc_last (α := fun _ ↦ ℝ) ..

/-- `D¹ ↘e {-1}`. The edge `e¹` and its free face `e⁰ = {+1}` are the two cells not in
`{-1}`, and the identity characteristic map of `e¹` sends the top face `{+1}` onto `e⁰` and the
rest `{-1}` of the boundary into `{-1}`.
Catalogue: ht-def-elementary-collapse. -/
theorem isElementaryCollapse_interval :
    Subcomplex.IsElementaryCollapse (skeletonLT (univ : Set IntervalD1) ⊤) intervalLeft := by
  refine ⟨?_, 0, (show cell (univ : Set IntervalD1) 0 from true),
    (show cell (univ : Set IntervalD1) 1 from ()), ?_, fun x ↦ intervalCellMap x,
    continuous_intervalCellMap.continuousOn, fun x hx y hy h ↦ intervalCellMap.injOn hx hy h, rfl,
    ?_, fun a _ b _ _ ↦ Subsingleton.elim a b, ?_, ?_, ?_⟩
  · intro y _
    rw [← SetLike.mem_coe, coe_skeletonLT_top]
    exact mem_univ y
  · ext ⟨m, c⟩
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, skeletonLT_I, ENat.natCast_lt_top,
      true_and]
    rcases m with _ | _ | m
    · change Bool at c
      cases c
      · refine iff_of_false (fun h ↦ h (show false ∈ ({false} : Set Bool) from rfl)) ?_
        rintro (h | h)
        · exact Bool.noConfusion (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
        · exact absurd (Sigma.mk.inj_iff.1 h).1 (by omega)
      · exact iff_of_true (fun h ↦ Bool.noConfusion (show true = false from h)) (Or.inl rfl)
    · change Unit at c
      cases c
      exact iff_of_true (fun h ↦ (show False from h)) (Or.inr rfl)
    · exact PEmpty.elim c
  · intro x hx
    have h1 := abs_eq_one_of_mem_sphere hx
    apply closedCell_subset_skeletonLT 0 (show cell (univ : Set IntervalD1) 0 from decide (0 < x 0))
    rw [closedCell_zero_eq_singleton]
    change intervalCellMap x = intervalEnd (decide (0 < x 0))
    apply Subtype.ext
    rw [intervalCellMap_val (mem_closedBall_fin_one.2 h1.le)]
    rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;> norm_num [intervalEnd, projIcc, h]
  · show (fun y : Fin 0 → ℝ ↦ intervalCellMap (Fin.snoc y 1)) '' ball 0 1 =
      (fun _ ↦ intervalEnd true) '' ball 0 1
    exact image_congr fun a _ ↦ (congrArg intervalCellMap (snoc_one a)).trans rfl
  · rw [sphere_eq_empty_of_subsingleton one_ne_zero]
    exact mapsTo_empty _ _
  · rintro x ⟨-, hx | hx⟩
    · simp [sphere_eq_empty_of_subsingleton one_ne_zero] at hx
    · change projIcc (-1) 1 neg_one_le_one' (x 0) =
        projIcc (-1) 1 neg_one_le_one' (if false then 1 else -1)
      rw [show x 0 = -1 from hx]
      rfl

/-- Every subcomplex collapses to itself (the empty chain of elementary collapses).
Catalogue: ht-def-collapse-simple-homotopy-theory. -/
theorem collapses_refl {X : Type*} [TopologicalSpace X] [CWSpace X]
    (K : Subcomplex (univ : Set X)) : Subcomplex.Collapses K K :=
  Relation.ReflTransGen.refl

/-- If `K ↘ L` then `L` is a subcomplex of `K`: collapses only remove cells.
Catalogue: ht-def-collapse-simple-homotopy-theory. -/
theorem le_of_collapses {X : Type*} [TopologicalSpace X] [CWSpace X]
    {K L : Subcomplex (univ : Set X)} (h : Subcomplex.Collapses K L) : L ≤ K := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact hbc.1.trans ih

/-- `D¹ ↘ {-1}`, by the single elementary collapse above.
Catalogue: ht-def-collapse-simple-homotopy-theory. -/
theorem collapses_interval :
    Subcomplex.Collapses (skeletonLT (univ : Set IntervalD1) ⊤) intervalLeft :=
  Relation.ReflTransGen.single isElementaryCollapse_interval

/-- A cellular homeomorphism is a simple-homotopy equivalence.
Catalogue: ht-def-simple-homotopy-equivalence. -/
theorem isSimpleHomotopyEquiv_homeomorph {X Y : Type u} [TopologicalSpace X] [FiniteCWSpace X]
    [TopologicalSpace Y] [FiniteCWSpace Y] (h : X ≃ₜ Y)
    (hc : ∀ (n : ℕ) (x : X), x ∈ skeleton (univ : Set X) n ↔ h x ∈ skeleton (univ : Set Y) n) :
    (h : C(X, Y)).IsSimpleHomotopyEquiv :=
  ⟨h, .homeomorph h hc, ContinuousMap.Homotopic.refl _⟩

/-- The identity of a finite CW complex is a simple-homotopy equivalence.
Catalogue: ht-def-simple-homotopy-equivalence. -/
theorem isSimpleHomotopyEquiv_id (X : Type u) [TopologicalSpace X] [FiniteCWSpace X] :
    (ContinuousMap.id X).IsSimpleHomotopyEquiv :=
  ⟨_, .homeomorph (Homeomorph.refl X) fun _ _ ↦ Iff.rfl, ContinuousMap.Homotopic.refl _⟩

/-- An elementary composite has empty source iff it has empty target: no elementary collapse ends
at the empty complex, so nothing expands from it.
Catalogue: ht-def-simple-homotopy-equivalence. -/
theorem isEmpty_iff_of_isSimpleComposite {X Y : Type u} [TopologicalSpace X] [FiniteCWSpace X]
    [TopologicalSpace Y] [FiniteCWSpace Y] {f : C(X, Y)} (hf : f.IsSimpleComposite) :
    IsEmpty X ↔ IsEmpty Y := by
  induction hf with
  | homeomorph h _ => exact h.toEquiv.isEmpty_congr
  | expansion E hE ι _ hr _ =>
    refine ⟨fun hX ↦ ?_, fun hY ↦ ⟨fun x ↦ hY.false (ι x)⟩⟩
    obtain ⟨y, hy⟩ := nonempty_of_isElementaryCollapse hE
    rw [← hr] at hy
    obtain ⟨x, -⟩ := hy
    exact (hX.false x).elim
  | collapse E hE ι _ hr _ r _ =>
    exact ⟨fun hX ↦ ⟨fun y ↦ hX.false (ι y)⟩, fun hY ↦ ⟨fun x ↦ hY.false (r x)⟩⟩
  | comp f g _ _ ihf ihg => exact ihf.trans ihg

/-- The map `∅ → pt` is not a simple-homotopy equivalence.
Catalogue: ht-def-simple-homotopy-equivalence. -/
theorem not_isSimpleHomotopyEquiv_empty_unit (f : C(Empty, Unit)) :
    ¬ f.IsSimpleHomotopyEquiv := by
  rintro ⟨g, hg, -⟩
  exact ((isEmpty_iff_of_isSimpleComposite hg).1 inferInstance).false ()

/-- The two-sheeted trivial cover `Bool → pt` of the point, over a subcomplex `L` of the point. -/
def boolCover (L : Subcomplex (univ : Set Unit)) : CoveringCWPair.{0, 0} Unit L where
  total := Bool
  proj := ⟨fun _ ↦ (), continuous_const⟩
  isCoveringMap := IsCoveringMap.of_discreteTopology _

/-- Over `L = pt`, the pair of the cover `Bool → pt` is `(Bool, Bool)`.
Catalogue: ht-def-infinite-cw-pair-as-a-cover-of-a-finite-cw-pair. -/
theorem boolCover_sub_top : (boolCover (skeletonLT (univ : Set Unit) ⊤)).sub = univ := by
  rw [CoveringCWPair.sub, coe_skeletonLT_top, preimage_univ]

/-- Over `L = ∅`, the pair of the cover `Bool → pt` is `(Bool, ∅)`.
Catalogue: ht-def-infinite-cw-pair-as-a-cover-of-a-finite-cw-pair. -/
theorem boolCover_sub_bot : (boolCover (skeletonLT (univ : Set Unit) 0)).sub = ∅ := by
  rw [CoveringCWPair.sub, CWComplex.skeletonLT_zero_eq_empty, preimage_empty]

/-- The empty cover of a finite CW pair, allowed by `IsCoveringMap`. -/
def emptyCover {K : Type u} [TopologicalSpace K] [FiniteCWSpace K]
    (L : Subcomplex (univ : Set K)) : CoveringCWPair.{u, 0} K L where
  total := Empty
  proj := ⟨Empty.elim, continuous_of_discreteTopology⟩
  isCoveringMap := IsCoveringMap.of_isEmpty _

/-- The degenerate case: the empty cover gives the pair `(∅, ∅)`.
Catalogue: ht-def-infinite-cw-pair-as-a-cover-of-a-finite-cw-pair. -/
theorem emptyCover_sub {K : Type u} [TopologicalSpace K] [FiniteCWSpace K]
    (L : Subcomplex (univ : Set K)) : (emptyCover L).sub = ∅ :=
  Set.ext fun x ↦ Empty.elim x

namespace CirclePrep

/-- `arg (exp (θ i)) = θ` for `θ ∈ (-π, π)`. -/
theorem arg_exp_mul_I_of_mem {θ : ℝ} (h₁ : -π < θ) (h₂ : θ < π) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h₁, by linarith⟩

/-- On the unit circle, `exp (arg y · i) = y`. -/
theorem exp_arg_mul_I_circle (y : Circle) :
    Complex.exp (Complex.arg (y : ℂ) * Complex.I) = y := by
  simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (y : ℂ)

/-- For `y ≠ 1` on the circle, `arg (-y) ≠ π`: `-y` avoids the branch cut of `arg`. -/
theorem arg_neg_ne_pi {y : Circle} (hy : y ≠ 1) : Complex.arg (-(y : ℂ)) ≠ π := fun h ↦ hy <| by
  have := exp_arg_mul_I_circle (-y)
  rw [Circle.coe_neg, h, Complex.exp_pi_mul_I] at this
  exact Circle.ext (by simpa using this.symm)

/-- The characteristic map of the 1-cell of `S¹ = e⁰ ∪ e¹`: `x ↦ -exp (π x₀ i)`. -/
def circleCellMap : PartialEquiv (Fin 1 → ℝ) Circle where
  toFun x := -Circle.exp (π * x 0)
  invFun y := fun _ ↦ Complex.arg (-(y : ℂ)) / π
  source := ball 0 1
  target := {y | y ≠ 1}
  map_source' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    intro h
    have h' : ((-Circle.exp (π * x 0) : Circle) : ℂ) = 1 := by rw [h]; rfl
    rw [Circle.coe_neg, Circle.coe_exp, neg_eq_iff_eq_neg] at h'
    have := congrArg Complex.arg h'
    rw [arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
      Complex.arg_neg_one] at this
    nlinarith [pi_pos]
  map_target' y hy := by
    rw [mem_ball_fin_one, abs_div, abs_of_pos pi_pos, div_lt_one pi_pos, abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (arg_neg_ne_pi hy)⟩
  left_inv' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    funext i
    rw [Fin.fin_one_eq_zero i, Circle.coe_neg, neg_neg, Circle.coe_exp,
      arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
    field_simp [pi_ne_zero]
  right_inv' y hy := by
    apply Circle.ext
    rw [Circle.coe_neg, Circle.coe_exp, mul_div_cancel₀ _ pi_ne_zero, neg_eq_iff_eq_neg]
    simpa using exp_arg_mul_I_circle (-y)

/-- The cells of `S¹ = e⁰ ∪ e¹`: one in dimension `0`, one in dimension `1`, none above. -/
def circleCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of `S¹ = e⁰ ∪ e¹`: the point `1`, and `circleCellMap`. -/
def circleMap : (n : ℕ) → circleCell n → PartialEquiv (Fin n → ℝ) Circle
  | 0, _ => PartialEquiv.single ![] 1
  | 1, _ => circleCellMap
  | _ + 2, i => PEmpty.elim i

/-- The endpoints `±1` of `D¹` go to the 0-cell `1`. -/
theorem circleCellMap_of_abs_eq_one {x : Fin 1 → ℝ} (hx : |x 0| = 1) : circleCellMap x = 1 := by
  apply Circle.ext
  show -Complex.exp (↑(π * x 0) * Complex.I) = 1
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h | h <;> rw [h]
  · push_cast
    rw [mul_one, Complex.exp_pi_mul_I, neg_neg]
  · rw [show (↑(π * -1) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The cells of `S¹` vanish from dimension `2` on. -/
theorem circleCell_eventually_isEmpty : ∀ᶠ n in Filter.atTop, IsEmpty (circleCell n) :=
  Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩

/-- `S¹` has finitely many cells in each dimension. -/
theorem circleCell_finite (n : ℕ) : _root_.Finite (circleCell n) :=
  match n with
  | 0 => (inferInstance : _root_.Finite Unit)
  | 1 => (inferInstance : _root_.Finite Unit)
  | _ + 2 => (inferInstance : _root_.Finite PEmpty.{1})

/-- The CW structure `S¹ = e⁰ ∪ e¹` on the unit circle, built with `CWComplex.mkFinite`. -/
@[instance_reducible]
def circleCWComplex : _root_.Topology.CWComplex (univ : Set Circle) :=
  _root_.Topology.CWComplex.mkFinite univ circleCell circleMap
    (eventually_isEmpty_cell := circleCell_eventually_isEmpty)
    (finite_cell := circleCell_finite)
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [circleMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        refine Continuous.continuousOn (continuous_induced_rng.2 ?_)
        show Continuous fun x : Fin 1 → ℝ ↦ -Complex.exp (↑(π * x 0) * Complex.I)
        fun_prop
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        intro y hy
        have hy : y ≠ 1 := hy
        refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun _ ↦ ?_)
        show ContinuousAt (fun y : Circle ↦ Complex.arg (-(y : ℂ)) / π) y
        refine ContinuousAt.div_const ?_ _
        refine (Complex.continuousAt_arg ?_).comp continuous_subtype_val.neg.continuousAt
        rw [Complex.mem_slitPlane_iff_arg]
        exact ⟨arg_neg_ne_pi hy, neg_ne_zero.2 (Circle.coe_ne_zero y)⟩
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hba
      · exact PEmpty.elim j
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hab.symm
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have h1 := abs_eq_one_of_mem_sphere hx
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show circleCell 0 from ()), ![], mem_zero_closedBall, ?_⟩
        exact (circleCellMap_of_abs_eq_one h1).symm
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine eq_univ_of_forall fun y ↦ ?_
      simp only [mem_iUnion, mem_image]
      by_cases hy : y = 1
      · exact ⟨0, (show circleCell 0 from ()), ![], mem_zero_closedBall, hy.symm⟩
      · exact ⟨1, (show circleCell 1 from ()), circleCellMap.symm y,
          ball_subset_closedBall (circleCellMap.map_target hy), circleCellMap.right_inv hy⟩)

/-- The circle `S¹ = e⁰ ∪ e¹` is a finite CW complex: one `0`-cell `1` and one `1`-cell attached
along the constant map `S⁰ → {1}`. -/
@[instance_reducible]
def circleFiniteCWSpace : FiniteCWSpace Circle :=
  let := circleCWComplex
  have : RelCWComplex.FiniteDimensional (univ : Set Circle) := ⟨circleCell_eventually_isEmpty⟩
  have : RelCWComplex.FiniteType (univ : Set Circle) := ⟨circleCell_finite⟩
  have := RelCWComplex.finite_of_finiteDimensional_finiteType (univ : Set Circle)
  { toT2Space := inferInstance, toCWComplex := circleCWComplex }

attribute [local instance] circleFiniteCWSpace

/-- The `0`-skeleton `{1}` of `S¹ = e⁰ ∪ e¹`, a subcomplex. -/
abbrev circleBase : Subcomplex (univ : Set Circle) :=
  skeletonLT (univ : Set Circle) 1

end CirclePrep

section CircleCover

attribute [local instance] CirclePrep.circleFiniteCWSpace

/-- The infinite CW pair `(ℝ, 2πℤ)`: the universal cover `exp : ℝ → S¹`, `t ↦ exp (t i)`, of the
finite CW pair `(S¹, {1})`, `{1}` the `0`-skeleton of `S¹ = e⁰ ∪ e¹`; `ℝ` carries the lifted
structure (`0`-cells `2πℤ`, `1`-cells the intervals between them) and `L̃ = exp⁻¹{1} = 2πℤ` is
nonempty and proper.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §11.1.
See more: Friedl, Algebraic Topology I–VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-def-infinite-cw-pair-as-a-cover-of-a-finite-cw-pair. -/
def circleCover_prepWitness : CoveringCWPair.{0, 0} Circle CirclePrep.circleBase where
  total := ℝ
  proj := Circle.exp
  isCoveringMap := Circle.isCoveringMap_exp

/-- `L̃` is nonempty for the cover `ℝ → S¹`: `0 ∈ exp⁻¹{1}`.
Catalogue: ht-def-infinite-cw-pair-as-a-cover-of-a-finite-cw-pair. -/
theorem zero_mem_circleCover_sub : (0 : ℝ) ∈ circleCover_prepWitness.sub := by
  change Circle.exp 0 ∈ (CirclePrep.circleBase : Set Circle)
  rw [Circle.exp_zero]
  apply closedCell_subset_skeletonLT 0 (show CirclePrep.circleCell 0 from ())
  rw [closedCell_zero_eq_singleton]
  rfl

/-- `L̃` is a proper subset of `K̃ = ℝ`: `π ∉ exp⁻¹{1}`, since `exp (π i) = -1` is in the open
`1`-cell.
Catalogue: ht-def-infinite-cw-pair-as-a-cover-of-a-finite-cw-pair. -/
theorem pi_not_mem_circleCover_sub : π ∉ circleCover_prepWitness.sub := by
  intro h
  have hcell : Circle.exp π ∈
      openCell (C := (univ : Set Circle)) 1 (show CirclePrep.circleCell 1 from ()) := by
    refine ⟨fun _ ↦ 0, mem_ball_self zero_lt_one, Circle.ext ?_⟩
    show -Complex.exp (↑(π * 0) * Complex.I) = Complex.exp (↑π * Complex.I)
    rw [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.exp_pi_mul_I]
  exact Set.disjoint_left.1 (disjoint_skeletonLT_openCell (le_refl _)) h hcell

end CircleCover

/-- Agreement with Davis–Kirk's finite CW pair `(K, L)`: for a CW complex `K` (`CWSpace K`), a
subset `A ⊆ K` carries a subcomplex (`Subcomplex (univ : Set K)`) iff it is closed and a union of
cells of `K`; and `K` is finite (`RelCWComplex.Finite`) iff it has finitely many cells.
Catalogue: ht-def-cw-pair. -/
theorem cwSpace_subcomplex_agreement {K : Type*} [TopologicalSpace K] [CWSpace K] (A : Set K) :
    ((∃ L : Subcomplex (univ : Set K), (L : Set K) = A) ↔
      IsClosed A ∧ ∃ I : Π n, Set (cell (univ : Set K) n),
        A = ⋃ (n : ℕ) (j : I n), openCell (C := (univ : Set K)) n j.1) ∧
    (RelCWComplex.Finite (univ : Set K) ↔ _root_.Finite (Σ n, cell (univ : Set K) n)) := by
  refine ⟨⟨?_, ?_⟩, RelCWComplex.finite_iff_finite_cells⟩
  · rintro ⟨L, rfl⟩
    exact ⟨L.closed, L.I, CWComplex.Subcomplex.union.symm⟩
  · rintro ⟨hA, I, rfl⟩
    exact ⟨⟨_, I, hA, empty_union _⟩, rfl⟩

end Topology.SimpleHomotopySanity
