/-
Tests for factorization algebras that are locally constant along a stratification.
-/
import Canon.AlgebraicTopology.FactorizationHomology.StratifiedConstant
import Canon.Lemmas.FactorizationHomology.DefectPrecosheaf
import Canon.Lemmas.FactorizationHomology.IntervalSqueeze
import Canon.Lemmas.FactorizationHomology.LineChain
import Canon.Models.IntervalDisk
import Mathlib.Data.ZMod.Basic

/-!
# Tests for locally constant factorization algebras on stratified spaces

* Chains: finite sets of points in the line; a segment is no `0`-dimensional member, and the line
  is no `0`-dimensional space.
* Good neighbourhoods: intervals around a point of the chain, intervals avoiding the points; an
  interval through a point and two intervals on either side of it are not good for the line.
* Isotopy equivalences: intervals with the same point; losing a point or merging two components
  gives no isotopy equivalence, and no isotopy carries an interval across a marked point.
* Algebras: defects at the points of the chain give algebras that are not locally constant in the
  plain sense; scaling is inverted by every algebra; the empty set goes to the unit; with no
  points the notion gives locally constant factorization algebras on the line.
-/

noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Topology
open LineChain (interval)

namespace StratifiedConstantChecks

/-- The line with the finite set `A` of marked points. -/
def pointed (A : Set ℝ) (hA : A.Finite) : SubmanifoldStratification ℝ 1 where
  stratum := LineChain.members A
  mono := LineChain.mono A
  stratum_last := rfl
  isClosed := LineChain.isClosed hA
  hasFlatChartAt := LineChain.hasFlatChartAt hA

/-- The line marked at the origin. -/
abbrev markedLine : SubmanifoldStratification ℝ 1 := pointed {0} (Set.finite_singleton 0)

/-- The line marked at `0` and `5`. -/
abbrev twiceMarkedLine : SubmanifoldStratification ℝ 1 :=
  pointed {0, 5} ((Set.finite_singleton 5).insert 0)

theorem below_zero (P : SubmanifoldStratification ℝ 1) : P.below 0 = ∅ := by
  simp [SubmanifoldStratification.below]

theorem mem_stratum_one (P : SubmanifoldStratification ℝ 1) (x : ℝ) : x ∈ P.stratum 1 :=
  P.stratum_last.ge trivial

theorem below_one (P : SubmanifoldStratification ℝ 1) : P.below 1 = P.stratum 0 := by
  ext x
  simp only [SubmanifoldStratification.below, Set.mem_iUnion, Set.mem_Iio, exists_prop]
  exact ⟨fun ⟨k, hk, hx⟩ => by rwa [show k = 0 from (Fin.lt_one_iff k).1 hk] at hx, fun hx => ⟨0, by decide, hx⟩⟩

/-- A segment cannot be the `0`-dimensional member of a chain on the line. -/
theorem segment_is_no_point_member :
    ¬ ∃ P : SubmanifoldStratification ℝ 1, P.stratum 0 = Set.Icc 0 1 := by
  rintro ⟨P, hP⟩
  obtain ⟨Φ, hs, hΦ⟩ := P.hasFlatChartAt 0 (1 / 2) (by rw [hP]; constructor <;> norm_num)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 Φ.open_source _ hs
  have hzero : ∀ x ∈ Φ.source ∩ Set.Icc 0 1, Φ x = 0 := by
    intro x hx
    rw [← hP] at hx
    have h : Φ x ∈ Φ.target ∩ TopManifold.coordPlane 1 0 := hΦ ▸ Set.mem_image_of_mem Φ hx
    ext i
    exact h.2 i (Nat.zero_le _)
  let δ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 4 := min_le_right _ _
  have hmem : 1 / 2 + δ ∈ Φ.source :=
    hb (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; linarith)
  have := Φ.injOn hs hmem ((hzero _ ⟨hs, by constructor <;> norm_num⟩).trans
    (hzero _ ⟨hmem, by constructor <;> linarith⟩).symm)
  linarith

/-- A point is a `0`-dimensional member of a chain on the line. -/
theorem exists_point_member : ∃ P : SubmanifoldStratification ℝ 1, P.stratum 0 = {0} :=
  ⟨markedLine, rfl⟩

/-- A point cannot be the `1`-dimensional member of a chain on the plane: a chart at it would
carry it onto an open piece of the axis. -/
theorem point_is_no_curve_member :
    ¬ ∃ P : SubmanifoldStratification (EuclideanSpace ℝ (Fin 2)) 2, P.stratum 1 = {0} := by
  rintro ⟨P, hP⟩
  obtain ⟨Φ, hs, hΦ⟩ := P.hasFlatChartAt 1 0 (by rw [hP]; rfl)
  rw [hP] at hΦ
  have h0 : Φ 0 ∈ Φ.target ∩ TopManifold.coordPlane 2 1 := hΦ ▸ ⟨0, ⟨hs, rfl⟩, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 Φ.open_target _ h0.1
  let y := Φ 0 + EuclideanSpace.single 0 (ε / 2)
  have hy : y ∈ Φ.target ∩ TopManifold.coordPlane 2 1 := by
    refine ⟨hb ?_, fun i hi => ?_⟩
    · simp [y, abs_of_pos hε, hε]
    · have hne : i ≠ 0 := fun h => by subst h; exact absurd hi (by norm_num)
      simp [y, hne, h0.2 i hi]
  obtain ⟨x, ⟨-, rfl⟩, hxy⟩ := hΦ.symm ▸ hy
  have : EuclideanSpace.single (0 : Fin 2) (ε / 2) = 0 := by simpa [y] using hxy
  simp [hε.ne'] at this

/-- The line is not stratified with all of it in dimension `0`. -/
theorem line_not_zero_dimensional : IsEmpty (SubmanifoldStratification ℝ 0) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨Φ, hs, -⟩ := P.hasFlatChartAt (Fin.last 0) 0 (by rw [P.stratum_last]; trivial)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 Φ.open_source _ hs
  have hmem : ε / 2 ∈ Φ.source :=
    hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  have := Φ.injOn hs hmem (Subsingleton.elim _ _)
  linarith

variable {P : SubmanifoldStratification ℝ 1}

/-- An open set through a marked point is good for that point. -/
theorem good_zero {U : Opens ℝ} {a : ℝ} (ha : a ∈ P.stratum 0) (haU : a ∈ U) :
    P.IsGoodNeighborhood 0 U := by
  refine ⟨⟨a, haU, ha⟩, a, ?_⟩
  rw [below_zero, Set.compl_empty, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.subset_univ _

/-- An open interval without marked points is good for the line. -/
theorem good_one {U : Opens ℝ} (hU : (U : Set ℝ).OrdConnected) {a : ℝ} (haU : a ∈ U)
    (hd : ∀ x ∈ U, x ∉ P.stratum 0) : P.IsGoodNeighborhood 1 U := by
  refine ⟨⟨a, haU, mem_stratum_one P a⟩, a, ?_⟩
  rw [below_one]
  exact (hU.isPreconnected).subset_connectedComponentIn haU fun x hx => hd x hx

/-- `(-1, 1)` is a good neighbourhood of the origin in a line marked at the origin. -/
theorem good_around_origin (P : SubmanifoldStratification ℝ 1) (hP : P.stratum 0 = {0}) :
    P.IsGoodNeighborhood 0 (interval (-1) 1) :=
  good_zero (a := 0) (hP ▸ rfl) ⟨by norm_num, by norm_num⟩

/-- `(1, 2)` is a good neighbourhood of the line, and not of the origin. -/
theorem good_beside_origin :
    markedLine.IsGoodNeighborhood 1 (interval 1 2) ∧
      ¬ markedLine.IsGoodNeighborhood 0 (interval 1 2) := by
  refine ⟨good_one Set.ordConnected_Ioo (a := 3 / 2) ⟨by norm_num, by norm_num⟩
    fun x hx h => ?_, fun ⟨⟨x, hx, h⟩, _⟩ => ?_⟩
  all_goals
    have h0 : x = 0 := h
    have h1 : 1 < x := hx.1
    linarith

/-- An interval through the origin is not good for the line: it meets the member before. -/
theorem not_good_through_origin : ¬ markedLine.IsGoodNeighborhood 1 (interval (-1) 1) := by
  rintro ⟨-, x, hx⟩
  rw [below_one] at hx
  exact connectedComponentIn_subset _ _ (hx (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by
    constructor <;> norm_num)) rfl

/-- Two intervals on either side of the origin are not good: they lie in two components. -/
theorem not_good_two_sides (P : SubmanifoldStratification ℝ 1) (hP : P.stratum 0 = {0}) :
    ¬ P.IsGoodNeighborhood 1 (interval (-2) (-1) ⊔ interval 1 2) := by
  rintro ⟨-, x, hx⟩
  rw [below_one, hP] at hx
  have h1 : (-3 / 2 : ℝ) ∈ connectedComponentIn ({0} : Set ℝ)ᶜ x :=
    hx (Or.inl ⟨by norm_num, by norm_num⟩)
  have h2 : (3 / 2 : ℝ) ∈ connectedComponentIn ({0} : Set ℝ)ᶜ x :=
    hx (Or.inr ⟨by norm_num, by norm_num⟩)
  exact connectedComponentIn_subset _ _
    ((isPreconnected_connectedComponentIn.ordConnected).out h1 h2
      (show (0 : ℝ) ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) by constructor <;> norm_num)) rfl

/-- Intervals with the same marked point, or with none, form an isotopy equivalence. -/
theorem isotopyEquivalence_of_interval {U V : Opens ℝ} (h : U ≤ V)
    (hU : (U : Set ℝ).OrdConnected) (hV : (V : Set ℝ).OrdConnected) {c : ℝ} (hc : c ∈ U)
    (hcA : ∀ x ∈ P.stratum 0, x ∈ V → x = c) : P.IsIsotopyEquivalence h := by
  obtain ⟨j, hj, hl, hr⟩ := IntervalSqueeze.exists_squeeze h hU hV hc
  have up : ∀ {U' V' : Opens ℝ}, U' ≤ V → V' ≤ V → c ∈ U' → ∀ f : C(U', V'),
      IntervalSqueeze.FixesPoint c f → P.IsStratifiedEmbedding f := by
    intro U' V' hU' hV' hcU' f hf
    refine ⟨hf.1, Fin.forall_fin_two.2 ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩,
      fun x => iff_of_true (mem_stratum_one P _) (mem_stratum_one P _)⟩⟩
    · have hxc : f x = f ⟨c, hcU'⟩ :=
        Subtype.ext ((hcA _ hx (hV' (f x).2)).trans (hf.2 ⟨c, hcU'⟩ rfl).symm)
      have hx' := hcA _ hx (hV' (f x).2)
      rw [hf.1.injective hxc]
      exact hx' ▸ hx
    · have hxc := hcA x hx (hU' x.2)
      rw [hf.2 x hxc]
      exact hxc ▸ hx
  exact ⟨j, up le_rfl h (h hc) j hj,
    hl.map fun H => ⟨H.toHomotopy, fun t => up h h hc _ (H.prop t)⟩,
    hr.map fun H => ⟨H.toHomotopy, fun t => up le_rfl le_rfl (h hc) _ (H.prop t)⟩⟩

/-- Scaling: `(-1, 1) ⊆ (-2, 2)` is an isotopy equivalence of neighbourhoods of the origin. -/
theorem isotopyEquivalence_scaling (P : SubmanifoldStratification ℝ 1) (hP : P.stratum 0 = {0})
    (h : interval (-1) 1 ≤ interval (-2) 2) : P.IsIsotopyEquivalence h :=
  isotopyEquivalence_of_interval h Set.ordConnected_Ioo Set.ordConnected_Ioo (c := 0)
    ⟨by norm_num, by norm_num⟩ fun x hx _ => hP.le hx

/-- A marked point cannot be pushed off: `(1, 2) ⊆ (-1, 2)` is no isotopy equivalence. -/
theorem not_isotopyEquivalence_losing_point (P : SubmanifoldStratification ℝ 1)
    (hP : P.stratum 0 = {0}) (h : interval 1 2 ≤ interval (-1) 2) :
    ¬ P.IsIsotopyEquivalence h := by
  rintro ⟨j, hj, -, -⟩
  have h0 : (j ⟨0, by norm_num, by norm_num⟩ : ℝ) = 0 :=
    hP.le ((hj.2 0 ⟨0, by norm_num, by norm_num⟩).2 (hP.ge rfl))
  have h1 : 1 < (j ⟨0, by norm_num, by norm_num⟩ : ℝ) := (j _).2.1
  linarith

/-- An isotopy cannot carry an unmarked interval across a marked point: `(1, 2)` is not moved to
`(-2, -1)` in the line marked at the origin, as some point of it would be pushed onto the origin. -/
theorem not_isotopic_across_point (P : SubmanifoldStratification ℝ 1) (hP : P.stratum 0 = {0})
    (f g : C(interval 1 2, interval (-3) 3)) (hf : ∀ x, (f x : ℝ) = x)
    (hg : ∀ x, (g x : ℝ) = x - 3) : ¬ f.HomotopicWith g P.IsStratifiedEmbedding := by
  rintro ⟨H⟩
  let p : interval 1 2 := ⟨3 / 2, by norm_num, by norm_num⟩
  have hc : Continuous fun t => (H (t, p) : ℝ) :=
    continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
  have h0 : (H (0, p) : ℝ) = 3 / 2 := by rw [H.apply_zero]; exact hf p
  have h1 : (H (1, p) : ℝ) = 3 / 2 - 3 := by rw [H.apply_one]; exact hg p
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hc (show (0 : ℝ) ∈ Set.Icc _ _ by
    rw [h0, h1]; constructor <;> norm_num)
  have hp : (p : ℝ) = 0 := hP.le (((H.prop t).2 0 p).1 (hP.ge ht))
  norm_num [p] at hp

/-- A continuous real function on a preconnected space that misses `a` stays on one side of it. -/
theorem not_both_sides {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {f : Y → ℝ}
    (hf : Continuous f) {a : ℝ} (ha : ∀ y, f y ≠ a) {x y : Y} (hx : f x < a) : ¬ a < f y :=
  fun hy => by
    obtain ⟨z, hz⟩ := intermediate_value_univ x y hf ⟨hx.le, hy.le⟩
    exact ha z hz

/-- Two components cannot be merged: `(1, 2) ∪ (3, 4) ⊆ (1/2, 5)` is no isotopy equivalence,
although the larger interval embeds in the smaller set. -/
theorem not_isotopyEquivalence_merging (P : SubmanifoldStratification ℝ 1)
    (h : interval 1 2 ⊔ interval 3 4 ≤ interval (1 / 2) 5) : ¬ P.IsIsotopyEquivalence h := by
  rintro ⟨j, -, ⟨H⟩, -⟩
  have : PreconnectedSpace (interval (1 / 2) 5) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have miss : ∀ y : ↥(interval 1 2 ⊔ interval 3 4), (y : ℝ) ≠ 5 / 2 := by
    rintro ⟨y, ⟨-, hy⟩ | ⟨hy, -⟩⟩ (rfl : y = 5 / 2) <;> norm_num at hy
  let p : ↥(interval 1 2 ⊔ interval 3 4) := ⟨3 / 2, Or.inl ⟨by norm_num, by norm_num⟩⟩
  let q : ↥(interval 1 2 ⊔ interval 3 4) := ⟨7 / 2, Or.inr ⟨by norm_num, by norm_num⟩⟩
  have track : ∀ x, Continuous fun t => (H (t, x) : ℝ) := fun x =>
    continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hp : ¬ 5 / 2 < (H (1, p) : ℝ) :=
    not_both_sides (track p) (fun t => miss _) (x := 0)
      (by rw [H.apply_zero]; show (3 / 2 : ℝ) < 5 / 2; norm_num)
  have hq : ¬ (H (1, q) : ℝ) < 5 / 2 := fun hlt =>
    not_both_sides (track q) (fun t => miss _) (x := 1) (y := 0) hlt
      (by rw [H.apply_zero]; show 5 / 2 < (7 / 2 : ℝ); norm_num)
  rw [H.apply_one] at hp hq
  refine not_both_sides (f := fun v => (j v : ℝ)) (continuous_subtype_val.comp j.continuous)
    (fun v => miss _) (lt_of_le_of_ne (not_lt.1 hp) (miss _))
    (lt_of_le_of_ne (not_lt.1 hq) (miss _).symm)

/-- The defects at marked points form an algebra that is locally constant along the chain. -/
def defects (P : SubmanifoldStratification ℝ 1) (hA : (P.stratum 0).Finite) (R : Type)
    [CommMonoid R] : P.LocallyConstantFactorizationAlgebra Type where
  toFunctor := DefectPrecosheaf.functor (P.stratum 0) R
  locallyConstant := fun U V h i _ _ hiso => by
    refine DefectPrecosheaf.isIso_map R h fun x hx hxV => ?_
    obtain ⟨j, hj, -, -⟩ := hiso
    have : Finite {v : V // (v : ℝ) ∈ P.stratum 0} :=
      (hA.preimage Subtype.val_injective.injOn).to_subtype
    let g : {v : V // (v : ℝ) ∈ P.stratum 0} → {v : V // (v : ℝ) ∈ P.stratum 0} :=
      fun v => ⟨⟨j v.1, h (j v.1).2⟩, (hj.2 0 v.1).2 v.2⟩
    have hg : Function.Injective g := fun v w e =>
      Subtype.ext (hj.1.injective (Subtype.ext (congrArg (fun z => (z.1 : ℝ)) e)))
    obtain ⟨v, hv⟩ := Finite.injective_iff_surjective.1 hg ⟨⟨x, hxV⟩, hx⟩
    have : (j v.1 : ℝ) = x := congrArg (fun z => (z.1 : ℝ)) hv
    exact this ▸ (j v.1).2
  mul := DefectPrecosheaf.mul (P.stratum 0) R
  isIso_mul := DefectPrecosheaf.isIso_mul _ _
  unit := DefectPrecosheaf.unit (P.stratum 0) R
  isIso_unit := DefectPrecosheaf.isIso_unit _ _
  mul_naturality := DefectPrecosheaf.mul_naturality (P.stratum 0) R
  mul_assoc := DefectPrecosheaf.mul_assoc' (P.stratum 0) R
  mul_comm := DefectPrecosheaf.mul_comm' (P.stratum 0) R
  unit_mul := DefectPrecosheaf.unit_mul (P.stratum 0) R
  glue U _ W hW := DefectPrecosheaf.nonempty_isColimit R hA U W hW

/-- A line marked at `0` and `5` has an algebra that does not invert `(-1, 1) ⊆ (-1, 6)`, although
both are good neighbourhoods of the marked points: the inclusion is no isotopy equivalence. -/
theorem exists_not_isIso_between_good (P : SubmanifoldStratification ℝ 1)
    (hP : P.stratum 0 = {0, 5}) (h : interval (-1) 1 ≤ interval (-1) 6) :
    ∃ F : P.LocallyConstantFactorizationAlgebra Type,
      P.IsGoodNeighborhood 0 (interval (-1) 1) ∧ P.IsGoodNeighborhood 0 (interval (-1) 6) ∧
        ¬ IsIso (F.toFunctor.map (homOfLE h)) :=
  ⟨defects P (hP ▸ (Set.finite_singleton 5).insert 0) (ZMod 3),
    good_zero (a := 0) (hP.ge (Or.inl rfl)) ⟨by norm_num, by norm_num⟩,
    good_zero (a := 0) (hP.ge (Or.inl rfl)) ⟨by norm_num, by norm_num⟩,
    DefectPrecosheaf.not_isIso_map (P := P.stratum 0) (ZMod 3) h (p := 5) (hP.ge (Or.inr rfl))
      ⟨by norm_num, by norm_num⟩ fun hx => absurd (hx.2 : (5 : ℝ) < 1) (by norm_num)⟩

/-- The line marked at two points has such an algebra. -/
theorem twiceMarkedLine_exists (h : interval (-1) 1 ≤ interval (-1) 6) :
    ∃ F : twiceMarkedLine.LocallyConstantFactorizationAlgebra Type,
      ¬ IsIso (F.toFunctor.map (homOfLE h)) :=
  (exists_not_isIso_between_good twiceMarkedLine rfl h).imp fun _ hF => hF.2.2

/-- Every algebra on a line marked at the origin inverts scaling around the origin. -/
theorem isIso_scaling (P : SubmanifoldStratification ℝ 1) (hP : P.stratum 0 = {0})
    (F : P.LocallyConstantFactorizationAlgebra Type)
    (h : interval (-1) 1 ≤ interval (-2) 2) : IsIso (F.toFunctor.map (homOfLE h)) :=
  F.locallyConstant h 0 (good_around_origin P hP)
    (good_zero (a := 0) (hP.ge rfl) ⟨by norm_num, by norm_num⟩) (isotopyEquivalence_scaling P hP h)

/-- The defect at the origin is not a locally constant factorization algebra on the plain line:
it does not invert the inclusion of a disk that misses the origin into the line. -/
theorem defect_not_plain (G : _root_.LocallyConstantFactorizationAlgebra ℝ Type) :
    G.toFunctor ≠ (defects markedLine (Set.finite_singleton 0) (ZMod 3)).toFunctor := by
  intro e
  have h := G.locallyConstant (le_top : IntervalDisk.shiftedInterval ≤ ⊤)
    IntervalDisk.isOpenDisk_shiftedInterval IntervalDisk.isOpenDisk_top
  rw [e] at h
  refine DefectPrecosheaf.not_isIso_map (P := {0}) (ZMod 3) le_top rfl trivial (fun hx => ?_) h
  have := (hx.2 : (0 : ℝ) < Real.pi / 2 - 2)
  linarith [Real.pi_le_four]

/-- The value at the empty set has at most one element, being the unit of `(Type, ×)`. -/
theorem subsingleton_bot {P : SubmanifoldStratification ℝ 1}
    (F : P.LocallyConstantFactorizationAlgebra Type) : Subsingleton (F.toFunctor.obj ⊥) :=
  haveI := F.isIso_unit
  haveI : Subsingleton (𝟙_ Type) := inferInstanceAs (Subsingleton PUnit)
  (asIso F.unit).toEquiv.symm.subsingleton

/-- In every symmetric monoidal category the value at the empty set is a unit object. -/
theorem nonempty_iso_unit (S : Type) [Category.{0} S] [MonoidalCategory S] [SymmetricCategory S]
    (P : SubmanifoldStratification ℝ 1) (F : P.LocallyConstantFactorizationAlgebra S) :
    Nonempty (𝟙_ S ≅ F.toFunctor.obj ⊥) :=
  haveI := F.isIso_unit
  ⟨asIso F.unit⟩

/-- The constant precosheaf with two values underlies no algebra on the marked line. -/
theorem constant_is_no_algebra :
    ¬ ∃ F : markedLine.LocallyConstantFactorizationAlgebra Type,
      F.toFunctor = (Functor.const (Opens ℝ)).obj Bool := by
  rintro ⟨F, hF⟩
  have := subsingleton_bot F
  rw [hF] at this
  exact Bool.false_ne_true (@Subsingleton.elim _ this _ _)

theorem ordConnected_of_isOpenDisk {U : Opens ℝ} (hU : U.IsOpenDisk) :
    (U : Set ℝ).OrdConnected ∧ ∃ c, c ∈ U := by
  obtain ⟨k, ⟨e⟩⟩ := hU
  refine ⟨IsPreconnected.ordConnected ?_, _, (e.symm 0).2⟩
  have := isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
  rwa [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, Subtype.range_coe] at this

/-- With no marked points an algebra is a locally constant factorization algebra on the line. -/
def toPlain.{w, v} {S : Type v} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
    (F : (pointed ∅ Set.finite_empty).LocallyConstantFactorizationAlgebra S) :
    _root_.LocallyConstantFactorizationAlgebra ℝ S where
  toFunctor := F.toFunctor
  locallyConstant {U V} h hU hV := by
    obtain ⟨hUc, c, hc⟩ := ordConnected_of_isOpenDisk hU
    obtain ⟨hVc, -⟩ := ordConnected_of_isOpenDisk hV
    exact F.locallyConstant h 1 (good_one hUc hc fun x _ => Set.notMem_empty x)
      (good_one hVc (h hc) fun x _ => Set.notMem_empty x)
      (isotopyEquivalence_of_interval h hUc hVc hc fun x hx _ => hx.elim)
  mul := F.mul
  isIso_mul := F.isIso_mul
  unit := F.unit
  isIso_unit := F.isIso_unit
  mul_naturality := F.mul_naturality
  mul_assoc := F.mul_assoc
  mul_comm := F.mul_comm
  unit_mul := F.unit_mul
  glue := F.glue

/-- The plain line is recovered: without marked points every algebra inverts the inclusion of an
open disk in a larger one. -/
theorem plain_recovered
    (F : (pointed ∅ Set.finite_empty).LocallyConstantFactorizationAlgebra Type) :
    ∃ G : _root_.LocallyConstantFactorizationAlgebra ℝ Type, G.toFunctor = F.toFunctor :=
  ⟨toPlain F, rfl⟩

end StratifiedConstantChecks

end
