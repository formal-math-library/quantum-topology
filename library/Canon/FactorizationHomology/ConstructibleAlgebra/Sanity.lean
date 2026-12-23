/-
Tests of constructible factorization algebras.
-/
import Canon.FactorizationHomology.ConstructibleAlgebra
import Canon.Lemmas.FactorizationHomology.SuperadditiveValues
import Canon.Topology.Stratified.Filtered.Sanity

/-!
# Tests of constructible factorization algebras

For values in an ordered commutative monoid, a constructible factorization algebra is a function
on opens that adds up over disjoint opens, is determined on Weiss covers, and is constant along
strata on basic neighbourhoods.  The strata met by an open of the line stratified at the origin,
the algebra concentrated at the origin and the number of points of a discrete space are
examples.  A constant algebra, the infinite subsets of a discrete space and the open itself on
the line are not: the first fails on the empty family, the second on a Weiss cover and the third
along the stratum.  A filtration that is not closed admits none, not even the unit.
-/

namespace FactorizationHomology

open CategoryTheory SSet TopologicalSpace Topology InfinityCat

universe u

/-- With values in an ordered commutative monoid the conditions are those of a function on
opens: additivity on disjoint opens, least upper bounds on Weiss covers and constancy on basic
neighbourhoods along each stratum. -/
theorem isConstructibleFactorizationAlgebra_sum_iff {X : Type u} [TopologicalSpace X] {m : ℕ}
    {s : X → ℕ} {L : Type u} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L]
    {v : Opens X → L} (hv : IsSuperadditive v) :
    IsConstructibleFactorizationAlgebra m s (sumCategory L) (sumAlgebra hv) ↔
      IsFilteredStratification m X s ∧
      (∀ (k : ℕ) (U : Fin k → Opens X),
        (Pairwise fun a a' => Disjoint (U a : Set X) (U a')) → v (⨆ a, U a) ≤ ∑ a, v (U a)) ∧
      (∀ (U : Opens X) (S : Set (Opens X)), (∀ W ∈ S, W ≤ U) →
        (∀ t : Finset X, (t : Set X) ⊆ U → ∃ W ∈ S, (t : Set X) ⊆ W) →
        ∀ y, (∀ W, (∃ W' ∈ S, W ≤ W') → v W ≤ y) → v U ≤ y) ∧
      ∀ (x y : X) (U W : Opens X), U ≤ W → s x = s y →
        IsStratifiedBasicNbhd m s U x → IsStratifiedBasicNbhd m s W y → v W ≤ v U := by
  constructor
  · rintro ⟨hX, -, hu, hw, hc⟩
    refine ⟨hX, fun k U hU => ?_, fun U S hS hS' y hy => ?_, fun x y U W hUW h hU hW => ?_⟩
    · exact (isCoCartesianEdge_sumAlgebra_iff hv ⟨k, U⟩ hU).1 (hu ⟨k, U⟩ hU)
    · exact (exists_colimitCocone_sumAlgebra_iff hv hS).1 (hw U S hS hS') y
        fun W => hy _ W.exists_le
    · exact (isInvertibleEdge_sumAlgebra_iff hv hUW).1 (hc x y U W hUW h hU hW)
  · rintro ⟨hX, hu, hw, hc⟩
    exact ⟨hX, isOperadMap_sumAlgebra hv,
      fun U hU => (isCoCartesianEdge_sumAlgebra_iff hv U hU).2 (hu _ _ hU),
      fun U S hS hS' => (exists_colimitCocone_sumAlgebra_iff hv hS).2
        fun y hy => hw U S hS hS' y fun W hW => hy ⟨W, hW⟩,
      fun x y U W hUW h hU hW => (isInvertibleEdge_sumAlgebra_iff hv hUW).2
        (hc x y U W hUW h hU hW)⟩

/-! ### Values at points -/

/-- The algebra concentrated at a point adds up over disjoint opens. -/
theorem pointIndicator_iSup_le {X : Type} [TopologicalSpace X] (x : X) {k : ℕ}
    (U : Fin k → Opens X) : pointIndicator x (⨆ a, U a) ≤ ∑ a, pointIndicator x (U a) := by
  by_cases h : x ∈ ⨆ a, U a
  · obtain ⟨a, ha⟩ := Opens.mem_iSup.1 h
    refine le_trans (le_of_eq ?_)
      (Finset.single_le_sum (fun b _ => zero_le) (Finset.mem_univ a))
    rw [pointIndicator, pointIndicator, if_pos h, if_pos ha]
  · exact le_of_eq_of_le (if_neg h) zero_le

/-- On the line stratified at the origin, the algebra concentrated at the origin is a
constructible factorization algebra. -/
theorem isConstructibleFactorizationAlgebra_origin :
    IsConstructibleFactorizationAlgebra 2 originStrata (sumCategory ℕ∞)
      (sumAlgebra (isSuperadditive_pointIndicator (0 : ℝ))) := by
  refine (isConstructibleFactorizationAlgebra_sum_iff _).2 ⟨isFilteredStratification_origin,
    fun k U _ => pointIndicator_iSup_le 0 U, fun U S _ hS y hy => ?_, fun x y U W _ h hU hW => ?_⟩
  · by_cases h0 : (0 : ℝ) ∈ U
    · obtain ⟨W, hW, hW0⟩ := hS {0} (by simpa using h0)
      have hmem : (0 : ℝ) ∈ W := hW0 (Finset.mem_coe.2 (Finset.mem_singleton_self 0))
      have := hy W ⟨W, hW, le_rfl⟩
      rw [pointIndicator, if_pos hmem] at this
      rwa [pointIndicator, if_pos h0]
    · exact le_of_eq_of_le (if_neg h0) zero_le
  · by_cases hy : y = 0
    · subst hy
      have hx : x = 0 := by
        by_contra hx
        simp [originStrata, hx] at h
      subst hx
      rw [pointIndicator, pointIndicator, if_pos hU.choose]
      split_ifs <;> simp
    · refine le_of_eq_of_le (if_neg fun h0 => ?_) zero_le
      have := eq_of_isStratifiedBasicNbhd hW (by simp [originStrata, hy]) ⟨0, h0⟩
      simp [originStrata, hy] at this

/-! ### The strata met by an open -/

/-- A stratum met by a union is met by a member. -/
theorem strataMet_iSup_le {X : Type} [TopologicalSpace X] {α : Type} (s : X → α) {k : ℕ}
    (U : Fin k → Opens X) : strataMet s (⨆ a, U a) ≤ ∑ a, strataMet s (U a) := by
  rintro p ⟨x, hx, rfl⟩
  obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hx
  exact Finset.single_le_sum (f := fun b => strataMet s (U b))
    (fun b _ => Set.empty_subset _) (Finset.mem_univ a) ⟨x, ha, rfl⟩

/-- The strata met by an open are determined on every Weiss cover. -/
theorem strataMet_le_of_weissCover {X : Type} [TopologicalSpace X] {α : Type} (s : X → α)
    {U : Opens X} {S : Set (Opens X)}
    (hS : ∀ t : Finset X, (t : Set X) ⊆ U → ∃ W ∈ S, (t : Set X) ⊆ W)
    {y : SetSemiring α} (hy : ∀ W, (∃ W' ∈ S, W ≤ W') → strataMet s W ≤ y) :
    strataMet s U ≤ y := by
  rintro p ⟨x, hx, rfl⟩
  obtain ⟨W, hW, hWx⟩ := hS {x} (by simpa using hx)
  exact hy W ⟨W, hW, le_rfl⟩ ⟨x, hWx (by simp), rfl⟩

/-- A basic neighbourhood of the origin in the line contains another point. -/
theorem exists_ne_of_isStratifiedBasicNbhd {U : Opens ℝ}
    (hU : IsStratifiedBasicNbhd 2 originStrata U 0) : ∃ z ∈ U, z ≠ 0 := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 U.isOpen 0 hU.choose
  exact ⟨r / 2, hrU (by simp [abs_of_pos hr, hr]), (half_pos hr).ne'⟩

/-- The strata met on the line stratified at the origin form a constructible factorization
algebra. -/
theorem isConstructibleFactorizationAlgebra_strataMet :
    IsConstructibleFactorizationAlgebra 2 originStrata (sumCategory (SetSemiring ℕ))
      (sumAlgebra (isSuperadditive_strataMet originStrata)) := by
  refine (isConstructibleFactorizationAlgebra_sum_iff _).2 ⟨isFilteredStratification_origin,
    fun k U _ => strataMet_iSup_le _ U, fun U S _ hS y hy => strataMet_le_of_weissCover _ hS hy,
    fun x y U W _ h hU hW => ?_⟩
  rintro p ⟨z, hz, rfl⟩
  by_cases hy : y = 0
  · subst hy
    have hx : x = 0 := by
      by_contra hx
      simp [originStrata, hx] at h
    subst hx
    by_cases hz0 : z = 0
    · exact ⟨0, hU.choose, by rw [hz0]⟩
    · obtain ⟨w, hw, hw0⟩ := exists_ne_of_isStratifiedBasicNbhd hU
      exact ⟨w, hw, by simp [originStrata, hw0, hz0]⟩
  · have := eq_of_isStratifiedBasicNbhd hW (by simp [originStrata, hy]) ⟨z, hz⟩
    exact ⟨x, hU.choose, h.trans this.symm⟩

/-- The open itself is no constructible factorization algebra on the line: it changes along the
stratum. -/
theorem not_isConstructibleFactorizationAlgebra_openItself :
    ¬ IsConstructibleFactorizationAlgebra 2 (fun _ : ℝ => 1) (sumCategory (SetSemiring ℝ))
      (sumAlgebra (isSuperadditive_strataMet fun x : ℝ => x)) := by
  intro h
  obtain ⟨-, -, -, hc⟩ := (isConstructibleFactorizationAlgebra_sum_iff _).1 h
  have hP : IsFilteredStratification (2 - (1 + 1)) PEmpty.{1} PEmpty.elim :=
    isFilteredStratification_isEmpty _ _
  have h12 := hc 0 0 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    (Metric.ball_subset_ball one_le_two) rfl
    (isBasicNbhd_interval one_pos hP rfl fun _ _ => rfl)
    (isBasicNbhd_interval two_pos hP rfl fun _ _ => rfl)
  obtain ⟨w, hw, rfl⟩ := h12 ⟨(1 : ℝ), by simp, rfl⟩
  simp at hw

/-- On the line with the origin above the rest the filtration is not closed, so even the unit is
no constructible factorization algebra there. -/
theorem not_isConstructibleFactorizationAlgebra_originAbove :
    ¬ IsConstructibleFactorizationAlgebra 2 (fun x => 1 - originStrata x) (sumCategory ℕ∞)
      (sumAlgebra (isSuperadditive_zero (X := ℝ))) := fun h =>
  not_isFilteredStratification_origin_above 2 h.1

/-! ### Discrete spaces -/

/-- The basic neighbourhoods of a point of dimension `0` in a space of dimension `0` are
points. -/
theorem eq_singleton_of_isStratifiedBasicNbhd {X : Type u} [TopologicalSpace X] {U : Opens X}
    {x : X} (hU : IsStratifiedBasicNbhd 1 (fun _ => 0) U x) : (U : Set X) = {x} := by
  obtain ⟨hx, L, _, _, sL, e, hL, -, -⟩ := hU
  rw [IsFilteredStratification] at hL
  have : IsEmpty L := ⟨fun l => by have := hL.2.2.1 l; omega⟩
  have : Subsingleton U := e.injective.subsingleton (β := EuclideanSpace ℝ (Fin 0) × OpenCone L)
  exact Set.eq_singleton_iff_unique_mem.2
    ⟨hx, fun y hy => congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : U) ⟨x, hx⟩)⟩

/-- On two points the number of points is a constructible factorization algebra, though it is
not determined on the cover by the two points. -/
theorem isConstructibleFactorizationAlgebra_pointCount :
    IsConstructibleFactorizationAlgebra 1 (fun _ : Fin 2 => 0) (sumCategory ℕ∞)
      (sumAlgebra isSuperadditive_pointCount) := by
  refine (isConstructibleFactorizationAlgebra_sum_iff _).2 ⟨isFilteredStratification_discrete,
    fun k U hU => ?_, fun U S _ hS y hy => ?_, fun x y U W hUW _ hU hW => ?_⟩
  · simp only [pointCount]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x _ => pointIndicator_iSup_le x U
  · classical
    obtain ⟨W, hW, hWU⟩ := hS {x | x ∈ U} (by intro x hx; simpa using hx)
    refine le_trans ?_ (hy W ⟨W, hW, le_rfl⟩)
    exact isSuperadditive_pointCount.mono fun x hx => hWU (by simpa using hx)
  · obtain rfl : W = U := by
      refine le_antisymm (fun z hz => ?_) hUW
      rw [← SetLike.mem_coe, eq_singleton_of_isStratifiedBasicNbhd hW] at hz
      have hx : x ∈ (W : Set (Fin 2)) := hUW hU.choose
      rw [eq_singleton_of_isStratifiedBasicNbhd hW] at hx
      rw [hz, ← hx]
      exact hU.choose
    exact le_rfl

/-- The constant algebra `⊤` is no constructible factorization algebra: it does not take the
empty family to the unit. -/
theorem not_isConstructibleFactorizationAlgebra_top :
    ¬ IsConstructibleFactorizationAlgebra 1 (fun _ : Fin 2 => 0) (sumCategory ℕ∞)
      (sumAlgebra isSuperadditive_top) := by
  intro h
  obtain ⟨-, hu, -, -⟩ := (isConstructibleFactorizationAlgebra_sum_iff _).1 h
  simpa using hu 0 (fun a => a.elim0) fun a => a.elim0

/-- The value on infinite opens is no constructible factorization algebra: the finite opens are
a Weiss cover on which it vanishes. -/
theorem not_isConstructibleFactorizationAlgebra_infiniteValue :
    ¬ IsConstructibleFactorizationAlgebra 1 (fun _ : ℕ => 0) (sumCategory ℕ∞)
      (sumAlgebra isSuperadditive_infiniteValue) := by
  intro h
  obtain ⟨-, -, hw, -⟩ := (isConstructibleFactorizationAlgebra_sum_iff _).1 h
  have := hw ⊤ {W | (W : Set ℕ).Finite} (fun _ _ => le_top)
    (fun t _ => ⟨⟨t, isOpen_discrete _⟩, t.finite_toSet, subset_rfl⟩) 0 ?_
  · simp [infiniteValue, Set.infinite_univ] at this
  · rintro W ⟨W', hW', hle⟩
    exact le_of_eq (if_neg fun h' => h' (hW'.subset hle))

end FactorizationHomology
