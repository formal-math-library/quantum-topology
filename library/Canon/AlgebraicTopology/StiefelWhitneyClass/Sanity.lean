/-
Tests for the total Stiefel–Whitney class.
-/
import Canon.AlgebraicTopology.StiefelWhitneyClass
import Canon.Lemmas.Manifold.CircleTangentTrivial
import Canon.Lemmas.Manifold.TotalSpaceHomeomorph
import Canon.Lemmas.RelativeCohomology.BundleHomeomorph
import Canon.Lemmas.RelativeCohomology.BundlePullback
import Canon.Lemmas.RelativeCohomology.EulerClassModTwo
import Canon.Lemmas.RelativeCohomology.MoebiusBundle
import Canon.Lemmas.RelativeCohomology.SectionWithoutZeros
import Canon.Lemmas.RelativeCohomology.StiefelWhitney
import Canon.Lemmas.RelativeCohomology.ThomMap
import Canon.Lemmas.RelativeCohomology.TotalStiefelWhitney
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for `Bundle.IsTotalStiefelWhitneyClass`

* At most one series is the total Stiefel–Whitney class of a bundle.  A series is the total
  class exactly when the model fibre has dimension `n` and its term of degree `i` is the class
  `w_i`, for every `i ≥ 0`.  Thom's formula: when `u` is the only fundamental cohomology class
  and, in every degree `i`, `y i` the only class with `π^* (y i) ∪ u = Sq^i u`, the total class
  of an `n`-plane bundle is the series of the classes `y i`.
* The term of degree `0` of the total class is the unit and the terms of degree above `n` are
  zero, so the total class is the finite sum `w_0 + w_1 + ⋯ + w_n`.
* The term of degree `n` is the fundamental cohomology class restricted to the zero section;
  for a line bundle with path-connected deleted space that term is not zero, and for a bundle
  with a section without zeros it is zero.
* The trivial line bundle over a path-connected base: the total class is `1`, and no other
  series, over every such base, a point, a real vector space, a circle or a torus.  The series
  `1` is not zero, and the series `0` is not the total class.  The trivial bundle of rank `0`
  over a path-connected base, likewise.
* Two lines, a bundle over a base that is not connected: the total class of the trivial line
  bundle over two points is `1`, and no other series; the fundamental cohomology class has to
  be other than zero on each of the two lines.
* The number `n` has to be the rank: the relation holds only when the model fibre has dimension
  `n`, over any base; with a number `n ≠ 1` the trivial line bundle has not even a fundamental
  cohomology class in degree `n`, and neither has a bundle of rank `0` with a number `n ≠ 0`.
* Invariance: two bundles of the same rank over the same base whose total spaces are
  homeomorphic over the base, zero vectors going to zero vectors and no others, have the same
  total class; so have isomorphic bundles.
* Naturality: when a bundle and its pull-back along a map of the bases both have a total class,
  the class of the pull-back is the pull-back of the class, `w_i(g^* ξ) = g^* w_i(ξ)`; the
  pull-back of the trivial line bundle has the total class `1`, and no other.
* The tangent bundle of the circle, a line bundle that is not a product by its construction: an
  invariant vector field trivialises it, and its total class is `1`, no other series.
* The Möbius bundle over the circle, built from two charts: its deleted space is path-connected,
  so the term of degree `1` of its total class is not zero and the series `1`, the total class
  of the trivial line bundle over the circle, is not its total class; the two bundles are not
  isomorphic.
-/

namespace Bundle

universe u v v₁ v₂

open AlgebraicTopology AlgebraicTopology.relativeCohomology

section General

variable {B : Type u} [TopologicalSpace B] (n : ℕ) (F : Type v) (E : B → Type u)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- **At most one series.**  Two series that are the total Stiefel–Whitney class of a bundle are
equal. -/
theorem isTotalStiefelWhitneyClass_unique {w w' : CohomologySeries B}
    (h : IsTotalStiefelWhitneyClass n F E w) (h' : IsTotalStiefelWhitneyClass n F E w') :
    w = w' :=
  h.unique h'

/-- **Equivalently, the term of degree `i` is the class `w_i`, for every `i ≥ 0`.**  A series is
the total Stiefel–Whitney class `1 + w_1 + ⋯ + w_n` of a bundle exactly when the model fibre has
finite dimension `n` and, for every `i ≥ 0`, its term of degree `i` is a Stiefel–Whitney class
`w_i` of the bundle: also in degree `0`, where `w_0 = 1`, and above `n`, where `w_i = 0`. -/
theorem isTotalStiefelWhitneyClass_iff_forall (w : CohomologySeries B) :
    IsTotalStiefelWhitneyClass n F E w ↔ FiniteDimensional ℝ F ∧ Module.finrank ℝ F = n ∧
      ∀ i : ℕ, IsStiefelWhitneyClass n F E i (w i) :=
  isTotalStiefelWhitneyClass_iff_apply w

/-- **Thom's formula.**  Let the model fibre have dimension `n`, let `u` be a fundamental
cohomology class of the bundle and the only one, and for every `i` let `y i` be a class of
`H^i(B)` with `π^* (y i) ∪ u = Sq^i u` and the only one.  Then a series is the total
Stiefel–Whitney class exactly when its term of degree `i` is `y i`, read as a class of the space
`B`, for every `i`. -/
theorem isTotalStiefelWhitneyClass_iff [FiniteDimensional ℝ F] (hn : Module.finrank ℝ F = n)
    {u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n}
    (hu : IsModTwoFundamentalClass n F E u)
    (huniq : ∀ v, IsModTwoFundamentalClass n F E v → v = u)
    (y : ∀ i : ℕ, relativeCohomology (ZMod 2) B (ZMod 2) ∅ i)
    (hy : ∀ i, modTwoCupMap F E u i (y i) =
      steenrodSq i (deletedSpace F E) (Nat.add_comm n i) u)
    (hyuniq : ∀ i z, modTwoCupMap F E u i z =
      steenrodSq i (deletedSpace F E) (Nat.add_comm n i) u → z = y i)
    (w : CohomologySeries B) :
    IsTotalStiefelWhitneyClass n F E w ↔ ∀ i, w i = forget (ZMod 2) B (ZMod 2) ∅ i (y i) := by
  have key : IsTotalStiefelWhitneyClass n F E fun i => forget (ZMod 2) B (ZMod 2) ∅ i (y i) :=
    (isTotalStiefelWhitneyClass_iff_apply _).2
      ⟨inferInstance, hn, fun i => ⟨u, y i, hu, huniq, hy i, hyuniq i, rfl⟩⟩
  constructor
  · intro h i
    exact congrFun (h.unique key) i
  · intro h
    have e : w = fun i => forget (ZMod 2) B (ZMod 2) ∅ i (y i) := funext h
    rw [e]
    exact key

/-- **The term of degree `0` is the unit**: `w_0 = 1`, over any base.  The Thom isomorphism sends
the unit class to `Sq⁰ u` and is injective in degree `0`. -/
theorem isTotalStiefelWhitneyClass_apply_zero {w : CohomologySeries B}
    (h : IsTotalStiefelWhitneyClass n F E w) : w 0 = (1 : CohomologySeries B) 0 :=
  (h.apply 0).eq_one

/-- **The terms of degree above `n` are zero**: `w_i = 0` for `i > n`, since `Sq^i` vanishes on
the classes of degree `n < i`. -/
theorem isTotalStiefelWhitneyClass_apply_eq_zero_of_lt {w : CohomologySeries B}
    (h : IsTotalStiefelWhitneyClass n F E w) {i : ℕ} (hi : n < i) : w i = 0 :=
  (h.apply i).eq_zero_of_lt hi

/-- **The total class is the finite sum** `w_0 + w_1 + ⋯ + w_n` of its terms, each a series with
a single term. -/
theorem isTotalStiefelWhitneyClass_eq_sum {w : CohomologySeries B}
    (h : IsTotalStiefelWhitneyClass n F E w) :
    w = ∑ i ∈ Finset.range (n + 1), CohomologySeries.single i (w i) := by
  funext i
  have hsum : (∑ j ∈ Finset.range (n + 1), CohomologySeries.single j (w j)) i =
      ∑ j ∈ Finset.range (n + 1),
        (Pi.single j (w j) : ∀ k : ℕ, singularCohomologyB (ZMod 2) B (ZMod 2) k) i :=
    Finset.sum_apply (M := fun k : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) k) i _ _
  refine Eq.trans ?_ (hsum.trans (Finset.sum_pi_single
    (M := fun k : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) k) i (fun j => w j)
    (Finset.range (n + 1)))).symm
  split_ifs with hi
  · rfl
  · exact isTotalStiefelWhitneyClass_apply_eq_zero_of_lt n F E h (by
      rw [Finset.mem_range] at hi
      omega)

/-- **The term of degree `n` is the Euler class modulo 2.**  The term `w_n` of the total class is
the class `s^* j^* u`: the fundamental cohomology class `u` read in `H^n(E)` and restricted to
the base along the zero section `s`.  Indeed `π^* s^* j^* u ∪ u = j^* u ∪ u` is the cup square
`Sq^n u`. -/
theorem isTotalStiefelWhitneyClass_apply_rank {w : CohomologySeries B}
    (h : IsTotalStiefelWhitneyClass n F E w) :
    ∃ u, IsModTwoFundamentalClass n F E u ∧
      w n = forget (ZMod 2) B (ZMod 2) ∅ n
        (map (ZMod 2) (ZMod 2) n (zeroSectionMap F E) (Set.mapsTo_empty _ _)
          (map (ZMod 2) (ZMod 2) n (ContinuousMap.id _) (Set.mapsTo_empty _ _) u)) :=
  (h.apply n).exists_eq_forget_map_zeroSectionMap

/-- **A line bundle with path-connected deleted space has `w_1 ≠ 0`.**  If the complement `E₀`
of the zero section of a line bundle is path-connected, as for the Möbius band, the term
`w_1 = s^* j^* u` of its total class is not zero: a class of `H^1(E, E₀)` that vanishes in
`H^1(E)` is zero, and `u` is not.  (For the trivial line bundle, where `w_1 = 0`, the deleted
space has two pieces over each path-component of the base.) -/
theorem isTotalStiefelWhitneyClass_apply_one_ne_zero [PathConnectedSpace ↥(deletedSpace F E)]
    {w : CohomologySeries B} (h : IsTotalStiefelWhitneyClass 1 F E w) : w 1 ≠ 0 := by
  have hB : Nonempty B :=
    (PathConnectedSpace.nonempty (X := ↥(deletedSpace F E))).map fun p => p.1.1
  obtain ⟨u, hu, hw⟩ := isTotalStiefelWhitneyClass_apply_rank 1 F E h
  rw [hw]
  intro h0
  have h1 := forget_injective_of_eq_empty (ZMod 2) (ZMod 2) rfl 1 (h0.trans (map_zero _).symm)
  have h2 := congrArg (map (ZMod 2) (ZMod 2) 1 (projection F E) (Set.mapsTo_empty _ _)) h1
  rw [map_projection_map_zeroSectionMap, map_zero] at h2
  have h3 := eq_zero_of_map_id_eq_zero (ZMod 2) _ h2
  exact not_isModTwoFundamentalClass_zero 1 F E (h3 ▸ hu)

/-- **A bundle with a section without zeros has `w_n = 0`.**  If `σ` is a continuous section of
the bundle that takes no zero value, the term of degree `n` of the total class is zero: it is
`s^* j^* u`, the zero section `s` is homotopic to `σ`, and `σ` factors through the deleted
space, where the class `u` of the total space relative to the deleted space restricts to
zero. -/
theorem isTotalStiefelWhitneyClass_apply_rank_eq_zero_of_section (σ : C(B, TotalSpace F E))
    (hσ : ∀ b, (σ b).proj = b) (hσ0 : ∀ b, σ b ∈ deletedSpace F E) {w : CohomologySeries B}
    (h : IsTotalStiefelWhitneyClass n F E w) : w n = 0 := by
  obtain ⟨u, -, hw⟩ := isTotalStiefelWhitneyClass_apply_rank n F E h
  rw [hw, map_zeroSectionMap_eq_map_section F E (ZMod 2) n σ hσ,
    map_section_map_id_eq_zero F E (ZMod 2) n σ hσ0, map_zero]

/-- **A fundamental cohomology class is needed.**  A bundle without a fundamental cohomology
class in degree `n` has no total Stiefel–Whitney class for the number `n`. -/
theorem not_isTotalStiefelWhitneyClass_of_not_exists
    (h : ¬ ∃ u, IsModTwoFundamentalClass n F E u) (w : CohomologySeries B) :
    ¬ IsTotalStiefelWhitneyClass n F E w :=
  fun hw => not_isStiefelWhitneyClass_of_not_exists h 0 (w 0) (hw.apply 0)

/-- **The number `n` is the rank.**  If a series is the total Stiefel–Whitney class of a bundle
for the number `n`, the model fibre of the bundle is a real vector space of finite dimension
`n`: the bundle is an `n`-plane bundle. -/
theorem isTotalStiefelWhitneyClass_finrank_eq {w : CohomologySeries B}
    (h : IsTotalStiefelWhitneyClass n F E w) : FiniteDimensional ℝ F ∧ Module.finrank ℝ F = n :=
  ⟨h.1, h.2.1⟩

/-- **The number `n` has to be the rank, over any base**, the empty base included, where every
condition on cohomology classes is void: with a number `n` other than the dimension of the model
fibre, no series is the total Stiefel–Whitney class. -/
theorem not_isTotalStiefelWhitneyClass_of_finrank_ne (hn : Module.finrank ℝ F ≠ n)
    (w : CohomologySeries B) : ¬ IsTotalStiefelWhitneyClass n F E w :=
  fun h => hn h.2.1

/-- **In a wrong degree there is no fundamental cohomology class.**  A vector bundle whose
fibres have one point, over a nonempty base, has no fundamental cohomology class in a degree
`n ≠ 0`, so no total Stiefel–Whitney class for such a number. -/
theorem not_isTotalStiefelWhitneyClass_of_subsingleton_of_ne_zero [∀ b, Subsingleton (E b)]
    [Nonempty B] (hn : n ≠ 0) (w : CohomologySeries B) :
    ¬ IsTotalStiefelWhitneyClass n F E w :=
  not_isTotalStiefelWhitneyClass_of_not_exists n F E
    (not_exists_isModTwoFundamentalClass_of_subsingleton F E hn) w

end General

section Line

/-- **The trivial line bundle: the value.**  Over any base, the total
Stiefel–Whitney class of the trivial line bundle can only be `1`: `w_0 = 1`, `w_1 = 0` because
`Sq¹` of the step class of the fibre coordinate is zero, and the classes of higher degree
vanish. -/
theorem isTotalStiefelWhitneyClass_trivialLine_eq_one (B : Type) [TopologicalSpace B]
    {w : CohomologySeries B}
    (h : IsTotalStiefelWhitneyClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) w) : w = 1 := by
  funext i
  match i with
  | 0 => exact isTotalStiefelWhitneyClass_apply_zero 1 _ _ h
  | 1 =>
    exact (h.apply 1).eq_zero_of_steenrodSq (isModTwoFundamentalClass_trivialLineClass B)
      (steenrodSq_one_stepClass _ _ _)
  | k + 2 => exact isTotalStiefelWhitneyClass_apply_eq_zero_of_lt 1 _ _ h (by omega)

end Line

section Examples

variable (B : Type) [TopologicalSpace B] [PathConnectedSpace B]

/-- **The trivial line bundle.**  Over every path-connected base, a circle or a torus as well as
a point, the total Stiefel–Whitney class of the trivial line bundle is the series `1`, and no
other series. -/
theorem isTotalStiefelWhitneyClass_trivialLine_iff (w : CohomologySeries B) :
    IsTotalStiefelWhitneyClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) w ↔ w = 1 := by
  constructor
  · exact isTotalStiefelWhitneyClass_trivialLine_eq_one B
  · rintro rfl
    exact isTotalStiefelWhitneyClass_one_trivialLine B

/-- The series `0` is not the total Stiefel–Whitney class of the trivial line bundle over a
path-connected base: the term of degree `0` of the total class is the class of the constant
cocycle `1`, which is not zero. -/
theorem not_isTotalStiefelWhitneyClass_trivialLine_zero :
    ¬ IsTotalStiefelWhitneyClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) 0 := by
  have hB : Nonempty B := PathConnectedSpace.nonempty
  intro h
  have h0 := isTotalStiefelWhitneyClass_apply_zero 1 _ _ h
  exact CohomologySeries.one_apply_zero_ne_zero (X := B) h0.symm

/-- **The trivial bundle of rank `0`.**  Over every path-connected base, its total
Stiefel–Whitney class is the series `1`, and no other series. -/
theorem isTotalStiefelWhitneyClass_trivial_fin_zero_iff (w : CohomologySeries B) :
    IsTotalStiefelWhitneyClass 0 (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) w ↔ w = 1 := by
  constructor
  · intro h
    funext i
    match i with
    | 0 => exact isTotalStiefelWhitneyClass_apply_zero 0 _ _ h
    | k + 1 => exact isTotalStiefelWhitneyClass_apply_eq_zero_of_lt 0 _ _ h (by omega)
  · rintro rfl
    exact isTotalStiefelWhitneyClass_one_trivial_fin_zero B

end Examples

section Point

/-- **Example: a line over a point.**  The total Stiefel–Whitney class of the trivial line bundle
over a point is the series `1`. -/
theorem isTotalStiefelWhitneyClass_trivialLine_point :
    IsTotalStiefelWhitneyClass 1 (Fin 1 → ℝ) (Trivial Unit (Fin 1 → ℝ)) 1 :=
  isTotalStiefelWhitneyClass_one_trivialLine Unit

/-- **Example: the trivial line bundle over a real vector space.**  Over the plane `ℝ^2` the
total Stiefel–Whitney class of the trivial line bundle is the series `1`. -/
theorem isTotalStiefelWhitneyClass_trivialLine_plane :
    IsTotalStiefelWhitneyClass 1 (Fin 1 → ℝ) (Trivial (Fin 2 → ℝ) (Fin 1 → ℝ)) 1 :=
  isTotalStiefelWhitneyClass_one_trivialLine (Fin 2 → ℝ)

/-- **In a wrong degree there is no fundamental cohomology class, for a line.**  With a number
`n ≠ 1`, the trivial line bundle over a nonempty base has no total Stiefel–Whitney class: there
is no fundamental cohomology class in degree `n`. -/
theorem not_isTotalStiefelWhitneyClass_trivialLine_of_ne_one (B : Type) [TopologicalSpace B]
    [Nonempty B] {n : ℕ} (hn : n ≠ 1) (w : CohomologySeries B) :
    ¬ IsTotalStiefelWhitneyClass n (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) w :=
  not_isTotalStiefelWhitneyClass_of_not_exists n _ _
    (not_exists_isModTwoFundamentalClass_trivialLine_of_ne B hn) w

end Point

section TwoLines

/-- **Two lines: a base that is not connected.**  Over a base of two points the total
Stiefel–Whitney class of the trivial line bundle is the series `1`, and no other series.  The
fundamental cohomology class is the class that is not zero on either of the two lines, and it is
the only one because the condition is asked on every fibre: the classes that are not zero on one
line only are not fundamental. -/
theorem isTotalStiefelWhitneyClass_twoLines_iff (w : CohomologySeries Bool) :
    IsTotalStiefelWhitneyClass 1 (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) w ↔ w = 1 :=
  ⟨isTotalStiefelWhitneyClass_trivialLine_eq_one Bool,
    fun h => h ▸ isTotalStiefelWhitneyClass_one_twoLines⟩

/-- **Example: two lines.**  The series `1` is the total Stiefel–Whitney class of the trivial
line bundle over a base of two points. -/
theorem isTotalStiefelWhitneyClass_twoLines :
    IsTotalStiefelWhitneyClass 1 (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) 1 :=
  isTotalStiefelWhitneyClass_one_twoLines

end TwoLines

section Invariance

variable {B : Type u} [TopologicalSpace B] {F₁ : Type v₁} {F₂ : Type v₂} {E₁ E₂ : B → Type u}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module ℝ (E₁ b)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁]
  [VectorBundle ℝ F₁ E₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module ℝ (E₂ b)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂]
  [VectorBundle ℝ F₂ E₂]

/-- **Invariance.**  Two real vector bundles over the same base, with model fibres of the same
finite dimension, whose total spaces are related by a homeomorphism that commutes with the
projections and sends the zero vectors, and only them, to zero vectors, have the same total
Stiefel–Whitney class.  An isomorphism of vector bundles is such a homeomorphism, so isomorphic
bundles have the same total class. -/
theorem isTotalStiefelWhitneyClass_congr_homeomorph (n : ℕ) [FiniteDimensional ℝ F₁]
    [FiniteDimensional ℝ F₂] (hF : Module.finrank ℝ F₁ = Module.finrank ℝ F₂)
    (Φ : TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂) (hproj : ∀ x, (Φ x).proj = x.proj)
    (hzero : ∀ x, (Φ x).2 = 0 ↔ x.2 = 0) (w : CohomologySeries B) :
    IsTotalStiefelWhitneyClass n F₁ E₁ w ↔ IsTotalStiefelWhitneyClass n F₂ E₂ w :=
  isTotalStiefelWhitneyClass_iff_of_homeomorph n hF Φ hproj hzero w

end Invariance

section Naturality

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] (n : ℕ) (F : Type v)
  (E : B → Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Naturality.**  Let `g : B' → B` be a continuous map and `g^* ξ` the pull-back over `B'` of
a bundle `ξ` over `B`.  If both bundles have a total Stiefel–Whitney class, the class of the
pull-back is the pull-back of the class: `w_i(g^* ξ) = g^* w_i(ξ)` for every `i`. -/
theorem isTotalStiefelWhitneyClass_pullback (g : C(B', B)) {w : CohomologySeries B}
    {w' : CohomologySeries B'} (h : IsTotalStiefelWhitneyClass n F E w)
    (h' : IsTotalStiefelWhitneyClass n F ((g : B' → B) *ᵖ E) w') (i : ℕ) :
    w' i = singularCohomologyB.map (ZMod 2) (ZMod 2) i g (w i) :=
  (h.apply i).eq_map_of_pullback g (h'.apply i)

/-- **Example: the pull-back of the trivial line bundle.**  The pull-back of the trivial line
bundle over `B` along a map `g : B' → B` from a path-connected space is a trivial line bundle
over `B'`: its total Stiefel–Whitney class is the series `1`, and no other series. -/
theorem isTotalStiefelWhitneyClass_pullback_trivialLine_iff {B B' : Type} [TopologicalSpace B]
    [TopologicalSpace B'] [PathConnectedSpace B'] (g : C(B', B)) (w : CohomologySeries B') :
    IsTotalStiefelWhitneyClass 1 (Fin 1 → ℝ) ((g : B' → B) *ᵖ (Trivial B (Fin 1 → ℝ))) w ↔
      w = 1 := by
  rw [isTotalStiefelWhitneyClass_congr_homeomorph 1 rfl
    ((pullbackTrivialHomeomorph (Fin 1 → ℝ) g g.continuous).trans
      (Trivial.homeomorphProd B' (Fin 1 → ℝ)).symm) (fun _ => rfl) (fun _ => Iff.rfl)]
  exact isTotalStiefelWhitneyClass_trivialLine_iff B' w

end Naturality

section Circle

open scoped Manifold

/-- **Example: the tangent bundle of the circle**, a line bundle that is not a product by its
construction.  The invariant vector field of the circle, a Lie group, has no zero and spans
every tangent line, so the tangent bundle is isomorphic to the trivial line bundle over the
circle: its total Stiefel–Whitney class is the series `1`, and no other series. -/
theorem isTotalStiefelWhitneyClass_tangent_circle_iff (w : CohomologySeries Circle) :
    IsTotalStiefelWhitneyClass 1 (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1) : Circle → Type) w ↔ w = 1 := by
  rw [← isTotalStiefelWhitneyClass_congr_homeomorph 1 (by simp) Circle.tangentTrivialization
    Circle.tangentTrivialization_proj Circle.tangentTrivialization_snd_eq_zero_iff]
  exact isTotalStiefelWhitneyClass_trivialLine_iff Circle w

end Circle

section Moebius

/-- **The Möbius bundle has `w_1 ≠ 0`.**  The Möbius band is the total space of a line bundle
over the circle, given by two charts whose change of coordinates is `v ↦ v` on the upper half of
the circle and `v ↦ -v` on the lower half.  Its deleted space is path-connected, so the term of
degree `1` of its total Stiefel–Whitney class is not zero. -/
theorem isTotalStiefelWhitneyClass_moebius_apply_one_ne_zero {w : CohomologySeries Circle}
    (h : IsTotalStiefelWhitneyClass 1 ℝ moebiusCore.Fiber w) : w 1 ≠ 0 :=
  isTotalStiefelWhitneyClass_apply_one_ne_zero ℝ moebiusCore.Fiber h

/-- **The series `1` is not the total class of the Möbius bundle**, while it is the total class
of the trivial line bundle over the circle and of the tangent bundle of the circle. -/
theorem not_isTotalStiefelWhitneyClass_moebius_one :
    ¬ IsTotalStiefelWhitneyClass 1 ℝ moebiusCore.Fiber 1 :=
  fun h => isTotalStiefelWhitneyClass_moebius_apply_one_ne_zero h rfl

/-- **The total class tells the Möbius bundle from the trivial line bundle.**  A homeomorphism
of the total spaces over the circle that sends the zero vectors, and only them, to zero vectors
would carry the total class `1` of the trivial line bundle to the Möbius bundle; so there is
none, and the two bundles are not isomorphic. -/
theorem not_exists_homeomorph_trivialLine_moebius :
    ¬ ∃ Φ : TotalSpace (Fin 1 → ℝ) (Trivial Circle (Fin 1 → ℝ)) ≃ₜ
        TotalSpace ℝ moebiusCore.Fiber,
      (∀ x, (Φ x).proj = x.proj) ∧ ∀ x, (Φ x).2 = 0 ↔ x.2 = 0 := by
  rintro ⟨Φ, hproj, hzero⟩
  exact not_isTotalStiefelWhitneyClass_moebius_one
    ((isTotalStiefelWhitneyClass_congr_homeomorph 1 (by simp) Φ hproj hzero 1).1
      (isTotalStiefelWhitneyClass_one_trivialLine Circle))

end Moebius

end Bundle
