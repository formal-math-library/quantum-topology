/-
The winding of a class of rectangles about the divisor of a point off the curves.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDiscs
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairs
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# Windings of classes of rectangles

At a point off the four families of subsets every class of rectangles in the symmetric product
winds a definite number of times about the divisor of the point, and every representative at any
heights winds as often.  The windings add when a disc is spliced at a vertex and when two
triangles are spliced to a rectangle.

## Main definitions

* `FloerAnalysis.HasRectangleWinding`: the winding of a class.

## Main results

* `FloerAnalysis.hasRectangleWinding_rectangleClassAt_iff`: it is read at any heights.
* `FloerAnalysis.existsUnique_hasRectangleWinding`.
* `FloerAnalysis.hasRectangleWinding_spliceRectangleFirst` and its five companions.
-/

noncomputable section

open Complex Metric Set HeegaardFloer

namespace FloerAnalysis

section Classes

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z v : X} {l m : ℝ}

/-- Every class of rectangles has a representative at any admissible heights. -/
theorem exists_rectangleClassAt_eq (h : -1 < l ∧ l < m ∧ m < 1)
    (R : RectangleClass Ta Tb Tc Td x y z v) :
    ∃ (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) u),
      rectangleClassAt h u hu = R := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep R
  obtain ⟨p, hp⟩ := exists_isRectangleMap h standardHeights
  exact ⟨_, hp.boundaryIn_comp hu,
    (rectangleClassAt_comp h standardHeights hp hu).trans (rectangleClassAt_standard hu)⟩

end Classes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Set S} {p : S}
  {x x' y y' z z' t v v' : SymmetricProductSpace S d} {l m : ℝ} {n k N : ℤ}

/-- The integer `N` is the winding of a class of rectangles about the divisor of `p`: a
representative at the standard heights winds `N` times about it. -/
def HasRectangleWinding (p : S)
    (R : RectangleClass (torus a) (torus b) (torus c) (torus e) x y z v) (N : ℤ) : Prop :=
  ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (h : BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) (torus a) (torus b) (torus c) (torus e)
      x y z v) u),
    Quot.mk _ ⟨u, h⟩ = R ∧ HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) N

variable (hpa : ∀ i, p ∉ a i) (hpb : ∀ i, p ∉ b i) (hpc : ∀ i, p ∉ c i) (hpe : ∀ i, p ∉ e i)

include hpa hpb hpc hpe

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The four tori miss the divisor of a point off the curves. -/
theorem rectangle_tori_off (P : Fin d → S)
    (hP : SymmetricProductSpace.mk P ∈ torus a ∪ torus b ∪ torus c ∪ torus e) (i : Fin d) :
    P i ≠ p := by
  intro hi
  have hmem : p ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk P) :=
    SymmetricProductSpace.mem_points_mk.2 ⟨i, hi⟩
  rcases hP with ((h | h) | h) | h
  · exact notMem_points_of_mem_torus hpa h hmem
  · exact notMem_points_of_mem_torus hpb h hmem
  · exact notMem_points_of_mem_torus hpc h hmem
  · exact notMem_points_of_mem_torus hpe h hmem

omit [Nonempty S] in
/-- The winding of a class is that of any representative, at any heights. -/
theorem hasRectangleWinding_rectangleClassAt_iff (h : -1 < l ∧ l < m ∧ m < 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : BoundaryIn (rectangleBoundary l m (torus a) (torus b) (torus c) (torus e) x y z v) u) :
    HasRectangleWinding p (rectangleClassAt h u hu) N ↔
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) N := by
  refine ⟨?_, fun hn => ⟨_, _, rfl, hn.comp_deformation
    (exists_isRectangleMap standardHeights h).choose_spec.keepsSides.isCircleDeformation⟩⟩
  rintro ⟨u', hu', he, hn⟩
  exact (hasDiscWinding_rectangle_iff SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (rectangle_tori_off hpa hpb hpc hpe) standardHeights h hu'
    hu ((rectangleClassAt_standard hu').trans he)).1 hn

omit [Nonempty S] in
/-- Every class of rectangles has exactly one winding about the divisor of a point off the
curves. -/
theorem existsUnique_hasRectangleWinding
    (R : RectangleClass (torus a) (torus b) (torus c) (torus e) x y z v) :
    ∃! N, HasRectangleWinding p R N := by
  obtain ⟨u, hu, rfl⟩ := exists_rectangleClassAt_eq standardHeights R
  simp only [hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe]
  refine existsUnique_hasDiscWinding SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (MultiplicityUnique.continuousOn_diskExtension u)
    fun ζ hζ P hP => rectangle_tori_off hpa hpb hpc hpe P ?_
  rw [hP, Pinch.diskExtension_coe u ⟨ζ, sphere_subset_closedBall hζ⟩]
  obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ :=
    hu ⟨ζ, sphere_subset_closedBall hζ⟩ (mem_sphere_zero_iff_norm.1 hζ)
  rcases le_total 0 ζ.re with hr | hr
  · exact Or.inl (Or.inl (Or.inl (h5 hr)))
  · rcases le_total ζ.im (-1 / 2) with hl | hl
    · exact Or.inl (Or.inl (Or.inr (h6 hr hl)))
    · rcases le_total ζ.im (1 / 2) with hm | hm
      · exact Or.inl (Or.inr (h7 hr hl hm))
      · exact Or.inr (h8 hr hm)

omit [Nonempty S] in
/-- A disc spliced at the first vertex adds its multiplicity. -/
theorem hasRectangleWinding_spliceRectangleFirst {φ : WhitneyClass (torus a) (torus b) x x'}
    {R : RectangleClass (torus a) (torus b) (torus c) (torus e) x' y z v}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n)
    (hk : HasRectangleWinding p R k) :
    HasRectangleWinding p (spliceRectangleFirst φ R) (n + k) := by
  induction φ using Quot.ind with
  | mk u₁ =>
    obtain ⟨u₂, hu₂, rfl⟩ := exists_rectangleClassAt_eq standardHeights R
    rw [spliceRectangleFirst_eq isIncomingNeck_rectangle standardHeights
      (fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 ht.1) u₁.2 hu₂, Pinch.Fits.classOf,
      hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe]
    exact Pinch.hasDiscWinding_splice SymmetricProductSpace.isQuotientMap_mk.surjective _
      (hasDiscWinding_of_hasClassMultiplicity hpa hpb u₁.2 hn)
      ((hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe _ hu₂).1 hk)

omit [Nonempty S] in
/-- A disc spliced at the second vertex adds its multiplicity. -/
theorem hasRectangleWinding_spliceRectangleSecond {φ : WhitneyClass (torus b) (torus c) y y'}
    {R : RectangleClass (torus a) (torus b) (torus c) (torus e) x y' z v}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk b c p φ n)
    (hk : HasRectangleWinding p R k) :
    HasRectangleWinding p (spliceRectangleSecond φ R) (n + k) := by
  induction φ using Quot.ind with
  | mk u₁ =>
    obtain ⟨u₂, hu₂, rfl⟩ :=
      exists_rectangleClassAt_eq (l := 0) (m := 3 / 5) (by norm_num) R
    rw [spliceRectangleSecond_eq isIncomingNeck_side (n := 4 / 5) (by norm_num) (by norm_num)
      (by norm_num) (fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 (by linarith [ht.1]))
      u₁.2 hu₂, Pinch.Fits.classOf, hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe]
    exact Pinch.hasDiscWinding_splice SymmetricProductSpace.isQuotientMap_mk.surjective _
      (hasDiscWinding_of_hasClassMultiplicity hpb hpc u₁.2 hn)
      ((hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe _ hu₂).1 hk)

omit [Nonempty S] in
/-- A disc spliced at the third vertex adds its multiplicity. -/
theorem hasRectangleWinding_spliceRectangleThird {φ : WhitneyClass (torus c) (torus e) z z'}
    {R : RectangleClass (torus a) (torus b) (torus c) (torus e) x y z' v}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk c e p φ n)
    (hk : HasRectangleWinding p R k) :
    HasRectangleWinding p (spliceRectangleThird φ R) (n + k) := by
  induction φ using Quot.ind with
  | mk u₁ =>
    obtain ⟨u₂, hu₂, rfl⟩ :=
      exists_rectangleClassAt_eq (l := -(3 / 5)) (m := 0) (by norm_num) R
    rw [spliceRectangleThird_eq isIncomingNeck_side (n := 4 / 5) (by norm_num) (by norm_num)
      (by norm_num) (fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 (by linarith [ht.1]))
      u₁.2 hu₂, Pinch.Fits.classOf, hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe]
    exact Pinch.hasDiscWinding_splice SymmetricProductSpace.isQuotientMap_mk.surjective _
      (hasDiscWinding_of_hasClassMultiplicity hpc hpe u₁.2 hn)
      ((hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe _ hu₂).1 hk)

omit [Nonempty S] in
/-- A disc spliced at the last vertex adds its multiplicity. -/
theorem hasRectangleWinding_spliceRectangleLast
    {R : RectangleClass (torus a) (torus b) (torus c) (torus e) x y z v'}
    {φ : WhitneyClass (torus a) (torus e) v' v}
    (hk : HasRectangleWinding p R k)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a e p φ n) :
    HasRectangleWinding p (spliceRectangleLast R φ) (k + n) := by
  induction φ using Quot.ind with
  | mk u₂ =>
    obtain ⟨u₁, hu₁, rfl⟩ := exists_rectangleClassAt_eq standardHeights R
    rw [spliceRectangleLast_eq isOutgoingNeck_rectangle standardHeights
      (fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.1 ht.2) hu₁ u₂.2, Pinch.Fits.classOf,
      hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe]
    exact Pinch.hasDiscWinding_splice SymmetricProductSpace.isQuotientMap_mk.surjective _
      ((hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe _ hu₁).1 hk)
      (hasDiscWinding_of_hasClassMultiplicity hpa hpe u₂.2 hn)

/-- The winding of a first pair of triangles is the sum of the multiplicities. -/
theorem hasRectangleWinding_spliceFirstPair
    {ψ : TriangleClass (torus a) (torus b) (torus c) x y t}
    {ψ' : TriangleClass (torus a) (torus c) (torus e) t z v}
    (hn : IsTriangleMultiplicity p ψ n) (hk : IsTriangleMultiplicity p ψ' k) :
    HasRectangleWinding p (spliceFirstPair ψ ψ') (n + k) := by
  induction ψ using Quot.ind with
  | mk u₁ =>
    induction ψ' using Quot.ind with
    | mk u₂ =>
      rw [spliceFirstPair_eq isFirstPairNeck_standard u₁.2 u₂.2, IsFirstPairNeck.classOf,
        hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe]
      exact Pinch.hasDiscWinding_splice SymmetricProductSpace.isQuotientMap_mk.surjective _
        ((isTriangleMultiplicity_mk_iff hpa hpb hpc u₁.2).1 hn)
        ((isTriangleMultiplicity_mk_iff hpa hpc hpe u₂.2).1 hk)

/-- The winding of a second pair of triangles is the sum of the multiplicities. -/
theorem hasRectangleWinding_spliceSecondPair
    {ψ : TriangleClass (torus b) (torus c) (torus e) y z t}
    {ψ' : TriangleClass (torus a) (torus b) (torus e) x t v}
    (hn : IsTriangleMultiplicity p ψ n) (hk : IsTriangleMultiplicity p ψ' k) :
    HasRectangleWinding p (spliceSecondPair ψ ψ') (n + k) := by
  induction ψ using Quot.ind with
  | mk u₁ =>
    induction ψ' using Quot.ind with
    | mk u₂ =>
      rw [spliceSecondPair_eq isSecondPairNeck_standard u₁.2 u₂.2, IsSecondPairNeck.classOf,
        hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe]
      exact Pinch.hasDiscWinding_splice SymmetricProductSpace.isQuotientMap_mk.surjective _
        ((isTriangleMultiplicity_mk_iff hpb hpc hpe u₁.2).1 hn)
        ((isTriangleMultiplicity_mk_iff hpa hpb hpe u₂.2).1 hk)

end FloerAnalysis
