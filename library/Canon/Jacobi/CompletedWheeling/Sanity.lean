/-
Tests for the Wheeling map between the completed algebras of Jacobi diagrams.
-/
import Canon.Jacobi.CompletedWheeling
import Canon.Jacobi.TangleSpace.Sanity
import Canon.Lemmas.Jacobi.Wheeling.TwoStruts
import Canon.Lemmas.Jacobi.Wheeling.WheelSites
import Canon.Lemmas.RingTheory.GradedCompletionSum

/-!
# Tests for the Wheeling map `Υ = χ ∘ ∂_Ω`

* Term by term: the term of degree `d` of `Υ x` is the image of the term of degree `d` of `x`
  under the wheeling map `∂_Ω` followed by the symmetrization map `χ` onto the circle, the
  composite of the Wheeling theorem for the spaces of diagrams.
* The Wheeling theorem for series: `Υ` sends `1` to `1` and products, the disjoint union extended
  to series, to products, the connected sum extended to series; it is bijective, hence an
  isomorphism of algebras; a series starts in degree `n` exactly when its image does; and `Υ`
  commutes with the exponential of a series without constant term.
* Values: a series whose term of degree one is the strut goes to a series whose term of degree
  one is the chord; the disjoint union of two struts in degree two goes to the connected sum of
  two chords, the circle with two chords side by side, although the orders of the four legs
  also give crossing chords; the wheel with two spokes goes to twice the difference of the two
  chord diagrams with two chords.
* The symmetrization map alone is not the Wheeling map: on two struts the two differ.
-/

namespace Jacobi

namespace CompletedWheelingSanity

open TangleSpace GradedCompletion SmallDiagram

/-! ### The projections onto the parts of given degree -/

section degreeProj

variable (k : Type*) [CommRing k]

/-- The projection onto the part of degree `n` fixes the part of degree `n`. -/
theorem degreeProj_of_mem {S : Type} (κ : S → SiteKind) {n : ℕ} {y : TangleSpace k κ}
    (hy : y ∈ degreePart k κ n) : TangleSpaceTest.degreeProj k κ n y = y := by
  refine Submodule.span_induction ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb])
    (fun r a _ ha => by rw [map_smul, ha]) hy
  rintro _ ⟨D, hD, rfl⟩
  rw [TangleSpaceTest.degreeProj_of, if_pos hD]

/-- The projection onto the part of degree `n` kills the parts of the other degrees. -/
theorem degreeProj_of_mem_of_ne {S : Type} (κ : S → SiteKind) {n j : ℕ} (hj : j ≠ n)
    {y : TangleSpace k κ} (hy : y ∈ degreePart k κ j) : TangleSpaceTest.degreeProj k κ n y = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha => by rw [map_smul, ha, smul_zero]) hy
  rintro _ ⟨D, hD, rfl⟩
  rw [TangleSpaceTest.degreeProj_of, if_neg (hD ▸ hj)]

/-- The projection onto the part of degree `n` has its values in that part. -/
theorem degreeProj_mem {S : Type} (κ : S → SiteKind) (n : ℕ) (y : TangleSpace k κ) :
    TangleSpaceTest.degreeProj k κ n y ∈ degreePart k κ n := by
  induction y using TangleSpace.induction_on with
  | h0 => rw [map_zero]; exact Submodule.zero_mem _
  | hof D =>
    rw [TangleSpaceTest.degreeProj_of]
    split_ifs with h
    · exact h ▸ of_mem_degreePart k κ D
    · exact Submodule.zero_mem _
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul r x hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

end degreeProj

variable (k : Type*) [Field k] [CharZero k]

/-! ### Term by term -/

/-- Link: the term of degree `d` of `Υ x` is `χ (∂_Ω x_d)`, where `x_d` is the term of degree
`d` of `x`, `∂_Ω` the wheeling map of the space of open diagrams and `χ` the symmetrization map
onto the circle: on every term `Υ` is the composite of the Wheeling theorem for the spaces of
diagrams. -/
theorem component_completedWheeling (d : ℕ)
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    component _ d (completedWheeling k x)
      = symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (wheelingMap k () (Or.inl rfl) (component _ d x)) := by
  rw [completedWheeling, LinearMap.comp_apply, completedSymmetrization, component_mapL,
    component_mapL]

/-! ### The Wheeling theorem for the spaces of diagrams -/

/-- The Wheeling theorem for the spaces of diagrams: the wheeling map followed by the
symmetrization map is a linear bijection from the open diagrams onto the diagrams on a circle
and carries the disjoint union to the connected sum. -/
theorem wheeling :
    Function.Bijective
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) ∘ₗ
          wheelingMap k () (Or.inl rfl)) ∧
      ∀ x y : OpenSpace k,
        symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
            (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap k () (Or.inl rfl) (x * y))
          = symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
              (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
              (wheelingMap k () (Or.inl rfl) x)
            * symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
              (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
              (wheelingMap k () (Or.inl rfl) y) := by
  have : Fact (∀ s, wheelKinds s = SiteKind.interval ∨ wheelKinds s = SiteKind.asterisk) :=
    ⟨wheelKinds_eq_interval_or_asterisk⟩
  exact wheeling_of_isWheelMap wheelKinds_variable injective_wheelVariable wheelKinds_zero
    (TangleSpace.isWheelMap_whPoly_of_nodup (e := 3) (ρ := 4) (t := 5) wheelKinds_variable
      wheelKinds_three wheelKinds_four wheelKinds_five nodup_wheelColours)

/-- A combination of open diagrams that the wheeling map followed by the symmetrization map
sends into the part of degree `d` lies in the part of degree `d`: the composite keeps the
degree and is injective, and the spaces are the direct sums of their parts. -/
theorem mem_degreePart_of_wheeling_mem {d : ℕ} {a : OpenSpace k}
    (h : symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (wheelingMap k () (Or.inl rfl) a) ∈ degreePart k (fun _ : Unit => SiteKind.circle) d) :
    a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d := by
  have hkeep : ∀ (n : ℕ) (x : OpenSpace k), x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) n →
      symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (wheelingMap k () (Or.inl rfl) x) ∈ degreePart k (fun _ : Unit => SiteKind.circle) n :=
    fun n x hx => symmetrizationAt_mem_degreePart_of_mem _ _ n _
      (wheelingMap_mem_degreePart k () (Or.inl rfl) hx)
  have hcomm : ∀ x : OpenSpace k,
      symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (wheelingMap k () (Or.inl rfl) (TangleSpaceTest.degreeProj k _ d x))
      = TangleSpaceTest.degreeProj k _ d
          (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
            (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap k () (Or.inl rfl) x)) := by
    intro x
    induction x using TangleSpace.induction_on with
    | h0 => simp only [map_zero]
    | hof D =>
      rw [TangleSpaceTest.degreeProj_of]
      split_ifs with hD
      · exact (degreeProj_of_mem k _ (hkeep d _ (hD ▸ of_mem_degreePart k _ D))).symm
      · rw [map_zero, map_zero]
        exact (degreeProj_of_mem_of_ne k _ hD (hkeep _ _ (of_mem_degreePart k _ D))).symm
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]
  have h1 := hcomm a
  rw [degreeProj_of_mem k _ h] at h1
  have h2 : TangleSpaceTest.degreeProj k _ d a = a := (wheeling k).1.1 h1
  exact h2 ▸ degreeProj_mem k _ d a

/-! ### The Wheeling theorem for series -/

/-- `Υ` sends the unit, the series with the empty diagram as its only term, to the unit. -/
theorem completedWheeling_one : completedWheeling k 1 = 1 := by
  ext d
  rw [component_completedWheeling, component_one, component_one]
  split_ifs with h
  · rw [wheelingMap_one, symmetrizationAt_one]
  · rw [map_zero, map_zero]

/-- `Υ` is multiplicative: it carries the product of two series of open diagrams, the disjoint
union extended to series, to the product of their images, the connected sum extended to series
of diagrams on the circle. -/
theorem completedWheeling_mul
    (x y : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    completedWheeling k (x * y) = completedWheeling k x * completedWheeling k y := by
  ext d
  rw [component_completedWheeling, component_mul, component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [component_completedWheeling, component_completedWheeling]
  exact (wheeling k).2 _ _

/-- `Υ` is bijective. -/
theorem completedWheeling_bijective : Function.Bijective (completedWheeling k) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · ext d
    have h1 := congrArg (component _ d) h
    rw [component_completedWheeling, component_completedWheeling] at h1
    exact (wheeling k).1.1 h1
  · have h : ∀ d, ∃ a : OpenSpace k,
        symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (wheelingMap k () (Or.inl rfl) a) = component _ d y :=
      fun d => (wheeling k).1.2 _
    choose a ha using h
    have hmem : ∀ d, a d ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d := fun d =>
      mem_degreePart_of_wheeling_mem k (by rw [ha d]; exact component_mem d y)
    refine ⟨GradedCompletion.mk _ fun d => ⟨a d, hmem d⟩, ?_⟩
    ext d
    rw [component_completedWheeling, component_mk, ha]

/-- The Wheeling theorem for series: `Υ` is an isomorphism of algebras from the completed
algebra of open diagrams, with the disjoint union, onto the completed algebra of diagrams on a
circle, with the connected sum. -/
theorem exists_algEquiv_eq_completedWheeling :
    ∃ e : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) ≃ₐ[k]
        GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)),
      ∀ x, e x = completedWheeling k x :=
  ⟨AlgEquiv.ofBijective
      (AlgHom.ofLinearMap (completedWheeling k) (completedWheeling_one k)
        (completedWheeling_mul k))
      (completedWheeling_bijective k), fun _ => rfl⟩

/-- A series of open diagrams has no terms of degree below `n` exactly when its image under
`Υ` has none. -/
theorem completedWheeling_mem_degreeGE_iff {n : ℕ}
    {x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))} :
    completedWheeling k x ∈ degreeGE _ n ↔ x ∈ degreeGE _ n := by
  rw [mem_degreeGE, mem_degreeGE]
  refine forall₂_congr fun d _ => ?_
  rw [component_completedWheeling]
  exact ⟨fun h => (wheeling k).1.1 (h.trans (by simp only [map_zero])),
    fun h => by rw [h, map_zero, map_zero]⟩

/-- `Υ` commutes with the exponential of a series without constant term. -/
theorem completedWheeling_exp
    {x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hx : component _ 0 x = 0) :
    completedWheeling k (GradedCompletion.exp x) = GradedCompletion.exp (completedWheeling k x) :=
  map_exp_of_filtered (completedWheeling_one k) (completedWheeling_mul k)
    (fun _ _ h => (completedWheeling_mem_degreeGE_iff k).mpr h) hx

/-! ### Values -/

/-- The strut goes to the chord: if the term of degree one of a series is the strut, then the
term of degree one of its image is the circle with one chord. -/
theorem component_one_completedWheeling
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (hx : component _ 1 x = of k _ strut) :
    component _ 1 (completedWheeling k x) = of k _ strut := by
  rw [component_completedWheeling, hx, wheelingMap_of_strut, symmetrizationAt_of_strut]

/-- Two struts go to two chords side by side: if the term of degree two of a series is the
disjoint union of two struts, then the term of degree two of its image is the connected sum of
two chords. Here `∂_Ω` adds a sixth of the wheel with two spokes to the two struts, and this
makes up for the crossing chords among the orders of the four legs. -/
theorem component_two_completedWheeling
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (hx : component _ 2 x = (of k _ strut : OpenSpace k) * of k _ strut) :
    component _ 2 (completedWheeling k x) = (of k _ strut : ClosedSpace k) * of k _ strut := by
  rw [component_completedWheeling, hx, OpenSpace.of_strut_mul_of_strut,
    symmetrizationAt_wheelingMap_of_parallelChords, ClosedSpace.of_strut_mul_of_strut]

/-- The wheel with two spokes goes to twice the difference of two chords side by side and two
crossing chords. -/
theorem component_two_completedWheeling_of_wheel
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (hx : component _ 2 x = wheel k 2) :
    component _ 2 (completedWheeling k x)
      = (2 : k) • (of k (fun _ : Unit => SiteKind.circle) parallelChords
          - of k (fun _ : Unit => SiteKind.circle) crossedChords) := by
  rw [component_completedWheeling, hx, wheelingMap_wheel_two, symmetrizationAt_wheel_two]

/-- The symmetrization map alone is not the Wheeling map: on the series whose only term is two
struts, the first gives two thirds of two chords side by side plus one third of two crossing
chords, and the second gives two chords side by side. -/
theorem completedWheeling_ne_completedSymmetrization :
    completedWheeling k ≠ completedSymmetrization k := by
  intro h
  have h1 := congrArg (fun f => component _ 2 (f (ofHomogeneous _ 2
    ⟨of k (fun _ : Unit => SiteKind.asterisk) parallelChords,
      of_mem_degreePart k _ parallelChords⟩))) h
  simp only [component_completedWheeling, completedSymmetrization, component_mapL,
    component_ofHomogeneous_self, symmetrizationAt_wheelingMap_of_parallelChords,
    symmetrizationAt_of_parallelChords] at h1
  refine of_parallelChords_sub_of_crossedChords_ne_zero k ?_
  have h2 : (3 : k) • of k (fun _ : Unit => SiteKind.circle) parallelChords
      = (3 : k) • ((2 / 3 : k) • of k (fun _ : Unit => SiteKind.circle) parallelChords
        + (1 / 3 : k) • of k (fun _ : Unit => SiteKind.circle) crossedChords) :=
    congrArg _ h1
  rw [smul_add, smul_smul, smul_smul] at h2
  norm_num at h2
  have h3 : of k (fun _ : Unit => SiteKind.circle) parallelChords
      - of k (fun _ : Unit => SiteKind.circle) crossedChords
      = (3 : k) • of k (fun _ : Unit => SiteKind.circle) parallelChords
        - ((2 : k) • of k (fun _ : Unit => SiteKind.circle) parallelChords
          + of k (fun _ : Unit => SiteKind.circle) crossedChords) := by
    module
  rw [h3, sub_eq_zero]
  exact h2

end CompletedWheelingSanity

end Jacobi
