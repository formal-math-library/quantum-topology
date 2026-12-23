/-
Tests for the wheeling map of the spaces of Jacobi diagrams for links with two components.
-/
import Canon.Jacobi.LinkWheeling
import Canon.Jacobi.CompletedWheeling
import Canon.Lemmas.Jacobi.Wheeling.LinkOfOpen
import Canon.Lemmas.Jacobi.Wheeling.TwoStruts
import Canon.Lemmas.Jacobi.Wheeling.WheelSites
import Canon.Lemmas.Jacobi.Wheeling.ModuleSites
import Canon.Lemmas.Jacobi.Wheeling.ModuleStrand
import Canon.Lemmas.Jacobi.Wheeling.ModuleContract
import Canon.Lemmas.Jacobi.StrandChords

/-!
# Tests for the wheeling map `Φ_x = χ_x ∘ (∂_Ω)_x`

* The map is the wheeling map of `B(x, y)` at the colour `x` followed by the symmetrization map
  that places the legs of colour `x` on the circle.
* The Wheeling theorem for these spaces: `Φ_x` is bijective and carries the disjoint union with
  an open diagram `b` at the colour `x` to the connected sum along the circle with the image of
  `b` under the wheeling map followed by the symmetrization map of one colour; for a term of a
  series of open diagrams this image is the term of the Wheeling map `Υ` of the completed
  algebras.
* One colour: on the open diagrams with all legs of the colour `x`, the map is the Wheeling map
  of one colour, term by term `Υ`.
* Values: a diagram with at most one leg of colour `x` is kept, so the empty diagram, the strut
  of colour `y` and the edge between the two colours are; the strut of colour `x` goes to the
  chord on the circle; two struts of colour `x` go to two chords side by side; a strut of
  colour `x` beside the edge between the two colours goes to the chord followed by that edge.
* The symmetrization map alone is not the wheeling map: on two struts of colour `x` the two
  differ.
-/

namespace Jacobi

namespace LinkWheelingSanity

open TangleSpace GradedCompletion SmallDiagram

variable (k : Type*) [Field k] [CharZero k]

/-! ### The composite -/

/-- Link: `Φ_x` applies the wheeling map at the colour `x = 0` and then the symmetrization map
that places the legs of colour `x` on the circle: the composite of the Wheeling theorem for the
diagrams of links with two components. -/
theorem linkWheeling_apply
    (u : TangleSpace k ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]) :
    linkWheeling k u
      = symmetrizationAt k (0 : Fin 2) ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
          ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
          (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
          (wheelingMap k (0 : Fin 2) (Or.inr rfl) u) :=
  rfl

/-! ### The Wheeling theorem for the diagrams of links -/

/-- `Φ_x` is bijective. -/
theorem linkWheeling_bijective : Function.Bijective (linkWheeling k) :=
  symmetrizationAt_comp_wheelingMap_bijective ⟨Or.inr rfl, rfl⟩ _
    (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)

/-- `Φ_x` carries the action of the open diagrams on `B(x, y)`, the disjoint union at the
colour `x`, to the action of the diagrams on a circle on `C(x | y)`, the connected sum along
the circle `x`: `Φ_x (b ⊔ u) = Φ b # Φ_x u`, where `Φ` is the wheeling map followed by the
symmetrization map, from open diagrams to diagrams on a circle. -/
theorem linkWheeling_union (b : OpenSpace k)
    (u : TangleSpace k ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]) :
    linkWheeling k (TangleSpace.union k _ (0 : Fin 2) (Or.inr rfl) b u)
      = TangleSpace.connSum k _ (0 : Fin 2) (Or.inr rfl)
          (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
            (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap k () (Or.inl rfl) b))
          (linkWheeling k u) := by
  have : Fact (∀ t : Fin 2, ![SiteKind.interval, SiteKind.asterisk] t = SiteKind.interval ∨
      ![SiteKind.interval, SiteKind.asterisk] t = SiteKind.asterisk) :=
    ⟨interval_asterisk_eq_interval_or_asterisk⟩
  exact symmetrizationAt_wheelingMap_union_of_interval
    (κ₀ := ![SiteKind.asterisk, SiteKind.circledAsterisk])
    (κ₁ := ![SiteKind.interval, SiteKind.circledAsterisk])
    (κ := ![SiteKind.circledAsterisk, SiteKind.circledAsterisk])
    (κ' := ![SiteKind.circle, SiteKind.circledAsterisk]) rfl rfl ⟨Or.inr rfl, rfl⟩
    (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
    (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
    (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
    (Fin.forall_fin_two.mpr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl rfl⟩)
    (fun b => symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (wheelingMap k () (Or.inl rfl) b))
    (symmetrizationAt_wheelingMap_union_of_sub_mem_linkRelators
      (κ₀ := ![SiteKind.asterisk, SiteKind.asterisk])
      (κ₁ := ![SiteKind.interval, SiteKind.asterisk])
      (κ₀' := ![SiteKind.asterisk, SiteKind.circledAsterisk])
      (κ₁' := ![SiteKind.interval, SiteKind.circledAsterisk]) (a := 0) (p := 1)
      isPartialInv_wheelStrandInv wheelKinds_strandReading rfl rfl
      (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩) rfl rfl
      (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
      (Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩)
      (Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩)
      rfl rfl wheelKinds_zero
      (symmetrizationAt_wheelingMap_union_sub_mem_linkRelators k wheelKinds
        ![SiteKind.asterisk, SiteKind.asterisk] ![SiteKind.interval, SiteKind.asterisk]
        isPartialInv_wheelColourInv isPartialInv_wheelStrandInv wheelKinds_colourReading
        wheelKinds_strandReading (x := 1) (y := 2) (a := 0) (q := 1) wheelKinds_one
        wheelKinds_two wheelKinds_four rfl rfl interval_asterisk_eq_asterisk_asterisk
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) strandReading_eq_colourReading rfl rfl
        (by decide)
        (fun d => component_kernel_mul_kernel_sub_mem wheelKinds_variable
          injective_wheelVariable wheelKinds_zero
          (isWheelMap_whPoly_of_nodup (e := 3) (ρ := 4) (t := 5) wheelKinds_variable
            wheelKinds_three wheelKinds_four wheelKinds_five nodup_wheelColours) d))) b u

/-- The same law for a term of a series of open diagrams: the factor on the circle is the term
of the same degree of the image of the series under the Wheeling map `Υ` of the completed
algebras. -/
theorem linkWheeling_union_component
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) (d : ℕ)
    (u : TangleSpace k ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]) :
    linkWheeling k (TangleSpace.union k _ (0 : Fin 2) (Or.inr rfl) (component _ d x) u)
      = TangleSpace.connSum k _ (0 : Fin 2) (Or.inr rfl)
          (component _ d (completedWheeling k x)) (linkWheeling k u) := by
  rw [linkWheeling_union, completedWheeling, LinearMap.comp_apply, completedSymmetrization,
    component_mapL, component_mapL]

/-! ### One colour -/

/-- On the open diagrams with all legs of the colour `x`, `Φ_x` is the wheeling map followed by
the symmetrization map of one colour, with values among the diagrams on the circle `x` without
legs of the colour `y`. -/
theorem linkWheeling_linkOfOpen (b : OpenSpace k) :
    linkWheeling k (linkOfOpen k 0 b)
      = circleOfClosed k
          (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
            (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap k () (Or.inl rfl) b)) := by
  rw [linkWheeling_apply, wheelingMap_linkOfOpen, symmetrizationAt_linkOfOpen]

/-- Link with the Wheeling map of the completed algebras: on a term of a series of open
diagrams, with all legs given the colour `x`, `Φ_x` is the term of the same degree of the image
of the series under `Υ`. -/
theorem linkWheeling_linkOfOpen_component
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) (d : ℕ) :
    linkWheeling k (linkOfOpen k 0 (component _ d x))
      = circleOfClosed k (component _ d (completedWheeling k x)) := by
  rw [linkWheeling_linkOfOpen, completedWheeling, LinearMap.comp_apply, completedSymmetrization,
    component_mapL, component_mapL]

/-! ### Values -/

/-- A diagram with at most one leg of the colour `x` is kept: no term of the wheels element
other than the empty diagram can be glued to it, and one leg has one place on the circle. -/
theorem linkWheeling_of_of_numLegs_le_one (D : TangleDiagram (Fin 2)) (hD : D.numLegs 0 ≤ 1) :
    linkWheeling k (of k _ D) = of k _ D := by
  rw [linkWheeling_apply, wheelingMap_of_of_numLegs_le_one _ _ D hD,
    symmetrizationAt_of_of_numLegs_le_two k ⟨Or.inr rfl, rfl⟩ _ D (hD.trans one_le_two)]

/-- The empty diagram is kept. -/
theorem linkWheeling_of_empty :
    linkWheeling k (of k _ (TangleDiagram.empty (Fin 2))) = of k _ (TangleDiagram.empty (Fin 2)) :=
  linkWheeling_of_of_numLegs_le_one k _ (Nat.zero_le 1)

/-- The strut with both legs of the colour `y` is kept: the wheels element acts through the
legs of colour `x` only. -/
theorem linkWheeling_of_strandChord_one_one :
    linkWheeling k (of k _ (strandChord (1 : Fin 2) 1)) = of k _ (strandChord (1 : Fin 2) 1) :=
  linkWheeling_of_of_numLegs_le_one k _ (by decide)

/-- The edge between the two colours goes to the edge from the circle `x` to a free leg of the
colour `y`. -/
theorem linkWheeling_of_strandChord_zero_one :
    linkWheeling k (of k _ (strandChord (0 : Fin 2) 1)) = of k _ (strandChord (0 : Fin 2) 1) :=
  linkWheeling_of_of_numLegs_le_one k _ (by decide)

/-- The strut of the colour `x` goes to the chord on the circle `x`. -/
theorem linkWheeling_linkOfOpen_strut :
    linkWheeling k (linkOfOpen k 0 (of k _ strut)) = circleOfClosed k (of k _ strut) := by
  rw [linkWheeling_linkOfOpen, wheelingMap_of_strut, symmetrizationAt_of_strut]

/-- Two struts of the colour `x` go to two chords side by side on the circle `x`, although the
orders of the four legs also give crossing chords: the wheeling map adds a sixth of the wheel
with two spokes. -/
theorem linkWheeling_linkOfOpen_parallelChords :
    linkWheeling k (linkOfOpen k 0 (of k _ parallelChords))
      = circleOfClosed k (of k _ parallelChords) := by
  rw [linkWheeling_linkOfOpen, symmetrizationAt_wheelingMap_of_parallelChords]

/-- A strut of the colour `x` beside the edge between the two colours goes to the chord on the
circle followed by the edge from the circle to a free leg of the colour `y`. -/
theorem linkWheeling_union_strut_strandChord :
    linkWheeling k (TangleSpace.union k _ (0 : Fin 2) (Or.inr rfl) (of k _ strut)
        (of k _ (strandChord (0 : Fin 2) 1)))
      = TangleSpace.connSum k _ (0 : Fin 2) (Or.inr rfl) (of k _ strut)
          (of k _ (strandChord (0 : Fin 2) 1)) := by
  rw [linkWheeling_union, linkWheeling_of_strandChord_zero_one, wheelingMap_of_strut,
    symmetrizationAt_of_strut]

/-- The symmetrization map alone is not the wheeling map `Φ_x`: on two struts of the colour `x`
it gives two thirds of two chords side by side plus one third of two crossing chords. -/
theorem linkWheeling_ne_symmetrizationAt :
    linkWheeling k
      ≠ symmetrizationAt k (0 : Fin 2) ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
          ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
          (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩) := by
  intro h
  have h1 := congrArg (fun f => f (linkOfOpen k 0 (of k _ parallelChords))) h
  simp only [linkWheeling_linkOfOpen_parallelChords, symmetrizationAt_linkOfOpen,
    symmetrizationAt_of_parallelChords] at h1
  have h2 := circleOfClosed_injective k h1
  refine of_parallelChords_sub_of_crossedChords_ne_zero k ?_
  have h3 : of k (fun _ : Unit => SiteKind.circle) parallelChords
      - of k (fun _ : Unit => SiteKind.circle) crossedChords
      = (3 : k) • (of k (fun _ : Unit => SiteKind.circle) parallelChords
        - ((2 / 3 : k) • of k (fun _ : Unit => SiteKind.circle) parallelChords
          + (1 / 3 : k) • of k (fun _ : Unit => SiteKind.circle) crossedChords)) := by
    rw [smul_sub, smul_add, smul_smul, smul_smul]
    norm_num
    module
  rw [h3, ← h2, sub_self, smul_zero]

end LinkWheelingSanity

end Jacobi
