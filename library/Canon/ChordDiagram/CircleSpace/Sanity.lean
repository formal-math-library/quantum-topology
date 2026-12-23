/-
Tests for `Canon.ChordDiagram.CircleSpace`: the graded space of chord diagrams on a circle.
-/
import Canon.ChordDiagram.CircleSpace
import Canon.ChordDiagram.Space.Sanity
import Canon.Lemmas.ChordDiagram.DegreeSmall
import Canon.Lemmas.ChordDiagram.DegreeFour
import Canon.Lemmas.ChordDiagram.FramedSpace

/-!
# Tests for the graded space of chord diagrams on a circle

* The quotient: the classes of the chord diagrams span the space; they satisfy the four-term
  relations, for instance the two relations among the diagrams with three chords; and a function
  of chord diagrams with values in a module extends to exactly one linear map on the space as soon
  as it satisfies the four-term relations. No class of a diagram is zero, and the two diagrams with
  two chords have different classes, although the first of them has an isolated chord.
* The grading: the space is the direct sum of its parts; the class of a diagram with `m` chords
  lies in the part of degree `m` and in no other part; the parts of degree `0` to `4` are free of
  ranks `1`, `1`, `2`, `3`, `6`.
* The link with the spaces of chord diagrams on any number of circles and with the space of the
  chord diagrams of one order.
-/

namespace ChordDiagram

namespace CircleSpaceSanity

open SpaceSanity

variable (F : Type*) [CommRing F]

/-! ### The quotient -/

/-- The classes of the chord diagrams span the space `𝒜ᶜ`. -/
theorem span_range_of : Submodule.span F (Set.range (CircleSpace.of F)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := Space.mkQ_surjective F x
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | single D r =>
    have h1 : Space.mkQ F 1 (Finsupp.single D r) = r • CircleSpace.of F D := by
      rw [CircleSpace.of, Space.of_eq_mkQ, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, rfl⟩)

/-- The four-term relation: let the word `w` name the chord `b` once and every other chord
twice, and let `i₁ ≠ i₂` be the two places at which it names the chord `a`. The four diagrams in
which the missing foot of `b` stands just before and just after the first foot of `a`, and just
before and just after the second foot of `a`, have classes with alternating sum zero. -/
theorem of_sub_of_add_of_sub_of (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
    (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAfter w 0 i₁ b))
    (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAfter w 0 i₂ b))
    (ha₁ : (w 0)[i₁]? = some a) (ha₂ : (w 0)[i₂]? = some a) (hne : i₁ ≠ i₂) :
    CircleSpace.of F (OnCircles.mk _ h₁) - CircleSpace.of F (OnCircles.mk _ h₂)
      + CircleSpace.of F (OnCircles.mk _ h₃) - CircleSpace.of F (OnCircles.mk _ h₄) = 0 :=
  Space.of_sub_of_add_of_sub_of F w a b 0 0 i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂
    fun h => hne (Prod.ext_iff.1 h).2

/-- A four-term relation among diagrams with three chords: the diagram of three chords side by
side and the diagram of three parallel chords have the same class. -/
theorem of_threeApart_eq_of_threeParallel :
    CircleSpace.of F (OnCircles.mk ![[0, 0, 1, 1, 2, 2]] (by decide)) =
      CircleSpace.of F (OnCircles.mk ![[0, 0, 1, 2, 2, 1]] (by decide)) :=
  of_three_parallel F

/-- A four-term relation among diagrams with three chords: the class of three chords that cross
pairwise is twice the class of a chord crossing two others minus the class of two crossing chords
with a chord aside. -/
theorem of_triangle_eq :
    CircleSpace.of F (OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide)) =
      (2 : F) • CircleSpace.of F (OnCircles.mk ![[0, 1, 0, 2, 1, 2]] (by decide)) -
        CircleSpace.of F (OnCircles.mk ![[0, 0, 1, 2, 1, 2]] (by decide)) :=
  of_triangle F

/-- The space `𝒜ᶜ` is the quotient by the four-term relations and by nothing more: a function
of chord diagrams with values in a module that satisfies the four-term relations extends to
exactly one linear map on `𝒜ᶜ`. -/
theorem existsUnique_linearMap {N : Type*} [AddCommGroup N] [Module F N] (g : OnCircles 1 → N)
    (h4 : ∀ (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
      (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAfter w 0 i₁ b))
      (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAfter w 0 i₂ b)),
      (w 0)[i₁]? = some a → (w 0)[i₂]? = some a → i₁ ≠ i₂ →
        g (OnCircles.mk _ h₁) - g (OnCircles.mk _ h₂) + g (OnCircles.mk _ h₃)
          - g (OnCircles.mk _ h₄) = 0) :
    ∃! φ : CircleSpace F →ₗ[F] N, ∀ D, φ (CircleSpace.of F D) = g D := by
  obtain ⟨φ, hφ⟩ := Space.exists_linearMap_of_diagram F g
    fun w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne => by
      obtain rfl : c₁ = 0 := Subsingleton.elim _ _
      obtain rfl : c₂ = 0 := Subsingleton.elim _ _
      exact h4 w a b i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ fun h => hne (by rw [h])
  exact ⟨φ, hφ, fun ψ hψ => Space.hom_ext fun D => (hψ D).trans (hφ D).symm⟩

/-- Over a ring that is not zero no chord diagram has class zero. -/
theorem of_ne_zero [Nontrivial F] (D : OnCircles 1) : CircleSpace.of F D ≠ 0 := by
  intro h
  have h1 := congrArg (Space.orderCount F 1 D.order) h
  rw [CircleSpace.of, Space.orderCount_of, if_pos rfl, map_zero] at h1
  exact one_ne_zero h1

/-- The class of the diagram with one chord is not zero, although the chord is isolated: the
diagrams with an isolated chord are not divided out. -/
theorem of_oneChord_ne_zero [Nontrivial F] :
    CircleSpace.of F (OnCircles.mk ![[0, 0]] (by decide)) ≠ 0 :=
  of_ne_zero F _

/-- The diagram with one chord and the diagram with two chords side by side have different
classes, although both have an isolated chord. -/
theorem of_oneChord_ne_of_twoApart [Nontrivial F] :
    CircleSpace.of F (OnCircles.mk ![[0, 0]] (by decide)) ≠
      CircleSpace.of F (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) := by
  intro h
  have h1 := congrArg (Space.orderCount F 1 1) h
  rw [CircleSpace.of, CircleSpace.of, Space.orderCount_of, Space.orderCount_of,
    if_pos (by decide), if_neg (by decide)] at h1
  exact one_ne_zero h1

/-- The two diagrams with two chords, side by side and crossing, have linearly independent
classes. -/
theorem linearIndependent_of_twoDiagram [Nontrivial F] :
    LinearIndependent F ![CircleSpace.of F (OnCircles.mk ![[0, 0, 1, 1]] (by decide)),
      CircleSpace.of F (OnCircles.mk ![[0, 1, 0, 1]] (by decide))] := by
  have e0 : OnCircles.mk ![[0, 0, 1, 1]] (by decide) = twoDiagram 0 := by decide
  have e1 : OnCircles.mk ![[0, 1, 0, 1]] (by decide) = twoDiagram 1 := by decide
  rw [e0, e1]
  convert Space.linearIndependent_twoDiagram F using 1
  funext i
  fin_cases i <;> rfl

/-! ### The grading -/

/-- The space `𝒜ᶜ` is the direct sum of its parts of degree `m`. -/
theorem isInternal_degree : DirectSum.IsInternal (CircleSpace.degree F) :=
  SpaceSanity.isInternal_degree F 1

/-- The class of a chord diagram with `m` chords lies in the part of degree `m`. -/
theorem of_mem_degree (D : OnCircles 1) : CircleSpace.of F D ∈ CircleSpace.degree F D.order :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- Over a ring that is not zero the class of a chord diagram with `m` chords lies in no part of
another degree. -/
theorem of_notMem_degree [Nontrivial F] (D : OnCircles 1) {m : ℕ} (h : D.order ≠ m) :
    CircleSpace.of F D ∉ CircleSpace.degree F m := by
  intro hD
  have hle : CircleSpace.degree F m ≤ LinearMap.ker (Space.orderCount F 1 D.order) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨E, hE, rfl⟩
    have hE' : E.order = m := hE
    rw [SetLike.mem_coe, LinearMap.mem_ker, CircleSpace.of, Space.orderCount_of,
      if_neg (by rw [hE']; exact fun h' => h h'.symm)]
  have h1 := LinearMap.mem_ker.1 (hle hD)
  rw [CircleSpace.of, Space.orderCount_of, if_pos rfl] at h1
  exact one_ne_zero h1

/-- The part of degree zero is free of rank one, spanned by the diagram without chords. -/
theorem finrank_degree_zero [Nontrivial F] : Module.finrank F (CircleSpace.degree F 0) = 1 :=
  Space.finrank_degree_zero F

/-- The part of degree one is free of rank one. -/
theorem finrank_degree_one [Nontrivial F] : Module.finrank F (CircleSpace.degree F 1) = 1 :=
  Space.finrank_degree_one F

/-- The part of degree two is free of rank two. -/
theorem finrank_degree_two [Nontrivial F] : Module.finrank F (CircleSpace.degree F 2) = 2 :=
  Space.finrank_degree_two F

/-- The part of degree three is free of rank three: five diagrams and two independent four-term
relations. -/
theorem finrank_degree_three [Nontrivial F] : Module.finrank F (CircleSpace.degree F 3) = 3 :=
  Space.finrank_degree_three F

/-- The part of degree four is free of rank six. -/
theorem finrank_degree_four [Nontrivial F] : Module.finrank F (CircleSpace.degree F 4) = 6 :=
  Space.finrank_degree_four F

/-! ### Links -/

/-- The part of degree `m` is the part of degree `m` of the space of chord diagrams on one
circle. -/
theorem degree_eq_space_degree (m : ℕ) : CircleSpace.degree F m = Space.degree F 1 m :=
  rfl

/-- The part of degree `m` is the space of chord diagrams of order `m` modulo the four-term
relations of order `m`: there is a linear equivalence that sends the class of a diagram to its
class. -/
theorem exists_linearEquiv_framedSpace (m : ℕ) :
    ∃ e : FramedSpace F m ≃ₗ[F] CircleSpace.degree F m,
      ∀ D : {D : OnCircles 1 // D.order = m},
        (e (FramedSpace.of F m D) : CircleSpace F) = CircleSpace.of F D.1 :=
  ⟨FramedSpace.equivDegree F m, FramedSpace.coe_equivDegree_of F m⟩

end CircleSpaceSanity

end ChordDiagram
