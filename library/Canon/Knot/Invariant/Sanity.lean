import Canon.Knot.Invariant
import Canon.Knot.Standard
import Canon.Knot.Basic.Sanity
import Canon.Knot.CrossingNumber.Sanity
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Knot.LinkingIntegral

/-!
# Tests for `Knot.Link.Invariant`

* Two parametrized links have the same class exactly when they are equivalent, and every class
  is the class of a parametrized link; for knots the classes are the isotopy classes.
* The invariants are the functions of parametrized links that take the same value on equivalent
  links. In particular a knot invariant takes the same value on isotopic knots, it does not
  depend on the parametrization of an oriented knot, and a link invariant does not depend on the
  numbering of the components.
* Examples: the class of a knot is itself an invariant; the crossing number is an invariant with
  values in the natural numbers, with value `0` on the plane circle and `3` on the left trefoil,
  so these two knots have different classes.
* Non-examples: the starting point of a parametrized knot is not a knot invariant. Link
  invariants see the orientations: the Hopf link and the Hopf link with one component reversed
  have different classes. They do not see the numbering of the components, which an isotopy of
  parametrized links cannot always change.
-/

namespace Knot.Link.Invariant

open scoped Manifold ContDiff

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {S : Type u}

/-- Two parametrized links have the same class exactly when they are equivalent as oriented
links. -/
theorem mk_eq_mk_iff (L L' : Link I M n) : Class.mk L = Class.mk L' ↔ L.Equivalent L' :=
  equivalent_equivalence.quot_mk_eq_iff L L'

/-- Every class is the class of a parametrized link. -/
theorem exists_mk_eq (c : Class I M n) : ∃ L : Link I M n, Class.mk L = c :=
  Quot.exists_rep c

/-- For knots, the classes are the isotopy classes: two parametrized knots have the same class
exactly when they are isotopic. -/
theorem mk_eq_mk_iff_isotopic (K K' : Link I M 1) : Class.mk K = Class.mk K' ↔ K.IsotopicB K' :=
  (mk_eq_mk_iff K K').trans equivalent_iff_isotopic

/-- A knot invariant takes the same value on isotopic knots. -/
theorem apply_mk_eq_of_isotopic (f : Invariant I M 1 S) {K K' : Link I M 1}
    (h : K.IsotopicB K') : f (Class.mk K) = f (Class.mk K') :=
  congrArg f ((mk_eq_mk_iff_isotopic K K').2 h)

/-- A link invariant takes the same value on equivalent links. -/
theorem apply_mk_eq_of_equivalent (f : Invariant I M n S) {L L' : Link I M n}
    (h : L.Equivalent L') : f (Class.mk L) = f (Class.mk L') :=
  congrArg f ((mk_eq_mk_iff L L').2 h)

/-- A link invariant does not depend on the numbering of the components. -/
theorem apply_mk_reindex (f : Invariant I M n S) (L : Link I M n) (σ : Equiv.Perm (Fin n)) :
    f (Class.mk (L.reindex σ)) = f (Class.mk L) :=
  (apply_mk_eq_of_equivalent f (equivalent_reindex L σ)).symm

/-- An invariant is a function of oriented links: its value does not change under a change of
parameter by orientation-preserving diffeomorphisms of the circles. -/
theorem apply_mk_eq_of_reparam (f : Invariant I M n S) (L L' : Link I M n) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (h : ∀ i t, L' i t = L i (φ i t)) : f (Class.mk L) = f (Class.mk L') :=
  apply_mk_eq_of_equivalent f (isotopic_of_reparam φ hφ hpos hper h).equivalent

/-- Two invariants with the same values on all parametrized links are equal. -/
theorem ext_mk (f g : Invariant I M n S) (h : ∀ L : Link I M n, f (Class.mk L) = g (Class.mk L)) :
    f = g := by
  funext c
  obtain ⟨L, rfl⟩ := exists_mk_eq c
  exact h L

/-- The invariants with values in `S` are the functions that assign to each parametrized link
an element of `S` and take the same value on equivalent links. -/
def equivSubtype :
    Invariant I M n S ≃
      {v : Link I M n → S // ∀ L L' : Link I M n, L.Equivalent L' → v L = v L'} where
  toFun f := ⟨fun L => f (Class.mk L), fun _ _ h => apply_mk_eq_of_equivalent f h⟩
  invFun v := Quot.lift v.1 v.2
  left_inv _ := ext_mk _ _ fun _ => rfl
  right_inv _ := rfl

/-- The function of parametrized links that corresponds to an invariant is its value on the
classes. -/
theorem equivSubtype_apply (f : Invariant I M n S) (L : Link I M n) :
    (equivSubtype f).1 L = f (Class.mk L) :=
  rfl

/-- The invariant given by a function of parametrized links that takes the same value on
equivalent links has the values of that function. -/
theorem equivSubtype_symm_apply_mk (v : Link I M n → S)
    (hv : ∀ L L' : Link I M n, L.Equivalent L' → v L = v L') (L : Link I M n) :
    (equivSubtype.symm ⟨v, hv⟩ : Invariant I M n S) (Class.mk L) = v L :=
  rfl

/-- The class of a link is an invariant, with values in the set of classes. -/
def isotopyClass : Invariant I M n (Class I M n) :=
  fun c => c

/-- The class is a complete invariant: it takes the same value on two links only if they are
equivalent. -/
theorem isotopyClass_eq_iff (L L' : Link I M n) :
    (isotopyClass : Invariant I M n (Class I M n)) (Class.mk L) = isotopyClass (Class.mk L') ↔
      L.Equivalent L' :=
  mk_eq_mk_iff L L'

/-- Every invariant is a function of the class. -/
theorem eq_comp_isotopyClass (f : Invariant I M n S) :
    f = fun c => f ((isotopyClass : Invariant I M n (Class I M n)) c) :=
  rfl

end General

section Euclidean

/-- The crossing number, as an invariant of links in `ℝ³` with values in the natural numbers. -/
noncomputable def crossingNumber (n : ℕ) :
    Invariant 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n ℕ :=
  equivSubtype.symm ⟨Knot.crossingNumber, by
    rintro L L' ⟨σ, h⟩
    exact (crossingNumber_reindex L σ).symm.trans (crossingNumber_eq_of_isotopic h)⟩

/-- The value of the crossing number invariant on the class of a link is the least number of
crossings of a plane diagram of the link. -/
theorem crossingNumber_mk {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    crossingNumber n (Class.mk L) = Knot.crossingNumber L :=
  rfl

/-- The crossing number of the plane circle is `0`. -/
theorem crossingNumber_mk_unknot : crossingNumber 1 (Class.mk unknot) = 0 :=
  crossingNumber_unknot

/-- The crossing number of the left trefoil is `3`. -/
theorem crossingNumber_mk_leftTrefoil : crossingNumber 1 (Class.mk leftTrefoil) = 3 :=
  crossingNumber_leftTrefoil

/-- The crossing number tells the trefoil from the plane circle: the two knots have different
classes. -/
theorem mk_leftTrefoil_ne_mk_unknot : Class.mk leftTrefoil ≠ Class.mk unknot := fun h => by
  have h3 := crossingNumber_mk_leftTrefoil
  rw [h, crossingNumber_mk_unknot] at h3
  exact absurd h3 (by decide)

/-- An invariant need not be constant: there is a knot invariant with two different values. -/
theorem exists_apply_ne :
    ∃ (f : Invariant 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 ℕ)
      (K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      f (Class.mk K) ≠ f (Class.mk K') :=
  ⟨crossingNumber 1, leftTrefoil, unknot, by
    rw [crossingNumber_mk_leftTrefoil, crossingNumber_mk_unknot]
    decide⟩

/-- Non-example: the starting point of a parametrized knot is not a knot invariant, since a
translation of the plane circle is isotopic to it. -/
theorem not_exists_apply_mk_eq_start :
    ¬ ∃ f : Invariant 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
        (EuclideanSpace ℝ (Fin 3)),
      ∀ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        f (Class.mk K) = K 0 0 := by
  rintro ⟨f, hf⟩
  have h := apply_mk_eq_of_isotopic f (translate_isotopic unknot !₂[1, 0, 0])
  rw [hf, hf, translate_apply] at h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  simp at h0

/-- Link invariants see the orientations of the components: the Hopf link and the Hopf link with
its first component reversed have different classes. -/
theorem mk_reorient_hopfLink_ne_mk_hopfLink :
    Class.mk (hopfLink.reorient ![true, false]) ≠ Class.mk hopfLink := fun h =>
  not_equivalent_reorient_hopfLink ((mk_eq_mk_iff _ _).1 h)

/-- Link invariants do not see the numbering of the components, although isotopies of
parametrized links keep it: the link formed by the left trefoil and a distant round circle has
the same class after the exchange of its two labels, and no isotopy exchanges them. -/
theorem exists_mk_eq_mk_reindex_not_isotopic :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
      Class.mk L = Class.mk (L.reindex (Equiv.swap 0 1)) ∧
        ¬ L.IsotopicB (L.reindex (Equiv.swap 0 1)) := by
  obtain ⟨L, -, -, h, h'⟩ := Sanity.equivalent_not_isotopic
  exact ⟨L, (mk_eq_mk_iff _ _).2 h, h'⟩

/-- Link invariants see the orientations of the components: some invariant of links with two
components takes different values on the Hopf link and on the Hopf link with its first component
reversed. -/
theorem exists_apply_mk_reorient_hopfLink_ne :
    ∃ f : Invariant 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 Prop,
      f (Class.mk (hopfLink.reorient ![true, false])) ≠ f (Class.mk hopfLink) :=
  ⟨fun c => c = Class.mk hopfLink, fun h => mk_reorient_hopfLink_ne_mk_hopfLink (h.mpr rfl)⟩

/-- No invariant of links tells a link from the same link with its two labels exchanged, also
when no isotopy of parametrized links exchanges the labels, as for the left trefoil with a
distant round circle. -/
theorem exists_forall_apply_mk_reindex_eq_not_isotopic :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ f : Invariant 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 Prop,
        f (Class.mk (L.reindex (Equiv.swap 0 1))) = f (Class.mk L)) ∧
        ¬ L.IsotopicB (L.reindex (Equiv.swap 0 1)) := by
  obtain ⟨L, -, -, -, h'⟩ := Sanity.equivalent_not_isotopic
  exact ⟨L, fun f => apply_mk_reindex f L _, h'⟩

end Euclidean

end Knot.Link.Invariant
