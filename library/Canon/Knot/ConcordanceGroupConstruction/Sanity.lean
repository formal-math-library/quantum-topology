/-
Tests for the knot concordance group.
-/
import Canon.Knot.ConcordanceGroup
import Canon.Knot.ConcordanceGroupConstruction
import Canon.Knot.FigureEight
import Canon.Knot.RasmussenInvariant
import Canon.Knot.Slice
import Canon.Knot.Standard
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Knot.ConcordanceGroupConstruction
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.ConcordanceSlice
import Canon.Lemmas.Knot.ConcordanceSum
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Lee.KnotValues

/-!
# Tests for `Knot.ConcordanceGroup`

Throughout, `Knot.ConcordanceGroup.mk K` is the class of the knot `K` in the concordance group,
`unknot.toSphere` is the unknot of the 3-sphere, and a knot of `ℝ³` is seen in the 3-sphere
through `Knot.Link.toSphere`.

* The elements of the group are the concordance classes: every element is the class of a knot,
  and two knots have the same class exactly when they are concordant.  The set of concordance
  classes has a structure of abelian group in which the class of a connected sum is the sum of
  the classes, and with any such structure it is isomorphic to the group, class to class.
* The class of a connected sum is the sum of the classes, any two knots have a connected sum,
  and the sum of two classes only depends on the classes.  The class of the unknot is zero, the
  class of the reversed mirror image of a knot is the negative of its class, isotopic knots
  have the same class, and the knots of class zero are slice.
* Values: the class of the right-handed trefoil has infinite order, so the group is infinite;
  the class of the figure-eight knot is its own negative; the square knots have class zero,
  although the two trefoils do not.
* Homomorphisms out of the group are the concordance invariants that are additive under
  connected sum; Rasmussen's invariant is one, and it is not onto the integers.
* The group, with its class map, satisfies the predicate `Knot.IsConcordanceGroup`.
-/

namespace Knot

open scoped Manifold
open Metric

variable {K K' K₁ K₂ K₁' K₂' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-! ### The elements are the concordance classes -/

/-- **Every element of the group is the class of a knot.** -/
theorem forall_exists_eq_mk (x : ConcordanceGroup) : ∃ K, x = ConcordanceGroup.mk K :=
  ConcordanceGroup.exists_eq_mk x

/-- **Two knots have the same class exactly when they are concordant.** -/
theorem mk_eq_mk_iff_concordant :
    ConcordanceGroup.mk K = ConcordanceGroup.mk K' ↔ Concordant K K' :=
  ConcordanceGroup.mk_eq_mk_iff

/-- **The set of concordance classes is an abelian group under connected sum, and this group is
the concordance group.**  The set of concordance classes of knots has a structure of abelian
group in which the class of a connected sum is the sum of the classes, together with an
isomorphism onto the concordance group that carries the class of each knot to its class. -/
theorem exists_addCommGroup_quot_addEquiv :
    ∃ (_ : AddCommGroup
        (Quot (Concordant (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
      (e : Quot (Concordant (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃+
        ConcordanceGroup),
      (∀ K, e (Quot.mk _ K) = ConcordanceGroup.mk K) ∧
        ∀ K₁ K₂ K, IsSphereConnectedSum K₁ K₂ K →
          Quot.mk Concordant K = Quot.mk Concordant K₁ + Quot.mk Concordant K₂ := by
  have hinj : Function.Injective
      (Quot.lift ConcordanceGroup.mk fun K K' hr => ConcordanceGroup.mk_eq_of_concordant hr :
        Quot (Concordant (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
          ConcordanceGroup) := by
    intro x y
    induction x using Quot.ind with
    | _ K =>
      induction y using Quot.ind with
      | _ K' => exact fun e => Quot.sound (ConcordanceGroup.mk_eq_mk_iff.1 e)
  have hsurj : Function.Surjective
      (Quot.lift ConcordanceGroup.mk fun K K' hr => ConcordanceGroup.mk_eq_of_concordant hr :
        Quot (Concordant (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
          ConcordanceGroup) := by
    intro x
    obtain ⟨K, rfl⟩ := ConcordanceGroup.exists_eq_mk x
    exact ⟨Quot.mk _ K, rfl⟩
  let b : Quot (Concordant (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃
      ConcordanceGroup := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  refine ⟨b.addCommGroup, b.addEquiv, fun K => rfl, fun K₁ K₂ K hK => ?_⟩
  apply b.injective
  rw [Equiv.add_def, Equiv.apply_symm_apply]
  exact ConcordanceGroup.mk_eq_add hK

/-- **Any group structure on the set of concordance classes that the connected sum induces
gives the concordance group.**  If the set of concordance classes of knots is an abelian group
in which the class of a connected sum is the sum of the classes, then it is isomorphic to the
concordance group by an isomorphism that carries the class of each knot to its class. -/
theorem exists_addEquiv_of_quot_mk_eq_add
    [AddCommGroup (Quot (Concordant (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))]
    (h : ∀ K₁ K₂ K, IsSphereConnectedSum K₁ K₂ K →
      Quot.mk Concordant K = Quot.mk Concordant K₁ + Quot.mk Concordant K₂) :
    ∃ e : Quot (Concordant (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃+
        ConcordanceGroup, ∀ K, e (Quot.mk _ K) = ConcordanceGroup.mk K := by
  obtain ⟨φ, hφ, -⟩ := ConcordanceGroup.existsUnique_addMonoidHom
    (Quot.mk (Concordant (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (fun K K' hc => Quot.sound hc) h
  have hinj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨K, rfl⟩ := ConcordanceGroup.exists_eq_mk x
    obtain ⟨K', rfl⟩ := ConcordanceGroup.exists_eq_mk y
    rw [hφ K, hφ K'] at hxy
    exact ConcordanceGroup.mk_eq_of_concordant
      (concordant_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact hxy))
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using Quot.ind with
    | _ K => exact ⟨_, hφ K⟩
  refine ⟨(AddEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm, fun K => ?_⟩
  rw [AddEquiv.symm_apply_eq]
  exact (hφ K).symm

/-- **The constructed group is the group that `Knot.IsConcordanceGroup` describes**: the class
map is onto, two knots have the same class exactly when they are concordant, and the class of a
connected sum is the sum of the classes. -/
theorem isConcordanceGroup_concordanceGroup :
    IsConcordanceGroup ConcordanceGroup ConcordanceGroup.mk :=
  ConcordanceGroup.isConcordanceGroup_mk

/-! ### The sum, the unit and the inverses -/

/-- **The class of a connected sum is the sum of the classes.** -/
theorem mk_eq_add_of_isSphereConnectedSum (h : IsSphereConnectedSum K₁ K₂ K) :
    ConcordanceGroup.mk K = ConcordanceGroup.mk K₁ + ConcordanceGroup.mk K₂ :=
  ConcordanceGroup.mk_eq_add h

/-- Every two knots have a connected sum, so that the sum of two classes is the class of a
connected sum of representatives. -/
theorem exists_isSphereConnectedSum_mk_eq_add
    (K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ K, IsSphereConnectedSum K₁ K₂ K ∧
      ConcordanceGroup.mk K = ConcordanceGroup.mk K₁ + ConcordanceGroup.mk K₂ :=
  ConcordanceGroup.exists_mk_eq_add K₁ K₂

/-- **The sum is well defined on classes.**  If `K₁`, `K₁'` have the same class and `K₂`,
`K₂'` have the same class, then every connected sum of `K₁` and `K₂` is concordant to every
connected sum of `K₁'` and `K₂'`. -/
theorem concordant_of_mk_eq (h₁ : ConcordanceGroup.mk K₁ = ConcordanceGroup.mk K₁')
    (h₂ : ConcordanceGroup.mk K₂ = ConcordanceGroup.mk K₂') (hK : IsSphereConnectedSum K₁ K₂ K)
    (hK' : IsSphereConnectedSum K₁' K₂' K') : Concordant K K' := by
  rw [← mk_eq_mk_iff_concordant, mk_eq_add_of_isSphereConnectedSum hK,
    mk_eq_add_of_isSphereConnectedSum hK', h₁, h₂]

/-- **The class of the unknot is the zero of the group.** -/
theorem mk_unknot_eq_zero : ConcordanceGroup.mk unknot.toSphere = 0 :=
  ConcordanceGroup.mk_unknot

/-- **The inverse of a class is the class of the reversed mirror image.** -/
theorem mk_mirror_reverse_eq_neg (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ConcordanceGroup.mk k.mirror.reverse.toSphere = -ConcordanceGroup.mk k.toSphere :=
  ConcordanceGroup.mk_mirror_reverse k

/-- Isotopic knots have the same class. -/
theorem mk_eq_of_isotopicB (hi : K.IsotopicB K') :
    ConcordanceGroup.mk K = ConcordanceGroup.mk K' :=
  ConcordanceGroup.mk_eq_of_isotopic hi

/-- The knots of class zero are the knots that are concordant to the unknot. -/
theorem mk_eq_zero_iff_concordant_unknot :
    ConcordanceGroup.mk K = 0 ↔ Concordant K unknot.toSphere :=
  ConcordanceGroup.mk_eq_zero_iff

/-- A knot of class zero is slice: its slice genus is zero. -/
theorem sliceGenus_eq_zero_of_mk_eq_zero (hK : ConcordanceGroup.mk K = 0) : sliceGenus K = 0 :=
  (ConcordanceGroup.mk_eq_zero_iff.1 hK).sliceGenus_eq_zero

/-! ### Values -/

/-- No nonzero multiple of the class of the right-handed trefoil is zero.  The trefoil is the
torus knot `T(3, 2)`, on which Rasmussen's invariant is `2`. -/
theorem nsmul_mk_rightTrefoil_ne_zero {n : ℕ} (hn : n ≠ 0) :
    n • ConcordanceGroup.mk rightTrefoil.toSphere ≠ 0 := by
  have e : ConcordanceGroup.mk rightTrefoil.toSphere =
      ConcordanceGroup.mk (torusKnot 3 2 (by decide)) :=
    mk_eq_of_isotopicB (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide))
  rw [e]
  exact ConcordanceGroup.nsmul_mk_torusKnot_three_two_ne_zero _ hn

/-- The class of the right-handed trefoil is not zero: the trefoil is not concordant to the
unknot. -/
theorem mk_rightTrefoil_ne_zero : ConcordanceGroup.mk rightTrefoil.toSphere ≠ 0 := by
  have h1 := nsmul_mk_rightTrefoil_ne_zero (n := 1) one_ne_zero
  rwa [one_nsmul] at h1

/-- **The trefoil has infinite order in the concordance group.** -/
theorem addOrderOf_mk_rightTrefoil :
    addOrderOf (ConcordanceGroup.mk rightTrefoil.toSphere) = 0 := by
  rw [addOrderOf_eq_zero_iff']
  exact fun n hn => nsmul_mk_rightTrefoil_ne_zero hn.ne'

/-- **The concordance group is infinite.** -/
theorem infinite_concordanceGroup : Infinite ConcordanceGroup :=
  Infinite.of_injective (fun n : ℕ => n • ConcordanceGroup.mk rightTrefoil.toSphere)
    fun m n hmn => by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · refine nsmul_mk_rightTrefoil_ne_zero (n := n - m) (by omega) ?_
        have e : (n - m) • ConcordanceGroup.mk rightTrefoil.toSphere +
            m • ConcordanceGroup.mk rightTrefoil.toSphere =
            n • ConcordanceGroup.mk rightTrefoil.toSphere := by
          rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
        exact add_eq_right.1 (e.trans hmn.symm)
      · refine nsmul_mk_rightTrefoil_ne_zero (n := m - n) (by omega) ?_
        have e : (m - n) • ConcordanceGroup.mk rightTrefoil.toSphere +
            n • ConcordanceGroup.mk rightTrefoil.toSphere =
            m • ConcordanceGroup.mk rightTrefoil.toSphere := by
          rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
        exact add_eq_right.1 (e.trans hmn)

/-- **The class of the figure-eight knot is its own negative**: the knot is isotopic to its
reversed mirror image, so twice its class is zero. -/
theorem mk_figureEight_add_self :
    ConcordanceGroup.mk figureEight.toSphere + ConcordanceGroup.mk figureEight.toSphere = 0 := by
  have e := mk_mirror_reverse_eq_neg figureEight
  rw [← mk_eq_of_isotopicB
    (Link.isotopic_toSphere_iff.2 figureEight_isotopic_mirror_reverse)] at e
  exact add_eq_zero_iff_eq_neg.2 e

/-- **The square knots have class zero**: every connected sum of the left-handed and the
right-handed trefoil has class zero. -/
theorem mk_squareKnot (J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hJ : IsConnectedSum leftTrefoil rightTrefoil J) : ConcordanceGroup.mk J.toSphere = 0 := by
  have e := mk_eq_add_of_isSphereConnectedSum
    ⟨leftTrefoil, rightTrefoil, J, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
      Link.IsotopicB.refl _, hJ⟩
  have e' : ConcordanceGroup.mk rightTrefoil.toSphere =
      ConcordanceGroup.mk leftTrefoil.mirror.reverse.toSphere :=
    mk_eq_of_isotopicB (Link.isotopic_toSphere_iff.2 rightTrefoil_isotopic_reverse)
  rw [e, e', mk_mirror_reverse_eq_neg leftTrefoil]
  exact add_neg_cancel _

/-- The class of the left-handed trefoil is the negative of the class of the right-handed
trefoil, and it is not zero either. -/
theorem mk_leftTrefoil_eq_neg :
    ConcordanceGroup.mk leftTrefoil.toSphere = -ConcordanceGroup.mk rightTrefoil.toSphere ∧
      ConcordanceGroup.mk leftTrefoil.toSphere ≠ 0 := by
  have e' : ConcordanceGroup.mk rightTrefoil.toSphere =
      ConcordanceGroup.mk leftTrefoil.mirror.reverse.toSphere :=
    mk_eq_of_isotopicB (Link.isotopic_toSphere_iff.2 rightTrefoil_isotopic_reverse)
  have e : ConcordanceGroup.mk leftTrefoil.toSphere =
      -ConcordanceGroup.mk rightTrefoil.toSphere := by
    rw [e', mk_mirror_reverse_eq_neg leftTrefoil, neg_neg]
  exact ⟨e, fun h0 => mk_rightTrefoil_ne_zero (by rw [← neg_eq_zero, ← e, h0])⟩

/-- The trefoil and the unknot have different classes. -/
theorem mk_rightTrefoil_ne_mk_unknot :
    ConcordanceGroup.mk rightTrefoil.toSphere ≠ ConcordanceGroup.mk unknot.toSphere := by
  rw [mk_unknot_eq_zero]
  exact mk_rightTrefoil_ne_zero

/-! ### Homomorphisms out of the concordance group -/

/-- **Concordance invariants that are additive under connected sum are the homomorphisms of the
concordance group.**  A map from the knots to an abelian group that takes the same value on
concordant knots and is additive under connected sum factors through the classes by exactly
one homomorphism. -/
theorem existsUnique_addMonoidHom_mk_eq {A : Type*} [AddCommGroup A]
    (f : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A)
    (hf : ∀ K K', Concordant K K' → f K = f K')
    (hadd : ∀ K₁ K₂ K, IsSphereConnectedSum K₁ K₂ K → f K = f K₁ + f K₂) :
    ∃! φ : ConcordanceGroup →+ A, ∀ K, φ (ConcordanceGroup.mk K) = f K :=
  ConcordanceGroup.existsUnique_addMonoidHom f hf hadd

/-- **Rasmussen's invariant is a homomorphism from the concordance group to the integers.** -/
theorem exists_addMonoidHom_mk_eq_rasmussenInvariant :
    ∃ φ : ConcordanceGroup →+ ℤ, ∀ K, φ (ConcordanceGroup.mk K) = rasmussenInvariant K :=
  ConcordanceGroup.exists_addMonoidHom_rasmussenInvariant

/-- The homomorphism that Rasmussen's invariant gives is not onto the integers: its values are
even. -/
theorem not_surjective_of_mk_eq_rasmussenInvariant (φ : ConcordanceGroup →+ ℤ)
    (hφ : ∀ K, φ (ConcordanceGroup.mk K) = rasmussenInvariant K) : ¬ Function.Surjective φ := by
  intro hs
  obtain ⟨x, hx⟩ := hs 1
  obtain ⟨K, rfl⟩ := forall_exists_eq_mk x
  have he := rasmussenInvariant_even K
  rw [← hφ K, hx] at he
  exact absurd he (by decide)

end Knot
