/-
Tests for the knot concordance group.
-/
import Canon.Knot.ConcordanceGroup
import Canon.Knot.FigureEight
import Canon.Knot.RasmussenInvariant
import Canon.Knot.Slice
import Canon.Knot.Standard
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Knot.ConcordanceGroup
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.ConcordanceSlice
import Canon.Lemmas.Knot.ConcordanceSum
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Lee.KnotValues

/-!
# Tests for `Knot.IsConcordanceGroup`

Throughout, `unknot.toSphere` is the unknot of the 3-sphere, and a knot of `ℝ³` is seen in the
3-sphere through `Knot.Link.toSphere`.

* The set of concordance classes of knots, with the map that sends a knot to its class, carries
  exactly one structure of abelian group that makes it a concordance group; so a concordance
  group exists, and any two are isomorphic by a unique isomorphism that respects the classes.
* In a concordance group the class of the unknot is zero, the class of the reversed mirror
  image of a knot is the negative of its class, isotopic knots have the same class, and the
  knots of class zero are slice.  The sum of the classes only depends on the classes.
* Values: the class of the right-handed trefoil has infinite order, so the group is infinite;
  the class of the figure-eight knot is its own negative; the square knots have class zero.
* Homomorphisms out of a concordance group are the concordance invariants that are additive
  under connected sum; Rasmussen's invariant is one.
* Non-examples: a constant map is not a class map; a class map followed by the inclusion into
  a larger group is not one; Rasmussen's invariant is not the class map of a concordance group
  structure on the integers.
-/

namespace Knot

open scoped Manifold
open Metric

variable {G : Type*} [AddCommGroup G]
  {c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G}
  {K K' K₁ K₂ K₁' K₂' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-! ### Existence and uniqueness -/

/-- **The set of concordance classes is the concordance group, in exactly one way.**  The
quotient of the set of knots of the 3-sphere by concordance, with the quotient map as class
map, is a concordance group for one and only one structure of abelian group: the one whose sum
is induced by the connected sum. -/
theorem existsUnique_addCommGroup_quotient :
    ∃! g : AddCommGroup (Quotient (⟨Concordant, concordant_equivalence⟩ :
        Setoid (Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1))),
      @IsConcordanceGroup _ g (Quotient.mk _) := by
  obtain ⟨G, i, c, h⟩ := exists_isConcordanceGroup
  let s : Setoid (Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :=
    ⟨Concordant, concordant_equivalence⟩
  have hinj : Function.Injective
      (Quotient.lift c fun K K' hr => (h.eq_iff_concordant K K').2 hr : Quotient s → G) := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ K =>
      induction y using Quotient.inductionOn with
      | _ K' => exact fun e => Quotient.sound ((h.eq_iff_concordant K K').1 e)
  have hsurj : Function.Surjective
      (Quotient.lift c fun K K' hr => (h.eq_iff_concordant K K').2 hr : Quotient s → G) := by
    intro g
    obtain ⟨K, rfl⟩ := h.surjective g
    exact ⟨Quotient.mk s K, rfl⟩
  let b : Quotient s ≃ G := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have hb : ∀ K, b (Quotient.mk s K) = c K := fun _ => rfl
  have hg : @IsConcordanceGroup _ b.addCommGroup (Quotient.mk s) := by
    let _ : AddCommGroup (Quotient s) := b.addCommGroup
    refine ⟨Quotient.mk_surjective, fun K K' => Quotient.eq, fun K₁ K₂ K hK => ?_⟩
    apply b.injective
    rw [Equiv.add_def, Equiv.apply_symm_apply, hb, hb, hb]
    exact h.map_connectedSum K₁ K₂ K hK
  refine ⟨b.addCommGroup, hg, fun g' hg' => AddCommGroup.ext ?_⟩
  funext x y
  induction x using Quotient.inductionOn with
  | _ K₁ =>
    induction y using Quotient.inductionOn with
    | _ K₂ =>
      obtain ⟨K, hK, -⟩ := h.exists_map_eq_add K₁ K₂
      exact (@IsConcordanceGroup.map_connectedSum _ g' _ hg' K₁ K₂ K hK).symm.trans
        (@IsConcordanceGroup.map_connectedSum _ b.addCommGroup _ hg K₁ K₂ K hK)

/-- **The concordance group exists.** -/
theorem isConcordanceGroup_exists :
    ∃ (G : Type) (_ : AddCommGroup G)
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      IsConcordanceGroup G c :=
  exists_isConcordanceGroup

/-- **The concordance group is unique.**  Two concordance groups are isomorphic by exactly one
isomorphism that carries the class of each knot to its class. -/
theorem isConcordanceGroup_unique (h : IsConcordanceGroup G c) {G' : Type*} [AddCommGroup G']
    {c' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G'}
    (h' : IsConcordanceGroup G' c') : ∃! e : G ≃+ G', ∀ K, e (c K) = c' K :=
  h.existsUnique_addEquiv h'

/-- A group that is isomorphic to a concordance group is one, with the class map carried
along. -/
theorem isConcordanceGroup_comp_addEquiv (h : IsConcordanceGroup G c) {G' : Type*}
    [AddCommGroup G'] (e : G ≃+ G') : IsConcordanceGroup G' fun K => e (c K) :=
  h.comp_addEquiv e

/-! ### The unit, the inverses and the sum -/

/-- **The class of the unknot is the zero of the group.** -/
theorem map_unknot_eq_zero (h : IsConcordanceGroup G c) : c unknot.toSphere = 0 :=
  h.map_unknot

/-- **The inverse of a class is the class of the reversed mirror image.** -/
theorem map_mirror_reverse_eq_neg (h : IsConcordanceGroup G c)
    (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    c k.mirror.reverse.toSphere = -c k.toSphere :=
  h.map_mirror_reverse k

/-- Isotopic knots have the same class. -/
theorem map_eq_of_isotopicB (h : IsConcordanceGroup G c) (hi : K.IsotopicB K') : c K = c K' :=
  h.map_eq_of_isotopic hi

/-- The knots of class zero are the knots that are concordant to the unknot. -/
theorem map_eq_zero_iff_concordant_unknot (h : IsConcordanceGroup G c) :
    c K = 0 ↔ Concordant K unknot.toSphere :=
  h.map_eq_zero_iff

/-- A knot of class zero is slice: its slice genus is zero. -/
theorem sliceGenus_eq_zero_of_map_eq_zero (h : IsConcordanceGroup G c) (hK : c K = 0) :
    sliceGenus K = 0 :=
  (h.map_eq_zero_iff.1 hK).sliceGenus_eq_zero

/-- **The sum is well defined on classes.**  If `K₁`, `K₁'` have the same class and `K₂`,
`K₂'` have the same class, then every connected sum of `K₁` and `K₂` is concordant to every
connected sum of `K₁'` and `K₂'`. -/
theorem concordant_of_map_eq (h : IsConcordanceGroup G c) (h₁ : c K₁ = c K₁')
    (h₂ : c K₂ = c K₂') (hK : IsSphereConnectedSum K₁ K₂ K)
    (hK' : IsSphereConnectedSum K₁' K₂' K') : Concordant K K' := by
  rw [← h.eq_iff_concordant, h.map_connectedSum _ _ _ hK, h.map_connectedSum _ _ _ hK', h₁, h₂]

/-- Every two classes have a sum that is the class of a connected sum of representatives. -/
theorem exists_isSphereConnectedSum_map_eq_add (h : IsConcordanceGroup G c)
    (K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ K, IsSphereConnectedSum K₁ K₂ K ∧ c K = c K₁ + c K₂ :=
  h.exists_map_eq_add K₁ K₂

/-! ### Values -/

/-- No nonzero multiple of the class of the right-handed trefoil is zero.  The trefoil is the
torus knot `T(3, 2)`, on which Rasmussen's invariant is `2`. -/
theorem nsmul_map_rightTrefoil_ne_zero (h : IsConcordanceGroup G c) {n : ℕ} (hn : n ≠ 0) :
    n • c rightTrefoil.toSphere ≠ 0 := by
  rw [h.map_eq_of_isotopic (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide))]
  exact h.nsmul_map_torusKnot_three_two_ne_zero _ hn

/-- The class of the right-handed trefoil is not zero. -/
theorem map_rightTrefoil_ne_zero (h : IsConcordanceGroup G c) :
    c rightTrefoil.toSphere ≠ 0 := by
  have h1 := nsmul_map_rightTrefoil_ne_zero h (n := 1) one_ne_zero
  rwa [one_nsmul] at h1

/-- **The trefoil has infinite order in the concordance group.** -/
theorem addOrderOf_map_rightTrefoil (h : IsConcordanceGroup G c) :
    addOrderOf (c rightTrefoil.toSphere) = 0 := by
  rw [addOrderOf_eq_zero_iff']
  exact fun n hn => nsmul_map_rightTrefoil_ne_zero h hn.ne'

/-- **The concordance group is infinite.** -/
theorem infinite_of_isConcordanceGroup (h : IsConcordanceGroup G c) : Infinite G :=
  Infinite.of_injective (fun n : ℕ => n • c rightTrefoil.toSphere) fun m n hmn => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · refine nsmul_map_rightTrefoil_ne_zero h (n := n - m) (by omega) ?_
      have e : (n - m) • c rightTrefoil.toSphere + m • c rightTrefoil.toSphere =
          n • c rightTrefoil.toSphere := by
        rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
      exact add_eq_right.1 (e.trans hmn.symm)
    · refine nsmul_map_rightTrefoil_ne_zero h (n := m - n) (by omega) ?_
      have e : (m - n) • c rightTrefoil.toSphere + n • c rightTrefoil.toSphere =
          m • c rightTrefoil.toSphere := by
        rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
      exact add_eq_right.1 (e.trans hmn)

/-- **The class of the figure-eight knot is its own negative**: the knot is isotopic to its
reversed mirror image, so twice its class is zero. -/
theorem map_figureEight_add_self (h : IsConcordanceGroup G c) :
    c figureEight.toSphere + c figureEight.toSphere = 0 := by
  have e := h.map_mirror_reverse figureEight
  rw [← h.map_eq_of_isotopic
    (Link.isotopic_toSphere_iff.2 figureEight_isotopic_mirror_reverse)] at e
  exact add_eq_zero_iff_eq_neg.2 e

/-- **The square knots have class zero**: every connected sum of the left-handed and the
right-handed trefoil is sent to zero, although the summands are not. -/
theorem map_squareKnot (h : IsConcordanceGroup G c)
    (J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hJ : IsConnectedSum leftTrefoil rightTrefoil J) : c J.toSphere = 0 := by
  have e := h.map_connectedSum _ _ _
    ⟨leftTrefoil, rightTrefoil, J, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
      Link.IsotopicB.refl _, hJ⟩
  have e' : c rightTrefoil.toSphere = c leftTrefoil.mirror.reverse.toSphere :=
    h.map_eq_of_isotopic (Link.isotopic_toSphere_iff.2 rightTrefoil_isotopic_reverse)
  rw [e, e', h.map_mirror_reverse leftTrefoil]
  exact add_neg_cancel _

/-! ### Homomorphisms out of the concordance group -/

/-- **Concordance invariants that are additive under connected sum are the homomorphisms of the
concordance group.**  A map from the knots to an abelian group that takes the same value on
concordant knots and is additive under connected sum factors through the class map by exactly
one homomorphism. -/
theorem existsUnique_addMonoidHom_of_concordance_invariant (h : IsConcordanceGroup G c)
    {A : Type*} [AddCommGroup A]
    (f : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A)
    (hf : ∀ K K', Concordant K K' → f K = f K')
    (hadd : ∀ K₁ K₂ K, IsSphereConnectedSum K₁ K₂ K → f K = f K₁ + f K₂) :
    ∃! φ : G →+ A, ∀ K, φ (c K) = f K :=
  h.existsUnique_addMonoidHom f hf hadd

/-- **Rasmussen's invariant is a homomorphism from the concordance group to the integers.** -/
theorem exists_addMonoidHom_map_eq_rasmussenInvariant (h : IsConcordanceGroup G c) :
    ∃ φ : G →+ ℤ, ∀ K, φ (c K) = rasmussenInvariant K :=
  h.exists_addMonoidHom_rasmussenInvariant

/-! ### Non-examples -/

/-- A constant map is not the class map of a concordance group: the trefoil and the unknot have
different classes. -/
theorem not_isConcordanceGroup_const (g : G) :
    ¬ IsConcordanceGroup G fun _ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 => g :=
  fun h => map_rightTrefoil_ne_zero h h.map_unknot

/-- A class map followed by the inclusion of the group into its product with the integers is
not a class map: the product has elements that are not classes of knots. -/
theorem not_isConcordanceGroup_prod_int
    (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G) :
    ¬ IsConcordanceGroup (G × ℤ) fun K => (c K, (0 : ℤ)) := fun h => by
  obtain ⟨K, hK⟩ := h.surjective (0, 1)
  exact zero_ne_one (congrArg Prod.snd hK)

/-- Rasmussen's invariant is not the class map of a concordance group structure on the
integers: its values are even. -/
theorem not_isConcordanceGroup_rasmussenInvariant :
    ¬ IsConcordanceGroup ℤ rasmussenInvariant := fun h => by
  obtain ⟨K, hK⟩ := h.surjective 1
  have he := rasmussenInvariant_even K
  rw [hK] at he
  exact absurd he (by decide)

end Knot
