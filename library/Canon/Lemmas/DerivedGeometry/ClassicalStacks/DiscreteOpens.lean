import Canon.Lemmas.DerivedGeometry.ClassicalStacks.DiscreteBasicOpens
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.DiscretePoints
import Canon.Lemmas.InfinityCat.PartLocality

/-!
# Schemes covered by spectra of discrete algebras are classical stacks

Let a derived stack be covered by affine Zariski opens with discrete algebras.  Then it is the
universal derived stack under its points over ordinary algebras.  For maps to a derived stack are
determined by their values on these points, first on the basic opens of the cover, then on their
unions, which are the opens contained in a member of the cover, and then on the union of these.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, chapter 2, 3.3.8.

## Main results

* `DerivedGeometry.isUniversalMapTo_classicalPointsInclusion_of_cover`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open SSet hiding fullSubcomplex

noncomputable section

namespace DerivedGeometry

open animatedAlgebras LeftLocalization

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A Zariski open inside an affine open with a discrete algebra is determined by its points over
discrete algebras, as the basic opens inside it cover it. -/
theorem isDeterminedByDiscretePoints_of_subset {X : SSet.{u + 1}} {p : X ⟶ animatedAlgebras k}
    (hp : leftFibrations p) {W : Over (animatedAlgebras k)} (hW : IsDerivedStack W)
    {P : Set (X _⦋0⦌)} (hP : IsZariskiOpen (piZero k) p P) {y : X _⦋0⦌}
    {hy : y ∈ (fullSubcomplex X P).obj (op ⦋0⦌)}
    (hinit : IsStronglyInitial (X := (fullSubcomplex X P : SSet.{u + 1})) ⟨y, hy⟩)
    (ht : IsTruncated 0 (p.app _ y)) {Q : Set (X _⦋0⦌)} (hQ : IsZariskiOpen (piZero k) p Q)
    (hQP : Q ⊆ P) : IsDeterminedByDiscretePoints p W Q := by
  have := animatedAlgebras.quasicategory k
  let S : Set (Set (X _⦋0⦌)) := {V | V ⊆ Q ∧ ∃ f, V = basicPoints (piZero k) p y f}
  have hS : ∀ V ∈ S, IsZariskiOpen (piZero k) p V := by
    rintro _ ⟨-, f, rfl⟩
    have := hp.innerFibration
    have := quasicategory_of_innerFibration p
    exact isZariskiOpen_basicPoints hP hinit (Prestack.exists_isPointLocalisation
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (Y := ⟨Over.mk p, hp⟩)) f
  refine isDeterminedByDiscretePoints_of_cover hp hW hS hQ (Set.sUnion_subset fun V hV => hV.1)
    (fun x hx hfield => ?_) (restricts_sUnion hW.1 p
      (fun V hV a b e => (hS V hV).mem_of_edge e) ?_ ?_)
  · obtain ⟨U, hU⟩ := hQ y
    obtain ⟨e⟩ := nonempty_edge_of_mem hinit (hQP hx)
    have := hfield.nontrivial
    let q : PrimeSpectrum (pointRing (piZero k) p x) := ⟨⊥, by
      let := hfield.toField
      exact Ideal.isPrime_bot⟩
    obtain ⟨_, ⟨f, rfl⟩, hf, hfU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        ((hU x e).1 hx ⟨q, rfl⟩) U.isOpen
    refine ⟨basicPoints (piZero k) p y f, ⟨fun z ⟨g, hg⟩ => (hU z g).2
      (((range_comap_subset_basicOpen_iff _ f).2 hg).trans hfU), f, rfl⟩, e, ?_⟩
    obtain ⟨c, hc⟩ := hfield.mul_inv_cancel (a := (pointMap (piZero k) p e).hom f) fun h => hf h
    exact IsUnit.of_mul_eq_one c hc
  · rintro _ ⟨hV, f, rfl⟩ _ ⟨-, g, rfl⟩
    exact ⟨Set.inter_subset_left.trans hV, f * g, (basicPoints_mul hinit hP f g).symm⟩
  · rintro _ ⟨-, f, rfl⟩
    obtain ⟨z, hz, hzi, hzt⟩ := exists_isStronglyInitial_basicPoints_isTruncated hp hP hinit ht f
    exact isDeterminedByDiscretePoints_of_isStronglyInitial hp hW.1
      (mem_basicPoints_of_edge hinit hP) hzi hzt

/-- **Classical schemes.**  A derived stack covered by affine opens with discrete algebras is the
universal derived stack under its points over ordinary algebras. -/
theorem isUniversalMapTo_classicalPointsInclusion_of_cover {Y : Prestack k}
    (hY : IsDerivedStack Y.obj) {ι : Type*} {y : ι → Y.points _⦋0⦌}
    (hy : ∀ i, Prestack.IsAffineOpenPoint Y (y i))
    (hc : ∀ x, IsField (pointRing (piZero k) Y.proj x) → ∃ i, Nonempty (Edge (y i) x))
    (ht : ∀ i, IsTruncated 0 (Y.proj.app _ (y i))) :
    IsUniversalMapTo IsDerivedStack (classicalPointsInclusion Y.obj) := by
  have := animatedAlgebras.quasicategory k
  choose P hP hyP hinit using hy
  refine ⟨Y.property, hY, fun W hW hW' => ?_⟩
  let S : Set (Set (Y.points _⦋0⦌)) := {V | IsZariskiOpen (piZero k) Y.proj V ∧ ∃ i, V ⊆ P i}
  have hS : IsDeterminedByDiscretePoints Y.proj W (⋃₀ S) :=
    restricts_sUnion hW _ (fun V hV a b e => hV.1.mem_of_edge e)
      (fun V hV V' hV' => ⟨hV.1.inter hV'.1, hV.2.imp fun i hi => Set.inter_subset_left.trans hi⟩)
      fun V ⟨hV, i, hi⟩ => isDeterminedByDiscretePoints_of_subset Y.property hW' (hP i) (hinit i)
        (ht i) hV hi
  have huniv : IsZariskiOpen (piZero k) Y.proj Set.univ :=
    fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩
  have h := isDeterminedByDiscretePoints_of_cover Y.property hW' (fun V hV => hV.1) huniv
    (Set.subset_univ _) (fun x _ hx => ?_) hS
  · exact (isLocalAlong_classicalPointsInclusion_iff Y.property hW).2
      (isLocalOver_preimage_discretePart (f := (fullSubcomplex Y.points Set.univ).ι) Y.property
        (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
          (leftFibrations_fullSubcomplex_ι _ fun _ _ => trivial) Y.property)
        (fun V hV => isLocalAlong_of_restricts hV.1 (restricts_subι_of_univ _ fun _ => trivial)) hW'
        ((isDeterminedByDiscretePoints_iff hW _).1 h))
  · obtain ⟨i, ⟨e⟩⟩ := hc x hx
    exact ⟨P i, ⟨hP i, i, subset_rfl⟩,
      (hP i).mem_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 (hyP i))⟩

end DerivedGeometry

end
