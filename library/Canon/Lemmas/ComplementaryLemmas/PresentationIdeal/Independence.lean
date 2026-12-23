import Canon.Lemmas.ComplementaryLemmas.PresentationIdeal.WordSubstitution
import Canon.Skein.CharacterVariety.Group
import Mathlib.RingTheory.Congruence.Hom

/-!
# The quotient by the ideal of a presentation depends only on the group

Two presentations of one group have the same ring of invariant matrices modulo the ideal of the
presentation: the words that express the generators of one presentation by those of the other are
substituted for the generic matrices.
-/

open MvPolynomial Matrix Skein Published3.CharacterVariety
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.PresentationIdeal

variable {R : Type*} [CommRing R] {n : ℕ} {I I' : Type*}
  {rels : Set (FreeGroup I)} {rels' : Set (FreeGroup I')}

/-- An invariant matrix of polynomials lies in the ideal of a presentation when its entries lie in
the ideal of the representation scheme. -/
theorem mem_presentationIdeal_iff {x : invariantMatrices R n I} :
    x ∈ presentationIdeal R n I rels ↔ ∀ j k, x.1 j k ∈ representationIdeal R n rels := by
  refine (TwoSidedIdeal.mem_ker _).trans ⟨fun h j k => ?_, fun h => Matrix.ext fun j k => ?_⟩
  · exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun h j) k)
  · exact Ideal.Quotient.eq_zero_iff_mem.2 (h j k)

/-- The value of a word at the generic matrices, as an invariant matrix. -/
def invariantWord (w : List (I × Bool)) : invariantMatrices R n I :=
  ⟨wordMatrix R n w, fun A => polyMatrixConjAction_wordMatrix A w⟩

/-- Substitution of words for the generic matrices, on invariant matrices. -/
def substituteInvariant (w : I → List (I' × Bool)) :
    invariantMatrices R n I →+* invariantMatrices R n I' :=
  ((substitute fun i => wordMatrix R n (w i)).mapMatrix.toRingHom.comp
    (invariantMatrices R n I).subtype).codRestrict (invariantMatrices R n I') fun x A =>
      polyMatrixConjAction_substitute (fun i => polyMatrixConjAction_wordMatrix A (w i)) (x.2 A)

/-- Substitution of words that represent the images of the generators under a homomorphism of groups
is a map of the quotients by the ideals of the presentations. -/
def quotientMap {w : I → List (I' × Bool)} (e : PresentedGroup rels →* PresentedGroup rels')
    (hw : ∀ i, PresentedGroup.mk rels' (FreeGroup.mk (w i)) = e (PresentedGroup.of i)) :
    (presentationIdeal R n I rels).ringCon.Quotient →+*
      (presentationIdeal R n I' rels').ringCon.Quotient :=
  (presentationIdeal R n I rels).ringCon.lift
    ((presentationIdeal R n I' rels').ringCon.mk'.comp (substituteInvariant w)) fun x y h => by
      refine (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 ?_)
      rw [← map_sub]
      exact mem_presentationIdeal_iff.2 fun j k => substitute_mem e hw
        (mem_presentationIdeal_iff.1 ((TwoSidedIdeal.rel_iff _ _ _).1 h) j k)

/-- Maps of the quotients that belong to inverse isomorphisms of groups are inverse. -/
theorem quotientMap_comp {w : I → List (I' × Bool)} {w' : I' → List (I × Bool)}
    (e : PresentedGroup rels ≃* PresentedGroup rels')
    (hw : ∀ i, PresentedGroup.mk rels' (FreeGroup.mk (w i)) = e (PresentedGroup.of i))
    (hw' : ∀ i, PresentedGroup.mk rels (FreeGroup.mk (w' i)) = e.symm (PresentedGroup.of i)) :
    (quotientMap (R := R) (n := n) e.symm.toMonoidHom hw').comp (quotientMap e.toMonoidHom hw) =
      RingHom.id _ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := RingCon.mk'_surjective _ x
  exact (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 (mem_presentationIdeal_iff.2 fun j k =>
    substitute_substitute_sub_mem e hw hw' (x.1 j k)))

/-- Every element of a presented group is the value of a word. -/
theorem exists_word (g : PresentedGroup rels) :
    ∃ w : List (I × Bool), PresentedGroup.mk rels (FreeGroup.mk w) = g := by
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective rels g
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  exact ⟨w, rfl⟩

/-- **The quotient by the ideal of a presentation depends only on the group.** An isomorphism of the
groups given by two presentations belongs to an isomorphism of the rings of invariant matrices
modulo the ideals of the presentations, which carries the value of a word at the generic matrices to
the value of every word that represents the image of the same element. -/
theorem exists_quotient_equiv (R : Type*) [CommRing R] (n : ℕ)
    (e : PresentedGroup rels ≃* PresentedGroup rels') :
    ∃ φ : (presentationIdeal R n I rels).ringCon.Quotient ≃+*
        (presentationIdeal R n I' rels').ringCon.Quotient,
      ∀ (w : List (I × Bool)) (w' : List (I' × Bool)),
        e (PresentedGroup.mk rels (FreeGroup.mk w)) = PresentedGroup.mk rels' (FreeGroup.mk w') →
          φ ((presentationIdeal R n I rels).ringCon.mk' (invariantWord w)) =
            (presentationIdeal R n I' rels').ringCon.mk' (invariantWord w') := by
  choose u hu using fun i => exists_word (e (PresentedGroup.of i))
  choose u' hu' using fun i => exists_word (e.symm (PresentedGroup.of i))
  refine ⟨RingEquiv.ofRingHom (quotientMap e.toMonoidHom hu) (quotientMap e.symm.toMonoidHom hu')
    (quotientMap_comp e.symm hu' hu) (quotientMap_comp e hu hu'), fun w w' h => ?_⟩
  refine (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 (mem_presentationIdeal_iff.2
    fun j k => ?_))
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h1 := map_evalAt_wordMatrix (k := R) (fun i => classRep (k := R) (n := n) rels'
    (PresentedGroup.mk rels' (FreeGroup.mk (u i)))) w
  have h2 : FreeGroup.lift (fun i => classRep (k := R) (n := n) rels'
      (PresentedGroup.mk rels' (FreeGroup.mk (u i)))) =
      ((classRep (k := R) rels').comp e.toMonoidHom).comp (PresentedGroup.mk rels) :=
    FreeGroup.ext_hom _ _ fun s => by
      rw [FreeGroup.lift_apply_of, hu]
      rfl
  rw [h2, ← mk_comp_substitute] at h1
  have h3 : (classRep (k := R) (n := n) rels').comp e.toMonoidHom
      (PresentedGroup.mk rels (FreeGroup.mk w)) =
        classRep rels' (PresentedGroup.mk rels' (FreeGroup.mk w')) := congrArg _ h
  rw [MonoidHom.comp_apply, h3, ← mapMatrix_mk_wordMatrix] at h1
  refine (map_sub (Ideal.Quotient.mk (representationIdeal R n rels')) _ _).trans (sub_eq_zero.2 ?_)
  exact congrFun (congrFun h1 j) k

end ComplementaryLemmas.PresentationIdeal
