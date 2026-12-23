import Canon.Lemmas.CategoryTheory.Triangulated.CompactGenerationAdjoint
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Canon.Lemmas.DerivedGeometry.ProperPushforward.PairingGeneration

/-!
# A pairing that is bijective at extended compact generators is bijective everywhere

Let `q` have a right adjoint that preserves coproducts and detects zero objects, as the pullback
along an affine map has.  Then it carries compact generators to compact generators, so a pairing
that is bijective at the shifts of their images, and whose functor `p` preserves coproducts, is
bijective at every object.

For a proper smooth `X` and an affine open `U` this is relative duality on `X × U`, from the
coherent sheaves as compact generators of the quasi-coherent sheaves on `X`.

## Main results

* `ProperPushforward.bijective_pairing_of_generators`: bijectivity at every object.
-/

universe w

open CategoryTheory Limits Pretriangulated
open CategoryTheory.Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace ProperPushforward

variable {R : Type*} [CommRing R] {X K P Q : Type*}
  [Category* X] [Category* K] [Category* P] [Category* Q]
  [Preadditive P] [Preadditive Q] [Linear R P] [Linear R Q]
  [HasShift P ℤ] [HasZeroObject P] [∀ n : ℤ, (shiftFunctor P n).Additive] [Pretriangulated P]
  [HasShift Q ℤ] [HasZeroObject Q] [∀ n : ℤ, (shiftFunctor Q n).Additive] [Pretriangulated Q]
  {q : X ⥤ P} {r : K ⥤ Q} {Γ : X ⥤ K} {p : P ⥤ Q} [p.Additive] [p.Linear R]
  [p.CommShift ℤ] [p.IsTriangulated]
  (bc : q ⋙ p ≅ Γ ⋙ r) {E : X} {I : K} (ε : Γ.obj E ⟶ I)

/-- The pairing is bijective at every object, if it is so at the shifts of the images of compact
generators under a pullback with conservative coproduct preserving right adjoint. -/
theorem bijective_pairing_of_generators [Preadditive X] [HasShift X ℤ] [HasCoproducts.{w} X]
    [HasCoproducts.{w} P] [LocallySmall.{w} P] [CategoryTheory.IsTriangulated P]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) p]
    [q.Additive] [q.CommShift ℤ] {q' : P ⥤ X} (adj : q ⊣ q') [q'.Additive]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) q']
    (hq' : ∀ M, IsZero (q'.obj M) → IsZero M) {κ : Type w} (G : κ → X)
    (hG : ∀ i (n : ℤ), factorsFiniteSums.{w} X ((G i)⟦n⟧))
    (hdet : ∀ a, (∀ i (n : ℤ) (f : (G i)⟦n⟧ ⟶ a), f = 0) → IsZero a)
    (hpair : ∀ i (n : ℤ), Function.Bijective (pairing (R := R) bc ε (q.obj ((G i)⟦n⟧))))
    (M : P) : Function.Bijective (pairing (R := R) bc ε M) := by
  have : ∀ J : Type w,
      (pairingBijective (R := R) bc ε).IsClosedUnderColimitsOfShape (Discrete J) :=
    fun J => isClosedUnderColimitsOfShape_pairingBijective bc ε (Discrete J)
  refine bijective_pairing_of_iso bc ε ((shiftFunctorZero P ℤ).app M) ?_
  refine CompactLocalizing.prop_of_compact_generators (pairingBijective (R := R) bc ε)
    (fun i => q.obj (G i)) (fun i n J Y f => ?_)
    (fun i n => bijective_pairing_of_iso bc ε ((q.commShiftIso n).app (G i)) (hpair i n))
    (fun N hN => hq' N (hdet _ fun i n f => ?_)) M 0
  · obtain ⟨s, hs⟩ := factorsFiniteSums_obj adj (hG i n) Y
      (((q.commShiftIso n).app (G i)).hom ≫ f)
    refine ⟨s, (cancel_epi ((q.commShiftIso n).app (G i)).hom).1 (hs.symm.trans ?_)⟩
    rw [CompactThick.sigmaRestrict, Preadditive.comp_sum, Preadditive.comp_sum]
    simp only [Category.assoc, Iso.app_hom]
    rfl
  · apply (adj.homEquiv _ _).symm.injective
    rw [Adjunction.homAddEquiv_symm_zero,
      ← cancel_epi ((q.commShiftIso n).app (G i)).inv]
    exact (hN i n _).trans comp_zero.symm

end ProperPushforward
