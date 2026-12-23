import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.RanPoint

/-!
# The universal point of the line

Spectra of algebras as test schemes, and the map to the line of a function.
-/

universe u

open CategoryTheory Polynomial AlgebraicGeometry AlgebraicGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas.HorizontalSection

open AffineScheme (forgetToScheme)

variable (k : Type u) [CommRing k] (B : Type u) [CommRing B] [Algebra k B]

/-- The spectrum of a `k`-algebra as an affine scheme over `Spec k`. -/
def testSpec : AffineOver (Spec (CommRingCat.of k)) :=
  CostructuredArrow.mk (Y := AffineScheme.of (Spec (CommRingCat.of B))) (structureMap k B)

/-- An element of an algebra as a function on its spectrum. -/
def testFun : B →ₐ[k] functionsOn (testSpec k B) where
  toRingHom := (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
  commutes' r := by
    have h := RingHom.congr_fun (specPointHom_structureMap (R := B) (k := k) (𝟙 _)) r
    rw [Category.id_comp] at h
    refine Eq.trans ?_ h.symm
    change _ = (𝟙 (Spec (CommRingCat.of B)) : _ ⟶ _).appTop _
    rw [Scheme.Hom.id_appTop]
    rfl

/-- The functions on a spectrum are the elements of the algebra. -/
theorem bijective_testFun : Function.Bijective (testFun k B) :=
  (Scheme.ΓSpecIso (CommRingCat.of B)).symm.commRingCatIsoToRingEquiv.bijective

variable {k} in
/-- Every function is the pullback of the coordinate of the line. -/
theorem exists_functionsMap_eq {S : AffineOver (Spec (CommRingCat.of k))} (b : functionsOn S) :
    ∃ g : S ⟶ testSpec k k[X], functionsMap g (testFun k k[X] X) = b := by
  have e := forgetToScheme.map_preimage (Y := AffineScheme.of (Spec (CommRingCat.of k[X])))
    (linePoint b)
  refine ⟨CostructuredArrow.homMk (forgetToScheme.preimage (linePoint b)) ?_, ?_⟩
  · exact (congrArg (· ≫ structureMap k k[X]) e).trans (linePoint_comp b)
  · refine (congrArg (fun f => f.appTop (testFun k k[X] X)) e).trans ?_
    exact (RingHom.congr_fun (specPointHom_linePoint b) X).trans (aeval_X b)

end ComplementaryLemmas.HorizontalSection
