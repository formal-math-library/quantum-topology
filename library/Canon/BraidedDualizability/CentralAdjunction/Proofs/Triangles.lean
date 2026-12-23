import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Existence

/-!
# Triangles over given composites

A pairing of a central algebra `C` with `D` by an equivalence makes `D` right adjoint to `C`. The
existence theorem for `Canon.CentralAlgebra`s chooses the composites and the triple composites; here
they are given, so that they can be composites of translated algebras, and the cells of both
triangles are exposed.

* `BraidedDualizability.exists_triangles`: the unit, the counit and the two triangles.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability

universe u

attribute [local instance] endofunctorMonoidalCategory

open Canon Canon.CentralAlgebraComposition

variable {k : Type u} [CommRing k] {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {C : Canon.CentralAlgebra A B} {D : Canon.CentralAlgebra B A}

/-- For given composites of `C` and `D` and given triple composites, a pairing of `C` with `D` by
an equivalence gives a unit and a counit on the category of `C`, and in both triangles whiskerings
that compose to identities. -/
theorem exists_triangles (h : CentralAlgebra.MopPairing C D) [h.functor.IsEquivalence]
    {P : Canon.CentralAlgebra A A} (γP : CentralAlgebraComposition C D P)
    {Q : Canon.CentralAlgebra B B} (γQ : CentralAlgebraComposition D C Q)
    {T : Canon.CentralAlgebra A B} (γT : CentralAlgebraComposition P C T)
    {S : Canon.CentralAlgebra B A} (γS : CentralAlgebraComposition Q D S) :
    ∃ (γT' : CentralAlgebraComposition C Q T) (γS' : CentralAlgebraComposition D P S)
      (U : CenteredBimodule (CentralAlgebra.id A) P) (V : CenteredBimodule Q (CentralAlgebra.id B))
      (UC : CenteredBimodule C T) (CV : CenteredBimodule T C)
      (DU : CenteredBimodule D S) (VD : CenteredBimodule S D),
      AreAssociated γP γT γQ γT' ∧ AreAssociated γQ γS γP γS' ∧
      U.toPresentableLinearCategory = C.toPresentableLinearCategory ∧
      V.toPresentableLinearCategory = C.toPresentableLinearCategory ∧
      Nonempty (HorizontalComposition (leftUnit C) γT U C.identityBimodule UC) ∧
      Nonempty (HorizontalComposition γT' (rightUnit C) C.identityBimodule V CV) ∧
      UC.IsComposite CV C.identityBimodule ∧
      Nonempty (HorizontalComposition (rightUnit D) γS' D.identityBimodule U DU) ∧
      Nonempty (HorizontalComposition γS (leftUnit D) V D.identityBimodule VD) ∧
      DU.IsComposite VD D.identityBimodule := by
  obtain ⟨γT', hT⟩ := exists_areAssociated γP γT γQ
  obtain ⟨γS', hS⟩ := exists_areAssociated γQ γS γP
  obtain ⟨G, _, α, _, hG, hmid⟩ := h.exists_rightExtension γP
  obtain ⟨G', _, α', _, hG', hmid'⟩ := h.exists_leftExtension γQ
  obtain ⟨UC, ⟨nU⟩⟩ := CenteredBimodule.exists_horizontalComposition
    (leftUnit C) γT (h.unit G α hG) C.identityBimodule
  obtain ⟨CV, ⟨nV⟩⟩ := CenteredBimodule.exists_horizontalComposition
    γT' (rightUnit C) C.identityBimodule (h.counit G' α' hG')
  obtain ⟨DU, ⟨mU⟩⟩ := CenteredBimodule.exists_horizontalComposition
    (rightUnit D) γS' D.identityBimodule (h.unit G α hG)
  obtain ⟨VD, ⟨mV⟩⟩ := CenteredBimodule.exists_horizontalComposition
    γS (leftUnit D) (h.counit G' α' hG') D.identityBimodule
  exact ⟨γT', γS', h.unit G α hG, h.counit G' α' hG', UC, CV, DU, VD, hT, hS, rfl, rfl, ⟨nU⟩,
    ⟨nV⟩, h.isComposite_leftWhiskerings G α hG G' α' hG' hmid hmid' hT (isLeftUnitor_leftUnit C)
      (isRightUnitor_rightUnit C) nU nV, ⟨mU⟩, ⟨mV⟩,
    h.isComposite_rightWhiskerings G α hG G' α' hG' hmid hmid' hS (isRightUnitor_rightUnit D)
      (isLeftUnitor_leftUnit D) mU mV⟩

end BraidedDualizability
