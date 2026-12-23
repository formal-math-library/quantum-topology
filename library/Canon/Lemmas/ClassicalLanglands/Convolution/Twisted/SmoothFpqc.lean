import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Shear
import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.SmoothFpqc

/-!
# The twisted product of a smooth group is an fpqc sheaf

The first projection and the convolution map identify `Gr ×̃ Gr` with `Gr × Gr`, and for a smooth
group `Gr` is a sheaf for the fpqc topology.

## Main results

* `CategoryTheory.Presieve.isSheafFor_of_bijective_pair`: a presheaf that is the product of two
  sheaves is a sheaf.
* `AlgebraicGeometry.isSheaf_affineFpqcTopology_twistedSquareSheaf`: so is the twisted product.
-/

noncomputable section

universe u v w

open CategoryTheory Opposite

/-- A presheaf that two maps identify with the product of two sheaves is a sheaf. -/
theorem CategoryTheory.Presieve.isSheafFor_of_bijective_pair {C : Type u} [Category.{v} C]
    {P F G : Cᵒᵖ ⥤ Type w} (η : P ⟶ F) (θ : P ⟶ G)
    (h : ∀ X, Function.Bijective fun p => (η.app X p, θ.app X p)) {X : C} {R : Presieve X}
    (hF : R.IsSheafFor F) (hG : R.IsSheafFor G) : R.IsSheafFor P := by
  intro x hx
  replace hx : FamilyOfElements.Compatible x := hx
  obtain ⟨a, ha, ha'⟩ := hF _ (hx.map η)
  obtain ⟨b, hb, hb'⟩ := hG _ (hx.map θ)
  obtain ⟨t, ht⟩ := (h (op X)).2 (a, b)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
  refine ⟨t, fun V f hf => (h (op V)).1 (Prod.ext ?_ ?_), fun t' ht' => (h _).1 (Prod.ext ?_ ?_)⟩
  · exact (NatTrans.naturality_apply η f.op t).trans (ha f hf)
  · exact (NatTrans.naturality_apply θ f.op t).trans (hb f hf)
  · exact ha' _ (FamilyOfElements.IsAmalgamation.map η ht')
  · exact hb' _ (FamilyOfElements.IsAmalgamation.map θ ht')

namespace AlgebraicGeometry

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- **The twisted product `Gr ×̃ Gr` of a smooth group is a sheaf for the fpqc topology.** -/
theorem isSheaf_affineFpqcTopology_twistedSquareSheaf [Algebra.Smooth k H] :
    Presieve.IsSheaf (affineFpqcTopology (CommRingCat.of k)) (twistedSquareSheaf k H).obj := by
  intro X S hS
  have h := isSheaf_affineFpqcTopology_loopQuotientSheaf (k := k) (H := H) S hS
  exact Presieve.isSheafFor_of_bijective_pair
    { app := fun U => (twistedFst k H).app U.unop.unop
      naturality := fun _ _ f => (twistedFst k H).naturality f.unop.unop }
    { app := fun U => (convolutionMul k H).app U.unop.unop
      naturality := fun _ _ f => (convolutionMul k H).naturality f.unop.unop }
    (fun U => bijective_twistedFst_convolutionMul U.unop.unop) h h

end AlgebraicGeometry

end
