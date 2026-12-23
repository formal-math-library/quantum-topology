import Canon.Lemmas.DerivedGeometry.BaseChange.AffinePushforward
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.TransportHomology
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure

/-!
# Homology of pushforwards along affine maps

Restriction of scalars keeps homology.  So when the value at a dg point `y` of the pushforward of
a sheaf is restriction of scalars of its value at the dg point `c` of the affine part under `y`,
the homology of the pushforward at `y` vanishes exactly where that of the sheaf at `c` does.

## Main results

* `DerivedGeometry.forall_homologyVanishes_iff_of_iso_rightAdjoint`: the same in the fibres.
* `DerivedGeometry.Prestack.forall_homologyVanishes_affinePushforward_iff`: for sheaves.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.LocalComma

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- A module that is isomorphic to a value of a right adjoint of a transport has vanishing
homology exactly where the module that the value is taken at has. -/
theorem forall_homologyVanishes_iff_of_iso_rightAdjoint {s t : (DGAlgebra k) _⦋0⦌} (f : Edge s t)
    {hs : Quasicategory (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1})}
    {ht : Quasicategory (InfinityCat.fibre (moduleOneProj k) t : SSet.{u + 1})}
    {F : (⟨_, hs⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, ht⟩} {G : (⟨_, ht⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hs⟩}
    (hF : IsAssociatedFunctor (moduleOneProj k) f F.hom) (adj : InfinityCat.Adjunction F G)
    (x : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌)
    (x' : (InfinityCat.fibre (moduleOneProj k) t : SSet.{u + 1}) _⦋0⦌)
    (i : SSet.hoObj x ≅ SSet.hoObj (G.hom.app _ x')) (n : ℤ) :
    (∀ a, ((tupleOf ((moduleFibreIso s).hom.app _ x).1.1).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((tupleOf
        ((moduleFibreIso t).hom.app _ x').1.1).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  obtain ⟨S, rfl⟩ := exists_algebraVertex_eq t
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq f
  obtain rfl : algebraEdge φ = f := Edge.ext hφ
  refine (forall_tupleOf_iff ((moduleFibreIso (algebraVertex R)).hom.app _ x) n).trans
    (Iff.trans ?_ (forall_tupleOf_iff ((moduleFibreIso (algebraVertex S)).hom.app _ x') n).symm)
  refine Iff.trans ?_ (homologyVanishes_rightAdjoint_iff hF adj x' n)
  exact (homologyVanishes_fibreModule_iff x n).trans
    ((i.homToEquiv.subsingleton_congr).trans (homologyVanishes_fibreModule_iff _ n).symm)

namespace Prestack

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {U X : Prestack k}

/-- **The homology of a pushforward along an affine map**, from its value: restriction of scalars
of the value at the point `c` under `y`. -/
theorem forall_homologyVanishes_affinePushforward_iff
    {hX : Quasicategory (QCoh X : SSet.{u + 1})} {hU : Quasicategory (QCoh U : SSet.{u + 1})}
    {G : (⟨_, hU⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX⟩}
    (hq : IsCoCartesianFibration (moduleOneProj k)) [Quasicategory (DGAlgebra k)]
    {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌} {c : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hval : ∃ f : Edge ((dgPoints.algebra X).app _ y) ((dgPoints.algebra U).app _ c),
      ∀ {F : fibreQCatAt hq _ ⟶ fibreQCatAt hq _} {G' : fibreQCatAt hq _ ⟶ fibreQCatAt hq _},
        IsAssociatedFunctor (moduleOneProj k) f F.hom → InfinityCat.Adjunction F G' →
          AreNaturallyEquivalent (G.hom ≫ underlyingEvaluation X y ≫ (moduleFibreIso _).inv)
            ((underlyingEvaluation U c ≫ (moduleFibreIso _).inv) ≫ G'.hom))
    (b : (QCoh U : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    (∀ a, ((valueTuple X (G.hom.app _ b) y).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((valueTuple U b c).obj a).toDGModule.HomologyVanishes n := by
  have : ∀ s, Quasicategory (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) := fun s =>
    (fibreQCatAt hq s).property
  obtain ⟨f, hf⟩ := hval
  obtain ⟨F, G', hF, ⟨adj⟩, -⟩ := exists_adjunction_transport_moduleOne f
    (fibreQCatAt hq _).property (fibreQCatAt hq _).property
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (hf hF adj) b
  exact forall_homologyVanishes_iff_of_iso_rightAdjoint f hF adj _ _ i n

end Prestack

end DerivedGeometry

end
