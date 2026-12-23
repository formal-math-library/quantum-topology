import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasLocality
import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasSplitLocality

/-!
# Stacks with a locally surjective atlas are Postnikov local

A derived stack with a trivial atlas in whose image every point lies étale locally is Postnikov
local when the self-intersection of the atlas is, and lifts backwards along maps bijective on `H₀`.
This is how classifying stacks inherit Postnikov locality from their groups.

## Main result

* `DerivedGeometry.IsPostnikovLocal.of_atlas`
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat
open SSet (leftFibrations locallyIn)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Postnikov locality from an atlas.** -/
theorem IsPostnikovLocal.of_atlas (hT : InfinityCat.IsEquivalence (toAnimated k))
    {E W : Over (animatedAlgebras k : SSet.{u + 1})} (p : E ⟶ W) (hW : IsDerivedStack W)
    (hp : leftFibrations p.left) (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom)
    (hR : IsPostnikovLocal (Over.mk (pullback.snd p.left p.left ≫ E.hom))) (hback : HasBackLifts p)
    (htriv : ∀ x, x ∈ locallyIn (etaleCoverings k) W (Set.range (p.left.app (op ⦋0⦌)))) :
    IsPostnikovLocal W where
  tower _ hA hs :=
    ⟨isLocalAlong_tower_of_atlas p hW hp hE htriv hT hback hR hA hs,
      fun n => isLocalAlong_squareCone_of_atlas p hW hp hE htriv hT hback hR hA hs n⟩
  split T _ _ N _ _ _ _ _ _ m := split_isLocalAlong_of_atlas hT p hW hp hE hR hback htriv T N m

end DerivedGeometry

end
