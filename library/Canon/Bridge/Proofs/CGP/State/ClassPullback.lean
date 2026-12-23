/-
Negated classes of copies of spaces in the other part of the library, pulled back.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeCohomologyOne
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion

/-!
# Pull-backs read on copies of spaces

The classes of the images of decorated cobordisms in the other part of the library are the negatives of the
classes, read on copies of the complements.  A pull-back of classes is then a pull-back of the
images along any map of the copies over the map.

## Main results

* `AlgebraicTopology.relativeCohomology.map_neg_equivOther_of_isPullbackOn`.
-/

open Set

noncomputable section

namespace AlgebraicTopology.relativeCohomology

variable {Y X Y' X' : Type} [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace Y']
  [TopologicalSpace X'] {A : Type} [AddCommGroup A] {Q : Set Y} {P : Set X} {Q' : Set Y'}
  {P' : Set X'}

/-- **A pull-back along `f` is, on copies, a pull-back along a map over `f`.**  The copies are
given by the maps `e` and `ι` of the complements back to the originals. -/
theorem map_neg_equivOther_of_isPullbackOn {T : Set ↥Qᶜ} {S : Set ↥Pᶜ} {T' : Set ↥Q'ᶜ}
    {S' : Set ↥P'ᶜ} {f : Y → X} {c : relativeCohomology ℤ ↥Qᶜ A T 1}
    {d : relativeCohomology ℤ ↥Pᶜ A S 1} (h : relativeCohomology.IsPullbackOn ℤ A 1 f c d)
    (e : C(↥Q'ᶜ, ↥Qᶜ)) (he : MapsTo e T' T) (ι : C(↥P'ᶜ, ↥Pᶜ)) (hι : MapsTo ι S' S)
    (g : C(↥Q'ᶜ, ↥P'ᶜ)) (hg : MapsTo g T' S') (hgf : ∀ y, (ι (g y) : X) = f (e y)) :
    Canon.RelativeCohomologyOne.map g hg
        (-Canon.RelativeCohomologyOne.map ι hι (relativeCohomology.equivOther S d)) =
      -Canon.RelativeCohomologyOne.map e he (relativeCohomology.equivOther T c) := by
  obtain ⟨j, hj, hjf, hjd⟩ := (relativeCohomology.isPullbackOn_iff_equivOther f c d).1 h
  rw [map_neg, Canon.RelativeCohomologyOne.map_map, ← hjd, Canon.RelativeCohomologyOne.map_map]
  refine congrArg Neg.neg (Canon.RelativeCohomologyOne.map_congr
    (ContinuousMap.ext fun y => Subtype.ext ?_) _ _ _)
  exact (hgf y).trans (hjf (e y)).symm

end AlgebraicTopology.relativeCohomology

end
