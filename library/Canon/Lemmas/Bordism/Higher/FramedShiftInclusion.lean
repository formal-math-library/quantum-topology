import Canon.Bordism.Higher.FramedBoundary
import Canon.Lemmas.Bordism.Higher.ShiftInclusion

/-!
# Including the framed bordisms at a prescribed height

The framed bordisms of dimension `n + 1` are included among the framed bordisms with boundary
theory by the shift of `ℝ^∞` that puts the coordinate `1` in front
(`HigherBord.PBordFrBdryGamma.inclusion`).  This file records the same construction for every
coordinate `a ≠ 0` put in front, over the family of maps
`HigherBord.PBordStrBdryGamma.inclusionAt` of the bordisms with coloured boundary: the shifted
bordism has no point on the hyperplane, so the constraint on the framing along the coloured
boundary is empty.  For `a > 0` the framed bordism is kept whole, as a bordism with empty
coloured boundary; for `a < 0` it is moved to the wrong side of the hyperplane and sent to the
empty bordism.

## Main definitions

* `HigherBord.StableStrTuple.toFrBdryAt a ha`: a tuple of disjoint framed bordisms as a tuple
  of framed bordisms with boundary theory, through the shift that puts `a` in front.
* `HigherBord.PBordFrBdryGamma.inclusionAt n d a ha`: the induced map of `Γ`-objects.

## Main results

* `HigherBord.PBordFrBdryGamma.inclusionAt_one`: at `a = 1` this is the inclusion
  `PBordFrBdryGamma.inclusion`.
* `HigherBord.PBordFrBdryGamma.inclusionAt_comp_forget`: followed by the map that forgets the
  constraint on the framing, it is `PBordStrBdryGamma.inclusionAt`.
-/

namespace HigherBord

open CategoryTheory Opposite Bundle Simplicial

noncomputable section

section Tuples

variable {n d l l' m m' : ℕ} {k k' : Fin d → ℕ}

/-- A tuple of disjoint framed bordisms as a tuple of framed bordisms with boundary theory,
through the shift of `ℝ^∞` that puts a coordinate `a ≠ 0` in front: its image among the
bordisms with coloured boundary (`StableStrTuple.toBdryAt`), which has no point on the
hyperplane, so that the constraint on the framing is empty.  For `a > 0` the framed bordism is
kept whole, for `a < 0` its image is empty. -/
def StableStrTuple.toFrBdryAt (a : ℝ) (ha : a ≠ 0)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l) :
    StableFrBdryTuple n d m k l :=
  ⟨p.toBdryAt a ha, fun β _ hz h0 =>
    absurd h0 (Set.disjoint_left.1 (GraphInf.disjoint_shift_wall_of_ne ha (p.1.2 β)) hz.1)⟩

/-- The underlying tuple of bordisms with coloured boundary of the image of a tuple of framed
bordisms under the shift that puts `a` in front. -/
theorem StableStrTuple.toFrBdryAt_val (a : ℝ) (ha : a ≠ 0)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l) :
    (p.toFrBdryAt a ha).1 = p.toBdryAt a ha :=
  rfl

/-- The shift that puts `1` in front gives the inclusion of the framed bordisms as the framed
bordisms with boundary theory and empty coloured boundary. -/
theorem StableStrTuple.toFrBdryAt_one
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l) :
    p.toFrBdryAt 1 one_ne_zero = p.toFrBdry :=
  Subtype.ext p.toBdryAt_one

end Tuples

/-- The map of `Γ`-objects from the framed bordisms of dimension `n + 1` to the framed bordisms
with boundary theory given by the shift of `ℝ^∞` that puts a coordinate `a ≠ 0` in front: the
map `PBordStrBdryGamma.inclusionAt` of the bordisms with coloured boundary, which moves every
framed bordism off the hyperplane, so that the constraint on the framing is empty.  For
`a > 0` this is an inclusion of the framed bordisms as those with empty coloured boundary; for
`a < 0` every tuple is sent to the tuple of empty bordisms. -/
def PBordFrBdryGamma.inclusionAt (n d : ℕ) (a : ℝ) (ha : a ≠ 0) :
    PBordFrGamma (n + 1) d ⟶ PBordFrBdryGamma n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (StableStrTuple.toFrBdryAt a ha)
          naturality := fun L L' f => by
            ext p : 3
            exact Subtype.ext (StableStrTuple.toBdryAt_spatial a ha f.unop.toOrderHom p) }
      naturality := fun K K' g => by
        ext L p : 4
        exact Subtype.ext
          (StableStrTuple.toBdryAt_reindex a ha (fun i => (g.unop i).toOrderHom) p) }
  naturality m m' f := by
    ext K L p : 6
    exact Subtype.ext (StableStrTuple.toBdryAt_gamma a ha f.hom.toFun p)

/-- The member at `a = 1` of the family of shifts is the inclusion of the framed bordisms
among the framed bordisms with boundary theory. -/
theorem PBordFrBdryGamma.inclusionAt_one (n d : ℕ) :
    PBordFrBdryGamma.inclusionAt n d 1 one_ne_zero = PBordFrBdryGamma.inclusion n d := by
  ext m K L p : 8
  exact StableStrTuple.toFrBdryAt_one p

/-- Followed by the map that forgets the constraint on the framing along the coloured
boundary, the shift that puts `a` in front is the map of the bordisms with coloured boundary
and the structure of a framing given by the same shift. -/
theorem PBordFrBdryGamma.inclusionAt_comp_forget (n d : ℕ) (a : ℝ) (ha : a ≠ 0) :
    PBordFrBdryGamma.inclusionAt n d a ha ≫ PBordFrBdryGamma.forget n d =
      PBordStrBdryGamma.inclusionAt (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d a ha :=
  rfl

end

end HigherBord
