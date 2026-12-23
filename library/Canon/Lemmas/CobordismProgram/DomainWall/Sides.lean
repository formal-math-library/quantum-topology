import Canon.CobordismProgram.DomainWall
import Canon.Lemmas.Bordism.Higher.ShiftInclusion

/-!
# The two sides of a domain wall

The framed bordisms are bordisms with a domain wall in two ways, with empty negative or with
empty positive part: the shift of `ℝ^∞` that puts a coordinate `a ≠ 0` in front moves them to the
side of the sign of `a`.  The positive part of a bordism with a domain wall is a framed bordism
with free boundary, and every framed bordism with free boundary arises in this way.

## Main definitions

* `CobordismProgram.PBordFrWallGamma.sideInclusion n d a ha`: the framed bordisms on one side.
* `CobordismProgram.PBordFrWallGamma.plusPart n d`: the positive part.

## Main results

* `CobordismProgram.PBordFrWallGamma.plusPart_surjective`: every framed bordism with free
  boundary is the positive part of a bordism with a domain wall.
-/

open CategoryTheory Opposite Bundle Simplicial HigherBord

namespace CobordismProgram

noncomputable section

section Tuples

variable {n d l m : ℕ} {k : Fin d → ℕ}

/-- A tuple of framed bordisms on the side of the sign of `a ≠ 0` of the wall: the shift of `ℝ^∞`
that puts `a` in front leaves no point on the hyperplane. -/
def sideTuple (a : ℝ) (ha : a ≠ 0)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l) :
    StableWallTuple n d m k l :=
  ⟨p.shift a, fun β =>
    ⟨GraphInf.isTransverse_of_disjoint_wall _ (GraphInf.disjoint_shift_wall_of_ne ha (p.1.2 β)),
      fun _ hz h0 =>
        absurd h0 (Set.disjoint_left.1 (GraphInf.disjoint_shift_wall_of_ne ha (p.1.2 β)) hz)⟩⟩

/-- The positive part of a tuple of framed bordisms with a domain wall, as a tuple of framed
bordisms with free boundary. -/
def StableWallTuple.plus (p : StableWallTuple n d m k l) : StableFrBdryTuple n d m k l :=
  ⟨⟨(p.1.1.1, fun β => p.1.1.2 β ∩ GraphInf.halfSpace (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l),
      p.1, rfl, fun β => (p.2 β).1, fun _ => rfl⟩,
    fun β z hz h0 => (p.2 β).2 z hz.1 h0⟩

end Tuples

/-- The framed bordisms as bordisms with a domain wall on one side of it, the positive one for
`0 < a` and the negative one for `a < 0`. -/
def PBordFrWallGamma.sideInclusion (n d : ℕ) (a : ℝ) (ha : a ≠ 0) :
    PBordFrGamma (n + 1) d ⟶ PBordFrWallGamma n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (sideTuple a ha)
          naturality := fun L L' f => by
            ext p : 3
            refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
            funext β
            exact (GraphInf.preimage_map_shift a f.unop.toOrderHom (p.1.2 β)).symm }
      naturality := fun K K' g => by
        ext L p : 4
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        funext β
        ext z
        constructor
        · rintro ⟨w, ⟨hw, hbox⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, hbox⟩
        · rintro ⟨⟨w, hw, rfl⟩, hbox⟩
          exact ⟨w, ⟨hw, hbox⟩, rfl⟩ }
  naturality m m' f := by
    ext K L p : 6
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    funext j
    exact Set.image_iUnion₂ _ _

/-- The positive part, as a map of `Γ`-objects from the framed bordisms with a domain wall to the
framed bordisms with free boundary. -/
def PBordFrWallGamma.plusPart (n d : ℕ) : PBordFrWallGamma n d ⟶ PBordFrBdryGamma n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom StableWallTuple.plus
          naturality := fun L L' f => by
            ext p : 3
            rfl }
      naturality := fun K K' g => by
        ext L p : 4
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        funext β
        exact Set.inter_right_comm _ _ _ }
  naturality m m' f := by
    ext K L p : 6
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    funext j
    exact Set.iUnion₂_inter _ _

/-- Every framed bordism with free boundary is the positive part of a framed bordism with a
domain wall, the free boundary being the wall. -/
theorem PBordFrWallGamma.plusPart_surjective (n d : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
    Function.Surjective ((((PBordFrWallGamma.plusPart n d).app m).app K).app L) := by
  intro p
  obtain ⟨q, hI, htr, hG⟩ := p.1.2
  refine ⟨⟨q, fun β => ⟨?_, fun z hz h0 => p.2 β z ?_ h0⟩⟩, ?_⟩
  · rw [hI]
    exact htr β
  · rw [hG β]
    exact ⟨hz, h0.ge⟩
  · exact Subtype.ext (Subtype.ext (Prod.ext hI (funext fun β => (hG β).symm)))

end

end CobordismProgram
