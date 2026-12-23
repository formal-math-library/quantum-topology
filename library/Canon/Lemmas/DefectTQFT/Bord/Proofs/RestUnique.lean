/-
What an embedding of a ball into itself leaves of the ball is one morphism.
-/
import Canon.Lemmas.DefectTQFT.Bord.BallEmbedding
import Canon.Lemmas.DefectTQFT.Bord.StratifiedRange
import Canon.Lemmas.FurtherTheory.RTDefect.IsoAlong

/-!
# What is left of a ball is unique

Two bordisms that are what is left of the ball on a decorated sphere for one embedding of the ball
into itself are isomorphic relative to their ends.

## Main results

* `DefectTQFT.BallEmbedding.IsRest.toHom_eq`: they have the same class.
-/

open DefectTQFT.StratifiedComplex FurtherTheory.RTDefect Set

universe u

namespace DefectTQFT

variable {n : ℕ} {D : DefectData.{u} n} {S : DefectObj D} {f : BallEmbedding S.complex}
  {W W' : DefectBordism S S}

/-- What is left of the ball has one class. -/
theorem BallEmbedding.IsRest.toHom_eq (h : f.IsRest W) (h' : f.IsRest W') :
    W.toHom = W'.toHom := by
  obtain ⟨g, hg, hr, ho, hi⟩ := h
  obtain ⟨g', hg', hr', ho', hi'⟩ := h'
  obtain ⟨e, he, h₁, h₂⟩ := Coordinates.exists_homeomorph_of_range_eq hg hg' (hr.trans hr'.symm)
  have key {y : W.complex.Space} {z : W'.complex.Space} (h : g y = g' z) : e y = z :=
    hg'.isEmbedding.injective ((he y).trans h)
  refine IsoAlong.toHom_eq ⟨Iso.ofKeepsAt e h₁ h₂, fun x y hy => ?_, fun x y hy => ?_⟩
  · obtain ⟨z, hz⟩ := (marks_in W'.hasEnds).exists_point x
    have hx : x.1 ∈ S.complex.cone (Iio (1 + f.ε)) :=
      ⟨x, 1, by simpa using f.ε_pos, zero_le_one, one_smul _ _⟩
    exact (congrArg Subtype.val (key ((hi x y ⟨_, hx⟩ hy rfl).trans
      (hi' x z ⟨_, hx⟩ hz rfl).symm))).trans hz
  · obtain ⟨z, hz⟩ := (marks_out W'.hasEnds).exists_point x
    exact (congrArg Subtype.val (key (Subtype.ext ((ho x y hy).trans (ho' x z hz).symm)))).trans hz

end DefectTQFT
