import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.EndsLift

/-!
# Diagrams on several points from their collages at the points

A diagram of the Morita 3-category on several points with given collages at the points gives, as a
constant string, a family of given strings of length `0` at the points, up to isomorphism.

Original citation: Segal, Categories and cohomology theories.
See more: Freed, Bordism: old and new, Lecture 19, Definition 19.46; Gurski, Johnson, Osorno,
Stephan, Stable Postnikov data of Picard 2-categories, arXiv:1606.07032, Definition 5.2 (after
Segal, 1974).
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k]

/-- A diagram on several points with the collages of given strings at the points restricts to
strings isomorphic to these. -/
theorem moritaStrings.nonempty_restrPoint_iso {m a : ℕ}
    (L : (moritaCondition k).Obj m (Fin ((⦋a⦌ : SimplexCategory).len + 1)))
    (x : Fin m → (moritaStrings k).cat 1 a 0) (i : Fin m)
    (h : L.1.collage ((SegalGamma.colour (SegalGamma.proj m i)).toFun (fullColour 1)) =
      ((x i).1 0).1.collage (fullColour 1)) :
    Nonempty (((moritaStrings k).restrPoint i a 0).obj (LevelCondition.constString L) ≅ x i) := by
  obtain ⟨e⟩ := LevelCondition.nonempty_iso_constString (C := moritaCondition k) (x i)
  refine ⟨eqToIso ((LevelCondition.restrictStrings_constString L _ _ _).trans
    (congrArg LevelCondition.constString ?_)) ≪≫ e⟩
  refine Subtype.ext ((L.2.2 _).trans ?_)
  rw [h]
  exact (congrArg Subtype.val (moritaCondition.eq_ofCollage ((x i).1 0))).symm

end Canon

end
