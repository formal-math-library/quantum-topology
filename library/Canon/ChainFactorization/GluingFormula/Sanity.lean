import Canon.BlobComplex.BoundaryFields
import Canon.BlobComplex.DisjointUnion
import Canon.ChainFactorization.IntervalCategory
import Canon.Lemmas.ChainFactorization.Gluing.BlobNatural
import Canon.Lemmas.ChainFactorization.Gluing.CutOpen
import Canon.Lemmas.ChainFactorization.Gluing.CylinderMaps
import Canon.Lemmas.ChainFactorization.Gluing.LowerMaps
import Canon.ChainFactorization.BlobIntervalComposition.Sanity
import Canon.Lemmas.ChainFactorization.Gluing.CollaredExistence

/-!
# Tests for the two modules of blob complexes at a collared gluing

For two intervals with a collar between them and fields of maps to a space, any two parts of
boundaries have a gluing and a collared gluing, so there always are modules.
-/

noncomputable section

namespace BlobComplex.GluingFormulaSanity

open Set CategoryTheory MonoidalCategory

open MapModel ManifoldSanity SystemOfFields ChainFactorization ChainFactorization.IntervalCollar
open BoundaryFieldsSanity BlobIntervalCompositionSanity

/-- The constant field has the boundary value of a marked piece with equal labels. -/
theorem bd_const_lower {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (b : Bool)
    (hc : endPart.Restricts (PUnit.unit : S.BoundaryValue point) (value b)) :
    S.bd (const b : S.Field (collared.lower h0 h1)) =
      S.lowerField collared hc h0 h1 (label b) := by
  refine MapField.ext fun z => ?_
  obtain ⟨hl, hr⟩ := lowerField_parts 0 Bool collared hc h0 h1 (label b)
  rcases (collared.mem_boundarySet_lower h0 h1 z.1).1 z.2 with ⟨r, hz⟩ | ⟨⟨y, u⟩, h, hz⟩
  · exact (hl z r hz.symm).symm.trans rfl
  · rcases h with h | h
    · exact h.elim
    · exact (hr z y (hz.symm.trans (congrArg _ (Prod.ext rfl (Subtype.ext h))))).symm

/-- The constant field has the boundary value of a marked piece read from the other side. -/
theorem bd_const_upper {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (b : Bool)
    (hc : endPart.Restricts (PUnit.unit : S.BoundaryValue point) (value b)) :
    S.bd (const b : S.Field (collared.symm.lower h0 h1)) =
      S.lowerField collared.symm hc h0 h1 (label b) := by
  refine MapField.ext fun z => ?_
  obtain ⟨hl, hr⟩ := lowerField_parts 0 Bool collared.symm hc h0 h1 (label b)
  rcases (collared.symm.mem_boundarySet_lower h0 h1 z.1).1 z.2 with ⟨r, hz⟩ | ⟨⟨y, u⟩, h, hz⟩
  · exact (hl z r hz.symm).symm.trans rfl
  · rcases h with h | h
    · exact h.elim
    · exact (hr z y (hz.symm.trans (congrArg _ (Prod.ext rfl (Subtype.ext h))))).symm

/-- Any two copies of `Y` in boundaries, with boundary or without, can be glued along `Y`, with a
collar or without: the glued manifold and the two modules always exist. -/
theorem nonempty_glued_and_collared {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k}
    (p : BoundaryPart M Y) (p' : BoundaryPart M' Y) :
    Nonempty (p.GluedAlong p') ∧ Nonempty (CollaredGluing p p') :=
  ⟨(BoundaryPart.exists_gluedAlong p p').nonempty, BoundaryPart.nonempty_collaredGluing p p'⟩

end BlobComplex.GluingFormulaSanity

end
