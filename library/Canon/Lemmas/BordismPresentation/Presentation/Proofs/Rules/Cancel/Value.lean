/-
Cancellation for standard pieces from one cancelling pair of cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Rules.OfStandard

/-!
# Cancellation from a standard pair

Two pieces in succession which are translated into two standard cells, with one diffeomorphism
between them, have for product of values the value of their composite as soon as the standard
cells and that diffeomorphism do.

## Main results

* `BordismPresentation.Surgery.StandardPieces.el_comp_el_of_pair`: the reduction.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery.StandardPieces

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  (S : StandardPieces D Z) {L M N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N}
  {p : Piece x} {q : Piece y}

/-- The value of the inverse class is the inverse. -/
theorem mapOf_comp_mapOf_symm (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
    (hf : L.orientation.Preserves M.orientation f) :
    S.mapOf _ (Generation.diffeoClasses.ofDiffeo f hf) ≫
      S.mapOf _ (Generation.diffeoClasses.ofDiffeo f.symm (preserves_symm f hf)) = 𝟙 _ := by
  rw [← S.mapOf_comp, ← S.mapOf_id L]
  congr 1
  exact (ofDiffeo_comp _ _ _ _).trans
    ((ClosedOrientedManifold.isoOfDiffeo f hf).hom_inv_id ▸ (ofDiffeo_comp _ _ _ _).symm)

/-- The values of two standard cells with a diffeomorphism between, read in any surfaces. -/
theorem el_comp_el_standard {c c' : S.Cell}
    (w : (Z (S.tgt c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z (S.src c')).carrier)
    (hw : (Z (S.tgt c)).orientation.Preserves (Z (S.src c')).orientation w)
    (hd : Generation.diffeoClasses 2 (S.cls c ≫ Hom.ofDiffeo w hw ≫ S.cls c'))
    (e : S.cell c ≫ S.mapD w hw ≫ S.cell c' = S.map _ hd) :
    S.el (S.piece c) ≫ S.mapOf _ (Generation.diffeoClasses.ofDiffeo w hw) ≫ S.el (S.piece c') =
      S.mapOf _ hd := by
  refine (cancel_epi (S.standardIso (S.src c)).inv).1
    ((cancel_mono (S.standardIso (S.tgt c')).hom).1 ?_)
  rw [Category.assoc _ (S.mapOf _ hd), S.mapOf_standard, ← e, ← S.el_standard c,
    ← S.el_standard c', show S.mapD w hw = S.map _ (Generation.diffeoClasses.ofDiffeo w hw)
      from rfl,
    ← S.mapOf_standard _ (Generation.diffeoClasses.ofDiffeo w hw)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- **Two pieces translated into a standard pair** have the value of their composite, if the pair
has. -/
theorem el_comp_el_of_pair {c c' : S.Cell}
    {a : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z (S.src c)).carrier}
    {ha : L.orientation.Preserves (Z (S.src c)).orientation a}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z (S.tgt c)).carrier}
    {hg : M.orientation.Preserves (Z (S.tgt c)).orientation g}
    (w : (Z (S.tgt c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z (S.src c')).carrier)
    (hw : (Z (S.tgt c)).orientation.Preserves (Z (S.src c')).orientation w)
    {h : N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z (S.tgt c')).carrier}
    {hh : N.orientation.Preserves (Z (S.tgt c')).orientation h}
    (h₁ : p.IsTranslate a ha g hg (S.piece c))
    (h₂ : q.IsTranslate (g.trans w) (preserves_trans hg hw) h hh (S.piece c'))
    (hd : Generation.diffeoClasses 2 (S.cls c ≫ Hom.ofDiffeo w hw ≫ S.cls c'))
    (e : S.cell c ≫ S.mapD w hw ≫ S.cell c' = S.map _ hd)
    (hxy : Generation.diffeoClasses 2 (x ≫ y)) :
    S.el p ≫ S.el q = S.mapOf _ hxy := by
  have hc : (x ≫ y) ≫ Hom.ofDiffeo h hh =
      Hom.ofDiffeo a ha ≫ S.cls c ≫ Hom.ofDiffeo w hw ≫ S.cls c' := by
    rw [Category.assoc, h₂.comm, ← ofDiffeo_comp g hg w hw, Category.assoc, ← Category.assoc x,
      h₁.comm, Category.assoc]
  have he : (S.el p ≫ S.el q) ≫ S.mapOf _ (Generation.diffeoClasses.ofDiffeo h hh) =
      S.mapOf _ hxy ≫ S.mapOf _ (Generation.diffeoClasses.ofDiffeo h hh) := by
    have hgw : S.mapOf _ (Generation.diffeoClasses.ofDiffeo (g.trans w) (preserves_trans hg hw)) =
        S.mapOf _ (Generation.diffeoClasses.ofDiffeo g hg) ≫
          S.mapOf _ (Generation.diffeoClasses.ofDiffeo w hw) := by
      rw [← S.mapOf_comp]
      simp only [ofDiffeo_comp]
    rw [Category.assoc, S.natural_el _ _ _ _ h₂, hgw, Category.assoc, ← Category.assoc (S.el p),
      S.natural_el _ _ _ _ h₁, Category.assoc, S.el_comp_el_standard w hw hd e, ← S.mapOf_comp,
      ← S.mapOf_comp]
    simp only [hc]
  have key := congrArg
    (· ≫ S.mapOf _ (Generation.diffeoClasses.ofDiffeo h.symm (preserves_symm h hh))) he
  simpa only [Category.assoc, mapOf_comp_mapOf_symm, Category.comp_id] using key

end BordismPresentation.Surgery.StandardPieces
