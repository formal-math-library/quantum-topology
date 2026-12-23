import Canon.Lemmas.ComplementaryLemmas.DualHopf.Transform
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveProducts
import Canon.Lemmas.ComplementaryLemmas.Spectral.InducedHopf

/-!
# Edges and composition structures
-/

universe u w

open CategoryTheory MonoidalCategory MonObj ComonObj SSet Simplicial AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas.Spectral.BimultiplicativeKernel

section Edges

variable {E : SSet.{w}} [E.Quasicategory]

/-- Composable edges of a quasi-category have a composite. -/
theorem exists_compStruct {x y z : E _⦋0⦌} (f : Edge x y) (g : Edge y z) :
    ∃ h : Edge x z, Nonempty (f.CompStruct g h) := by
  obtain ⟨h, hh⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk f.toTruncated ≫
      Truncated.HomotopyCategory.homMk g.toTruncated)
  exact ⟨h, (InfinityCat.TwoCells.nonempty_compStruct_iff f g h).2 hh.symm⟩

/-- Every object maps to `M⟨0⟩`, the final object. -/
theorem nonempty_edge_zero {M : nerve (AsSmall.{w} FinBasedSet.Skel) ⟶ E}
    (hM : IsSegalCommMonoid M) (x : E _⦋0⦌) : Nonempty (Edge x
      (M.app _ (nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from (0 : ℕ)))))) := by
  obtain ⟨h⟩ := NerveProducts.nonempty_isLimit_of_isProductCone (hM 0)
  obtain ⟨e, -⟩ := InfinityCat.TwoCells.exists_homMk_eq (x := x) (h.lift
    ⟨Truncated.HomotopyCategory.mk x, Discrete.natTrans fun i => i.as.elim0⟩)
  exact ⟨e⟩

end Edges

end ComplementaryLemmas.Spectral.BimultiplicativeKernel
