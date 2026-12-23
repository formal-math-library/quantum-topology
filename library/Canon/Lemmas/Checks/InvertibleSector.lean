/-
Invertible sectors are dualisable.
-/
import Canon.ConformalNet.Dual
import Canon.Lemmas.FurtherNotions.VonNeumann.BimoduleAdjoints
import Canon.Lemmas.VonNeumann.AdjunctionStandard

/-!
# Invertible sectors are dualisable

An equivalence in a bicategory is half of an adjoint equivalence.  So an invertible bimodule over
von Neumann algebras has its inverse as adjoint, and likewise an invertible sector.

## Main results

* `Checks.InvertibleSector.nonempty_adjunction`: inverse bimodules are adjoint.
* `Checks.InvertibleSector.isDualizable_of_isInvertible`: an invertible sector is dualisable.
-/

universe u

open CategoryTheory VonNeumannAlgebra FurtherNotions ConformalNet

noncomputable section

namespace Checks.InvertibleSector

section Bimodules

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra H}
  {N : VonNeumannAlgebra K} {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N}
  {Y : Bimodule N M}

open Bicategory in
/-- **Inverse bimodules are adjoint.** -/
theorem nonempty_adjunction (F : RelativeTensorProduct T X Y) (G : RelativeTensorProduct S Y X)
    (i : F.toBimodule ≅ S.toBimodule) (j : G.toBimodule ≅ T.toBimodule) :
    Nonempty (Bimodule.Adjunction S T X Y) := by
  let A : BimoduleBicategory.Obj := BimoduleBicategory.of S
  let B : BimoduleBicategory.Obj := BimoduleBicategory.of T
  let X' : A ⟶ B := X
  let Y' : B ⟶ A := Y
  obtain ⟨f, -⟩ := exists_isometricIso (BimoduleBicategory.fusion (P := A) (Q := B) (R := A) X Y) F
  obtain ⟨g, -⟩ := exists_isometricIso (BimoduleBicategory.fusion (P := B) (Q := A) (R := B) Y X) G
  let e : B ≌ A := .mkOfAdjointifyCounit (f := Y') (g := X') (j.symm ≪≫ g.symm) (f ≪≫ i)
  exact (nonempty_adjunction_iff X' Y').2
    ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩

end Bimodules

/-- **An invertible sector is dualisable**, with its inverse as adjoint. -/
theorem isDualizable_of_isInvertible {A B : Net} {D E : BicolouredNet A B} {H : Sector D E}
    (h : H.IsInvertible) : H.IsDualizable := by
  obtain ⟨K, V, W, ⟨⟨T, F, f, hf, hf'⟩, S, s, hs, hs'⟩, ⟨S', G, g, hg, hg'⟩, T', t, ht, ht'⟩ := h
  obtain ⟨u, hu, -, hu', -⟩ := S'.exists_unitary S
  obtain ⟨v, hv, -, hv', -⟩ := T'.exists_unitary T
  exact ⟨K, S, T, nonempty_adjunction F (G.congrStandard u hu hu')
    (Bimodule.isoOfUnitary f hf hf' ≪≫ (Bimodule.isoOfUnitary s hs hs').symm)
    (Bimodule.isoOfUnitary (X := G.toBimodule) g hg hg' ≪≫
      (Bimodule.isoOfUnitary t ht ht').symm ≪≫
        Bimodule.isoOfUnitary (X := T'.toBimodule) (X' := T.toBimodule) v hv hv')⟩

end Checks.InvertibleSector

end
