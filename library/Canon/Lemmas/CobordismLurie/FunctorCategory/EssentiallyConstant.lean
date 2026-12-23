import Canon.HigherCat.EssentiallyConstant
import Canon.HigherCat.InvertibleTheory
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular

/-!
# Essentially constant n-uple simplicial spaces are ∞-groupoids

An essentially constant n-uple simplicial space whose levels are Kan complexes is weakly
equivalent at every level to the constant one on its space of objects, so it is a complete n-fold
Segal space. In it every morphism of every dimension is connected to an identity by a path, so it
is invertible.

## Main results

* `CobordismLurie.isCompleteNFoldSegal_of_isEssentiallyConstant`
* `CobordismLurie.isInvertible_cellLine_of_isEssentiallyConstant`
-/

universe u

open Simplicial

namespace CobordismLurie

open HigherCat

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} n} (h : IsEssentiallyConstant X)
  (hX : ∀ k, SSet.KanComplex (X.obj k))

include h hX

/-- An essentially constant n-uple simplicial space with Kan levels is a complete n-fold Segal
space. -/
theorem isCompleteNFoldSegal_of_isEssentiallyConstant : IsCompleteNFoldSegal X :=
  have : SSet.KanComplex X.core := hX _
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence X.constCoreMap (fun k => h k.unop)
    (fun _ => ‹SSet.KanComplex X.core›) hX).1 (isCompleteNFoldSegal_const_of_kanComplex n X.core)

/-- In an essentially constant n-uple simplicial space with Kan levels every morphism, of every
dimension, is invertible. -/
theorem isInvertible_cellLine_of_isEssentiallyConstant (j : ℕ)
    (e : ((X.cellLine j) _⦋1⦌) _⦋0⦌) : IsInvertible (X.cellLine j) e := by
  have hw : IsWeakEquivalence ((X.cellLine j).σ (n := 0) 0) :=
    IsEssentiallyConstant.isWeakEquivalence_map_op h _
  obtain ⟨p, hp⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk e)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective p
  exact (isInvertible_congr_of_π₀_mk_eq (fun _ => hX _) hp).1 (isInvertible_degenerate _ x)

end CobordismLurie
