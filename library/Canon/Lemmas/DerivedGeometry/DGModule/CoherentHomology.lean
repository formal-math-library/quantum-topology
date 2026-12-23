import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology

/-!
# Coherent dg modules have coherent homology

A dg module over a commutative dg algebra `A` with Noetherian `H₀(A)` is coherent exactly when its
homology is bounded and every homology module is a coherent `H₀(A)`-module: it is finitely generated
and its finitely generated submodules are finitely presented.

See more: Gaitsgory–Rozenblyum, *A Study in Derived Algebraic Geometry I*, Chapter 4, 1.1.

## Main results

* `DerivedGeometry.DGModule.isCoherent_iff_coherent_homology`
-/

universe u

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} {M : DGModule A.obj}

/-- **Coherent dg modules** are those with bounded coherent homology. -/
theorem isCoherent_iff_coherent_homology [IsNoetherianRing (CommDGAlgCat.zeroHomology A)] :
    M.IsCoherent ↔
      (∃ a b : ℤ, ∀ n, n < a ∨ b < n → Subsingleton (M.homology n)) ∧
        ∀ n, Module.Finite (CommDGAlgCat.zeroHomology A) (M.homology n) ∧
          ∀ N : Submodule (CommDGAlgCat.zeroHomology A) (M.homology n), N.FG →
            Module.FinitePresentation (CommDGAlgCat.zeroHomology A) N := by
  simp only [IsCoherent, homologyVanishes_iff_subsingleton, hasFiniteHomology_iff_finite]
  refine and_congr_right fun _ => forall_congr' fun n => ⟨fun h => ⟨h, fun N hN => ?_⟩, And.left⟩
  have := Module.Finite.iff_fg.2 hN
  exact Module.finitePresentation_of_finite _ _

end DerivedGeometry.DGModule
