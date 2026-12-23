import Canon.PlanarAlgebra.AnnularTL.SubfactorAction

/-!
# Irreducible annular submodules are minimal

Of two irreducible submodules of a planar algebra for annular Temperley–Lieb, one inside the
other, both are the same.  So a proper part of an irreducible submodule, such as its value at a
single boundary, is not an irreducible submodule.
-/

open PlanarAlgebraB PlanarAlgebraB.Presentation AnnularTL

universe u v w

namespace Checks.IrreducibleAnnularSubmodules

variable {L : ℕ → Type u} {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl}
  {V W : ∀ a, Submodule K (Φ.levelSpace a)}

/-- Two irreducible submodules, one inside the other, are equal. -/
theorem eq_of_le (hV : Φ.IsIrreducibleAnnularSubmodule V)
    (hW : Φ.IsIrreducibleAnnularSubmodule W) (h : ∀ a, W a ≤ V a) : W = V :=
  (hV.2.2 W hW.1 h).resolve_left fun h0 => hW.2.1.elim fun a ha => ha (h0 a)

open Classical in
/-- An irreducible submodule that is not zero at two boundaries, cut down to one of them, is no
irreducible submodule. -/
theorem not_isIrreducible_single (hV : Φ.IsIrreducibleAnnularSubmodule V) {a b : ShadedObj}
    (hab : b ≠ a) (hb : V b ≠ ⊥) :
    ¬ Φ.IsIrreducibleAnnularSubmodule fun c => if c = a then V c else ⊥ := fun h =>
  hb <| by
    have := congrFun (eq_of_le hV h fun c => by split_ifs <;> simp) b
    simpa [hab] using this.symm

end Checks.IrreducibleAnnularSubmodules
