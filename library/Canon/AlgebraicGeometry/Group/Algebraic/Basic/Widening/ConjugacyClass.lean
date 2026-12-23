import Canon.AlgebraicGeometry.Group.Algebraic.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LocalField.Basic

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.ConjugacyClassWidening

open CategoryTheory

/-- The constant group functor `S₃` on `𝔽₂`-algebras: every `𝔽₂`-algebra goes to the symmetric
group on three letters, every map to the identity. -/
abbrev permThree : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0} :=
  (Functor.const (CommAlgCat.{0} (ZMod 2))).obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- The widening at `𝔽₂`: no valuative relation and topology make `𝔽₂` a non-archimedean local
field; for the constant group `S₃` and `γ = (0 1)`, the orbit `O(γ)` holds `(1 2)`, which is not
the image of `γ`, and `(1 2)` is an `𝔽₂`-point of `O(γ)`. -/
theorem widening_zmod_two :
    (∀ [ValuativeRel (ZMod 2)] [TopologicalSpace (ZMod 2)],
        ¬ IsNonarchimedeanLocalField (ZMod 2)) ∧
      (show permThree.obj (.of (ZMod 2) (AlgebraicClosure (ZMod 2))) from Equiv.swap 1 2) ∈
        geometricOrbit permThree (show permThree.obj (.of (ZMod 2) (ZMod 2)) from Equiv.swap 0 1) ∧
      (show permThree.obj (.of (ZMod 2) (AlgebraicClosure (ZMod 2))) from Equiv.swap 1 2) ≠
        (permThree.map (CommAlgCat.ofHom (Algebra.ofId (ZMod 2) (AlgebraicClosure (ZMod 2))))).hom
          (show permThree.obj (.of (ZMod 2) (ZMod 2)) from Equiv.swap 0 1) ∧
      (show permThree.obj (.of (ZMod 2) (ZMod 2)) from Equiv.swap 1 2) ∈
        orbitRationalPoints permThree
          (show permThree.obj (.of (ZMod 2) (ZMod 2)) from Equiv.swap 0 1) := by
  refine ⟨fun h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨γ, h0, h1⟩ := (inferInstance : ValuativeRel.IsNontrivial (ZMod 2)).condition
    obtain ⟨x, rfl⟩ := ValuativeRel.valuation_surjective γ
    rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl
    · exact h0 (map_zero _)
    · exact h1 (map_one _)
  · change IsConj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
    exact isConj_iff.mpr ⟨Equiv.swap 0 2, by decide⟩
  · change Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 0 1
    decide
  · change IsConj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
    exact isConj_iff.mpr ⟨Equiv.swap 0 2, by decide⟩

end AlgebraicGeometry.AffineGroupScheme.ConjugacyClassWidening
