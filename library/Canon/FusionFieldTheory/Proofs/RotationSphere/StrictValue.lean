/-
The strict values of a coherent transformation in the cobar construction of its target.
-/
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Iso

/-!
# Strict values of coherent transformations

A homotopy coherent transformation from `F` to `G` is a natural family of maps from `F` to the
cobar construction of `G`. Its value at an index in that construction is natural on the nose.

## Main definitions

* `FusionFieldTheory.strictValue`: the value at an index, natural by `strictValue_naturality`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace FusionFieldTheory

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}}

/-- The value at an index of a coherent transformation, in the cobar construction. -/
def strictValue (φ : coherentNat F G _⦋0⦌) (d : D) :
    F.obj d ⟶ (Canon.InjectiveReplacement.obj G).obj d :=
  lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
    ((Bridge.coherentNatIso F G).hom.app (op ⦋0⦌) φ).app d

/-- Strict values are natural on the nose. -/
@[reassoc]
theorem strictValue_naturality (φ : coherentNat F G _⦋0⦌) {d d' : D} (f : d ⟶ d') :
    F.map f ≫ strictValue φ d' =
      strictValue φ d ≫ (Canon.InjectiveReplacement.obj G).map f := by
  have h := ((Bridge.coherentNatIso F G).hom.app (op ⦋0⦌) φ).naturality f
  simp only [strictValue, Category.assoc]
  rw [← h]
  rfl

/-- The strict values of a precomposed transformation. -/
theorem strictValue_precomp (α : F' ⟶ F) (φ : coherentNat F G _⦋0⦌) (d : D) :
    strictValue ((coherentNat.precomp α G).app (op ⦋0⦌) φ) d = α.app d ≫ strictValue φ d := by
  have h := congrArg (fun t => t.app (op ⦋0⦌) φ) (Bridge.precomp_coherentNatIso α G)
  have h' := congrArg (fun t : (Canon.mapSpace F' (Canon.InjectiveReplacement.obj G)) _⦋0⦌ =>
    lift (𝟙 (F'.obj d)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ t.app d) h
  exact h'.trans rfl

end FusionFieldTheory
