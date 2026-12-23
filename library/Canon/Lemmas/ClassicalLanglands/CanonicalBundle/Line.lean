import Canon.Lemmas.AlgebraicGeometry.NegativeTwist
import Canon.Lemmas.ClassicalLanglands.CanonicalBundle.Rank
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.FurtherNotions.CanonicalBundle.ProjectiveLine

/-!
# The canonical bundle of the projective line

The canonical bundle of the projective line is the line bundle `𝒪(-2)`, which has no global section
but zero, so it is not trivial.

## Main results

* `ClassicalLanglands.isEmpty_canonicalBundle_line_iso`
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme (canonicalBundle)

namespace ClassicalLanglands

/-- The canonical bundle of the projective line is not trivial. -/
theorem isEmpty_canonicalBundle_line_iso (k : Type u) [Field k] :
    IsEmpty (canonicalBundle (projectiveLine k).hom ≅ structureModule (projectiveLine k).left) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨b⟩ := FurtherNotions.nonempty_canonicalBundle_projectiveLine_iso k
  let φ := e.symm ≪≫ b
  let s : Γ(structureModule (projectiveLine k).left, ⊤) :=
    show Γ((projectiveLine k).left, ⊤) from 1
  have h0 : φ.hom.app ⊤ s = 0 := eq_zero_of_dual_twist_projectiveLine k two_ne_zero _
  have h1 : φ.inv.app ⊤ (φ.hom.app ⊤ s) = s := congrArg (fun f => f.app ⊤ s) φ.hom_inv_id
  have := (projectiveLine.isSmoothProjectiveCurve_hom k).connectedSpace
  have : Nonempty (⊤ : (projectiveLine k).left.Opens) := ⟨Classical.arbitrary _, trivial⟩
  exact one_ne_zero (α := Γ((projectiveLine k).left, ⊤))
    (h1.symm.trans ((congrArg _ h0).trans (map_zero _)))

end ClassicalLanglands
