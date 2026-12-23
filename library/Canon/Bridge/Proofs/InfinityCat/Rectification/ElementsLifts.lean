/-
Lifts of simplices of the relative nerve to simplices with slice sections.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.RelativeLifts
import Canon.Bridge.Proofs.InfinityCat.Rectification.Zigzag

/-!
# Lifts along the comparison of slice sections with the relative nerve

A vertex of the relative nerve of the rectified diagram is one with a slice section, and a
simplex whose boundary has slice sections has one up to a homotopy which is constant on the
boundary and in the base.

## Main results

* `InfinityCat.Rectification.hasVerticalLifts_elementsToRelativeNerve`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} {p : C ⟶ nerve I}

/-- Lifts of simplices of the relative nerve up to vertical homotopy. -/
theorem hasVerticalLifts_elementsToRelativeNerve (hp : IsCoCartesianFibration p) :
    HasVerticalLifts (elementsToRelativeNerve p) (relativeNerveBase (straighten p)) where
  vertex := exists_elementsToRelativeNerve_eq
  simplex k a y e := by
    obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.symm.surjective y
    obtain ⟨x, W, hx, h₀, h₁, hB⟩ := exists_sectionHomotopy hp a y e
    let v : (Δ[k + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))
    let σ := SSet.yonedaEquiv.symm
      (y : (Canon.relativeNerve (straighten p)).obj (op ⦋k + 1⦌)) ≫
        relativeNerveBase (straighten p)
    refine ⟨x, W, hx, h₀, h₁, hB, prism_hom_ext ?_ ?_ (c := σ.app _ v) ?_⟩
    · rw [← Category.assoc, hB, whiskerRight_fst_assoc, Category.assoc, e,
        Category.assoc]
    · rw [← Category.assoc, h₁, ι₁_fst_assoc]
    · exact σ_naturality_apply σ 0 v

end

end InfinityCat.Rectification
