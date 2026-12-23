/-
The identity cobordism of a link with singular bundle data is unique up to equivalence.
-/
import Canon.Lemmas.AdditionalLemmas.SingularCobordism.Cylinder
import Canon.Lemmas.AdditionalLemmas.SingularCobordism.Equiv

/-!
# Uniqueness of the identity cobordism

A cobordism with singular bundle data that is a product with the unit interval is equivalent to the
cylinder `[0, 1] × (Y, K, P)`, so any two of them represent the same morphism.
-/

open Set Topology MulOpposite InstantonFloer
open Manifold.ProdOverHalfSpace
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.SingularCobordism

variable {Z : SingularLink}

/-- A cylinder is equivalent to the product with the unit interval. -/
theorem equiv_cylinder {c : SingularLinkCobordism Z Z} (h : c.IsCylinder) :
    c.Equiv (cylinder Z) := by
  obtain ⟨ψ, hψ, hS, Ψ, hc, hi, hp, hg, hr, h₁, h₀⟩ := h
  let e := ProductData.total (toProdHomeomorph Z.Y) Z.bundleData (isClosed_link Z)
  let ψ₀ := BordismB.cylinderDiffeomorphSwap (base Z.toOrientedThreeManifold)
  have hψ₀ := isCylinder_orientedCylinder (base Z.toOrientedThreeManifold) Z.orientation
  let χ : c.toOrientedCobordism.Iso (cylinder Z).toOrientedCobordism :=
    { toDiffeomorph := ψ.trans ψ₀.symm
      isPreserving := hψ.1
      comp_incl := by
        rintro (y | y)
        · exact (congrArg ψ₀.symm ((hψ.2 y).1.trans (hψ₀.2 y).1.symm)).trans
            (ψ₀.symm_apply_apply _)
        · exact (congrArg ψ₀.symm ((hψ.2 y).2.trans (hψ₀.2 y).2.symm)).trans
            (ψ₀.symm_apply_apply _) }
  have hχ : χ.toDiffeomorph '' c.surface = (cylinder Z).surface :=
    (image_comp ψ₀.symm ψ c.surface).trans ((congrArg (ψ₀.symm '' ·) (hS.trans
      (image_cylinderOver (base Z.toOrientedThreeManifold) Z.link).symm)).trans
        (ψ₀.toEquiv.symm_image_image _))
  refine ⟨χ, hχ, ∅, finite_empty, empty_disjoint _, fun r => e ((Ψ r).2, (Ψ r).1),
    ⟨(e.continuous.comp ((continuous_snd.comp hc).prodMk (continuous_fst.comp hc))).continuousOn,
      fun r _ r' _ h => hi ?_, fun r _ => ⟨?_, fun g => ?_, hr r⟩⟩, ?_⟩
  · have h := e.injective h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · exact (ProductDouble.proj_lift (toProdHomeomorph Z.Y) Z.bundleData.cover _ _).trans
      (congrArg ψ₀.symm (hp r))
  · simp only [hg]
    exact (ProductData.smul_total (isClosed_link Z) _ _ g).symm
  · rintro (q | q)
    · simp only [h₁]
      rfl
    · simp only [h₀]
      rfl

/-- **The identity is unique.**  Any two cylinders on one object are equivalent. -/
theorem equiv_of_isCylinder {c c' : SingularLinkCobordism Z Z} (h : c.IsCylinder)
    (h' : c'.IsCylinder) : c.Equiv c' :=
  equiv_trans (equiv_cylinder h) (equiv_symm (equiv_cylinder h'))

end AdditionalLemmas.SingularCobordism
