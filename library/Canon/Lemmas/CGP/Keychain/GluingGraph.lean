/-
The graphs and the weights in the gluing of the two halves of the keychain.
-/
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.UnionGluing
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.CGP.Keychain.Circles

/-!
# Gluing the graphs of the two halves

For the gluing `CGP.Keychain.isGluing_halves` of the two halves of `S² × S¹`, the vertical
ribbons over the marked points of `Ŝ_k` in the two halves give the three circles, and the Maslov
index of the gluing along two spheres is `0`.

## Main results

* `CGP.Keychain.support_gluing`, `CGP.Keychain.figure_gluing`: the clauses on the graphs.
* `CGP.Keychain.exists_maslovIndexB_eq_zero`: the clause on the weights.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Manifold QuantumGroup.UnrolledSl2 Set

noncomputable section

namespace CGP

namespace Keychain

variable {r : ℕ} [NeZero r]

variable (r) in
/-- The decorated points of the vertical ribbons over the marked points of `Ŝ_k` in the open
cylinder over the sphere. -/
def verticalFigure (k : ℤ) :
    Set (Σ y : (cylinder (ClosedOrientedManifold.sphere 2)).carrier,
      TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × WeightModuleB r) :=
  {z | ∃ p ∈ (sphere r k).marks, ∃ t ∈ Ioo (0 : ℝ) 1,
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = ⟨cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt,
        (a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => cylinderPoint (ClosedOrientedManifold.sphere 2) u
              p.pt) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint (ClosedOrientedManifold.sphere 2) t) p.pt
            (-p.vec) +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => cylinderPoint (ClosedOrientedManifold.sphere 2)
              u p.pt) t 1,
        p.colour⟩}

variable {hr : Odd r} {k : ℤ} {β : ℝ → ℝ}
  {T₁ : CobordismGraph (S := DecoratedSurface.empty r) (S' := surface hr k) inHalf}
  {T₂ : CobordismGraph (S := surface hr k) (S' := DecoratedSurface.empty r) outHalf}
  {T : CobordismGraph (S := DecoratedSurface.empty r) (S' := DecoratedSurface.empty r)
    closedBordism}

/-- **The points of the glued graph.**  The circles are the images of the ribbons of the two
halves. -/
theorem support_gluing (hβ : IsCylinderReparam β)
    (h₁ : ∀ z, z ∈ T₁.support ↔ cylinderProj (ClosedOrientedManifold.sphere 2) z ∈ MarkedPoint.pt ''
        (sphere r k).marks)
    (h₂ : ∀ z, z ∈ T₂.support ↔ cylinderProj (ClosedOrientedManifold.sphere 2) z ∈ MarkedPoint.pt ''
        (sphere r k).marks)
    (h : T.support = circlesSupport r k) :
    T.support = halfMap β 0 '' T₁.support ∪ halfMap β 1 '' T₂.support := by
  rw [h, show T₁.support = _ from Set.ext h₁, show T₂.support = _ from Set.ext h₂]
  exact (image_halfMap_union_eq_circlesSupport hβ k).symm

/-- **The glued figure.**  Off the seam the circles are the images of the ribbons of the two
halves, and there is no coupon. -/
theorem figure_gluing (hβ : IsCylinderReparam β)
    (h₁ : T₁.figure = ((verticalFigure r k, ∅) : ManifoldFigure r (cylinder
        (ClosedOrientedManifold.sphere 2)).carrier)) 
    (h₂ : T₂.figure = ((verticalFigure r k, ∅) : ManifoldFigure r (cylinder
        (ClosedOrientedManifold.sphere 2)).carrier))
    (h : T.figure = ((circlesFigure r k univ, ∅) : ManifoldFigure r Space)) :
    {z ∈ T.figure.1 | z.1 ∉ range (halfMap β 0 ∘ inHalf.outEnd)} =
        (T₁.figure.map (X := inHalf.carrier) (halfMap β 0)).1 ∪
          (T₂.figure.map (X := outHalf.carrier) (halfMap β 1)).1 ∧
      T.figure.2 = (T₁.figure.map (X := inHalf.carrier) (halfMap β 0)).2 ∪
        (T₂.figure.map (X := outHalf.carrier) (halfMap β 1)).2 := by
  refine ⟨?_, ?_⟩
  · exact ((congrArg
      (fun F : ManifoldFigure r Space => {z ∈ F.1 | z.1 ∉ range (halfMap β 0 ∘ inHalf.outEnd)})
      h).trans (circlesFigure_off_seam hβ k)).trans (congrArg₂ (· ∪ ·)
        (image_halfMap_verticalFigure hβ 0 k (F := T₁.figure) (congrArg Prod.fst h₁))
        (image_halfMap_verticalFigure hβ 1 k (F := T₂.figure) (congrArg Prod.fst h₂))).symm
  · exact (congrArg Prod.snd h).trans (union_empty_iff.2
      ⟨image_eq_empty.2 (congrArg Prod.snd h₁), image_eq_empty.2 (congrArg Prod.snd h₂)⟩).symm

/-- The two spheres have no first real cohomology. -/
theorem subsingleton_singularCohomology_surface (hr : Odd r) (k : ℤ) :
    Subsingleton (singularCohomologyB ℝ (surface hr k).surface.carrier ℝ 1) :=
  have : Subsingleton (singularCohomologyB ℝ (mirrorSphere hr k).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have : Subsingleton (singularCohomologyB ℝ (sphere r k).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  DecoratedCobordism.subsingleton_singularCohomology_sum_of_subsingleton _ _

/-- **The Maslov index of the gluing** along the two spheres is `0`. -/
theorem exists_maslovIndexB_eq_zero (hr : Odd r) (k : ℤ) :
    ∃ B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ (surface hr k).surface.carrier ℝ 1),
      (surface hr k).surface.IsCupPairing (p := 1) (q := 1) ℝ B ∧
        ∀ L₁ L₂ L₃, B.maslovIndexB L₁ L₂ L₃ = 0 := by
  have := subsingleton_singularCohomology_surface hr k
  obtain ⟨B, hB, -⟩ := (surface hr k).toExtendedSurface.isLagrangian
  exact ⟨B, hB, fun _ _ _ => LinearMap.BilinForm.maslovIndex_of_subsingleton _ _ _ _⟩

end Keychain

end CGP
