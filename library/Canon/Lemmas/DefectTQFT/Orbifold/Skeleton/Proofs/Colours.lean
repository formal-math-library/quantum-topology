/-
Graphs along the dual of a triangulation with any morphisms at the points.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Points
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Colours

/-!
# Graphs along the dual of a triangulation with any morphisms at the points

## Main results

* `DefectTQFT.colour_eq_in`, `DefectTQFT.colour_eq_out`: the lines at the ends have the colours of
  the marked points there.
* `DefectTQFT.exists_isAlongDual_of_pointMaps`: the lines can have any other colours, and the points
  any morphisms.
-/

open CategoryTheory DGGPR FurtherTheorems.GeneralisedOrbifolds
open MonoidalCategory hiding tensorList
open RibbonGraphB (tensorList)
open RibbonGraphB.Assembly (arrow_mk_eqToHom)
open DefectTQFT.SpecialOrbifoldDatum (legFaces)
open Supplements (surfaceWithPunctures)
open scoped Manifold

noncomputable section

universe v u v' u'

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {M₀ : τ.toTriangulation.Simplex 2 → C}
  {M₁ : τ'.toTriangulation.Simplex 2 → C}
  {G : CobordismGraph (S := surfaceWithPunctures S τ M₀) (S' := surfaceWithPunctures S' τ' M₁) W}
  {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {M : t.toTriangulation.Simplex 2 → C}

/-- The lines that begin at the incoming end have the colours of its points. -/
theorem colour_eq_in (h : IsAlongDual (R := surfaceWithPunctures S τ M₀)
      (R' := surfaceWithPunctures S' τ' M₁) t G line point)
    (hM : ∀ ρ, G.diagram.colouring.ribbon ρ = M (line ρ)) (F : t.toTriangulation.Simplex 2)
    (s : τ.toTriangulation.Simplex 2) (hF : F.1 = s.1.image t.inVertex) : M F = M₀ s := by
  obtain ⟨ρ, hρ⟩ := exists_endsAt_in G (p := dualPuncture τ s (M₀ s)) ⟨s, rfl⟩
  rw [← line_eq_of_endsAt_in h hF hρ rfl, ← hM]
  exact hρ.colour_eq

/-- The lines that end at the outgoing end have the colours of its points. -/
theorem colour_eq_out (h : IsAlongDual (R := surfaceWithPunctures S τ M₀)
      (R' := surfaceWithPunctures S' τ' M₁) t G line point)
    (hM : ∀ ρ, G.diagram.colouring.ribbon ρ = M (line ρ)) (F : t.toTriangulation.Simplex 2)
    (s : τ'.toTriangulation.Simplex 2) (hF : F.1 = s.1.image t.outVertex) : M F = M₁ s := by
  obtain ⟨ρ, hρ⟩ := exists_endsAt_out G (p := dualPuncture τ' s (M₁ s)) ⟨s, rfl⟩
  rw [← line_eq_of_endsAt_out h hF hρ rfl, ← hM]
  exact hρ.colour_eq

omit [RightRigidCategory C] in
/-- The lines at a base of the coupon of a tetrahedron. -/
theorem tensorList_legFaces (N : Fin 4 → C) (ε : ℤˣ) (top : Bool) :
    tensorList ((legFaces ε top).map N) =
      lineProduct N (bif top then decide (ε = 1) else !decide (ε = 1)) := by
  obtain rfl | rfl := Int.units_eq_one_or ε <;> cases top <;> rfl

/-- **Graphs along the dual** of a triangulation may have any colours and any morphisms, in any
category; legs that continue the coupons smoothly go on doing so. -/
theorem exists_isAlongDual_of_pointMaps {V : Type u'} [Category.{v'} V] [MonoidalCategory V]
    [RightRigidCategory V] (h : IsAlongDual (R := surfaceWithPunctures S τ M₀)
      (R' := surfaceWithPunctures S' τ' M₁) t G line point) {M : t.toTriangulation.Simplex 2 → V}
    (f : PointMaps t M) {N₀ : τ.toTriangulation.Simplex 2 → V}
    {N₁ : τ'.toTriangulation.Simplex 2 → V}
    (h₀ : ∀ s F, F.1 = s.1.image t.inVertex → N₀ s = M F)
    (h₁ : ∀ s F, F.1 = s.1.image t.outVertex → N₁ s = M F) :
    ∃ (R : CobordismGraph (S := surfaceWithPunctures S τ N₀)
        (S' := surfaceWithPunctures S' τ' N₁) W)
      (line : Fin R.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
      (point : Fin R.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
      IsAlongDual (R := surfaceWithPunctures S τ N₀) (R' := surfaceWithPunctures S' τ' N₁) t R line
        point ∧ (∀ ρ, R.diagram.colouring.ribbon ρ = M (line ρ)) ∧
      (∀ c, Arrow.mk (R.diagram.colouring.coupon c) = Arrow.mk (f (point c))) ∧
      (G.diagram.HasSmoothCoupons → R.diagram.HasSmoothCoupons) := by
  obtain ⟨R, line, point, hR, hM, hf, hs⟩ := exists_isAlongDual_of_colours_hasSmoothCoupons h M
    (fun s => eqToHom (tensorList_legFaces (fun i => M (s.face i)) _ false) ≫ f s ≫
      eqToHom (tensorList_legFaces (fun i => M (s.face i)) _ true).symm) h₀ h₁
  exact ⟨R, line, point, hR, hM, fun c => (hf c).trans (arrow_mk_eqToHom _ _ _), hs⟩

end DefectTQFT

end
