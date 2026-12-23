/-
The legs of a graph of dual shape and the system of the triangulation.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualShape
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BordismSystem

/-!
# Legs of a graph of dual shape

The ribbons of a graph of dual shape are the arcs of the system of tetrahedra in the reversed
order of the vertices: at the coupon of a tetrahedron they are attached by the same bases in the
same order, each at its end away from or into the face as the direction says, and a ribbon to a
free face is free at its other end.  The colours do not matter.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.HasDualLegs`: the legs of a dual graph.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.legs_eq`: the legs of a coupon.
* `FieldTheoryResults.Orbifold.Rigidity.mem_legs_of_face`: the leg to a face.
* `FieldTheoryResults.Orbifold.Rigidity.exists_eq_triangle`: every triangle is a face of the system.
* `FieldTheoryResults.Orbifold.Rigidity.triangle_eq_iff`: faces are glued when they are one triangle.
* `FieldTheoryResults.Orbifold.Rigidity.isFree_of_mate_eq_none`: the far end at a free face is free.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SpecialOrbifoldDatum RibbonGraphB

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

section Triangles

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}

/-- The triangle of a face of the system. -/
def triangleAt (a : Fin (orbifoldSystem t).card × Fin 4) : t.toTriangulation.Simplex 2 :=
  (orbifoldTet t a.1).face a.2.rev

/-- The faces of the lines at a base of a coupon, as triangles of the system. -/
theorem map_legFaces (k : Fin (orbifoldSystem t).card) (top : Bool) :
    (legFaces (t.sign (orbifoldTet t k)) top).map (orbifoldTet t k).face =
      [triangleAt (k, (orbifoldSystem t).port k top 0),
        triangleAt (k, (orbifoldSystem t).port k top 1)] := by
  have hp := orbifoldSystem_positive t k
  rcases Int.units_eq_one_or (t.sign (orbifoldTet t k)) with h | h <;> cases top <;>
    simp [legFaces, TetraSystem.port, hp, h, triangleAt, Fin.rev]

/-- Every triangle is a face of a tetrahedron of the system. -/
theorem exists_eq_triangle (f : t.toTriangulation.Simplex 2) : ∃ a, triangleAt (t := t) a = f := by
  obtain ⟨σ, hσ⟩ := t.exists_tetrahedron f.2.1
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq hσ
  exact ⟨((orbifoldTet t).symm σ, i.rev), by simp [triangleAt, hi]⟩

/-- Faces have one triangle when they are one or glued. -/
theorem triangle_eq_iff (a b : Fin (orbifoldSystem t).card × Fin 4) :
    triangleAt a = triangleAt b ↔ a = b ∨ (orbifoldSystem t).mate a = some b := by
  constructor
  · intro h
    by_cases hne : orbifoldTet t b.1 = orbifoldTet t a.1
    · refine Or.inl ?_
      have h1 : b.1 = a.1 := (orbifoldTet t).injective hne
      obtain ⟨k, i⟩ := a
      obtain ⟨l, j⟩ := b
      obtain rfl : l = k := h1
      by_contra hij
      have hj : (orbifoldTet t l).vertex j.rev ∈ ((orbifoldTet t l).face i.rev).1 :=
        Finset.mem_erase.2 ⟨fun e => hij (Prod.ext rfl
          (Fin.rev_injective ((orbifoldTet t l).vertex.injective e)).symm),
          Finset.orderEmbOfFin_mem _ _ _⟩
      change (orbifoldTet t l).face i.rev = (orbifoldTet t l).face j.rev at h
      rw [h] at hj
      exact (Finset.mem_erase.1 hj).1 rfl
    · exact Or.inr ((mate_orbifoldSystem t a b).2 ⟨hne, h.symm⟩)
  · rintro (rfl | h)
    · rfl
    · exact ((mate_orbifoldSystem t a b).1 h).2.symm

end Triangles

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {F F' : BordismB.ClosedOrientedManifold 2} {X : BordismB F F'} {τ : OrderedTriangulation F}
  {τ' : OrderedTriangulation F'} {t : BordismTriangulation X τ τ'}
  {G : CobordismGraph (S := R) (S' := R') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- **The legs of a dual graph**, which see neither its colours nor how it is drawn. -/
structure HasDualLegs (G : CobordismGraph (S := R) (S' := R') W)
    (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3) : Prop where
  /-- No ribbon is an annulus. -/
  annular_eq_false : ∀ ρ, G.diagram.graph.annular ρ = false
  /-- The legs of a coupon are the lines to the faces, in their order and directions. -/
  legs : ∀ c top, (G.diagram.graph.legs c top).map (fun b => ribbonAt b.1) =
      (legFaces (t.sign (couponAt c)) top).map (couponAt c).face ∧
    ∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b (!top) = true

/-- **The legs of a coupon** are the bases of the ribbons of the faces of the system in their
order, each by the end that the direction of its ribbon gives. -/
theorem legs_eq (hG : HasDualLegs G ribbonAt couponAt) {c : Fin G.diagram.graph.coupons}
    {a : Fin (orbifoldSystem t).card} (hc : couponAt c = orbifoldTet t a) (top : Bool) :
    G.diagram.graph.legs c top = ([0, 1] : List (Fin 2)).map fun i =>
      (ribbonAt.symm (triangleAt (a, (orbifoldSystem t).port a top i)),
        G.diagram.graph.dir (ribbonAt.symm (triangleAt (a, (orbifoldSystem t).port a top i))) ==
          !top) := by
  obtain ⟨hm, hu⟩ := hG.legs c top
  rw [hc, map_legFaces] at hm
  have key : ∀ b ∈ G.diagram.graph.legs c top, ∀ f, ribbonAt b.1 = f →
      b = (ribbonAt.symm f, G.diagram.graph.dir (ribbonAt.symm f) == !top) := fun b hb f e => by
    obtain ⟨ρ, x⟩ := b
    subst e
    have h := hu _ hb
    rw [Equiv.symm_apply_apply]
    simp only [RibbonGraphB.upward] at h
    refine Prod.ext rfl ?_
    revert h
    cases top <;> cases x <;> cases G.diagram.graph.dir ρ <;> simp
  rcases hL : G.diagram.graph.legs c top with _ | ⟨b, _ | ⟨b', _ | ⟨b'', L⟩⟩⟩ <;> rw [hL] at hm <;>
    simp at hm
  rw [hL] at key
  simp only [List.map_cons, List.map_nil]
  rw [key b (by simp) _ hm.1, key b' (by simp) _ hm.2]

/-- **The leg to a face** leaves the coupon of its tetrahedron by the base of the side of the
face. -/
theorem mem_legs_of_face (hG : HasDualLegs G ribbonAt couponAt)
    {c : Fin G.diagram.graph.coupons} {a : Fin (orbifoldSystem t).card × Fin 4}
    (hc : couponAt c = orbifoldTet t a.1) :
    (ribbonAt.symm (triangleAt a), G.diagram.graph.dir (ribbonAt.symm (triangleAt a)) ==
      !(orbifoldSystem t).outgoing a) ∈
        G.diagram.graph.legs c ((orbifoldSystem t).outgoing a) := by
  obtain ⟨i, hi⟩ := (orbifoldSystem t).exists_port a
  rw [legs_eq hG hc, List.mem_map]
  exact ⟨i, by fin_cases i <;> simp, by rw [hi]⟩

/-- **At a free face the far end of the ribbon is free.** -/
theorem isFree_of_mate_eq_none (hG : HasDualLegs G ribbonAt couponAt)
    {a : Fin (orbifoldSystem t).card × Fin 4} (hm : (orbifoldSystem t).mate a = none) :
    G.diagram.graph.IsFree (ribbonAt.symm (triangleAt a),
      G.diagram.graph.dir (ribbonAt.symm (triangleAt a)) == (orbifoldSystem t).outgoing a) := by
  refine ⟨hG.annular_eq_false _, fun c top hb => ?_⟩
  obtain ⟨l, hl⟩ := (orbifoldTet t).surjective (couponAt c)
  rw [legs_eq hG hl.symm, List.mem_map] at hb
  obtain ⟨i, -, he⟩ := hb
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 he
  obtain e | e := (triangle_eq_iff a _).1 (ribbonAt.symm.injective e₁).symm
  · rw [e, TetraSystem.outgoing_port] at e₂
    revert e₂
    cases top <;> cases G.diagram.graph.dir (ribbonAt.symm _) <;> simp
  · rw [hm] at e
    exact Option.some_ne_none _ e.symm

/-- A graph of dual shape has the legs of a dual graph. -/
theorem _root_.FieldTheoryResults.Orbifold.IsDualShape.hasDualLegs [BraidedCategory C] {k : Type w} [Field k]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
    {D : SpecialOrbifoldDatum k θ} {S S' : BordismB.ExtendedSurface}
    {W : BordismB S.surface S'.surface} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} {t : BordismTriangulation W τ τ'}
    {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
    {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
    {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
    (hG : IsDualShape t G ribbonAt couponAt) : HasDualLegs G ribbonAt couponAt :=
  ⟨hG.annular_eq_false, hG.legs⟩

end FieldTheoryResults.Orbifold.Rigidity

end
