/-
Points of affine prestacks that are given by maps of animated algebras.
-/
import Canon.DerivedGeometry.ClosedSupport
import Canon.Lemmas.DerivedGeometry.EtaleLift.UnderPiZeroInitial

/-!
# Points of edges

A map `A → B` of animated algebras is a point of `Spec A` over `B`.  On components it is the map
`π₀ A → π₀ B`, as an algebra under `π₀ A`.

## Main results

* `DerivedGeometry.Prestack.underPiZero_edgePoint`: the algebra of components under `π₀ A`.
* `DerivedGeometry.Prestack.edgePoint_id_eq`: the identity point.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Morphisms with one chain give one object under their source. -/
theorem underMk_eq_of_mk₁_eq {C : Type (u + 1)} [Category.{u} C] {a b b' : C} (f : a ⟶ b)
    (g : a ⟶ b') (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) :
    Under.mk f = Under.mk g := by
  obtain rfl : b = b' := congrArg (fun c : ComposableArrows C 1 => c.obj 1) h
  have h' := Functor.congr_hom h (homOfLE (Fin.zero_le (1 : Fin 2)))
  have h'' : f = g := h'.trans ((Category.id_comp _).trans (Category.comp_id _))
  rw [h'']

variable {A B : (animatedAlgebras k) _⦋0⦌}

/-- The edge of the point of an edge is that edge. -/
theorem structureEdge_edgePoint (e : SSet.Edge A B) :
    animatedAlgebras.structureEdge A (Spec.edgePoint e) = e.edge :=
  SSet.yonedaEquiv_symm_app_id e.edge

/-- `π₀` of the edge of a vertex of the slice is its structure map. -/
theorem mk₁_underStructure (s : (animatedAlgebras.algebrasUnder A) _⦋0⦌) :
    ComposableArrows.mk₁ (animatedAlgebras.underStructure A s) =
      (animatedAlgebras.piZero k).app _ (animatedAlgebras.structureEdge A s) :=
  (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)

/-- The point of an edge of animated algebras lies over the object of that edge under `π₀`. -/
theorem underPiZero_edgePoint (e : SSet.Edge A B) :
    (animatedAlgebras.underPiZero A).app _ (Spec.edgePoint e) =
      nerveEquiv.symm (Under.mk (nerve.homEquiv (e.map (animatedAlgebras.piZero k)))) := by
  refine (InfinityCat.nerveLift_app_zero _ _ _ _ (Spec.edgePoint e)).trans
    (congrArg nerveEquiv.symm ?_)
  refine underMk_eq_of_mk₁_eq _ _ ((mk₁_underStructure _).trans ?_)
  rw [structureEdge_edgePoint]
  exact ((nerve.mk₁_homEquiv_apply (e.map (animatedAlgebras.piZero k))).trans
    (ComposableArrows.mk₁_hom _)).symm

/-- The identity point is the point of the degenerate edge. -/
theorem edgePoint_id_eq : Spec.edgePoint (SSet.Edge.id A) = Spec.identityPoint A := by
  have h₁ : SSet.yonedaEquiv.symm (SSet.Edge.id A).edge = SSet.const A := by
    rw [Equiv.symm_apply_eq]
    exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (animatedAlgebras k).map θ.op A)
      (Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0))
  have h : CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) Δ[1] ≫
      SSet.yonedaEquiv.symm (SSet.Edge.id A).edge = SSet.const A := by
    rw [h₁, SSet.comp_const]
  have key : ∀ {K X : SSet.{u + 1}} {p : K ⟶ X} {h h' : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}, h = h' →
      ∀ hp hx hp' hx', InfinityCat.altSlice.coconeVertexOf (p := p) h x hp hx =
        InfinityCat.altSlice.coconeVertexOf (p := p) h' x hp' hx' := by
    rintro K X p h h' x rfl hp hx hp' hx'
    rfl
  exact key h _ _ _ _

/-- The identity point lies over the identity of `π₀ A`. -/
theorem underPiZero_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    (animatedAlgebras.underPiZero A).app (op ⦋0⦌) (Spec.identityPoint A) =
      nerveEquiv.symm (Under.mk (𝟙 ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1)))) := by
  rw [← edgePoint_id_eq]
  refine (underPiZero_edgePoint (SSet.Edge.id A)).trans
    (congrArg (fun f => nerveEquiv.symm (Under.mk f)) ?_)
  exact (congrArg nerve.homEquiv (SSet.Edge.map_id A (animatedAlgebras.piZero k))).trans
    (nerve.homEquiv_id _)

end DerivedGeometry.Prestack

end
