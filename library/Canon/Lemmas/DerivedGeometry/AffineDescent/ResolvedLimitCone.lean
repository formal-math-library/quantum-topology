import Canon.Lemmas.DerivedGeometry.AffineDescent.ResolvedApex
import Canon.Lemmas.DerivedGeometry.AffineStack.LimitCone

/-!
# Limit cones of semifree algebras on the simplices

A coherent diagram of semifree algebras on a category equivalent to the small simplices whose
vertices have exact homology in positive degrees is the base of a limit cone of dg algebras: the
algebra at the apex resolves the connective algebra of its cones.

## Main results

* `DerivedGeometry.unitDiagram.exists_limitCone_of_hasExactVertexHomology`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat InfinityCat.ConeCylinder
  CoherentNerve

namespace DerivedGeometry.unitDiagram

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P]

/-- Diagrams with the same simplices along functors have the same unit diagram. -/
theorem eq_of_forall_app_eq {R R' : Type (u + 1)} [Category.{u + 1} R] [Category.{u + 1} R']
    {c : nerve R ⟶ DGAlgebra k} {w : P ⥤ R} {c' : nerve R' ⟶ DGAlgebra k} {w' : P ⥤ R'}
    (h : ∀ (n : ℕ) (σ : ComposableArrows P n),
      c.app (op ⦋n⦌) (σ ⋙ w) = c'.app (op ⦋n⦌) (σ ⋙ w')) :
    unitDiagram c w = unitDiagram c' w' := by
  have key : ∀ {D D' : ModuleDiagram k P},
      (∀ (n : ℕ) (σ : ComposableArrows P n), D.simplex σ = D'.simplex σ) → D = D' := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ hfg
    congr
    funext n σ
    exact hfg n σ
  exact key fun n σ => (simplex_eq c w σ).trans
    ((congrArg ((unitSection k).app (op ⦋n⦌)) (h n σ)).trans (simplex_eq c' w' σ).symm)

private theorem complex_comap (D : ModuleDiagram k (WithInitial P)) {h h'} :
    D.complex.comap WithInitial.incl =
      (⟨fun {_} x => D.simplex (x ⋙ WithInitial.incl), h, h'⟩ : ModuleDiagram k P).complex := by
  with_unfolding_all rfl

/-- The complex of the elements off the apex is that of the restricted diagram. -/
theorem complex_comap_incl {R : Type (u + 1)} [Category.{u + 1} R] (c : nerve R ⟶ DGAlgebra k)
    (v : WithInitial P ⥤ R) :
    (unitDiagram c v).complex.comap WithInitial.incl =
      (unitDiagram c (WithInitial.incl ⋙ v)).complex :=
  complex_comap _

/-- **A diagram with exact homology of vertices is the base of a limit cone.** -/
theorem exists_limitCone_of_hasExactVertexHomology [Algebra ℚ k] {Q : Type (u + 1)}
    [Category.{u + 1} Q] (c : nerve Q ⟶ DGAlgebra k) (e' : Q ⥤ SmallSimplex.{u})
    (u' : SmallSimplex.{u} ⥤ Q) (h : e' ⋙ u' = 𝟭 Q) (h' : u' ⋙ e' = 𝟭 SmallSimplex.{u})
    (hex : (unitDiagram c u').complex.HasExactVertexHomology) :
    ∃ c' : nerve (WithInitial Q) ⟶ DGAlgebra k, inclMap Q ≫ c' = c ∧
      IsQuasiIsoAtVertices (unitDiagram c' (WithInitial.map u')).complex.apexConeMap ∧
      IsLimitCone (SSet.stdSimplex.isTerminalObj₀.from (DGAlgebra k)) c' := by
  obtain ⟨C, c', hres₀, hC, hres⟩ := exists_coneResolvedDiagram c e' u' h h'
  obtain rfl : algebra c' (WithInitial.map u') .star = C := by
    refine (obj_app_comp (c := c') (w := WithInitial.map u')
      (ComposableArrows.mk₀ .star) ⟨0⟩).symm.trans ?_
    refine (congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 0))
      (semifreeAlgebras k).Obj => S.obj ⟨⟨0⟩⟩) ?_).trans
        (congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 0))
          (semifreeAlgebras k).Obj => S.obj ⟨⟨0⟩⟩) hC)
    exact congrArg (c'.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hΦ := hres.isQuasiIsoAtVertices (by
    rw [complex_comap_incl, eq_of_forall_app_eq (c' := c) (w' := u') fun n σ =>
      (congrArg (c'.app (op ⦋n⦌)) (?_ : σ ⋙ WithInitial.incl ⋙ WithInitial.map u' =
        (σ ⋙ u') ⋙ WithInitial.incl)).trans (hres₀ n (σ ⋙ u'))]
    · exact hex
    · rfl)
  refine ⟨c', ?_, hΦ, isLimitCone_of_unitDiagram e' u' h c' hΦ⟩
  ext n x
  exact hres₀ n.unop.len x

end DerivedGeometry.unitDiagram
