/-
Paths of morphisms of Segal spaces.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.HomFamilies

/-!
# Paths of morphisms of Segal spaces

Two morphisms of a Segal space are homotopic if an edge with constant ends joins them, and so are
two 2-morphisms that an edge joins whose ends are constant in both directions.

## Main results

* `ComparisonTheorems.TCPresentation.π₀_mk_hom_eq`: an edge of morphisms gives a path.
* `ComparisonTheorems.TCPresentation.π₀_mk_hom_hom_eq`: an edge of 2-morphisms gives a path.
-/

universe w

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplicialSpace HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation

/-- An edge between morphisms from `x` to `y` whose ends are constant is an edge of the space of
these morphisms. -/
theorem exists_edge_hom {n : ℕ} {X : MultiSimplicialSpace.{w} (n + 1)} {x y : X.Object}
    {k : MultiSimplex n} {f g : ((Hom x y).obj (op k)) _⦋0⦌} (e : SSet.Edge f.1 g.1)
    (he : ∀ i : Fin 2, SSet.yonedaEquiv.symm e.edge ≫
      (X.slice.map (SimplexCategory.δ i).op).app (op k) =
        SSet.const (objectSimplex (![y, x] i) k)) :
    ∃ e' : SSet.Edge f g, e'.edge.1 = e.edge := by
  obtain ⟨φ, hφ⟩ := exists_hom_family he
  have h : (SSet.yonedaEquiv φ).1 = e.edge :=
    (congrArg SSet.yonedaEquiv hφ).trans (Equiv.apply_symm_apply _ _)
  let Z : SSet.{w} := (X.slice.obj (op ⦋1⦌)).obj (op k)
  exact ⟨SSet.Edge.mk (SSet.yonedaEquiv φ)
    (Subtype.ext ((congrArg (fun z : Z _⦋1⦌ => Z.δ 1 z) h).trans e.src_eq))
    (Subtype.ext ((congrArg (fun z : Z _⦋1⦌ => Z.δ 0 z) h).trans e.tgt_eq)), h⟩

/-- Two morphisms from `x` to `y` are homotopic if an edge with constant ends joins them. -/
theorem π₀_mk_hom_eq {n : ℕ} {X : MultiSimplicialSpace.{w} (n + 1)} {x y : X.Object}
    {f g : (Hom x y).Object} (e : SSet.Edge f.1 g.1)
    (he : ∀ i : Fin 2, SSet.yonedaEquiv.symm e.edge ≫
      (X.slice.map (SimplexCategory.δ i).op).app (op (MultiSimplex.zero n)) =
        SSet.const (objectSimplex (![y, x] i) (MultiSimplex.zero n))) :
    SSet.π₀.mk f = SSet.π₀.mk g :=
  (exists_edge_hom e he).elim fun e' _ => SSet.π₀.sound e'

/-- Two 2-morphisms from `f` to `g` are homotopic if an edge joins them whose ends are constant in
both directions. -/
theorem π₀_mk_hom_hom_eq {n : ℕ} {X : MultiSimplicialSpace.{w} (n + 2)} {x y : X.Object}
    {f g : (Hom x y).Object} {F G : (Hom f g).Object} (e : SSet.Edge F.1.1 G.1.1)
    (he : ∀ i : Fin 2, SSet.yonedaEquiv.symm e.edge ≫
      (X.slice.map (SimplexCategory.δ i).op).app
        (op ((MultiSimplex.cons n).obj (⦋1⦌, MultiSimplex.zero n))) =
          SSet.const (objectSimplex (![y, x] i) _))
    (he1 : ∀ i : Fin 2, SSet.yonedaEquiv.symm e.edge ≫
      (X.slice.obj (op ⦋1⦌)).map ((MultiSimplex.cons n).map (X := (⦋0⦌, MultiSimplex.zero n))
        (Y := (⦋1⦌, MultiSimplex.zero n)) (SimplexCategory.δ i, 𝟙 _)).op =
          SSet.const (objectSimplex (![g, f] i) (MultiSimplex.zero n)).1) :
    SSet.π₀.mk F = SSet.π₀.mk G := by
  obtain ⟨e', h⟩ := exists_edge_hom (k := (MultiSimplex.cons n).obj (⦋1⦌, MultiSimplex.zero n))
    (f := F.1) (g := G.1) e he
  refine π₀_mk_hom_eq e' fun i => ?_
  ext l σ
  refine Subtype.ext ?_
  have := congrArg (fun φ => φ.app l σ) (he1 i)
  rw [← h] at this
  exact this

end ComparisonTheorems.TCPresentation
