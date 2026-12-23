import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.EdgeGeneration
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.EdgeNerve
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.VertexPoints

/-!
# Arrows of edges generate the fundamental groupoid between vertices

The points at the vertices of a simplicial set and the arrows of its edges are the values of the map
to the nerve of the fundamental groupoid of its realisation.  All arrows between these points are
composites of arrows of edges and of their inverses.

## Main definitions and results

* `CobordismGeneral.Monodromy.point v`: the point at a vertex, as an object of the groupoid.
* `CobordismGeneral.Monodromy.edgeArrow e`: the arrow of an edge.
* `CobordismGeneral.Monodromy.forall_of_edgeArrow`: a property of arrows between points at vertices
  that is closed under composition and inverses and holds of the arrows of edges holds of all.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace CobordismGeneral.Monodromy

variable {X : SSet.{u}}

/-- The point at a vertex, as an object of the fundamental groupoid. -/
def point (v : X _⦋0⦌) : FundamentalGroupoid |X| :=
  nerveEquiv ((edgeNerve X).app (op ⦋0⦌) v)

/-- The arrow of an edge. -/
def edgeArrow {v w : X _⦋0⦌} (e : X.Edge v w) : point v ⟶ point w :=
  nerve.homEquiv (e.map (edgeNerve X))

theorem point_eq (v : X _⦋0⦌) : point v = FundamentalGroupoid.mk (X.toTopVertex v) :=
  congrArg FundamentalGroupoid.mk ((congrArg (SSet.toTopSimplexMap v)
    (Subsingleton.elim _ _)).trans (SSet.toTopVertex_eq v).symm)

theorem point_injective : Function.Injective (point (X := X)) := fun v w h =>
  toTopVertex_injective (congrArg FundamentalGroupoid.as
    ((point_eq v).symm.trans (h.trans (point_eq w))))

/-- A property of arrows between the points at vertices that is closed under composition and
inverses and holds of the arrows of edges holds of every arrow. -/
theorem forall_of_edgeArrow (P : ∀ v w : X _⦋0⦌, (point v ⟶ point w) → Prop)
    (hcomp : ∀ {u v w} (g : point u ⟶ point v) (h : point v ⟶ point w), P u v g → P v w h →
      P u w (g ≫ h))
    (hinv : ∀ {v w} (g : point v ⟶ point w), P v w g → P w v (inv g))
    (hedge : ∀ {v w} (e : X.Edge v w), P v w (edgeArrow e)) (v w : X _⦋0⦌)
    (g : point v ⟶ point w) : P v w g := by
  let Q : MorphismProperty (FundamentalGroupoid |X|) := fun a b g =>
    ∃ (v w : X _⦋0⦌) (hv : point v = a) (hw : b = point w), P v w (eqToHom hv ≫ g ≫ eqToHom hw)
  have hQ := forall_of_edgePath Q ?_ ?_ ?_ v w
    (eqToHom (point_eq v).symm ≫ g ≫ eqToHom (point_eq w))
  · obtain ⟨v', w', hv, hw, h⟩ := hQ
    obtain rfl := point_injective (hv.trans (point_eq v).symm)
    obtain rfl := point_injective ((point_eq w).trans hw)
    simpa using h
  · rintro a b c g h ⟨v, w, rfl, rfl, hg⟩ ⟨v', w', hv, rfl, hh⟩
    obtain rfl := point_injective hv
    exact ⟨_, _, rfl, rfl, by simpa using hcomp _ _ hg hh⟩
  · rintro a b g ⟨v, w, rfl, rfl, hg⟩
    exact ⟨_, _, rfl, rfl, by simpa using hinv _ hg⟩
  · intro s
    obtain ⟨h₀, h₁, h⟩ := edgeNerve_app_hom s
    let e : X.Edge (HigherCat.vertex s 0) (HigherCat.vertex s 1) := .mk s
      (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => X.map f.op s)
        (SimplexCategory.Hom.ext_zero_left (SimplexCategory.δ 1) _ rfl))
      (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => X.map f.op s)
        (SimplexCategory.Hom.ext_zero_left (SimplexCategory.δ 0) _ rfl))
    refine ⟨_, _, point_eq _, (point_eq _).symm, ?_⟩
    have he := hedge e
    change P _ _ (eqToHom _ ≫ ((edgeNerve X).app (op ⦋1⦌) s :
      ComposableArrows (FundamentalGroupoid |X|) 1).hom ≫ eqToHom _) at he
    rw [h] at he
    have key : ∀ {a b c d a' b' : FundamentalGroupoid |X|} (g : a ⟶ b) (p : c = a') (q : a' = a)
        (r : b = b') (t : b' = d), eqToHom p ≫ (eqToHom q ≫ g ≫ eqToHom r) ≫ eqToHom t =
          eqToHom (p.trans q) ≫ g ≫ eqToHom (r.trans t) := by
      rintro a b _ _ _ _ g rfl rfl rfl rfl
      simp
    exact (congrArg (P _ _) (key _ _ _ _ _)).mp he

end CobordismGeneral.Monodromy
