import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram
import Canon.Lemmas.Quasicategory.InitialVertex

/-!
# The legs of cones and cocones

A cone or cocone on a diagram `p : K ⟶ X` is an object of `X`, its apex, with a natural
transformation between the constant diagram and `p`.  Its leg at a vertex `k` of `K` is the
component of this transformation at `k`, an edge between the apex and `p k`.

A limit or a colimit of a diagram is a limit cone or a colimit cocone; its apex is the limit or
colimit object and its legs are the projections or structure maps.

Here `X` is any simplicial set; the infinity-categories of the source are the quasi-categories
among them.

## Main definitions

* `InfinityCat.DiagramColimit p`, `InfinityCat.DiagramLimit p`: the colimits and limits of `p`,
  with `apex` and `leg`.
* `InfinityCat.coconeLeg c k`: the leg at `k` of a cocone, from `p k` to the apex.
* `InfinityCat.coneLeg c k`: the leg at `k` of a cone, from the apex to `p k`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits InitialVertex

namespace InfinityCat

variable {K X : SSet.{u}}

/-- The component at a vertex `k` of `K` of a vertex `L` of `Fun(K, Fun(Δ[1], X))`: the edge of
`X` that the value of `L` at `k` is. -/
noncomputable def legSimplex (L : ((ihom K).obj ((ihom Δ[1]).obj X)) _⦋0⦌) (k : K _⦋0⦌) : X _⦋1⦌ :=
  ((ihom.ev (Δ[1] : SSet.{u})).app X).app (op ⦋1⦌) (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
    ((ihom Δ[1]).obj X).σ 0 (((ihom.ev K).app ((ihom Δ[1]).obj X)).app (op ⦋0⦌) (k, L)))

/-- The ends of a component are the values at `k` of the restrictions to the two vertices of
`Δ[1]`, read through `X^Δ[0]`. -/
theorem δ_legSimplex (L : ((ihom K).obj ((ihom Δ[1]).obj X)) _⦋0⦌) (k : K _⦋0⦌) (i : Fin 2)
    (q : K _⦋0⦌ → X _⦋0⦌)
    (h : ∀ a : (Δ[0] : SSet.{u}) _⦋0⦌,
      ((ihom.ev (Δ[0] : SSet.{u})).app X).app (op ⦋0⦌)
        (a, ((ihom.ev K).app ((ihom Δ[0]).obj X)).app (op ⦋0⦌)
          (k, ((ihom K).map (X.evVertex i.rev)).app (op ⦋0⦌) L)) = q k) :
    X.δ i (legSimplex L k) = q k := by
  refine Eq.trans ?_ (h (stdSimplex.obj₀Equiv.symm 0))
  refine ((SSet.δ_naturality_apply ((ihom.ev (Δ[1] : SSet.{u})).app X) (n := 0) i
    (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
      ((ihom Δ[1]).obj X).σ 0 (((ihom.ev K).app ((ihom Δ[1]).obj X)).app (op ⦋0⦌) (k, L)))).symm.trans
    (congrArg₂ (fun a b => ((ihom.ev (Δ[1] : SSet.{u})).app X).app (op ⦋0⦌) (a, b)) ?_ ?_)).trans
    ((congrArg (fun z => ((ihom.ev (Δ[0] : SSet.{u})).app X).app (op ⦋0⦌) (_, z))
      (ev_ihom_map K (X.evVertex i.rev) k L)).trans (ev_evVertex X i.rev _ _)).symm
  · fin_cases i <;> apply stdSimplex.obj₀Equiv.injective <;> rfl
  · fin_cases i
    · exact SSet.δ_comp_σ_self_apply (S := (ihom (Δ[1] : SSet.{u})).obj X) (i := 0) _
    · exact SSet.δ_comp_σ_succ_apply (S := (ihom (Δ[1] : SSet.{u})).obj X) (i := 0) _

/-- The value at `k` of a diagram, read through `X^Δ[0]`. -/
theorem ev_diagramVertex_toEHom (p : K ⟶ X) (a : (Δ[0] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) :
    ((ihom.ev (Δ[0] : SSet.{u})).app X).app (op ⦋0⦌)
      (a, ((ihom.ev K).app ((ihom Δ[0]).obj X)).app (op ⦋0⦌)
        (k, diagramVertex (p ≫ X.toEHomStdSimplexZero))) = p.app _ k :=
  (congrArg (fun z => ((ihom.ev (Δ[0] : SSet.{u})).app X).app (op ⦋0⦌) (a, z))
    (ev_diagramVertex (p ≫ X.toEHomStdSimplexZero) k)).trans (ev_toEHom X a _)

/-- The value at `k` of a constant diagram, read through `X^Δ[0]`. -/
theorem ev_curry_snd_toEHom (x : X _⦋0⦌) (a : (Δ[0] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) :
    ((ihom.ev (Δ[0] : SSet.{u})).app X).app (op ⦋0⦌)
      (a, ((ihom.ev K).app ((ihom Δ[0]).obj X)).app (op ⦋0⦌)
        (k, (curry (snd K X ≫ X.toEHomStdSimplexZero)).app (op ⦋0⦌) x)) = x :=
  (congrArg (fun z => ((ihom.ev (Δ[0] : SSet.{u})).app X).app (op ⦋0⦌) (a, z))
    (ev_curry (snd K X ≫ X.toEHomStdSimplexZero) k x)).trans (ev_toEHom X a _)

variable {p : K ⟶ X}

/-- The leg at a vertex `k` of `K` of a cocone `c` under `p`: the edge from `p k` to the apex of
`c` that is the component at `k` of the natural transformation of `c`.

See more: standard textbooks -/
noncomputable def coconeLeg (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    Edge (p.app _ k) (coconeApex c) :=
  Edge.mk (legSimplex (coconeLegs c) k)
    (δ_legSimplex (coconeLegs c) k 1 (fun j => p.app _ j) fun a => by
      rw [show ((ihom K).map (X.evVertex (1 : Fin 2).rev)).app (op ⦋0⦌) (coconeLegs c) =
        diagramVertex (p ≫ X.toEHomStdSimplexZero) from
          (congrArg (fun φ => (φ.app (op ⦋0⦌) c).1) (pullback.condition (f :=
            lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1))))).trans
            (const_app_zero (diagramVertex (p ≫ X.toEHomStdSimplexZero)) (coconeApex c))]
      exact ev_diagramVertex_toEHom p a k)
    (δ_legSimplex (coconeLegs c) k 0 (fun _ => coconeApex c) fun a => by
      rw [show ((ihom K).map (X.evVertex (0 : Fin 2).rev)).app (op ⦋0⦌) (coconeLegs c) =
        (curry (snd K X ≫ X.toEHomStdSimplexZero)).app (op ⦋0⦌) (coconeApex c) from
          congrArg (fun φ => (φ.app (op ⦋0⦌) c).2) (pullback.condition (f :=
            lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1))))]
      exact ev_curry_snd_toEHom _ a k)

/-- The leg at a vertex `k` of `K` of a cone `c` over `p`: the edge from the apex of `c` to
`p k` that is the component at `k` of the natural transformation of `c`.

See more: standard textbooks -/
noncomputable def coneLeg (c : ConeOver p) (k : K _⦋0⦌) :
    Edge (coneApex c) (p.app _ k) :=
  Edge.mk (legSimplex (coneLegs c) k)
    (δ_legSimplex (coneLegs c) k 1 (fun _ => coneApex c) fun a => by
      rw [show ((ihom K).map (X.evVertex (1 : Fin 2).rev)).app (op ⦋0⦌) (coneLegs c) =
        (curry (snd K X ≫ X.toEHomStdSimplexZero)).app (op ⦋0⦌) (coneApex c) from
          congrArg (fun φ => (φ.app (op ⦋0⦌) c).1) (pullback.condition (f :=
            lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1))))]
      exact ev_curry_snd_toEHom _ a k)
    (δ_legSimplex (coneLegs c) k 0 (fun j => p.app _ j) fun a => by
      rw [show ((ihom K).map (X.evVertex (0 : Fin 2).rev)).app (op ⦋0⦌) (coneLegs c) =
        diagramVertex (p ≫ X.toEHomStdSimplexZero) from
          (congrArg (fun φ => (φ.app (op ⦋0⦌) c).2) (pullback.condition (f :=
            lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1))))).trans
            (const_app_zero (diagramVertex (p ≫ X.toEHomStdSimplexZero)) (coneApex c))]
      exact ev_diagramVertex_toEHom p a k)

variable (p)

/-- A colimit of a diagram `p : K ⟶ X`: a cocone under `p` that is a colimit cocone, an initial
object of the infinity-category of cocones. In a quasicategory these are the initial objects of the
slice `X_{p/}` whose simplices are the maps `K ⋆ Δ[n] ⟶ X` that are `p` on `K`, as in the source
(`InfinityCat.DiagramColimit.iff_joinSlice`).

See more: lurie-htt p.65
Convention: cocones are taken in the fat slice of SSet.IsColimitCocone. -/
def DiagramColimit : Type u :=
  {c : (coconeSpace p) _⦋0⦌ // SSet.IsColimitCocone c}

/-- A limit of a diagram `p : K ⟶ X`: a cone over `p` that is a limit cone, a final object of
the infinity-category of cones. In a quasicategory the limits of `p` are, up to equivalence, the
final objects of the slice `X_{/p}`, as in the source (`SSet.diagramLimit_iff_trivialFibrations`):
its simplices are the maps `Δ[n] ⋆ K ⟶ X` that are `p` on `K`, and final means that the projection
from the slice over the object is a trivial fibration.

See more: lurie-htt p.65
Convention: cones are taken in the fat slice of SSet.IsLimitOfDiagram. Limit cones are the final objects of the slice over the diagram (`SSet.isLimitOfDiagram_iff_trivialFibrations`). -/
def DiagramLimit : Type u :=
  {c : ConeOver p // IsLimitOfDiagram p c}

variable {p}

/-- The colimit object of a colimit: the apex of its cocone.

See more: lurie-htt p.65 -/
noncomputable def DiagramColimit.apex (c : DiagramColimit p) : X _⦋0⦌ :=
  coconeApex c.1

/-- The structure map at a vertex `k` of a colimit, from `p k` to the colimit object.

See more: lurie-htt p.65 -/
noncomputable def DiagramColimit.leg (c : DiagramColimit p) (k : K _⦋0⦌) :
    Edge (p.app _ k) c.apex :=
  coconeLeg c.1 k

/-- The limit object of a limit: the apex of its cone.

See more: lurie-htt p.65 -/
noncomputable def DiagramLimit.apex (c : DiagramLimit p) : X _⦋0⦌ :=
  coneApex c.1

/-- The projection at a vertex `k` of a limit, from the limit object to `p k`.

See more: lurie-htt p.65 -/
noncomputable def DiagramLimit.leg (c : DiagramLimit p) (k : K _⦋0⦌) :
    Edge c.apex (p.app _ k) :=
  coneLeg c.1 k

end InfinityCat
