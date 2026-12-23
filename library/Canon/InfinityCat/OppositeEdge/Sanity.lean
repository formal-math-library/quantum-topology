/-
Tests for edges of the opposite simplicial set.
-/
import Canon.InfinityCat.OppositeEdge
import Canon.InfinityCat.Equivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for edges of the opposite simplicial set

Passing to the opposite is a bijection from the edges from `x` to `y` onto the edges from `y` to
`x` of the opposite, it sends degenerate edges to degenerate edges and reverses composition, so
that it preserves invertibility; it is the only such construction that commutes with the maps of
simplicial sets.  In the opposite of the nerve of `{0 < 1}` there is an edge from
`1` to `0` and none from `0` to `1`; two different loops of the monoid of natural numbers stay
different.
-/

namespace InfinityCat

namespace OppositeEdgeSanity

universe u

open CategoryTheory SSet Simplicial

variable {X : SSet.{u}} {x y z : X _⦋0⦌}

/-- Different edges have different opposite edges. -/
theorem opEdge_injective : Function.Injective (opEdge : Edge x y → _) := fun f g h => by
  have he : (opEdge f).edge = (opEdge g).edge := by rw [h]
  exact Edge.ext (opObjEquiv.symm.injective he)

/-- Every edge of the opposite is the opposite of an edge. -/
theorem opEdge_surjective : Function.Surjective (opEdge : Edge x y → _) := fun e =>
  ⟨Edge.mk (opObjEquiv e.edge)
      ((δ_opObjEquiv X 1 e.edge).trans (congrArg opObjEquiv e.tgt_eq))
      ((δ_opObjEquiv X 0 e.edge).trans (congrArg opObjEquiv e.src_eq)),
    Edge.ext rfl⟩

/-- The opposite of a degenerate edge is degenerate. -/
theorem opEdge_id (x : X _⦋0⦌) : opEdge (Edge.id x) = Edge.id _ :=
  Edge.ext (op_σ X 0 (opObjEquiv.symm x)).symm

/-- The opposite of a composite is the composite of the opposites in the reverse order. -/
theorem nonempty_compStruct_opEdge {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (c : Edge.CompStruct f g h) :
    Nonempty (Edge.CompStruct (opEdge g) (opEdge f) (opEdge h)) :=
  ⟨Edge.CompStruct.mk (opObjEquiv.symm c.simplex)
    ((op_δ X 2 _).trans (congrArg opObjEquiv.symm c.d₀))
    ((op_δ X 0 _).trans (congrArg opObjEquiv.symm c.d₂))
    ((op_δ X 1 _).trans (congrArg opObjEquiv.symm c.d₁))⟩

/-- The opposite of an invertible edge is invertible. -/
theorem isInvertibleEdge_opEdge {f : Edge x y} (hf : IsInvertibleEdge f) :
    IsInvertibleEdge (opEdge f) := by
  obtain ⟨g, l, ⟨c⟩, ⟨d⟩⟩ := hf
  obtain ⟨c'⟩ := nonempty_compStruct_opEdge c
  obtain ⟨d'⟩ := nonempty_compStruct_opEdge d
  exact ⟨opEdge l, opEdge g, ⟨d'.ofEq rfl rfl (congrArg Edge.edge (opEdge_id y))⟩,
    ⟨c'.ofEq rfl rfl (congrArg Edge.edge (opEdge_id x))⟩⟩

/-- **Naturality determines the opposite edge**: a construction of edges of the opposite, for all
simplicial sets, that commutes with their maps is `opEdge`. -/
theorem eq_opEdge_of_natural
    (F : ∀ {X : SSet.{u}} {x y : X _⦋0⦌}, Edge x y →
      Edge (opObjEquiv.symm y : X.op _⦋0⦌) (opObjEquiv.symm x))
    (hF : ∀ {X Y : SSet.{u}} (φ : X ⟶ Y) {x y : X _⦋0⦌} (f : Edge x y),
      (F (f.map φ)).edge = (opFunctor.map φ).app _ (F f).edge) (f : Edge x y) :
    F f = opEdge f := by
  have congr : ∀ {x' y' : X _⦋0⦌} (f' : Edge x' y'), f'.edge = f.edge →
      (F f').edge = (F f).edge := by
    intro x' y' f' h
    obtain rfl : x' = x := by rw [← f'.src_eq, h, f.src_eq]
    obtain rfl : y' = y := by rw [← f'.tgt_eq, h, f.tgt_eq]
    rw [Edge.ext h]
  let s : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hs : opObjEquiv (F (Edge.mk' s)).edge = s := by
    have h0 := (F (Edge.mk' s)).src_eq
    have h1 := (F (Edge.mk' s)).tgt_eq
    rw [op_δ] at h0 h1
    refine stdSimplex.ext _ _ fun i => ?_
    fin_cases i
    · exact congrArg (fun t : (Δ[1] : SSet.{u}) _⦋0⦌ => t 0) (opObjEquiv.symm.injective h1)
    · exact congrArg (fun t : (Δ[1] : SSet.{u}) _⦋0⦌ => t 0) (opObjEquiv.symm.injective h0)
  have hφ : ((Edge.mk' s).map (yonedaEquiv.symm f.edge)).edge = f.edge :=
    yonedaEquiv_symm_app_id f.edge
  refine Edge.ext ?_
  rw [← congr _ hφ, hF, opFunctor_map, hs]
  exact congrArg opObjEquiv.symm hφ

/-- In the opposite of the nerve of `{0 < 1}` there is an edge from `1` to `0`. -/
theorem nonempty_edge_one_zero :
    Nonempty (Edge (opObjEquiv.symm (nerveEquiv.symm (1 : Fin 2)) : (nerve (Fin 2)).op _⦋0⦌)
      (opObjEquiv.symm (nerveEquiv.symm (0 : Fin 2)))) :=
  ⟨opEdge (nerve.edgeMk (homOfLE (by decide)))⟩

/-- In the opposite of the nerve of `{0 < 1}` there is no edge from `0` to `1`. -/
theorem isEmpty_edge_zero_one :
    IsEmpty (Edge (opObjEquiv.symm (nerveEquiv.symm (0 : Fin 2)) : (nerve (Fin 2)).op _⦋0⦌)
      (opObjEquiv.symm (nerveEquiv.symm (1 : Fin 2)))) :=
  ⟨fun e => by
    obtain ⟨f, -⟩ := opEdge_surjective e
    obtain ⟨g, -⟩ := nerve.edgeMk_surjective f
    exact absurd (leOfHom g) (by decide)⟩

/-- The loops `0` and `1` of the monoid of natural numbers have different opposite edges. -/
theorem opEdge_loop_ne :
    opEdge (nerve.edgeMk (show SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star _ from
        Multiplicative.ofAdd (1 : ℕ))) ≠
      opEdge (nerve.edgeMk (show SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star _ from
        Multiplicative.ofAdd (0 : ℕ))) := fun h =>
  Nat.one_ne_zero <| Multiplicative.ofAdd.injective <|
    (nerve.homEquiv_edgeMk _).symm.trans
      ((congrArg nerve.homEquiv (opEdge_injective h)).trans (nerve.homEquiv_edgeMk _))

end OppositeEdgeSanity

end InfinityCat
