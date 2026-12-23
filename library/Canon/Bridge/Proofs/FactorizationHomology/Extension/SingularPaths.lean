/-
Paths in singular simplices.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Paths in singular simplices

A singular simplex has, up to homotopy, one path between the points of two of its vertices.

* `singularVertex`: the point of a vertex of a singular simplex.
* `edgeOfSimplex`: a path between two vertices of a singular simplex.
* `edgeOfSimplex_map`, `edgeOfSimplex_trans`: it commutes with the simplicial operators, and
  composes, up to homotopy.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {X : TopCat.{u}} {n m : ℕ}

instance simplyConnectedSpace_stdSimplex (n : ℕ) :
    SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
      ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))).2⟩
  inferInstance

/-- Paths with equal values are homotopic. -/
theorem homotopic_of_forall_eq {Y : Type*} [TopologicalSpace Y] {a b : Y} {p q : Path a b}
    (h : ∀ t, p t = q t) : Path.Homotopic p q := by
  rw [show p = q from Path.ext (funext h)]

/-- Casting a composite path is composing the cast paths. -/
theorem trans_cast {Y : Type*} [TopologicalSpace Y] {a b c a' b' c' : Y} (p : Path a b)
    (q : Path b c) (ha : a' = a) (hb : b' = b) (hc : c' = c) :
    (p.trans q).cast ha hc = (p.cast ha hb).trans (q.cast hb hc) := by
  subst ha hb hc
  exact Path.ext rfl

/-- The continuous map of a singular simplex. -/
abbrev singularMap (s : (TopCat.toSSet.obj X) _⦋n⦌) : C(stdSimplex ℝ (Fin (n + 1)), X) :=
  X.toSSetObjEquiv (op ⦋n⦌) s

theorem singularMap_map (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (TopCat.toSSet.obj X) _⦋n⦌)
    (x : stdSimplex ℝ (Fin (m + 1))) :
    singularMap ((TopCat.toSSet.obj X).map f.op s) x =
      singularMap s (stdSimplex.map f.toOrderHom x) :=
  rfl

/-- The point of a vertex of a singular simplex. -/
abbrev singularVertex (s : (TopCat.toSSet.obj X) _⦋n⦌) (i : Fin (n + 1)) : X :=
  TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s)

theorem singularMap_vertex (s : (TopCat.toSSet.obj X) _⦋n⦌) (i : Fin (n + 1)) :
    singularMap s (stdSimplex.vertex i) = singularVertex s i := by
  change _ = singularMap ((TopCat.toSSet.obj X).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s)
    (default : stdSimplex ℝ (Fin 1))
  rw [singularMap_map, Subsingleton.elim (default : stdSimplex ℝ (Fin 1)) (stdSimplex.vertex 0),
    stdSimplex.map_vertex]
  rfl

/-- A path between the points of two vertices of a singular simplex. -/
def edgeOfSimplex (s : (TopCat.toSSet.obj X) _⦋n⦌) (i j : Fin (n + 1)) :
    Path (singularVertex s i) (singularVertex s j) :=
  ((PathConnectedSpace.somePath (stdSimplex.vertex (S := ℝ) i)
    (stdSimplex.vertex (S := ℝ) j)).map (singularMap s).continuous).cast
      (singularMap_vertex s i).symm (singularMap_vertex s j).symm

/-- Any path in the simplex between two vertices gives the same class. -/
theorem edgeOfSimplex_unique (s : (TopCat.toSSet.obj X) _⦋n⦌) {i j : Fin (n + 1)}
    (p : Path (stdSimplex.vertex (S := ℝ) i) (stdSimplex.vertex (S := ℝ) j)) :
    Path.Homotopic (edgeOfSimplex s i j) ((p.map (singularMap s).continuous).cast
      (singularMap_vertex s i).symm (singularMap_vertex s j).symm) := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
    (PathConnectedSpace.somePath (stdSimplex.vertex (S := ℝ) i)
      (stdSimplex.vertex (S := ℝ) j)) p
  exact ⟨(H.map (singularMap s)).pathCast _ _⟩

/-- The classes compose. -/
theorem edgeOfSimplex_trans (s : (TopCat.toSSet.obj X) _⦋n⦌) (i j l : Fin (n + 1)) :
    Path.Homotopic (edgeOfSimplex s i l) ((edgeOfSimplex s i j).trans (edgeOfSimplex s j l)) := by
  refine (edgeOfSimplex_unique s ((PathConnectedSpace.somePath (stdSimplex.vertex (S := ℝ) i)
    (stdSimplex.vertex (S := ℝ) j)).trans (PathConnectedSpace.somePath
      (stdSimplex.vertex (S := ℝ) j) (stdSimplex.vertex (S := ℝ) l)))).trans ?_
  refine homotopic_of_forall_eq fun t => ?_
  simp only [edgeOfSimplex, Path.cast_coe, Path.map_coe, Path.trans_apply, Function.comp_apply]
  split_ifs <;> rfl

/-- The path between a vertex and itself is constant. -/
theorem edgeOfSimplex_self (s : (TopCat.toSSet.obj X) _⦋n⦌) (i : Fin (n + 1)) :
    Path.Homotopic (edgeOfSimplex s i i) (Path.refl _) :=
  (edgeOfSimplex_unique s (Path.refl _)).trans
    (homotopic_of_forall_eq fun _ => singularMap_vertex s i)

theorem singularVertex_map (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (TopCat.toSSet.obj X) _⦋n⦌) (i : Fin (m + 1)) :
    singularVertex ((TopCat.toSSet.obj X).map f.op s) i = singularVertex s (f.toOrderHom i) := by
  rw [← singularMap_vertex, ← singularMap_vertex, singularMap_map, stdSimplex.map_vertex]

/-- The class of a face is the class in the simplex. -/
theorem edgeOfSimplex_map (f : ⦋m⦌ ⟶ ⦋n⦌) (s : (TopCat.toSSet.obj X) _⦋n⦌) (i j : Fin (m + 1)) :
    Path.Homotopic ((edgeOfSimplex ((TopCat.toSSet.obj X).map f.op s) i j).cast
      (singularVertex_map f s i).symm (singularVertex_map f s j).symm)
      (edgeOfSimplex s (f.toOrderHom i) (f.toOrderHom j)) := by
  refine Path.Homotopic.symm ((edgeOfSimplex_unique s
    (((PathConnectedSpace.somePath (stdSimplex.vertex (S := ℝ) i)
      (stdSimplex.vertex (S := ℝ) j)).map (stdSimplex.continuous_map f.toOrderHom)).cast
        (stdSimplex.map_vertex _ _).symm (stdSimplex.map_vertex _ _).symm)).trans ?_)
  exact homotopic_of_forall_eq fun _ => rfl

/-- The class of an edge that is a face, between given points. -/
theorem edgeOfSimplex_face (g : ⦋1⦌ ⟶ ⦋n⦌) (s : (TopCat.toSSet.obj X) _⦋n⦌)
    {s₁ : (TopCat.toSSet.obj X) _⦋1⦌} (hs : s₁ = (TopCat.toSSet.obj X).map g.op s)
    {a b : Fin (n + 1)} (ha : g.toOrderHom 0 = a) (hb : g.toOrderHom 1 = b) {c d : X}
    (h₀ : c = singularVertex s₁ 0) (h₁ : d = singularVertex s₁ 1)
    (h₀' : c = singularVertex s a) (h₁' : d = singularVertex s b) :
    Path.Homotopic ((edgeOfSimplex s₁ 0 1).cast h₀ h₁) ((edgeOfSimplex s a b).cast h₀' h₁') := by
  subst hs ha hb h₀ h₁
  refine Path.Homotopic.trans ?_ ((edgeOfSimplex_map g s 0 1).pathCast h₀' h₁')
  exact homotopic_of_forall_eq fun _ => rfl

/-- The edge of a path of maps out of the interval reads as that path. -/
theorem edgeOfSimplex_pathEquiv {x y : X} (γ : Path x y)
    (h₀ : x = singularVertex
      (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm γ)).edge 0)
    (h₁ : y = singularVertex
      (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm γ)).edge 1) :
    Path.Homotopic ((edgeOfSimplex
      (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm γ)).edge 0 1).cast h₀ h₁) γ := by
  let p : Path (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) (stdSimplex.vertex (S := ℝ) 1) :=
    ⟨⟨stdSimplexHomeomorphUnitInterval.symm, stdSimplexHomeomorphUnitInterval.symm.continuous⟩,
      stdSimplexHomeomorphUnitInterval.injective (by simp),
      stdSimplexHomeomorphUnitInterval.injective (by simp)⟩
  refine ((edgeOfSimplex_unique _ p).pathCast h₀ h₁).trans ?_
  refine homotopic_of_forall_eq fun t => ?_
  change singularMap (TopCat.toSSetObj₁Equiv.symm (TopCat.pathEquiv.symm γ).hom)
    (stdSimplexHomeomorphUnitInterval.symm t) = γ t
  simp only [singularMap, TopCat.toSSetObj₁Equiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  change γ (TopCat.I.homeomorph.{u} (TopCat.stdSimplexHomeomorphI.{u}
    (stdSimplexHomeomorphUnitInterval.symm t))) = γ t
  congr 1

end FactorizationHomology.Bridge

end
