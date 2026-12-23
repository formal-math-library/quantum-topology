/-
The cohomology of the realisation of a diagram on the cube from its weight filtration.
-/
import Canon.Lemmas.Burnside.CubeDevissage
import Canon.Lemmas.Burnside.CubeRestrictTop
import Canon.Lemmas.Burnside.CubeWeightFiltration

/-!
# The cohomology of a realisation from the weight filtration

Let `G` be a homotopy coherent diagram of pointed spaces on the cube category `2^n` that has
cofibre sequences.  The parts of its realisation over the vertices of weight less than `m`
form a filtration of the realisation, which starts with a point and ends with the whole
realisation, and whose quotients are the parts over the vertices of weight `m`.  If the
cohomology of the part over every vertex `v` is concentrated in the degree `k` plus the weight
of `v`, the long exact sequences of the filtration compute the cohomology of the realisation as
the cohomology of the cellular complex: the cohomology of the parts over the vertices of weight
`m`, in the degree `k + m`, with the cellular differential.

For a spatial refinement of a diagram in the Burnside category this complex is identified with
the cochains of the diagram, given isomorphisms of the cohomology of the parts over the
vertices with the functions on the sets of the diagram that carry the connecting homomorphisms
of the edges to the signed pull-backs along their correspondences.

## Main results

* `Burnside.CubePlus.cohomology_hocolim_of_cellular`: the cohomology of the realisation of a
  diagram on the cube is the cohomology of a model of its cellular complex.
* `Burnside.SpatialRefinement.cohomology_realization_of_vertexEquiv`: the cohomology of the
  realisation of a spatial refinement is the cohomology of the cochains of the diagram.
-/

universe w v u

open CategoryTheory HomotopyCoherentDiagram Topology AlgebraicTopology

namespace Burnside

namespace CubePlus

open Cube

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
  {n : ℕ} {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}
  {G : HomotopyCoherentDiagram X base}

variable (G) in
/-- The cohomology of the part of the realisation over a set without vertices vanishes. -/
theorem subsingleton_restrictCohomology_of_eq_empty {S : Set (Cube n)} (hS : IsConvex S)
    (h : S = ∅) (q : ℕ) : Subsingleton (restrictCohomology R M G S hS q) := by
  subst h
  exact subsingleton_restrictCohomology_empty R M G hS q

/-- **The cohomology of a realisation is the cohomology of its cellular complex.**  Let `G` be a
homotopy coherent diagram on the cube with cofibre sequences such that the cohomology of the
part of its realisation over every vertex `v` vanishes outside the degree `k` plus the weight of
`v`.  Let `D m : C m → C (m + 1)` be linear maps and `e m` linear isomorphisms from the
cohomology in the degree `k + m` of the part over the vertices of weight `m` to `C m` that carry
the cellular differentials to the maps `D m`.  Then the cohomology of the realisation of `G`
relative to the base point vanishes in the degrees less than `k`, and in the degree `k + m` it
is isomorphic to the kernel of `D m` modulo the range of `D (m - 1)`. -/
theorem cohomology_hocolim_of_cellular (hG : HasCofibreSequences G) (k : ℕ)
    (hvan : ∀ (v : Cube n) (i : ℕ), i ≠ k + v.weight →
      Subsingleton (restrictCohomology R M G {v} (isConvex_singleton v) i))
    {C : ℕ → Type*} [∀ m, AddCommGroup (C m)] [∀ m, Module R (C m)]
    (D : ∀ m, C m →ₗ[R] C (m + 1))
    (e : ∀ m, restrictCohomology R M G (level n m) (isCofibreTriple_below n m).isConvex_right
      (k + m) ≃ₗ[R] C m)
    (he : ∀ m x, e (m + 1) (cellularDifferential R M hG m (k + m) x) = D m (e m x)) :
    (∀ q : ℕ, q < k → Subsingleton
      (relativeCohomology R (Hocolim (extend G)).right M {(Hocolim (extend G)).pt} q)) ∧
    ∀ m : ℕ, Nonempty
      (relativeCohomology R (Hocolim (extend G)).right M {(Hocolim (extend G)).pt} (k + m) ≃ₗ[R]
        (↥(LinearMap.ker (D m)) ⧸
          (FilteredCohomology.coboundaries D m).comap (LinearMap.ker (D m)).subtype)) := by
  -- the filtration starts with a point
  have hA : ∀ i, Subsingleton (restrictCohomology R M G (below n 0)
      (isCofibreTriple_below n 0).isConvex_left i) := fun i =>
    subsingleton_restrictCohomology_of_eq_empty R M G _
      (Set.eq_empty_of_forall_notMem fun v hv => Nat.not_lt_zero _ (mem_below.1 hv)) i
  -- its quotients have cohomology in one degree
  have hE : ∀ m i, i ≠ k + m → Subsingleton (restrictCohomology R M G (level n m)
      (isCofibreTriple_below n m).isConvex_right i) := by
    intro m i hi
    have hv : ∀ v : ↥(level n m),
        Subsingleton (restrictCohomology R M G {v.1} (isConvex_singleton v.1) i) :=
      fun v => hvan v.1 i (by rw [mem_level.1 v.2]; exact hi)
    exact (restrictCohomologyVertexEquiv R M hG (isAntichain_level n m) i).injective.subsingleton
  -- the whole realisation is the part over the vertices of weight less than a large number
  have htop : ∀ N q : ℕ, n < N → Nonempty (restrictCohomology R M G (below n N)
      (isCofibreTriple_below n N).isConvex_left q ≃ₗ[R]
      relativeCohomology R (Hocolim (extend G)).right M {(Hocolim (extend G)).pt} q) :=
    fun N q hN => nonempty_restrictCohomology_linearEquiv_of_forall_mem R M G _ _
      (fun v => mem_below.2 (lt_of_le_of_lt v.weight_le hN)) q
  constructor
  · intro q hq
    obtain ⟨f⟩ := htop (n + 1) q (Nat.lt_succ_self n)
    have := @FilteredCohomology.subsingleton_of_lt R _
      (fun m i => restrictCohomology R M G (below n m)
        (isCofibreTriple_below n m).isConvex_left i)
      (fun m i => restrictCohomology R M G (level n m)
        (isCofibreTriple_below n m).isConvex_right i) _ _ _ _
      (fun m i => restrictCohomologyMap R M G (isCofibreTriple_below n m).isConvex
        (isCofibreTriple_below n m).isConvex_right
        (isCofibreTriple_below n m).isRestrictable_right i)
      (fun m i => restrictCohomologyMap R M G (isCofibreTriple_below n m).isConvex_left
        (isCofibreTriple_below n m).isConvex (isCofibreTriple_below n m).isRestrictable_left i)
      k
      (fun m i => exact_restrictCohomologyMap_restrictCohomologyMap R M hG
        (isCofibreTriple_below n m) i) hA hE (n + 1) q hq
    exact f.symm.injective.subsingleton
  · intro m
    obtain ⟨f⟩ := htop (m + 2 + n) (k + m) (by omega)
    obtain ⟨g⟩ := FilteredCohomology.nonempty_linearEquiv_homology_of_model
      (A := fun m i => restrictCohomology R M G (below n m)
        (isCofibreTriple_below n m).isConvex_left i)
      (E := fun m i => restrictCohomology R M G (level n m)
        (isCofibreTriple_below n m).isConvex_right i)
      (j := fun m i => restrictCohomologyMap R M G (isCofibreTriple_below n m).isConvex
        (isCofibreTriple_below n m).isConvex_right
        (isCofibreTriple_below n m).isRestrictable_right i)
      (r := fun m i => restrictCohomologyMap R M G (isCofibreTriple_below n m).isConvex_left
        (isCofibreTriple_below n m).isConvex (isCofibreTriple_below n m).isRestrictable_left i)
      (δ := fun m i => restrictConnecting R M hG (isCofibreTriple_below n m) i)
      (k := k)
      (fun m i => exact_restrictCohomologyMap_restrictCohomologyMap R M hG
        (isCofibreTriple_below n m) i)
      (fun m i => exact_restrictCohomologyMap_restrictConnecting R M hG
        (isCofibreTriple_below n m) i)
      (fun m i => exact_restrictConnecting_restrictCohomologyMap R M hG
        (isCofibreTriple_below n m) i)
      hA hE (fun _ => injective_restrictCohomologyMap_zero R M hG (isCofibreTriple_below n 0))
      D e he m n
    exact ⟨f.symm.trans g⟩

end CubePlus

namespace SpatialRefinement

variable (S : Type u) [CommRing S] (M : Type v) [AddCommGroup M] [Module S M]
  {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{w}} {k : ℕ}

/-- **The cellular differential in the coordinates of the vertices.**  Let `τ` be isomorphisms
from the cohomology of the parts over the vertices to the functions on the sets of `F` under
which the connecting homomorphism of every edge is the sign of the edge times the pull-back
along its correspondence.  In these coordinates the cellular differential is the differential
of the cochains of `F` with the signs `sg`. -/
theorem vertexEquiv_cellularDifferential (R : SpatialRefinement F k)
    (sg : (Fin n → Bool) → Fin n → ℤ)
    (τ : ∀ (m : ℕ) (v : Cube n), v.weight = m →
      (CubePlus.restrictCohomology S M R.diagram {v} (Cube.isConvex_singleton v) (k + m) ≃ₗ[S]
        ((F.obj ⟨v⟩).carrier → M)))
    (hτ : ∀ (m : ℕ) (w : Cube n) (hw : w.weight = m + 1) (c : Fin n) (hc : w.vertex c = true)
      (z : CubePlus.restrictCohomology S M R.diagram
        {(⟨Function.update w.vertex c false⟩ : Cube n)} (Cube.isConvex_singleton _) (k + m)),
      τ (m + 1) w hw (CubePlus.vertexConnecting S M R.hasCofibreSequences_diagram
          ⟨Function.update w.vertex c false⟩ w (k + m) z) =
        sg (Function.update w.vertex c false) c • (F.map (CubeCochain.edge w c)).pullback S M
          (τ m ⟨Function.update w.vertex c false⟩ (CubeCochain.weight_update_false hw hc) z))
    (m : ℕ) (x : CubePlus.restrictCohomology S M R.diagram (Cube.level n m)
      (Cube.isCofibreTriple_below n m).isConvex_right (k + m)) :
    ((CubePlus.restrictCohomologyVertexEquiv S M R.hasCofibreSequences_diagram
        (Cube.isAntichain_level n (m + 1)) (k + (m + 1))).trans
      (LinearEquiv.piCongrRight fun v => τ (m + 1) v.1 v.2))
        (CubePlus.cellularDifferential S M R.hasCofibreSequences_diagram m (k + m) x) =
      CubeCochain.differential F M S sg m
        ((CubePlus.restrictCohomologyVertexEquiv S M R.hasCofibreSequences_diagram
            (Cube.isAntichain_level n m) (k + m)).trans
          (LinearEquiv.piCongrRight fun v => τ m v.1 v.2) x) := by
  funext w
  refine (congrArg (τ (m + 1) w.1 w.2)
    (CubePlus.restrictCohomologyMap_cellularDifferential_eq_sum_coord S M
      R.hasCofibreSequences_diagram w.2 (k + m) x)).trans ?_
  rw [map_sum]
  refine (Finset.sum_congr rfl fun c _ => ?_).trans
    (CubeCochain.differential_apply F M S sg m _ w).symm
  by_cases hc : w.1.vertex c = true
  · rw [dif_pos hc, dif_pos hc]
    exact hτ m w.1 w.2 c hc _
  · rw [dif_neg hc, dif_neg hc, _root_.map_zero]

/-- **The cohomology of the realisation of a spatial refinement is the cohomology of the
cochains of the diagram.**  Let `R` be a `k`-dimensional spatial refinement of a diagram `F` in
the Burnside category of the shape of the cube, and `sg` signs of the edges of the cube.
Suppose that the cohomology of the part of the realisation over every vertex `v` vanishes
outside the degree `k` plus the weight of `v`, and let `τ` be isomorphisms from the cohomology
of these parts in that degree to the functions with values in the coefficient module on the sets of
`F` at the vertices, such that the connecting homomorphism of every edge corresponds to the sign of
the edge times the pull-back along its correspondence.  Then the cohomology of the space of the
realisation relative to the base point vanishes in the degrees less than `k`, and in the degree
`k + m` it is isomorphic to the cohomology in the degree `m` of the cochains of `F` with the
differential of the signs `sg`. -/
theorem cohomology_realization_of_vertexEquiv (R : SpatialRefinement F k)
    (sg : (Fin n → Bool) → Fin n → ℤ)
    (τ : ∀ (m : ℕ) (v : Cube n), v.weight = m →
      (CubePlus.restrictCohomology S M R.diagram {v} (Cube.isConvex_singleton v) (k + m) ≃ₗ[S]
        ((F.obj ⟨v⟩).carrier → M)))
    (hτ : ∀ (m : ℕ) (w : Cube n) (hw : w.weight = m + 1) (c : Fin n) (hc : w.vertex c = true)
      (z : CubePlus.restrictCohomology S M R.diagram
        {(⟨Function.update w.vertex c false⟩ : Cube n)} (Cube.isConvex_singleton _) (k + m)),
      τ (m + 1) w hw (CubePlus.vertexConnecting S M R.hasCofibreSequences_diagram
          ⟨Function.update w.vertex c false⟩ w (k + m) z) =
        sg (Function.update w.vertex c false) c • (F.map (CubeCochain.edge w c)).pullback S M
          (τ m ⟨Function.update w.vertex c false⟩ (CubeCochain.weight_update_false hw hc) z))
    (hvan : ∀ (v : Cube n) (i : ℕ), i ≠ k + v.weight →
      Subsingleton (CubePlus.restrictCohomology S M R.diagram {v} (Cube.isConvex_singleton v) i)) :
    (∀ q : ℕ, q < k → Subsingleton
      (relativeCohomology S R.realization.space.right M {R.realization.space.pt} q)) ∧
    ∀ m : ℕ, Nonempty
      (relativeCohomology S R.realization.space.right M {R.realization.space.pt} (k + m) ≃ₗ[S]
        (↥(LinearMap.ker (CubeCochain.differential F M S sg m)) ⧸
          (FilteredCohomology.coboundaries (CubeCochain.differential F M S sg) m).comap
            (LinearMap.ker (CubeCochain.differential F M S sg m)).subtype)) := by
  refine CubePlus.cohomology_hocolim_of_cellular S M R.hasCofibreSequences_diagram k hvan
    (C := fun m => CubeCochain.Cochain F M m) (CubeCochain.differential F M S sg)
    (fun m => (CubePlus.restrictCohomologyVertexEquiv S M R.hasCofibreSequences_diagram
      (Cube.isAntichain_level n m) (k + m)).trans
      (LinearEquiv.piCongrRight fun v => τ m v.1 v.2))
    (R.vertexEquiv_cellularDifferential S M sg τ hτ)

end SpatialRefinement

end Burnside
