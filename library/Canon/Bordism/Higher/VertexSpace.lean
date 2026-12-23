/-
The topology on the spaces of vertices of the spaces of embedded bordisms.
-/
import Canon.Bordism.Higher.PBordSimplex
import Canon.Bordism.Higher.SubmanifoldSpace
import Canon.Lemmas.Bordism.Higher.Cup
import Mathlib.Topology.Constructions

/-!
# The topology on the vertices of the spaces of embedded bordisms

A vertex of the level `k = (k_1, …, k_d)` of the space of bordisms embedded in `V × ℝ^d`,
`V = ℝ^r`, is a submanifold of `V` times an open box together with `k_i + 1` intervals in each
direction. Rescaling the box to the open unit cube turns the submanifold into a point of the
space of closed submanifolds of `V × (0,1)^d`, and the end points of the intervals are a point of
a Euclidean space; together they give the vertices a topology.

## Main definitions

* `HigherBord.unitSlab r d`: the open set `ℝ^r × (0,1)^d`.
* `HigherBord.PBordSimplex.rescaled σ`: the submanifold of a vertex moved to the unit cube.
* `HigherBord.PBordSimplex.endPoints σ`: the end points of the intervals of a vertex.
* `HigherBord.PBordVertexSpace r n d k`: the topological space of the vertices.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

/-- The open set `ℝ^r × (0,1)^d` of `ℝ^r × ℝ^d`. -/
def unitSlab (r d : ℕ) : Set ((Fin r → ℝ) × (Fin d → ℝ)) :=
  {y | ∀ i, y.2 i ∈ Ioo (0 : ℝ) 1}

variable {r n d : ℕ} {k : Fin d → ℕ}

/-- The left end and the width of the box of a vertex in the direction `i`. -/
def PBordSimplex.side (σ : PBordSimplex r n d k 0) (i : Fin d) : ℝ × ℝ :=
  ((σ.I i).a 0 (ExtSimplex.vertex 0),
    (σ.I i).b (Fin.last (k i)) (ExtSimplex.vertex 0) - (σ.I i).a 0 (ExtSimplex.vertex 0))

theorem PBordSimplex.side_pos (σ : PBordSimplex r n d k 0) (i : Fin d) : 0 < (σ.side i).2 :=
  sub_pos.2 (((σ.I i).a_mono 0 (Fin.last (k i)) (Fin.zero_le _) _).trans_lt
    ((σ.I i).lt (Fin.last (k i)) _))

/-- The inverse of the rescaling of the box of a vertex: the coordinate `t i` of the unit cube
goes to `a^i_0 + (b^i_{k_i} - a^i_0) * t i`. -/
def PBordSimplex.unscale (σ : PBordSimplex r n d k 0) (y : (Fin r → ℝ) × (Fin d → ℝ)) :
    (Fin r → ℝ) × (Fin d → ℝ) :=
  (y.1, fun i => (σ.side i).1 + (σ.side i).2 * y.2 i)

/-- The set of the points of `ℝ^r × ℝ^d` on the submanifold of a vertex. -/
def PBordSimplex.base (σ : PBordSimplex r n d k 0) : Set ((Fin r → ℝ) × (Fin d → ℝ)) :=
  {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M}

theorem PBordSimplex.contDiff_unscale (σ : PBordSimplex r n d k 0) : ContDiff ℝ ∞ σ.unscale := by
  unfold PBordSimplex.unscale
  fun_prop

theorem PBordSimplex.isSubmanifold_unscale_preimage (σ : PBordSimplex r n d k 0) :
    IsSubmanifold n (σ.unscale ⁻¹' σ.base) := by
  intro y hy
  obtain ⟨c, F, hc, hF, hs, U, hU, hyU, hMU⟩ := σ.isSubmanifold_base (σ.unscale y) hy
  refine ⟨c, F ∘ σ.unscale, hc, hF.comp σ.contDiff_unscale, fun z => ?_, σ.unscale ⁻¹' U,
    hU.preimage σ.contDiff_unscale.continuous, hyU, ?_⟩
  · obtain ⟨e, he⟩ := hs z
    refine ⟨(e.1, fun i => e.2 i / (σ.side i).2), ?_⟩
    have hd : HasFDerivAt σ.unscale
        ((ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun i =>
          (σ.side i).2 • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))) y := by
      refine HasFDerivAt.prodMk hasFDerivAt_fst (hasFDerivAt_pi.2 fun i => ?_)
      simpa using (((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ))).hasFDerivAt.const_mul
          (σ.side i).2).const_add (σ.side i).1
    rw [((hF.differentiable (by simp) _).hasFDerivAt.comp y hd).fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    refine Eq.trans ?_ he
    congr 1
    refine Prod.ext rfl (funext fun i => ?_)
    simp [mul_div_cancel₀ (e.2 i) (σ.side_pos i).ne']
  · rw [← preimage_inter]
    exact congrArg (σ.unscale ⁻¹' ·) hMU

/-- The submanifold of a vertex moved to `ℝ^r × (0,1)^d` by the box rescaling: in the direction
`i` the affine map sending `a^i_0` to `0` and `b^i_{k_i}` to `1`. -/
def PBordSimplex.rescaled (σ : PBordSimplex r n d k 0) :
    ClosedSubmanifold (unitSlab r d) n :=
  ⟨σ.unscale ⁻¹' σ.base, fun y hy i => by
      have h := σ.subset_box _ hy i
      have hw := σ.side_pos i
      simp only [PBordSimplex.unscale, PBordSimplex.side] at h hw
      exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩,
    fun y ⟨hy, hyU⟩ => by
      have hc : Continuous fun y : (Fin r → ℝ) × (Fin d → ℝ) =>
          ((σ.unscale y).1, (σ.unscale y).2, ExtSimplex.vertex (l := 0) 0) := by
        have := σ.contDiff_unscale.continuous
        fun_prop
      have hmem := map_mem_closure (t := σ.M) hc hy fun z hz => hz
      refine σ.isClosed _ hmem fun i => ?_
      have hw := σ.side_pos i
      simp only [PBordSimplex.unscale, PBordSimplex.side] at hw ⊢
      exact ⟨by nlinarith [(hyU i).1], by nlinarith [(hyU i).2]⟩,
    σ.isSubmanifold_unscale_preimage⟩

/-- The end points of all the intervals of a vertex, as a point of
`∏_i ℝ^(k_i + 1) × ℝ^(k_i + 1)`. -/
def PBordSimplex.endPoints (σ : PBordSimplex r n d k 0) :
    ∀ i, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ) :=
  fun i => (fun j => (σ.I i).a j (ExtSimplex.vertex 0), fun j => (σ.I i).b j (ExtSimplex.vertex 0))

/-- The set of vertices of the level `k = (k_1, …, k_d)` of the space of bordisms embedded in
`ℝ^r × ℝ^d`, with the topology induced by the map that sends a vertex `(M, I)` to the pair of
the submanifold `M` rescaled to `ℝ^r × (0,1)^d` and of `I` itself, given by the end points of
its intervals.

See more: calaque-scheimbauer-infinity-n-cobordisms p.37
See more: calaque-scheimbauer-infinity-n-cobordisms p.37
Convention: the second entry is `I`, not rescaled, as the page has it; `V` is `ℝ^r`; the number `d` of directions and the dimension `n` of the manifolds may differ, the passage's case being `d = n`. -/
def PBordVertexSpace (r n d : ℕ) (k : Fin d → ℕ) : TopCat :=
  @TopCat.of (PBordSimplex r n d k 0) (TopologicalSpace.induced
    (Y := ↥(SubmanifoldSpace (unitSlab r d) n) × (∀ i, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)))
    (fun σ => (σ.rescaled, σ.endPoints)) inferInstance)

end HigherBord
