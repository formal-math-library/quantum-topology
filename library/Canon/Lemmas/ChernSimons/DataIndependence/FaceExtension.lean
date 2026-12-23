/-
Simplices with given faces.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.SimplexCube
import Canon.Lemmas.Geometry.Manifold.LowDimensionalCycles

/-!
# Simplices with given faces

Let `N` be a manifold in which every map that is smooth near a compact subset of a vector space of
dimension at most three extends smoothly. Simplices of dimension at most two that agree where two
faces of the next simplex meet are, after a collapse that makes them constant across the other
faces, the faces of one simplex.

## Main results

* `Manifold.exists_common_face`: a point of two faces lies on a common face of them.
* `Manifold.HasSmoothExtensions.exists_simplex_of_faces`: the simplex.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A point of two different faces lies on a face of both. -/
theorem exists_common_face {n : ℕ} {i j : Fin (n + 3)} (hij : i ≠ j)
    {x y : stdSimplex ℝ (Fin (n + 2))}
    (h : stdSimplex.map i.succAbove x = stdSimplex.map j.succAbove y) :
    ∃ (i' j' : Fin (n + 2)) (z : stdSimplex ℝ (Fin (n + 1))), x = stdSimplex.map j'.succAbove z ∧
      y = stdSimplex.map i'.succAbove z ∧
        i.succAbove ∘ j'.succAbove = j.succAbove ∘ i'.succAbove := by
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
  obtain ⟨z, rfl⟩ := SimplexCube.exists_map_succAbove_eq j' x (show x.1 j' = 0 by
    rw [← map_succAbove_apply i x j', hj', h, map_succAbove_apply_self])
  obtain ⟨w, rfl⟩ := SimplexCube.exists_map_succAbove_eq i' y (show y.1 i' = 0 by
    rw [← map_succAbove_apply j y i', hi', ← h, map_succAbove_apply_self])
  have hc := succAbove_comp_succAbove_eq hj' hi'
  refine ⟨i', j', z, rfl, congrArg _ (Subtype.ext (funext fun m => ?_)), hc⟩
  rw [← map_succAbove_apply i' w, ← map_succAbove_apply j, ← h, ← map_succAbove_apply j' z,
    ← map_succAbove_apply i]
  exact congrArg (stdSimplex.map i.succAbove _).1 (congrFun hc m).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]

/-- A simplex composed with an iterate of the collapse. -/
def SmoothSimplex.collapse {k : ℕ} (hk : k ≤ 3) (n : ℕ) (σ : SmoothSimplex J N k) :
    SmoothSimplex J N k :=
  (SmoothSimplex.standard k).map (σ.contMDiff_faceCollapseIter hk n)

/-- The values of a collapsed simplex. -/
theorem SmoothSimplex.collapse_apply {k : ℕ} (hk : k ≤ 3) (n : ℕ) (σ : SmoothSimplex J N k)
    (x : stdSimplex ℝ (Fin (k + 1))) : (σ.collapse hk n).1 x = σ.1 (faceCollapseIter n x.1) :=
  congrArg (fun y => σ.1 (faceCollapseIter n y)) (barycentric_tail x.2.2)

open Classical in
/-- Simplices that agree where two faces meet are, after a collapse, the faces of a simplex one
dimension higher. -/
theorem HasSmoothExtensions.exists_simplex_of_faces (hext : HasSmoothExtensions J N) {k : ℕ}
    (hk : k ≤ 2) (b : Fin (k + 2) → SmoothSimplex J N k)
    (hb : ∀ i j (x y : stdSimplex ℝ (Fin (k + 1))),
      stdSimplex.map i.succAbove x = stdSimplex.map j.succAbove y → (b i).1 x = (b j).1 y) :
    ∃ τ : SmoothSimplex J N (k + 1), ∀ i (x : stdSimplex ℝ (Fin (k + 1))),
      τ.1 (stdSimplex.map i.succAbove x) = (b i).1 (faceCollapse x.1) := by
  have hc (i : Fin (k + 2)) : Continuous fun v : Fin (k + 1) → ℝ => barycentric v i :=
    (contDiff_pi.1 (contDiff_barycentric (k + 1)) i).continuous
  let g (v : Fin (k + 1) → ℝ) : N :=
    if h : ∃ i, barycentric v i < 1 / 8 then
      (b h.choose).1 (faceCollapse (barycentric v ∘ h.choose.succAbove))
    else (b 0).1 (stdSimplex.vertex 0)
  have hg (v : Fin (k + 1) → ℝ) (i : Fin (k + 2)) (hi : barycentric v i < 1 / 8) :
      g v = (b i).1 (faceCollapse (barycentric v ∘ i.succAbove)) := by
    have h : ∃ i, barycentric v i < 1 / 8 := ⟨i, hi⟩
    have hl : HasLargeCoord (barycentric v) := hasLargeCoord_of_sum (by omega) (sum_barycentric v)
    refine (dif_pos h).trans (hb _ _ _ _ ?_)
    rw [← faceCollapse_eq_map_of_le hl h.choose_spec.le, ← faceCollapse_eq_map_of_le hl hi.le]
  obtain ⟨f, hf, hfg⟩ := hext (Fin (k + 1) → ℝ) (by simp; omega)
    (⋃ i, {v | barycentric v i < 1 / 8}) (affineSimplex (k + 1) ∩ ⋃ i, {v | barycentric v i = 0})
    (isOpen_iUnion fun i => isOpen_lt (hc i) continuous_const)
    ((AffineSimplex.isCompact _).inter_right
      (isClosed_iUnion_of_finite fun i => isClosed_eq (hc i) continuous_const))
    (fun v hv => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hv.2
      exact mem_iUnion.2 ⟨i, show barycentric v i < 1 / 8 by
        rw [show barycentric v i = 0 from hi]; norm_num⟩) g fun v hv => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hv
      obtain ⟨U, r, hU, hsub, hr, hbr⟩ := (b i).2
      have hl := hasLargeCoord_comp_succAbove hk (sum_barycentric v) (le_of_lt hi)
      have hs : ContDiffAt ℝ ∞ (fun v : Fin (k + 1) → ℝ => barycentric v ∘ i.succAbove) v :=
        contDiffAt_pi.2 fun l => (contDiff_pi.1 (contDiff_barycentric (k + 1)) _).contDiffAt
      have h : ContMDiffAt 𝓘(ℝ, Fin (k + 1) → ℝ) J ∞
          (fun v => r (faceCollapse (barycentric v ∘ i.succAbove)).1) v :=
        (hr.contMDiffAt (hU.mem_nhds (hsub (faceCollapse (barycentric v ∘ i.succAbove)).2))).comp v
          (ContDiffAt.comp (g := fun z => (faceCollapse z).1) v (contDiffAt_faceCollapse hl)
            hs).contMDiffAt
      refine (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(isOpen_lt (hc i) continuous_const).mem_nhds hi] with w hw
      exact (hg w i hw).trans (hbr _).symm
  refine ⟨(SmoothSimplex.standard (k + 1)).map hf, fun i x => ?_⟩
  have hx := barycentric_tail (stdSimplex.map i.succAbove x).2.2
  have h0 : barycentric (Fin.tail (stdSimplex.map i.succAbove x).1) i = 0 := by
    rw [hx, map_succAbove_apply_self]
  refine (hfg _ ⟨mem_affineSimplex_iff_barycentric.2 (by rw [hx]; exact (stdSimplex.map _ x).2),
    mem_iUnion.2 ⟨i, h0⟩⟩).trans ((hg _ i (by rw [h0]; norm_num)).trans ?_)
  rw [hx]
  exact congrArg (fun z => (b i).1 (faceCollapse z)) (funext fun j => map_succAbove_apply i x j)

end Manifold
