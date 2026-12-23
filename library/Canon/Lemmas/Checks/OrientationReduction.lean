/-
A Riemannian manifold is orientable when its orthonormal frames reduce to the group SO(m).
-/
import Canon.Lemmas.Checks.Orientation.StructureGroup

/-!
# Orientability by orthonormal frames with transition matrices in `SO(m)`

With a metric on the tangent bundle, its local trivialisations for the structure group `O(m)` are
the continuous orthonormal frames on open sets.  A reduction to `SO(m)` is a collection of such
frames whose open sets cover the manifold and whose transition matrices lie in `SO(m)`.  A manifold
is orientable exactly when there is one.  For principal bundles instead of frames this is
`Checks.exists_bijective_tangentReduction`.

## Main results

* `Checks.OrientationReduction.isOrientableB_iff`: the two notions of orientability agree.
-/

open scoped Manifold Topology
open Bundle Module Manifold

namespace Checks.OrientationReduction

/-- The transition matrix of two orthonormal bases is in `SO(m)` exactly when they have the same
orientation. -/
theorem toMatrix_mem_specialOrthogonalGroup_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {m k : ℕ} (hk : m = k) (b b' : OrthonormalBasis (Fin m) ℝ V) :
    b.toBasis.toMatrix b' ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ ↔
      (b.toBasis.reindex (finCongr hk)).orientation =
        (b'.toBasis.reindex (finCongr hk)).orientation := by
  subst hk
  have h := b.toMatrix_orthonormalBasis_mem_orthogonal b'
  simp only [Matrix.mem_specialOrthogonalGroup_iff, h, true_and, finCongr_refl, Basis.reindex_refl]
  rw [Basis.orientation_eq_iff_det_pos, OrthonormalBasis.coe_toBasis, Basis.det_apply]
  refine ⟨fun h1 => h1 ▸ one_pos, fun h1 => ?_⟩
  refine (b.det_to_matrix_orthonormalBasis_real b').resolve_right fun h2 => ?_
  rw [← Basis.det_apply, h2] at h1
  norm_num at h1

variable {m : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin m)) H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- A manifold of dimension `m` with a continuous metric is orientable exactly when the structure
group `O(m)` of its tangent bundle reduces to `SO(m)`: there is a collection of continuous
orthonormal frames on open sets that cover the manifold, with transition matrices in `SO(m)`. -/
theorem isOrientableB_iff [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
    (fun x : M => TangentSpace I x)] :
    IsOrientableB I M ↔
      ∃ 𝒮 : Set (Set M × ∀ x : M, OrthonormalBasis (Fin m) ℝ (TangentSpace I x)),
        (∀ a ∈ 𝒮, IsOpen a.1 ∧
          ∀ i, ContinuousOn (fun x => (⟨x, a.2 x i⟩ : TangentBundle I M)) a.1) ∧
        (∀ x, ∃ a ∈ 𝒮, x ∈ a.1) ∧
        ∀ a ∈ 𝒮, ∀ b ∈ 𝒮, ∀ x ∈ a.1 ∩ b.1,
          (a.2 x).toBasis.toMatrix (b.2 x) ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ := by
  constructor
  · rintro ⟨o⟩
    obtain rfl | hm := eq_or_ne m 0
    · refine ⟨{a | IsOpen a.1}, fun a ha => ⟨ha, fun i => i.elim0⟩, fun x => ?_, fun a _ b _ x _ =>
        Matrix.mem_specialOrthogonalGroup_iff.2
          ⟨(a.2 x).toMatrix_orthonormalBasis_mem_orthogonal (b.2 x), Matrix.det_isEmpty⟩⟩
      obtain ⟨-, -, -, S, -⟩ := OrthonormalFrameB.exists_continuousOn_frames (n := 0)
        (E := fun x : M => TangentSpace I x) x
      exact ⟨(Set.univ, S), isOpen_univ, Set.mem_univ x⟩
    · have : NeZero m := ⟨hm⟩
      refine ⟨{a | (IsOpen a.1 ∧
          ∀ i, ContinuousOn (fun x => (⟨x, a.2 x i⟩ : TangentBundle I M)) a.1) ∧
            ∀ x, IsPositiveFrame o (.mk x (a.2 x))}, fun a ha => ha.1, fun x => ?_,
        fun a ha b hb x _ => (toMatrix_mem_specialOrthogonalGroup_iff _ _ _).2
          ((ha.2 x).trans (hb.2 x).symm)⟩
      obtain ⟨U, hU, hx, S, hpos, hS⟩ := exists_positive_frames o x
      exact ⟨(U, S), ⟨⟨hU, hS⟩, hpos⟩, hx⟩
  · rintro ⟨𝒮, h𝒮, hcov, htr⟩
    choose a ha hxa using hcov
    refine ⟨⟨fun x => (((a x).2 x).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation, fun x₀ => ?_⟩⟩
    have hx₀ := h𝒮 _ (ha x₀)
    have hU : (a x₀).1 ∈ 𝓝 x₀ := hx₀.1.mem_nhds (hxa x₀)
    filter_upwards [hU, eventually_map_orientation_of_continuousAt finrank_euclideanSpace_fin
      (fun x => ((a x₀).2 x).toBasis) fun i => by
        simpa using (hx₀.2 i).continuousAt hU] with x hx h
    rwa [← (toMatrix_mem_specialOrthogonalGroup_iff finrank_euclideanSpace_fin.symm _ _).1
      (htr _ (ha x₀) _ (ha x) x ⟨hx, hxa x⟩)]

end Checks.OrientationReduction
