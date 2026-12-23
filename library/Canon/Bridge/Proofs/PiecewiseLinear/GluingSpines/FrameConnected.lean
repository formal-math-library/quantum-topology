/-
The connected manifold of a frame without its boundary.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineFrame
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A frame without its boundary is connected

The collar of a frame given by a spine lets a locally constant function on `T ∖ D` be extended
to `T`.  A frame of a connected manifold is connected, as the ball removed from a closed one meets
the rest in a sphere.

## Main results

* `Canon.GluingSpines.IsSpineFrame.preconnectedSpace`.
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex Metric

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {M : SimplicialComplex ℝ E} {T D Q : Set E}

/-- The first of two closed sets with preconnected union and intersection is preconnected. -/
theorem isPreconnected_of_union_of_inter {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∪ B))
    (hI : IsPreconnected (A ∩ B)) : IsPreconnected A := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov hne hne'
  by_contra h
  have key : ∀ t t' : Set X, IsClosed t → IsClosed t' → A ⊆ t ∪ t' → (A ∩ t).Nonempty →
      (A ∩ t').Nonempty → A ∩ B ⊆ t → (A ∩ (t ∩ t')).Nonempty := by
    intro t t' ht ht' hcov ⟨a, ha, hat⟩ ⟨b, hb, hbt⟩ hsub
    obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hAB (A ∩ t ∪ B) (A ∩ t')
      ((hA.inter ht).union hB) (hA.inter ht')
      (fun x hx => hx.elim
        (fun hxA => (hcov hxA).imp (fun h => .inl ⟨hxA, h⟩) fun h => ⟨hxA, h⟩)
        fun hxB => .inl (.inr hxB))
      ⟨a, .inl ha, .inl ⟨ha, hat⟩⟩ ⟨b, .inl hb, hb, hbt⟩
    exact ⟨x, hx'.1, hx.elim And.right fun h => hsub ⟨hx'.1, h⟩, hx'.2⟩
  by_cases hs : A ∩ B ⊆ t
  · exact h (key t t' ht ht' hcov hne hne' hs)
  by_cases hs' : A ∩ B ⊆ t'
  · exact h (inter_comm t' t ▸ key t' t ht' ht (union_comm t' t ▸ hcov) hne' hne hs')
  obtain ⟨p, hp, hpt⟩ := not_subset.1 hs
  obtain ⟨q, hq, hqt⟩ := not_subset.1 hs'
  exact h ((isPreconnected_closed_iff.1 hI t t' ht ht' (inter_subset_left.trans hcov)
    ⟨q, hq, (hcov hq.1).resolve_right hqt⟩ ⟨p, hp, (hcov hp.1).resolve_left hpt⟩).mono
      (inter_subset_inter_left _ inter_subset_left))

namespace IsSpineFrame

variable (hF : IsSpineFrame M T D)
include hF

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A frame with a spine is connected off its boundary as soon as it is connected. -/
theorem preconnectedSpace_of_isPreconnected (hQ : IsSpineRelBoundary T D Q)
    (hT : IsPreconnected T) : PreconnectedSpace ↥(T \ D) := by
  obtain ⟨⟨K, hK, hKQ⟩, hQT, ⟨e⟩⟩ := hQ
  have hQc : IsClosed Q :=
    hKQ ▸ (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 hT
  have hD := hF.mem_boundary_iff_level_eq_zero hQc e
  refine preconnectedSpace_of_forall_constant fun f hf x y => ?_
  -- the point above the base at height at least one half
  let lift : ↥(T \ Q) → ↥(T \ D) := fun x =>
    ⟨e.symm ((e x).1, ⟨max ((e x).2 : ℝ) 2⁻¹, le_max_of_le_right (by norm_num),
      max_lt (e x).2.2.2 (by norm_num)⟩), (e.symm _).2.1, fun h => by
      rw [hD, e.apply_symm_apply] at h
      exact absurd h (ne_of_gt (lt_max_of_lt_right (by norm_num)))⟩
  have hl : Continuous lift := by fun_prop
  have hfl : ∀ (x : ↥(T \ Q)) (hx : (x : E) ∉ D), f ⟨x, x.2.1, hx⟩ = f (lift x) := fun x hx => by
    have ht : 0 < ((e x).2 : ℝ) := (e x).2.2.1.lt_of_ne fun h => hx ((hD x).2 h.symm)
    let γ : Icc ((e x).2 : ℝ) (max ((e x).2 : ℝ) 2⁻¹) → ↥(T \ D) := fun s =>
      ⟨e.symm ((e x).1, ⟨s, ht.le.trans s.2.1, s.2.2.trans_lt (max_lt (e x).2.2.2 (by norm_num))⟩),
        (e.symm _).2.1, fun h => by
          rw [hD, e.apply_symm_apply] at h
          exact absurd h (ne_of_gt (ht.trans_le s.2.1))⟩
    have : PreconnectedSpace (Icc ((e x).2 : ℝ) (max ((e x).2 : ℝ) 2⁻¹)) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have h := PreconnectedSpace.constant (f := f ∘ γ) this (hf.comp (by fun_prop))
      (x := ⟨_, left_mem_Icc.2 (le_max_left _ _)⟩) (y := ⟨_, right_mem_Icc.2 (le_max_left _ _)⟩)
    have he : e.symm ((e x).1, ⟨((e x).2 : ℝ), (e x).2.2⟩) = x := e.symm_apply_apply x
    refine Eq.trans (congrArg f (Subtype.ext ?_)) h
    exact congrArg (fun z : ↥(T \ Q) => (z : E)) he.symm
  classical
  let g : T → Bool := fun x => if h : (x : E) ∈ D then f (lift ⟨x, x.2, fun hq => (hQT hq).2 h⟩)
    else f ⟨x, x.2, h⟩
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : (x : E) ∈ D
    · have hi := IsSpineFrame.isOpenEmbedding_inclusion_sdiff (T := T) hQc
      have hx' : (x : E) ∈ T \ Q := ⟨x.2, fun hq => (hQT hq).2 hx⟩
      rw [← show inclusion sdiff_subset (⟨x, hx'⟩ : ↥(T \ Q)) = x from rfl, ← hi.continuousAt_iff]
      refine ((hf.comp hl).congr fun y => ?_).continuousAt
      show f (lift y) = g (inclusion sdiff_subset y)
      simp only [g]
      split_ifs with h
      · rfl
      · exact (hfl y h).symm
    · have hi : IsOpenEmbedding (inclusion (sdiff_subset : T \ D ⊆ T)) :=
        IsSpineFrame.isOpenEmbedding_inclusion_sdiff hF.boundary_subset.1.isClosed
      rw [← show inclusion sdiff_subset (⟨x, x.2, hx⟩ : ↥(T \ D)) = x from rfl, ← hi.continuousAt_iff]
      refine (hf.congr fun y => ?_).continuousAt
      show f y = g (inclusion sdiff_subset y)
      simp only [g]
      rw [dif_neg y.2.2]
  have h := PreconnectedSpace.constant ‹PreconnectedSpace T› hg (x := ⟨x, x.2.1⟩) (y := ⟨y, y.2.1⟩)
  simpa [g, x.2.2, y.2.2] using h

/-- **A frame of a connected manifold is connected off its boundary.** -/
theorem preconnectedSpace (hc : IsConnected M.space)
    (hQ : IsSpineRelBoundary T D Q)
    (h : (T = M.space ∧ D = (M.boundary 3).space) ∨ ((M.boundary 3).space = ∅ ∧
      ∃ B : SimplicialComplex ℝ E, B.IsCombinatorialBall 3 ∧ B.space ⊆ M.space ∧
        T = M.space \ (B.space \ (B.boundary 3).space) ∧ D = (B.boundary 3).space)) :
    PreconnectedSpace ↥(T \ D) := by
  refine hF.preconnectedSpace_of_isPreconnected hQ ?_
  obtain ⟨rfl, -⟩ | ⟨-, B, hB, hBM, hTe, hDe⟩ := h
  · exact hc.isPreconnected
  obtain ⟨hBT, φ, hφ⟩ := exists_homeomorph_ball hB
  have hBc : IsCompact B.space := isCompact_iff_compactSpace.2 φ.symm.compactSpace
  have hTB : T ∩ B.space = D := by
    rw [hTe, hDe]
    ext x
    exact ⟨fun ⟨⟨_, h⟩, hxB⟩ => by_contra fun hn => h ⟨hxB, hn⟩, fun hx =>
      ⟨⟨hBM (space_boundary_subset hx), fun h => h.2 hx⟩, space_boundary_subset hx⟩⟩
  refine isPreconnected_of_union_of_inter hF.isCompact.isClosed hBc.isClosed ?_ ?_
  · convert hc.isPreconnected using 1
    refine Subset.antisymm (union_subset hF.subset hBM) fun x hx => ?_
    by_cases hxB : x ∈ B.space
    · exact .inr hxB
    · exact .inl (hTe ▸ ⟨hx, fun h => hxB h.1⟩)
  · rw [hTB, hDe]
    have hs : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ _
    have := ((IsInducing.subtypeVal.isPreconnected_image
      (s := (Subtype.val ⁻¹' sphere 0 1 : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)))).1
        (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 sphere_subset_closedBall])).image
      (fun z => ((φ.symm z : B.space) : E)) (continuous_subtype_val.comp φ.symm.continuous).continuousOn
    convert this using 1
    ext x
    refine ⟨fun hx => ⟨φ ⟨x, space_boundary_subset hx⟩, ?_, by simp⟩, ?_⟩
    · exact mem_sphere_zero_iff_norm.2 ((hφ _).2 hx)
    · rintro ⟨z, hz, rfl⟩
      exact (hφ _).1 (by simpa [φ.apply_symm_apply] using mem_sphere_zero_iff_norm.1 hz)

end IsSpineFrame

end Canon.GluingSpines
