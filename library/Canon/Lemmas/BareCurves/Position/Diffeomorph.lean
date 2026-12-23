/-
Lemmas only: the nodes and defects of a curve do not depend on its parametrisation.
-/
import Canon.Lemmas.BareCurves.Chain.Generic

/-!
# Nodes and defects of reparametrised curves

A diffeomorphism of the domains takes the nodes and the defects of one curve to those of the other.

## Main results

* `BareCurves.nodes_comp`: nodes.
* `BareCurves.defects_comp_eq_empty_iff`: curves without defects.
* `BareCurves.IsMovingNode.of_comp`: nodes that come apart.
-/

open Function Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S T X M : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) {i : M → X} {u : T → X}

/-- **The nodes** of a reparametrised curve. -/
theorem nodes_comp : nodes i (u ∘ e) = e ⁻¹' nodes i u := by
  ext p
  refine or_congr ⟨fun ⟨q, hq, h⟩ => ⟨e q, e.injective.ne hq, h⟩, fun ⟨q, hq, h⟩ =>
    ⟨e.symm q, fun h' => hq ?_, ?_⟩⟩
    (and_congr_left' (BorderedRiemannSurface.apply_mem_interior_iff e p).symm)
  · rw [← h', e.apply_symm_apply]
  · rwa [comp_apply, e.apply_symm_apply]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A diffeomorphism takes defects to defects. -/
theorem image_mem_defects {k : ℕ} {Q : Set S} (hQ : Q ∈ defects (E := E) i (u ∘ e) k) :
    e '' Q ∈ defects (E := E) i u k := by
  have h0 {p : S} (h : curveDeriv (E := E) (u ∘ e) p = 0) : curveDeriv (E := E) u (e p) = 0 := by
    ext v
    obtain ⟨w, hw⟩ := (range_curveDeriv_comp (E := E) (u := u) (e := e) p).ge ⟨v, rfl⟩
    rw [← hw, h]
    rfl
  have hb {p : S} := (BorderedRiemannSurface.apply_mem_boundary_iff e p).2
  have hi {p : S} := (BorderedRiemannSurface.apply_mem_interior_iff e p).2
  match k with
  | 0 =>
    obtain ⟨p, hp, rfl, h⟩ := hQ
    exact ⟨e p, hb hp, image_singleton, h0 h⟩
  | 1 =>
    obtain ⟨p, rfl, h⟩ := hQ
    exact ⟨e p, image_singleton, h0 h⟩
  | 2 =>
    obtain ⟨p, hp, q, hq, rfl, hpq, h, hl⟩ := hQ
    refine ⟨e p, hb hp, e q, hb hq, image_pair _ _ _, e.injective.ne hpq, h, fun h1 => hl ?_⟩
    exact LinearIndependent.pair_symm_iff.1 (linearIndependent_edgeDeriv_comp e hq
      (LinearIndependent.pair_symm_iff.1 (linearIndependent_edgeDeriv_comp e hp h1)))
  | 3 =>
    obtain ⟨p, hp, q, hq, rfl, h⟩ := hQ
    exact ⟨e p, hi hp, e q, hb hq, image_pair _ _ _, h⟩
  | 4 =>
    obtain ⟨p, hp, q, hq, rfl, h, h1⟩ := hQ
    refine ⟨e p, hi hp, e q, hi hq, image_pair _ _ _, h, fun hpq => ?_⟩
    obtain ⟨m, hm, b, hb, h2⟩ := h1 (e.injective hpq)
    refine ⟨m, hm, surfaceDeriv e p b, fun h3 => hb ?_, ?_⟩
    · have h4 := DFunLike.congr_fun (surfaceDeriv_symm_comp e p) b
      rw [ContinuousLinearMap.comp_apply, h3, map_zero] at h4
      exact h4.symm
    · rwa [curveDeriv_comp] at h2
  | 5 =>
    obtain ⟨P, hP, hPb, rfl, h⟩ := hQ
    refine ⟨e ∘ P, e.injective.comp hP, ?_, (range_comp _ _).symm, h⟩
    rintro _ ⟨j, rfl⟩
    exact hb (hPb ⟨j, rfl⟩)
  | k + 6 => exact hQ.elim

/-- **Curves without defects** have none in other parametrisations. -/
theorem defects_comp_eq_empty_iff {k : ℕ} :
    defects (E := E) i (u ∘ e) k = ∅ ↔ defects (E := E) i u k = ∅ := by
  refine ⟨fun h => eq_empty_of_forall_notMem fun Q hQ => h.le (image_mem_defects e.symm (u := u ∘ e)
    (Q := Q) ?_), fun h => eq_empty_of_forall_notMem fun Q hQ => h.le (image_mem_defects e hQ)⟩
  have h1 : (u ∘ e) ∘ e.symm = u := funext fun q => congrArg u (e.apply_symm_apply q)
  rwa [h1]

/-- Two independent vectors may be replaced by two others that span them. -/
private theorem linearIndependent_cons_cons {n : ℕ} {x : Fin n → E} {a b a' b' : E}
    (h : LinearIndependent ℝ (Matrix.vecCons a (Matrix.vecCons b x)))
    (ha : a ∈ Submodule.span ℝ {a', b'}) (hb : b ∈ Submodule.span ℝ {a', b'}) :
    LinearIndependent ℝ (Matrix.vecCons a' (Matrix.vecCons b' x)) := by
  have := FiniteDimensional.span_of_finite ℝ
    (finite_range (Matrix.vecCons a' (Matrix.vecCons b' x)))
  rw [linearIndependent_iff_card_le_finrank_span]
  refine (linearIndependent_iff_card_eq_finrank_span.1 h).le.trans
    (Submodule.finrank_mono (Submodule.span_le.2 ?_))
  have h1 : {a', b'} ⊆ range (Matrix.vecCons a' (Matrix.vecCons b' x)) :=
    insert_subset ⟨0, rfl⟩ (singleton_subset_iff.2 ⟨1, rfl⟩)
  rw [Matrix.range_cons, Matrix.range_cons]
  refine union_subset (singleton_subset_iff.2 (Submodule.span_mono h1 ha))
    (union_subset (singleton_subset_iff.2 (Submodule.span_mono h1 hb)) ?_)
  exact range_subset_iff.2 fun j => Submodule.subset_span ⟨j.succ.succ, rfl⟩

/-- **A node that comes apart** does so in other parametrisations. -/
theorem IsMovingNode.of_comp {η : S → E} (h : IsMovingNode i (u ∘ e) η) :
    IsMovingNode i u (η ∘ e.symm) := by
  have h0 {P : Set S} (h : nodes i (u ∘ e) = P) : nodes i u = e '' P := by
    rw [← h, nodes_comp]
    exact (image_preimage_eq _ e.surjective).symm
  rcases h with ⟨p, hp, q, hq, hpq, h1, h2, h3⟩ | ⟨p, hp, h1, h2⟩
  · obtain ⟨c, -, hc⟩ := exists_edgeDeriv_comp (E := E) e (u := u) hp
    obtain ⟨c', -, hc'⟩ := exists_edgeDeriv_comp (E := E) e (u := u) hq
    refine .inl ⟨e p, (BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp, e q,
      (BorderedRiemannSurface.apply_mem_boundary_iff e q).2 hq, e.injective.ne hpq, h1,
      (h0 h2).trans (image_pair _ _ _), ?_⟩
    rw [comp_apply, comp_apply, e.symm_apply_apply, e.symm_apply_apply]
    exact linearIndependent_cons_cons h3
      (hc ▸ Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _)))
      (hc' ▸ Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_of_mem _ rfl)))
  · refine .inr ⟨e p, (BorderedRiemannSurface.apply_mem_interior_iff e p).2 hp,
      (h0 h1).trans image_singleton, fun m hm => ?_⟩
    have h3 (b) : curveDeriv (E := E) (u ∘ e) p b ∈ Submodule.span ℝ
        {curveDeriv u (e p) (EuclideanSpace.single 0 (1 : ℝ)), edgeDeriv E u (e p)} := by
      have h4 (b : EuclideanSpace ℝ (Fin 2)) :
          b = b 0 • EuclideanSpace.single 0 1 + b 1 • EuclideanSpace.single 1 1 := by
        ext k
        fin_cases k <;> simp
      rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, h4 (surfaceDeriv e p b), map_add,
        map_smul, map_smul]
      exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
    rw [comp_apply, e.symm_apply_apply]
    exact linearIndependent_cons_cons (h2 m hm) (h3 _) (h3 _)

end BareCurves
