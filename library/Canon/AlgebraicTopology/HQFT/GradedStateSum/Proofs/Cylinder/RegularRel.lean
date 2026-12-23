/-
Homeomorphisms of 3-manifolds made smooth by a homotopy supported in an open set.
-/
import Canon.Lemmas.Topology.SupportedHomotopicId
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Smoothing a homeomorphism relative to the complement of an open set

A homeomorphism of smooth 3-manifolds that is a local diffeomorphism on a closed set `P`, the
rest being inside a compact part of an open set `U`, is homotopic to a diffeomorphism relative to
the complement of `U`, and the diffeomorphism agrees with it on `P`.

* `Manifold3.exists_diffeomorph_homotopicRel`.
-/

open Set Function Metric Topology Canon.Smoothing
open scoped Manifold ContDiff

namespace Manifold3

variable {M N : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A homeomorphism regular on a closed set `P` which, with a compact subset `R` of the open set
`U`, covers the source is homotopic relative to `Uᶜ` to a diffeomorphism equal to it on `P`. -/
theorem exists_diffeomorph_homotopicRel (G : M ≃ₜ N) {P R U : Set M} (hP : IsClosed P)
    (hPr : P ⊆ regularSet G) (hR : IsCompact R) (hU : IsOpen U) (hRU : R ⊆ U)
    (hcov : ∀ x, x ∈ P ∪ R) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, EqOn Φ G P ∧
      (Φ.toHomeomorph : C(M, N)).HomotopicRel (G : C(M, N)) Uᶜ := by
  classical
  choose ι hι hιd hι0 hιU using fun x : R =>
    SmoothUniqueness.exists_parametrization_mapsTo hU (hRU x.2)
  obtain ⟨t, ht⟩ := hR.elim_finite_subcover (fun x : R => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, mem_ball_self (by norm_num), hι0 _⟩
  have key : ∀ t : Finset R, ∃ T : M ≃ₜ M,
      (T : C(M, M)).HomotopicRel (ContinuousMap.id M) Uᶜ ∧ EqOn T id P ∧
        P ∪ ⋃ a ∈ t, ι a '' closedBall 0 (1 / 2) ⊆ regularSet (T.trans G) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨Homeomorph.refl M, .refl _, fun _ _ => rfl, ?_⟩
      simpa [show ((Homeomorph.refl M).trans G : M → N) = G from rfl] using hPr
    | @insert a t _ ih =>
      obtain ⟨T, hT, hTP, hreg⟩ := ih
      obtain ⟨S, -, -, -, hS, hSP, hreg'⟩ := exists_regular_union (hι a) (hιd a) (T.trans G)
        (hP.union (t.finite_toSet.isClosed_biUnion fun x _ =>
          ((isCompact_closedBall _ _).image (hι x).continuous).isClosed)) hreg
        (show (1 / 2 : ℝ) < 1 by norm_num)
      let ψ := ((hι a).toOpenPartialHomeomorph (ι a)).symm
      have hψ : ψ.symm '' closedBall 0 1 = ι a '' closedBall 0 1 := by simp [ψ]
      have hS' : (S : C(M, M)).HomotopicRel (ContinuousMap.id M) Uᶜ := by
        obtain ⟨K⟩ := ψ.homotopicRel_id_of_supported (isCompact_closedBall _ _)
          (convex_closedBall 0 1) (by simp [ψ]) S fun x hx => hS x (hψ ▸ hx)
        exact ⟨⟨K.toHomotopy, fun s x hx => K.prop' s x fun h => hx ((hιU a).image_subset
          (hψ ▸ h))⟩⟩
      refine ⟨S.trans T, (hS'.comp_continuousMap (T : C(M, M))).trans hT,
        fun x hx => ?_, ?_⟩
      · rw [Homeomorph.trans_apply, hSP (.inl hx)]
        exact hTP hx
      · rw [Finset.set_biUnion_insert, union_comm (ι a '' _), ← union_assoc]
        exact hreg'
  obtain ⟨T, hT, hTP, hreg⟩ := key t
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (T.trans G) := fun x => by
    rcases hcov x with hx | hx
    · exact hreg (.inl hx)
    · obtain ⟨a, ha, y, hy, rfl⟩ := mem_iUnion₂.1 (ht hx)
      exact hreg (.inr (mem_iUnion₂.2 ⟨a, ha, y, ball_subset_closedBall hy, rfl⟩))
  exact ⟨hloc.diffeomorphOfBijective (T.trans G).bijective, fun x hx => congrArg G (hTP hx),
    hT.comp_continuousMap (G : C(M, N))⟩

end Manifold3
