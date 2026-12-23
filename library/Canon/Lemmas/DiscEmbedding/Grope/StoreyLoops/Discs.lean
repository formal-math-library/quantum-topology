/-
Loops of plumbed discs with trivial double point loops.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Pieces

/-!
# A disc with trivial double point loops

A disc of a plumbed family is the image of a convex set with finitely many pairs of points
identified, so a path transport has a potential on it as soon as it is trivial on the segments
between the points of each pair.

## Main results

* `DiscEmbedding.PlumbedDiscs.isPotentialPiece_disc`.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- **A disc with trivial double point loops** in an open set `W` is a piece for the path
transport. -/
theorem PlumbedDiscs.isPotentialPiece_disc [T2Space M] {ι : Type*} (D : PlumbedDiscs J M ι)
    {W : Set M} {G : Type*} [Group G] (τ : PathTransport ↥W G)
    (hX : ∀ x : ↥W, ∃ V ∈ 𝓝 x, ∀ (a : ↥W) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    (i : ι) (hW : D.disc i ⊆ W)
    (hloops : ∀ pq ∈ D.pairs, pq.1.1 = i → pq.2.1 = i → ∀ (x : ↥W) (γ : Path x x),
      (∀ t : I, (γ t : M) = D.toFun i ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) →
      τ.toFun γ = 1) :
    IsPotentialPiece τ (Subtype.val ⁻¹' D.disc i : Set ↥W) := by
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) := inferInstance
  have hdom : ∀ x : closedBall (0 : ℂ) 1,
      ((x : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius := fun x =>
    ⟨closedBall_subset_ball one_lt_two x.2, by simpa using D.radius_pos⟩
  let φ : C(closedBall (0 : ℂ) 1, ↥W) := ⟨fun x => ⟨D.toFun i (x, 0), hW ⟨x, x.2, rfl⟩⟩,
    ((D.contMDiffOn i).continuousOn.comp_continuous (by fun_prop) hdom).subtype_mk _⟩
  let seg : ∀ u v : closedBall (0 : ℂ) 1, Path u v := fun u v =>
    { toFun := fun t => ⟨(1 - (t : ℝ)) • (u : ℂ) + (t : ℝ) • (v : ℂ),
        convex_closedBall (0 : ℂ) 1 u.2 v.2 (by linarith [t.2.2]) t.2.1 (by ring)⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have hpiece : IsPotentialPiece τ (range φ) := by
    refine IsPotentialPiece.range hX φ (fun u l => ?_) fun u v h => ?_
    · rw [τ.map_homotopic ((SimplyConnectedSpace.paths_homotopic l (Path.refl u)).map φ)]
      exact (τ.toFun_congr _ (Path.refl _) fun _ => rfl).trans (PathTransport.map_refl τ _)
    · have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
      obtain ⟨-, huv, -⟩ | ⟨pq, hpq, ⟨hi, hj, h1, h2⟩ | ⟨hi, hj, h1, h2⟩⟩ :=
        PlumbedDiscs.eq_cases u.2 v.2 h0 h0 (congrArg Subtype.val h)
      · obtain rfl := Subtype.ext huv
        exact ⟨Path.refl u, (τ.toFun_congr _ (Path.refl _) fun _ => rfl).trans
          (PathTransport.map_refl τ _)⟩
      · simp only [sheetFlip_zero, add_zero] at h1 h2
        refine ⟨seg u v, (τ.toFun_congr ((seg u v).map φ.continuous)
          (((seg u v).map φ.continuous).cast rfl h) fun _ => rfl).trans
            (hloops pq hpq hi hj _ _ fun t => ?_)⟩
        simp [φ, seg, ← h1, ← h2]
      · simp only [sheetFlip_zero, add_zero] at h1 h2
        have hn := hloops pq hpq hj hi _ (((seg v u).map φ.continuous).cast rfl h.symm)
          fun t => by simp [φ, seg, ← h1, ← h2]
        refine ⟨(seg v u).symm, ?_⟩
        rw [← Path.map_symm, PathTransport.toFun_symm,
          (τ.toFun_congr ((seg v u).map φ.continuous)
            (((seg v u).map φ.continuous).cast rfl h.symm) fun _ => rfl).trans hn, inv_one]
  convert hpiece using 1
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.2, rfl⟩

end DiscEmbedding

end
