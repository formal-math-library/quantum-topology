/-
The disc theorem for finitely many disjoint balls at once.
-/
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.Manifold.DiscTheoremBalls

/-!
# The disc theorem for finitely many balls

In a connected oriented manifold without boundary of dimension at least two, finitely many
disjoint positively oriented balls correspond to as many others on their closed unit balls under
one diffeomorphism that preserves the orientation.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_diffeomorph_extend_balls`: a compactly supported diffeomorphism of
  space extends along disjoint balls at once.
* `FieldTheoryResults.SurgeryHQFT.exists_diffeomorph_eqOn_balls`: the disc theorem.
* `FieldTheoryResults.SurgeryHQFT.exists_diffeomorph_eqOn_balls_of_isPreconnected`: the disc theorem in a
  connected open set.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {ι : Type*} [Finite ι] {i j : ι → EuclideanSpace ℝ (Fin n) → M}

/-- A diffeomorphism of space with compact support extends along disjoint balls at once. -/
theorem exists_diffeomorph_extend_balls (o : Orientation (𝓡 n) M)
    (hi : ∀ c, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (i c)) (hinj : ∀ c, Injective (i c))
    (hdisj : Pairwise (Disjoint on fun c => range (i c)))
    (h : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n))
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) (hhC : ∀ v ∉ C, h v = v) :
    ∃ g : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M, o.Preserves o g ∧ (∀ c v, g (i c v) = i c (h v)) ∧
      ∀ x, (∀ c, x ∉ range (i c)) → g x = x := by
  classical
  cases nonempty_fintype ι
  suffices key : ∀ s : Finset ι, ∃ g : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M, o.Preserves o g ∧
      (∀ c ∈ s, ∀ v, g (i c v) = i c (h v)) ∧
      ∀ x, (∀ c ∈ s, x ∉ range (i c)) → g x = x by
    obtain ⟨g, hg, hgi, hgx⟩ := key Finset.univ
    exact ⟨g, hg, fun c => hgi c (Finset.mem_univ c), fun x hx => hgx x fun c _ => hx c⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl (𝓡 n) M ∞, Orientation.Preserves.id o,
      fun c hc => absurd hc (Finset.notMem_empty c), fun _ _ => rfl⟩
  | @insert c s hc ih =>
    obtain ⟨g, hg, hgi, hgout⟩ := ih
    obtain ⟨k, hk, hki, hkout⟩ := exists_diffeomorph_extend_ball (hi c) (hinj c) h hC hhC
    have hoff : ∀ d ∈ s, ∀ v, i d v ∉ range (i c) := fun d hd v =>
      (hdisj fun e : d = c => hc (e ▸ hd)).notMem_of_mem_left (mem_range_self v)
    refine ⟨g.trans k, (hk o).comp hg (k.contMDiff.mdifferentiable (by simp))
      (g.contMDiff.mdifferentiable (by simp)), fun d hd v => ?_, fun x hx => ?_⟩
    · rw [Diffeomorph.coe_trans, comp_apply]
      rcases Finset.mem_insert.1 hd with rfl | hd
      · rw [hgout (i d v) fun e he ⟨w, hw⟩ => hoff e he w ⟨v, hw.symm⟩, hki]
      · rw [hgi d hd, hkout _ fun hmem => hoff d hd _ (image_subset_range _ _ hmem)]
    · rw [Diffeomorph.coe_trans, comp_apply, hgout x fun d hd => hx d (Finset.mem_insert_of_mem hd),
        hkout x fun hmem => hx c (Finset.mem_insert_self c s) (image_subset_range _ _ hmem)]

/-- **The disc theorem for finitely many balls in an open set.**  In a manifold without boundary of
dimension at least two, finitely many disjoint positively oriented balls in a connected open set
correspond on their closed unit balls to as many others there under a diffeomorphism that preserves
the orientation and is the identity off the open set. -/
theorem exists_diffeomorph_eqOn_balls_of_isPreconnected (hn : 1 < n) (o : Orientation (𝓡 n) M)
    {W : Set M} (hWo : IsOpen W) (hW : IsPreconnected W)
    (hi : ∀ c, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (i c)) (hinj : ∀ c, Injective (i c))
    (hio : ∀ c, (Orientation.euclidean n).Preserves o (i c)) (hiW : ∀ c v, i c v ∈ W)
    (hdisj : Pairwise (Disjoint on fun c => range (i c)))
    (hj : ∀ c, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (j c)) (hjnj : ∀ c, Injective (j c))
    (hjo : ∀ c, (Orientation.euclidean n).Preserves o (j c)) (hjW : ∀ c v, j c v ∈ W)
    (hdisj' : Pairwise (Disjoint on fun c => range (j c))) :
    ∃ g : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M, o.Preserves o g ∧ (∀ x ∉ W, g x = x) ∧
      ∀ c, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g (i c v) = j c v := by
  have hE : 1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rwa [finrank_euclideanSpace_fin]
  have hcentre : ∀ f : ι → EuclideanSpace ℝ (Fin n) → M,
      Pairwise (Disjoint on fun c => range (f c)) → Injective fun c => f c 0 :=
    fun f hf c d h => by
      by_contra hne
      exact disjoint_left.1 (hf hne) (mem_range_self (f := f c) 0) ⟨0, (h : f c 0 = f d 0).symm⟩
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_isPush_forall_comp_eventuallyEq (o := o) hE hWo hW (P := ∅)
    finite_empty (f := i) (g := j)
    (fun c => (hi c).contMDiff) (fun c => (hj c).contMDiff)
    (fun c => Orientation.preserves_iff_forall_preservesAt.1 (hio c) 0)
    (fun c => Orientation.preserves_iff_forall_preservesAt.1 (hjo c) 0)
    (hcentre i hdisj) (hcentre j hdisj') (fun c => ⟨hiW c 0, notMem_empty _⟩)
    (fun c => ⟨hjW c 0, notMem_empty _⟩)
  -- one small scale for all the germs
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (eventually_all.2 hΦe :
      ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ∀ c, Φ (i c v) = j c v)
  obtain ⟨ρ, C, hC, hρC, hρ⟩ :=
    exists_compactlySupported_diffeomorph_eqOn_ball (n := n) (f := fun v => δ • v) isOpen_univ
      (subset_univ _) (contDiff_id.const_smul δ).contDiffOn
      (smul_right_injective _ hδ.ne').injOn
      (fun x _ => by
        rw [show fderiv ℝ (fun v : EuclideanSpace ℝ (Fin n) => δ • v) x =
          δ • ContinuousLinearMap.id ℝ _ from ((hasFDerivAt_id x).const_smul δ).fderiv]
        exact ⟨smul_right_injective _ hδ.ne', fun y => ⟨δ⁻¹ • y, smul_inv_smul₀ hδ.ne' y⟩⟩)
      (by
        rw [show fderiv ℝ (fun v : EuclideanSpace ℝ (Fin n) => δ • v) 0 =
          δ • ContinuousLinearMap.id ℝ _ from
            ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n))).const_smul δ).fderiv]
        simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
          ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
        exact pow_pos hδ _)
  obtain ⟨a, ha, hai, hax⟩ := exists_diffeomorph_extend_balls o hi hinj hdisj ρ hC hρC
  obtain ⟨b, hb, hbj, hbx⟩ := exists_diffeomorph_extend_balls o hj hjnj hdisj' ρ hC hρC
  refine ⟨(a.trans Φ).trans b.symm, ?_, fun x hx => ?_, fun c v hv => ?_⟩
  · exact (hb.of_inverse b.apply_symm_apply (b.contMDiff.mdifferentiable (by simp))
      (b.symm.contMDiff.mdifferentiable (by simp))).comp
        ((hΦ.preserves).comp ha (Φ.contMDiff.mdifferentiable (by simp))
          (a.contMDiff.mdifferentiable (by simp)))
        (b.symm.contMDiff.mdifferentiable (by simp))
        ((a.trans Φ).contMDiff.mdifferentiable (by simp))
  · show b.symm (Φ (a x)) = x
    obtain ⟨ψ, -, -, -, -, h1, K, -, hK, hψ⟩ := hΦ
    rw [hax x fun c ⟨v, hv⟩ => hx (hv ▸ hiW c v), ← h1, hψ 1 x fun h => hx (hK h).1]
    exact (congrArg b.symm (hbx x fun c ⟨v, hv⟩ => hx (hv ▸ hjW c v))).symm.trans
      (b.symm_apply_apply x)
  · have hv' : δ • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) δ := by
      rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      exact mul_le_of_le_one_right hδ.le hv
    show b.symm (Φ (a (i c v))) = j c v
    rw [hai, hρ v hv, hball hv' c, ← hρ v hv, ← hbj, b.symm_apply_apply]

/-- **The disc theorem for finitely many balls.**  In a connected manifold without boundary of
dimension at least two, finitely many disjoint positively oriented balls correspond on their
closed unit balls to as many others under a diffeomorphism that preserves the orientation. -/
theorem exists_diffeomorph_eqOn_balls [PreconnectedSpace M] (hn : 1 < n)
    (o : Orientation (𝓡 n) M)
    (hi : ∀ c, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (i c)) (hinj : ∀ c, Injective (i c))
    (hio : ∀ c, (Orientation.euclidean n).Preserves o (i c))
    (hdisj : Pairwise (Disjoint on fun c => range (i c)))
    (hj : ∀ c, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (j c)) (hjnj : ∀ c, Injective (j c))
    (hjo : ∀ c, (Orientation.euclidean n).Preserves o (j c))
    (hdisj' : Pairwise (Disjoint on fun c => range (j c))) :
    ∃ g : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M, o.Preserves o g ∧
      ∀ c, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g (i c v) = j c v := by
  obtain ⟨g, hg, -, hgij⟩ := exists_diffeomorph_eqOn_balls_of_isPreconnected hn o isOpen_univ
    isPreconnected_univ hi hinj hio (fun _ _ => mem_univ _) hdisj hj hjnj hjo
    (fun _ _ => mem_univ _) hdisj'
  exact ⟨g, hg, hgij⟩

end FieldTheoryResults.SurgeryHQFT

end
