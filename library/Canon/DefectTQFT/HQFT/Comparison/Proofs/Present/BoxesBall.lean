/-
Finitely many boxes placed in one ball, by the disc theorem for one ball at a time.
-/
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Placement

/-!
# Boxes in one ball, from the disc theorem for one ball

The germs of finitely many balls are matched one ball at a time, each move avoiding the centres
that are already in place; a contraction of each ball then makes the match exact on unit balls.
Only the disc theorem for one ball is used, so the file can stand beside the surgery lemmas of
`Canon.Lemmas.Manifold.Surgery`.

## Main results

* `FurtherProofs.SurgeryHQFT.exists_diffeomorph_eqOn_balls`: the disc theorem for finitely many
  balls.
* `FurtherProofs.SurgeryHQFT.exists_boxesBall`: finitely many boxes at given places of one ball.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.SurgeryHQFT

section Balls

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {ι : Type*} [Finite ι] {i j : ι → EuclideanSpace ℝ (Fin n) → M}

/-- The germs of finitely many disjoint positive balls are carried onto those of others by one
diffeomorphism that keeps the orientation. -/
theorem exists_diffeomorph_germs [PreconnectedSpace M] (hn : 1 < n) (o : Orientation (𝓡 n) M)
    (hi : ∀ c, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (i c)) (hinj : ∀ c, Injective (i c))
    (hio : ∀ c, (Orientation.euclidean n).Preserves o (i c))
    (hid : Pairwise (Disjoint on fun c => range (i c)))
    (hj : ∀ c, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (j c)) (hjnj : ∀ c, Injective (j c))
    (hjo : ∀ c, (Orientation.euclidean n).Preserves o (j c))
    (hjd : Pairwise (Disjoint on fun c => range (j c))) :
    ∃ g : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M, o.Preserves o g ∧ ∀ c, ∀ᶠ v in 𝓝 0, g (i c v) = j c v := by
  classical
  cases nonempty_fintype ι
  suffices key : ∀ s : Finset ι, ∃ g : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M,
      o.Preserves o g ∧ ∀ c ∈ s, ∀ᶠ v in 𝓝 0, g (i c v) = j c v by
    obtain ⟨g, hg, hge⟩ := key Finset.univ
    exact ⟨g, hg, fun c => hge c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl (𝓡 n) M ∞, Orientation.Preserves.id o, by simp⟩
  | @insert d s hd ih =>
    obtain ⟨g, hg, hge⟩ := ih
    set F : Set M := (fun c => j c 0) '' (s : Set ι)
    have hF : F.Finite := s.finite_toSet.image _
    have hgi : ∀ v, g (i d v) ∈ univ \ F := fun v => ⟨trivial, fun ⟨c, hc, e⟩ =>
      (hid fun h : d = c => hd (h ▸ hc)).ne_of_mem (mem_range_self v) (mem_range_self 0)
        (g.injective (e.symm.trans (hge c hc).self_of_nhds.symm))⟩
    have hjd' : ∀ v, j d v ∈ univ \ F := fun v => ⟨trivial, fun ⟨c, hc, e⟩ =>
      (hjd fun h : d = c => hd (h ▸ hc)).ne_of_mem (mem_range_self v) (mem_range_self 0) e.symm⟩
    obtain ⟨h, hh, ⟨K, hK, hKF, hfix⟩, heq⟩ :=
      exists_diffeomorph_eqOn_ball_of_isPreconnected o (isOpen_univ.sdiff hF.isClosed)
        (isPreconnected_diff_finite (I := 𝓡 n)
          (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hn)
          isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) hF)
        (fun _ _ => BoundarylessManifold.isInteriorPoint)
        (i := g ∘ i d) (i' := j d)
        (fun v => IsLocalDiffeomorphAt.comp (hf := hi d v) (hg := g.isLocalDiffeomorph _))
        (g.injective.comp (hinj d))
        (hg.comp (hio d) (g.contMDiff.mdifferentiable (by simp))
          ((hi d).contMDiff.mdifferentiable (by simp)))
        hgi (hj d) (hjnj d) (hjo d) hjd'
    refine ⟨g.trans h, (hh o).comp hg (h.contMDiff.mdifferentiable (by simp))
      (g.contMDiff.mdifferentiable (by simp)), fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) one_pos] with v hv
      exact heq v hv
    · filter_upwards [hge c hc, (hj c).contMDiff.continuous.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds fun h0 => (hKF h0).2 ⟨c, hc, rfl⟩)] with v hv hvK
      rw [Diffeomorph.coe_trans, comp_apply, hv]
      exact hfix _ hvK

/-- A compactly supported diffeomorphism of space acts along all of finitely many disjoint balls
at once. -/
theorem exists_diffeomorph_along_balls (o : Orientation (𝓡 n) M)
    (hi : ∀ c, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (i c)) (hinj : ∀ c, Injective (i c))
    (hid : Pairwise (Disjoint on fun c => range (i c)))
    (σ : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n))
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) (hσ : ∀ v ∉ C, σ v = v) :
    ∃ g : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M, o.Preserves o g ∧ ∀ c v, g (i c v) = i c (σ v) := by
  choose k hk hki hfix using fun c => exists_diffeomorph_extend_ball (hi c) (hinj c) σ hC hσ
  classical
  cases nonempty_fintype ι
  suffices key : ∀ s : Finset ι, ∃ g : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M, o.Preserves o g ∧
      ∀ c v, g (i c v) = if c ∈ s then i c (σ v) else i c v by
    obtain ⟨g, hg, hgi⟩ := key Finset.univ
    exact ⟨g, hg, fun c v => by simpa using hgi c v⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl (𝓡 n) M ∞, Orientation.Preserves.id o, fun _ _ => rfl⟩
  | @insert d s hd ih =>
    obtain ⟨g, hg, hgi⟩ := ih
    refine ⟨g.trans (k d), (hk d o).comp hg ((k d).contMDiff.mdifferentiable (by simp))
      (g.contMDiff.mdifferentiable (by simp)), fun c v => ?_⟩
    rw [Diffeomorph.coe_trans, comp_apply, hgi]
    rcases eq_or_ne c d with rfl | hne
    · rw [if_neg hd, hki, if_pos (Finset.mem_insert_self c s)]
    · have hoff : ∀ w, k d (i c w) = i c w := fun w => hfix d _ fun hmem =>
        disjoint_left.1 (hid hne) (mem_range_self w) (image_subset_range _ _ hmem)
      simp only [Finset.mem_insert, hne, false_or]
      split_ifs <;> exact hoff _

/-- **The disc theorem for finitely many balls.** In a connected manifold without boundary of
dimension at least two, finitely many disjoint positive balls correspond on their closed unit
balls to as many others under a diffeomorphism that keeps the orientation. -/
theorem exists_diffeomorph_eqOn_balls [PreconnectedSpace M] (hn : 1 < n) (o : Orientation (𝓡 n) M)
    (hi : ∀ c, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (i c)) (hinj : ∀ c, Injective (i c))
    (hio : ∀ c, (Orientation.euclidean n).Preserves o (i c))
    (hid : Pairwise (Disjoint on fun c => range (i c)))
    (hj : ∀ c, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (j c)) (hjnj : ∀ c, Injective (j c))
    (hjo : ∀ c, (Orientation.euclidean n).Preserves o (j c))
    (hjd : Pairwise (Disjoint on fun c => range (j c))) :
    ∃ g : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M, o.Preserves o g ∧
      ∀ c, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g (i c v) = j c v := by
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_diffeomorph_germs hn o hi hinj hio hid hj hjnj hjo hjd
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (eventually_all.2 hΦe)
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    r • ContinuousLinearMap.id ℝ _
  have hdet : 0 < L.det := by
    simp only [L, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hr _
  have hbij : Bijective L :=
    ⟨smul_right_injective _ hr.ne', fun y => ⟨r⁻¹ • y, smul_inv_smul₀ hr.ne' y⟩⟩
  obtain ⟨σ, C, hC, hσC, hσ⟩ :=
    exists_compactlySupported_diffeomorph_eqOn_ball (n := n) (f := L) isOpen_univ (subset_univ _)
      L.contDiff.contDiffOn hbij.injective.injOn
      (fun x _ => by rw [L.fderiv]; exact hbij) (by rw [L.fderiv]; exact hdet)
  obtain ⟨a, ha, hai⟩ := exists_diffeomorph_along_balls o hi hinj hid σ hC hσC
  obtain ⟨b, hb, hbj⟩ := exists_diffeomorph_along_balls o hj hjnj hjd σ hC hσC
  refine ⟨(a.trans Φ).trans b.symm, ?_, fun c v hv => ?_⟩
  · exact (hb.of_inverse b.apply_symm_apply (b.contMDiff.mdifferentiable (by simp))
      (b.symm.contMDiff.mdifferentiable (by simp))).comp
        (hΦ.comp ha (Φ.contMDiff.mdifferentiable (by simp))
          (a.contMDiff.mdifferentiable (by simp)))
        (b.symm.contMDiff.mdifferentiable (by simp))
        ((a.trans Φ).contMDiff.mdifferentiable (by simp))
  · have hmem : σ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [hσ v hv, mem_closedBall_zero_iff]
      rw [mem_closedBall_zero_iff] at hv
      simp only [L, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hv
    have hΦv : Φ (i c (σ v)) = j c (σ v) := hball hmem c
    show b.symm (Φ (a (i c v))) = j c v
    rw [hai, hΦv, ← hbj, b.symm_apply_apply]

end Balls

/-- A closed box of space is compact. -/
theorem isCompact_box (lo hi : Fin 3 → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo k) (hi k)} := by
  convert (isCompact_univ_pi fun k : Fin 3 => isCompact_Icc (a := lo k) (b := hi k)).image
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous using 1
  rw [ContinuousLinearEquiv.image_symm_eq_preimage]
  ext x
  simp [Pi.le_def, forall_and]

/-- Boxes with disjoint images under maps defined near them have neighbourhoods with disjoint
images. -/
theorem exists_nhds_disjoint_images {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι : Type*}
    [Finite ι] {lo hi : ι → Fin 3 → ℝ} {W : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hW : ∀ c, IsOpen (W c))
    (hbox : ∀ c, {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo c k) (hi c k)} ⊆ W c)
    {f : ι → EuclideanSpace ℝ (Fin 3) → Y} (hf : ∀ c, ContinuousOn (f c) (W c))
    (hd : Pairwise (Disjoint on fun c =>
      f c '' {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo c k) (hi c k)})) :
    ∃ U : ι → Set (EuclideanSpace ℝ (Fin 3)), (∀ c, IsOpen (U c) ∧
      {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo c k) (hi c k)} ⊆ U c ∧ U c ⊆ W c) ∧
      ∀ c d, c ≠ d → Disjoint (f c '' U c) (f d '' U d) := by
  classical
  have hcpt : ∀ c, IsCompact
      (f c '' {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo c k) (hi c k)}) := fun c =>
    (isCompact_box _ _).image_of_continuousOn ((hf c).mono (hbox c))
  choose A B hA hB hKA hKB hAB using fun c => SeparatedNhds.of_isCompact_isCompact (hcpt c)
    (isCompact_iUnion fun d : {d // d ≠ c} => hcpt d.1)
    (disjoint_iUnion_right.2 fun d => hd d.2.symm)
  refine ⟨fun c => W c ∩ f c ⁻¹' (A c ∩ ⋂ d : {d // d ≠ c}, B d.1), fun c =>
    ⟨(hf c).isOpen_inter_preimage (hW c) ((hA c).inter (isOpen_iInter_of_finite fun d => hB _)),
      fun x hx => ⟨hbox c hx, hKA c (mem_image_of_mem _ hx), mem_iInter.2 fun d =>
        hKB d.1 (mem_iUnion.2 ⟨⟨c, d.2.symm⟩, mem_image_of_mem _ hx⟩)⟩,
      inter_subset_left⟩, fun c d hne => ?_⟩
  refine (hAB c).mono ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2.1
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_iInter.1 hx.2.2 ⟨c, hne⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [PreconnectedSpace N] {o : Manifold.Orientation (𝓡 3) N}

/-- **Boxes in one ball.** Finitely many boxes with oriented embeddings of neighbourhoods with
disjoint images lie in one ball of the manifold at any prescribed disjoint places: near each box
the ball restricted to its place is the embedding. -/
theorem exists_boxesBall {ι : Type*} [Finite ι] {lo hi : ι → Fin 3 → ℝ}
    (hlt : ∀ c k, lo c k < hi c k) {W : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hW : ∀ c, IsOpen (W c))
    (hbox : ∀ c, {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo c k) (hi c k)} ⊆ W c)
    {e : ι → EuclideanSpace ℝ (Fin 3) → N} (heinj : ∀ c, InjOn (e c) (W c))
    (he : ∀ c, ∀ x ∈ W c, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e c) x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o (e c) x)
    (hed : Pairwise (Disjoint on fun c =>
      e c '' {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo c k) (hi c k)}))
    {b : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hbinj : ∀ c, InjOn (b c) (W c))
    (hb : ∀ c, ∀ x ∈ W c, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b c) x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) (b c) x)
    (hbd : Pairwise (Disjoint on fun c =>
      b c '' {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo c k) (hi c k)}))
    {k : EuclideanSpace ℝ (Fin 3) → N} (hk : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ k)
    (hkinj : Injective k) (hko : (Manifold.Orientation.euclidean 3).Preserves o k) :
    ∃ J : EuclideanSpace ℝ (Fin 3) → N, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ J ∧ Injective J ∧
      (Manifold.Orientation.euclidean 3).Preserves o J ∧
      ∀ c, ∀ᶠ x in 𝓝ˢ {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo c k) (hi c k)},
        J (b c x) = e c x := by
  classical
  set K := fun c => {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo c k) (hi c k)}
  obtain ⟨U, hU, hUd⟩ := exists_nhds_disjoint_images hW hbox (f := e)
    (fun c x hx => (he c x hx).1.contMDiffAt.continuousAt.continuousWithinAt) hed
  obtain ⟨V, hV, hVd⟩ := exists_nhds_disjoint_images hW hbox (f := b)
    (fun c x hx => (hb c x hx).1.contMDiffAt.continuousAt.continuousWithinAt) hbd
  -- a ball about each box, with the box inside its unit ball
  choose ρ hρ hρinj hρo hρU hρK using fun c => FieldTheoryResults.Orbifold.exists_boxBall
    (N := EuclideanSpace ℝ (Fin 3)) (o := Manifold.Orientation.euclidean 3)
    ((hU c).1.inter (hV c).1) (hlt c) (subset_inter (hU c).2.1 (hV c).2.1) (injOn_id _)
    fun x _ => ⟨(Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph x,
      Manifold.Orientation.preservesAt_id _ x⟩
  set D : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have hD : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D v ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) D v :=
    fun v => ⟨D.toDiffeomorph.isLocalDiffeomorph v,
      Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
        rw [D.fderiv]
        change 0 < LinearMap.det ((2 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _))
        rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
        positivity)⟩
  set τ := fun c v => ρ c (D v)
  have hmem : ∀ c v, τ c v ∈ U c ∩ V c := fun c v => by simpa using hρU c (D v)
  have hτinj : ∀ c, Injective (τ c) := fun c => (hρinj c).comp D.injective
  have hτ : ∀ c v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (τ c) v ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) (τ c) v :=
    fun c v => ⟨IsLocalDiffeomorphAt.comp (hf := (hD v).1) (hg := hρ c (D v)),
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (hρo c) _).comp (hD v).2
        ((hρ c _).mdifferentiableAt (by simp)) ((hD v).1.mdifferentiableAt (by simp))⟩
  have hbτ : ∀ c v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b c ∘ τ c) v ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (b c ∘ τ c) v := fun c v =>
    have hw := hb c _ ((hV c).2.2 (hmem c v).2)
    ⟨IsLocalDiffeomorphAt.comp (hf := (hτ c v).1) (hg := hw.1),
      hw.2.comp (hτ c v).2 (hw.1.mdifferentiableAt (by simp))
        ((hτ c v).1.mdifferentiableAt (by simp))⟩
  obtain ⟨g, hg, hgij⟩ := exists_diffeomorph_eqOn_balls (by norm_num) o
    (i := fun c => e c ∘ τ c) (j := fun c => k ∘ b c ∘ τ c)
    (fun c v => IsLocalDiffeomorphAt.comp (hf := (hτ c v).1)
      (hg := (he c _ ((hU c).2.2 (hmem c v).1)).1))
    (fun c v w h => hτinj c (heinj c ((hU c).2.2 (hmem c v).1) ((hU c).2.2 (hmem c w).1) h))
    (fun c => Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      (he c _ ((hU c).2.2 (hmem c v).1)).2.comp (hτ c v).2
        ((he c _ ((hU c).2.2 (hmem c v).1)).1.mdifferentiableAt (by simp))
        ((hτ c v).1.mdifferentiableAt (by simp)))
    (fun c d hne => (hUd c d hne).mono
      (range_subset_iff.2 fun v => mem_image_of_mem (e c) (hmem c v).1)
      (range_subset_iff.2 fun v => mem_image_of_mem (e d) (hmem d v).1))
    (fun c v => IsLocalDiffeomorphAt.comp (hf := (hbτ c v).1) (hg := hk _))
    (fun c v w h => hτinj c (hbinj c ((hV c).2.2 (hmem c v).2) ((hV c).2.2 (hmem c w).2)
      (hkinj h)))
    (fun c => Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hko _).comp (hbτ c v).2
        ((hk _).mdifferentiableAt (by simp)) ((hbτ c v).1.mdifferentiableAt (by simp)))
    (fun c d hne => disjoint_left.2 fun y ⟨v, hv⟩ ⟨w, hw⟩ =>
      (hVd c d hne).ne_of_mem (mem_image_of_mem (b c) (hmem c v).2)
        (mem_image_of_mem (b d) (hmem d w).2)
        (hkinj (hv.trans hw.symm)))
  refine ⟨g.symm ∘ k,
    fun v => IsLocalDiffeomorphAt.comp (hf := hk v) (hg := g.symm.isLocalDiffeomorph _),
    g.symm.injective.comp hkinj,
    (hg.of_inverse g.apply_symm_apply (g.contMDiff.mdifferentiable (by simp))
      (g.symm.contMDiff.mdifferentiable (by simp))).comp hko
      (g.symm.contMDiff.mdifferentiable (by simp)) (hk.contMDiff.mdifferentiable (by simp)),
    fun c => ?_⟩
  -- the image of the open unit ball is a neighbourhood of the box
  have hopen : IsOpen (τ c '' ball 0 1) :=
    IsLocalDiffeomorph.isLocalHomeomorph (fun v => (hτ c v).1) |>.isOpenMap _ isOpen_ball
  refine eventually_of_mem (hopen.mem_nhdsSet.2 fun x hx => ?_) ?_
  · obtain ⟨v, hv, hvx⟩ := hρK c x hx
    refine ⟨(2⁻¹ : ℝ) • v, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hv
      rw [mem_ball_zero_iff, norm_smul]
      norm_num
      linarith
    · show ρ c ((2 : ℝ) • (2⁻¹ : ℝ) • v) = x
      rw [smul_inv_smul₀ two_ne_zero]
      simpa using hvx
  · rintro _ ⟨v, hv, rfl⟩
    show g.symm (k (b c (τ c v))) = e c (τ c v)
    rw [← g.symm_apply_apply (e c (τ c v))]
    exact congrArg g.symm (hgij c v (ball_subset_closedBall hv)).symm

end FurtherProofs.SurgeryHQFT

end
