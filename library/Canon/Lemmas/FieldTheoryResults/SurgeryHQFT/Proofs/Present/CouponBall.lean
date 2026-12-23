/-
Finitely many boxes of a three-manifold placed at given places of one ball.
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.DiscTheoremFinite
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Placement

/-!
# Boxes in one ball

Finitely many disjoint thickened boxes in a connected oriented 3-manifold, such as the coupons of
a ribbon graph, lie in one ball at prescribed disjoint places, with the prescribed maps near each
of them: by the disc theorem for finitely many balls.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_boxesBall`: the ball.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- Finitely many disjoint compact sets have disjoint open neighbourhoods. -/
theorem exists_pairwise_disjoint_nhds {Y ι : Type*} [TopologicalSpace Y] [T2Space Y] [Finite ι]
    {K : ι → Set Y} (hK : ∀ c, IsCompact (K c)) (hd : Pairwise (Disjoint on K)) :
    ∃ O : ι → Set Y, (∀ c, IsOpen (O c)) ∧ (∀ c, K c ⊆ O c) ∧ Pairwise (Disjoint on O) := by
  classical
  have hsep : ∀ p : ι × ι, ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ K p.1 ⊆ U ∧ K p.2 ⊆ V ∧
      (p.1 ≠ p.2 → Disjoint U V) := fun p => by
    by_cases h : p.1 = p.2
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun hne => absurd h hne⟩
    · obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK p.1) (hK p.2) (hd h)
      exact ⟨U, V, hU, hV, hKU, hKV, fun _ => hUV⟩
  choose U V hU hV hKU hKV hUV using hsep
  refine ⟨fun c => ⋂ d, U (c, d) ∩ V (d, c),
    fun c => isOpen_iInter_of_finite fun d => (hU _).inter (hV _),
    fun c => subset_iInter fun d => subset_inter (hKU (c, d)) (hKV (d, c)), fun c d hne => ?_⟩
  exact (hUV (c, d) hne).mono ((iInter_subset _ d).trans inter_subset_left)
    ((iInter_subset _ c).trans inter_subset_right)

/-- A closed box is compact. -/
theorem isCompact_boxSet (lo hi : Fin 3 → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo k) (hi k)} :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isClosedEmbedding.isCompact_preimage
    (isCompact_univ_pi fun k : Fin 3 => isCompact_Icc (a := lo k) (b := hi k))).of_isClosed_subset
    (by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k =>
        isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
    fun x hx k _ => hx k

/-- A slightly wider box stays inside an open set about a box. -/
theorem exists_wider_boxSet {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) {lo hi : Fin 3 → ℝ}
    (hlt : ∀ k, lo k < hi k)
    (hbox : {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo k) (hi k)} ⊆ U) :
    ∃ δ > 0, {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo k - δ) (hi k + δ)} ⊆ U := by
  set e := EuclideanSpace.equiv (Fin 3) ℝ
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_univ_pi fun k : Fin 3 =>
      isCompact_Icc (a := lo k) (b := hi k)).exists_cthickening_subset_open
    (hU.preimage e.symm.continuous) fun y hy => hbox fun k => by
      simpa [e] using hy k (mem_univ k)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hy := hsub (mem_cthickening_of_dist_le (e x) (fun k => max (lo k) (min (x k) (hi k))) δ _
    (fun k _ => ⟨le_max_left _ _, max_le (hlt k).le (min_le_right _ _)⟩)
    ((dist_pi_le_iff hδ.le).2 fun k => by
      obtain ⟨h₁, h₂⟩ := hx k
      rw [show e x k = x k from rfl, Real.dist_eq, abs_le]
      rcases le_total (x k) (hi k) with h | h
      · rw [min_eq_left h]
        rcases le_total (lo k) (x k) with h' | h'
        · rw [max_eq_right h']
          constructor <;> linarith
        · rw [max_eq_left h']
          constructor <;> linarith
      · rw [min_eq_right h, max_eq_right (hlt k).le]
        constructor <;> linarith))
  simpa [e] using hy

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [PreconnectedSpace N] {o : Manifold.Orientation (𝓡 3) N}

/-- **Boxes in one ball.**  Finitely many boxes with oriented embeddings of neighbourhoods with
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
  set K := fun c => {x : EuclideanSpace ℝ (Fin 3) | ∀ k, x k ∈ Icc (lo c k) (hi c k)}
  have hec : ∀ c, ContinuousOn (e c) (W c) :=
    fun c x hx => (he c x hx).1.contMDiffAt.continuousAt.continuousWithinAt
  have hbc : ∀ c, ContinuousOn (b c) (W c) :=
    fun c x hx => (hb c x hx).1.contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨O, hO, hKO, hOd⟩ := exists_pairwise_disjoint_nhds
    (fun c => (isCompact_boxSet _ _).image_of_continuousOn ((hec c).mono (hbox c))) hed
  obtain ⟨O', hO', hKO', hOd'⟩ := exists_pairwise_disjoint_nhds
    (fun c => (isCompact_boxSet _ _).image_of_continuousOn ((hbc c).mono (hbox c))) hbd
  -- the parts of the neighbourhoods with disjoint images
  set U := fun c => (W c ∩ e c ⁻¹' O c) ∩ (W c ∩ b c ⁻¹' O' c)
  have hU : ∀ c, IsOpen (U c) := fun c =>
    ((hec c).isOpen_inter_preimage (hW c) (hO c)).inter
      ((hbc c).isOpen_inter_preimage (hW c) (hO' c))
  have hKU : ∀ c, K c ⊆ U c := fun c x hx =>
    ⟨⟨hbox c hx, hKO c (mem_image_of_mem _ hx)⟩, hbox c hx, hKO' c (mem_image_of_mem _ hx)⟩
  choose δ hδ hδU using fun c => exists_wider_boxSet (hU c) (hlt c) (hKU c)
  choose ρ hρ hρinj hρo hρU hρcov using fun c =>
    Orbifold.exists_boxBall (N := EuclideanSpace ℝ (Fin 3))
      (o := Manifold.Orientation.euclidean 3) (hU c)
      (fun k => by linarith [hlt c k, hδ c] : ∀ k, lo c k - δ c < hi c k + δ c) (hδU c)
      (injOn_id _) fun x _ =>
        ⟨(Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph x,
          Manifold.Orientation.preservesAt_id _ x⟩
  have hρmem : ∀ c v, ρ c v ∈ U c := fun c v => by simpa using hρU c v
  have hiball : ∀ c v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e c ∘ ρ c) v ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o (e c ∘ ρ c) v := fun c v =>
    ⟨IsLocalDiffeomorphAt.comp (hf := hρ c v) (hg := (he c _ (hρmem c v).1.1).1),
      (he c _ (hρmem c v).1.1).2.comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (hρo c) v)
        ((he c _ (hρmem c v).1.1).1.mdifferentiableAt (by simp))
        ((hρ c v).mdifferentiableAt (by simp))⟩
  have hjball : ∀ c v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (k ∘ b c ∘ ρ c) v ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o (k ∘ b c ∘ ρ c) v := fun c v =>
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b c ∘ ρ c) v :=
      IsLocalDiffeomorphAt.comp (hf := hρ c v) (hg := (hb c _ (hρmem c v).2.1).1)
    ⟨IsLocalDiffeomorphAt.comp (hf := hl) (hg := hk _),
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hko _).comp
        ((hb c _ (hρmem c v).2.1).2.comp
          (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (hρo c) v)
          ((hb c _ (hρmem c v).2.1).1.mdifferentiableAt (by simp))
          ((hρ c v).mdifferentiableAt (by simp)))
        ((hk _).mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))⟩
  obtain ⟨g, hg, hgij⟩ := exists_diffeomorph_eqOn_balls (by norm_num) o
    (i := fun c => e c ∘ ρ c) (j := fun c => k ∘ b c ∘ ρ c) (fun c v => (hiball c v).1)
    (fun c v w h => hρinj c (heinj c (hρmem c v).1.1 (hρmem c w).1.1 h))
    (fun c => Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v => (hiball c v).2)
    (fun c d hne => disjoint_left.2 fun y ⟨v, hv⟩ ⟨w, hw⟩ =>
      disjoint_left.1 (hOd hne) (hρmem c v).1.2
        ((show e c (ρ c v) = e d (ρ d w) from hv.trans hw.symm) ▸ (hρmem d w).1.2))
    (fun c v => (hjball c v).1)
    (fun c v w h => hρinj c (hbinj c (hρmem c v).2.1 (hρmem c w).2.1 (hkinj h)))
    (fun c => Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v => (hjball c v).2)
    (fun c d hne => disjoint_left.2 fun y ⟨v, hv⟩ ⟨w, hw⟩ =>
      disjoint_left.1 (hOd' hne) (hρmem c v).2.2
        ((hkinj (hv.trans hw.symm) : b c (ρ c v) = b d (ρ d w)) ▸ (hρmem d w).2.2))
  have hgsymm : o.Preserves o g.symm :=
    hg.of_inverse g.apply_symm_apply (g.contMDiff.mdifferentiable (by simp))
      (g.symm.contMDiff.mdifferentiable (by simp))
  refine ⟨g.symm ∘ k,
    fun v => IsLocalDiffeomorphAt.comp (hf := hk v) (hg := g.symm.isLocalDiffeomorph _),
    g.symm.injective.comp hkinj,
    hgsymm.comp hko (g.symm.contMDiff.mdifferentiable (by simp))
      (hk.contMDiff.mdifferentiable (by simp)), fun c => ?_⟩
  -- near the box: the wider box
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) |
      ∀ k, x k ∈ Ioo (lo c k - δ c) (hi c k + δ c)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  refine eventually_of_mem (hopen.mem_nhdsSet.2 fun x hx k => ?_) fun x hx => ?_
  · exact ⟨by linarith [(hx k).1, hδ c], by linarith [(hx k).2, hδ c]⟩
  · obtain ⟨v, hv, hvx⟩ := hρcov c x fun k => Ioo_subset_Icc_self (hx k)
    have hvx' : ρ c v = x := by simpa using hvx
    show g.symm (k (b c x)) = e c x
    rw [← hvx', ← g.symm_apply_apply (e c (ρ c v))]
    exact congrArg g.symm (hgij c v hv).symm

end FieldTheoryResults.SurgeryHQFT

end
