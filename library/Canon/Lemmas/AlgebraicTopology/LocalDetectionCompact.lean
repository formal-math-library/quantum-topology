/-
Hatcher's Lemma 3.27, vanishing and uniqueness: detection of relative homology at the points
of a compact set.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.AlgebraicTopology.LocalDetectionConvex
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Detection at the points of a compact set

**Hatcher, Lemma 3.27: part (b), and the uniqueness in part (a).**  Let `A` be a compact subset
of a Hausdorff space each of whose points has an open neighbourhood homeomorphic to `ℝⁿ`.  The
homology relative to the complement of `A` vanishes above the degree `n`, and a class of degree
`n` is zero when its images in the local homology groups at the points of `A` are zero.  The
proof goes from compact convex subsets of `ℝⁿ` to their finite unions, to all compact subsets of
`ℝⁿ`, and then to `A` by excision and the Mayer–Vietoris step.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace AlgebraicTopology

section General

variable {X : Type u} [TopologicalSpace X]

/-- Detection holds for the empty set: every chain is carried by its complement, the whole
space. -/
theorem isLocallyDetected_empty (n : ℕ) : IsLocallyDetected n (∅ : Set X) := by
  refine ⟨fun i _ z _ => ?_, fun z _ _ => ?_⟩ <;>
  · rw [Set.compl_empty]
    exact HomologousRel.of_mem ((mem_singularChainsIn_iff z).2 fun _ _ _ => Set.mem_univ _)

end General

/-- Detection for a compact convex subset of a Euclidean space. -/
theorem isLocallyDetected_of_convex {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hc : Convex ℝ K) : IsLocallyDetected n K := by
  refine ⟨fun i hi z hz => homologousRel_compl_zero_of_convex_of_lt hK hc hi z hz,
    fun z hz h => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact (isLocallyDetected_empty n).2 z hz h
  · exact homologousRel_compl_zero_of_convex hK hc z hz hx (h x hx)

/-- Detection for a finite union of compact convex subsets of a Euclidean space. -/
theorem isLocallyDetected_biUnion_convex {n : ℕ}
    (s : Finset (Set (EuclideanSpace ℝ (Fin n))))
    (hs : ∀ K ∈ s, IsCompact K ∧ Convex ℝ K) :
    IsLocallyDetected n (⋃ K ∈ s, K) := by
  classical
  suffices H : ∀ (m : ℕ) (s : Finset (Set (EuclideanSpace ℝ (Fin n)))), s.card ≤ m →
      (∀ K ∈ s, IsCompact K ∧ Convex ℝ K) → IsLocallyDetected n (⋃ K ∈ s, K) from
    H s.card s le_rfl hs
  intro m
  induction m with
  | zero =>
    intro s hm _
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hm)
    simpa using isLocallyDetected_empty (X := EuclideanSpace ℝ (Fin n)) n
  | succ m ih =>
    intro s hm hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨K, hK⟩
    · simpa using isLocallyDetected_empty (X := EuclideanSpace ℝ (Fin n)) n
    · have hcard : (s.erase K).card ≤ m := by
        rw [Finset.card_erase_of_mem hK]
        exact Nat.sub_le_iff_le_add.2 hm
      have hs' : ∀ L ∈ s.erase K, IsCompact L ∧ Convex ℝ L := fun L hL =>
        hs L (Finset.mem_of_mem_erase hL)
      have hU : (⋃ L ∈ s, L) = K ∪ ⋃ L ∈ s.erase K, L := by
        conv_lhs => rw [← Finset.insert_erase hK]
        rw [Finset.set_biUnion_insert]
      have hI : K ∩ ⋃ L ∈ s.erase K, L =
          ⋃ L ∈ (s.erase K).image (fun L => K ∩ L), L := by
        rw [Finset.set_biUnion_finset_image, Set.inter_iUnion₂]
      rw [hU]
      refine IsLocallyDetected.union (hs K hK).1.isClosed
        ((s.erase K).isCompact_biUnion fun L hL => (hs' L hL).1).isClosed
        (isLocallyDetected_of_convex (hs K hK).1 (hs K hK).2) (ih _ hcard hs') ?_
      rw [hI]
      refine ih _ (Finset.card_image_le.trans hcard) fun L hL => ?_
      obtain ⟨L', hL', rfl⟩ := Finset.mem_image.1 hL
      exact ⟨(hs K hK).1.inter_right (hs' L' hL').1.isClosed, (hs K hK).2.inter (hs' L' hL').2⟩

/-- A chain of a Euclidean space whose boundary misses the compact set `K` has its boundary
miss a finite union of closed balls, centred at points of `K`, that contains `K`. -/
theorem exists_finset_closedBall_of_boundary_mem {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {i : ℕ}
    (z : singularChain (EuclideanSpace ℝ (Fin n)) i)
    (hz : singularChainBoundary (EuclideanSpace ℝ (Fin n)) i z ∈
      singularChainsIn (EuclideanSpace ℝ (Fin n)) Kᶜ (i - 1)) :
    ∃ (t : Finset (EuclideanSpace ℝ (Fin n))) (δ : ℝ), 0 < δ ∧ (∀ x ∈ t, x ∈ K) ∧
      K ⊆ ⋃ x ∈ t, Metric.closedBall x δ ∧
      singularChainBoundary (EuclideanSpace ℝ (Fin n)) i z ∈
        singularChainsIn (EuclideanSpace ℝ (Fin n)) (⋃ x ∈ t, Metric.closedBall x δ)ᶜ
          (i - 1) := by
  set b := singularChainBoundary (EuclideanSpace ℝ (Fin n)) i z with hb
  -- the compact set covered by the simplices of the boundary
  set C : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ σ ∈ b.support, Set.range (SingularSimplex.toMap σ) with hC
  have hCc : IsCompact C :=
    b.support.isCompact_biUnion fun σ _ => isCompact_range (SingularSimplex.toMap σ).continuous
  have hmem := (mem_singularChainsIn_iff b).1 hz
  have hKC : Disjoint K C := by
    rw [Set.disjoint_left]
    intro x hx hxC
    simp only [hC, Set.mem_iUnion, Set.mem_range] at hxC
    obtain ⟨σ, hσ, p, rfl⟩ := hxC
    exact hmem σ hσ p hx
  obtain ⟨δ, hδ, hd⟩ := hKC.exists_cthickenings hK hCc.isClosed
  obtain ⟨t, htK, htf, hcov⟩ := hK.finite_cover_balls hδ
  refine ⟨htf.toFinset, δ, hδ, fun x hx => htK (htf.mem_toFinset.1 hx), ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hcov hy)
    exact Set.mem_iUnion₂.2 ⟨x, htf.mem_toFinset.2 hx, Metric.ball_subset_closedBall hyx⟩
  · refine (mem_singularChainsIn_iff b).2 fun σ hσ p hp => ?_
    obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.1 hp
    have h1 : SingularSimplex.toMap σ p ∈ Metric.cthickening δ K :=
      Metric.closedBall_subset_cthickening (htK (htf.mem_toFinset.1 hx)) δ hpx
    have h2 : SingularSimplex.toMap σ p ∈ Metric.cthickening δ C :=
      Metric.self_subset_cthickening C (Set.mem_iUnion₂.2 ⟨σ, hσ, Set.mem_range_self p⟩)
    exact Set.disjoint_left.1 hd h1 h2

/-- Detection for every compact subset of a Euclidean space. -/
theorem isLocallyDetected_of_isCompact_euclidean {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) : IsLocallyDetected n K := by
  classical
  -- detection for the finite unions of closed balls
  have hballs : ∀ (t : Finset (EuclideanSpace ℝ (Fin n))) (δ : ℝ),
      IsLocallyDetected n (⋃ x ∈ t, Metric.closedBall x δ) := fun t δ => by
    have h := isLocallyDetected_biUnion_convex (t.image fun x => Metric.closedBall x δ)
      fun B hB => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hB
        exact ⟨isCompact_closedBall x δ, convex_closedBall x δ⟩
    rwa [Finset.set_biUnion_finset_image] at h
  refine ⟨fun i hi z hz => ?_, fun z hz h => ?_⟩
  · obtain ⟨t, δ, -, -, hKt, hzt⟩ := exists_finset_closedBall_of_boundary_mem hK z hz
    exact ((hballs t δ).1 i hi z hzt).mono (Set.compl_subset_compl.2 hKt)
  · obtain ⟨t, δ, hδ, htK, hKt, hzt⟩ := exists_finset_closedBall_of_boundary_mem hK z hz
    refine ((hballs t δ).2 z hzt fun y hy => ?_).mono (Set.compl_subset_compl.2 hKt)
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 hy
    have hsub : Metric.closedBall x δ ⊆ ⋃ x ∈ t, Metric.closedBall x δ :=
      Set.subset_biUnion_of_mem (u := fun x => Metric.closedBall x δ) hx
    have hzB := singularChainsIn_mono (Set.compl_subset_compl.2 hsub) (n - 1) hzt
    have hB := homologousRel_compl_zero_of_convex (isCompact_closedBall x δ)
      (convex_closedBall x δ) z hzB (Metric.mem_closedBall_self hδ.le) (h x (htK x hx))
    exact hB.mono (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hyx))

/-- Detection for the part of a closed set that lies in the image of a compact subset of a
Euclidean space under an open embedding. -/
theorem isLocallyDetected_inter_image {X : Type} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → X}
    (hf : Topology.IsOpenEmbedding f) {F : Set X} (hF : IsClosed F)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    IsLocallyDetected n (F ∩ f '' K) := by
  rw [← Set.image_preimage_inter]
  exact IsLocallyDetected.of_isOpenEmbedding hf
    (hK.inter_left (hF.preimage hf.continuous))
    (isLocallyDetected_of_isCompact_euclidean (hK.inter_left (hF.preimage hf.continuous)))

/-- **Hatcher, Lemma 3.27 (b) and the uniqueness in (a).**  In a Hausdorff space, detection
holds for every compact set each of whose points has an open neighbourhood homeomorphic to
`ℝⁿ`. -/
theorem isLocallyDetected_of_isCompact {X : Type} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {A : Set X} (hA : IsCompact A)
    (hE : ∀ x ∈ A, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))) : IsLocallyDetected n A := by
  classical
  choose U hUo hxU hφ using hE
  -- the charts around the points of `A`, as open embeddings of the Euclidean space
  let φ : ∀ a : A, U a a.2 ≃ₜ EuclideanSpace ℝ (Fin n) := fun a => (hφ a a.2).some
  let f : A → EuclideanSpace ℝ (Fin n) → X := fun a p => ((φ a).symm p : X)
  have hf : ∀ a, Topology.IsOpenEmbedding (f a) := fun a =>
    (hUo a a.2).isOpenEmbedding_subtypeVal.comp (φ a).symm.isOpenEmbedding
  let p : A → EuclideanSpace ℝ (Fin n) := fun a => φ a ⟨a, hxU a a.2⟩
  have hfp : ∀ a : A, f a (p a) = a := fun a => by
    change (((φ a).symm (φ a ⟨a, hxU a a.2⟩) : U a a.2) : X) = a
    rw [Homeomorph.symm_apply_apply]
  -- finitely many images of unit balls cover `A`
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun a : A => f a '' Metric.ball (p a) 1)
    (fun a => (hf a).isOpenMap _ Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, p ⟨x, hx⟩, Metric.mem_ball_self one_pos,
      hfp ⟨x, hx⟩⟩)
  -- the pieces of `A` in the images of the closed unit balls
  let B : A → Set X := fun a => A ∩ f a '' Metric.closedBall (p a) 1
  have hBc : ∀ a, IsClosed (B a) := fun a =>
    hA.isClosed.inter ((isCompact_closedBall (p a) 1).image (hf a).continuous).isClosed
  have hAB : A = ⋃ a ∈ t, B a := by
    refine Set.Subset.antisymm (fun x hx => ?_)
      (Set.iUnion₂_subset fun a _ => Set.inter_subset_left)
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (ht hx)
    exact Set.mem_iUnion₂.2 ⟨a, ha, hx, Set.image_mono Metric.ball_subset_closedBall hxa⟩
  rw [hAB]
  -- induction on the number of pieces, by the Mayer–Vietoris step
  clear ht hAB
  induction t using Finset.induction_on with
  | empty => simpa using isLocallyDetected_empty (X := X) n
  | insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    have hclosed : IsClosed (⋃ a ∈ t, B a) := isClosed_biUnion_finset fun a _ => hBc a
    refine IsLocallyDetected.union (hBc a) hclosed
      (isLocallyDetected_inter_image (hf a) hA.isClosed (isCompact_closedBall (p a) 1)) ih ?_
    have h : B a ∩ ⋃ a ∈ t, B a =
        (A ∩ ⋃ a ∈ t, B a) ∩ f a '' Metric.closedBall (p a) 1 := by
      change (A ∩ f a '' Metric.closedBall (p a) 1) ∩ ⋃ a ∈ t, B a = _
      rw [Set.inter_right_comm]
    rw [h]
    exact isLocallyDetected_inter_image (hf a) (hA.isClosed.inter hclosed)
      (isCompact_closedBall (p a) 1)

end AlgebraicTopology
