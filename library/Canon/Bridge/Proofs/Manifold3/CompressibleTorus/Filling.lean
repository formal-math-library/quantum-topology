/-
A domain bounded by compressible tori in an irreducible 3-manifold fills to the manifold or is
traded for a solid torus.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Region
import Canon.Manifold3.DehnFilling

/-!
# Domains bounded by compressible tori

Let `C` be a connected compact domain of a closed irreducible 3-manifold `M` whose frontier
consists of bicollared tori, and suppose that no bicollared torus of `M` is injective on
fundamental groups. Then either `M` is a Dehn filling of the outer side of one of the tori, so
that `C` may be traded for a solid torus, or `C` embeds again, homotopically to its inclusion, so that `M` is a Dehn filling of it: each torus
bounds a solid torus outside `C`, or a cube with a knotted hole in a cell, which is exchanged for
one.

## Main results

* `Manifold3.CompressibleTorus.exists_filling_of_tubes`
* `Manifold3.CompressibleTorus.exists_outer_side`
* `Manifold3.CompressibleTorus.exists_filling_tubes`: the embedding, with collars and tubes.
* `Manifold3.CompressibleTorus.exists_isDehnFillingVia`
-/

noncomputable section

open Set Metric Topology Function
open Canon (SolidTorus IsTube)

namespace Manifold3.CompressibleTorus

variable {M : Type} [TopologicalSpace M] {ι : Type*}

section

variable [T2Space M] {C : Set M} {e : ι → Canon.Torus × ℝ → M}

omit [T2Space M] in
/-- Closed sets on the outer sides of two boundary tori of a connected domain are disjoint. -/
theorem disjoint_of_sides [PreconnectedSpace M] (hC : IsClosed C) (hCc : IsPreconnected C)
    (he : ∀ i, IsOpenEmbedding (e i)) (hside : ∀ i p, e i p ∈ C ↔ p.2 ≤ 0)
    (hdis : Pairwise fun i k =>
      Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0)))
    {i k : ι} (hik : i ≠ k) {V W : Set M} (hV : IsClosed V) (hW : IsClosed W)
    (hVfr : frontier V ⊆ range fun x => e i (x, 0))
    (hWfr : frontier W ⊆ range fun x => e k (x, 0))
    (hVs : ∀ p, e i p ∈ V ↔ 0 ≤ p.2) (hWs : ∀ p, e k p ∈ W ↔ 0 ≤ p.2) : Disjoint V W := by
  have hVC := inter_subset_of_sides (he i) hC hCc hVfr (hside i) hVs
  have hWC := inter_subset_of_sides (he k) hC hCc hWfr (hside k) hWs
  have hclopen : IsClopen (V ∩ W) := isClopen_iff_frontier_eq_empty.2 <| subset_empty_iff.1 <| by
    refine (frontier_inter_subset V W).trans (union_subset ?_ ?_)
    · rintro y ⟨hy, hyW⟩
      rw [hW.closure_eq] at hyW
      obtain ⟨x, rfl⟩ := hVfr hy
      exact disjoint_left.1 (hdis hik) (mem_range_self x) (hWC ⟨(hside i _).2 le_rfl, hyW⟩)
    · rintro y ⟨hyV, hy⟩
      rw [hV.closure_eq] at hyV
      obtain ⟨x, rfl⟩ := hWfr hy
      exact disjoint_left.1 (hdis hik) (hVC ⟨(hside k _).2 le_rfl, hyV⟩) (mem_range_self x)
  rcases isClopen_iff.1 hclopen with h | h
  · exact disjoint_iff_inter_eq_empty.2 h
  · refine absurd ?_ (level_notMem_interior (he i).continuous (fun p hp => (hVs p).1 hp) (1, 1))
    exact interior_maximal (h.symm.subset.trans inter_subset_left) isOpen_univ (mem_univ _)

omit [T2Space M] in
/-- A set inside a closed ball of a cell is not everything. -/
theorem ne_univ_of_subset_cell {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOpenEmbedding φ)
    {A : Set M} {R : ℝ} (hA : A ⊆ φ '' closedBall 0 R) : A ≠ univ := fun h => by
  have hcl : closedBall (0 : EuclideanSpace ℝ (Fin 3)) R = univ := eq_univ_of_forall fun x => by
    obtain ⟨y, hy, hyx⟩ := hA (h ▸ mem_univ (φ x))
    rwa [← hφ.injective hyx]
  exact noncompact_univ _ (hcl ▸ isCompact_closedBall 0 R)

/-- A connected domain whose boundary tori all bound solid tori outside it is, with them, the
whole manifold. -/
theorem exists_filling_of_tubes [PreconnectedSpace M] [Finite ι] (hC : IsClosed C)
    (hCc : IsPreconnected C) (hne : C.Nonempty) (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2 ≤ 0)
    (hdis : Pairwise fun i k =>
      Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0)))
    (hfr : frontier C ⊆ ⋃ i, range fun x => e i (x, 0)) (σ : ι → SolidTorus → M)
    (hσ : ∀ i, IsTube (σ i))
    (hσb : ∀ i, σ i '' range SolidTorus.boundaryMap = range fun x => e i (x, 0))
    (hσs : ∀ i p, e i p ∈ range (σ i) ↔ 0 ≤ p.2) :
    (Pairwise fun i k => Disjoint (range (σ i)) (range (σ k))) ∧
      C ∪ ⋃ i, range (σ i) = univ ∧ ∀ i, C ∩ range (σ i) = range fun x => e i (x, 0) := by
  have hcl : ∀ i, IsClosed (range (σ i)) := fun i => (tube_region (hσ i)).2.1
  have hsfr : ∀ i, frontier (range (σ i)) ⊆ range fun x => e i (x, 0) := fun i =>
    (tube_region (hσ i)).2.2.1.trans (hσb i).subset
  refine ⟨fun i k hik => disjoint_of_sides hC hCc he hside hdis hik (hcl i) (hcl k) (hsfr i)
    (hsfr k) (hσs i) (hσs k), ?_, fun i => Subset.antisymm
      (inter_subset_of_sides (he i) hC hCc (hsfr i) (hside i) (hσs i))
      (range_subset_iff.2 fun x => ⟨(hside i _).2 le_rfl, (hσs i _).2 le_rfl⟩)⟩
  set W := C ∪ ⋃ i, range (σ i)
  have hlevW : ∀ i x, e i (x, 0) ∈ interior W := fun i x =>
    interior_maximal (s := W) (t := range (e i)) (range_subset_iff.2 fun p =>
      (le_total p.2 0).elim (fun h => Or.inl ((hside i p).2 h))
        fun h => Or.inr (mem_iUnion.2 ⟨i, (hσs i p).2 h⟩))
      (he i).isOpen_range (mem_range_self _)
  have hWo : W ⊆ interior W := by
    rintro y (hy | hy)
    · rcases em (y ∈ interior C) with h | h
      · exact interior_mono subset_union_left h
      · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 (hfr ⟨subset_closure hy, h⟩)
        exact hlevW i x
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      rcases em (y ∈ interior (range (σ i))) with h | h
      · exact interior_mono (subset_union_of_subset_right (subset_iUnion (range ∘ σ) i) _) h
      · obtain ⟨x, rfl⟩ := hsfr i ⟨subset_closure hi, h⟩
        exact hlevW i x
  exact IsClopen.eq_univ ⟨hC.union (isClosed_iUnion_of_finite hcl),
    subset_interior_iff_isOpen.1 hWo⟩ (hne.mono subset_union_left)

end

variable [T2Space M] [CompactSpace M] [PreconnectedSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

omit [SecondCountableTopology M] in
/-- One step: a boundary torus with a region outside the domain is replaced by one which bounds a
solid torus, the others keeping theirs. -/
theorem exists_step {C : Set M} {e : ι → Canon.Torus × ℝ → M} (hC : IsClosed C)
    (hCc : IsPreconnected C) (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2 ≤ 0)
    (hdis : Pairwise fun i k =>
      Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0)))
    (hfr : frontier C ⊆ ⋃ i, range fun x => e i (x, 0)) {i : ι} {D : Set ι}
    (htubes : ∀ k ∉ D, k ≠ i → ∃ σ : SolidTorus → M, IsTube σ ∧
      σ '' range SolidTorus.boundaryMap = range (fun x => e k (x, 0)) ∧
      ∀ p, e k p ∈ range σ ↔ 0 ≤ p.2)
    {U : Set M} (hUfr : frontier U ⊆ range fun x => e i (x, 0))
    (hUlev : ∀ x, e i (x, 0) ∉ U) (hUs : ∀ p, e i p ∈ closure U ↔ 0 ≤ p.2)
    (j : C(↥Uᶜ, M)) (hj : Injective j)
    (hjh : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Uᶜ, M)).Homotopic j)
    {σ : SolidTorus → M} (hσ : IsTube σ)
    (hint : range j ∩ range σ = j '' (Subtype.val ⁻¹' range fun x => e i (x, 0)))
    (hσb : σ '' range SolidTorus.boundaryMap =
      j '' (Subtype.val ⁻¹' range fun x => e i (x, 0))) :
    ∃ (J : C(C, M)) (e' : ι → Canon.Torus × ℝ → M), IsEmbedding J ∧
      (⟨Subtype.val, continuous_subtype_val⟩ : C(C, M)).Homotopic J ∧
      (∀ (y : C) (h : (y : M) ∈ Uᶜ), J y = j ⟨y, h⟩) ∧ (∀ k, IsOpenEmbedding (e' k)) ∧
      (∀ k x h, e' k (x, 0) = J ⟨e k (x, 0), h⟩) ∧
      (∀ k p, e' k p ∈ range J ↔ p.2 ≤ 0) ∧
      (frontier (range J) ⊆ ⋃ k, range fun x => e' k (x, 0)) ∧
      ∀ k ∉ D, ∃ σ' : SolidTorus → M, IsTube σ' ∧
        σ' '' range SolidTorus.boundaryMap = range (fun x => e' k (x, 0)) ∧
        ∀ p, e' k p ∈ range σ' ↔ 0 ≤ p.2 := by
  classical
  let V := closure U
  have hVfr : frontier V ⊆ range fun x => e i (x, 0) := frontier_closure_subset.trans hUfr
  have hCV := inter_subset_of_sides (he i) hC hCc hVfr (hside i) hUs
  have hCU : C ⊆ Uᶜ := fun y hy hyU => by
    obtain ⟨x, rfl⟩ := hCV ⟨hy, subset_closure hyU⟩
    exact hUlev x hyU
  have hVU : Vᶜ ⊆ Uᶜ := compl_subset_compl.2 subset_closure
  let jj : M → M := fun y => if h : y ∈ Uᶜ then j ⟨y, h⟩ else y
  have hjj : ∀ y (h : y ∈ Uᶜ), jj y = j ⟨y, h⟩ := fun y h => dif_pos h
  have hjc : ContinuousOn jj Uᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact j.continuous.congr fun y => (hjj y y.2).symm
  have hji : InjOn jj Uᶜ := fun y hy y' hy' h => by
    rw [hjj y hy, hjj y' hy'] at h
    exact congrArg Subtype.val (hj h)
  let incC : C(C, ↥Uᶜ) := ⟨inclusion hCU, continuous_inclusion hCU⟩
  let J : C(C, M) := j.comp incC
  have hJ : ∀ y : C, J y = jj y := fun y => (hjj _ (hCU y.2)).symm
  have hJi : Injective J := hj.comp (inclusion_injective hCU)
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  have hJe : IsEmbedding J := (J.continuous.isClosedEmbedding hJi).isEmbedding
  have hrJ : ∀ y ∈ Uᶜ, jj y ∈ range J ↔ y ∈ C := fun y hy => by
    refine ⟨?_, fun hyC => ⟨⟨y, hyC⟩, hJ _⟩⟩
    rintro ⟨c, hc⟩
    rw [hJ] at hc
    exact hji (hCU c.2) hy hc ▸ c.2
  have hlevC : ∀ k x, e k (x, 0) ∈ C := fun k x => (hside k _).2 le_rfl
  have hlevV : ∀ k, k ≠ i → ∀ x, e k (x, 0) ∈ Vᶜ := fun k hk x hx =>
    disjoint_left.1 (hdis hk) (mem_range_self x) (hCV ⟨hlevC k x, hx⟩)
  suffices h : ∀ k, ∃ e'' : Canon.Torus × ℝ → M, IsOpenEmbedding e'' ∧
      (∀ x, e'' (x, 0) = jj (e k (x, 0))) ∧ (∀ p, e'' p ∈ range J ↔ p.2 ≤ 0) ∧
      (k ∉ D → ∃ σ' : SolidTorus → M, IsTube σ' ∧
        σ' '' range SolidTorus.boundaryMap = range (fun x => e'' (x, 0)) ∧
        ∀ p, e'' p ∈ range σ' ↔ 0 ≤ p.2) by
    choose e' he' he'0 he's he't using h
    refine ⟨J, e', hJe, hjh.comp (.refl incC), fun _ _ => rfl, he', fun k x h => (he'0 k x).trans (hJ ⟨_, h⟩).symm,
      he's, ?_, he't⟩
    intro y hy
    obtain ⟨c, rfl⟩ := (isCompact_range J.continuous).isClosed.frontier_subset hy
    by_contra hn
    simp only [mem_iUnion, not_exists] at hn
    have hc : ∀ k, (c : M) ∉ range fun x => e k (x, 0) := fun k ⟨x, hx⟩ =>
      hn k ⟨x, (he'0 k x).trans (by rw [show e k (x, 0) = c from hx]; exact (hJ c).symm)⟩
    have hcO : (c : M) ∈ interior C ∩ Vᶜ := ⟨by_contra fun hi => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hfr ⟨subset_closure c.2, hi⟩)
      exact hc k hk, fun hV => hc i (hCV ⟨c.2, hV⟩)⟩
    have hO : IsOpen (jj '' (interior C ∩ Vᶜ)) :=
      isOpen_image (isOpen_interior.inter isClosed_closure.isOpen_compl)
        (hjc.mono (inter_subset_right.trans hVU)) (hji.mono (inter_subset_right.trans hVU))
    refine hy.2 (interior_maximal ?_ hO ⟨c, hcO, (hJ c).symm⟩)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, interior_subset hz.1⟩, hJ _⟩
  intro k
  rcases eq_or_ne k i with rfl | hk
  · -- the new solid torus
    obtain ⟨f, hf, hfσ⟩ := id hσ
    have ha : IsEmbedding fun x : Canon.Torus => J ⟨e k (x, 0), hlevC k x⟩ :=
      hJe.comp (((he k).isEmbedding.comp (isEmbedding_prodMkLeft 0)).codRestrict C _)
    have hb : IsEmbedding (σ ∘ SolidTorus.boundaryMap) := hσ.isEmbedding.comp
      (SolidTorus.continuous_boundaryMap.isClosedEmbedding
        SolidTorus.boundaryMap_injective).isEmbedding
    have hab : range (fun x : Canon.Torus => J ⟨e k (x, 0), hlevC k x⟩) =
        range (σ ∘ SolidTorus.boundaryMap) := by
      rw [range_comp σ, hσb]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨⟨_, hCU (hlevC k x)⟩, mem_range_self x, rfl⟩
      · rintro ⟨⟨_, h⟩, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
    let β : Canon.Torus ≃ₜ Canon.Torus :=
      (ha.toHomeomorph.trans (Homeomorph.setCongr hab)).trans hb.toHomeomorph.symm
    have hβ : ∀ x, σ (SolidTorus.boundaryMap (β x)) = jj (e k (x, 0)) := fun x =>
      (congrArg Subtype.val (hb.toHomeomorph.apply_symm_apply
        (Homeomorph.setCongr hab (ha.toHomeomorph x)))).trans (hJ _)
    let g : Canon.Torus × ℝ → M := fun p => if p.2 ≤ 0 then jj (e k p)
      else f ((β p.1).1, (1 + p.2)⁻¹ • ((β p.1).2 : ℂ))
    have hfar : ∀ p : Canon.Torus × ℝ, 0 < p.2 →
        ∃ q, ‖(q.2 : ℂ)‖ < 1 ∧ g p = σ q ∧ g p ∉ range J := by
      intro p hp
      have hs : (1 + p.2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hn : ‖(1 + p.2)⁻¹ • ((β p.1).2 : ℂ)‖ < 1 := by
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by positivity)]
        exact hs
      let q : SolidTorus :=
        ((β p.1).1, ⟨(1 + p.2)⁻¹ • ((β p.1).2 : ℂ), mem_closedBall_zero_iff.2 hn.le⟩)
      have hgp : g p = σ q := (if_neg hp.not_ge).trans (hfσ q).symm
      refine ⟨q, hn, hgp, fun hr => ?_⟩
      obtain ⟨c, hc⟩ := hr
      have h2 : g p ∈ range j ∩ range σ := ⟨⟨incC c, hc⟩, q, hgp.symm⟩
      rw [hint, ← hσb] at h2
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := h2
      have hq : q ∈ SolidTorus.openPart := hn
      rw [← hσ.isEmbedding.injective (ht.trans hgp)] at hq
      exact SolidTorus.boundaryMap_notMem_openPart t hq
    have hnear : ∀ p : Canon.Torus × ℝ, p.2 ≤ 0 → g p = jj (e k p) ∧ e k p ∈ C := fun p hp =>
      ⟨if_pos hp, (hside k p).2 hp⟩
    have hgc : Continuous g := by
      refine continuous_if_le continuous_snd continuous_const ?_ ?_ fun p hp => ?_
      · exact hjc.comp (he k).continuous.continuousOn fun p hp => hCU ((hside k p).2 hp)
      · refine hf.continuous.comp_continuousOn (ContinuousOn.prodMk (by fun_prop) ?_)
        refine ContinuousOn.smul (f := fun p : Canon.Torus × ℝ => (1 + p.2)⁻¹)
          (g := fun p : Canon.Torus × ℝ => ((β p.1).2 : ℂ))
          (ContinuousOn.inv₀ (by fun_prop) fun p (hp : 0 ≤ p.2) => ?_) (by fun_prop)
        linarith
      · obtain ⟨x, t⟩ := p
        obtain rfl : t = 0 := hp
        rw [← hβ, hfσ]
        simp [SolidTorus.boundaryMap]
    have hgi : Injective g := by
      intro p q h
      rcases le_or_gt p.2 0 with hp | hp <;> rcases le_or_gt q.2 0 with hq | hq
      · rw [(hnear p hp).1, (hnear q hq).1] at h
        exact (he k).injective (hji (hCU (hnear p hp).2) (hCU (hnear q hq).2) h)
      · obtain ⟨z, -, -, hz⟩ := hfar q hq
        rw [← h, (hnear p hp).1] at hz
        exact absurd ((hrJ _ (hCU (hnear p hp).2)).2 (hnear p hp).2) hz
      · obtain ⟨z, -, -, hz⟩ := hfar p hp
        rw [h, (hnear q hq).1] at hz
        exact absurd ((hrJ _ (hCU (hnear q hq).2)).2 (hnear q hq).2) hz
      · simp only [g, if_neg hp.not_ge, if_neg hq.not_ge] at h
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hf.injective h)
        have h3 := congrArg (fun z : ℂ => ‖z‖) h2
        simp only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < 1 + p.2)),
          abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < 1 + q.2)), inv_inj, add_right_inj] at h3
        rw [h3] at h2
        exact Prod.ext (β.injective (Prod.ext h1 (Subtype.ext
          (smul_right_injective ℂ (inv_ne_zero (by linarith : (1 : ℝ) + q.2 ≠ 0)) h2)))) h3
    have hg0 : ∀ x, g (x, 0) = jj (e k (x, 0)) := fun x => (hnear _ le_rfl).1
    refine ⟨g, isOpenEmbedding_collar hgc hgi, hg0, fun p => ⟨fun h => le_of_not_gt fun hp => ?_,
      fun hp => ?_⟩, fun _ => ⟨σ, hσ, ?_, fun p => ⟨fun h => le_of_not_gt fun hp => ?_,
        fun hp => ?_⟩⟩⟩
    · obtain ⟨z, -, -, hz⟩ := hfar p hp
      exact hz h
    · rw [(hnear p hp).1, hrJ _ (hCU (hnear p hp).2)]
      exact (hnear p hp).2
    · rw [hσb]
      ext y
      constructor
      · rintro ⟨⟨_, h⟩, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, (hg0 x).trans (hjj _ h)⟩
      · rintro ⟨x, rfl⟩
        exact ⟨⟨_, hCU (hlevC k x)⟩, mem_range_self x, ((hg0 x).trans (hjj _ _)).symm⟩
    · rw [(hnear p hp.le).1] at h
      have h2 : jj (e k p) ∈ range j ∩ range σ :=
        ⟨⟨_, (hjj _ (hCU (hnear p hp.le).2)).symm⟩, h⟩
      rw [hint] at h2
      obtain ⟨⟨_, hm⟩, ⟨x, rfl⟩, hxe⟩ := h2
      rw [← hjj _ hm] at hxe
      have := congrArg Prod.snd ((he k).injective (hji hm (hCU (hnear p hp.le).2) hxe))
      exact hp.ne this.symm
    · rcases hp.eq_or_lt with h0 | h0
      · obtain ⟨x, t⟩ := p
        simp only at h0
        subst h0
        exact ⟨_, (hβ x).trans (hg0 x).symm⟩
      · obtain ⟨z, -, hz, -⟩ := hfar p h0
        exact ⟨z, hz.symm⟩
  · -- the other tori move with the map
    obtain ⟨h, hh, h0, hle, hge, hhV⟩ := exists_shrink (he k) isClosed_closure.isOpen_compl
      (hlevV k hk)
    refine ⟨fun p => jj (e k (p.1, h p.2)), isOpenEmbedding_collar
      (hjc.comp_continuous hh.continuous fun p => hVU (hhV p))
      (fun p q hpq => hh.injective (hji (hVU (hhV p)) (hVU (hhV q)) hpq)),
      fun x => by simp only [h0], fun p => by rw [hrJ _ (hVU (hhV p)), hside, hle], fun hkD => ?_⟩
    obtain ⟨τ, hτ, hτb, hτs⟩ := htubes k hkD hk
    have hτV : range τ ⊆ Vᶜ := (disjoint_of_sides hC hCc he hside hdis hk
      (tube_region hτ).2.1 isClosed_closure ((tube_region hτ).2.2.1.trans hτb.subset) hVfr hτs
      hUs).subset_compl_right
    obtain ⟨f, hf, hfV, hfτ⟩ := hτ.exists_extension_subset isClosed_closure.isOpen_compl hτV
    refine ⟨jj ∘ τ, ⟨jj ∘ f, NormalSurfaces.CompressedTorus.isOpenEmbedding_of_injective
      (hjc.comp_continuous hf.continuous fun q => hVU (hfV (mem_range_self q)))
      (fun q r hqr => hf.injective (hji (hVU (hfV (mem_range_self q)))
        (hVU (hfV (mem_range_self r))) hqr)), fun q => congrArg jj (hfτ q)⟩, ?_, fun p => ?_⟩
    · rw [image_comp, hτb, ← range_comp]
      simp only [h0]
      rfl
    · rw [← hge, ← hτs (p.1, h p.2), range_comp jj]
      refine ⟨?_, mem_image_of_mem jj⟩
      rintro ⟨y, hy, hye⟩
      rwa [← hji (hVU (hτV hy)) (hVU (hhV p)) hye]

omit [SecondCountableTopology M] in
/-- The outer side of another torus moves with the map that exchanges a region for a solid torus
to the outer side of the moved torus. -/
theorem exists_moved_side {C : Set M} {e : ι → Canon.Torus × ℝ → M} (hC : IsClosed C)
    (hCc : IsPreconnected C) (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2 ≤ 0)
    (hdis : Pairwise fun i k =>
      Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0)))
    {i k : ι} (hki : k ≠ i) {V : Set M} (hV : IsClosed V)
    (hVfr : frontier V ⊆ range fun x => e k (x, 0)) (hVs : ∀ p, e k p ∈ V ↔ 0 ≤ p.2)
    {U : Set M} (hUfr : frontier U ⊆ range fun x => e i (x, 0))
    (hUlev : ∀ x, e i (x, 0) ∉ U) (hUs : ∀ p, e i p ∈ closure U ↔ 0 ≤ p.2)
    (j : C(↥Uᶜ, M)) (hj : Injective j) {J : C(C, M)}
    (hJ : ∀ (y : C) (h : (y : M) ∈ Uᶜ), J y = j ⟨y, h⟩) {e' : Canon.Torus × ℝ → M}
    (he' : IsOpenEmbedding e') (he'0 : ∀ x, e' (x, 0) = J ⟨e k (x, 0), (hside k _).2 le_rfl⟩)
    (he's : ∀ p, e' p ∈ range J ↔ p.2 ≤ 0) {V' : Set M} (hV' : IsClosed V')
    (hV'fr : frontier V' ⊆ range fun x => e' (x, 0)) (hV's : ∀ p, e' p ∈ V' ↔ 0 ≤ p.2) :
    ∃ m : C(V, V'), Bijective m ∧
      m '' (Subtype.val ⁻¹' range fun x => e k (x, 0)) =
        Subtype.val ⁻¹' range fun x => e' (x, 0) := by
  classical
  have hUfr' : frontier (closure U) ⊆ range fun x => e i (x, 0) :=
    frontier_closure_subset.trans hUfr
  have hVU : V ⊆ (closure U)ᶜ := (disjoint_of_sides hC hCc he hside hdis hki hV isClosed_closure
    hVfr hUfr' hVs hUs).subset_compl_right
  have hVU' : V ⊆ Uᶜ := hVU.trans (compl_subset_compl.2 subset_closure)
  have hCU : C ⊆ Uᶜ := fun y hy hyU => by
    obtain ⟨x, rfl⟩ := inter_subset_of_sides (he i) hC hCc hUfr' (hside i) hUs
      ⟨hy, subset_closure hyU⟩
    exact hUlev x hyU
  let jj : M → M := fun y => if h : y ∈ Uᶜ then j ⟨y, h⟩ else y
  have hjj : ∀ y (h : y ∈ Uᶜ), jj y = j ⟨y, h⟩ := fun y h => dif_pos h
  have hjc : ContinuousOn jj Uᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact j.continuous.congr fun y => (hjj y y.2).symm
  have hji : InjOn jj Uᶜ := fun y hy y' hy' h => by
    rw [hjj y hy, hjj y' hy'] at h
    exact congrArg Subtype.val (hj h)
  have hJjj : ∀ y : C, J y = jj y := fun y => (hJ y (hCU y.2)).trans (hjj _ _).symm
  have hlev : ∀ x, e k (x, 0) ∈ C := fun x => (hside k _).2 le_rfl
  have hlevV : ∀ x, e k (x, 0) ∈ V := fun x => (hVs _).2 le_rfl
  have he'jj : ∀ x, e' (x, 0) = jj (e k (x, 0)) := fun x => (he'0 x).trans (hJjj _)
  have hCV := inter_subset_of_sides (he k) hC hCc hVfr (hside k) hVs
  let W := jj '' V
  have hW : IsClosed W :=
    (hV.isCompact.image_of_continuousOn (hjc.mono hVU')).isClosed
  have hO : IsOpen (jj '' (interior V)) := isOpen_image isOpen_interior
    (hjc.mono (interior_subset.trans hVU')) (hji.mono (interior_subset.trans hVU'))
  have hWfr : frontier W ⊆ range fun x => e' (x, 0) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := hW.frontier_subset hy
    rcases em (v ∈ interior V) with hi | hi
    · exact absurd (interior_maximal (image_mono interior_subset) hO (mem_image_of_mem jj hi)) hy.2
    · obtain ⟨x, rfl⟩ := hVfr ⟨subset_closure hv, hi⟩
      exact ⟨x, he'jj x⟩
  have hpt : (e k ((1, 1), -1) : M) ∈ C := (hside k _).2 (by norm_num)
  have hnot : J ⟨_, hpt⟩ ∉ W := by
    rw [hJjj]
    rintro ⟨v, hv, hve⟩
    rw [hji (hVU' hv) (hCU hpt) hve] at hv
    norm_num [hVs] at hv
  have hWne : (interior W).Nonempty := by
    refine ⟨jj (e k ((1, 1), 1)), interior_maximal (image_mono interior_subset) hO
      (mem_image_of_mem jj (interior_maximal (image_subset_iff.2 fun q hq => (hVs q).2 hq.2.le)
        ((he k).isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
        ⟨((1, 1), 1), ⟨trivial, by norm_num⟩, rfl⟩))⟩
  have hWs : ∀ p, e' p ∈ W ↔ 0 ≤ p.2 := by
    refine (side_or_side he' hW hWfr hWne fun h => hnot (h ▸ mem_univ _)).resolve_left fun h => ?_
    have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hCc
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
    exact hnot (subset_of_sides he' (isCompact_range J.continuous).isClosed
      (isPreconnected_range J.continuous) hW hWfr he's h (mem_range_self _))
  have heq : W = V' := (subset_of_same_sides he' hV' hWfr hV'fr hWs hV's).antisymm
    (subset_of_same_sides he' hW hV'fr hWfr hV's hWs)
  refine ⟨⟨fun v => ⟨jj v, heq ▸ mem_image_of_mem jj v.2⟩,
    (hjc.comp_continuous continuous_subtype_val fun v => hVU' v.2).subtype_mk _⟩,
    ⟨fun v w h => Subtype.ext (hji (hVU' v.2) (hVU' w.2) (congrArg Subtype.val h)), fun y => ?_⟩, ?_⟩
  · obtain ⟨v, hv, hvy⟩ := (heq.symm.subset y.2 : (y : M) ∈ W)
    exact ⟨⟨v, hv⟩, Subtype.ext hvy⟩
  · ext y
    constructor
    · rintro ⟨v, ⟨x, hx⟩, rfl⟩
      exact ⟨x, (he'jj x).trans (congrArg jj hx)⟩
    · rintro ⟨x, hx⟩
      exact ⟨⟨_, hlevV x⟩, mem_range_self x, Subtype.ext ((he'jj x).symm.trans hx)⟩


omit [CompactSpace M] in
/-- In an irreducible 3-manifold a bicollared torus that is not injective on fundamental groups
has a closed set with frontier on it and holding the upper half of the collar. -/
theorem exists_outer_side (hirr : Manifold3.IsIrreducible M) {c : Canon.Torus × ℝ → M}
    (hc : IsOpenEmbedding c) (x₀ : Canon.Torus) (hinj : ¬ Injective (FundamentalGroup.map
      (⟨fun x => c (x, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) x₀)) :
    ∃ V : Set M, IsClosed V ∧ frontier V ⊆ range (fun x => c (x, 0)) ∧
      ∀ p, c p ∈ V ↔ 0 ≤ p.2 := by
  have key : ∀ W : Set M, IsClosed W → frontier W ⊆ range (fun x => c (x, 0)) →
      (interior W).Nonempty → W ≠ univ → ∃ V : Set M, IsClosed V ∧
        frontier V ⊆ range (fun x => c (x, 0)) ∧ ∀ p, c p ∈ V ↔ 0 ≤ p.2 := fun W hW hfr hne hu => by
    rcases side_or_side hc hW hfr hne hu with h | h
    · obtain ⟨h1, h2, h3, -⟩ := compl_interior_of_sides hc hfr h
      exact ⟨_, h1, h2, h3⟩
    · exact ⟨W, hW, hfr, h⟩
  rcases exists_tube_or_region hirr hc x₀ hinj with ⟨σ, hσ, hσb⟩ |
    ⟨φ, R, U, -, -, hφ, hU, hUne, hUφ, hUfr, -⟩
  · obtain ⟨-, hcl, hσfr, hσne, hσu⟩ := tube_region hσ
    exact key _ hcl (hσfr.trans hσb.subset) hσne hσu
  · exact key _ isClosed_closure (frontier_closure_subset.trans hUfr)
      (hUne.mono (interior_maximal subset_closure hU)) (ne_univ_of_subset_cell hφ hUφ)

/-- **Tubes on the outer sides.** In a closed irreducible 3-manifold in which no bicollared torus
is injective on fundamental groups, a connected closed domain bounded by bicollared tori has a
torus whose outer side fills to the manifold with one solid torus, or it embeds again,
homotopically to its inclusion, with collars of its tori and solid tori on their outer sides. -/
theorem exists_filling_tubes [Finite ι] (hirr : Manifold3.IsIrreducible M)
    (hcomp : ∀ c : Canon.Torus × ℝ → M, ∀ hc : IsOpenEmbedding c, ∃ x₀,
      ¬ Injective (FundamentalGroup.map
        (⟨fun x => c (x, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) x₀))
    {C : Set M} (hC : IsClosed C) (hCc : IsPreconnected C) (hne : C.Nonempty)
    {e : ι → Canon.Torus × ℝ → M} (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2 ≤ 0)
    (hdis : Pairwise fun i k =>
      Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0)))
    (hfr : frontier C ⊆ ⋃ i, range fun x => e i (x, 0)) :
    (∃ (i : ι) (V : Set M) (j : C(V, M)) (σ : SolidTorus → M), IsClosed V ∧
      frontier V ⊆ range (fun x => e i (x, 0)) ∧ (∀ p, e i p ∈ V ↔ 0 ≤ p.2) ∧ Injective j ∧
      IsTube σ ∧ range j ∪ range σ = univ ∧
      range j ∩ range σ = j '' (Subtype.val ⁻¹' range fun x => e i (x, 0)) ∧
      σ '' range SolidTorus.boundaryMap =
        j '' (Subtype.val ⁻¹' range fun x => e i (x, 0))) ∨
    ∃ (j : C(C, M)) (σ : ι → SolidTorus → M),
      (⟨Subtype.val, continuous_subtype_val⟩ : C(C, M)).Homotopic j ∧ IsEmbedding j ∧
      (∀ i, IsTube (σ i)) ∧ (Pairwise fun i k => Disjoint (range (σ i)) (range (σ k))) ∧
      range j ∪ (⋃ i, range (σ i)) = univ ∧
      (∀ i, range j ∩ range (σ i) = j '' (Subtype.val ⁻¹' range fun x => e i (x, 0))) ∧
      (∀ i, σ i '' range SolidTorus.boundaryMap =
        j '' (Subtype.val ⁻¹' range fun x => e i (x, 0))) ∧
      ∃ e' : ι → Canon.Torus × ℝ → M, (∀ i, IsOpenEmbedding (e' i)) ∧
        (∀ i p, e' i p ∈ range j ↔ p.2 ≤ 0) ∧
        (Pairwise fun i k =>
          Disjoint (range fun x => e' i (x, 0)) (range fun x => e' k (x, 0))) ∧
        frontier (range j) ⊆ (⋃ i, range fun x => e' i (x, 0)) ∧
        (∀ i, σ i '' range SolidTorus.boundaryMap = range fun x => e' i (x, 0)) ∧
        ∀ i p, e' i p ∈ range (σ i) ↔ 0 ≤ p.2 := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ (D : Finset ι) (C : Set M) (e : ι → Canon.Torus × ℝ → M), IsClosed C →
      IsPreconnected C → C.Nonempty → (∀ i, IsOpenEmbedding (e i)) →
      (∀ i p, e i p ∈ C ↔ p.2 ≤ 0) →
      (Pairwise fun i k => Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0))) →
      frontier C ⊆ (⋃ i, range fun x => e i (x, 0)) →
      (∀ i ∉ D, ∃ σ : SolidTorus → M, IsTube σ ∧
        σ '' range SolidTorus.boundaryMap = range (fun x => e i (x, 0)) ∧
        ∀ p, e i p ∈ range σ ↔ 0 ≤ p.2) →
      (∃ i ∈ D, ∃ (V : Set M) (j : C(V, M)) (σ : SolidTorus → M), IsClosed V ∧
        frontier V ⊆ range (fun x => e i (x, 0)) ∧ (∀ p, e i p ∈ V ↔ 0 ≤ p.2) ∧ Injective j ∧
        IsTube σ ∧ range j ∪ range σ = univ ∧
        range j ∩ range σ = j '' (Subtype.val ⁻¹' range fun x => e i (x, 0)) ∧
        σ '' range SolidTorus.boundaryMap =
          j '' (Subtype.val ⁻¹' range fun x => e i (x, 0))) ∨
      ∃ (j : C(C, M)) (σ : ι → SolidTorus → M),
        (⟨Subtype.val, continuous_subtype_val⟩ : C(C, M)).Homotopic j ∧ IsEmbedding j ∧
        (∀ i, IsTube (σ i)) ∧ (Pairwise fun i k => Disjoint (range (σ i)) (range (σ k))) ∧
        range j ∪ (⋃ i, range (σ i)) = univ ∧
        (∀ i, range j ∩ range (σ i) = j '' (Subtype.val ⁻¹' range fun x => e i (x, 0))) ∧
        (∀ i, σ i '' range SolidTorus.boundaryMap =
          j '' (Subtype.val ⁻¹' range fun x => e i (x, 0))) ∧
        ∃ e' : ι → Canon.Torus × ℝ → M, (∀ i, IsOpenEmbedding (e' i)) ∧
          (∀ i p, e' i p ∈ range j ↔ p.2 ≤ 0) ∧
          (Pairwise fun i k =>
            Disjoint (range fun x => e' i (x, 0)) (range fun x => e' k (x, 0))) ∧
          frontier (range j) ⊆ (⋃ i, range fun x => e' i (x, 0)) ∧
          (∀ i, σ i '' range SolidTorus.boundaryMap = range fun x => e' i (x, 0)) ∧
          ∀ i p, e' i p ∈ range (σ i) ↔ 0 ≤ p.2 by
    exact (H Finset.univ C e hC hCc hne he hside hdis hfr fun i hi =>
      absurd (Finset.mem_univ i) hi).imp_left fun ⟨i, _, h⟩ => ⟨i, h⟩
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro C e hC hCc hne he hside hdis hfr ht
    choose σ hσ hσb hσs using fun i => ht i (Finset.notMem_empty i)
    obtain ⟨hd, hun, hint⟩ :=
      exists_filling_of_tubes hC hCc hne he hside hdis hfr σ hσ hσb hσs
    have hlev : ∀ i, (Subtype.val : C → M) '' (Subtype.val ⁻¹' range fun x => e i (x, 0)) =
        range fun x => e i (x, 0) := fun i => by
      rw [image_preimage_eq_of_subset]
      rw [Subtype.range_coe]
      exact range_subset_iff.2 fun x => (hside i _).2 le_rfl
    exact Or.inr ⟨⟨Subtype.val, continuous_subtype_val⟩, σ, .refl _, IsEmbedding.subtypeVal, hσ,
      hd, (congrArg (· ∪ ⋃ i, range (σ i)) Subtype.range_coe).trans hun,
      fun i => (congrArg (· ∩ range (σ i)) Subtype.range_coe).trans
        ((hint i).trans (hlev i).symm),
      fun i => (hσb i).trans (hlev i).symm, e, he,
      fun i p => by
        show e i p ∈ range (Subtype.val : C → M) ↔ _
        rw [Subtype.range_coe]
        exact hside i p,
      hdis, (congrArg frontier Subtype.range_coe).trans_subset hfr, hσb, hσs⟩
  | insert i D hiD IH =>
    intro C e hC hCc hne he hside hdis hfr ht
    obtain ⟨x₀, hx₀⟩ := hcomp (e i) (he i)
    rcases exists_tube_or_region hirr (he i) x₀ hx₀ with ⟨σ, hσ, hσb⟩ |
      ⟨φ, R, U, j, σ, hφ, hU, hUne, hUφ, hUfr, hUlev, hj, hjh, hσ, hun', hint, hσb⟩
    · obtain ⟨-, hcl, hσfr, hσne, hσu⟩ := tube_region hσ
      rcases side_or_side (he i) hcl (hσfr.trans hσb.subset) hσne hσu with hs | hs
      · obtain ⟨hV, hVfr, hVs, hVW⟩ :=
          compl_interior_of_sides (he i) (hσfr.trans hσb.subset) hs
        have hlev : (Subtype.val : ↥(interior (range σ))ᶜ → M) ''
            (Subtype.val ⁻¹' range fun x => e i (x, 0)) = range fun x => e i (x, 0) := by
          rw [Subtype.image_preimage_coe, inter_eq_right.2 (hVW ▸ inter_subset_left)]
        refine Or.inl ⟨i, Finset.mem_insert_self i D, _, ⟨Subtype.val, continuous_subtype_val⟩, σ,
          hV, hVfr, hVs, Subtype.val_injective, hσ, ?_, ?_, hσb.trans hlev.symm⟩
        · rw [show range (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(interior (range σ))ᶜ, M)) =
            (interior (range σ))ᶜ from Subtype.range_coe]
          exact eq_univ_of_forall fun y => (em (y ∈ interior (range σ))).symm.imp id
            fun h => interior_subset h
        · rw [show range (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(interior (range σ))ᶜ, M)) =
            (interior (range σ))ᶜ from Subtype.range_coe, hVW]
          exact hlev.symm
      · refine (IH C e hC hCc hne he hside hdis hfr fun k hk => ?_).imp_left
          fun ⟨k, hk, h⟩ => ⟨k, Finset.mem_insert_of_mem hk, h⟩
        rcases eq_or_ne k i with rfl | hki
        · exact ⟨σ, hσ, hσb, hs⟩
        · exact ht k (by simp [hki, hk])
    have hVu : closure U ≠ univ := ne_univ_of_subset_cell hφ hUφ
    rcases side_or_side (he i) isClosed_closure (frontier_closure_subset.trans hUfr)
      (hUne.mono (interior_maximal subset_closure hU)) hVu with hs | hs
    · have hUs : ∀ p, e i p ∈ Uᶜ ↔ 0 ≤ p.2 := fun p => by
        refine ⟨fun h => le_of_not_gt fun hp => ?_, fun hp hpU => ?_⟩
        · obtain ⟨x, hx⟩ := hUfr ⟨(hs p).2 hp.le, fun hi => h (interior_subset hi)⟩
          exact hp.ne (congrArg Prod.snd ((he i).injective hx)).symm
        · obtain ⟨x, t⟩ := p
          exact hUlev x ((le_antisymm ((hs (x, t)).1 (subset_closure hpU)) hp : t = 0) ▸ hpU)
      exact Or.inl ⟨i, Finset.mem_insert_self i D, Uᶜ, j, σ, hU.isClosed_compl,
        by rw [frontier_compl]; exact hUfr, hUs, hj, hσ, hun', hint, hσb⟩
    obtain ⟨J, e', hJe, hJh, hJj, he', he'0, he's, he'fr, he't⟩ :=
      exists_step hC hCc he hside hdis hfr (D := (D : Set ι))
        (fun k hk hki => ht k (by simp [hki, Finset.mem_coe.not.1 hk])) hUfr hUlev hs j hj hjh
        hσ hint hσb
    let J' : C(C, range J) := ⟨rangeFactorization J, J.continuous.rangeFactorization⟩
    have hJ' : (⟨Subtype.val, continuous_subtype_val⟩ : C(range J, M)).comp J' = J :=
      ContinuousMap.ext fun y => rfl
    have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hCc
    have hlevC : ∀ k x, e k (x, 0) ∈ C := fun k x => (hside k _).2 le_rfl
    have hdis' : Pairwise fun k l =>
        Disjoint (range fun x => e' k (x, 0)) (range fun x => e' l (x, 0)) := by
      intro k l hkl
      refine disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have h : e' l (y, 0) = e' k (x, 0) := hy
      rw [he'0 l y (hlevC l y), he'0 k x (hlevC k x)] at h
      exact disjoint_left.1 (hdis hkl) (mem_range_self x)
        ⟨y, congrArg Subtype.val (hJe.injective h)⟩
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
    have : Nonempty C := hne.to_subtype
    rcases IH (range J) e' (isCompact_range J.continuous).isClosed
        (isPreconnected_range J.continuous) (range_nonempty _) he' he's hdis' he'fr
        (fun k hk => he't k (by simpa using hk)) with
      ⟨k, hkD, V', j', σ', hV', hV'fr, hV's, hj', hσ', hun'', hint', hσb'⟩ | ⟨j₁, τ, hj₁, hj₁e, hτ, hτd, hun, hint₁, hτb, e'', h1, h2, h3, h4, h5, h6⟩
    · -- the outer side of that torus has moved with the map
      have hki : k ≠ i := fun h => hiD (h ▸ hkD)
      obtain ⟨x₁, hx₁⟩ := hcomp (e k) (he k)
      obtain ⟨V, hV, hVfr, hVs⟩ := exists_outer_side hirr (he k) x₁ hx₁
      obtain ⟨hVV', hrange, himage⟩ := exists_moved_side hC hCc he hside hdis hki hV hVfr hVs hUfr
        hUlev hs j hj hJj (he' k) (fun x => he'0 k x (hlevC k x)) (he's k) hV' hV'fr hV's
      refine Or.inl ⟨k, Finset.mem_insert_of_mem hkD, V, j'.comp hVV', σ', hV, hVfr, hVs, ?_, hσ',
        ?_, ?_, ?_⟩
      · exact hj'.comp hrange.injective
      · rwa [ContinuousMap.coe_comp, hrange.surjective.range_comp]
      · rw [ContinuousMap.coe_comp, hrange.surjective.range_comp, image_comp, himage, hint']
      · rw [ContinuousMap.coe_comp, image_comp, himage, hσb']
    · have himage : ∀ k, (j₁.comp J') '' (Subtype.val ⁻¹' range fun x => e k (x, 0)) =
          j₁ '' (Subtype.val ⁻¹' range fun x => e' k (x, 0)) := by
        intro k
        rw [ContinuousMap.coe_comp, image_comp]
        congr 1
        ext ⟨y, c, rfl⟩
        constructor
        · rintro ⟨⟨_, h⟩, ⟨x, rfl⟩, hd⟩
          exact ⟨x, (he'0 k x h).trans (congrArg Subtype.val hd)⟩
        · rintro ⟨x, hx⟩
          exact ⟨⟨_, hlevC k x⟩, mem_range_self x, Subtype.ext ((he'0 k x _).symm.trans hx)⟩
      have hrange : range (j₁.comp J') = range j₁ := rangeFactorization_surjective.range_comp j₁
      refine Or.inr ⟨j₁.comp J', τ, hJh.trans ?_,
        hj₁e.comp (hJe.codRestrict _ _), hτ, hτd, by rw [hrange, hun],
        fun k => by rw [hrange, hint₁, himage], fun k => by rw [himage, hτb], e'', h1,
        by rw [hrange]; exact h2, h3, by rw [hrange]; exact h4, h5, h6⟩
      have := hj₁.comp (.refl J')
      rwa [hJ'] at this

omit [CompactSpace M] [PreconnectedSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- An embedded set and tubes on the tori of it exhibit a Dehn filling along their meridians. -/
theorem isDehnFillingVia_of_tubes {κ : Type*} [Finite κ] {N : Type*} [TopologicalSpace N]
    {j : N → M} (hj : IsClosedEmbedding j) {σ : κ → SolidTorus → M} (hσ : ∀ i, IsTube (σ i))
    (hσd : Pairwise fun i k => Disjoint (range (σ i)) (range (σ k)))
    (hun : range j ∪ (⋃ i, range (σ i)) = univ) {T : κ → Set N}
    (hint : ∀ i, range j ∩ range (σ i) = j '' T i)
    (hσb : ∀ i, σ i '' range SolidTorus.boundaryMap = j '' T i) {c : κ → Circle → N}
    (hc : ∀ i u, σ i (SolidTorus.boundaryMap (1, u)) = j (c i u)) :
    Manifold3.IsDehnFillingVia j T c := by
  refine ⟨fun i p => σ i (p.2, p.1), hj,
    fun i => ((hσ i).isEmbedding.continuous.comp (by fun_prop)).isClosedEmbedding
      ((hσ i).isEmbedding.injective.comp Prod.swap_injective), ?_, ?_, ?_, ?_, fun i u => hc i u⟩
  · intro i k hik
    refine (hσd hik).mono ?_ ?_ <;> exact range_subset_iff.2 fun p => mem_range_self _
  · rw [← hun]
    congr 1
    exact iUnion_congr fun i => Prod.swap_surjective.range_comp (σ i)
  · intro i
    rw [← hint i]
    congr 1
    exact Prod.swap_surjective.range_comp (σ i)
  · intro i
    rw [← hσb i]
    ext y
    constructor
    · rintro ⟨⟨w, z⟩, hw, rfl⟩
      exact ⟨_, ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨z, w⟩, rfl⟩, rfl⟩
      exact ⟨(⟨w, sphere_subset_closedBall w.2⟩, z), Circle.norm_coe w, rfl⟩

/-- **Domains bounded by compressible tori.** In a closed irreducible 3-manifold in which no
bicollared torus is injective on fundamental groups, a connected closed domain bounded by
bicollared tori has a torus whose outer side fills to the manifold, or an embedding of it
homotopic to its inclusion exhibits the manifold as a Dehn filling of it. -/
theorem exists_isDehnFillingVia [Finite ι] (hirr : Manifold3.IsIrreducible M)
    (hcomp : ∀ c : Canon.Torus × ℝ → M, ∀ hc : IsOpenEmbedding c, ∃ x₀,
      ¬ Injective (FundamentalGroup.map
        (⟨fun x => c (x, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) x₀))
    {C : Set M} (hC : IsClosed C) (hCc : IsPreconnected C) (hne : C.Nonempty)
    {e : ι → Canon.Torus × ℝ → M} (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2 ≤ 0)
    (hdis : Pairwise fun i k =>
      Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0)))
    (hfr : frontier C ⊆ ⋃ i, range fun x => e i (x, 0)) :
    (∃ (i : ι) (V : Set M) (j : C(V, M)) (c : Circle → V), IsClosed V ∧
      frontier V ⊆ range (fun x => e i (x, 0)) ∧ (∀ p, e i p ∈ V ↔ 0 ≤ p.2) ∧
      Manifold3.IsDehnFillingVia j
        (fun _ : Unit => Subtype.val ⁻¹' range fun x => e i (x, 0)) (fun _ => c)) ∨
    ∃ (j : C(C, M)) (c : ι → Circle → C),
      (⟨Subtype.val, continuous_subtype_val⟩ : C(C, M)).Homotopic j ∧
      Manifold3.IsDehnFillingVia j
        (fun i => Subtype.val ⁻¹' range fun x => e i (x, 0)) c := by
  rcases exists_filling_tubes hirr hcomp hC hCc hne he hside hdis hfr with
    h | ⟨j, σ, hj, hje, hσ, hσd, hun, hint, hσb, -⟩
  · obtain ⟨i, V, j, σ, hV, hVfr, hVs, hj, hσ, hun, hint, hσb⟩ := h
    have : CompactSpace V := isCompact_iff_compactSpace.1 hV.isCompact
    have hmer : ∀ u : Circle, ∃ y : V, σ (SolidTorus.boundaryMap (1, u)) = j y := fun u => by
      obtain ⟨y, -, hy⟩ := hσb.subset (mem_image_of_mem σ (mem_range_self (1, u)))
      exact ⟨y, hy.symm⟩
    choose c hc using hmer
    exact Or.inl ⟨i, V, j, c, hV, hVfr, hVs, isDehnFillingVia_of_tubes
      (j.continuous.isClosedEmbedding hj) (σ := fun _ => σ) (fun _ => hσ)
      (fun a b hab => absurd (Subsingleton.elim a b) hab) (by rw [iUnion_const, hun])
      (fun _ => hint) (fun _ => hσb) fun _ u => hc u⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  have hmer : ∀ i (u : Circle), ∃ y : C,
      σ i (SolidTorus.boundaryMap (1, u)) = j y := fun i u => by
    obtain ⟨y, -, hy⟩ := (hσb i).subset (mem_image_of_mem (σ i) (mem_range_self (1, u)))
    exact ⟨y, hy.symm⟩
  choose c hc using hmer
  exact Or.inr ⟨j, c, hj, isDehnFillingVia_of_tubes (j.continuous.isClosedEmbedding hje.injective)
    hσ hσd hun hint hσb hc⟩

end Manifold3.CompressibleTorus
