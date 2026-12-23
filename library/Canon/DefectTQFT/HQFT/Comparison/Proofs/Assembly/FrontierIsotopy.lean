/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Data
import Canon.Lemmas.HQFT.CollarEmbedding
import Canon.Lemmas.Manifold.SurfaceCollar

/-!
# Isotopies of the frontier of a thickened graph extend to the exterior

A motion of the bottom of a collar extends to a motion of the space that is the identity off the
collar and on any closed set missing the bottom.  So an isotopy of the frontier of a thickened
graph extends to the exterior by one that fixes the surface.

## Main results

* `FurtherProofs.HQFTComparison.exists_motion_extension`: motions of the bottom of a collar.
* `FurtherProofs.HQFTComparison.ExteriorData.exists_isotopy_extension`: the extension.
-/

open Set Function Topology CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
  HQFTExterior Manifold
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

/-- **Extending a motion of the bottom of a collar**, by the identity off the collar and on a
closed set missing the bottom. -/
theorem exists_motion_extension {Y W : Type} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace W] [CompactSpace W] [T2Space W] {c : EuclideanHalfSpace 1 × Y → W}
    (hc : IsOpenEmbedding c) {A : Set W} (hA : IsClosed A) (hA₀ : ∀ y, c (halfLineMk 0, y) ∉ A)
    (G : C(I × Y, Y)) (hG : ∀ t, Bijective fun y => G (t, y)) (hG₀ : ∀ y, G (0, y) = y) :
    ∃ (h : W ≃ₜ W) (F : ContinuousMap.Homotopy (ContinuousMap.id W) (h : C(W, W))),
      (∀ t y, F (t, c (halfLineMk 0, y)) = c (halfLineMk 0, G (t, y))) ∧
        ∀ t, ∀ w ∈ A, F (t, w) = w := by
  classical
  obtain ⟨u, v, hu, -, hu₀, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := halfLineMk 0)) (isCompact_univ (X := Y))
    (hA.isOpen_compl.preimage hc.continuous) (fun q hq => by
      obtain ⟨p, y⟩ := q
      obtain ⟨rfl : p = halfLineMk 0, -⟩ := hq
      exact hA₀ y)
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (hu₀ rfl)
  let β : EuclideanHalfSpace 1 → I := fun p =>
    projIcc 0 1 zero_le_one (1 - 2 / ε * halfLineCoord p)
  have hβc : Continuous β := continuous_projIcc.comp
    (continuous_const.sub (continuous_const.mul continuous_halfLineCoord))
  have hβ₀ : β (halfLineMk 0) = 1 := by simp [β, projIcc_right]
  have hβε : ∀ p, ε / 2 ≤ halfLineCoord p → β p = 0 := fun p hp => by
    refine projIcc_of_le_left zero_le_one (sub_nonpos.2 ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith
  let γ : I → EuclideanHalfSpace 1 → I := fun t p =>
    ⟨t * β p, unitInterval.mul_mem t.2 (β p).2⟩
  let φ : I → EuclideanHalfSpace 1 × Y → EuclideanHalfSpace 1 × Y := fun t q =>
    (q.1, G (γ t q.1, q.2))
  have hφc : Continuous fun z : I × EuclideanHalfSpace 1 × Y => φ z.1 z.2 :=
    (continuous_fst.comp continuous_snd).prodMk (G.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
        (hβc.comp (continuous_fst.comp continuous_snd)))).subtype_mk _ |>.prodMk
          (continuous_snd.comp continuous_snd)))
  have hφb : ∀ t, Bijective (φ t) := fun t =>
    ⟨fun q q' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      obtain ⟨p, y⟩ := q
      obtain ⟨p', y'⟩ := q'
      obtain rfl : p = p' := e₁
      exact Prod.ext rfl ((hG _).1 e₂),
    fun q => by
      obtain ⟨y, hy⟩ := (hG (γ t q.1)).2 q.2
      exact ⟨(q.1, y), Prod.ext rfl hy⟩⟩
  have hφid : ∀ t q, (∀ h : ε / 2 ≤ halfLineCoord q.1, φ t q = q) := fun t q h => by
    refine Prod.ext rfl ?_
    show G (γ t q.1, q.2) = q.2
    rw [show γ t q.1 = 0 from Subtype.ext (by simp [γ, hβε _ h]), hG₀]
  let K : Set W := c '' ((halfLineMk '' Icc 0 (ε / 2)) ×ˢ univ)
  have hK : IsCompact K :=
    ((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image hc.continuous
  let f : I × W → W := fun z => extend c (fun q => c (φ z.1 q)) id z.2
  have hfc : ∀ t q, f (t, c q) = c (φ t q) := fun t q => hc.injective.extend_apply _ _ q
  have hfK : ∀ t w, w ∉ K → f (t, w) = w := fun t w hw => by
    by_cases hr : w ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      refine (hfc t q).trans (congrArg c (hφid t q (le_of_not_gt fun h => hw ⟨q, ?_, rfl⟩)))
      exact ⟨⟨halfLineCoord q.1, ⟨halfLineCoord_nonneg _, h.le⟩, halfLineMk_coord _⟩, trivial⟩
    · exact extend_apply' _ _ _ hr
  have hf : Continuous f := continuous_iff_continuousAt.2 fun ⟨t, w⟩ => by
    by_cases hr : w ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      refine ((IsOpenEmbedding.id.prodMap hc).continuousAt_iff (x := (t, q))).1 ?_
      exact (hc.continuous.comp hφc).continuousAt.congr
        (Filter.Eventually.of_forall fun z => (hfc z.1 z.2).symm)
    · refine continuous_snd.continuousAt.congr (Filter.eventuallyEq_of_mem
        (((hK.isClosed.isOpen_compl).preimage continuous_snd).mem_nhds fun h => hr ?_)
        fun z hz => (hfK z.1 z.2 hz).symm)
      exact image_subset_range _ _ h
  have hfb : ∀ t, Bijective fun w => f (t, w) := fun t => by
    have hout : ∀ w, w ∉ range c → f (t, w) = w := fun w hr => extend_apply' _ _ _ hr
    refine ⟨fun w w' e => ?_, fun w => ?_⟩
    · by_cases hr : w ∈ range c <;> by_cases hr' : w' ∈ range c
      · obtain ⟨q, rfl⟩ := hr
        obtain ⟨q', rfl⟩ := hr'
        simp only [hfc] at e
        rw [(hφb t).1 (hc.injective e)]
      · obtain ⟨q, rfl⟩ := hr
        simp only [hfc, hout _ hr'] at e
        exact absurd ⟨_, e⟩ hr'
      · obtain ⟨q', rfl⟩ := hr'
        simp only [hfc, hout _ hr] at e
        exact absurd ⟨_, e.symm⟩ hr
      · simpa only [hout _ hr, hout _ hr'] using e
    · by_cases hr : w ∈ range c
      · obtain ⟨q, rfl⟩ := hr
        obtain ⟨q', hq'⟩ := (hφb t).2 q
        exact ⟨c q', (hfc t q').trans (congrArg c hq')⟩
      · exact ⟨w, hout w hr⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hfb 1))
    (hf.comp (continuous_const.prodMk continuous_id)),
    { toFun := f, continuous_toFun := hf, map_zero_left := fun w => ?_,
      map_one_left := fun w => rfl }, fun t y => ?_, fun t w hw => ?_⟩
  · show f (0, w) = w
    by_cases hr : w ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      rw [hfc]
      exact congrArg c (Prod.ext rfl (by simp [φ, γ, hG₀]))
    · exact extend_apply' _ _ _ hr
  · refine (hfc t _).trans (congrArg c (Prod.ext rfl ?_))
    show G (γ t (halfLineMk 0), y) = G (t, y)
    rw [show γ t (halfLineMk 0) = t from Subtype.ext (by simp [γ, hβ₀])]
  · show f (t, w) = w
    by_cases hr : w ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      refine (hfc t q).trans (congrArg c (hφid t q (le_of_not_gt fun h => ?_)))
      exact huv (mk_mem_prod (hεu q.1 (by linarith)) (hv trivial) : q ∈ u ×ˢ v) hw
    · exact extend_apply' _ _ _ hr

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- **An isotopy of the frontier of the thickened graph extends to the exterior**, by one that
fixes the surface and keeps the boundary. -/
theorem ExteriorData.exists_isotopy_extension (D : ExteriorData P)
    (H : C(I × frontier (graphBody P.graph), frontier (graphBody P.graph)))
    (hbij : ∀ l, Bijective fun q => H (l, q)) (h₀ : ∀ q, H (0, q) = q) :
    ∃ (h : D.cob.W ≃ₜ D.cob.W)
      (_ : h '' (𝓡∂ (2 + 1)).boundary D.cob.W = (𝓡∂ (2 + 1)).boundary D.cob.W)
      (F : ContinuousMap.Homotopy (ContinuousMap.id D.cob.W) (h : C(D.cob.W, D.cob.W))),
      (∀ t p, ∀ hp : D.place p ∈ frontier (graphBody P.graph),
        D.place (F (t, p)) = H (t, ⟨D.place p, hp⟩)) ∧
      (∀ t m, F (t, D.cob.incl₁ m) = D.cob.incl₁ m) ∧
      ∀ t, ∀ p ∈ (𝓡∂ (2 + 1)).boundary D.cob.W, F (t, p) ∈ (𝓡∂ (2 + 1)).boundary D.cob.W := by
  obtain ⟨c, hc, hci, hc₀⟩ := D.cob.exists_baseCollar₀
  let e := D.endHomeomorph
  let G : C(I × D.cob.base₀.M, D.cob.base₀.M) := ⟨fun z => e.symm (H (z.1, e z.2)),
    e.symm.continuous.comp
      (H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))⟩
  have hG : ∀ t, Bijective fun m => G (t, m) := fun t =>
    e.symm.bijective.comp ((hbij t).comp e.bijective)
  obtain ⟨h, F, hF₀, hF₁⟩ := exists_motion_extension
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hc.contMDiff.continuous hci hc.isOpenMap)
    D.cob.isClosedEmbedding₁.isClosed_range
    (fun m hm => disjoint_left.1 D.cob.disjoint_range (mem_range_self m) (hc₀ m ▸ hm)) G hG
    (fun m => show e.symm (H (0, e m)) = m by rw [h₀, e.symm_apply_apply])
  have hin : ∀ t m, F (t, D.cob.incl₀ m) = D.cob.incl₀ (G (t, m)) := fun t m => by
    rw [← hc₀ m, hF₀ t m, hc₀]
  have hout : ∀ t m, F (t, D.cob.incl₁ m) = D.cob.incl₁ m := fun t m =>
    hF₁ t _ (mem_range_self m)
  refine ⟨h, ?_, F, fun t p hp => ?_, hout, fun t p hp => ?_⟩
  · rw [← D.cob.range_union, image_union, ← range_comp, ← range_comp]
    refine congrArg₂ (· ∪ ·) (Subset.antisymm (range_subset_iff.2 fun m => ?_)
      (range_subset_iff.2 fun m => ?_)) (congrArg range (funext fun m => ?_))
    · exact ⟨G (1, m), ((F.apply_one _).symm.trans (hin 1 m)).symm⟩
    · obtain ⟨m', rfl⟩ := (hG 1).2 m
      exact ⟨m', (F.apply_one _).symm.trans (hin 1 m')⟩
    · exact (F.apply_one _).symm.trans (hout 1 m)
  · obtain ⟨_, ⟨m, rfl⟩, hm⟩ : D.place p ∈ D.place '' range D.cob.incl₀ :=
      D.image_incl₀.symm ▸ hp
    obtain rfl := D.isClosedEmbedding.injective hm
    rw [hin t m]
    exact congrArg Subtype.val (e.apply_symm_apply (H (t, e m)))
  · rw [← D.cob.range_union] at hp ⊢
    rcases hp with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl ⟨_, (hin t m).symm⟩
    · exact Or.inr ⟨_, (hout t m).symm⟩

end FurtherProofs.HQFTComparison

end
