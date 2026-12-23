/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.SeamMap
import Canon.Lemmas.Manifold.SeamDiffeomorph

/-!
# Two gluings of the same pieces

Two gluings of the same two cobordisms along the same map are diffeomorphic, by a diffeomorphism
that matches the pieces after adjusting them by diffeomorphisms homotopic to the identity relative
to their boundaries; on the first piece the homotopy may be kept away from a given closed set in
the interior, which it fixes.

## Main results

* `ShortProofs.SurgeryHQFT.exists_adjusted_avoiding`: a collar moved away from a closed set.
* `ShortProofs.SurgeryHQFT.exists_diffeomorph_gluings`: uniqueness of gluings.
-/

open Set Topology Filter Function Manifold HQFT DefectTQFT DefectTQFT.SurgeryHQFT StableMappingClass
open scoped Manifold ContDiff unitInterval

universe v

noncomputable section

namespace ShortProofs.SurgeryHQFT

section Collars

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N] [T2Space N] [CompactSpace N]

/-- **One collar is carried to another away from a closed set**: the diffeomorphism is the end of
a homotopy from the identity that fixes the boundary and the set and never moves a point off the
set into it. -/
theorem exists_adjusted_avoiding {A : HQFT.Cobordism.{0} 2}
    {c c' : EuclideanHalfSpace 1 × N → A.W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c') (hci' : Injective c')
    (h0 : ∀ y, c (halfLineMk 0, y) = c' (halfLineMk 0, y)) {K : Set A.W} (hK : IsClosed K)
    (h0K : ∀ y, c' (halfLineMk 0, y) ∉ K) :
    ∃ (Φ : A.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ A.W) (ε : ℝ), 0 < ε ∧
      (∀ p, halfLineCoord p.1 < ε → Φ (c p) = c' p) ∧
      A.orientation.IsPreserving A.orientation Φ ∧
      ∃ F : C(I × A.W, A.W), (∀ w, F (0, w) = w) ∧ (∀ w, F (1, w) = Φ w) ∧
        (∀ t, ∀ w ∈ K ∪ (𝓡∂ (2 + 1)).boundary A.W, F (t, w) = w) ∧
        ∀ t w, w ∉ K → F (t, w) ∉ K := by
  obtain ⟨d, hd, hdi, hd0, hdK, δ, hδ, hdc⟩ := exists_collar_lift (A := A) (B := A.W)
    (i := id) injective_id hK.isOpen_compl
    (fun a _ => (Diffeomorph.refl (𝓡∂ (2 + 1)) A.W ∞).isLocalDiffeomorph a) hc' hci'
    (ι := fun y => c' (halfLineMk 0, y)) h0K fun _ => rfl
  have hcd : ∀ y, c (halfLineMk 0, y) = d (halfLineMk 0, y) := fun y =>
    (h0 y).trans (hd0 y).symm
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨Diffeomorph.refl (𝓡∂ (2 + 1)) A.W ∞, 1, one_pos, fun p => isEmptyElim p.2,
      A.orientation.isPreserving_id, ⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl, fun _ _ h => h⟩
  -- the germ `d⁻¹ ∘ c` and its inverse
  let U := c ⁻¹' range d
  let V := d ⁻¹' range c
  have hgs : ∀ p ∈ U, d (invFun d (c p)) = c p := fun p hp => invFun_eq hp
  have hhs : ∀ q ∈ V, c (invFun c (d q)) = d q := fun q hq => invFun_eq hq
  have hUo : IsOpen U := hd.isOpen_range.preimage hc.contMDiff.continuous
  have hVo : IsOpen V := hc.isOpen_range.preimage hd.contMDiff.continuous
  have hU0 : ∀ y, (halfLineMk 0, y) ∈ U := fun y => ⟨_, (hcd y).symm⟩
  obtain ⟨Γ, Γ', ε, R, hε, hΓ, hΓ', hnear⟩ := exists_isCollarIsotopy_eq_germ
    (g := fun p => invFun d (c p)) (h := fun q => invFun c (d q)) hUo hVo hU0
    (fun y => ⟨_, hcd y⟩)
    (fun p hp => hci ((hhs _ ⟨p, (hgs p hp).symm⟩).trans (hgs p hp)))
    (fun q hq => hdi ((hgs _ ⟨q, (hhs q hq).symm⟩).trans (hhs q hq)))
    (fun p hp => isLocalDiffeomorphAt_of_comp_left hdi (hd _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hc p)
        ((hUo.eventually_mem hp).mono fun p' hp' => (hgs p' hp').symm)))
    (fun q hq => isLocalDiffeomorphAt_of_comp_left hci (hc _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hd q)
        ((hVo.eventually_mem hq).mono fun q' hq' => (hhs q' hq').symm)))
    fun y => hdi ((hgs _ (hU0 y)).trans (hcd y))
  obtain ⟨ε', hε', hεU⟩ := exists_forall_halfLineCoord_lt_mem hUo hU0
  let B := collarMapDiffeomorph hd hdi (Γ 1) (hΓ.fix_far 1)
  let B' := collarMapDiffeomorph hd hdi (Γ' 1) (hΓ'.fix_far 1)
  let Φ := B'.trans B.symm
  -- a stage of one of the two diffeotopies followed by the inverse of the first one
  have hfix : ∀ (Θ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) w, w ∉ range d →
      B.symm (collarMap d Θ w) = w := fun Θ w hw => by
    rw [collarMap_of_notMem_range hw]
    exact B.toEquiv.symm_apply_eq.2 (collarMap_of_notMem_range hw _).symm
  have hin : ∀ (Θ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) q,
      B.symm (collarMap d Θ (d q)) = d ((Γ 1).symm (Θ q)) := fun Θ q => by
    rw [collarMap_apply hdi]
    refine B.toEquiv.symm_apply_eq.2 ?_
    show d (Θ q) = collarMap d (Γ 1) (d ((Γ 1).symm (Θ q)))
    rw [collarMap_apply hdi, Diffeomorph.apply_symm_apply]
  let stage : (ℝ → (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯
      (EuclideanHalfSpace 1 × N)) → I × A.W → A.W :=
    fun Θ p => B.symm (collarMap d (Θ (p.1 : ℝ)) p.2)
  have hcont : ∀ {Θ}, IsCollarIsotopy Θ R → Continuous (stage Θ) := fun hΘ =>
    B.symm.continuous.comp ((contMDiff_uncurry_collarMap hd hdi hΘ).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hzero : ∀ {Θ}, IsCollarIsotopy Θ R → ∀ w, stage Θ (0, w) = B.symm w := fun {Θ} hΘ w => by
    show B.symm (collarMap d (Θ 0) w) = _
    rw [show (Θ 0 : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) = id from
      funext hΘ.zero, collarMap_id hdi]
  let h₁ : (ContinuousMap.mk B.symm B.symm.continuous).Homotopy (ContinuousMap.id A.W) :=
    { toFun := stage Γ
      continuous_toFun := hcont hΓ
      map_zero_left := hzero hΓ
      map_one_left := fun w => B.symm_apply_apply w }
  let h₂ : (ContinuousMap.mk B.symm B.symm.continuous).Homotopy ⟨Φ, Φ.continuous⟩ :=
    { toFun := stage Γ'
      continuous_toFun := hcont hΓ'
      map_zero_left := hzero hΓ'
      map_one_left := fun _ => rfl }
  have hcase : ∀ t w, ∃ Θ ∈ ({Γ, Γ'} : Set _), ∃ s : I,
      (h₁.symm.trans h₂) (t, w) = stage Θ (s, w) := fun t w => by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with ht
    · exact ⟨Γ, Or.inl rfl, _, ContinuousMap.Homotopy.symm_apply _ _⟩
    · exact ⟨Γ', Or.inr rfl, _, rfl⟩
  have hiso : ∀ {Θ}, Θ ∈ ({Γ, Γ'} : Set _) → IsCollarIsotopy Θ R := by
    rintro Θ (rfl | rfl)
    exacts [hΓ, hΓ']
  have hface : ∀ w ∈ (𝓡∂ (2 + 1)).boundary A.W, ∀ q, d q = w → q.1 = halfLineMk 0 := by
    intro w hw q hq
    subst hq
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with hp | hp
    · exact (halfLineMk_coord q.1).symm.trans (congrArg halfLineMk hp.symm)
    · exact (disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := A.W))
        (((hd q).isInteriorPoint_iff (by simp)).1
          (isInteriorPoint_of_halfLineCoord_pos (J := 𝓡 2) hp)) hw).elim
  have hbij : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) d p) := fun p =>
    ((hd p).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨oP, hoP, -⟩ := Manifold.Orientation.existsUnique_preserves A.orientation.toOrientation
    (hd.contMDiff.of_le (by simp)) hbij
  refine ⟨Φ, min (min ε ε') δ, lt_min (lt_min hε hε') hδ, fun p hp => ?_,
    (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2
      ((Manifold.Orientation.preserves_collarMapDiffeomorph hd hdi hoP (Γ' 1) _).diffeomorph_trans
        (Manifold.Orientation.preserves_collarMapDiffeomorph hd hdi hoP
          (Γ 1) _).diffeomorph_symm),
    (h₁.symm.trans h₂).toContinuousMap, fun w => (h₁.symm.trans h₂).apply_zero w,
    fun w => (h₁.symm.trans h₂).apply_one w, fun t w hw => ?_, fun t w hw => ?_⟩
  · have hp' := hp.trans_le (min_le_left _ _)
    show B.symm (collarMap d (Γ' 1) (c p)) = c' p
    rw [← hgs p (hεU p (hp'.trans_le (min_le_right _ _))), hin,
      hnear p (hp'.trans_le (min_le_left _ _)), Diffeomorph.symm_apply_apply]
    exact hdc p (hp.trans_le (min_le_right _ _))
  · obtain ⟨Θ, hΘ, s, e⟩ := hcase t w
    refine e.trans ?_
    by_cases hr : w ∈ range d
    · obtain ⟨q, rfl⟩ := hr
      rcases hw with hw | hw
      · exact absurd hw (hdK ⟨q, rfl⟩)
      · obtain ⟨q₁, q₂⟩ := q
        obtain rfl : q₁ = halfLineMk 0 := hface _ hw _ rfl
        refine (hin _ _).trans (congrArg d ?_)
        rw [(hiso hΘ).fix_end]
        exact (Γ 1).toEquiv.symm_apply_eq.2 (hΓ.fix_end 1 _).symm
    · exact hfix _ w hr
  · obtain ⟨Θ, -, s, e⟩ := hcase t w
    show (h₁.symm.trans h₂) (t, w) ∉ K
    rw [e]
    by_cases hr : w ∈ range d
    · obtain ⟨q, rfl⟩ := hr
      show B.symm (collarMap d (Θ (s : ℝ)) (d q)) ∉ K
      rw [hin]
      exact hdK ⟨_, rfl⟩
    · show B.symm (collarMap d (Θ (s : ℝ)) w) ∉ K
      rwa [hfix _ w hr]

end Collars

variable {X : Type v} [TopologicalSpace X] {x : X}
  {A B W W' : XCobordism.{0} X x 2} {f : A.xBase₁.XHomeomorph B.xBase₀}

/-- **Gluings of the same pieces are diffeomorphic**, the pieces being adjusted up to homotopy,
the first away from a closed set in the interior. -/
theorem exists_diffeomorph_gluings (g : XCobordism.Gluing A B W f)
    (g' : XCobordism.Gluing A B W' f) {K : Set A.W} (hK : IsClosed K)
    (hKi : K ⊆ (𝓡∂ (2 + 1)).interior A.W) :
    ∃ (Ψ : W.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.W)
      (F₀ : C(I × A.W, A.W)) (F₁ : C(I × B.W, B.W)),
      W.orientation.IsPreserving W'.orientation Ψ ∧
      (∀ a, F₀ (0, a) = a) ∧ (∀ b, F₁ (0, b) = b) ∧
      (∀ a, Ψ (g.j₀ a) = g'.j₀ (F₀ (1, a))) ∧ (∀ b, Ψ (g.j₁ b) = g'.j₁ (F₁ (1, b))) ∧
      (∀ t, ∀ a ∈ K ∪ (𝓡∂ (2 + 1)).boundary A.W, F₀ (t, a) = a) ∧
      (∀ t, ∀ b ∈ (𝓡∂ (2 + 1)).boundary B.W, F₁ (t, b) = b) ∧
      ∀ t a, a ∉ K → F₀ (t, a) ∉ K := by
  obtain ⟨c₀, c₁, ⟨hc₀, hci₀, hce₀⟩, ⟨hc₁, hci₁, hce₁⟩, hseam⟩ := exists_fitting_collars g
  obtain ⟨d₀, d₁, ⟨hd₀, hdi₀, hde₀⟩, ⟨hd₁, hdi₁, hde₁⟩, hseam'⟩ := exists_fitting_collars g'
  have hA₁ : ∀ m, A.incl₁ m ∈ (𝓡∂ (2 + 1)).boundary A.W := fun m =>
    A.range_union ▸ Or.inr ⟨m, rfl⟩
  have hB₀ : ∀ m, B.incl₀ m ∈ (𝓡∂ (2 + 1)).boundary B.W := fun m =>
    B.range_union ▸ Or.inl ⟨m, rfl⟩
  obtain ⟨Φ₀, ε₀, hε₀, hn₀, ho₀, F₀, h₀0, h₀1, h₀rel, h₀off⟩ := exists_adjusted_avoiding
    hc₀ hci₀ hd₀ hdi₀ (fun m => (hce₀ m).trans (hde₀ m).symm) hK fun m => hde₀ m ▸ fun h =>
      disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := A.W)) (hKi h) (hA₁ m)
  obtain ⟨Φ₁, ε₁, hε₁, hn₁, ho₁, F₁, h₁0, h₁1, h₁rel, -⟩ := exists_adjusted_avoiding
    hc₁ hci₁ hd₁ hdi₁ (fun m => (hce₁ m).trans (hde₁ m).symm) (K := ∅) isClosed_empty
      fun m => notMem_empty _
  have hb₀ : ∀ a ∈ (𝓡∂ (2 + 1)).boundary A.W, Φ₀ a = a := fun a ha =>
    (h₀1 a).symm.trans (h₀rel 1 a (Or.inr ha))
  have hb₁ : ∀ b ∈ (𝓡∂ (2 + 1)).boundary B.W, Φ₁ b = b := fun b hb =>
    (h₁1 b).symm.trans (h₁rel 1 b (Or.inr hb))
  have hzero : ∀ {N : Type} [TopologicalSpace N] {M : Type} {c : EuclideanHalfSpace 1 × N → M}
      {ι : N → M}, (∀ y, c (halfLineMk 0, y) = ι y) → c '' {p | p.1.1 0 = 0} = range ι := by
    intro N _ M c ι h
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      rw [eq_halfLineMk_zero_prod hp]
      exact ⟨p.2, (h p.2).symm⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, h y⟩
  have hf : range B.incl₀ = range fun m => B.incl₀ (f.toDiffeomorph m) :=
    (f.toDiffeomorph.surjective.range_comp B.incl₀).symm
  obtain ⟨Ψ, hΨ₀, hΨ₁⟩ := exists_diffeomorph_of_seam
    (c₁ := c₀) (c₂ := c₁) (j₁ := g.j₀) (j₂ := g.j₁) (j₁' := g'.j₀ ∘ Φ₀) (j₂' := g'.j₁ ∘ Φ₁)
    ⟨g.isClosedEmbedding₀.injective, g.isClosedEmbedding₁.injective⟩ g.range_union
    (fun a b => ⟨fun e => by
      obtain ⟨m, hm⟩ := g.range_inter.subset ⟨⟨a, rfl⟩, ⟨b, e.symm⟩⟩
      obtain rfl := g.isClosedEmbedding₀.injective hm
      exact ⟨m, (hce₀ m).symm, (g.isClosedEmbedding₁.injective
        ((g.glue m).symm.trans e)).symm.trans (hce₁ m).symm⟩,
      fun ⟨m, ha, hb⟩ => by rw [ha, hb, hce₀, hce₁]; exact g.glue m⟩)
    (fun a ha => (isLocalDiffeomorphAt_gluing₀ g (hzero hce₀ ▸ ha)).1)
    (fun b hb => (isLocalDiffeomorphAt_gluing₁ g (hf ▸ hzero hce₁ ▸ hb)).1)
    hseam
    ⟨g'.isClosedEmbedding₀.injective.comp Φ₀.injective,
      g'.isClosedEmbedding₁.injective.comp Φ₁.injective⟩
    ((congrArg₂ (· ∪ ·) (Φ₀.surjective.range_comp g'.j₀)
      (Φ₁.surjective.range_comp g'.j₁)).trans g'.range_union)
    (fun a b => ⟨fun e => by
      obtain ⟨m, hm⟩ := g'.range_inter.subset ⟨⟨_, rfl⟩, ⟨_, e.symm⟩⟩
      have ha : A.incl₁ m = Φ₀ a := g'.isClosedEmbedding₀.injective hm
      have hb : B.incl₀ (f.toDiffeomorph m) = Φ₁ b :=
        g'.isClosedEmbedding₁.injective ((g'.glue m).symm.trans (hm.trans e))
      exact ⟨m, (Φ₀.injective (ha.symm.trans (hb₀ _ (hA₁ m)).symm)).trans (hce₀ m).symm,
        (Φ₁.injective (hb.symm.trans (hb₁ _ (hB₀ _)).symm)).trans (hce₁ m).symm⟩,
      fun ⟨m, ha, hb⟩ => by
        rw [ha, hb, hce₀, hce₁, comp_apply, comp_apply]
        exact ((congrArg g'.j₀ (hb₀ _ (hA₁ m))).trans (g'.glue m)).trans
          (congrArg g'.j₁ (hb₁ _ (hB₀ _)).symm)⟩)
    (fun a ha => IsLocalDiffeomorphAt.comp _ _ (Φ₀.isLocalDiffeomorph a)
      (isLocalDiffeomorphAt_gluing₀ g' (fun ⟨m, hm⟩ => ha (hzero hce₀ ▸ ⟨m, Φ₀.injective
        ((hb₀ _ (hA₁ m)).trans hm)⟩))).1)
    (fun b hb => IsLocalDiffeomorphAt.comp _ _ (Φ₁.isLocalDiffeomorph b)
      (isLocalDiffeomorphAt_gluing₁ g' (fun ⟨m, hm⟩ => hb (hzero hce₁ ▸ hf ▸ ⟨m, Φ₁.injective
        ((hb₁ _ (hB₀ m)).trans hm)⟩))).1)
    fun y => isLocalDiffeomorphAt_congr_of_eventuallyEq (hseam' y) (by
      have hs : ∀ᶠ p : ℝ × A.xBase₁.M in 𝓝 (0, y), |p.1| < min ε₀ ε₁ :=
        (continuous_abs.comp continuous_fst).continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (by simpa using ⟨hε₀, hε₁⟩))
      filter_upwards [hs] with p hp
      simp only [comp_apply]
      split_ifs with h
      · refine (congrArg g'.j₀ (hn₀ (halfLineMk (-p.1), p.2) ?_)).symm
        rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 h)]
        exact (neg_le_abs _).trans_lt (hp.trans_le (min_le_left _ _))
      · refine (congrArg g'.j₁ (hn₁ (halfLineMk p.1, p.2) ?_)).symm
        rw [halfLineCoord_mk_of_nonneg (not_le.1 h).le]
        exact (le_abs_self _).trans_lt (hp.trans_le (min_le_right _ _)))
  refine ⟨Ψ, F₀, F₁, ?_, h₀0, h₁0, fun a => (hΨ₀ a).trans (congrArg g'.j₀ (h₀1 a).symm),
    fun b => (hΨ₁ b).trans (congrArg g'.j₁ (h₁1 b).symm), h₀rel,
    fun t b hb => h₁rel t b (Or.inr hb), h₀off⟩
  rw [ManifoldOrientation.isPreserving_iff_preservesAt] at ho₀ ho₁ ⊢
  intro z
  have hd : ∀ z, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ z := fun z =>
    Ψ.mdifferentiable (by simp) z
  rcases (g.range_union.symm ▸ mem_univ z : z ∈ range g.j₀ ∪ range g.j₁) with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · refine Orientation.PreservesAt.of_comp_right
      ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 g.isPreserving₀ a) ?_ (hd _)
      ((g.contMDiff₀ a).mdifferentiableAt (by simp))
    exact (((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 g'.isPreserving₀ _).comp
      (ho₀ a) ((g'.contMDiff₀ _).mdifferentiableAt (by simp))
      (Φ₀.mdifferentiable (by simp) a)).congr_of_eventuallyEq
        (Eventually.of_forall fun u => (hΨ₀ u).symm)
  · refine Orientation.PreservesAt.of_comp_right
      ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 g.isPreserving₁ b) ?_ (hd _)
      ((g.contMDiff₁ b).mdifferentiableAt (by simp))
    exact (((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 g'.isPreserving₁ _).comp
      (ho₁ b) ((g'.contMDiff₁ _).mdifferentiableAt (by simp))
      (Φ₁.mdifferentiable (by simp) b)).congr_of_eventuallyEq
        (Eventually.of_forall fun u => (hΨ₁ u).symm)

end ShortProofs.SurgeryHQFT

end
