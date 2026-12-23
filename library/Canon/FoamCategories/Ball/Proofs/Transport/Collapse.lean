/-
Segments to the rim of a disc, stretched over arcs to a larger rim.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.Annulus
import Canon.FoamCategories.Ball.Proofs.RoundMoves.StubPiece
import Canon.Lemmas.FloerLinks.Adapted.GluedChart
import Canon.Lemmas.FloerLinks.Adapted.Proofs.ChartCorrection
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RimPoints
import Canon.Lemmas.Jordan.ArcChain

/-!
# The collapse of an annulus along arcs

Segments lead from a small disc to the rim of a round disc, and disjoint arcs lead on from their
ends through the annulus to the rim of a larger concentric disc.  A homeomorphism of the plane
that fixes the small disc, and so ends an isotopy, takes the middle disc onto the large one, each
segment onto itself with its arc, and is a given map on the rim, if that map takes the ends of the
segments to those of the arcs.  A drawing in the middle disc thus becomes one in the large disc.

## Main results

* `FloerLinks.LocalMaps.exists_planeIsotopy_of_eqOn_disc`: what fixes a disc ends an isotopy.
* `FloerLinks.LocalMaps.exists_collapse`: **the collapse.**
-/

open Set Filter Topology FoamCat
open AffineMap (lineMap)
open Canon (circlePlanePoint)
open FloerLinks.MorseFlat FloerLinks.Adapted
open FloerLinks.RoundMoves (exists_exit radialEnd radialEnd_mem exists_radialEnd_eq
  exists_homeomorph_radial segment_subset_union_of_mem)

noncomputable section

namespace FloerLinks.LocalMaps

variable {o : ℝ × ℝ} {κ ρ₀ ρ : ℝ}

/-- **A homeomorphism that fixes a round disc ends an isotopy of the plane**: seen ever larger
from the centre of the disc it tends to the identity. -/
theorem exists_planeIsotopy_of_eqOn_disc (hκ : 0 < κ) (F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hF : EqOn F id (roundDisc o κ)) : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = F x := by
  classical
  let S : ∀ t : ℝ, t ≠ 0 → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun t ht =>
    ((Homeomorph.addRight (-o)).trans (Homeomorph.smulOfNeZero t ht)).trans (Homeomorph.addLeft o)
  let A : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun t =>
    if ht : t = 0 then Homeomorph.refl _ else ((S t ht).trans F).trans (S t ht).symm
  have hA : ∀ t x, A t x = if t = 0 then x else o + t⁻¹ • (F (o + t • (x - o)) - o) := by
    intro t x
    by_cases ht : t = 0
    · simp [A, ht]
    · simp only [A, dif_neg ht, if_neg ht, Homeomorph.trans_apply]
      rw [Homeomorph.symm_apply_eq]
      simp [S, ← sub_eq_add_neg, smul_smul, ht]
  refine ⟨⟨A, ?_, fun x => by simp [hA]⟩, fun x => ?_⟩
  · refine continuous_iff_continuousAt.2 fun ⟨t, z⟩ => ?_
    by_cases ht : t = 0
    · subst ht
      refine continuousAt_snd.congr ?_
      have hc : Continuous fun p : ℝ × ℝ × ℝ => o + p.1 • (p.2 - o) := by fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds (show o + (0 : ℝ) • (z - o) ∈ interior (roundDisc o κ) from
          lt_mem_interior (by simpa using pow_pos hκ 2)))] with p hp
      show p.2 = A p.1 p.2
      rw [hA]
      split_ifs with h
      · rfl
      · rw [hF (interior_subset hp), id, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h,
          one_smul, add_sub_cancel]
    · refine ContinuousAt.congr (f := fun p : ℝ × ℝ × ℝ =>
        o + p.1⁻¹ • (F (o + p.1 • (p.2 - o)) - o)) ?_ ?_
      · exact continuousAt_const.add ((continuousAt_fst.inv₀ ht).smul
          ((F.continuous.continuousAt.comp (by fun_prop)).sub continuousAt_const))
      · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (isOpen_compl_singleton.mem_nhds (show t ∈ ({0}ᶜ : Set ℝ) from ht))] with p hp
        rw [hA, if_neg (show p.1 ≠ 0 from hp)]
  · show A 1 x = F x
    simp [hA]

/-- **Segments carried onto arcs.**  Between a small disc and two larger ones a homeomorphism
fixing the small one takes segments to the rim of the one onto arcs to the rim of the other. -/
theorem exists_arcMap {ι : Type} [Finite ι] (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ) (hκ₀ : 0 < κ)
    (hκ : κ < ρ₀) (htwo : ∃ i j : ι, i ≠ j) {p q z : ι → ℝ × ℝ} {L : ι → Set (ℝ × ℝ)}
    (hp : ∀ i, p i ∈ frontier (roundDisc o κ)) (hinj : Function.Injective p)
    (hq : ∀ i, q i ∈ frontier (roundDisc o ρ₀))
    (hseg : ∀ i, segment ℝ (p i) (q i) ⊆
      interior (roundDisc o ρ₀) \ roundDisc o κ ∪ {p i, q i})
    (hsegd : ∀ i j, i ≠ j → Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j)))
    (hz : ∀ i, z i ∈ frontier (roundDisc o ρ)) (hL : ∀ i, Jordan.IsArc (L i) (p i) (z i))
    (hLV : ∀ i, L i ⊆ interior (roundDisc o ρ) \ roundDisc o κ ∪ {p i, z i})
    (hLd : ∀ i j, i ≠ j → Disjoint (L i) (L j)) :
    ∃ F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), EqOn F id (roundDisc o κ) ∧
      F '' roundDisc o ρ₀ = roundDisc o ρ ∧ ∀ i, F '' segment ℝ (p i) (q i) = L i := by
  classical
  have hρ' : 0 < ρ := hρ₀.trans_le hρ
  have hsub : ∀ R, κ < R → roundDisc o κ ⊆ interior (roundDisc o R) := fun R hR x hx =>
    lt_mem_interior (lt_of_le_of_lt hx (pow_lt_pow_left₀ hR hκ₀.le two_ne_zero))
  have ho : o ∈ interior (roundDisc o κ) := lt_mem_interior (by simpa using pow_pos hκ₀ 2)
  have hne : ∀ i, p i ≠ o := fun i h => (hp i).2 (h.symm ▸ ho)
  have hlt : ∀ i, discFun o ρ₀ (p i) < 0 := fun i => (mem_interior_iff_discFun hρ₀.ne').1
    (hsub ρ₀ hκ ((isCompact_roundDisc o κ).isClosed.frontier_subset (hp i)))
  have hw : ∀ i, radialEnd o ρ₀ (p i) ∈ frontier (roundDisc o ρ₀) := fun i =>
    (mem_frontier_iff_discFun hρ₀.ne').2 (radialEnd_mem (hne i))
  have hray : ∀ i, p i ∈ segment ℝ o (radialEnd o ρ₀ (p i)) := fun i => by
    obtain ⟨τ, hτ, e⟩ := exists_radialEnd_eq (hlt i) hρ₀ (hne i)
    have hτ0 : τ ≠ 0 := (one_pos.trans hτ).ne'
    rw [segment_eq_image_lineMap, e]
    exact ⟨τ⁻¹, ⟨inv_nonneg.2 (one_pos.trans hτ).le, inv_le_one_of_one_le₀ hτ.le⟩, by
      simp [AffineMap.lineMap_apply, smul_smul, hτ0]⟩
  have hpq : ∀ i, p i ≠ q i := fun i h =>
    (hq i).2 (h ▸ hsub ρ₀ hκ ((isCompact_roundDisc o κ).isClosed.frontier_subset (hp i)))
  let Ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := ((Homeomorph.addRight (-o)).trans
    (Homeomorph.smulOfNeZero (ρ / ρ₀) (div_pos hρ' hρ₀).ne')).trans (Homeomorph.addLeft o)
  have hΨ : Ψ '' roundDisc o ρ₀ = roundDisc o ρ := by
    have hd : ∀ x, discFun o ρ (Ψ x) = (ρ / ρ₀) ^ 2 * discFun o ρ₀ x := fun x => by
      simp only [discFun, Ψ, Homeomorph.trans_apply, Homeomorph.coe_addRight,
        Homeomorph.smulOfNeZero_apply, Homeomorph.coe_addLeft, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg]
      field_simp
      ring
    ext y
    obtain ⟨x, rfl⟩ := Ψ.surjective y
    rw [Ψ.injective.mem_set_image, mem_roundDisc_iff_discFun, mem_roundDisc_iff_discFun, hd]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _),
      fun h => nonpos_of_mul_nonpos_right h (by positivity)⟩
  obtain ⟨k₁, hk₁, hk₁U, hk₁S⟩ := exists_homeomorph_radial (isCompact_roundDisc o κ)
    (strictConvex_roundDisc o κ).convex ho (hsub ρ₀ hκ) (Homeomorph.refl _)
    (by simpa using hsub ρ₀ hκ) htwo hp hinj hw hray
    (L := fun i => segment ℝ (p i) (q i)) (z := q)
    (fun i => Jordan.isArc_segment (hpq i)) (by simpa using hq) (by simpa using hseg) hsegd
  obtain ⟨k₂, hk₂, hk₂U, hk₂S⟩ := exists_homeomorph_radial (isCompact_roundDisc o κ)
    (strictConvex_roundDisc o κ).convex ho (hsub ρ₀ hκ) Ψ
    (by rw [hΨ]; exact hsub ρ (hκ.trans_le hρ)) htwo hp hinj hw hray hL
    (by rw [hΨ]; exact hz) (by rw [hΨ]; exact hLV) hLd
  have hfix : EqOn k₁.symm id (roundDisc o κ) := fun x hx => k₁.symm_apply_eq.2 (hk₁ hx).symm
  refine ⟨k₁.symm.trans k₂, fun x hx => ?_, ?_, fun i => ?_⟩
  · rw [Homeomorph.trans_apply, hfix hx]
    exact hk₂ hx
  · rw [show ⇑(k₁.symm.trans k₂) = ⇑k₂ ∘ ⇑k₁.symm from rfl, image_comp,
      show k₁.symm '' roundDisc o ρ₀ = roundDisc o ρ₀ from ?_, hk₂U, hΨ]
    conv_lhs => rw [show roundDisc o ρ₀ = k₁ '' roundDisc o ρ₀ by simpa using hk₁U.symm]
    rw [← image_comp, show ⇑k₁.symm ∘ ⇑k₁ = id from funext k₁.symm_apply_apply, image_id]
  · rw [show ⇑(k₁.symm.trans k₂) = ⇑k₂ ∘ ⇑k₁.symm from rfl, image_comp, ← hk₁S i,
      ← image_comp k₁.symm, show ⇑k₁.symm ∘ ⇑k₁ = id from funext k₁.symm_apply_apply, image_id,
      hk₂S i]

/-- **The collapse.**  A homeomorphism fixing a small disc takes the middle disc onto the large
one with a given map on the rim, and segments to the rim onto themselves with their arcs. -/
theorem exists_collapse {ι : Type} [Finite ι] (hρ₀ : 0 < ρ₀) (hρ : ρ₀ < ρ) (hκ₀ : 0 < κ)
    (hκ : κ < ρ₀) {a q : ι → ℝ × ℝ} (ha : ∀ i, a i ∈ interior (roundDisc o κ))
    (hq : ∀ i, q i ∈ frontier (roundDisc o ρ₀)) (hinj : Function.Injective q)
    (hmeet : ∀ i j, i ≠ j →
      segment ℝ (a i) (q i) ∩ segment ℝ (a j) (q j) ⊆ interior (roundDisc o κ))
    {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hφ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = φ x)
    (hφU : φ '' roundDisc o ρ₀ = roundDisc o ρ) {P : ι → Set (ℝ × ℝ)}
    (hP : ∀ i, Jordan.IsArc (P i) (q i) (φ (q i)))
    (hPsub : ∀ i, P i ⊆ interior (roundDisc o ρ) \ roundDisc o ρ₀ ∪ {q i, φ (q i)})
    (hPdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hpair : ∀ i : ι, ∃ j, j ≠ i) :
    ∃ F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), EqOn F id (roundDisc o κ) ∧
      (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = F x) ∧
      F '' roundDisc o ρ₀ = roundDisc o ρ ∧ EqOn F φ (frontier (roundDisc o ρ₀)) ∧
      ∀ i, F '' segment ℝ (a i) (q i) = segment ℝ (a i) (q i) ∪ P i := by
  classical
  have hρ' : 0 < ρ := hρ₀.trans hρ
  set Q := roundDisc o κ with hQdef
  set U₀ := roundDisc o ρ₀ with hU₀
  have hQc : IsCompact Q := isCompact_roundDisc o κ
  have hsc₀ : StrictConvex ℝ U₀ := strictConvex_roundDisc o ρ₀
  have hQU : Q ⊆ interior U₀ := fun x hx =>
    lt_mem_interior (lt_of_le_of_lt hx (pow_lt_pow_left₀ hκ hκ₀.le two_ne_zero))
  have hU₀U : U₀ ⊆ interior (roundDisc o ρ) := fun x hx =>
    lt_mem_interior (lt_of_le_of_lt hx (pow_lt_pow_left₀ hρ hρ₀.le two_ne_zero))
  have hqQ : ∀ i, q i ∉ Q := fun i h => (hq i).2 (hQU h)
  have hqU : ∀ i, q i ∈ U₀ := fun i => (isCompact_roundDisc o ρ₀).isClosed.frontier_subset (hq i)
  have hφz : ∀ i, φ (q i) ∈ frontier (roundDisc o ρ) := fun i => by
    rw [← hφU, ← φ.image_frontier]
    exact mem_image_of_mem φ (hq i)
  have hφnot : ∀ i, φ (q i) ∉ U₀ := fun i h => (hφz i).2 (hU₀U h)
  -- where the segments leave the small disc
  choose t ht htfr htin htout using fun i =>
    exists_exit hQc (strictConvex_roundDisc o κ).convex (ha i) (hqQ i)
  set p : ι → ℝ × ℝ := fun i => lineMap (a i) (q i) (t i) with hp
  have hpseg : ∀ i, p i ∈ segment ℝ (a i) (q i) := fun i =>
    segment_eq_image_lineMap ℝ (a i) (q i) ▸ mem_image_of_mem _ (Ioo_subset_Icc_self (ht i))
  have hpQ : ∀ i, p i ∈ Q := fun i => hQc.isClosed.frontier_subset (htfr i)
  have hsplit : ∀ i, segment ℝ (p i) (q i) ⊆ segment ℝ (a i) (q i) :=
    fun i => (convex_segment _ _).segment_subset (hpseg i) (right_mem_segment ℝ _ _)
  have hout : ∀ i, ∀ x ∈ segment ℝ (p i) (q i), x = p i ∨ x ∉ Q := fun i x hx => by
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    rcases hs.1.eq_or_lt with rfl | hs'
    · exact .inl (AffineMap.lineMap_apply_zero _ _)
    · have e : lineMap (p i) (q i) s = lineMap (a i) (q i) (t i + s * (1 - t i)) := by
        simp only [hp, AffineMap.lineMap_apply_module]
        module
      rw [e]
      exact .inr (htout i _ ⟨by nlinarith [(ht i).2], by nlinarith [(ht i).2, hs.2]⟩)
  have hin₀ : ∀ i, segment ℝ (p i) (q i) ⊆ interior U₀ \ Q ∪ {p i, q i} := fun i x hx => by
    by_cases hxe : x ∈ ({p i, q i} : Set (ℝ × ℝ))
    · exact .inr hxe
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxe
    refine .inl ⟨?_, (hout i x hx).resolve_left hxe.1⟩
    exact hsc₀.openSegment_subset (interior_subset (hQU (hpQ i)))
      (hqU i) (fun h : p i = q i => hqQ i (h ▸ hpQ i))
      (mem_openSegment_of_ne_left_right (Ne.symm hxe.1) (Ne.symm hxe.2) hx)
  have hsegd : ∀ i j, i ≠ j → Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j)) :=
    fun i j hij => disjoint_left.2 fun x hx hx' => by
      have h := hmeet i j hij ⟨hsplit i hx, hsplit j hx'⟩
      rcases hout i x hx with rfl | h'
      exacts [(htfr i).2 h, h' (interior_subset h)]
  have hpinj : Function.Injective p := fun i j h => by
    by_contra hij
    exact disjoint_left.1 (hsegd i j hij) (left_mem_segment ℝ _ _)
      (h ▸ left_mem_segment ℝ (p j) (q j))
  have hPQ : ∀ i, ∀ x ∈ P i, x ∈ U₀ → x = q i := fun i x hx hxU => by
    rcases hPsub i hx with ⟨-, h⟩ | rfl | rfl
    exacts [absurd hxU h, rfl, absurd hxU (hφnot i)]
  have hjoin : ∀ i, segment ℝ (p i) (q i) ∩ P i = {q i} := fun i => Subset.antisymm
    (fun x hx => hPQ i x hx.2 (hsc₀.convex.segment_subset
      (interior_subset (hQU (hpQ i))) (hqU i) hx.1))
    (singleton_subset_iff.2 ⟨right_mem_segment ℝ _ _, (hP i).left_mem⟩)
  set L : ι → Set (ℝ × ℝ) := fun i => segment ℝ (p i) (q i) ∪ P i with hL
  have hLarc : ∀ i, Jordan.IsArc (L i) (p i) (φ (q i)) := fun i =>
    (Jordan.isArc_segment fun h : p i = q i => hqQ i (h ▸ (hpQ i : p i ∈ Q))).union
      (hP i) (hjoin i)
  have hLV : ∀ i, L i ⊆ interior (roundDisc o ρ) \ Q ∪ {p i, φ (q i)} := fun i x hx => by
    rcases hx with hx | hx
    · rcases hout i x hx with rfl | h'
      · exact .inr (.inl rfl)
      · exact .inl ⟨hU₀U (hsc₀.convex.segment_subset
          (interior_subset (hQU (hpQ i))) (hqU i) hx), h'⟩
    · rcases hPsub i hx with ⟨h₁, h₂⟩ | rfl | rfl
      exacts [.inl ⟨h₁, fun h => h₂ (interior_subset (hQU h))⟩,
        .inl ⟨hU₀U (hqU i), hqQ i⟩, .inr (.inr rfl)]
  have hqseg : ∀ i j, q i ∈ segment ℝ (p j) (q j) → i = j := fun i j h => by
    rcases hin₀ j h with ⟨h₁, -⟩ | h₁ | h₁
    · exact absurd h₁ (hq i).2
    · exact absurd (h₁.symm ▸ hpQ j) (hqQ i)
    · exact hinj h₁
  have hsegU : ∀ i, ∀ x ∈ segment ℝ (p i) (q i), x ∈ U₀ := fun i x hx =>
    hsc₀.convex.segment_subset
      (interior_subset (hQU (hpQ i))) (hqU i) hx
  have hLd : ∀ i j, i ≠ j → Disjoint (L i) (L j) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro x (hx | hx) (hx' | hx')
    · exact disjoint_left.1 (hsegd i j hij) hx hx'
    · obtain rfl := hPQ j x hx' (hsegU i x hx)
      exact hij (hqseg j i hx).symm
    · obtain rfl := hPQ i x hx (hsegU j x hx')
      exact hij (hqseg i j hx')
    · exact disjoint_left.1 (hPdisj i j hij) hx hx'
  -- the map before it is corrected
  obtain ⟨F, hFQ, hFU, hFL⟩ : ∃ F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), EqOn F id Q ∧
      F '' U₀ = roundDisc o ρ ∧ ∀ i, F '' segment ℝ (p i) (q i) = L i := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · -- without segments: two diameters' ends serve
      let d : Bool → ℝ → ℝ × ℝ := fun b R => (o.1 + (bif b then R else -R), o.2)
      have hd : ∀ b R, 0 < R → d b R ∈ frontier (roundDisc o R) := fun b R hR =>
        (mem_frontier_iff_discFun hR.ne').2 (by cases b <;> simp [discFun, d])
      have hdi : ∀ R, 0 < R → Function.Injective fun b => d b R := fun R hR b b' h => by
        cases b <;> cases b' <;> simp [d] at h <;> first | rfl | linarith
      have hdseg : ∀ b R, κ < R → segment ℝ (d b κ) (d b R) ⊆
          interior (roundDisc o R) \ roundDisc o κ ∪ {d b κ, d b R} := fun b R hR x hx => by
        rw [segment_eq_image_lineMap] at hx
        obtain ⟨s, hs, rfl⟩ := hx
        rcases hs.1.eq_or_lt with rfl | hs0
        · exact .inr (.inl (AffineMap.lineMap_apply_zero _ _))
        rcases hs.2.eq_or_lt with rfl | hs1
        · exact .inr (.inr (AffineMap.lineMap_apply_one _ _))
        refine .inl ⟨lt_mem_interior ?_, fun h => ?_⟩
        · cases b <;> simp [d, AffineMap.lineMap_apply_module] <;>
            nlinarith [mul_pos hs0 (sub_pos.2 hR), mul_pos (sub_pos.2 hs1) (sub_pos.2 hR)]
        · revert h
          cases b <;> simp [d, roundDisc, AffineMap.lineMap_apply_module] <;>
            nlinarith [mul_pos hs0 (sub_pos.2 hR)]
      have hdd : ∀ b b' R, κ < R → b ≠ b' →
          Disjoint (segment ℝ (d b κ) (d b R)) (segment ℝ (d b' κ) (d b' R)) :=
        fun b b' R hR hbb => disjoint_left.2 fun x hx hx' => by
          rw [segment_eq_image_lineMap] at hx hx'
          obtain ⟨s, hs, rfl⟩ := hx
          obtain ⟨s', hs', he⟩ := hx'
          have h := congrArg Prod.fst he
          cases b <;> cases b' <;>
            simp [d, AffineMap.lineMap_apply_module] at h hbb <;>
            nlinarith [mul_nonneg hs.1 (sub_pos.2 hR).le, mul_nonneg hs'.1 (sub_pos.2 hR).le]
      obtain ⟨F, hFQ, hFU, -⟩ := exists_arcMap (ι := Bool) hρ₀ hρ.le hκ₀ hκ
        ⟨false, true, by simp⟩ (fun b => hd b κ hκ₀) (hdi κ hκ₀) (fun b => hd b ρ₀ hρ₀)
        (fun b => hdseg b ρ₀ hκ) (fun b b' => hdd b b' ρ₀ hκ) (fun b => hd b ρ hρ')
        (fun b => Jordan.isArc_segment fun h =>
          (hd b ρ hρ').2 (h ▸ hU₀U (interior_subset (hQU
            (hQc.isClosed.frontier_subset (hd b κ hκ₀))))))
        (fun b => hdseg b ρ (hκ.trans hρ)) (fun b b' => hdd b b' ρ (hκ.trans hρ))
      exact ⟨F, hFQ, hFU, isEmptyElim⟩
    · obtain ⟨j, hj⟩ := hpair i₀
      exact exists_arcMap hρ₀ hρ.le hκ₀ hκ ⟨i₀, j, hj.symm⟩ htfr hpinj hq hin₀ hsegd hφz hLarc
        hLV hLd
  have hFiso := exists_planeIsotopy_of_eqOn_disc hκ₀ F hFQ
  have hFfr : F '' frontier U₀ = frontier (roundDisc o ρ) := by rw [F.image_frontier, hFU]
  have hFq : ∀ i, F (q i) = φ (q i) := fun i => by
    have h₁ : F (q i) ∈ L i := hFL i ▸ mem_image_of_mem F (right_mem_segment ℝ _ _)
    have h₂ : F (q i) ∈ frontier (roundDisc o ρ) := hFfr.subset (mem_image_of_mem F (hq i))
    rcases hLV i h₁ with ⟨h, -⟩ | h | h
    · exact absurd h h₂.2
    · exact absurd (h ▸ hU₀U (interior_subset (hQU (hpQ i)))) h₂.2
    · exact h
  -- the correction along the rim
  choose θ hθ using fun i => exists_angle hρ₀ ((mem_frontier_iff_discFun hρ₀.ne').1 (hq i))
  have haU : ∀ i, a i ∈ interior U₀ := fun i => hQU (interior_subset (ha i))
  obtain ⟨ε, hε, hbound⟩ := exists_rimBound hρ₀ a q (fun i h => hqQ i (h ▸ interior_subset (ha i)))
    fun i s hs => ((mem_interior_iff_discFun hρ₀.ne').1
      (hsc₀.openSegment_subset (interior_subset (haU i)) (hqU i)
        (fun h => hqQ i (h ▸ interior_subset (ha i)))
        (lineMap_mem_openSegment ℝ _ _ hs))).ne
  obtain ⟨K, hKiso, hKφ, hKS, hKU⟩ := exists_chartCorrection hFiso hφ hρ₀ hρ' hFU hφU θ
    (fun i => by rw [hθ, hFq]) (S := (⋃ i, segment ℝ (a i) (q i)) ∪ Q)
    (lt_min hε (sub_pos.2 hκ)) fun x hx => by
      rcases hx with hx | hx
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        rcases hbound i x hi with h | ⟨w, hw, hw0, h⟩
        · exact .inl ((min_le_left _ _).trans h)
        · rcases hw with rfl | rfl
          · exact absurd hw0 ((mem_interior_iff_discFun hρ₀.ne').1 (haU i)).ne
          · exact .inr ⟨i, (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
              (hθ i ▸ h)⟩
      · refine .inl ((min_le_right _ _).trans (le_trans ?_ (le_abs_self _)))
        have := (Real.sqrt_le_sqrt (show _ ≤ κ ^ 2 from hx)).trans_eq (Real.sqrt_sq hκ₀.le)
        linarith
  have hKQ : EqOn (K.trans F) id Q := fun x hx => by
    rw [Homeomorph.trans_apply, hKS x (.inr hx)]
    exact hFQ hx
  refine ⟨K.trans F, hKQ, exists_planeIsotopy_trans hKiso hFiso, ?_, hKφ, fun i => ?_⟩
  · rw [show ⇑(K.trans F) = ⇑F ∘ ⇑K from rfl, image_comp, hKU, hFU]
  · have hcover : segment ℝ (a i) (q i) = segment ℝ (a i) (p i) ∪ segment ℝ (p i) (q i) :=
      Subset.antisymm (segment_subset_union_of_mem (hpseg i))
        (union_subset ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (hpseg i))
          (hsplit i))
    have hFS : (K.trans F) '' segment ℝ (p i) (q i) = L i := by
      rw [← hFL i]
      exact image_congr fun x hx => congrArg F (hKS x (.inl (mem_iUnion.2 ⟨i, hsplit i hx⟩)))
    have hin : segment ℝ (a i) (p i) ⊆ Q := (strictConvex_roundDisc o κ).convex.segment_subset
      (interior_subset (ha i)) (hpQ i)
    rw [hcover, image_union, hFS, (hKQ.mono hin).image_eq, image_id, union_assoc]

end FloerLinks.LocalMaps

end
