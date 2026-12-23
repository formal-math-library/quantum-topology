/-
The cobordism of the handles depends only on the germs of the tubes.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.ExtensionIso
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleModel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeChange

/-!
# Handles depend on the germs of the tubes

If diffeomorphisms of the two ends carry thin tubes of one surgery to thin tubes of another,
possibly with circles or discs conjugated, and commute with the exterior maps, then fillings
extended by the two handle cobordisms are isomorphic over them.

## Main results

* `BordismPresentation.Signature.IsHandleModel.nonempty_iso_extend_of_germ`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Canon (IsFramedSurgeryGluing coreCircle circleDir circleDir_coe exchangeCircles)
open Canon.Link (discFlip)
open Canon.RokhlinTrace (handleTube)

noncomputable section

namespace BordismPresentation.Signature

open BordismB

/-- The identity or the conjugation of the circle. -/
def circleFlip (a : Bool) (z : Circle) : Circle := if a then z⁻¹ else z

/-- On numbers the flip of the circle is that of the plane. -/
theorem coe_circleFlip (a : Bool) (z : Circle) : (circleFlip a z : ℂ) = discFlip a z := by
  cases a <;> simp [circleFlip, discFlip, ← Circle.coe_inv_eq_conj]

/-- The flip of the plane keeps norms. -/
theorem norm_discFlip (a : Bool) (x : ℂ) : ‖discFlip a x‖ = ‖x‖ := by
  cases a <;> simp [discFlip]

/-- The flip of the plane commutes with real factors. -/
theorem discFlip_ofReal_mul (a : Bool) (r : ℝ) (x : ℂ) :
    discFlip a ((r : ℂ) * x) = (r : ℂ) * discFlip a x := by
  cases a <;> simp [discFlip]

/-- The direction commutes with the flips. -/
theorem circleDir_discFlip (a : Bool) {x : ℂ} (hx : x ≠ 0) :
    circleDir (discFlip a x) = circleFlip a (circleDir x) := by
  refine Subtype.ext ?_
  rw [coe_circleFlip, circleDir_coe (by simpa using hx), circleDir_coe hx, norm_discFlip,
    ← Complex.ofReal_inv, discFlip_ofReal_mul]

/-- The tube point and height of a flipped point of a handle. -/
theorem handleTube_discFlip (a b : Bool) {x : ℂ × ℂ} (hx : x.1 ≠ 0) :
    handleTube (discFlip a x.1, discFlip b x.2) =
      ((circleFlip a (handleTube x).1.1, discFlip b (handleTube x).1.2), (handleTube x).2) := by
  simp [handleTube, norm_discFlip, circleDir_discFlip a hx, discFlip_ofReal_mul]

/-- The exchange of the circles commutes with the flips. -/
theorem exchangeCircles_flip (a b : Bool) {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    exchangeCircles (circleFlip a q.1, discFlip b q.2) =
      (circleFlip b (exchangeCircles q).1, discFlip a (exchangeCircles q).2) := by
  simp only [exchangeCircles, norm_discFlip, discFlip_ofReal_mul, coe_circleFlip, Prod.mk.injEq,
    and_true]
  rw [exp_arg_eq_circleDir (by simpa using hq), exp_arg_eq_circleDir hq, circleDir_discFlip b hq]

/-- The tube point at a height is a local diffeomorphism of a handle off its cocore. -/
theorem isLocalDiffeomorphAt_tubeHeight {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y}
    (hτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) {x : ℂ × ℂ} (hx : x.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun x => ((handleTube x).2, τ (handleTube x).1)) x := by
  have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ∞ handleTube x :=
    ⟨Canon.RokhlinTrace.handleChart, hx, fun _ _ => rfl⟩
  exact (h₁.comp _ _ ((hτ _).prodMap
    ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph (handleTube x).2))).comp _ _
      ((Diffeomorph.prodComm (𝓡 3) 𝓘(ℝ) Y ℝ ∞).isLocalDiffeomorph _)

namespace IsHandleModel

variable {ρ : ℝ → ℝ} {N N' N₁ N₁' : ClosedOrientedManifold 3} {ι ι₁ : Type*}
  {τ : ι → Circle × ℂ → N.carrier} {σ : ι → Circle × ℂ → N'.carrier}
  {ψ : N.carrier → N'.carrier} {H : EndCobordism N N'} {left : ℝ × N.carrier → H.carrier}
  {handle : ι → ℂ × ℂ → H.carrier}
  {τ₁ : ι₁ → Circle × ℂ → N₁.carrier} {σ₁ : ι₁ → Circle × ℂ → N₁'.carrier}
  {ψ₁ : N₁.carrier → N₁'.carrier} {H₁ : EndCobordism N₁ N₁'}
  {left₁ : ℝ × N₁.carrier → H₁.carrier} {handle₁ : ι₁ → ℂ × ℂ → H₁.carrier}

/-- **Handles depend on the germs of the tubes alone.** -/
theorem nonempty_iso_extend_of_germ [Nonempty N.carrier] [Nonempty N'.carrier]
    [Nonempty N₁.carrier] (hH : IsHandleModel ρ τ σ ψ H left handle)
    (hH₁ : IsHandleModel ρ τ₁ σ₁ ψ₁ H₁ left₁ handle₁) (A : Filling N)
    (Φ : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N₁.carrier) (hΦ : N.orientation.Preserves N₁.orientation Φ)
    (f : N'.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N₁'.carrier)
    (hf : N'.orientation.Preserves N₁'.orientation f) (e : ι ≃ ι₁) (a b : ι → Bool) {δ : ℝ}
    (hδ : 0 < δ) (hgerm : ∀ i (q : Circle × ℂ), ‖q.2‖ < δ →
      Φ (τ i q) = τ₁ (e i) (circleFlip (a i) q.1, discFlip (b i) q.2))
    (hψ : ∀ p, p ∉ (⋃ i, coreCircle (τ i)) → f (ψ p) = ψ₁ (Φ p)) :
    Nonempty (Filling.Iso ((A.map Φ hΦ).extend H₁) ((A.extend H).map f hf)) := by
  classical
  have g := hH.gluing
  have g₁ := hH₁.gluing
  have hflip : ∀ (c : Bool) (z : Circle), circleFlip c (circleFlip c z) = z := fun c z => by
    cases c <;> simp [circleFlip]
  have hmem : ∀ p, Φ p ∈ (⋃ j, coreCircle (τ₁ j)) ↔ p ∈ ⋃ i, coreCircle (τ i) := fun p => by
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨j, z, hz⟩ := mem_iUnion.1 hp
      obtain ⟨i, rfl⟩ := e.surjective j
      refine mem_iUnion.2 ⟨i, circleFlip (a i) z, Φ.injective ?_⟩
      show Φ (τ i (circleFlip (a i) z, 0)) = Φ p
      rw [hgerm i _ (by simpa using hδ)]
      simpa [hflip] using hz
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hp
      refine mem_iUnion.2 ⟨e i, circleFlip (a i) z, ?_⟩
      rw [hgerm i _ (by simpa using hδ), map_zero]
  have hσ : ∀ i (z : Circle), f (σ i (z, 0)) = σ₁ (e i) (circleFlip (b i) z, 0) := fun i z => by
    have hc : Continuous fun w : ℝ => f (σ i (z, (w : ℂ))) := f.continuous.comp
      ((g.newTube_isOpenEmbedding i).continuous.comp
        (continuous_const.prodMk Complex.continuous_ofReal))
    have hc₁ : Continuous fun w : ℝ => σ₁ (e i) (circleFlip (b i) z, discFlip (a i) (w : ℂ)) :=
      (g₁.newTube_isOpenEmbedding (e i)).continuous.comp
        (continuous_const.prodMk ((discFlip (a i)).continuous.comp Complex.continuous_ofReal))
    have heq : (fun w : ℝ => f (σ i (z, (w : ℂ)))) =ᶠ[𝓝[>] 0]
        fun w => σ₁ (e i) (circleFlip (b i) z, discFlip (a i) (w : ℂ)) := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with w hw
      have hw0 : ((z, (w : ℂ)) : Circle × ℂ).2 ≠ 0 := Complex.ofReal_ne_zero.2 hw.1.ne'
      have hn : ‖(exchangeCircles (z, (w : ℂ))).2‖ < δ := by
        rw [Canon.norm_exchangeCircles_snd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw.1]
        exact hw.2
      have hne : τ i (exchangeCircles (z, (w : ℂ))) ∉ ⋃ j, coreCircle (τ j) := fun hm => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact g.notMem_core i j (Canon.exchangeCircles_snd_ne_zero hw0) hj
      have hw1 : ((circleFlip (b i) z, discFlip (a i) (w : ℂ)) : Circle × ℂ).2 ≠ 0 := by
        simpa using hw.1.ne'
      rw [g.newTube_eq i hw0, hψ _ hne, hgerm i _ hn, g₁.newTube_eq (e i) hw1,
        exchangeCircles_flip (b i) (a i) hw0]
    simpa using tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      ((hc₁.tendsto 0).mono_left nhdsWithin_le_nhds) heq
  let fL : ℝ × N.carrier → H₁.carrier := fun q => left₁ (q.1, Φ q.2)
  let P : ι → (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := fun i => (discFlip (a i)).prodCongr (discFlip (b i))
  let fH : ι → ℂ × ℂ → H₁.carrier := fun i x =>
    if ‖x.1‖ * ‖x.2‖ < δ then handle₁ (e i) (P i x)
    else fL ((handleTube x).2, τ i (handleTube x).1)
  have hin : ∀ i (x : ℂ × ℂ), ‖x.1‖ * ‖x.2‖ < δ → fH i x = handle₁ (e i) (P i x) :=
    fun i x h => if_pos h
  have hcompat : ∀ i (x : ℂ × ℂ), x.1 ≠ 0 → x.2 ≠ 0 →
      fH i x = fL ((handleTube x).2, τ i (handleTube x).1) := fun i x h1 h2 => by
    simp only [fH]
    split_ifs with h
    · rw [hH₁.handle_eq_left (e i) _ (by simpa [P] using h1) (by simpa [P] using h2)]
      show left₁ ((handleTube (discFlip (a i) x.1, discFlip (b i) x.2)).2,
        τ₁ (e i) (handleTube (discFlip (a i) x.1, discFlip (b i) x.2)).1) = _
      rw [handleTube_discFlip _ _ h1]
      simp only [fL]
      rw [hgerm i _ (by simpa [handleTube] using h)]
    · rfl
  have hLd : ∀ v p, p ∉ (⋃ i, coreCircle (τ i)) →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ fL (v, p) := fun v p hp =>
    IsLocalDiffeomorphAt.comp (𝓡 4) H₁.carrier
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr Φ).isLocalDiffeomorph (v, p))
      (hH₁.isLocalDiffeomorphAt_left v (Φ p) fun hm => hp ((hmem p).1 hm))
  have hHd : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (fH i) := fun i x => by
    by_cases h : ‖x.1‖ * ‖x.2‖ < δ
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (((P i).toDiffeomorph.isLocalDiffeomorph x).comp _ _
          (hH₁.isLocalDiffeomorph_handle (e i) _)) ?_
      filter_upwards [(isOpen_lt (continuous_fst.norm.mul continuous_snd.norm)
        continuous_const).mem_nhds h] with y hy using (hin i y hy).symm
    · have h1 : x.1 ≠ 0 := fun h0 => h (by simpa [h0] using hδ)
      have h2 : x.2 ≠ 0 := fun h0 => h (by simpa [h0] using hδ)
      have hne : τ i (handleTube x).1 ∉ ⋃ j, coreCircle (τ j) := fun hm => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact g.notMem_core i j (mul_ne_zero (by simpa using h1) h2) hj
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((isLocalDiffeomorphAt_tubeHeight (g.link.tube i).isLocalDiffeomorph h1).comp _ _
          (hLd _ _ hne)) ?_
      filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds h1,
        (isOpen_ne.preimage continuous_snd).mem_nhds h2] with y hy1 hy2
      exact (hcompat i y hy1 hy2).symm
  obtain ⟨G, hGl, hGh, hGd, hGp, hGi⟩ := hH.exists_desc H₁.orientation fL fH hcompat hLd hHd
    fun v p hp => (hH₁.preservesAt_left v (Φ p) fun hm => hp ((hmem p).1 hm)).comp
      (f := Prod.map id Φ) (Manifold.Orientation.Preserves.prodMap
        (fun t => Manifold.lineOrientation.preservesAt_id t)
        hΦ mdifferentiable_id (Φ.mdifferentiable (by simp)) (v, p))
      ((hH₁.isLocalDiffeomorphAt_left v (Φ p) fun hm => hp ((hmem p).1 hm)).mdifferentiableAt
        (by simp))
      (((contMDiff_id.prodMap Φ.contMDiff) (v, p)).mdifferentiableAt (by simp))
  have haxis : ∀ i (x : ℂ × ℂ), (x.1 = 0 ∨ x.2 = 0) →
      fH i x = handle₁ (e i) (P i x) ∧ ((P i x).1 = 0 ∨ (P i x).2 = 0) := fun i x hx =>
    ⟨hin i x (by rcases hx with h | h <;> simpa [h] using hδ), by simpa [P] using hx⟩
  have hinj : Injective G := hGi
    (fun q hq q' hq' he => by
      have := hH₁.injOn_left (fun hm => hq ((hmem _).1 hm)) (fun hm => hq' ((hmem _).1 hm)) he
      exact Prod.ext (congrArg Prod.fst this :) (Φ.injective (congrArg Prod.snd this :)))
    (fun i j x y hx hy he => by
      rw [(haxis i x hx).1, (haxis j y hy).1] at he
      obtain ⟨hij, hxy⟩ := hH₁.handle_eq_handle _ _ _ _ (haxis i x hx).2 he
      obtain rfl := e.injective hij
      exact ⟨rfl, (P i).injective hxy⟩)
    fun i x v p hx hp he => by
      rw [(haxis i x hx).1] at he
      exact hH₁.handle_ne_left _ _ v _ (haxis i x hx).2 (fun hm => hp ((hmem p).1 hm)) he
  have hsurj : Surjective G := fun w => by
    rcases hH₁.cover w with ⟨v, p, hp, rfl⟩ | ⟨j, y, hy, rfl⟩
    · have hp' : Φ.symm p ∉ ⋃ i, coreCircle (τ i) := fun hm => hp (by
        simpa using (hmem (Φ.symm p)).2 hm)
      exact ⟨left (v, Φ.symm p), by simp [hGl v _ hp', fL]⟩
    · obtain ⟨i, rfl⟩ := e.surjective j
      have hy' : ((P i).symm y).1 = 0 ∨ ((P i).symm y).2 = 0 := by simpa [P] using hy
      exact ⟨handle i ((P i).symm y), by simp [hGh, (haxis i _ hy').1]⟩
  refine Filling.nonempty_iso_extend_of_map A H H₁ Φ hΦ f hf G hGd ⟨hinj, hsurj⟩ hGp
    (fun t p => ?_) ⟨0, 0, fun t y _ => ?_⟩
  · by_cases hp : p ∈ ⋃ i, coreCircle (τ i)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hp
      rw [hH.inMap_core, hGh, hin i _ (by simpa using hδ), hgerm i _ (by simpa using hδ), map_zero,
        hH₁.inMap_core]
      refine congrArg _ (Prod.ext ?_ ?_)
      · show discFlip (a i) _ = _
        rw [discFlip_ofReal_mul, coe_circleFlip]
      · simp [P]
    · rw [hH.inMap_eq t p hp, hGl _ _ hp, hH₁.inMap_eq t _ fun hm => hp ((hmem p).1 hm)]
  · rw [add_zero]
    by_cases hy : y ∈ ⋃ i, coreCircle (σ i)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
      rw [hH.outMap_core, hGh, hin i _ (by simpa using hδ), hσ i z, hH₁.outMap_core]
      refine congrArg _ (Prod.ext ?_ ?_)
      · simp [P]
      · show discFlip (b i) _ = _
        rw [discFlip_ofReal_mul, coe_circleFlip]
    · obtain ⟨p, hp, rfl⟩ := g.image_compl.ge hy
      rw [hH.outMap_eq t p hp, hGl _ _ hp, hψ p hp,
        hH₁.outMap_eq t _ fun hm => hp ((hmem p).1 hm)]

end IsHandleModel

end BordismPresentation.Signature
