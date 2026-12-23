/-
The image of a link cobordism under a diffeomorphism between open sets of space.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.ImageCobordism
import Canon.Lemmas.Knot.Cobordism.SpaceMap
import Canon.Lemmas.Knot.Cobordism.TimeFlip

/-!
# Cobordisms moved by diffeomorphisms of open sets of space

A diffeomorphism between open sets of space carries, height by height, a link cobordism over the
first to one between the images of the two links, with a homeomorphic surface.  A diffeomorphism
of all of space is not needed, so a placement of a thickened link will do.

## Main results

* `FarFloer.HaydenSundberg.exists_spaceMapOn`: the image cobordism.
* `FarFloer.HaydenSundberg.nonempty_surface_homeomorph_of_spaceMapOn`: its surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Knot

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n₀ n₁ : ℕ} {L₀ L₀' : Link 𝓘(ℝ, E3) E3 n₀} {L₁ L₁' : Link 𝓘(ℝ, E3) E3 n₁}
  {V V' : Set E3} {h h' : E3 → E3}

/-- The derivative of a map of space taken height by height. -/
theorem fderiv_prodMap_apply (hV : IsOpen V) (hh : ContDiffOn ℝ ∞ h V) {p : E3 × ℝ} (hp : p.1 ∈ V)
    (v : E3 × ℝ) :
    fderiv ℝ (fun q : E3 × ℝ => (h q.1, q.2)) p v = (fderiv ℝ h p.1 v.1, v.2) := by
  have hd := ((hh.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun q : E3 × ℝ => (h q.1, q.2))
      (((fderiv ℝ h p.1).comp (ContinuousLinearMap.fst ℝ E3 ℝ)).prod
        (ContinuousLinearMap.snd ℝ E3 ℝ)) p := (hd.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [h1.fderiv]
  rfl

/-- **The image of a cobordism under a diffeomorphism of open sets of space**, height by
height. -/
theorem exists_spaceMapOn (S : LinkCobordism L₀ L₁) (hV : IsOpen V) (hV' : IsOpen V')
    (hh : ContDiffOn ℝ ∞ h V) (hh' : ContDiffOn ℝ ∞ h' V') (hVV : MapsTo h V V')
    (hl : LeftInvOn h' h V) (hS : ∀ p ∈ S.carrier, p.1 ∈ V)
    (h₀ : ∀ i s, L₀' i s = h (L₀ i s)) (h₁ : ∀ i s, L₁' i s = h (L₁ i s)) :
    ∃ S' : LinkCobordism L₀' L₁',
      S'.carrier = (fun p : E3 × ℝ => (h p.1, p.2)) '' S.carrier ∧
      S'.surface = (fun p : E3 × ℝ => (h p.1, p.2)) '' S.surface := by
  classical
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  set ε := min (min ε₀ ε₁) (1 / 2)
  have hεpos : 0 < ε := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have hε0 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hεh : ε ≤ 1 / 2 := min_le_right _ _
  set Φ : E3 × ℝ → E3 × ℝ := fun p => (h p.1, p.2)
  set Ψ : E3 × ℝ → E3 × ℝ := fun p => (h' p.1, p.2)
  set U : Set (E3 × ℝ) := Prod.fst ⁻¹' V
  set W : Set (E3 × ℝ) := Prod.fst ⁻¹' V'
  have hU : IsOpen U := hV.preimage continuous_fst
  have hW : IsOpen W := hV'.preimage continuous_fst
  have hΦs : ContDiffOn ℝ ∞ Φ U :=
    (hh.comp contDiffOn_fst (mapsTo_preimage _ _)).prodMk contDiffOn_snd
  have hΨs : ContDiffOn ℝ ∞ Ψ W :=
    (hh'.comp contDiffOn_fst (mapsTo_preimage _ _)).prodMk contDiffOn_snd
  have hUW : MapsTo Φ U W := fun p hp => hVV hp
  have hlU : LeftInvOn Ψ Φ U := fun p hp => Prod.ext (hl hp) rfl
  set c₀ : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ) := fun y =>
    ((S.coframe (Ψ y)).1.comp (fderiv ℝ Ψ y), (S.coframe (Ψ y)).2.comp (fderiv ℝ Ψ y))
  set c : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ) := fun y =>
    if y.2 < ε / 2 then collarCoframe (L₀'.velocityAt y.1)
    else if 1 - ε / 2 < y.2 then collarCoframe (L₁'.velocityAt y.1) else c₀ y
  have hw : ∀ p ∈ U, ∀ u w, wedge (c₀ (Φ p)) (fderiv ℝ Φ p u) (fderiv ℝ Φ p w) =
      wedge (S.coframe p) u w := fun p hp u w => by
    have hv : ∀ v, fderiv ℝ Ψ (Φ p) (fderiv ℝ Φ p v) = v := fun v => by
      rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp p
        ((hΨs.contDiffAt (hW.mem_nhds (hUW hp))).differentiableAt (by simp))
        ((hΦs.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)),
        (EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hp)
          fun x hx => hlU hx : Ψ ∘ Φ =ᶠ[𝓝 p] id)), fderiv_id]
      rfl
    simp only [wedge, c₀, ContinuousLinearMap.comp_apply, hlU hp, hv]
  -- charts over heights where the surface is a cylinder
  have hcar : ∀ {n : ℕ} {L L' : Link 𝓘(ℝ, E3) E3 n}, (∀ i s, L' i s = h (L i s)) → ∀ {t : ℝ},
      (∀ x, (x, t) ∈ S.carrier ↔ x ∈ L.carrier) → ∀ x,
      ((x, t) ∈ Φ '' S.carrier ↔ x ∈ L'.carrier) := by
    intro n L L' he t hlev x
    simp only [Link.carrier, mem_iUnion, mem_range, he] at hlev ⊢
    constructor
    · rintro ⟨⟨y, t'⟩, hy, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      obtain ⟨i, s, hs⟩ := (hlev y).1 hy
      exact ⟨i, s, congrArg h hs⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨(L i s, t), (hlev _).2 ⟨i, s, rfl⟩, rfl⟩
  have hcyl : ∀ (I : Set ℝ) (n : ℕ) (L L' : Link 𝓘(ℝ, E3) E3 n), IsOpen I →
      (∀ i s, L' i s = h (L i s)) → IsCollarOn S.carrier S.coframe I L →
      (∀ τ ∈ I, ∀ i s, c (L' i s, τ) = collarCoframe (deriv (L' i) s) ∨
        c (L' i s, τ) = c₀ (L' i s, τ)) →
      ∀ p ∈ Φ '' S.carrier, p.2 ∈ I →
        ∃ V₁ φ, IsPositiveChart (Φ '' S.carrier) c V₁ φ ∧ p ∈ φ '' V₁ := by
    intro I n L L' hI he hcol hc p hp hpI
    obtain ⟨i, s₀, hs₀⟩ := mem_iUnion.1 ((hcar he (hcol p.2 hpI).1 p.1).1 hp)
    have hch : IsPositiveChart {q : E3 × ℝ | q.1 ∈ L'.carrier} c
        (Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ I) (fun q : ℝ × ℝ => (L' i q.1, q.2)) := by
      refine isPositiveChart_cylinderMap L' c i hI s₀ le_rfl fun τ hτ s => ?_
      rcases hc τ hτ i s with e | e <;> rw [e]
      · exact wedge_collarCoframe_pos (L'.deriv_ne_zero i s)
      · have hmem : (L i s, τ) ∈ S.carrier :=
          ((hcol τ hτ).1 _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)
        have hdL : deriv (L' i) s = fderiv ℝ h (L i s) (deriv (L i) s) := by
          rw [show L' i = h ∘ L i from funext (he i)]
          exact ((((hh.contDiffAt (hV.mem_nhds (hS _ hmem))).differentiableAt
            (by simp))).hasFDerivAt.comp_hasDerivAt s
              ((L.contDiff i).differentiable (by simp) s).hasDerivAt).deriv
        have e1 : ((deriv (L' i) s, 0) : E3 × ℝ) =
            fderiv ℝ Φ (L i s, τ) (deriv (L i) s, 0) := by
          rw [fderiv_prodMap_apply hV hh (hS _ hmem), hdL]
        have e2 : ((0, 1) : E3 × ℝ) = fderiv ℝ Φ (L i s, τ) (0, 1) := by
          rw [fderiv_prodMap_apply hV hh (hS _ hmem), map_zero]
        have e3 : ((L' i s, τ) : E3 × ℝ) = Φ (L i s, τ) := by simp [Φ, he]
        rw [e1, e2, e3, hw _ (hS _ hmem), (hcol τ hτ).2 i s]
        exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
    refine ⟨_, _, hch.of_inter_eq (U₀ := {q | q.2 ∈ I}) (hI.preimage continuous_snd) ?_
      (fun q hq => hq.2) (fun _ _ => rfl), (s₀, p.2), ⟨?_, hpI⟩, Prod.ext hs₀ rfl⟩
    · ext ⟨x, t⟩
      exact and_congr_left fun ht' => (hcar he (hcol t ht').1 x).symm
    · constructor <;> linarith [Real.pi_pos]
  have hsurf : Φ '' S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = Φ '' S.surface :=
    (image_inter_preimage Φ S.carrier _).symm
  refine ⟨{ carrier := Φ '' S.carrier
            coframe := c
            exists_chart' := ?_
            isCompact' := ?_
            bottom' := ⟨ε / 2, by linarith, fun t ht' => ⟨?_, fun i s => ?_⟩⟩
            top' := ⟨ε / 2, by linarith, fun t ht' => ⟨?_, fun i s => ?_⟩⟩ }, rfl, hsurf⟩
  · intro p hp
    by_cases h0 : p.2 < ε
    · refine hcyl (Iio ε) n₀ L₀ L₀' isOpen_Iio h₀
        (fun t ht' => hb t (lt_of_lt_of_le ht' hε0)) (fun τ hτ i s => ?_) p hp h0
      by_cases hτ' : τ < ε / 2
      · exact .inl (by simp only [c, if_pos hτ', L₀'.velocityAt_apply])
      · exact .inr (by simp only [c, if_neg hτ',
          if_neg (show ¬ 1 - ε / 2 < τ by rw [mem_Iio] at hτ; linarith)])
    by_cases h1 : 1 - ε < p.2
    · refine hcyl (Ioi (1 - ε)) n₁ L₁ L₁' isOpen_Ioi h₁
        (fun t ht' => ht t (lt_of_le_of_lt (by linarith) ht')) (fun τ hτ i s => ?_) p hp h1
      have hτ0 : ¬ τ < ε / 2 := by rw [mem_Ioi] at hτ; linarith
      by_cases hτ' : 1 - ε / 2 < τ
      · exact .inl (by simp only [c, if_neg hτ0, if_pos hτ', L₁'.velocityAt_apply])
      · exact .inr (by simp only [c, if_neg hτ0, if_neg hτ'])
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨V₁, φ, hφ, q, hq, rfl⟩ := S.exists_chart' x hx
    have hJ : IsOpen {y : E3 × ℝ | ε / 2 < y.2 ∧ y.2 < 1 - ε / 2} :=
      (isOpen_Ioi (a := ε / 2)).inter (isOpen_Iio (a := 1 - ε / 2)) |>.preimage continuous_snd
    set V₂ := V₁ ∩ φ ⁻¹' {y | ε / 2 < y.2 ∧ y.2 < 1 - ε / 2}
    have hV₂ : IsOpen V₂ := hφ.contDiffOn.continuousOn.isOpen_inter_preimage hφ.isOpen hJ
    have h₂ := isPositiveChart_comp_of_isOpen (hφ.mono inter_subset_left hV₂) hU hW hS hΦs hΨs
      hUW hlU
    refine ⟨V₂, Φ ∘ φ, ?_, q, ⟨hq, ?_⟩, rfl⟩
    · refine ⟨h₂.isOpen, h₂.contDiffOn, h₂.injOn,
        fun _ hs ho => h₂.exists_isOpen_image hs ho, fun r hr => ?_⟩
      have e : c (Φ (φ r)) = c₀ (Φ (φ r)) := by
        simp only [c]
        rw [if_neg (by simp [Φ]; linarith [hr.2.1]), if_neg (by simp [Φ]; linarith [hr.2.2])]
      show 0 < wedge (c (Φ (φ r))) _ _
      rw [e]
      exact h₂.wedge_pos hr
    · simp only [Φ, not_lt] at h0 h1
      exact ⟨by linarith, by linarith⟩
  · rw [hsurf]
    exact S.isCompact'.image_of_continuousOn (hΦs.continuousOn.mono fun p hp => hS p hp.1)
  · exact hcar h₀ (hb t (by linarith)).1
  · simp only [c, if_pos ht', L₀'.velocityAt_apply]
  · exact hcar h₁ (ht t (by linarith)).1
  · simp only [c, if_neg (show ¬ t < ε / 2 by linarith), if_pos ht', L₁'.velocityAt_apply]

variable {m₀ m₁ : ℕ} {K₀ : Link 𝓘(ℝ, E3) E3 m₀} {K₁ : Link 𝓘(ℝ, E3) E3 m₁}

/-- The image under a map of space that is injective over the surface has a homeomorphic
surface. -/
theorem nonempty_surface_homeomorph_of_spaceMapOn {S : LinkCobordism L₀ L₁}
    {S' : LinkCobordism K₀ K₁} (hh : ContinuousOn h V) (hi : InjOn h V)
    (hS : ∀ p ∈ S.carrier, p.1 ∈ V)
    (hS' : S'.surface = (fun p : E3 × ℝ => (h p.1, p.2)) '' S.surface) :
    Nonempty (S.surface ≃ₜ S'.surface) := by
  have : CompactSpace S.surface := isCompact_iff_compactSpace.1 S.isCompact'
  set f : S.surface → S'.surface := fun p => ⟨(h p.1.1, p.1.2), hS'.symm ▸ ⟨p.1, p.2, rfl⟩⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.prodMk (hh.comp_continuous
      (continuous_fst.comp continuous_subtype_val) fun p => hS _ p.2.1)
      (continuous_snd.comp continuous_subtype_val)) _
  have hb : Function.Bijective f := by
    refine ⟨fun p q e => ?_, fun y => ?_⟩
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (congrArg Subtype.val e)
      exact Subtype.ext (Prod.ext (hi (hS _ p.2.1) (hS _ q.2.1) e1) e2)
    · obtain ⟨x, hx, e⟩ := hS'.subset y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)⟩

end FarFloer.HaydenSundberg

end
