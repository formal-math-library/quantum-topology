/-
The image of a link cobordism under a level preserving diffeomorphism defined near it.
-/
import Canon.Knot.BallSurface
import Canon.Lemmas.Knot.Cobordism.Charts

/-!
# Cobordisms moved by diffeomorphisms defined near them

A diffeomorphism between open sets of space times time that keeps the time and is the identity
near both ends carries a link cobordism inside the first set to a cobordism between the same
links.  Its forms are pulled back by the inverse.  Where a map of the ball matches the
diffeomorphism, it carries the surface in the ball to that of the image.

## Main results

* `FarFloer.HaydenSundberg.exists_imageCobordism`;
* `FarFloer.HaydenSundberg.ballSurface_eq_image`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Knot

noncomputable section

namespace FarFloer.HaydenSundberg

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive parametrization inside an open set is carried by a diffeomorphism of that set to
one of the image, for the pair of forms pulled back by the inverse. -/
theorem isPositiveChart_comp_of_isOpen {S : Set E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)}
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E} (h : IsPositiveChart S c V φ) {U W : Set E} {Φ Ψ : E → E}
    (hU : IsOpen U) (hW : IsOpen W) (hS : S ⊆ U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hΨ : ContDiffOn ℝ ∞ Ψ W) (hUW : MapsTo Φ U W) (hl : LeftInvOn Ψ Φ U) :
    IsPositiveChart (Φ '' S)
      (fun y => ((c (Ψ y)).1.comp (fderiv ℝ Ψ y), (c (Ψ y)).2.comp (fderiv ℝ Ψ y)))
      V (Φ ∘ φ) := by
  have hφU : ∀ q ∈ V, φ q ∈ U := fun q hq => hS (h.mapsTo hq)
  refine ⟨h.isOpen, hΦ.comp h.contDiffOn hφU, fun q hq r hr e => h.injOn hq hr ?_,
    fun V' hV' hV'o => ?_, fun q hq => ?_⟩
  · rw [← hl (hφU q hq), ← hl (hφU r hr)]
    exact congrArg Ψ e
  · obtain ⟨U₁, hU₁, hU₁eq⟩ := h.exists_isOpen_image hV' hV'o
    refine ⟨W ∩ Ψ ⁻¹' U₁, hΨ.continuousOn.isOpen_inter_preimage hW hU₁, ?_⟩
    rw [image_comp, hU₁eq]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hx, hx₁⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hUW (hS hx), by rwa [mem_preimage, hl (hS hx)]⟩
    · rintro _ ⟨⟨x, hx, rfl⟩, -, hx₁⟩
      rw [mem_preimage, hl (hS hx)] at hx₁
      exact ⟨x, ⟨hx, hx₁⟩, rfl⟩
  · have hdΦ : DifferentiableAt ℝ Φ (φ q) :=
      (hΦ.contDiffAt (hU.mem_nhds (hφU q hq))).differentiableAt (by simp)
    have hdΨ : DifferentiableAt ℝ Ψ (Φ (φ q)) :=
      (hΨ.contDiffAt (hW.mem_nhds (hUW (hφU q hq)))).differentiableAt (by simp)
    have hid : (fderiv ℝ Ψ (Φ (φ q))).comp (fderiv ℝ Φ (φ q)) = ContinuousLinearMap.id ℝ E := by
      rw [← fderiv_comp _ hdΨ hdΦ]
      exact (EventuallyEq.fderiv_eq (f := id) (Filter.eventually_of_mem
        (hU.mem_nhds (hφU q hq)) fun x hx => hl hx)).trans fderiv_id
    have hv : ∀ v, fderiv ℝ Ψ (Φ (φ q)) (fderiv ℝ Φ (φ q) v) = v := fun v => by
      rw [← ContinuousLinearMap.comp_apply, hid]
      rfl
    rw [fderiv_comp q hdΦ (h.differentiableAt hq)]
    simp only [wedge, Function.comp_apply, ContinuousLinearMap.comp_apply, hl (hφU q hq), hv]
    exact h.wedge_pos hq

end Chart

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 n₁}

/-- **The image of a cobordism under a diffeomorphism defined near it** that keeps the time and is
the identity near both ends. -/
theorem exists_imageCobordism (S : LinkCobordism L₀ L₁) {U W : Set (E3 × ℝ)}
    {Φ Ψ : E3 × ℝ → E3 × ℝ} (hU : IsOpen U) (hW : IsOpen W) (hS : S.carrier ⊆ U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ W) (hUW : MapsTo Φ U W) (hWU : MapsTo Ψ W U)
    (hl : LeftInvOn Ψ Φ U) (hr : LeftInvOn Φ Ψ W) (htime : ∀ p ∈ U, (Φ p).2 = p.2)
    {δ : ℝ} (hδ : 0 < δ) (hend : ∀ p ∈ U, p.2 < δ ∨ 1 - δ < p.2 → Φ p = p) :
    ∃ S' : LinkCobordism L₀ L₁, S'.carrier = Φ '' S.carrier ∧ S'.surface = Φ '' S.surface ∧
      S'.coframe = fun y =>
        ((S.coframe (Ψ y)).1.comp (fderiv ℝ Ψ y), (S.coframe (Ψ y)).2.comp (fderiv ℝ Ψ y)) := by
  have hsl : ∀ x : E3, ∀ t, t < δ ∨ 1 - δ < t →
      ((x, t) ∈ Φ '' S.carrier ↔ (x, t) ∈ S.carrier) := by
    refine fun x t ht => ⟨?_, fun h => ⟨_, h, hend _ (hS h) ht⟩⟩
    rintro ⟨p, hp, e⟩
    have h2 : p.2 = t := by rw [← htime p (hS hp), e]
    rw [hend p (hS hp) (h2.symm ▸ ht)] at e
    rwa [← e]
  have hΨeq : ∀ p ∈ S.carrier, p.2 < δ ∨ 1 - δ < p.2 → Ψ p = p ∧ fderiv ℝ Ψ p =
      ContinuousLinearMap.id ℝ (E3 × ℝ) := by
    intro p hp ht
    have hpW : p ∈ W := by
      rw [← hend p (hS hp) ht]
      exact hUW (hS hp)
    have ho : IsOpen (W ∩ {y : E3 × ℝ | y.2 < δ ∨ 1 - δ < y.2}) :=
      hW.inter ((isOpen_lt continuous_snd continuous_const).union
        (isOpen_lt continuous_const continuous_snd))
    have he : ∀ y ∈ W ∩ {y : E3 × ℝ | y.2 < δ ∨ 1 - δ < y.2}, Ψ y = y := by
      rintro y ⟨hy, hyt⟩
      have h2 : (Ψ y).2 = y.2 := by rw [← htime _ (hWU hy), hr hy]
      exact ((hend _ (hWU hy) (h2.symm ▸ hyt)).symm.trans (hr hy))
    exact ⟨he p ⟨hpW, ht⟩, (EventuallyEq.fderiv_eq (f := id) (Filter.eventually_of_mem
      (ho.mem_nhds ⟨hpW, ht⟩) he)).trans fderiv_id⟩
  have hsurf : Φ '' S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = Φ '' S.surface := by
    ext p
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨q, hq, rfl⟩, hp⟩
      rw [mem_ofPred_eq, htime q (hS hq)] at hp
      exact ⟨q, ⟨hq, hp⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hp⟩, rfl⟩
      refine ⟨⟨q, hq, rfl⟩, ?_⟩
      rw [mem_ofPred_eq, htime q (hS hq)]
      exact hp
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  refine ⟨{ carrier := Φ '' S.carrier
            coframe := fun y =>
              ((S.coframe (Ψ y)).1.comp (fderiv ℝ Ψ y), (S.coframe (Ψ y)).2.comp (fderiv ℝ Ψ y))
            exists_chart' := ?_
            isCompact' := ?_
            bottom' := ⟨min ε₀ δ, lt_min hε₀ hδ, fun t h => ?_⟩
            top' := ⟨min ε₁ δ, lt_min hε₁ hδ, fun t h => ?_⟩ }, rfl, hsurf, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' x hx
    exact ⟨V, Φ ∘ φ, isPositiveChart_comp_of_isOpen hφ hU hW hS hΦ hΨ hUW hl, q, hq, rfl⟩
  · rw [hsurf]
    exact S.isCompact'.image_of_continuousOn (hΦ.continuousOn.mono (inter_subset_left.trans hS))
  · have hδ' : t < δ := h.trans_le (min_le_right _ _)
    obtain ⟨h1, h2⟩ := hb t (h.trans_le (min_le_left _ _))
    refine ⟨fun x => (hsl x t (Or.inl hδ')).trans (h1 x), fun i s => ?_⟩
    obtain ⟨e1, e2⟩ := hΨeq _ ((h1 _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)) (Or.inl hδ')
    simp only [e1, e2, ContinuousLinearMap.comp_id]
    exact h2 i s
  · have hδ' : 1 - δ < t := by linarith [min_le_right ε₁ δ]
    obtain ⟨h1, h2⟩ := ht t (by linarith [min_le_left ε₁ δ])
    refine ⟨fun x => (hsl x t (Or.inr hδ')).trans (h1 x), fun i s => ?_⟩
    obtain ⟨e1, e2⟩ := hΨeq _ ((h1 _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)) (Or.inr hδ')
    simp only [e1, e2, ContinuousLinearMap.comp_id]
    exact h2 i s

variable {L : Link 𝓘(ℝ, E3) E3 1} {E : Link 𝓘(ℝ, E3) E3 0}

/-- A map of the ball that matches a map of the slab on the surface carries the surface in the
ball to that of the image. -/
theorem ballSurface_eq_image {C C' : LinkCobordism L E} {Φ : E3 × ℝ → E3 × ℝ}
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hC : C'.surface = Φ '' C.surface)
    (hF : ∀ p ∈ C.surface, F (slabToBall p) = slabToBall (Φ p)) :
    C'.ballSurface = F '' C.ballSurface := by
  show slabToBall '' C'.surface = F '' (slabToBall '' C.surface)
  rw [hC, image_image, image_image]
  exact image_congr fun p hp => (hF p hp).symm

end FarFloer.HaydenSundberg

end
