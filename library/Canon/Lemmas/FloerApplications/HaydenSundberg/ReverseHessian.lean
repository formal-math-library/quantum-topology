/-
Second derivatives of the time on cobordisms with one carrier, on images and on reversed stacks.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.ImageCobordism
import Canon.Lemmas.Knot.Cobordism.SurfaceColour
import Canon.Lemmas.Knot.Cobordism.TimeCritical

/-!
# Second derivatives of the time depend on the points alone

A parametrization positive for one orientation of a surface is, near each point, positive for
another one or becomes so after the parameters are swapped.  So the condition that the second
derivative of the time is positive on some vector at each critical point depends only on the
points, and passes to images under diffeomorphisms of space and to the reverse of a stack.  On a
cylinder over a link the time is not critical.

## Main results

* `FarFloer.HaydenSundberg.hasPosHessian_of_carrier_eq`;
* `FarFloer.HaydenSundberg.hasPosHessian_of_spaceMapOn`;
* `FarFloer.HaydenSundberg.hasPosHessian_reverse_stack`;
* `FarFloer.HaydenSundberg.fderiv_time_ne_zero_of_cylinder`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Knot

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n₀ n₁ n₂ m₀ m₁ n : ℕ} {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 n₁}
  {L₂ : Link 𝓘(ℝ, E3) E3 n₂} {K₀ : Link 𝓘(ℝ, E3) E3 m₀} {K₁ : Link 𝓘(ℝ, E3) E3 m₁}

/-- A second derivative read in swapped parameters. -/
theorem fderiv_fderiv_comp_swap {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) q.swap) (v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (f ∘ Prod.swap)) q v v =
      fderiv ℝ (fderiv ℝ f) q.swap v.swap v.swap := by
  set L := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have e : fderiv ℝ (f ∘ Prod.swap) = fun r =>
      (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ).flip (L : ℝ × ℝ →L[ℝ] ℝ × ℝ)
        (fderiv ℝ f (L r)) := funext fun r => L.comp_right_fderiv
  have h := (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ).flip
    (L : ℝ × ℝ →L[ℝ] ℝ × ℝ)).hasFDerivAt.comp q (hf.hasFDerivAt.comp q L.hasFDerivAt)).fderiv
  rw [e]
  exact (DFunLike.congr_fun (DFunLike.congr_fun h v) v).trans rfl

/-- At a critical point of the time in a parametrization positive for any orientation of the
surface the second derivative of the time is positive on some vector. -/
theorem exists_hessian_pos_of_chart {S : Knot.LinkCobordism L₀ L₁} (hS : S.HasPosHessian)
    {co : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ)}
    (hc' : ∀ p ∈ S.carrier, ∃ W ξ, IsPositiveChart S.carrier co W ξ ∧ p ∈ ξ '' W)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E3 × ℝ} (hφ : IsPositiveChart S.carrier co V φ) {q : ℝ × ℝ}
    (hq : q ∈ V) (hcrit : fderiv ℝ (fun r => (φ r).2) q = 0) :
    ∃ v, 0 < fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v := by
  have hc : ∀ p ∈ S.carrier, ∃ W ξ, IsPositiveChart S.carrier S.coframe W ξ ∧ p ∈ ξ '' W :=
    fun p hp => S.exists_chart' p hp
  set τ := orientationTurn S.carrier co S.coframe
  set W := V ∩ (τ ∘ φ) ⁻¹' {τ (φ q)}
  have hW : IsOpen W := ((continuousOn_orientationTurn hc' hc).comp hφ.contDiffOn.continuousOn
    hφ.mapsTo).isOpen_inter_preimage hφ.isOpen (isOpen_discrete _)
  have hqW : q ∈ W := ⟨hq, rfl⟩
  have hW' := hφ.mono inter_subset_left hW
  have hwedge : ∀ r ∈ W, 0 < wedge (turnCoframe (τ (φ q)) (S.coframe (φ r)))
      (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) := fun r hr => by
    rw [← (hr.2 : τ (φ r) = τ (φ q))]
    exact hφ.wedge_turn_pos hr.1 hc
  cases hτ : τ (φ q)
  · refine hS W φ ⟨hW'.isOpen, hW'.contDiffOn, hW'.injOn,
      fun _ hV' ho => hW'.exists_isOpen_image hV' ho, fun r hr => ?_⟩ q hqW hcrit
    simpa [hτ, turnCoframe] using hwedge r hr
  · have hneg : ∀ r ∈ W,
        wedge (S.coframe (φ r)) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) < 0 := fun r hr => by
      simpa [hτ, wedge_turnCoframe] using hwedge r hr
    set f : ℝ × ℝ → ℝ := fun r => (φ r).2
    have hd : DifferentiableAt ℝ (fderiv ℝ f) q.swap.swap := by
      rw [Prod.swap_swap]
      exact (((hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)).snd).fderiv_right (m := 1)
        (by norm_cast)).differentiableAt (by simp)
    obtain ⟨v, hv⟩ := hS _ _ (hW'.comp_swap hneg) q.swap
      (show q.swap.swap ∈ W by rwa [Prod.swap_swap]) (by
      show fderiv ℝ (f ∘ Prod.swap) q.swap = 0
      rw [show (f ∘ Prod.swap) = f ∘ ContinuousLinearEquiv.prodComm ℝ ℝ ℝ from rfl,
        ContinuousLinearEquiv.comp_right_fderiv]
      show (fderiv ℝ f q.swap.swap).comp _ = 0
      rw [Prod.swap_swap, show fderiv ℝ f q = 0 from hcrit, ContinuousLinearMap.zero_comp])
    refine ⟨v.swap, ?_⟩
    have h := fderiv_fderiv_comp_swap hd v
    rw [Prod.swap_swap] at h
    exact h ▸ hv

/-- **The condition on the second derivatives of the time depends only on the points.** -/
theorem hasPosHessian_of_carrier_eq {S : Knot.LinkCobordism L₀ L₁} {S' : Knot.LinkCobordism K₀ K₁}
    (hcar : S'.carrier = S.carrier) (hS : S.HasPosHessian) : S'.HasPosHessian :=
  fun V φ hφ _ hq hcrit => exists_hessian_pos_of_chart hS
    (fun p hp => by
      obtain ⟨W, ξ, h, hp'⟩ := S'.exists_chart' p (hcar ▸ hp)
      exact ⟨W, ξ, hcar ▸ h, hp'⟩)
    (show IsPositiveChart S.carrier S'.coframe V φ from hcar ▸ hφ) hq hcrit

/-- **The condition passes to the image under a diffeomorphism of open sets of space**, applied
height by height. -/
theorem hasPosHessian_of_spaceMapOn {S : Knot.LinkCobordism L₀ L₁}
    {S' : Knot.LinkCobordism K₀ K₁} {V V' : Set E3} (hV : IsOpen V) (hV' : IsOpen V')
    {h h' : E3 → E3} (hh : ContDiffOn ℝ ∞ h V) (hh' : ContDiffOn ℝ ∞ h' V')
    (hVV : MapsTo h V V') (hVV' : MapsTo h' V' V) (hl : LeftInvOn h' h V)
    (hr : LeftInvOn h h' V') (hSV : ∀ p ∈ S.carrier, p.1 ∈ V)
    (hS' : S'.carrier = (fun p : E3 × ℝ => (h p.1, p.2)) '' S.carrier) (hS : S.HasPosHessian) :
    S'.HasPosHessian := by
  intro W φ hφ q hq hcrit
  set Ψ : E3 × ℝ → E3 × ℝ := fun p => (h' p.1, p.2)
  set Φ : E3 × ℝ → E3 × ℝ := fun p => (h p.1, p.2)
  have hU' : ∀ p ∈ S'.carrier, p.1 ∈ V' := by
    rw [hS']
    rintro _ ⟨p, hp, rfl⟩
    exact hVV (hSV p hp)
  have hch : ∀ {W₁ : Set (ℝ × ℝ)} {ξ : ℝ × ℝ → E3 × ℝ},
      IsPositiveChart S'.carrier S'.coframe W₁ ξ → IsPositiveChart (Ψ '' S'.carrier)
        (fun y => ((S'.coframe (Φ y)).1.comp (fderiv ℝ Φ y),
          (S'.coframe (Φ y)).2.comp (fderiv ℝ Φ y))) W₁ (Ψ ∘ ξ) := fun {W₁ ξ} hξ =>
    isPositiveChart_comp_of_isOpen hξ (U := Prod.fst ⁻¹' V') (W := Prod.fst ⁻¹' V)
      (hV'.preimage continuous_fst) (hV.preimage continuous_fst) hU'
      ((hh'.comp contDiffOn_fst (mapsTo_preimage _ _)).prodMk contDiffOn_snd)
      ((hh.comp contDiffOn_fst (mapsTo_preimage _ _)).prodMk contDiffOn_snd)
      (fun p hp => hVV' hp) (fun p hp => Prod.ext (hr hp) rfl)
  have himg : Ψ '' S'.carrier = S.carrier := by
    rw [hS', image_image]
    refine (image_congr (g := id) fun p hp => ?_).trans (image_id _)
    exact Prod.ext (hl (hSV p hp)) rfl
  refine exists_hessian_pos_of_chart hS
    (co := fun y => ((S'.coframe (Φ y)).1.comp (fderiv ℝ Φ y),
      (S'.coframe (Φ y)).2.comp (fderiv ℝ Φ y))) (fun p hp => ?_) (φ := Ψ ∘ φ) (himg ▸ hch hφ)
        hq hcrit
  obtain ⟨p', hp', rfl⟩ := himg.ge hp
  obtain ⟨W₁, ξ, hξ, r, hr', rfl⟩ := S'.exists_chart' p' hp'
  exact ⟨W₁, Ψ ∘ ξ, himg ▸ hch hξ, r, hr', rfl⟩

/-- The condition on reverses passes to images under diffeomorphisms of open sets of space. -/
theorem hasPosHessian_reverse_of_spaceMapOn {S : Knot.LinkCobordism L₀ L₁}
    {S' : Knot.LinkCobordism K₀ K₁} {V V' : Set E3} (hV : IsOpen V) (hV' : IsOpen V')
    {h h' : E3 → E3} (hh : ContDiffOn ℝ ∞ h V) (hh' : ContDiffOn ℝ ∞ h' V')
    (hVV : MapsTo h V V') (hVV' : MapsTo h' V' V) (hl : LeftInvOn h' h V)
    (hr : LeftInvOn h h' V') (hSV : ∀ p ∈ S.carrier, p.1 ∈ V)
    (hS' : S'.carrier = (fun p : E3 × ℝ => (h p.1, p.2)) '' S.carrier)
    (hS : S.reverse.HasPosHessian) : S'.reverse.HasPosHessian := by
  refine hasPosHessian_of_spaceMapOn hV hV' hh hh' hVV hVV' hl hr
    (fun p hp => hSV (p.1, 1 - p.2) ((LinkCobordism.mem_reverse_carrier S p.1 p.2).1 hp)) ?_ hS
  ext ⟨x, t⟩
  rw [LinkCobordism.mem_reverse_carrier, hS']
  constructor
  · rintro ⟨⟨y, u⟩, hy, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e
    exact ⟨(y, t), (LinkCobordism.mem_reverse_carrier S y t).2 hy, rfl⟩
  · rintro ⟨⟨y, u⟩, hy, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e
    exact ⟨(y, 1 - u), (LinkCobordism.mem_reverse_carrier S y u).1 hy, rfl⟩

/-- The reverse of a stack has the points of the stack of the reverses. -/
theorem reverse_stack_carrier (S : Knot.LinkCobordism L₀ L₁) (S' : Knot.LinkCobordism L₁ L₂) :
    (S.stack S').reverse.carrier = (S'.reverse.stack S.reverse).carrier := by
  ext ⟨x, t⟩
  show ((x, 1 - t).2 ≤ 1 / 2 ∧ (x, 2 * (1 - t)) ∈ S.carrier ∨
      1 / 2 ≤ (x, 1 - t).2 ∧ (x, 2 * (1 - t) - 1) ∈ S'.carrier) ↔
    ((x, t).2 ≤ 1 / 2 ∧ (x, 1 - 2 * t) ∈ S'.carrier ∨
      1 / 2 ≤ (x, t).2 ∧ (x, 1 - (2 * t - 1)) ∈ S.carrier)
  rw [show 2 * (1 - t) - 1 = 1 - 2 * t by ring, show 1 - (2 * t - 1) = 2 * (1 - t) by ring]
  dsimp only
  constructor <;> rintro (⟨h, h'⟩ | ⟨h, h'⟩)
  · exact Or.inr ⟨by linarith, h'⟩
  · exact Or.inl ⟨by linarith, h'⟩
  · exact Or.inr ⟨by linarith, h'⟩
  · exact Or.inl ⟨by linarith, h'⟩

/-- **The condition on reverses passes to stacks.** -/
theorem hasPosHessian_reverse_stack {S : Knot.LinkCobordism L₀ L₁}
    {S' : Knot.LinkCobordism L₁ L₂} (hS : S.reverse.HasPosHessian)
    (hS' : S'.reverse.HasPosHessian) : (S.stack S').reverse.HasPosHessian :=
  hasPosHessian_of_carrier_eq (reverse_stack_carrier S S') (hS'.stack hS)

/-- Where a surface is the cylinder over a link the time is not critical. -/
theorem fderiv_time_ne_zero_of_cylinder (R : Link 𝓘(ℝ, E3) E3 n) {C : Set (E3 × ℝ)}
    {co : E3 × ℝ → ((E3 × ℝ) →L[ℝ] ℝ) × ((E3 × ℝ) →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → E3 × ℝ} (hφ : IsPositiveChart C co V φ) {q : ℝ × ℝ} (hq : q ∈ V)
    (hin : ∀ᶠ r in 𝓝 q, (φ r).1 ∈ R.carrier) : fderiv ℝ (fun r => (φ r).2) q ≠ 0 := by
  intro hcrit
  obtain ⟨i, θ, hθ⟩ := Link.mem_carrier.1 hin.self_of_nhds
  have hξ := isPositiveChart_cylinderMap R (fun p => collarCoframe (R.velocityAt p.1)) i
    isOpen_univ θ le_rfl fun τ _ s => by
      rw [R.velocityAt_apply]
      exact wedge_collarCoframe_pos (R.deriv_ne_zero i s)
  obtain ⟨m, hm⟩ := hξ.exists_wedge_eq_mul (r := (θ, (φ q).2)) (hφ.differentiableAt hq) hin
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, trivial⟩ (Prod.ext hθ.symm rfl)
  have hzero : ∀ v, (fderiv ℝ φ q v).2 = 0 := fun v => by
    have h1 : HasFDerivAt (fun r => (φ r).2)
        ((ContinuousLinearMap.snd ℝ E3 ℝ).comp (fderiv ℝ φ q)) q :=
      (ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt.comp q (hφ.differentiableAt hq).hasFDerivAt
    rw [h1.fderiv] at hcrit
    exact DFunLike.congr_fun hcrit v
  have h := hm ((collarCoframe (deriv (R i) θ)).1, ContinuousLinearMap.snd ℝ E3 ℝ)
  rw [R.fderiv_cylinderMap_fst, R.fderiv_cylinderMap_snd, wedge_apply, wedge_apply] at h
  simp only [ContinuousLinearMap.coe_snd', hzero, mul_zero, sub_zero, collarCoframe_eq] at h
  have hne : deriv (R i) θ ≠ 0 := R.deriv_ne_zero i θ
  have hm0 : m = 0 := by simpa [hne] using h.symm
  have hw := hφ.wedge_pos hq
  rw [hm, hm0, zero_mul] at hw
  exact lt_irrefl 0 hw

end FarFloer.HaydenSundberg

end
