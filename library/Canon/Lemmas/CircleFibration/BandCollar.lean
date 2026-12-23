/-
The band about a level of a map in the class of a fibration, in the product of the line and the
fibre.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The band about a level as a collar in the product of the line and the fibre

Let `q : ℝ × F → N` be a covering over the exponential, bijective from each slice onto a fibre,
and `h` a map to the circle in the class of the fibration, with a real logarithm `Θ` along `q` that
differs from the first coordinate by a function on `N`. If `h` is a product near `p`, the band
`|Θ| < ε` is carried bijectively onto the preimage of an arc about `p`, so it is a collar of a
copy of the level `h⁻¹ p`.

## Main results

* `Topology.CircleBundle.exists_band_collar`
-/

noncomputable section

open Set Function Topology
open scoped Real

namespace Topology.CircleBundle

variable {N F : Type*} [TopologicalSpace N] [TopologicalSpace F]

/-- **The band about a level is a collar of the level.** -/
theorem exists_band_collar {q : C(ℝ × F, N)} (hq : IsLocalHomeomorph q)
    (hqi : ∀ s y y', q (s, y) = q (s, y') → y = y') {b₀ : Circle} (f : C(N, Circle))
    (hqf : ∀ a, f (q a) = b₀ * Circle.exp a.1)
    (hqs : ∀ x s, f x = b₀ * Circle.exp s → ∃ y, q (s, y) = x) (h : C(N, Circle)) (L : C(N, ℝ))
    (hL : ∀ x, h x = f x * Circle.exp (L x)) {p : Circle} {U : Set Circle} (hU : IsOpen U)
    (hp : p ∈ U) (e : ↥(h ⁻¹' U) ≃ₜ ↥U × ↥(h ⁻¹' {p})) (he : ∀ x, ((e x).1 : Circle) = h x)
    {r₀ : ℝ} (hr₀ : b₀ * Circle.exp r₀ = p) :
    ∃ (ε : ℝ) (c : ↥(h ⁻¹' {p}) × Ioo (-1 : ℝ) 1 → ℝ × F), 0 < ε ∧ ε ≤ π ∧ IsOpenEmbedding c ∧
      IsOpenEmbedding (q ∘ c) ∧ (∀ z, (c z).1 + L (q (c z)) - r₀ = ε * z.2) ∧
      (∀ z, h (q (c z)) = p * Circle.exp (ε * z.2)) ∧
      (∀ x, q (c (x, ⟨0, by norm_num⟩)) = x) ∧
      range c = {a | |a.1 + L (q a) - r₀| < ε} := by
  -- an arc about `p` inside `U`, shorter than half the circle
  obtain ⟨ε, hε, hεπ, hεU⟩ : ∃ ε > 0, ε ≤ π ∧ ∀ t : ℝ, |t| < ε → p * Circle.exp t ∈ U := by
    have hV : IsOpen ((fun t : ℝ => p * Circle.exp t) ⁻¹' U) := hU.preimage (by fun_prop)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (by simpa using hp)
    exact ⟨min δ π, lt_min hδ Real.pi_pos, min_le_right _ _, fun t ht =>
      hball (by simpa using ht.trans_le (min_le_left _ _))⟩
  let Θ : ℝ × F → ℝ := fun a => a.1 + L (q a) - r₀
  have hΘc : Continuous Θ :=
    (continuous_fst.add (L.continuous.comp q.continuous)).sub continuous_const
  have hΘ : ∀ a, h (q a) = p * Circle.exp (Θ a) := fun a => by
    rw [hL, hqf, ← hr₀, mul_assoc, mul_assoc, ← Circle.exp_add, ← Circle.exp_add]
    congr 2
    show a.1 + L (q a) = r₀ + (a.1 + L (q a) - r₀)
    ring
  have hsmall : ∀ s t : ℝ, |s| < ε → |t| < ε → Circle.exp s = Circle.exp t → s = t :=
    fun s t hs ht hst => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hst
      have hk0 : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos,
          show (k : ℝ) * (2 * π) = s - t by rw [hk]; ring]
        exact (abs_sub _ _).trans_lt (by linarith)
      have : k = 0 := Int.abs_lt_one_iff.1
        (by exact_mod_cast lt_of_mul_lt_mul_right hk0 Real.two_pi_pos.le)
      simp [hk, this]
  -- `q` embeds the band
  let B : Set (ℝ × F) := {a | |Θ a| < ε}
  have hB : IsOpen B := isOpen_lt (continuous_abs.comp hΘc) continuous_const
  have hinj : InjOn q B := fun a ha a' ha' haa => by
    have hs := hsmall _ _ ha ha' (mul_left_cancel
      ((hΘ a).symm.trans ((congrArg h haa).trans (hΘ a'))))
    have hfst : a.1 = a'.1 := by
      have h2 : a.1 + L (q a) - r₀ = a'.1 + L (q a') - r₀ := hs
      rw [haa] at h2
      linarith
    refine Prod.ext hfst (hqi a.1 _ _ (haa.trans ?_))
    rw [hfst]
  have hqB : IsOpenEmbedding fun a : B => q a :=
    (hq.comp hB.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      fun a a' haa => Subtype.ext (hinj a.2 a'.2 haa)
  -- the product near the level
  have hxU : ∀ x : ↥(h ⁻¹' {p}), (x : N) ∈ h ⁻¹' U := fun x => by
    rw [mem_preimage, show h x = p from x.2]; exact hp
  have hlev : ∀ w : ↥(h ⁻¹' {p}), ((e.symm (⟨p, hp⟩, w) : ↥(h ⁻¹' U)) : N) ∈ h ⁻¹' {p} :=
      fun w => by
    rw [mem_preimage, mem_singleton_iff, ← he, e.apply_symm_apply]
  let τ : ↥(h ⁻¹' {p}) ≃ₜ ↥(h ⁻¹' {p}) :=
    { toFun := fun x => (e ⟨x, hxU x⟩).2
      invFun := fun w => ⟨(e.symm (⟨p, hp⟩, w) : ↥(h ⁻¹' U)), hlev w⟩
      left_inv := fun x => Subtype.ext (by
        have h1 : e ⟨x, hxU x⟩ = (⟨p, hp⟩, (e ⟨x, hxU x⟩).2) :=
          Prod.ext (Subtype.ext ((he _).trans x.2)) rfl
        show ((e.symm (⟨p, hp⟩, (e ⟨x, hxU x⟩).2) : ↥(h ⁻¹' U)) : N) = x
        rw [← h1, e.symm_apply_apply])
      right_inv := fun w => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let arc : Ioo (-1 : ℝ) 1 → U := fun t =>
    ⟨p * Circle.exp (ε * t), hεU _ (by
      rw [abs_mul, abs_of_pos hε]
      exact mul_lt_of_lt_one_right hε (abs_lt.2 t.2))⟩
  have habs : ∀ t : Ioo (-1 : ℝ) 1, |ε * (t : ℝ)| < ε := fun t => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε (abs_lt.2 t.2)
  have harc : IsOpenEmbedding arc := by
    refine IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal ?_
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective ?_ fun t t' htt => ?_
    · exact ((Homeomorph.mulLeft p).isLocalHomeomorph.comp (isLocalHomeomorph_circleExp.comp
        ((Homeomorph.mulLeft₀ ε hε.ne').isLocalHomeomorph.comp
          isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph)))
    · exact Subtype.ext (mul_left_cancel₀ hε.ne' (hsmall _ _ (habs t) (habs t')
        (mul_left_cancel htt)))
  let Ψ : ↥(h ⁻¹' {p}) × Ioo (-1 : ℝ) 1 → N := fun z => (e.symm (arc z.2, τ z.1) : ↥(h ⁻¹' U))
  have hΨ : IsOpenEmbedding Ψ :=
    (hU.preimage h.continuous).isOpenEmbedding_subtypeVal.comp (e.symm.isOpenEmbedding.comp
      ((harc.prodMap τ.isOpenEmbedding).comp (Homeomorph.prodComm _ _).isOpenEmbedding))
  have hΨh : ∀ z, h (Ψ z) = p * Circle.exp (ε * z.2) := fun z =>
    (he _).symm.trans (by rw [e.apply_symm_apply])
  have hΨ0 : ∀ x, Ψ (x, ⟨0, by norm_num⟩) = x := fun x => by
    have : arc ⟨0, by norm_num⟩ = ⟨p, hp⟩ := Subtype.ext (by simp [arc])
    show ((e.symm (arc ⟨0, _⟩, τ x) : ↥(h ⁻¹' U)) : N) = x
    rw [this]
    exact congrArg Subtype.val (τ.symm_apply_apply x)
  -- the collar is the lift of the product into the band
  have hlift : ∀ z, Ψ z ∈ range fun a : B => q a := fun z => by
    obtain ⟨y, hy⟩ := hqs (Ψ z) (r₀ + ε * z.2 - L (Ψ z)) (by
      have h2 := (hL (Ψ z)).symm.trans (hΨh z)
      rw [eq_comm, Circle.exp_sub, Circle.exp_add, ← mul_div_assoc, ← mul_assoc, hr₀, ← h2,
        mul_div_cancel_right])
    refine ⟨⟨(r₀ + ε * z.2 - L (Ψ z), y), ?_⟩, hy⟩
    show |r₀ + ε * z.2 - L (Ψ z) + L (q _) - r₀| < ε
    rw [hy, show r₀ + ε * (z.2 : ℝ) - L (Ψ z) + L (Ψ z) - r₀ = ε * z.2 by ring]
    exact habs _
  let c : ↥(h ⁻¹' {p}) × Ioo (-1 : ℝ) 1 → ℝ × F := fun z =>
    (hqB.isEmbedding.toHomeomorph.symm ⟨Ψ z, hlift z⟩).1
  have hqc : ∀ z, q (c z) = Ψ z := fun z =>
    congrArg Subtype.val (hqB.isEmbedding.toHomeomorph.apply_symm_apply ⟨Ψ z, hlift z⟩)
  have hcB : ∀ z, c z ∈ B := fun z => (hqB.isEmbedding.toHomeomorph.symm ⟨Ψ z, hlift z⟩).2
  have hcΘ : ∀ z, Θ (c z) = ε * z.2 := fun z => hsmall _ _ (hcB z) (habs _)
    (mul_left_cancel ((hΘ (c z)).symm.trans ((congrArg h (hqc z)).trans (hΨh z))))
  refine ⟨ε, c, hε, hεπ, ?_, by rwa [show q ∘ c = Ψ from funext hqc], hcΘ,
    fun z => by rw [hqc, hΨh], fun x => by rw [hqc, hΨ0], Subset.antisymm
      (range_subset_iff.2 hcB) fun a ha => ?_⟩
  · exact hB.isOpenEmbedding_subtypeVal.comp (hqB.isEmbedding.toHomeomorph.symm.isOpenEmbedding.comp
      (IsOpenEmbedding.of_comp _ hqB.isOpen_range.isOpenEmbedding_subtypeVal
        (show IsOpenEmbedding (Subtype.val ∘ fun z => (⟨Ψ z, hlift z⟩ : range fun a : B => q a))
          from hΨ)))
  · -- a point of the band lies over the product
    have ha' : |Θ a| < ε := ha
    have hqa : q a ∈ h ⁻¹' U := by rw [mem_preimage, hΘ]; exact hεU _ ha'
    let t : Ioo (-1 : ℝ) 1 := ⟨Θ a / ε, by
      have := abs_lt.1 ha'
      constructor
      · rw [lt_div_iff₀ hε]; linarith
      · rw [div_lt_one hε]; exact this.2⟩
    let x := τ.symm (e ⟨q a, hqa⟩).2
    refine ⟨(x, t), hinj (hcB _) ha ((hqc _).trans ?_)⟩
    show ((e.symm (arc t, τ x) : ↥(h ⁻¹' U)) : N) = q a
    rw [τ.apply_symm_apply, show arc t = (e ⟨q a, hqa⟩).1 from Subtype.ext (by
      rw [he]
      show p * Circle.exp (ε * (Θ a / ε)) = h (q a)
      rw [mul_div_cancel₀ _ hε.ne', hΘ]), Prod.mk.eta, e.symm_apply_apply]

end Topology.CircleBundle
