import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Covering.AddCircle
import Canon.Lemmas.Disproofs.FactorizationHomology.Trochoid
import Canon.Lemmas.Disproofs.FactorizationHomology.Tube

/-!
# A tube around the trochoid

The trochoid in the solid torus has arbitrarily thin tubes: open embeddings of the solid torus in
itself that map the core onto the trochoid.  The parameter is changed so that the tube maps each of
three sectors of the solid torus into itself.

## Main definitions

* `Disproofs.Trochoid.tube`: a map of the solid torus that is an embedding near the core.
* `Disproofs.Trochoid.arc`: the three arcs under the sectors.

## Main results

* `Disproofs.Trochoid.exists_tube`: a thin tube around the trochoid.
-/

open Set Real Topology Filter

namespace Disproofs

/-- A continuously differentiable map is a local homeomorphism at the points at which its derivative
is injective. -/
theorem isLocalHomeomorphOn_of_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : F → F} (hf : ContDiff ℝ 1 f) {s : Set F}
    (h : ∀ x ∈ s, ∀ v, fderiv ℝ f x v = 0 → v = 0) : IsLocalHomeomorphOn f s := fun x hx => by
  have := FiniteDimensional.complete ℝ F
  let L : F ≃L[ℝ] F := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f x : F →ₗ[ℝ] F)
    ((injective_iff_map_eq_zero _).2 (h x hx))).toContinuousLinearEquiv
  have hL : HasStrictFDerivAt f (L : F →L[ℝ] F) x := by
    convert hf.contDiffAt.hasStrictFDerivAt one_ne_zero
    ext v
    rfl
  exact ⟨hL.toOpenPartialHomeomorph f, hL.mem_toOpenPartialHomeomorph_source,
    (hL.toOpenPartialHomeomorph_coe).symm⟩

namespace Trochoid

/-- The tube around the trochoid on the universal cover of the solid torus: the plane is spanned by
the vertical direction and by the normal of the projection of the curve. -/
noncomputable def tubeLift (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((-cos (2 * π * q.2) + q.1.1 * (1 - 2 * π * cos (2 * π * q.2)),
    -(sin (2 * π * q.2) * cos (2 * π * q.2)) + q.1.2),
    q.2 - sin (2 * π * q.2) - q.1.1 * (2 * π * sin (2 * π * q.2)))

theorem contDiff_tubeLift : ContDiff ℝ 1 tubeLift := by
  unfold tubeLift
  fun_prop

/-- The derivative of the tube is injective at the points of the core. -/
theorem eq_zero_of_fderiv_tubeLift {u : ℝ} {v : (ℝ × ℝ) × ℝ}
    (h : fderiv ℝ tubeLift (0, u) v = 0) : v = 0 := by
  obtain ⟨⟨b, a⟩, w⟩ := v
  have hl : HasDerivAt (fun t : ℝ => ((0, u) : (ℝ × ℝ) × ℝ) + t • ((b, a), w)) ((b, a), w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((b, a), w)).const_add ((0, u) : (ℝ × ℝ) × ℝ)
  have h₁ := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (l := tubeLift)
    (l' := fderiv ℝ tubeLift (0, u)) (by simpa using
      ((contDiff_tubeLift.differentiable one_ne_zero) (0, u)).hasFDerivAt) hl
  rw [h] at h₁
  have hi : HasDerivAt (fun t : ℝ => 2 * π * (u + t * w)) (2 * π * w) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const w).const_add u).const_mul (2 * π)
  have hs := hi.sin
  have hc := hi.cos
  have hb (c : ℝ) : HasDerivAt (fun t : ℝ => t * c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  have h₂ := ((hc.neg.add ((hb b).mul ((hc.const_mul (2 * π)).const_sub 1))).prodMk
    ((hs.mul hc).neg.add (hb a))).prodMk
      ((((hb w).const_add u).sub hs).sub ((hb b).mul (hs.const_mul (2 * π))))
  have h₃ := h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun t => by simp [tubeLift]))
  simp only [zero_mul, add_zero] at h₃
  obtain ⟨h₄, h₅⟩ := Prod.mk.inj h₃
  obtain ⟨h₄, h₆⟩ := Prod.mk.inj h₄
  have hsc := sin_sq_add_cos_sq (2 * π * u)
  set S := sin (2 * π * u)
  set C := cos (2 * π * u)
  have hpos : 0 < (2 * π * S) ^ 2 + (1 - 2 * π * C) ^ 2 := by
    have h : (2 * π * S) ^ 2 + (1 - 2 * π * C) ^ 2 = (2 * π - 1) ^ 2 + 4 * π * (1 - C) := by
      linear_combination 4 * π ^ 2 * hsc
    have h2 := two_le_pi
    have hC : C ≤ 1 := cos_le_one _
    rw [h]
    nlinarith
  have hw : w = 0 := by
    have : w * ((2 * π * S) ^ 2 + (1 - 2 * π * C) ^ 2) = 0 := by
      linear_combination -(2 * π * S) * h₄ - (1 - 2 * π * C) * h₅
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have hb' : b = 0 := by
    have : b * ((2 * π * S) ^ 2 + (1 - 2 * π * C) ^ 2) = 0 := by
      linear_combination -(1 - 2 * π * C) * h₄ + (2 * π * S) * h₅
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have ha : a = 0 := by
    rw [hw] at h₆
    simpa using h₆.symm
  rw [hw, hb', ha]
  rfl

/-- The trochoid has no double points. -/
theorem param_injective {u u' : ℝ} (h : param u = param u') : ∃ n : ℤ, u = u' + n * 30 := by
  obtain ⟨h, hx⟩ := Prod.mk.inj h
  obtain ⟨hy, hz⟩ := Prod.mk.inj h
  obtain ⟨n, hn⟩ := coe_addCircle_eq_iff.1 hx
  obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.1 (neg_injective hy)
  · have hu : u' = u + k := by
      have := pi_pos
      field_simp at hk
      linarith
    have hs : sin (2 * π * u') = sin (2 * π * u) := by
      rw [hk, show 2 * k * π + 2 * π * u = 2 * π * u + k * (2 * π) by ring, sin_add_int_mul_two_pi]
    exact ⟨n, by rw [hs] at hn; linarith⟩
  · have hu : u' = k - u := by
      have := pi_pos
      field_simp at hk
      linarith
    have hs : sin (2 * π * u') = -sin (2 * π * u) := by
      rw [hk, show 2 * k * π - 2 * π * u = -(2 * π * u) + k * (2 * π) by ring,
        sin_add_int_mul_two_pi, sin_neg]
    rw [hs, ← neg_injective hy] at hz
    rw [hs] at hn
    have hsc : sin (2 * π * u) * cos (2 * π * u) = 0 := by linarith
    rcases mul_eq_zero.1 hsc with h0 | h0
    · exact ⟨n, by rw [h0] at hn; linarith⟩
    · have h1 : sin (2 * π * u) = 1 ∨ sin (2 * π * u) = -1 :=
        mul_self_eq_one_iff.1 (by simpa [h0, sq] using sin_sq_add_cos_sq (2 * π * u))
      obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * u = m := by
        rcases h1 with h1 | h1
        · exact ⟨k + 2 + n * 30, by push_cast; rw [h1] at hn; linarith⟩
        · exact ⟨k - 2 + n * 30, by push_cast; rw [h1] at hn; linarith⟩
      have h2 : sin (2 * π * u) = 0 := by
        rw [show 2 * π * u = m * π by rw [← hm]; ring, sin_int_mul_pi]
      norm_num [h2] at h1

/-- A change of the parameter of the trochoid that moves the ends of the three sectors inwards. -/
noncomputable def warp (t : ℝ) : ℝ :=
  t - 6 / 5 * sin (π * t / 5)

theorem strictMono_warp : StrictMono warp := by
  refine strictMono_of_deriv_pos fun t => ?_
  have h : HasDerivAt warp (1 - 6 / 5 * (cos (π * t / 5) * (π / 5))) t := by
    have h₁ : HasDerivAt (fun t : ℝ => π * t / 5) (π / 5) t := by
      simpa using ((hasDerivAt_id t).const_mul π).div_const 5
    exact (hasDerivAt_id t).sub (h₁.sin.const_mul (6 / 5))
  rw [h.deriv]
  have h₁ := cos_le_one (π * t / 5)
  have h₂ := pi_le_four
  have h₃ := pi_pos
  nlinarith

theorem continuous_warp : Continuous warp := by
  unfold warp
  fun_prop

theorem abs_warp_sub_le (t : ℝ) : |warp t - t| ≤ 6 / 5 := by
  have h := abs_sin_le_one (π * t / 5)
  rw [warp, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (by norm_num)]
  linarith

theorem warp_add_int_mul (t : ℝ) (n : ℤ) : warp (t + n * 10) = warp t + n * 10 := by
  rw [warp, warp, show π * (t + n * 10) / 5 = π * t / 5 + n * (2 * π) by ring,
    sin_add_int_mul_two_pi]
  ring

/-- The change of the parameter as a homeomorphism. -/
noncomputable def warpHomeomorph : ℝ ≃ₜ ℝ :=
  (strictMono_warp.orderIsoOfSurjective warp (continuous_warp.surjective
    (tendsto_atTop_mono (fun t => by linarith [(abs_le.1 (abs_warp_sub_le t)).1])
      (tendsto_atTop_add_const_right _ (-(6 / 5)) (f := fun t => t) tendsto_id))
    (tendsto_atBot_mono (fun t => by linarith [(abs_le.1 (abs_warp_sub_le t)).2])
      (tendsto_atBot_add_const_right _ (6 / 5) (f := fun t => t) tendsto_id)))).toHomeomorph

/-- The projection of the universal cover of the solid torus. -/
def cover : (ℝ × ℝ) × ℝ → SolidTorus :=
  Prod.map id fun x : ℝ => (x : AddCircle (30 : ℝ))

theorem isLocalHomeomorph_cover : IsLocalHomeomorph cover := fun x => by
  obtain ⟨φ, hφ, h⟩ := AddCircle.isLocalHomeomorph_coe (30 : ℝ) x.2
  exact ⟨(OpenPartialHomeomorph.refl _).prod φ, ⟨trivial, hφ⟩, by rw [cover, h]; rfl⟩

theorem surjective_cover : Function.Surjective cover :=
  Function.surjective_id.prodMap Quotient.mk''_surjective

theorem tubeLift_add_intCast (v : ℝ × ℝ) (u : ℝ) (n : ℤ) :
    tubeLift (v, u + n) = ((tubeLift (v, u)).1, (tubeLift (v, u)).2 + n) := by
  have h : 2 * π * (u + n) = 2 * π * u + n * (2 * π) := by ring
  simp only [tubeLift, h, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  congr 1
  ring

theorem periodic_tube (v : ℝ × ℝ) :
    Function.Periodic (fun t => cover (tubeLift (v, warp t))) 30 := fun t => by
  have h : warp (t + 30) = warp t + (30 : ℤ) := by
    simpa [show (3 : ℝ) * 10 = 30 by norm_num] using warp_add_int_mul t 3
  simp only [h, tubeLift_add_intCast]
  exact Prod.ext rfl (AddCircle.coe_add_period _ _)

/-- The tube around the trochoid. -/
noncomputable def tube (q : SolidTorus) : SolidTorus :=
  (periodic_tube q.1).lift q.2

theorem tube_comp_cover :
    tube ∘ cover = cover ∘ tubeLift ∘ Prod.map id warpHomeomorph :=
  rfl

theorem isLocalHomeomorphOn_tube : IsLocalHomeomorphOn tube ({0} ×ˢ univ) := by
  have h₁ : IsLocalHomeomorphOn tubeLift ({0} ×ˢ univ) :=
    isLocalHomeomorphOn_of_contDiff contDiff_tubeLift <| by
      rintro ⟨_, u⟩ ⟨rfl, -⟩ v hv
      exact eq_zero_of_fderiv_tubeLift hv
  have h₂ : IsLocalHomeomorphOn (tubeLift ∘ Prod.map id warpHomeomorph) ({0} ×ˢ univ) :=
    h₁.comp (fun x _ => ((Homeomorph.refl _).prodCongr warpHomeomorph).isLocalHomeomorph x)
      fun x (hx : x ∈ {0} ×ˢ univ) => ⟨hx.1, trivial⟩
  have h₃ : IsLocalHomeomorphOn (cover ∘ tubeLift ∘ Prod.map id warpHomeomorph) ({0} ×ˢ univ) :=
    IsLocalHomeomorphOn.comp (t := univ) (fun x _ => isLocalHomeomorph_cover x) h₂ (mapsTo_univ _ _)
  rw [← tube_comp_cover] at h₃
  refine (h₃.of_comp_right fun x _ => isLocalHomeomorph_cover x).mono fun x hx => ?_
  obtain ⟨y, rfl⟩ := surjective_cover x
  exact ⟨y, hx, rfl⟩

theorem continuous_tube : Continuous tube := by
  refine (isLocalHomeomorph_cover.isOpenMap.isQuotientMap isLocalHomeomorph_cover.continuous
    surjective_cover).continuous_iff.2 ?_
  rw [tube_comp_cover]
  exact isLocalHomeomorph_cover.continuous.comp (contDiff_tubeLift.continuous.comp
    ((Homeomorph.refl _).prodCongr warpHomeomorph).continuous)

/-- The core of the tube is the trochoid. -/
theorem tube_zero_coe (t : ℝ) : tube (0, (t : AddCircle (30 : ℝ))) = param (warp t) := by
  change cover (tubeLift (0, warp t)) = _
  simp [tubeLift, param, cover]

theorem image_tube : tube '' ({0} ×ˢ univ) = knot := by
  ext p
  constructor
  · rintro ⟨⟨_, θ⟩, ⟨rfl, -⟩, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨_, (tube_zero_coe t).symm⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨t, rfl⟩ := warpHomeomorph.surjective u
    exact ⟨(0, (t : AddCircle (30 : ℝ))), ⟨rfl, trivial⟩, tube_zero_coe t⟩

theorem injOn_tube : InjOn tube ({0} ×ˢ univ) := by
  rintro ⟨_, θ⟩ ⟨rfl, -⟩ ⟨_, θ'⟩ ⟨rfl, -⟩ h
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective θ'
  obtain ⟨n, hn⟩ := param_injective (((tube_zero_coe t).symm.trans h).trans (tube_zero_coe t'))
  have h₁ : warp t = warp (t' + (n * 3 : ℤ) * 10) := by
    rw [warp_add_int_mul, hn]
    push_cast
    ring
  have h₂ := strictMono_warp.injective h₁
  refine Prod.ext rfl (coe_addCircle_eq_iff.2 ⟨n, ?_⟩)
  rw [h₂]
  push_cast
  ring

/-- Three open arcs that cover the circle. -/
def arc (i : Fin 3) : Set (AddCircle (30 : ℝ)) :=
  (fun t : ℝ => (t : AddCircle (30 : ℝ))) '' Ioo (10 * i - 5 / 2) (10 * i + 25 / 2)

theorem isOpen_arc (i : Fin 3) : IsOpen (arc i) :=
  (AddCircle.isLocalHomeomorph_coe (30 : ℝ)).isOpenMap _ isOpen_Ioo

/-- The trochoid passes over the points of the closure of an arc inside this arc. -/
theorem param_warp_mem_arc {i : Fin 3} {t : ℝ}
    (ht : t ∈ Icc (10 * i - 5 / 2 : ℝ) (10 * i + 25 / 2)) : (param (warp t)).2 ∈ arc i := by
  have h₁ : warp (-(5 / 2) + (i : ℤ) * 10) = -(5 / 2) + 6 / 5 + i * 10 := by
    rw [warp_add_int_mul, warp, show π * -(5 / 2) / 5 = -(π / 2) by ring, sin_neg, sin_pi_div_two,
      Int.cast_natCast]
    ring
  have h₂ : warp (5 / 2 + ((i : ℤ) + 1 : ℤ) * 10) = 5 / 2 - 6 / 5 + (i + 1) * 10 := by
    rw [warp_add_int_mul, warp, show π * (5 / 2) / 5 = π / 2 by ring, sin_pi_div_two]
    push_cast
    ring
  have h₃ := strictMono_warp.monotone (a := -(5 / 2) + (i : ℤ) * 10) (b := t)
    (by push_cast; linarith [ht.1])
  have h₄ := strictMono_warp.monotone (a := t) (b := 5 / 2 + ((i : ℤ) + 1 : ℤ) * 10)
    (by push_cast; linarith [ht.2])
  have h₅ := abs_le.1 (abs_sin_le_one (2 * π * warp t))
  exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩

/-- **A thin tube around the trochoid** that maps each of the three sectors into itself. -/
theorem exists_tube {O : Set SolidTorus} (hO : IsOpen O) (hK : knot ⊆ O) :
    ∃ g : SolidTorus → SolidTorus, IsOpenEmbedding g ∧ g '' ({0} ×ˢ univ) = knot ∧ range g ⊆ O ∧
      ∀ i, MapsTo g (univ ×ˢ arc i) (univ ×ˢ arc i) := by
  let c (i : Fin 3) : Set (AddCircle (30 : ℝ)) :=
    (fun t : ℝ => (t : AddCircle (30 : ℝ))) '' Icc (10 * i - 5 / 2) (10 * i + 25 / 2)
  have hc (i : Fin 3) : IsClosed (c i) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' (30 : ℝ))).isClosed
  let O' : Set SolidTorus := tube ⁻¹' O ∩ ⋂ i, ((univ ×ˢ c i)ᶜ ∪ tube ⁻¹' (univ ×ˢ arc i))
  have hO' : IsOpen O' := (hO.preimage continuous_tube).inter (isOpen_iInter_of_finite fun i =>
    (isClosed_univ.prod (hc i)).isOpen_compl.union
      ((isOpen_univ.prod (isOpen_arc i)).preimage continuous_tube))
  have hcO : {0} ×ˢ univ ⊆ O' := by
    rintro ⟨v, θ⟩ ⟨hv, -⟩
    refine ⟨hK (image_tube ▸ mem_image_of_mem _ ⟨hv, trivial⟩), mem_iInter.2 fun i =>
      or_iff_not_imp_left.2 fun h => ⟨trivial, ?_⟩⟩
    obtain ⟨-, t, ht, rfl⟩ := not_not.1 h
    obtain rfl : v = 0 := hv
    rw [tube_zero_coe]
    exact param_warp_mem_arc ht
  obtain ⟨s, hs, hs₀, hsO, hg⟩ :=
    exists_isOpenEmbedding_tube isLocalHomeomorphOn_tube injOn_tube hO' hcO
  refine ⟨_, hg, ?_, range_subset_iff.2 fun x => (hsO x.1 x.2).1, fun i x hx => ?_⟩
  · rw [← image_tube]
    refine image_congr ?_
    rintro ⟨_, θ⟩ ⟨rfl, -⟩
    exact congrArg (fun v => tube (v, θ)) hs₀
  · exact (mem_iInter.1 (hsO x.1 x.2).2 i).resolve_left
      (not_not.2 ⟨trivial, image_mono Ioo_subset_Icc_self hx.2⟩)

end Trochoid

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
