/-
The two ends of a strip in a page run oppositely along the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.StripEnds
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold3.OrientedSurgery

/-!
# The directions of the ends of a strip

A strip immersed in a page, turned with the pages, is an immersion of an open set of space.  In
positively oriented tubes its two straight ends therefore run in opposite directions along the
binding.

## Main results

* `FarFloer.Contact.mul_neg_of_straight_ends`: the directions are opposite.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Contact

/-- A map of a space that preserves a constant orientation has positive determinant. -/
theorem det_pos_of_preservesAt_ofModel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {oV : _root_.Orientation ℝ V (Fin (Module.finrank ℝ V))} {F : V → V}
    {z : V} (h : (Manifold.Orientation.ofModel 𝓘(ℝ, V) oV).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, V) oV) F z) : 0 < (fderiv ℝ F z).det := by
  obtain ⟨A₀, hA, hAo⟩ := h
  let A : V ≃ₗ[ℝ] V := A₀
  have hA' : (A : V →ₗ[ℝ] V) = (fderiv ℝ F z : V →ₗ[ℝ] V) := LinearMap.ext fun v => by
    rw [← mfderiv_eq_fderiv]
    exact hA v
  show 0 < LinearMap.det (fderiv ℝ F z : V →ₗ[ℝ] V)
  rw [← hA']
  exact (_root_.Orientation.map_eq_iff_det_pos oV A (Fintype.card_fin _)).1
    ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo)

/-- The straight end of a strip in tube coordinates, turned with the pages. -/
def turnedEnd (t c l m : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (t + c * p.1, Complex.exp ((p.2.im : ℂ) * Complex.I) * ((l + m * p.2.re : ℝ) : ℂ))

/-- The differential of a turned end at a real point. -/
theorem exists_hasFDerivAt_turnedEnd (t c l m : ℝ) (u s : ℝ) :
    ∃ D : ℝ × ℂ →L[ℝ] ℝ × ℂ, HasFDerivAt (turnedEnd t c l m) D (u, (s : ℂ)) ∧
      D.det = c * (m * (l + m * s)) := by
  let re : ℝ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let im : ℝ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let C : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (m • Complex.reCLM) +
    Complex.imCLM.smulRight (((l + m * s : ℝ) : ℂ) * Complex.I)
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => t + c * p.1) (c • ContinuousLinearMap.fst ℝ ℝ ℂ)
      (u, (s : ℂ)) := (hasFDerivAt_fst.const_mul c).const_add t
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => Complex.exp ((p.2.im : ℂ) * Complex.I))
      (Complex.exp ((((u, (s : ℂ)) : ℝ × ℂ).2.im : ℂ) * Complex.I) •
        (Complex.I • (Complex.ofRealCLM.comp im))) (u, (s : ℂ)) :=
    (((Complex.ofRealCLM.comp im).hasFDerivAt (x := (u, (s : ℂ)))).mul_const Complex.I).cexp
  have h3 : HasFDerivAt (fun p : ℝ × ℂ => ((l + m * p.2.re : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (m • re)) (u, (s : ℂ)) :=
    Complex.ofRealCLM.hasFDerivAt.comp (u, (s : ℂ)) ((re.hasFDerivAt.const_mul m).const_add l)
  refine ⟨(c • ContinuousLinearMap.id ℝ ℝ).prodMap C, ?_, ?_⟩
  · refine (h1.prodMk (h2.mul h3)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    refine Prod.ext (by simp) ?_
    simp [C, re, im]
    ring
  · show LinearMap.det ((c • LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (C : ℂ →ₗ[ℝ] ℂ)) = _
    rw [LinearMap.det_prodMap, LinearMap.det_ring, ← LinearMap.det_toMatrix Complex.basisOneI,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, C]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- A map that is a turned end near a point preserves orientation there just if the determinant
is positive. -/
theorem preservesAt_iff_of_turnedEnd {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) {Φ : ℝ × ℂ → M} {i : Fin n} {t c l m u s : ℝ}
    (he : Φ =ᶠ[𝓝 ((u, (s : ℂ)) : ℝ × ℂ)] T i ∘ turnedEnd t c l m)
    (hD : c * (m * (l + m * s)) ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      o Φ (u, (s : ℂ)) ↔ 0 < c * (m * (l + m * s)) := by
  set st := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  obtain ⟨D, hDf, hDd⟩ := exists_hasFDerivAt_turnedEnd t c l m u s
  have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (turnedEnd t c l m (u, (s : ℂ))) :=
    (contMDiff_tube_self T i _).mdifferentiableAt (by simp)
  have hψd := hDf.differentiableAt.mdifferentiableAt
  have hpos : 0 < c * (m * (l + m * s)) → st.PreservesAt o Φ (u, (s : ℂ)) := fun h =>
    (Manifold.Orientation.PreservesAt.comp (hT i _)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
        (by rw [hDf.fderiv, hDd]; exact h)) hTd hψd).congr_of_eventuallyEq he.symm
  refine ⟨fun h => ?_, hpos⟩
  by_contra hn
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (turnedEnd t c l m) (u, (s : ℂ))) := by
    rw [mfderiv_eq_fderiv, hDf.fderiv]
    exact (LinearMap.equivOfDetNeZero (D : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) (hDd.trans_ne hD)).bijective
  have hneg : st.PreservesAt (-st) (turnedEnd t c l m) (u, (s : ℂ)) :=
    (Manifold.Orientation.preservesAt_or_neg st st hbij).resolve_left fun hp => hn (by
      have := det_pos_of_preservesAt_ofModel hp
      rwa [hDf.fderiv, hDd] at this)
  exact (h.congr_of_eventuallyEq he).not_neg
    (Manifold.Orientation.PreservesAt.comp (o'' := -o)
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hT i _)) hneg hTd hψd)

variable [T2Space M] [CompactSpace M]

/-- **The two ends of a strip in a page run oppositely along the binding.** -/
theorem mul_neg_of_straight_ends {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {F : ℝ × ℝ → M} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F (Ioo 0 1 ×ˢ Ioo (-ε) ε))
    (himm : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-ε) ε, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p))
    (hpage : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-ε) ε, π (F p) = -1 ∧ F p ∉ ⋃ i, range (L i))
    {i₁ i₀ : Fin n} {t₁ t₀ c₁ c₀ k₁ k₀ : ℝ} (hc₁ : c₁ ≠ 0) (hc₀ : c₀ ≠ 0)
    (hk₁ : 0 < k₁) (hk₀ : 0 < k₀) (hk₁' : k₁ * δ ≤ 1) (hk₀' : k₀ * δ ≤ 1)
    (h₁ : ∀ s ∈ Ioo (1 - δ) 1, ∀ u ∈ Ioo (-ε) ε,
      F (s, u) = T i₁ (t₁ + c₁ * u, ((-(k₁ * (1 - s)) : ℝ) : ℂ)))
    (h₀ : ∀ s ∈ Ioo 0 δ, ∀ u ∈ Ioo (-ε) ε,
      F (s, u) = T i₀ (t₀ + c₀ * u, ((-(k₀ * s) : ℝ) : ℂ))) :
    c₁ * c₀ < 0 := by
  obtain ⟨H, hH, -, ⟨-, hH0, hfix, hang⟩, htube⟩ := exists_pageTurn hsm hπ
  let U : Set (ℝ × ℂ) := {p | (p.2.re, p.1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-ε) ε}
  have hUo : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).preimage (by fun_prop)
  let g : ℝ × ℂ → ℝ × ℝ := fun p => (p.2.re, p.1)
  let gL : ℝ × ℂ →L[ℝ] ℝ × ℝ := (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
    (ContinuousLinearMap.fst ℝ ℝ ℂ)
  let Φ : ℝ × ℂ → M := fun p => H p.2.im (F (g p))
  have hΦ : ∀ p ∈ U, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ p := fun p hp => by
    refine (hH _).comp (f := fun q : ℝ × ℂ => (q.2.im, F (g q))) p
      ((Complex.imCLM.comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ)).contDiff.contMDiff.contMDiffAt.prodMk ?_)
    exact (hF.contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)).comp p
      gL.contDiff.contMDiff.contMDiffAt
  let V : Set (ℝ × ℂ) := U ∩ {p | p.2.im = 0}
  have hV : IsPreconnected V := by
    refine (Convex.inter ?_ ?_).isPreconnected
    · exact ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (-ε) ε)).linear_preimage gL.toLinearMap
    · exact (convex_singleton (0 : ℝ)).linear_preimage
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).toLinearMap
  have hbij : ∀ p ∈ V, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p) := by
    intro p hp
    obtain ⟨hpU, hp0⟩ := hp
    obtain ⟨hπp, hBp⟩ := hpage _ hpU
    have hΦp : Φ p = F (g p) := by
      show H p.2.im (F (g p)) = F (g p)
      rw [show p.2.im = 0 from hp0]
      exact hH0 _
    let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p
    -- the angle turns with the imaginary part
    have hturn : π ∘ Φ =ᶠ[𝓝 p] fun q => -Complex.exp ((q.2.im : ℂ) * Complex.I) := by
      filter_upwards [hUo.mem_nhds hpU] with q hq
      obtain ⟨hπq, hBq⟩ := hpage _ hq
      show π ((H q.2.im).toHomeomorph (F (g q))) = _
      rw [hang _ _ hBq, show π (F (g q)) = -1 from hπq, Circle.coe_exp]
      ring
    have hexp : HasFDerivAt (fun q : ℝ × ℂ => -Complex.exp ((q.2.im : ℂ) * Complex.I))
        (-(Complex.exp ((p.2.im : ℂ) * Complex.I) • (Complex.I • (Complex.ofRealCLM.comp
          (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))))) p :=
      ((((Complex.ofRealCLM.comp (Complex.imCLM.comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))).hasFDerivAt).mul_const Complex.I).cexp).neg
    have hker : ∀ v, D v = 0 → v.2.im = 0 := fun v hv => by
      have h1 := mfderiv_comp_apply p (g := π) (f := Φ)
        ((hsm (Φ p) (by rw [hΦp]; exact hBp)).1.mdifferentiableAt (by simp))
        ((hΦ p hpU).mdifferentiableAt (by simp)) v
      rw [hturn.mfderiv_eq, mfderiv_eq_fderiv, hexp.fderiv] at h1
      have h2 : (-(Complex.exp ((p.2.im : ℂ) * Complex.I) • (Complex.I •
          ((v.2.im : ℝ) : ℂ)))) = 0 := h1.trans ((congrArg _ hv).trans (map_zero _))
      simpa using h2
    -- along the page it is the strip
    let emb : ℝ × ℝ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
    have hemb : emb (g p) = p := Prod.ext rfl (Complex.ext (by simp [g, emb])
      (by simp [g, emb, show p.2.im = 0 from hp0]))
    have hrest : Φ ∘ emb = F := funext fun q => by
      show H (emb q).2.im (F (g (emb q))) = F q
      have : (emb q).2.im = 0 := by simp [emb]
      rw [this, show g (emb q) = q from Prod.ext (by simp [g, emb]) (by simp [g, emb])]
      exact hH0 _
    have hinj : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
      have him := hker v hv
      have hv' : emb (g v) = v := Prod.ext rfl (Complex.ext (by simp [g, emb])
        (by simp [g, emb, him]))
      have h1 := mfderiv_comp_apply (g p) (g := Φ) (f := emb)
        (by rw [hemb]; exact (hΦ p hpU).mdifferentiableAt (by simp))
        emb.differentiableAt.mdifferentiableAt (g v)
      rw [hrest, hemb, mfderiv_eq_fderiv, emb.fderiv] at h1
      have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F (g p) (g v) = 0 :=
        h1.trans ((congrArg D hv').trans hv)
      exact hv'.symm.trans ((congrArg emb
        ((injective_iff_map_eq_zero _).1 (himm _ hpU) _ h2)).trans (map_zero emb))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 hinj⟩
  -- the two ends
  have hend : ∀ (i : Fin n) (t c l m s : ℝ), s ∈ Ioo (0 : ℝ) 1 → (∀ᶠ q : ℝ × ℂ in 𝓝 (0, (s : ℂ)),
      F (g q) = T i (t + c * q.1, ((l + m * q.2.re : ℝ) : ℂ)) ∧ |l + m * q.2.re| ≤ 1) →
      Φ =ᶠ[𝓝 ((0, (s : ℂ)) : ℝ × ℂ)] T i ∘ turnedEnd t c l m := by
    intro i t c l m s hs hev
    filter_upwards [hev] with q ⟨hq, hq1⟩
    show H q.2.im (F (g q)) = _
    rw [hq, htube i (t + c * q.1, _) (by rwa [Complex.norm_real]), Circle.coe_exp]
    rfl
  set s₁ := 1 - δ / 2 with hs₁
  have hmem : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → ((0, (s : ℂ)) : ℝ × ℂ) ∈ V := fun hs =>
    ⟨⟨by simpa using hs, by simp [hε]⟩, by simp⟩
  have hs1' : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hs0' : δ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have e₁ := hend i₁ t₁ c₁ (-k₁) k₁ s₁ hs1' (by
    filter_upwards [((isOpen_Ioo.prod isOpen_Ioo).preimage (f := g) (by fun_prop)).mem_nhds
      (show g (0, (s₁ : ℂ)) ∈ Ioo (1 - δ) 1 ×ˢ Ioo (-ε) ε from
        ⟨⟨by simp [g]; linarith, by simp [g]; linarith⟩, by simp [g, hε]⟩)] with q hq
    refine ⟨(h₁ _ hq.1 _ hq.2).trans (by congr 3; simp [g]; ring), abs_le.2 ⟨?_, ?_⟩⟩
    · nlinarith [hq.1.1]
    · nlinarith [hq.1.2])
  have e₀ := hend i₀ t₀ c₀ 0 (-k₀) (δ / 2) hs0' (by
    filter_upwards [((isOpen_Ioo.prod isOpen_Ioo).preimage (f := g) (by fun_prop)).mem_nhds
      (show g (0, ((δ / 2 : ℝ) : ℂ)) ∈ Ioo 0 δ ×ˢ Ioo (-ε) ε from
        ⟨⟨by simp [g]; linarith, by simp [g]; linarith⟩, by simp [g, hε]⟩)] with q hq
    refine ⟨(h₀ _ hq.1 _ hq.2).trans (by congr 3; simp [g]), abs_le.2 ⟨?_, ?_⟩⟩
    · nlinarith [hq.1.2]
    · nlinarith [hq.1.1])
  have hd₁ : k₁ * (-k₁ + k₁ * s₁) < 0 := by rw [hs₁]; nlinarith [mul_pos hk₁ hδ]
  have hd₀ : 0 < -k₀ * (0 + -k₀ * (δ / 2)) := by nlinarith [mul_pos (mul_pos hk₀ hk₀) hδ]
  have i₁' := preservesAt_iff_of_turnedEnd hT e₁ (mul_ne_zero hc₁ hd₁.ne)
  have i₀' := preservesAt_iff_of_turnedEnd hT e₀ (mul_ne_zero hc₀ hd₀.ne')
  have hC : ∀ x ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) 1 Φ x := fun x hx =>
    (hΦ x hx.1).of_le (by simp)
  have hiff := Iff.intro
    (fun h => Manifold.Orientation.PreservesAt.of_isPreconnected
      (o := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (o' := o) hV hC hbij (hmem hs1') h (hmem hs0'))
    (fun h => Manifold.Orientation.PreservesAt.of_isPreconnected hV hC hbij (hmem hs0') h
      (hmem hs1'))
  rw [i₁', i₀', mul_pos_iff_of_pos_right hd₀] at hiff
  rcases hc₀.lt_or_gt with h | h
  · have : ¬ 0 < c₁ * (k₁ * (-k₁ + k₁ * s₁)) := fun h' => h.not_gt (hiff.1 h')
    have : 0 < c₁ := by
      by_contra hc
      exact this (mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 hc) hc₁) hd₁)
    exact mul_neg_of_pos_of_neg this h
  · have h' := hiff.2 h
    have : c₁ < 0 := by
      by_contra hc
      exact h'.not_ge (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hc) hd₁.le)
    exact mul_neg_of_neg_of_pos this h

end FarFloer.Contact
