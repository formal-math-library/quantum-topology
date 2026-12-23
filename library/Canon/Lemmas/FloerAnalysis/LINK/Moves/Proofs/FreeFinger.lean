/-
The finger of a link at a straight crossing.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.LINK.Moves.FingerTransfer
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceFlow
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# The finger at a straight crossing

Where a link runs down a collar through the centre of a disc, the box over the disc with the
squeezed coordinate carries the bending of the model into the manifold.  The bent link is isotopic
to the link, and the box shows both closed sides the finger.

## Main results

* `FloerAnalysis.Link.exists_finger`: the bent link and its two boxes.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {M : Canon.ClosedOrientedManifold 3} {r : ℕ}

/-- A smooth family of diffeomorphisms reads a supported family through an open parametrised
piece, and is the identity away from it. -/
theorem exists_implantFamily {q : ℂ × ℝ → M.carrier} {W : Set (ℂ × ℝ)} (hW : IsOpen W)
    (hloc : ∀ p ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ q p) (hinj : InjOn q W)
    {O : Set (ℂ × ℝ)} {Θ : ℝ → ℂ × ℝ → ℂ × ℝ} (hΘ : Manifold.IsSupportedFamily O Θ) (hOW : O ⊆ W) :
    ∃ φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => φ p.1 p.2) ∧
      (∀ x, φ 0 x = x) ∧ (∀ p ∈ W, φ 1 (q p) = q (Θ 1 p)) ∧ ∀ x ∉ q '' O, φ 1 x = x := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hsm : ∀ {T : ℝ → ℂ × ℝ → ℂ × ℝ}, Manifold.IsSupportedFamily O T →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun p : ℝ × M.carrier => Manifold.implantOn q W (T p.1) p.2 := fun {T} hT => by
    have hmaps := (hT.mono hOW).mapsTo
    obtain ⟨h1, -, -, K, hK, hKO, hid⟩ := hT
    exact Manifold.contMDiff_implantOn hW hloc hinj hK (hKO.trans hOW)
      (h := fun p : ℝ × (ℂ × ℝ) => T p.1 p.2) h1 hid fun t _ hz => hmaps t hz
  have hback : ∀ {T T' : ℝ → ℂ × ℝ → ℂ × ℝ}, Manifold.IsSupportedFamily O T →
      (∀ t z, T' t (T t z) = z) → ∀ t x,
        Manifold.implantOn q W (T' t) (Manifold.implantOn q W (T t) x) = x := fun {T T'} hT hi t x => by
    by_cases hx : x ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [Manifold.implantOn_apply hinj _ hz,
        Manifold.implantOn_apply hinj _ ((hT.mono hOW).mapsTo t hz), hi]
    · rw [Manifold.implantOn_of_notMem _ hx, Manifold.implantOn_of_notMem _ hx]
  let φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier := fun t =>
    { toFun := Manifold.implantOn q W (Θ t)
      invFun := Manifold.implantOn q W (Θ' t)
      left_inv := hback hΘ (fun t z => (hinv t z).1) t
      right_inv := hback hΘ' (fun t z => (hinv t z).2) t
      contMDiff_toFun := (hsm hΘ).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hsm hΘ').comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨φ, hsm hΘ, fun x => ?_, fun p hp => Manifold.implantOn_apply hinj _ hp,
    fun x hx => Manifold.implantOn_of_notMem_image (C := O) hinj
      (fun z hz => hΘ.eq_of_notMem 1 hz) hx⟩
  exact Manifold.implantOn_of_notMem_image (C := ∅) hinj (fun z _ => hΘ.2.1 z) (by simp)

/-- The bent line is symmetric about the origin. -/
theorem Finger.curve_neg (t : ℝ) : Finger.curve (-t) = -Finger.curve t := by
  simp [Finger.curve, Finger.offset_neg, Finger.height_neg]

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {U : Set M.carrier} {e : S → M.carrier}

omit [T2Space S] in
/-- **The finger.**  A link which is the line of a collar through the centre of a disc is carried by
an isotopy of the manifold to one which is bent there, and the disc has boxes in both closed
sides. -/
theorem exists_finger {C : S × ℝ → M.carrier}
    (hC : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hCi : Injective C)
    (hC0 : ∀ x, C (x, 0) = e x) (hCU : ∀ x t, C (x, t) ∈ U ↔ t < 0)
    (hcl : ∀ x t, C (x, t) ∈ closure U ↔ t ≤ 0) (he : Continuous e)
    (hfr : range e = frontier U) (hUo : IsOpen U)
    {L : Knot.Link (𝓡 3) M.carrier r} {c : Fin r} {z : S} {a b η : ℝ} {τ : ℝ → ℝ} {W : Set S}
    (hη : 0 < η) (hτ : ∀ θ ∈ Icc a b, L c θ = C (z, τ θ)) (hanti : StrictAntiOn τ (Icc a b))
    (hτc : ContinuousOn τ (Icc a b)) (hηa : η < τ a) (hηb : τ b < -η)
    (hW : ∀ x ∈ W, ∀ t ∈ Icc (-η) η, C (x, t) ∈ L.carrier ↔ x = z)
    {ψ : ℂ → S} {O : Set ℂ} (hψ : BP.IsDisc ψ O) {R : ℝ} (hR : 2 < R)
    (hRO : closedBall (0 : ℂ) R ⊆ O) (hRW : ψ '' closedBall (0 : ℂ) R ⊆ W) (hψ0 : ψ 0 = z) :
    ∃ (q : ℂ × ℝ → M.carrier) (h : ℂ → ℂ) (g : ℝ → ℝ) (L' : Knot.Link (𝓡 3) M.carrier r),
      (∃ φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => φ p.1 p.2) ∧
          (∀ x, φ 0 x = x) ∧ L.mapDiffeo (φ 1) = L') ∧
      Finger.IsBox e (closure U) L.carrier L'.carrier ψ R h q ∧
      Finger.IsBox e Uᶜ L.carrier L'.carrier (fun w => ψ (-w)) R (fun w => -h (-w))
        (fun p => q (-p)) ∧
      StrictAntiOn g (Icc a b) ∧ ContinuousOn g (Icc a b) ∧ (∀ θ, τ θ = 0 → g θ = 0) ∧
      61 < g a ∧ g b < -61 ∧
      (∀ θ ∈ Icc a b, L c θ = q (0, g θ)) ∧ (∀ θ ∈ Icc a b, L' c θ = q (Finger.curve (g θ))) ∧
      (∀ j θ, L j θ ∉ q '' closedBall 0 50 → L' j θ = L j θ) ∧
      (∀ p : ℂ × ℝ, (q p ∈ U ↔ p.2 < 0) ∧ (q p ∈ closure U ↔ p.2 ≤ 0)) ∧
      ∀ p p' : ℂ × ℝ, q p = q p' → p.2 = p'.2 := by
  obtain ⟨h, hi, hs, hd, hid, hnorm, hray⟩ := Finger.exists_squeeze hR
  set δ : ℝ := η / 62 with hδdef
  have hδ : 0 < δ := by positivity
  set q : ℂ × ℝ → M.carrier := fun p => C (ψ (h p.1), δ * p.2) with hq
  have hh0 : h 0 = 0 := hid 0 (by simp)
  have hball : ∀ {v : ℂ}, ‖v‖ < 61 → h v ∈ closedBall (0 : ℂ) R := fun hv =>
    mem_closedBall_zero_iff.2 (hnorm _ hv.le).le
  have hbox : ∀ {p : ℂ × ℝ}, p ∈ ball (0 : ℂ × ℝ) 61 →
      ‖p.1‖ < 61 ∧ δ * p.2 ∈ Icc (-η) η := fun {p} hp => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt] at hp
    exact ⟨hp.1, by rw [hδdef]; nlinarith [hp.2.1], by rw [hδdef]; nlinarith [hp.2.2]⟩
  have hqinj : InjOn q (ball (0 : ℂ × ℝ) 61) := fun p hp p' hp' he' => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hCi he')
    exact Prod.ext (hi (hψ.injOn (hRO (hball (hbox hp).1)) (hRO (hball (hbox hp').1)) h1))
      (mul_left_cancel₀ hδ.ne' h2)
  have hloc : ∀ p ∈ ball (0 : ℂ × ℝ) 61, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ q p := by
    intro p hp
    obtain ⟨Lz, hLz⟩ := hd p.1
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞
        (fun p : ℂ × ℝ => (h p.1, δ * p.2)) p :=
      Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (Eventually.of_forall fun y => ((hs.comp contDiff_fst).prodMk
          (contDiff_const.mul contDiff_snd)).contDiffAt)
        (f' := (Lz : ℂ →L[ℝ] ℂ).prodMap (δ • ContinuousLinearMap.id ℝ ℝ))
        ((hLz.comp p hasFDerivAt_fst).prodMk (by
          simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul δ))
        (Lz.bijective.prodMap ⟨fun x y hxy => mul_left_cancel₀ hδ.ne' hxy,
          fun y => ⟨y / δ, mul_div_cancel₀ y hδ.ne'⟩⟩)
    have h2 := IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
      ((hψ.isLocalDiffeomorphAt (hRO (hball (hbox hp).1))).prodMap
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph (δ * p.2))) (hC (ψ (h p.1), δ * p.2))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier h1 h2
  have hqc : ContinuousOn q (ball (0 : ℂ × ℝ) 61) := fun p hp =>
    (hloc p hp).contMDiffAt.continuousAt.continuousWithinAt
  have hb55 : ball (0 : ℂ × ℝ) 55 ⊆ ball (0 : ℂ × ℝ) 61 := ball_subset_ball (by norm_num)
  have hq55 : IsOpen (q '' ball 0 55) :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun p hp => hloc p (hb55 hp)
  have hsq55 : IsOpen ((ψ ∘ h) '' ball 0 55) :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun v hv => by
      obtain ⟨Lv, hLv⟩ := hd v
      exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
          (Eventually.of_forall fun y => hs.contDiffAt) hLv Lv.bijective)
        (hψ.isLocalDiffeomorphAt (hRO (hball (by
          have := mem_ball_zero_iff.1 hv
          linarith))))
  obtain ⟨Θ, hΘ, hΘc⟩ := Finger.exists_family
  obtain ⟨φ, hφ, hφ0, hφq, hφout⟩ := exists_implantFamily isOpen_ball hloc hqinj hΘ
    (ball_subset_ball (by norm_num))
  set L' := L.mapDiffeo (φ 1) with hL'
  set g : ℝ → ℝ := fun θ => τ θ / δ with hg
  have hφi : Injective (φ 1 : M.carrier → M.carrier) := (φ 1).injective
  have hLq : ∀ θ ∈ Icc a b, L c θ = q (0, g θ) := fun θ hθ => by
    simp [hq, hg, hh0, hψ0, hτ θ hθ, mul_div_cancel₀ _ hδ.ne']
  have hfixout : ∀ x ∉ q '' closedBall (0 : ℂ × ℝ) 50, φ 1 x = x :=
    fun x hx => hφout x fun hx' => hx (image_mono ball_subset_closedBall hx')
  have hside : ∀ p : ℂ × ℝ, (q p ∈ U ↔ p.2 < 0) ∧ (q p ∈ closure U ↔ p.2 ≤ 0) := fun p => by
    simp only [hq, hCU, hcl]
    exact ⟨by constructor <;> intro hp <;> nlinarith, by constructor <;> intro hp <;> nlinarith⟩
  have hfst : ∀ p ∈ ball (0 : ℂ × ℝ) 61, q p ∈ L.carrier ↔ p.1 = 0 := fun p hp => by
    have hmem : h p.1 ∈ closedBall (0 : ℂ) R := hball (hbox hp).1
    simp only [hq]
    rw [hW _ (hRW (mem_image_of_mem ψ hmem)) _ (hbox hp).2, ← hψ0]
    refine ⟨fun he' => hi ((hψ.injOn (hRO hmem) (hRO (mem_closedBall_self (by linarith))) he').trans
      hh0.symm), fun he' => by rw [he', hh0]⟩
  have hsnd : ∀ p ∈ ball (0 : ℂ × ℝ) 61, q p ∈ L'.carrier ↔ ∃ t, p = Finger.curve t := by
    intro p hp
    obtain ⟨p₀, rfl⟩ := (hΘ.bijective 1).2 p
    have hsup : Manifold.IsSupportedFamily (ball (0 : ℂ × ℝ) 61) Θ :=
      hΘ.mono (ball_subset_ball (by norm_num))
    have hp₀ : p₀ ∈ ball (0 : ℂ × ℝ) 61 := (hsup.mem_iff 1 p₀).1 hp
    rw [hL', Knot.Link.carrier_mapDiffeo, ← hφq p₀ hp₀, hφi.mem_set_image,
      hfst p₀ hp₀]
    refine ⟨fun h0 => ⟨p₀.2, by rw [← hΘc, ← h0]⟩, fun ⟨t, ht⟩ => ?_⟩
    rw [← hΘc] at ht
    rw [(hΘ.bijective 1).1 ht]
  have houtside : ∀ x ∉ q '' closedBall 0 50, x ∈ L'.carrier ↔ x ∈ L.carrier := fun x hx => by
    rw [hL', Knot.Link.carrier_mapDiffeo]
    conv_lhs => rw [← hfixout x hx]
    exact hφi.mem_set_image
  have hzero : ∀ v : ℂ, ‖v‖ < 61 → q (v, 0) = e (ψ (h v)) := fun v _ => by simp [hq, hC0]
  have hrange : ∀ p : ℂ × ℝ, q p ∈ range e → p.2 = 0 := fun p ⟨x, hx⟩ => by
    have := (Prod.ext_iff.1 (hCi ((hC0 x).trans hx))).2
    simpa [hδ.ne'] using this.symm
  have hmemA : ∀ x, e x ∈ closure U ∧ e x ∈ Uᶜ := fun x => by
    have := hfr.le (mem_range_self x)
    exact ⟨frontier_subset_closure this, fun hU' => this.2 (by rwa [hUo.interior_eq])⟩
  have hei : Injective e := fun x y hxy =>
    (Prod.ext_iff.1 (hCi ((hC0 x).trans (hxy.trans (hC0 y).symm)))).1
  have hoff : ∀ w ∈ closedBall (0 : ℂ) R, w ≠ 0 → e (ψ w) ∉ L.carrier := fun w hw hw0 hm => by
    rw [← hC0] at hm
    exact hw0 (hψ.injOn (hRO hw) (hRO (mem_closedBall_self (by linarith)))
      (((hW _ (hRW (mem_image_of_mem ψ hw)) 0 ⟨by linarith, hη.le⟩).1 hm).trans hψ0.symm))
  have hψc : ContinuousOn ψ (closedBall 0 R) := hψ.contMDiffOn.continuousOn.mono hRO
  have hlow : Finger.IsBox e (closure U) L.carrier L'.carrier ψ R h q :=
    ⟨hR, hs.continuous, hi, hid, hnorm, hray, he, hei, fun x => (hmemA x).1, hψc,
      hψ.injOn.mono hRO, hψ.isOpen_image isOpen_ball (ball_subset_closedBall.trans hRO), hsq55,
      hqc, hqinj, hq55, hzero, fun p _ => hrange p, fun p _ => (hside p).2, hfst, hsnd,
      houtside, hoff⟩
  have hneg : ∀ {ρ : ℝ} {p : ℂ × ℝ}, -p ∈ ball (0 : ℂ × ℝ) ρ ↔ p ∈ ball (0 : ℂ × ℝ) ρ := by
    intro ρ p; simp
  have hnegw : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) R → -w ∈ closedBall (0 : ℂ) R := fun hw => by
    simpa using hw
  have himg : ∀ {X : Type} (f : ℂ → X) (ρ : ℝ),
      (fun w => f (-w)) '' ball 0 ρ = f '' ball 0 ρ := fun f ρ => by
    rw [show (fun w => f (-w)) = f ∘ Neg.neg from rfl, image_comp, Set.image_neg_eq_neg, neg_ball,
      neg_zero]
  refine ⟨q, h, g, L', ⟨φ, hφ, hφ0, rfl⟩, hlow,
    ⟨hR, (hs.continuous.comp continuous_neg).neg, fun v w hvw => neg_injective (hi (neg_injective hvw)),
      fun v hv => by simp [hid (-v) (by simpa using hv)],
      fun v hv => by rw [norm_neg]; exact hnorm _ (by simpa using hv), fun v => ?_, he, hei,
      fun x => (hmemA x).2, hψc.comp continuous_neg.continuousOn fun w hw => hnegw hw,
      fun v hv w hw hvw => neg_injective (hψ.injOn (hRO (hnegw hv)) (hRO (hnegw hw)) hvw),
      by rw [show (fun w => ψ (-w)) '' ball 0 R = ψ '' ball 0 R by
        rw [show (fun w => ψ (-w)) = ψ ∘ Neg.neg from rfl, image_comp, Set.image_neg_eq_neg,
          neg_ball, neg_zero]]
         exact hlow.disc_isOpen,
      ?_, hqc.comp continuous_neg.continuousOn fun p hp => hneg.2 hp,
      fun p hp p' hp' he' => neg_injective (hqinj (hneg.2 hp) (hneg.2 hp') he'), ?_,
      fun v hv => by
        show q (-v, -(0 : ℝ)) = _
        rw [neg_zero, hzero _ (by simpa using hv)]
        simp,
      fun p _ hp => neg_eq_zero.1 (hrange (-p) hp),
      fun p _ => by
        show ¬q (-p) ∈ U ↔ _
        rw [(hside (-p)).1, Prod.snd_neg, neg_lt_zero, not_lt],
      fun p hp => (hfst (-p) (hneg.2 hp)).trans (by simp),
      fun p hp => (hsnd (-p) (hneg.2 hp)).trans
        ⟨fun ⟨t, ht⟩ => ⟨-t, by rw [Finger.curve_neg, ← ht, neg_neg]⟩,
          fun ⟨t, ht⟩ => ⟨-t, by rw [Finger.curve_neg, ht]⟩⟩,
      fun x hx => houtside x fun ⟨p, hp, hpx⟩ => hx ⟨-p, by simpa using hp, by simp [hpx]⟩,
      fun w hw hw0 => hoff _ (hnegw hw) (neg_ne_zero.2 hw0)⟩,
    fun x hx y hy hxy => div_lt_div_of_pos_right (hanti hx hy hxy) hδ, hτc.div_const δ,
    fun θ hθ => by simp [hg, hθ], ?_, ?_, hLq, fun θ hθ => ?_, fun j θ hθ => ?_, hside,
    fun p p' he' => mul_left_cancel₀ hδ.ne' (Prod.ext_iff.1 (hCi he')).2⟩
  · obtain ⟨s, hs0, hsv⟩ := hray (-v)
    exact ⟨s, hs0, by rw [hsv, smul_neg, neg_neg]⟩
  · rw [show ((fun w => ψ (-w)) ∘ fun w => -h (-w)) = fun w => (ψ ∘ h) (-w) by funext w; simp]
    rw [show (fun w => (ψ ∘ h) (-w)) '' ball 0 55 = (ψ ∘ h) '' ball 0 55 by
      rw [show (fun w => (ψ ∘ h) (-w)) = (ψ ∘ h) ∘ Neg.neg from rfl, image_comp,
        Set.image_neg_eq_neg, neg_ball, neg_zero]]
    exact hsq55
  · rw [show (fun p => q (-p)) = q ∘ Neg.neg from rfl, image_comp, Set.image_neg_eq_neg, neg_ball,
      neg_zero]
    exact hq55
  · show 61 < τ a / δ
    rw [lt_div_iff₀ hδ, hδdef]
    linarith
  · show τ b / δ < -61
    rw [div_lt_iff₀ hδ, hδdef]
    linarith
  · show φ 1 (L c θ) = _
    rw [hLq θ hθ]
    by_cases hmem : ((0 : ℂ), g θ) ∈ ball (0 : ℂ × ℝ) 61
    · rw [hφq _ hmem, hΘc]
    · have habs : 61 ≤ |g θ| := by simpa [Prod.norm_def] using hmem
      rw [hφout _ ?_, Finger.curve, Finger.offset_of_le_abs (by linarith),
        Finger.height_of_le_abs (by linarith)]
      · simp
      · rintro ⟨p, hp, hpe⟩
        have h2 := mul_left_cancel₀ hδ.ne' (Prod.ext_iff.1 (hCi hpe)).2
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, h2] at hp
        linarith [hp.2]
  · exact hfixout _ hθ

end FloerAnalysis.Link

end
