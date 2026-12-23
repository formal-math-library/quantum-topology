/-
Morse coordinates of the plane at the critical points of flat cobordisms.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.MorsePosition
import Canon.Bridge.Proofs.Knot.Movie.FlatGraph
import Canon.Lemmas.Manifold.GermExtension
import Canon.Other.Proofs.Lemmas.Manifold.MorseLemmaTwo

/-!
# Morse coordinates in the plane

At a critical point of a flat cobordism in Morse position the surface is, near the point, the
image of a neighbourhood of the origin under a map at the height of the set, whose time is the
critical one plus two signed squares and whose shadow is a local diffeomorphism.  Signs of the
coordinates may be turned so that the differential of the shadow has positive determinant and
non-negative trace.  Such a germ is joined to the identity by a segment of germs, so it is undone
by a motion of the plane supported in a given neighbourhood.

## Main definitions

* `FloerLinks.EventValues.IsMorseCoordinates`: such a map.

## Main results

* `FloerLinks.EventValues.IsFlatMorse.exists_morseCoordinates`: they exist.
* `FloerLinks.EventValues.exists_supportedFamily_undoing`: the motion that undoes a germ.
-/

noncomputable section

open FoamCat Set Filter Canon
open scoped Manifold ContDiff Topology

namespace FloerLinks.EventValues

variable {X Y : DrawnLink} {S : Knot.LinkCobordism X.link Y.link} {V : Set (ℝ × ℝ)} {z₀ : ℝ}
  {p : SpaceTime} {σ σ' : ℝ} {γ : ℝ × ℝ → ℝ × ℝ} {O : Set (ℝ × ℝ)}

/-- Near `p` the surface lies at the height `z₀` over the values of `γ`, at the times of `p` plus
signed squares. -/
structure IsMorseCoordinates (S : Knot.LinkCobordism X.link Y.link) (z₀ : ℝ) (p : SpaceTime)
    (σ σ' : ℝ) (γ : ℝ × ℝ → ℝ × ℝ) (O : Set (ℝ × ℝ)) : Prop where
  isOpen : IsOpen O
  zero_mem : (0 : ℝ × ℝ) ∈ O
  smooth : ContDiffOn ℝ ∞ γ O
  apply_zero : γ 0 = planeProj p.1
  injective : Function.Injective (fderiv ℝ γ 0)
  mem : ∀ w ∈ O, ((flatPoint z₀ (γ w), p.2 + σ * w.1 ^ 2 + σ' * w.2 ^ 2) : SpaceTime) ∈
    S.toSlab.carrier
  eventually : ∀ N ∈ 𝓝 (0 : ℝ × ℝ), ∀ᶠ q in 𝓝[S.toSlab.carrier] p,
    ∃ w ∈ N, q = (flatPoint z₀ (γ w), p.2 + σ * w.1 ^ 2 + σ' * w.2 ^ 2)

/-- The differential of coordinates changed linearly. -/
theorem IsMorseCoordinates.fderiv_comp_linear (h : IsMorseCoordinates S z₀ p σ σ' γ O)
    (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) : fderiv ℝ (γ ∘ A) 0 = (fderiv ℝ γ 0).comp A := by
  have hd : DifferentiableAt ℝ γ (A 0) := by
    rw [map_zero]
    exact (h.smooth.differentiableOn (by simp)).differentiableAt (h.isOpen.mem_nhds h.zero_mem)
  rw [fderiv_comp 0 hd A.differentiableAt, map_zero, A.fderiv]

/-- Coordinates changed by a linear involution that carries the signed squares. -/
theorem IsMorseCoordinates.comp (h : IsMorseCoordinates S z₀ p σ σ' γ O)
    (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hA : ∀ w, A (A w) = w) {τ τ' : ℝ}
    (hQ : ∀ w, σ * (A w).1 ^ 2 + σ' * (A w).2 ^ 2 = τ * w.1 ^ 2 + τ' * w.2 ^ 2) :
    IsMorseCoordinates S z₀ p τ τ' (γ ∘ A) (A ⁻¹' O) := by
  refine ⟨h.isOpen.preimage A.continuous, by simpa using h.zero_mem,
    h.smooth.comp A.contDiff.contDiffOn fun w hw => hw, by simpa using h.apply_zero,
    (h.fderiv_comp_linear A).symm ▸ h.injective.comp (Function.LeftInverse.injective hA),
    fun w hw => ?_, fun N hN => ?_⟩
  · have := h.mem _ hw
    rwa [add_assoc, hQ, ← add_assoc] at this
  · refine (h.eventually (A ⁻¹' N) (A.continuous.continuousAt.preimage_mem_nhds
      (by rwa [map_zero]))).mono fun q ⟨w, hw, hq⟩ => ⟨A w, hw, ?_⟩
    rw [hq, Function.comp_apply, hA, add_assoc, add_assoc, ← hQ, hA]

/-- **Morse coordinates exist.** -/
theorem IsFlatMorse.exists_morseCoordinates (hS : IsFlatMorse S V z₀)
    (hp : S.toSlab.IsCriticalPoint p) :
    ∃ (σ σ' : ℝ) (γ : ℝ × ℝ → ℝ × ℝ) (O : Set (ℝ × ℝ)),
      (σ = 1 ∧ σ' = 1 ∨ σ = -1 ∧ σ' = -1 ∨ σ = 1 ∧ σ' = -1) ∧
      IsMorseCoordinates S z₀ p σ σ' γ O ∧
      0 < (fderiv ℝ γ 0 (1, 0)).1 * (fderiv ℝ γ 0 (0, 1)).2 -
        (fderiv ℝ γ 0 (1, 0)).2 * (fderiv ℝ γ 0 (0, 1)).1 ∧
      0 ≤ (fderiv ℝ γ 0 (1, 0)).1 + (fderiv ℝ γ 0 (0, 1)).2 := by
  obtain ⟨hint, hnd⟩ := hS.critical p hp
  obtain ⟨n, θ, hθ⟩ := S.toSlab.exists_surfaceCharts
  obtain ⟨i, hi⟩ := hθ p hp.1 (snd_mem_Ioo_of_isCriticalPoint hp)
  obtain ⟨hy₀, hy₀p⟩ := (θ i).right_inv p hi hp.1
  set c := θ i
  set y₀ := c.inv p
  have hcr : S.toSlab.IsCriticalPoint (c.toFun y₀) := hy₀p.symm ▸ hp
  obtain ⟨ψ, σ, σ', hψ₀, hψdom, hψ0, hσ, hσ', hψs, hψs', hψg⟩ :=
    exists_morse_chart_two c.isOpen_dom (contDiff_snd.comp_contDiffOn c.contDiffOn_toFun) hy₀
      ((Canon.LinkCobordism.isCriticalPoint_toFun_iff c hy₀).1 hcr)
      ((Canon.LinkCobordism.isNondegenerateCriticalPoint_iff c hy₀ hcr).1 (hy₀p.symm ▸ hnd))
  have hψsymm : ψ.symm 0 = y₀ := by rw [← hψ0, ψ.left_inv hψ₀]
  have h0t : (0 : ℝ × ℝ) ∈ ψ.target := hψ0 ▸ ψ.map_source hψ₀
  let pl : SpaceTime →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)
  let β : ℝ × ℝ → SpaceTime := fun w => c.toFun (ψ.symm w)
  have hβ : ContDiffOn ℝ ∞ β ψ.target :=
    c.contDiffOn_toFun.comp hψs' fun w hw => hψdom (ψ.map_target hw)
  set O := ψ.target ∩ β ⁻¹' (planeTime ⁻¹' (interior V ×ˢ Ioo (0 : ℝ) 1))
  have hO : IsOpen O := hβ.continuousOn.isOpen_inter_preimage ψ.open_target
    ((isOpen_interior.prod isOpen_Ioo).preimage planeTime.continuous)
  have hβ0 : β 0 = p := (congrArg c.toFun hψsymm).trans hy₀p
  have h0O : (0 : ℝ × ℝ) ∈ O := ⟨h0t, by
    show planeTime (β 0) ∈ interior V ×ˢ Ioo (0 : ℝ) 1
    rw [hβ0]
    exact ⟨hint, snd_mem_Ioo_of_isCriticalPoint hp⟩⟩
  have heq : ∀ w ∈ O, β w = (flatPoint z₀ (pl (β w)), p.2 + σ * w.1 ^ 2 + σ' * w.2 ^ 2) := by
    intro w hw
    have hdom : ψ.symm w ∈ c.dom := hψdom (ψ.map_target hw.1)
    refine Prod.ext (eq_flatPoint (hS.height _ (Ioo_subset_Icc_self hw.2.2) _
      (interior_subset hw.2.1) (c.mapsTo _ hdom).2.1.1)) ?_
    have h := hψg _ (ψ.map_target hw.1)
    rw [ψ.right_inv hw.1] at h
    exact h.trans (by simp only [Function.comp_apply, hy₀p])
  have hraw : IsMorseCoordinates S z₀ p σ σ' (fun w => pl (β w)) O := by
    refine ⟨hO, h0O, pl.contDiff.comp_contDiffOn (hβ.mono inter_subset_left),
      by show pl (β 0) = _; rw [hβ0]; rfl, ?_,
      fun w hw => heq w hw ▸ (c.mapsTo _ (hψdom (ψ.map_target hw.1))).2.1, fun N hN => ?_⟩
    · have hd : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm 0) 0 :=
        ((hψs'.contDiffAt (ψ.open_target.mem_nhds h0t)).differentiableAt (by simp)).hasFDerivAt
      have hd' : HasFDerivAt ψ (fderiv ℝ ψ y₀) (ψ.symm 0) := hψsymm.symm ▸
        ((hψs.contDiffAt (ψ.open_source.mem_nhds hψ₀)).differentiableAt (by simp)).hasFDerivAt
      have hinv := ((hd'.comp 0 hd).congr_of_eventuallyEq (eventually_of_mem
        (ψ.open_target.mem_nhds h0t) fun w hw => (ψ.right_inv hw).symm)).unique (hasFDerivAt_id 0)
      have hc₀ : HasFDerivAt c.toFun (fderiv ℝ c.toFun y₀) (ψ.symm 0) := hψsymm.symm ▸
        ((c.contDiffAt_toFun hy₀).differentiableAt (by simp)).hasFDerivAt
      rw [show fderiv ℝ (fun w => pl (β w)) 0 = _ from
        (pl.hasFDerivAt.comp 0 (hc₀.comp 0 hd)).fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hmem : fderiv ℝ c.toFun y₀ (fderiv ℝ ψ.symm 0 v) ∈
          tangentSpan S.toSlab.carrier p := by
        rw [← hy₀p, c.tangentSpan_eq hy₀]
        exact ⟨_, rfl⟩
      have hz := hS.noVertical hp _ hmem (hp.2 _ hmem) hv
      rw [← map_zero (fderiv ℝ c.toFun y₀)] at hz
      have hv' : v = fderiv ℝ ψ y₀ (fderiv ℝ ψ.symm 0 v) := (DFunLike.congr_fun hinv v).symm
      rw [hv', c.injective_fderiv hy₀ hz, map_zero]
    · have hat : ContinuousAt (fun q => ψ (c.inv q)) p :=
        (ψ.continuousAt hψ₀).comp (c.contDiffAt_inv hi).continuousAt
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (inter_mem
          (c.isOpen_source.mem_nhds hi) (inter_mem
            ((c.contDiffAt_inv hi).continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hψ₀))
            (hat.preimage_mem_nhds (by
              show N ∩ O ∈ 𝓝 (ψ y₀)
              rw [hψ0]
              exact inter_mem hN (hO.mem_nhds h0O)))))] with q hq hq'
      obtain ⟨hsrc, hsrc', hN', hO'⟩ := hq'
      refine ⟨_, hN', (?_ : q = β _).trans (heq _ hO')⟩
      exact (c.right_inv q hsrc hq).2.symm.trans (congrArg c.toFun (ψ.left_inv hsrc').symm)
  -- the signs in the wanted order
  obtain ⟨τ, τ', γ, U, hsig, h⟩ : ∃ (τ τ' : ℝ) (γ : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)),
      (τ = 1 ∧ τ' = 1 ∨ τ = -1 ∧ τ' = -1 ∨ τ = 1 ∧ τ' = -1) ∧
      IsMorseCoordinates S z₀ p τ τ' γ U := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    · exact ⟨1, 1, _, _, .inl ⟨rfl, rfl⟩, hraw⟩
    · exact ⟨1, -1, _, _, .inr (.inr ⟨rfl, rfl⟩), hraw⟩
    · exact ⟨1, -1, _, _, .inr (.inr ⟨rfl, rfl⟩), hraw.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) (fun w => by simp) fun w => by simp; ring⟩
    · exact ⟨-1, -1, _, _, .inr (.inl ⟨rfl, rfl⟩), hraw⟩
  -- the differential turned
  set J := fderiv ℝ γ 0 with hJ
  have hlin : ∀ x y : ℝ, J (x, y) = x • J (1, 0) + y • J (0, 1) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hdet : (J (1, 0)).1 * (J (0, 1)).2 - (J (1, 0)).2 * (J (0, 1)).1 ≠ 0 := by
    intro h0
    have key : ∀ x y, x * (J (1, 0)).1 + y * (J (0, 1)).1 = 0 →
        x * (J (1, 0)).2 + y * (J (0, 1)).2 = 0 → x = 0 ∧ y = 0 := fun x y h₁ h₂ =>
      Prod.mk.inj (h.injective (a₁ := (x, y)) (a₂ := (0, 0)) (by
        rw [← hJ, Prod.mk_zero_zero, map_zero, hlin]
        exact Prod.ext (by simpa using h₁) (by simpa using h₂)))
    obtain ⟨h₁, h₂⟩ := key (J (0, 1)).2 (-(J (1, 0)).2) (by linarith) (by ring)
    obtain ⟨h₃, h₄⟩ := key (-(J (0, 1)).1) (J (1, 0)).1 (by ring) (by linarith)
    have := (key 1 0 (by simp [h₄]) (by linarith)).1
    norm_num at this
  obtain ⟨e₁, e₂, he₁, he₂, hpos, htr⟩ : ∃ e₁ e₂ : ℝ, e₁ ^ 2 = 1 ∧ e₂ ^ 2 = 1 ∧
      0 < e₁ * e₂ * ((J (1, 0)).1 * (J (0, 1)).2 - (J (1, 0)).2 * (J (0, 1)).1) ∧
      0 ≤ e₁ * (J (1, 0)).1 + e₂ * (J (0, 1)).2 := by
    rcases lt_or_gt_of_ne hdet with hd | hd
    · rcases le_total 0 ((J (1, 0)).1 - (J (0, 1)).2) with ht | ht
      · exact ⟨1, -1, by simp, by simp, by linarith, by linarith⟩
      · exact ⟨-1, 1, by simp, by simp, by linarith, by linarith⟩
    · rcases le_total 0 ((J (1, 0)).1 + (J (0, 1)).2) with ht | ht
      · exact ⟨1, 1, by simp, by simp, by linarith, by linarith⟩
      · exact ⟨-1, -1, by simp, by simp, by linarith, by linarith⟩
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (e₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA : ∀ w, A (A w) = w := fun w => by
    simp [A, ← mul_assoc, ← sq, he₁, he₂]
  have hd : fderiv ℝ (γ ∘ A) 0 = J.comp A := h.fderiv_comp_linear A
  refine ⟨τ, τ', γ ∘ A, _, hsig, h.comp A hA fun w => by
    simp [A, mul_pow, he₁, he₂], ?_, ?_⟩
  all_goals
    simp only [hd, ContinuousLinearMap.comp_apply, A, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero,
      hlin e₁ 0, hlin 0 e₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, zero_mul,
      add_zero, zero_add]
  · linarith
  · linarith

/-- **A motion of the plane that undoes a germ** with a differential of positive determinant and
non-negative trace, supported near its value. -/
theorem exists_supportedFamily_undoing {c : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hc : c ∈ U)
    (hO : IsOpen O) (h0 : (0 : ℝ × ℝ) ∈ O) (hγ : ContDiffOn ℝ ∞ γ O) (hγ0 : γ 0 = c)
    (hdet : 0 < (fderiv ℝ γ 0 (1, 0)).1 * (fderiv ℝ γ 0 (0, 1)).2 -
      (fderiv ℝ γ 0 (1, 0)).2 * (fderiv ℝ γ 0 (0, 1)).1)
    (htr : 0 ≤ (fderiv ℝ γ 0 (1, 0)).1 + (fderiv ℝ γ 0 (0, 1)).2) :
    ∃ Φ : ℝ → ℝ × ℝ → ℝ × ℝ, Manifold.IsSupportedFamily U Φ ∧
      ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), Φ 1 (γ w) = c + w := by
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun s v => c + ((1 - s) • (v - c) + s • (γ (v - c) - c))
  set W := (fun v => v - c) ⁻¹' O
  have hW : IsOpen W := hO.preimage (continuous_id.sub continuous_const)
  have hcW : c ∈ W := by simpa [W] using h0
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ W) := by
    refine contDiffOn_const.add (ContDiffOn.add ?_ ?_)
    · exact ((contDiff_const.sub contDiff_fst).smul
        (contDiff_snd.sub contDiff_const)).contDiffOn
    · exact contDiff_fst.contDiffOn.smul ((hγ.comp
        (contDiff_snd.sub contDiff_const).contDiffOn fun x hx => hx.2).sub contDiffOn_const)
  have hd : ∀ s, HasFDerivAt (f s)
      ((1 - s) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + s • fderiv ℝ γ 0) c := fun s => by
    have h1 : HasFDerivAt γ (fderiv ℝ γ 0) (c - c) := by
      rw [sub_self]
      exact ((hγ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds h0)).hasFDerivAt
    have h2 : HasFDerivAt (fun v : ℝ × ℝ => v - c) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) c :=
      (hasFDerivAt_id c).sub_const c
    exact (((h2.const_smul (1 - s)).add (((h1.comp (f := fun v : ℝ × ℝ => v - c) c h2).sub_const
      c).const_smul s)).const_add c).congr_fderiv (by rw [ContinuousLinearMap.comp_id])
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({c} : Set (ℝ × ℝ)),
      Function.Bijective (fderiv ℝ (f s) y) := by
    rintro s hs y rfl
    rw [(hd s).fderiv]
    suffices hi : Function.Injective
        ⇑((1 - s) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + s • fderiv ℝ γ 0) from
      ⟨hi, LinearMap.surjective_of_injective hi⟩
    refine (injective_iff_map_eq_zero _).2 fun ⟨x, z⟩ hxz => ?_
    set J := fderiv ℝ γ 0
    have hlin : J (x, z) = x • J (1, 0) + z • J (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have h₁ : (1 - s) * x + s * (x * (J (1, 0)).1 + z * (J (0, 1)).1) = 0 := by
      simpa [hlin, mul_add] using congrArg Prod.fst hxz
    have h₂ : (1 - s) * z + s * (x * (J (1, 0)).2 + z * (J (0, 1)).2) = 0 := by
      simpa [hlin, mul_add] using congrArg Prod.snd hxz
    have hD : 0 < (1 - s) ^ 2 + s * (1 - s) * ((J (1, 0)).1 + (J (0, 1)).2) +
        s ^ 2 * ((J (1, 0)).1 * (J (0, 1)).2 - (J (1, 0)).2 * (J (0, 1)).1) := by
      rcases hs.1.eq_or_lt with rfl | hs0
      · simp
      · nlinarith [mul_pos (pow_pos hs0 2) hdet, mul_nonneg (mul_nonneg hs0.le
          (sub_nonneg.2 hs.2)) htr, sq_nonneg (1 - s)]
    refine Prod.ext (mul_left_cancel₀ hD.ne' ?_) (mul_left_cancel₀ hD.ne' ?_)
    · show _ * x = _ * 0
      linear_combination (1 - s + s * (J (0, 1)).2) * h₁ - s * (J (0, 1)).1 * h₂
    · show _ * z = _ * 0
      linear_combination (1 - s + s * (J (1, 0)).1) * h₂ - s * (J (1, 0)).2 * h₁
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hag⟩ := Manifold.exists_supportedFamily_extending
    isCompact_singleton hW (singleton_subset_iff.2 hcW) (O := U) (V := ∅) hf
    (fun v _ => by simp [f]) hU isOpen_empty (fun s v hv => hv.1.elim)
    (fun s _ => injOn_singleton _ _) hder
    (fun s _ v hv => .inl (by rw [mem_singleton_iff.1 hv]; simpa [f, hγ0] using hc))
  obtain ⟨Φ, hΦ, hinv⟩ := hΘ.exists_inverse
  refine ⟨Φ, hΦ, ?_⟩
  rw [nhdsSet_singleton] at hag
  have h := (Continuous.tendsto' (f := fun w : ℝ × ℝ => c + w) (continuous_const.add continuous_id)
    0 c (add_zero c)).eventually hag
  filter_upwards [h] with w hw
  have hΘw : Θ 1 (c + w) = γ w := by
    rw [hw 1, hτ1]
    simp [f]
  rw [← hΘw, (hinv 1 (c + w)).1]

end FloerLinks.EventValues

end
