/-
A closed oriented 3-manifold cut along a torus and filled.
-/
import Canon.Bridge.Proofs.TuraevViro.SphereTubesPair
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing

/-!
# Cutting along a torus and filling

A closed oriented 3-manifold less a collared torus, glued to two solid tori along the two sides of
the collar, is a closed oriented manifold with two framed tubes. The given manifold is its splice
with the two thin tubes of `S¹ × S²`, whose torus between the tubes becomes the torus that was
removed.

## Main results

* `Canon.exists_cutTorusFilling`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

open CircleSurgery (circleTimesSphereManifold nearTube farTube pairTubes pairCylinder)
open TubeExterior (capUnion farTubes capMap capMap_farTubes isFramedLinkTubes_farTubes)

/-- The inversion of the disc in the unit circle, reversing the orientation of the solid torus. -/
private def invertDisc (q : Circle × ℂ) : Circle × ℂ := (q.1, (‖q.2‖ ^ 2)⁻¹ • q.2)

private theorem invertDisc_eq (q : Circle × ℂ) :
    invertDisc q = ((discConj q).1, (discConj q).2⁻¹) :=
  Prod.ext rfl (by
    show (‖q.2‖ ^ 2)⁻¹ • q.2 = (conj q.2)⁻¹
    rw [Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
      Complex.real_smul, mul_comm])

private theorem norm_snd_invertDisc (q : Circle × ℂ) : ‖(invertDisc q).2‖ = ‖q.2‖⁻¹ := by
  rw [invertDisc_eq, norm_inv]
  show ‖conj q.2‖⁻¹ = _
  rw [RCLike.norm_conj]

private theorem invertDisc_invertDisc (q : Circle × ℂ) : invertDisc (invertDisc q) = q := by
  rw [invertDisc_eq (invertDisc q), invertDisc_eq q]
  refine Prod.ext rfl ?_
  show (conj (conj q.2)⁻¹)⁻¹ = q.2
  rw [map_inv₀, inv_inv, Complex.conj_conj]

/-- Reflecting the disc of the open solid torus reverses its orientation. -/
private theorem preservesOrientationAt_discConj (q : Circle × ℂ) :
    PreservesOrientationAt SolidTorus.orientation (-SolidTorus.orientation) discConj q := by
  have hn := TubeSplice.isFramedLinkTubes_nearTube.tube (0 : Fin 1)
  exact PreservesOrientationAt.of_comp_left
    (preservesOrientationAt_neg_neg_iff.2
      (SolidTorus.isOrientationPreserving_of_isOrientedTube hn (discConj q)))
    (SolidTorus.isOrientationPreserving_of_isOrientedTube hn.comp_discConj q)
    ((hn.isLocalDiffeomorph _).mdifferentiableAt (by simp))
    (discConj.mdifferentiable (by simp) q)

/-- Off the core the inversion is a local diffeomorphism reversing the orientation. -/
private theorem isLocalDiffeomorphAt_invertDisc {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ invertDisc q ∧
      PreservesOrientationAt SolidTorus.orientation (-SolidTorus.orientation) invertDisc q := by
  let ι : Circle × ℂ → Circle × ℂ := fun u => (u.1, u.2⁻¹)
  have hu : (discConj q).2 ≠ 0 := fun h => hq ((map_eq_zero (starRingEnd ℂ)).1 h)
  have hev : nearTube ∘ ι =ᶠ[𝓝 (discConj q)] farTube := by
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hu] with u hu
    exact (CircleSurgery.farTube_eq_nearTube_inv u.1 hu).symm
  have hι : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ ι (discConj q) :=
    (CircleSurgery.isLocalDiffeomorph_nearTube _).of_comp
      (continuousAt_fst.prodMk (continuousAt_snd.inv₀ hu))
      ((CircleSurgery.isLocalDiffeomorph_farTube _).congr_of_eventuallyEq hev)
  have hιo : PreservesOrientationAt SolidTorus.orientation SolidTorus.orientation ι (discConj q) :=
    PreservesOrientationAt.of_comp_left (CircleSurgery.isOrientationPreserving_nearTube _)
      (PreservesOrientationAt.congr (CircleSurgery.isOrientationPreserving_farTube _) hev)
      ((CircleSurgery.isLocalDiffeomorph_nearTube _).mdifferentiableAt (by simp))
      (hι.mdifferentiableAt (by simp))
  rw [show invertDisc = ι ∘ discConj from funext invertDisc_eq]
  exact ⟨(discConj.isLocalDiffeomorph q).comp _ _ hι,
    (preservesOrientationAt_neg_neg_iff.2 hιo).comp (preservesOrientationAt_discConj q)
      (hι.mdifferentiableAt (by simp)) (discConj.mdifferentiable (by simp) q)⟩

/-- The second circle of the cylinder turned round. -/
private def flipMeridian :
    Diffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      ((Circle × Circle) × ℝ) ((Circle × Circle) × ℝ) ∞ where
  toFun p := ((p.1.1, p.1.2⁻¹), p.2)
  invFun p := ((p.1.1, p.1.2⁻¹), p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := ((contMDiff_fst.comp contMDiff_fst).prodMk
    (contMDiff_snd.comp contMDiff_fst).inv).prodMk contMDiff_snd
  contMDiff_invFun := ((contMDiff_fst.comp contMDiff_fst).prodMk
    (contMDiff_snd.comp contMDiff_fst).inv).prodMk contMDiff_snd

variable {X : ClosedOrientedManifold 3} {c : (Circle × Circle) × ℝ → X.carrier}

/-- The space between the two thin tubes laid on the collar, reversing the orientation. -/
private theorem exists_reversing_cylinder (hc : IsOpenEmbedding c)
    (hcd : ∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c p) :
    ∃ f₁ : circleTimesSphereManifold.carrier → X.carrier,
      (∀ z, (∀ i, z ∉ coreCircle (pairTubes i)) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₁ z) ∧
      (∀ z, (∀ i, z ∉ coreCircle (pairTubes i)) →
        PreservesOrientationAt circleTimesSphereManifold.orientation (-X.orientation) f₁ z) ∧
      InjOn f₁ {z | ∀ i, z ∉ coreCircle (pairTubes i)} ∧
      (∀ z (S : Set ℝ), (∀ i, z ∉ coreCircle (pairTubes i)) →
        (f₁ z ∈ c '' {p | p.2 ∈ S} ↔ (pairCylinder z).2 ∈ S)) ∧
      ∀ p, ∃ z, (∀ i, z ∉ coreCircle (pairTubes i)) ∧ f₁ z = c p := by
  set D : Set circleTimesSphereManifold.carrier := {z | ∀ i, z ∉ coreCircle (pairTubes i)}
  have hD : D = nearTube '' (univ ×ˢ ({0}ᶜ : Set ℂ)) := by
    ext z
    exact CircleSurgery.forall_notMem_coreCircle_pairTubes_iff.trans
      ⟨fun ⟨q, hq, e⟩ => ⟨q, ⟨mem_univ _, hq⟩, e⟩, fun ⟨q, hq, e⟩ => ⟨q, hq.2, e⟩⟩
  -- a choice of the collar for which the cylinder reverses the orientation at one point
  have key : ∀ c' : (Circle × Circle) × ℝ → X.carrier, IsOpenEmbedding c' →
      (∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c' p) →
      (∀ z ∈ D, PreservesOrientationAt circleTimesSphereManifold.orientation X.orientation
        (c' ∘ pairCylinder) z) ∨
      ∀ z ∈ D, PreservesOrientationAt circleTimesSphereManifold.orientation (-X.orientation)
        (c' ∘ pairCylinder) z := by
    intro c' _ hcd'
    have hl : ∀ z ∈ D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (c' ∘ pairCylinder) z :=
      fun z hz => (CircleSurgery.isLocalDiffeomorphAt_pairCylinder hz).comp _ _ (hcd' _)
    have hs : IsPreconnected D := hD ▸ (isPreconnected_univ.prod
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected).image _
      CircleSurgery.isLocalDiffeomorph_nearTube.contMDiff.continuous.continuousOn
    have h₀ : nearTube ((1 : Circle), (1 : ℂ)) ∈ D :=
      CircleSurgery.forall_notMem_coreCircle_pairTubes_iff.2 ⟨_, one_ne_zero, rfl⟩
    exact (preservesOrientationAt_or_neg (o := circleTimesSphereManifold.orientation)
      (o' := X.orientation) (bijective_differential (hl _ h₀) (by simp))).imp
      (fun h z hz => h.of_isPreconnected hs (fun y hy => (hl y hy).contMDiffAt.of_le (by simp))
        (fun y hy => bijective_differential (hl y hy) (by simp)) h₀ hz)
      (fun h z hz => h.of_isPreconnected hs (fun y hy => (hl y hy).contMDiffAt.of_le (by simp))
        (fun y hy => bijective_differential (hl y hy) (by simp)) h₀ hz)
  have main : ∀ σ : Diffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      ((Circle × Circle) × ℝ) ((Circle × Circle) × ℝ) ∞,
      (∀ p, (σ p).2 = p.2) → (∀ z ∈ D, PreservesOrientationAt
        circleTimesSphereManifold.orientation (-X.orientation) ((c ∘ σ) ∘ pairCylinder) z) →
      ∃ f₁ : circleTimesSphereManifold.carrier → X.carrier,
        (∀ z ∈ D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₁ z) ∧
        (∀ z ∈ D, PreservesOrientationAt circleTimesSphereManifold.orientation
          (-X.orientation) f₁ z) ∧
        InjOn f₁ D ∧
        (∀ z (S : Set ℝ), z ∈ D → (f₁ z ∈ c '' {p | p.2 ∈ S} ↔ (pairCylinder z).2 ∈ S)) ∧
        ∀ p, ∃ z ∈ D, f₁ z = c p := by
    intro σ hσ ho
    refine ⟨(c ∘ σ) ∘ pairCylinder, fun z hz =>
      (CircleSurgery.isLocalDiffeomorphAt_pairCylinder hz).comp _ _
        ((σ.isLocalDiffeomorph _).comp _ _ (hcd _)), ho,
      fun x hx y hy e => CircleSurgery.injOn_pairCylinder hx hy
        (σ.injective (hc.injective e)), fun z S _ => ⟨?_, fun hz => ?_⟩, fun p => ?_⟩
    · rintro ⟨p, hp, e⟩
      rw [← hσ, ← hc.injective e]
      exact hp
    · exact ⟨_, show (σ (pairCylinder z)).2 ∈ S by rwa [hσ], rfl⟩
    · obtain ⟨z, hz, e⟩ := CircleSurgery.surjOn_pairCylinder (mem_univ (σ.symm p))
      exact ⟨z, hz, congrArg c (by rw [e, σ.apply_symm_apply])⟩
  rcases key c hc hcd with h | h
  · refine main flipMeridian (fun _ => rfl) ?_
    refine (key (c ∘ flipMeridian) (hc.comp flipMeridian.toHomeomorph.isOpenEmbedding)
      fun p => (flipMeridian.isLocalDiffeomorph p).comp _ _ (hcd _)).resolve_left fun h' => ?_
    have hn := CircleSurgery.isLocalDiffeomorph_nearTube
    set q : Circle × ℂ := ((1 : Circle), (1 : ℂ))
    have hmem : ∀ v : Circle × ℂ, v.2 ≠ 0 → (nearTube v : circleTimesSphereManifold.carrier) ∈ D :=
      fun v hv => CircleSurgery.forall_notMem_coreCircle_pairTubes_iff.2 ⟨v, hv, rfl⟩
    have hq : (discConj q).2 ≠ 0 := fun e => one_ne_zero ((map_eq_zero (starRingEnd ℂ)).1 e)
    have hdc : ∀ v, v.2 ≠ 0 → MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3)
        ((c ∘ pairCylinder) ∘ nearTube) v := fun v hv => ((hn v).comp _ _
      ((CircleSurgery.isLocalDiffeomorphAt_pairCylinder (hmem v hv)).comp _ _
        (hcd _))).mdifferentiableAt (by simp)
    have hσq := (flipMeridian.isLocalDiffeomorph (pairCylinder (nearTube q))).comp _ _
      (hcd (flipMeridian (pairCylinder (nearTube q))))
    have hd' := (((CircleSurgery.isLocalDiffeomorphAt_pairCylinder (hmem q one_ne_zero)).comp _ _
      hσq)).mdifferentiableAt (n := ∞) (by simp)
    -- turning the collar round is reflecting the disc
    have hrev : PreservesOrientationAt SolidTorus.orientation (-X.orientation)
        (((c ∘ pairCylinder) ∘ nearTube) ∘ discConj) q :=
      PreservesOrientationAt.comp (o' := -SolidTorus.orientation)
        (preservesOrientationAt_neg_neg_iff.2 ((h _ (hmem _ hq)).comp
          (CircleSurgery.isOrientationPreserving_nearTube _)
          (((CircleSurgery.isLocalDiffeomorphAt_pairCylinder (hmem _ hq)).comp _ _
            (hcd _)).mdifferentiableAt (by simp))
          ((hn _).mdifferentiableAt (by simp))))
        (preservesOrientationAt_discConj q) (hdc _ hq) (discConj.mdifferentiable (by simp) q)
    refine PreservesOrientationAt.not_neg ((h' _ (hmem q one_ne_zero)).comp
      (CircleSurgery.isOrientationPreserving_nearTube q) hd'
      ((hn q).mdifferentiableAt (by simp))) (hrev.congr ?_)
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds
      (show q.2 ≠ 0 from one_ne_zero)] with v (hv : v.2 ≠ 0)
    show c (flipMeridian (pairCylinder (nearTube v))) =
      c (pairCylinder (nearTube (v.1, conj v.2)))
    rw [CircleSurgery.pairCylinder_nearTube, CircleSurgery.pairCylinder_nearTube]
    refine congrArg c (Prod.ext (Prod.ext rfl ?_) (show √2 * (‖v.2‖⁻¹ - ‖v.2‖) =
      √2 * (‖conj v.2‖⁻¹ - ‖conj v.2‖) by rw [RCLike.norm_conj]))
    show (LensGluing.phase v.2)⁻¹ = LensGluing.phase (conj v.2)
    conv_rhs => rw [← LensGluing.phase_mul_norm v.2, map_mul, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj, mul_comm]
    exact (LensGluing.phase_ofReal_mul (norm_pos_iff.2 hv) _).symm
  · exact main (Diffeomorph.refl (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) _ ∞) (fun _ => rfl) h

/-- **Cutting along a torus and filling.**  A closed oriented manifold with a collared torus is the
splice of the two thin tubes of `S¹ × S²` and two tubes of a closed oriented manifold, whose part
outside the unit tubes is the given manifold less the band about the torus. -/
theorem exists_cutTorusFilling (hc : IsOpenEmbedding c)
    (hcd : ∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c p) :
    ∃ (A : ClosedOrientedManifold 3) (a : Fin 2 → Circle × ℂ → A.carrier)
      (f₁ : circleTimesSphereManifold.carrier → X.carrier) (f : A.carrier → X.carrier),
      IsFramedLinkTubes A.orientation a ∧
      (∀ z, (∀ i, z ∉ coreCircle (pairTubes i)) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₁ z) ∧
      (∀ z, (∀ i, z ∉ coreCircle (pairTubes i)) →
        PreservesOrientationAt circleTimesSphereManifold.orientation (-X.orientation) f₁ z) ∧
      InjOn f₁ {z | ∀ i, z ∉ coreCircle (pairTubes i)} ∧
      (∀ z, (∀ i, z ∉ coreCircle (a i)) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f z) ∧
      (∀ z, (∀ i, z ∉ coreCircle (a i)) →
        PreservesOrientationAt A.orientation X.orientation f z) ∧
      InjOn f {z | ∀ i, z ∉ coreCircle (a i)} ∧
      (∀ i (q : Circle × ℂ), q.2 ≠ 0 →
        f₁ (pairTubes i q) = f (a i (q.1, (‖q.2‖ ^ 2)⁻¹ • q.2))) ∧
      (∀ x y, (∀ i, x ∉ coreCircle (pairTubes i)) → (∀ i, y ∉ coreCircle (a i)) →
        f₁ x = f y → ∃ i, x ∈ range (pairTubes i)) ∧
      (∀ z, (∃ x, (∀ i, x ∉ coreCircle (pairTubes i)) ∧ f₁ x = z) ∨
        ∃ x, (∀ i, x ∉ coreCircle (a i)) ∧ f x = z) ∧
      f '' {z | ∀ i, z ∉ coreCircle (a i)} = (c '' {p | p.2 = 0})ᶜ ∧
      (∀ i (q : Circle × ℂ), q.2 ≠ 0 → f (a i q) ∈ range c) ∧
      f '' (⋃ i, a i '' {q | ‖q.2‖ < 1})ᶜ = (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
  classical
  obtain ⟨f₁, hd₁, ho₁, hi₁, hmem, hsurj⟩ := exists_reversing_cylinder hc hcd
  let G : Fin 2 → Circle × ℂ → X.carrier := fun i q => f₁ (pairTubes i (invertDisc q))
  have hpt := CircleSurgery.isFramedLinkTubes_pairTubes
  have hne : ∀ q : Circle × ℂ, q.2 ≠ 0 → (invertDisc q).2 ≠ 0 := fun q hq => by
    rw [← norm_ne_zero_iff, norm_snd_invertDisc]
    simpa using hq
  have hoff : ∀ i (q : Circle × ℂ), q.2 ≠ 0 → ∀ j, pairTubes i q ∉ coreCircle (pairTubes j) := by
    rintro i q hq j ⟨z, hz⟩
    rcases eq_or_ne j i with rfl | hji
    · exact hq (congrArg Prod.snd ((hpt.tube j).isOpenEmbedding.injective hz)).symm
    · exact disjoint_left.1 (hpt.disjoint hji) ⟨_, hz⟩ (mem_range_self q)
  have hG : ∀ i q, q.2 ≠ 0 → IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (G i) q ∧
      PreservesOrientationAt SolidTorus.orientation X.orientation (G i) q := fun i q hq => by
    obtain ⟨hid, hio⟩ := isLocalDiffeomorphAt_invertDisc hq
    have hz := hoff i _ (hne q hq)
    have hp := (hpt.tube i).isLocalDiffeomorph (invertDisc q)
    exact ⟨(hid.comp _ _ hp).comp _ _ (hd₁ _ hz),
      PreservesOrientationAt.comp (f := pairTubes i ∘ invertDisc)
        (preservesOrientationAt_neg_left_iff.2 (ho₁ _ hz))
        ((preservesOrientationAt_neg_neg_iff.2
          (SolidTorus.isOrientationPreserving_of_isOrientedTube (hpt.tube i) _)).comp hio
          (hp.mdifferentiableAt (by simp)) (hid.mdifferentiableAt (by simp)))
        ((hd₁ _ hz).mdifferentiableAt (by simp)) ((hid.comp _ _ hp).mdifferentiableAt (by simp))⟩
  have hGinj : ∀ (i j : Fin 2) (q q' : Circle × ℂ),
      q.2 ≠ 0 → q'.2 ≠ 0 → G i q = G j q' → i = j ∧ q = q' := by
    intro i j q q' hq hq' e
    have e' := hi₁ (hoff i _ (hne q hq)) (hoff j _ (hne q' hq')) e
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hpt.disjoint hij) ⟨_, rfl⟩ ⟨_, e'.symm⟩
    exact ⟨rfl, by simpa [invertDisc_invertDisc] using
      (congrArg invertDisc ((hpt.tube i).isOpenEmbedding.injective e') :)⟩
  have hGband : ∀ i q, q.2 ≠ 0 →
      (G i q ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ↔ ‖q.2‖ < 1) := fun i q hq => by
    refine (hmem _ _ (hoff i _ (hne q hq))).trans ?_
    have ht := norm_pos_iff.2 (hne q hq)
    have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : √(1 + ‖(invertDisc q).2‖ ^ 2) ^ 2 = 1 + ‖(invertDisc q).2‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [mem_Ioo, ← abs_lt, show invertDisc q = (q.1, (invertDisc q).2) from rfl,
      CircleSurgery.abs_snd_pairCylinder_pairTubes i q.1 (hne q hq), div_lt_one (by positivity),
      show ‖q.2‖ = ‖(invertDisc q).2‖⁻¹ by rw [norm_snd_invertDisc, inv_inv],
      inv_lt_one₀ ht]
    constructor <;> intro h
    · by_contra hle
      have hle : ‖(invertDisc q).2‖ ≤ 1 := not_lt.1 hle
      have : (‖(invertDisc q).2‖ * √(1 + ‖(invertDisc q).2‖ ^ 2)) ^ 2 ≤ √(2 : ℝ) ^ 2 := by
        have h1 := pow_le_one₀ (n := 2) (norm_nonneg _) hle
        rw [mul_pow, hs, h2]
        nlinarith
      exact (not_lt.2 ((pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this)) h
    · refine (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      have h1 := one_lt_pow₀ h two_ne_zero
      rw [mul_pow, hs, h2]
      nlinarith
  -- the sides of the collar
  have hGc : ∀ i q, q.2 ≠ 0 → G i q ∈ c '' {p | p.2 ∈ ({0}ᶜ : Set ℝ)} := fun i q hq => by
    have hz := hoff i _ (hne q hq)
    refine (hmem _ _ hz).2 fun h0 => ?_
    have := CircleSurgery.abs_snd_pairCylinder_pairTubes i q.1 (hne q hq)
    rw [show (pairCylinder (pairTubes i (q.1, (invertDisc q).2))).2 = 0 from h0, abs_zero] at this
    exact absurd this (ne_of_lt (div_pos (by positivity)
      (mul_pos (norm_pos_iff.2 (hne q hq)) (by positivity))))
  have hside : ∀ p : (Circle × Circle) × ℝ, p.2 ≠ 0 → ∃ i q, q.2 ≠ 0 ∧ G i q = c p := by
    intro p hp
    obtain ⟨z, hz, e⟩ := hsurj p
    have hp' : (pairCylinder z).2 ≠ 0 :=
      (hmem z {0}ᶜ hz).1 (e ▸ mem_image_of_mem c (show p.2 ∈ ({0}ᶜ : Set ℝ) from hp))
    obtain ⟨i, v, rfl⟩ : ∃ i v, pairTubes i v = z := by
      rcases hp'.lt_or_gt with h | h
      · exact ⟨1, (CircleSurgery.mem_range_pairTubes_iff hz).2.2 h⟩
      · exact ⟨0, (CircleSurgery.mem_range_pairTubes_iff hz).1.2 h⟩
    have hv : v.2 ≠ 0 := fun h => hz i ⟨v.1, congrArg (pairTubes i) (Prod.ext rfl h.symm)⟩
    exact ⟨i, invertDisc v, hne v hv, by simp only [G, invertDisc_invertDisc]; exact e⟩
  -- the two pieces
  let O : Opens X.carrier := ⟨(c '' {p | p.2 = 0})ᶜ, by
    rw [show {p : (Circle × Circle) × ℝ | p.2 = 0} = univ ×ˢ {0} by ext p; simp]
    exact ((isCompact_univ.prod isCompact_singleton).image hc.continuous).isClosed.isOpen_compl⟩
  have hGO : ∀ i q, q.2 ≠ 0 → G i q ∈ O := fun i q hq => by
    obtain ⟨p, hp, e⟩ := hGc i q hq
    rintro ⟨p', hp', e'⟩
    exact hp (hc.injective (e'.trans e.symm) ▸ hp')
  let o₀ : O := ⟨G 0 (1, 1), hGO 0 _ one_ne_zero⟩
  have : Nonempty O := ⟨o₀⟩
  have : Nonempty X.carrier := ⟨o₀⟩
  have hfar := isFramedLinkTubes_farTubes 2
  let P : Opens (capUnion 2).carrier :=
    ⟨⋃ i, range (farTubes 2 i), isOpen_iUnion fun i => (hfar.tube i).isOpenEmbedding.isOpen_range⟩
  let pt : Fin 2 → Circle × ℂ → P := fun i q => ⟨farTubes 2 i q, mem_iUnion.2 ⟨i, q, rfl⟩⟩
  have hpt' : ∀ b : P, ∃ i q, pt i q = b := fun ⟨x, hx⟩ => by
    obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hx
    exact ⟨i, q, rfl⟩
  let U : Set P := {b | ∀ i, (b : (capUnion 2).carrier) ∉ coreCircle (farTubes 2 i)}
  have hU : IsOpen U := by
    have hcl : IsClosed (⋃ i, coreCircle (farTubes 2 i)) := isClosed_iUnion_of_finite fun i =>
      (isCompact_range ((hfar.tube i).isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
    convert hcl.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ P))) using 1
    ext b
    simp [U]
  have : Nonempty P := ⟨pt 0 (1, 1)⟩
  have hUiff : ∀ i q, pt i q ∈ U ↔ q.2 ≠ 0 := fun i q => by
    refine ⟨fun h hq => h i ⟨q.1, congrArg (farTubes 2 i) (Prod.ext rfl hq.symm)⟩, ?_⟩
    rintro hq j ⟨z, hz⟩
    rcases eq_or_ne j i with rfl | hji
    · exact hq (congrArg Prod.snd ((hfar.tube j).isOpenEmbedding.injective hz)).symm
    · exact disjoint_left.1 (hfar.disjoint hji) ⟨_, hz⟩ (mem_range_self q)
  let g : P → X.carrier := fun b => capMap G b
  have hgpt : ∀ i q, g (pt i q) = G i q := capMap_farTubes G
  have hgO : ∀ b ∈ U, g b ∈ O := fun b hb => by
    obtain ⟨i, q, rfl⟩ := hpt' b
    exact hgpt i q ▸ hGO i q ((hUiff i q).1 hb)
  have hgd : ∀ b ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g b ∧
      PreservesOrientationAt ((capUnion 2).orientation.restrict P) X.orientation g b := by
    intro b hb
    obtain ⟨i, q, rfl⟩ := hpt' b
    obtain ⟨hGd, hGo⟩ := hG i q ((hUiff i q).1 hb)
    have hc' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (capMap G) (farTubes 2 i q) :=
      ((hfar.tube i).isLocalDiffeomorph q).of_comp_right
        (hGd.congr_of_eventuallyEq (.of_forall fun u => capMap_farTubes G i u))
    have ho' : PreservesOrientationAt (capUnion 2).orientation X.orientation (capMap G)
        (farTubes 2 i q) :=
      PreservesOrientationAt.of_comp_right
        (SolidTorus.isOrientationPreserving_of_isOrientedTube (hfar.tube i) q)
        (hGo.congr (.of_forall fun u => capMap_farTubes G i u))
        (hc'.mdifferentiableAt (by simp))
        (((hfar.tube i).isLocalDiffeomorph q).mdifferentiableAt (by simp))
    exact ⟨(P.isLocalDiffeomorph_val _).comp _ _ hc',
      PreservesOrientationAt.comp (f := (Subtype.val : P → (capUnion 2).carrier)) (x := pt i q) ho'
        ((capUnion 2).orientation.isOrientationPreserving_restrict P _)
        (hc'.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))⟩
  have hginj : InjOn g U := by
    intro b hb b' hb' e
    obtain ⟨i, q, rfl⟩ := hpt' b
    obtain ⟨j, q', rfl⟩ := hpt' b'
    rw [hgpt, hgpt] at e
    obtain ⟨rfl, rfl⟩ := hGinj i j q q' ((hUiff i q).1 hb) ((hUiff j q').1 hb') e
    rfl
  have hgc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g U :=
    fun b hb => (hgd b hb).1.contMDiffAt.contMDiffWithinAt
  have hinv := fun b (hb : b ∈ U) => map_nhds_and_contMDiffAt_invFunOn hU hgc hginj hb
    (((hgd b hb).1.mfderivToContinuousLinearEquiv (by simp)).bijective)
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) P O ∞ :=
    { toFun := fun b => if h : g b ∈ O then ⟨g b, h⟩ else o₀
      invFun := fun x => invFunOn g U x
      source := U
      target := Subtype.val ⁻¹' (g '' U)
      map_source' := fun b hb => by
        show _ ∈ g '' U
        rw [dif_pos (hgO b hb)]
        exact ⟨b, hb, rfl⟩
      map_target' := fun x ⟨b, hb, h⟩ => invFunOn_mem ⟨b, hb, h⟩
      left_inv' := fun b hb => by
        show invFunOn g U _ = b
        rw [dif_pos (hgO b hb)]
        exact hginj.leftInvOn_invFunOn hb
      right_inv' := fun x ⟨b, hb, h⟩ => by
        refine Subtype.ext ?_
        rw [dif_pos (hgO _ (invFunOn_mem ⟨b, hb, h⟩))]
        exact invFunOn_eq ⟨b, hb, h⟩
      open_source := hU
      open_target := by
        refine IsOpen.preimage continuous_subtype_val (isOpen_iff_mem_nhds.2 ?_)
        rintro _ ⟨b, hb, rfl⟩
        rw [← (hinv b hb).1]
        exact image_mem_map (hU.mem_nhds hb)
      contMDiffOn_toFun := fun b hb => by
        refine ContMDiffAt.contMDiffWithinAt ?_
        have hd := (hgd b hb).1.contMDiffAt
        have hev : (Subtype.val ∘ fun b => if h : g b ∈ O then (⟨g b, h⟩ : O) else o₀) =ᶠ[𝓝 b] g :=
          eventually_of_mem (hU.mem_nhds hb) fun y hy => by simp [dif_pos (hgO y hy)]
        exact (O.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
          (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hd.continuousAt.congr hev.symm))
          (hd.congr_of_eventuallyEq hev)
      contMDiffOn_invFun := by
        rintro x ⟨b, hb, h⟩
        have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn g U) (x : X.carrier) :=
          h ▸ (hinv b hb).2
        exact (h1.comp x contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt }
  have hΦval : ∀ b ∈ U, (Φ b : X.carrier) = g b := fun b hb =>
    congrArg Subtype.val (dif_pos (hgO b hb))
  have hΦo : ∀ b ∈ Φ.source, PreservesOrientationAt ((capUnion 2).orientation.restrict P)
      (X.orientation.restrict O) Φ b := fun b hb =>
    PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := X.orientation)
      (X.orientation.isOrientationPreserving_restrict O (Φ b))
      ((hgd b hb).2.congr (eventually_of_mem (hU.mem_nhds hb) fun y hy => hΦval y hy))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (Φ.mdifferentiableAt (by simp) hb)
  -- the glued manifold is closed
  set K : Set X.carrier := c '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image hc.continuous
  have : T2Space (OpenGluing Φ) := OpenGluing.t2Space fun x hx b hb => by
    have hxK : (x : X.carrier) ∉ K := by
      rintro ⟨p, -, hp⟩
      rcases eq_or_ne p.2 0 with h0 | h0
      · exact x.2 ⟨p, h0, hp⟩
      · obtain ⟨i, q, hq, e⟩ := hside p h0
        exact hx ⟨pt i q, (hUiff i q).2 hq, (hgpt i q).trans (e.trans hp)⟩
    obtain ⟨i, q, rfl⟩ := hpt' b
    have hq : q.2 = 0 := of_not_not fun h => hb ((hUiff i q).2 h)
    refine ⟨Subtype.val ⁻¹' Kᶜ, (hK.isClosed.isOpen_compl.preimage
      continuous_subtype_val).mem_nhds hxK,
      Subtype.val ⁻¹' (⋃ j, farTubes 2 j '' {q | ‖q.2‖ < 1}),
      ((isOpen_iUnion fun j => (hfar.tube j).isOpenEmbedding.isOpenMap _
        (isOpen_lt continuous_snd.norm continuous_const)).preimage
          continuous_subtype_val).mem_nhds (mem_iUnion.2 ⟨i, q, by simp [hq], rfl⟩), ?_⟩
    intro y hy hyU hyK
    obtain ⟨j, q', hq', e⟩ := mem_iUnion.1 hy
    obtain rfl : pt j q' = y := Subtype.ext e
    obtain ⟨p, hp, e'⟩ := (hGband j q' ((hUiff j q').1 hyU)).2 hq'
    exact hyK ⟨p, ⟨mem_univ _, Ioo_subset_Icc_self hp⟩,
      e'.trans ((hΦval _ hyU).trans (hgpt j q')).symm⟩
  set band : Set X.carrier := c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}
  have hband : bandᶜ ⊆ (O : Set X.carrier) := fun x hx => fun ⟨p, hp, e⟩ =>
    hx ⟨p, show p.2 ∈ Ioo (-1 : ℝ) 1 by rw [show p.2 = 0 from hp]; norm_num, e⟩
  have hbo : IsOpen band :=
    hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)
  have : CompactSpace (OpenGluing Φ) := by
    refine OpenGluing.compactSpace (K := Subtype.val ⁻¹' bandᶜ)
      (K' := ⋃ i, pt i '' {q | ‖q.2‖ ≤ 1}) ?_ (isCompact_iUnion fun i => ?_) fun y => ?_
    · rw [Subtype.isCompact_iff]
      convert hbo.isClosed_compl.isCompact using 1
      exact Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hband hx⟩, rfl⟩
    · rw [Subtype.isCompact_iff, image_image]
      refine IsCompact.image ?_ (hfar.tube i).isOpenEmbedding.continuous
      rw [show {q : Circle × ℂ | ‖q.2‖ ≤ 1} = univ ×ˢ Metric.closedBall (0 : ℂ) 1 by
        ext q; simp]
      exact isCompact_univ.prod (isCompact_closedBall _ _)
    obtain ⟨x, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right y
    · by_cases hx : (x : X.carrier) ∈ band
      · obtain ⟨p, hp, e⟩ := hx
        obtain ⟨i, q, hq, e'⟩ := hside p fun h0 => x.2 ⟨p, h0, e⟩
        refine .inr ⟨pt i q, mem_iUnion.2 ⟨i, q, ?_, rfl⟩, ?_⟩
        · exact ((hGband i q hq).1 (e' ▸ mem_image_of_mem c hp)).le
        · exact (OpenGluing.left_eq_right_iff.2 ⟨(hUiff i q).2 hq,
            Subtype.ext ((hΦval _ ((hUiff i q).2 hq)).trans
              ((hgpt i q).trans (e'.trans e)))⟩).symm
      · exact .inl ⟨x, hx, rfl⟩
    · obtain ⟨i, q, rfl⟩ := hpt' b
      have hq : q.2 = 0 := of_not_not fun h => hb ((hUiff i q).2 h)
      exact .inr ⟨pt i q, mem_iUnion.2 ⟨i, q, by simp [hq], rfl⟩, rfl⟩
  let A : ClosedOrientedManifold 3 :=
    { carrier := OpenGluing Φ, orientation := OpenGluing.orientation hΦo }
  let ψ : (capUnion 2).carrier → OpenGluing Φ :=
    extend Subtype.val (OpenGluing.right Φ) fun _ => OpenGluing.left Φ o₀
  have hψ : ∀ b : P, ψ b = OpenGluing.right Φ b :=
    fun b => Subtype.val_injective.extend_apply _ _ b
  have hψd : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x := fun x hx =>
    (P.isLocalDiffeomorph_val ⟨x, hx⟩).of_comp_right
      ((OpenGluing.isLocalDiffeomorph_right (Φ := Φ) ⟨x, hx⟩).congr_of_eventuallyEq
        (.of_forall hψ))
  have hψo : ∀ x ∈ P,
      PreservesOrientationAt (capUnion 2).orientation A.orientation ψ x := fun x hx =>
    PreservesOrientationAt.of_comp_right (f := Subtype.val) (x := (⟨x, hx⟩ : P))
      ((capUnion 2).orientation.isOrientationPreserving_restrict P _)
      (PreservesOrientationAt.congr (OpenGluing.isOrientationPreserving_right hΦo _)
        (.of_forall hψ))
      ((hψd x hx).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  have hψi : InjOn ψ (P : Set (capUnion 2).carrier) := fun x hx y hy e =>
    congrArg Subtype.val (OpenGluing.right_injective
      ((hψ ⟨x, hx⟩).symm.trans (e.trans (hψ ⟨y, hy⟩))))
  let a : Fin 2 → Circle × ℂ → A.carrier := fun i => ψ ∘ farTubes 2 i
  have ha : ∀ i q, a i q = OpenGluing.right Φ (pt i q) := fun i q => hψ (pt i q)
  have hat : IsFramedLinkTubes A.orientation a :=
    ⟨fun i => (hfar.tube i).comp_of_range_subset (U := (P : Set (capUnion 2).carrier))
        (range_subset_iff.2 fun q => mem_iUnion.2 ⟨i, q, rfl⟩) hψi hψd hψo,
      fun i j hij => disjoint_left.2 fun _ ⟨q, hq⟩ ⟨q', hq'⟩ => by
        refine disjoint_left.1 (hfar.disjoint hij) (mem_range_self q) ⟨q', ?_⟩
        exact congrArg Subtype.val (OpenGluing.right_injective
          (((ha j q').symm.trans (hq'.trans hq.symm)).trans (ha i q))), inferInstance⟩
  have hcoreEq : ∀ y, (∀ i, y ∉ coreCircle (a i)) ↔ ∃ x, OpenGluing.left Φ x = y := by
    refine fun y => ⟨fun h => ?_, ?_⟩
    · refine (OpenGluing.exists_left_or_right y).resolve_right ?_
      rintro ⟨b, hb, rfl⟩
      obtain ⟨i, q, rfl⟩ := hpt' b
      have hq : q.2 = 0 := of_not_not fun hh => hb ((hUiff i q).2 hh)
      exact h i ⟨q.1, (congrArg (a i) (Prod.ext rfl hq.symm :
        ((q.1, (0 : ℂ)) : Circle × ℂ) = q)).trans (ha i q)⟩
    · rintro ⟨x, rfl⟩ i ⟨z, hz⟩
      exact (hUiff i (z, 0)).1
        (OpenGluing.left_eq_right_iff.1 (hz.symm.trans (ha i (z, 0)))).1 rfl
  let f : A.carrier → X.carrier := extend (OpenGluing.left Φ) Subtype.val fun _ => o₀.1
  have hfl : ∀ x, f (OpenGluing.left Φ x) = x :=
    fun x => OpenGluing.left_injective.extend_apply _ _ x
  have hfd : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (OpenGluing.left Φ x) := fun x =>
    (OpenGluing.isLocalDiffeomorph_left (Φ := Φ) x).of_comp_right
      ((O.isLocalDiffeomorph_val x).congr_of_eventuallyEq (.of_forall hfl))
  have hfa : ∀ i q (hq : q.2 ≠ 0), a i q = OpenGluing.left Φ ⟨G i q, hGO i q hq⟩ := fun i q hq => by
    rw [ha, OpenGluing.right_of_mem ((hUiff i q).2 hq)]
    exact congrArg _ (Subtype.ext ((hΦval _ ((hUiff i q).2 hq)).trans (hgpt i q)))
  refine ⟨A, a, f₁, f, hat, hd₁, ho₁, hi₁, fun z hz => ?_, fun z hz => ?_, ?_, fun i q hq => ?_,
    fun x y hx hy e => ?_, fun z => ?_, ?_, fun i q hq => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (hcoreEq z).1 hz
    exact hfd x
  · obtain ⟨x, rfl⟩ := (hcoreEq z).1 hz
    exact PreservesOrientationAt.of_comp_right (OpenGluing.isOrientationPreserving_left hΦo x)
      (PreservesOrientationAt.congr (X.orientation.isOrientationPreserving_restrict O x)
        (.of_forall hfl))
      ((hfd x).mdifferentiableAt (by simp))
      ((OpenGluing.isLocalDiffeomorph_left x).mdifferentiableAt (by simp))
  · intro y hy y' hy' e
    obtain ⟨x, rfl⟩ := (hcoreEq y).1 hy
    obtain ⟨x', rfl⟩ := (hcoreEq y').1 hy'
    rw [hfl, hfl] at e
    rw [Subtype.ext e]
  · refine Eq.trans ?_ (congrArg f (hfa i _ (hne q hq)).symm)
    rw [hfl]
    show f₁ (pairTubes i q) = f₁ (pairTubes i (invertDisc (invertDisc q)))
    rw [invertDisc_invertDisc]
  · obtain ⟨x', rfl⟩ := (hcoreEq y).1 hy
    rw [hfl] at e
    have h0 : (pairCylinder x).2 ≠ 0 := fun h0 =>
      x'.2 (e ▸ (hmem x {0} hx).2 h0 : (x' : X.carrier) ∈ c '' {p | p.2 = 0})
    rcases h0.lt_or_gt with h | h
    · exact ⟨1, (CircleSurgery.mem_range_pairTubes_iff hx).2.2 h⟩
    · exact ⟨0, (CircleSurgery.mem_range_pairTubes_iff hx).1.2 h⟩
  · by_cases hz : z ∈ O
    · exact .inr ⟨_, (hcoreEq _).2 ⟨⟨z, hz⟩, rfl⟩, hfl _⟩
    · obtain ⟨p, -, rfl⟩ := not_not.1 hz
      exact .inl (hsurj p)
  · refine Subset.antisymm ?_ fun z hz => ⟨_, (hcoreEq _).2 ⟨⟨z, hz⟩, rfl⟩, hfl _⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := (hcoreEq y).1 hy
    rw [hfl]
    exact x.2
  · rw [hfa i q hq, hfl]
    exact image_subset_range c _ (hGc i q hq)
  · refine Subset.antisymm ?_ fun z hz => ⟨OpenGluing.left Φ ⟨z, hband hz⟩, ?_, hfl _⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := (hcoreEq y).1 fun i hi => hy (mem_iUnion.2 ⟨i, by
        obtain ⟨z, rfl⟩ := hi
        exact ⟨(z, 0), by simp, rfl⟩⟩)
      rw [hfl]
      rintro ⟨p, hp, e⟩
      obtain ⟨i, q, hq, e'⟩ := hside p fun h0 => x.2 ⟨p, h0, e⟩
      refine hy (mem_iUnion.2 ⟨i, q, (hGband i q hq).1 (e' ▸ mem_image_of_mem c hp), ?_⟩)
      rw [hfa i q hq]
      exact congrArg _ (Subtype.ext (e'.trans e))
    · rintro hmem'
      obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hmem'
      rcases eq_or_ne q.2 0 with h0 | h0
      · exact (hUiff i q).1 (OpenGluing.left_eq_right_iff.1 (e.symm.trans (ha i q))).1 h0
      · rw [hfa i q h0] at e
        have e' : G i q = z := congrArg Subtype.val (OpenGluing.left_injective e)
        exact hz (e' ▸ (hGband i q h0).2 hq)

end Canon

end
