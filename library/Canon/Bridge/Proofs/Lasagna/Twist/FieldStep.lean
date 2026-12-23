/-
Ignored framings pass between fields which are joined by segments of fields.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.Segment
import Canon.Lemmas.Lasagna.Twist.Proofs.Shells.Cut
import Canon.Lemmas.Lasagna.Twist.Reduction.Framed

/-!
# Changing the field along a link

A framed link of the sphere whose field goes along straight segments of fields to that of another
is joined to it by the lower half of a cylinder over itself, whose framing goes to the second
field and back.  If the algebra ignores the framing of the first link, the cylinder is the
identity, so its lower half has a value which is not zero and the forward rule applies to it.

## Main results

* `Lasagna.Theory.IgnoresFraming.of_segments`: the step.
-/

open scoped Manifold ContDiff DirectSum RealInnerProductSpace
open Metric Set Module

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {n : ℕ}

/-- The curves in `ℝ⁴` of a link of space are regular curves of the sphere. -/
private theorem isRegularCurve_link (L : Knot.Link 𝓘(ℝ, E3) E3 n) (i : Fin n) :
    RadialDiagram.IsRegularCurve fun t => (Knot.stereoInv (L i t) : E4) := by
  have hL := contDiff_link L i
  have hd : ∀ t, deriv (fun t => (Knot.stereoInv (L i t) : E4)) t =
      fderiv ℝ (fun x : E3 => (Knot.stereoInv x : E4)) (L i t) (deriv (L i) t) := fun t =>
    ((Knot.contDiff_coe_stereoInv.differentiable (by simp) (L i t)).hasFDerivAt.comp_hasDerivAt t
      (hL.differentiable (by simp) t).hasDerivAt).deriv
  refine ⟨fun t => ?_, Knot.contDiff_coe_stereoInv.comp hL,
    fun t => norm_eq_of_mem_sphere _, fun t => ?_, fun t h => ?_⟩
  · show (Knot.stereoInv (L i (t + 2 * Real.pi)) : E4) = Knot.stereoInv (L i t)
    rw [L.periodic i t]
  · have h := ((Knot.contDiff_coe_stereoInv.comp hL).differentiable (by simp) t).hasDerivAt
    have h2 := (h.norm_sq).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [norm_eq_of_mem_sphere]))
    change 2 * ⟪_, _⟫ = (0 : ℝ) at h2
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  · rw [hd] at h
    have h0 := (map_eq_zero_iff _ (Knot.fderiv_coe_stereoInv_injective _)).1 h
    refine L.mfderiv_ne_zero' i t ?_
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv]; exact h0)

/-- The points and vectors in `ℝ⁴` of a framed link of space. -/
private theorem IsFramedBy.image_framing {K : SphereLink} {L : Knot.Link 𝓘(ℝ, E3) E3 n}
    {V : Fin n → ℝ → E3} (h : IsFramedBy K L V) :
    (fun v => ((v.proj : E4), sphereVec v)) '' K.framing =
      {w | ∃ i t, w = ((Knot.stereoInv (L i t) : E4),
        fderiv ℝ (fun x : E3 => (Knot.stereoInv x : E4)) (L i t) (V i t))} := by
  rw [h.framing_eq]
  ext w
  constructor
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, Prod.ext rfl (sphereVec_spaceVec _ _)⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, ⟨i, t, rfl⟩, Prod.ext rfl (sphereVec_spaceVec _ _)⟩

/-- The radial projection of a preconnected set of radial points over a link. -/
private theorem mem_connectedComponentIn_carrier {T : SphereLink} {S : Set E4}
    (hS : ∀ x ∈ S, ∃ s > (0 : ℝ), ∃ p ∈ T.carrier, x = s • (p : E4))
    (p q : sphere (0 : E4) 1)
    (h : (q : E4) ∈ connectedComponentIn S (p : E4)) :
    q ∈ connectedComponentIn T.carrier p := by
  have hpS : (p : E4) ∈ S := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  let f : E4 → E4 := fun x => ‖x‖⁻¹ • x
  set C := connectedComponentIn S (p : E4)
  have hf : ContinuousOn f C := fun x hx => by
    obtain ⟨s, hs, a, -, rfl⟩ := hS x (connectedComponentIn_subset _ _ hx)
    exact ((continuousAt_id.norm.inv₀ (by
      simp [norm_smul, hs.ne', norm_eq_of_mem_sphere])).smul continuousAt_id).continuousWithinAt
  have hsub : f '' C ⊆ Subtype.val '' T.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, a, ha, rfl⟩ := hS x (connectedComponentIn_subset _ _ hx)
    refine ⟨a, ha, ?_⟩
    simp [f, norm_smul, abs_of_pos hs, inv_smul_smul₀ hs.ne', norm_eq_of_mem_sphere]
  have hval : ∀ a : sphere (0 : E4) 1, f (a : E4) = a := fun a => by
    simp [f, norm_eq_of_mem_sphere]
  have hpre : IsPreconnected (Subtype.val ⁻¹' (f '' C) : Set (sphere (0 : E4) 1)) := by
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rw [image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))]
    exact isPreconnected_connectedComponentIn.image f hf
  exact hpre.subset_connectedComponentIn (s := Subtype.val ⁻¹' (f '' C))
    ⟨_, mem_connectedComponentIn hpS, hval p⟩
    (fun a ha => by
      obtain ⟨b, hb, e⟩ := hsub ha
      exact Subtype.ext e ▸ hb)
    ⟨_, h, hval q⟩

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N} {K K' : SphereLink}
  {L : Knot.Link 𝓘(ℝ, E3) E3 n} {V V' : Fin n → ℝ → E3}

/-- **The step along segments of fields.**  If a link is framed by two fields which are joined by
segments of fields and the algebra ignores the first framing, then it ignores the second, by the
forward rule, as all cylinders act by signs and no space vanishes. -/
theorem IgnoresFraming.of_segments (hsign : ∀ T, A.ActsBySigns T)
    (hnz : ∀ T, ∃ p, ∃ x : A.space T p, x ≠ 0)
    (hfwd : ∀ (M T : SphereLink) (E : Diagram (fun _ : Unit => M) T), A.ActsBySigns T →
      A.IgnoresFraming M →
      (∀ p ∈ T.carrier, ∀ q ∈ T.carrier,
        (q : E4) ∈ connectedComponentIn E.surface.carrier (p : E4) →
          q ∈ connectedComponentIn T.carrier p) →
      (∃ d v, A.evaluate E d v ≠ 0) → A.IgnoresFraming T)
    (hV : IsFramingField L V) (hV' : IsFramingField L V') (hK : IsFramedBy K L V)
    (hK' : IsFramedBy K' L V')
    (hseg : ∀ i t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ m : ℝ,
      m • deriv (L i) t ≠ (1 - s) • V i t + s • V' i t)
    (h : A.IgnoresFraming K) : A.IgnoresFraming K' := by
  let dσ : E3 → E3 →L[ℝ] E4 := fderiv ℝ fun x : E3 => (Knot.stereoInv x : E4)
  let c : Fin n → ℝ → E4 := fun i t => Knot.stereoInv (L i t)
  let P : (Fin n → ℝ → E3) → Fin n → ℝ → E4 := fun W i t => dσ (L i t) (W i t)
  have hc : ∀ i, RadialDiagram.IsRegularCurve (c i) := isRegularCurve_link L
  have hP : ∀ W, IsFramingField L W →
      (∀ i, ContDiff ℝ ∞ (P W i)) ∧ ∀ i, Function.Periodic (P W i) (2 * Real.pi) := fun W hW =>
    ⟨fun i => ((Knot.contDiff_coe_stereoInv.fderiv_right (m := ∞) le_rfl).comp
      (contDiff_link L i)).clm_apply (hW.contDiff i),
    fun i t => by simp only [P]; rw [L.periodic i t, hW.periodic i t]⟩
  have hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun i j s t e => L.injective' i j s t (Knot.stereoInv_injective (Subtype.ext e))
  have hd : ∀ i t, deriv (c i) t = dσ (L i t) (deriv (L i) t) := fun i t =>
    ((Knot.contDiff_coe_stereoInv.differentiable (by simp) (L i t)).hasFDerivAt.comp_hasDerivAt t
      ((contDiff_link L i).differentiable (by simp) t).hasDerivAt).deriv
  have horth : ∀ i t u, ⟪c i t, dσ (L i t) u⟫ = 0 := fun i t u => by
    have hx := (Knot.contDiff_coe_stereoInv.differentiable (by simp) (L i t)).hasFDerivAt
    have h2 := (hx.norm_sq).unique ((hasFDerivAt_const (1 : ℝ) (L i t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [norm_eq_of_mem_sphere]))
    have h3 := DFunLike.congr_fun h2 u
    simpa [c, dσ] using h3
  have hseg' : ∀ i t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ,
      (1 - s) • P V i t + s • P V' i t ≠ a • c i t + b • deriv (c i) t := by
    intro i t s hs a b e
    have e' : dσ (L i t) ((1 - s) • V i t + s • V' i t - b • deriv (L i) t) = a • c i t := by
      simp only [map_sub, map_add, map_smul, ← hd, P] at e ⊢
      rw [e, add_sub_cancel_right]
    have ha : a = 0 := by
      have := congrArg (fun z => ⟪c i t, z⟫) e'
      rw [horth, real_inner_smul_right, real_inner_self_eq_norm_sq, (hc i).norm_eq] at this
      simpa using this.symm
    rw [ha, zero_smul, ← map_zero (dσ (L i t))] at e'
    exact hseg i t s hs b (sub_eq_zero.1 (Knot.fderiv_coe_stereoInv_injective _ e')).symm
  have hcar : Subtype.val '' K.carrier = {z | ∃ i t, z = c i t} := by
    rw [hK.carrier_eq]
    ext z
    exact ⟨fun ⟨_, ⟨i, t, rfl⟩, e⟩ => ⟨i, t, e.symm⟩,
      fun ⟨i, t, e⟩ => ⟨_, ⟨i, t, rfl⟩, e.symm⟩⟩
  let φ : ℝ → ℝ := fun ρ => Real.smoothTransition (4 * ρ - 2) * Real.smoothTransition (4 - 4 * ρ)
  have hφ : ContDiff ℝ ∞ φ := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hφI : ∀ ρ, φ ρ ∈ Icc (0 : ℝ) 1 := fun ρ =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hφ0 : φ (1 / 2) = 0 := by norm_num [φ, Real.smoothTransition.zero]
  have hφ1 : φ 1 = 0 := by norm_num [φ, Real.smoothTransition.zero]
  have hφm : φ (3 / 4) = 1 := by norm_num [φ, Real.smoothTransition.one]
  have hfra := hK.image_framing
  obtain ⟨E, hEb, hEc, hEn⟩ := Diagram.exists_weightedCylinder K K hc hinj (hP V hV).1 (hP V hV).2
    (hP V' hV').1 (hP V' hV').2 hcar hφ hφI (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (by rw [hfra, hφ0]; simp [P, c, dσ]) rfl (by rw [hfra, hφ1]; simp [P, c, dσ]) hseg'
  have hcK : K'.carrier = K.carrier := by rw [hK.carrier_eq, hK'.carrier_eq]
  have hEfr : E.surface.frames ∩ {w | 1 / 2 ≤ ‖w.1.proj‖} = K.coneFrames (1 / 2) :=
    E.frames_inter_of_carrier_inter (by norm_num) (by norm_num) (by
      rw [hEc]
      exact inter_eq_left.2 fun x ⟨p, _, s, hs, e⟩ => by
        rw [e]
        simp [norm_smul, norm_eq_of_mem_sphere, abs_of_nonneg (le_trans (by norm_num) hs.1 :
          (0 : ℝ) ≤ s)]
        linarith [hs.1])
  have hmid : E.surface.Crosses (Ball.affine 0 (3 / 4) (by norm_num)) K' := by
    refine Surface.crosses_centred (S := E.surface) _ (fun p => ?_) (fun v hv => ?_)
      fun v hv => ?_
    · rw [hEc, hcK]
      constructor
      · rintro ⟨q, hq, s, hs, e⟩
        have hn := congrArg norm e
        rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
          Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (le_trans (by norm_num) hs.1)]
          at hn
        rw [← hn] at e
        exact Subtype.ext (smul_right_injective E4 (by norm_num : (3 / 4 : ℝ) ≠ 0) e) ▸ hq
      · exact fun hp => ⟨p, hp, 3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
    · have hv' : v ∈ K.tangents := by rwa [hK.tangents_eq, ← hK'.tangents_eq]
      exact (hEfr.symm.subset ⟨v, hv', 3 / 4, ⟨by norm_num, by norm_num⟩, 1, 0, 0, 3 / 4,
        by norm_num, by simp⟩).1
    · obtain ⟨i, t, e⟩ := (Set.ext_iff.1 hK'.image_framing _).1 ⟨v, hv, rfl⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [e1, e2]
      have := hEn i t (3 / 4) ⟨by norm_num, by norm_num⟩
      rw [hφm, sub_self, zero_smul, zero_add, one_smul] at this
      exact this
  obtain ⟨D₁, D₂, hcomp, -, -, hD₁c, -⟩ :=
    E.exists_cut A (by norm_num) (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1) hEb hmid
  have hD₁ : ∀ x ∈ D₁.surface.carrier, ∃ s > (0 : ℝ), ∃ p ∈ K'.carrier, x = s • (p : E4) := by
    intro x hx
    obtain ⟨p, hp, s, hs, e⟩ := hEc.subset (hD₁c.subset (mem_image_of_mem _ hx)).1
    refine ⟨4 / 3 * s, by linarith [hs.1], p, hcK ▸ hp, ?_⟩
    rw [mul_smul, ← e, smul_smul]
    norm_num
  refine hfwd K K' D₁ (hsign K') h
    (fun p _ q _ hpq => mem_connectedComponentIn_carrier hD₁ p q hpq) ?_
  obtain ⟨d, x, hx⟩ := hnz K
  refine ⟨fun _ => d, fun _ => x, fun h0 => hx ?_⟩
  have hid := h.totalMap_eq_id (E := E) ⟨1 / 2, by norm_num, by norm_num, hEb, hEc⟩
  have := LinearMap.congr_fun (hcomp.symm.trans hid) (DirectSum.of (fun p => A.space K p) d x)
  rw [LinearMap.comp_apply, totalMap_of, h0, map_zero, map_zero, LinearMap.id_apply] at this
  exact DirectSum.of_injective (β := fun p => A.space K p) d (this.symm.trans (map_zero _).symm)

end Theory

end Lasagna

end
