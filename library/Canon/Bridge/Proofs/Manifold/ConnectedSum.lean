/-
Oriented connected sums in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold.ConnectedSumPush
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc

/-!
# Connected sums glued by inversion are connected sums glued by reversing the radius

In `Manifold3.IsConnectedSum` two punctured copies of the model space are glued by inversion in
the unit sphere; in `Canon.IsOrientedConnectedSum` two punctured unit balls are glued by
`t u ↦ (1 - t) u`.  The first gives the second: shrink each chart eight times and move each
summand off its centre by `Canon.radialPush`.

## Main results

* `Manifold3.IsConnectedSum.toOther`: a connected sum in the first sense is one in the second.

Route: the map on each summand is the old one precomposed with a push that is the identity far
from the centre and carries the complement of the centre onto that of a closed ball of radius
one half; the balls lost in one summand lie in the other.
-/

noncomputable section

open Set Metric Function Filter Topology Module
open EuclideanGeometry (inversion)
open scoped Manifold ContDiff

namespace Canon

open PuncturedSum

variable {m : ℕ} {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (V m) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {oM : ManifoldOrientation I M} {oN : ManifoldOrientation I N} {oP : ManifoldOrientation I P}

/-- The map which is `radialPush` in the chart `i` shrunk eight times and the identity outside. -/
def pushDisc (i : V m → M) : M → M :=
  extend (fun v => i ((8 : ℝ) • v)) (i ∘ radialPush) id

/-- Multiplication by eight as a diffeomorphism of the model space. -/
def eightfold (m : ℕ) : V m ≃ₘ⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ V m :=
  (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 (8 : ℝ) (by norm_num))).toDiffeomorph

/-- The diffeomorphism multiplies by eight. -/
theorem eightfold_apply (v : V m) : eightfold m v = (8 : ℝ) • v := rfl

/-- Multiplication by eight preserves the standard orientation. -/
theorem isOrientationPreserving_eightfold :
    IsOrientationPreserving (standardOrientation (m + 1)) (standardOrientation (m + 1))
      (eightfold m) := fun v => by
  have hd : differential (𝓡 (m + 1)) (𝓡 (m + 1)) (eightfold m) v =
      (8 : ℝ) • ContinuousLinearMap.id ℝ (V m) :=
    differential_linear ((8 : ℝ) • ContinuousLinearMap.id ℝ (V m)) v
  change PreservesOrientation (differential (𝓡 (m + 1)) (𝓡 (m + 1)) (eightfold m) v).toLinearMap
    (euclideanOrientation (m + 1)) (euclideanOrientation (m + 1))
  rw [hd, preservesOrientation_self_iff_det_pos]
  simp

section PushDisc

variable {i : V m → M} (hi : Injective i)
include hi

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- In the shrunk chart the push is radial. -/
theorem pushDisc_apply (v : V m) : pushDisc i (i ((8 : ℝ) • v)) = i (radialPush v) :=
  (hi.comp (smul_right_injective (V m) (by norm_num : (8 : ℝ) ≠ 0))).extend_apply _ _ v

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Away from the image of the shrunk ball of radius two the push is the identity. -/
theorem pushDisc_of_forall {a : M} (ha : ∀ v, i ((8 : ℝ) • v) = a → 2 ≤ ‖v‖) :
    pushDisc i a = a := by
  by_cases h : ∃ v, i ((8 : ℝ) • v) = a
  · obtain ⟨v, rfl⟩ := h
    rw [pushDisc_apply hi, radialPush_of_norm_ge (ha v rfl)]
  · exact extend_apply' _ _ _ h

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A pushed point is in the chart only if the point was in it. -/
theorem exists_of_pushDisc_eq {a : M} (ha : a ≠ i 0) {x : V m} (h : pushDisc i a = i x) :
    ∃ v, v ≠ 0 ∧ a = i ((8 : ℝ) • v) ∧ radialPush v = x := by
  by_cases hr : ∃ v, i ((8 : ℝ) • v) = a
  · obtain ⟨v, rfl⟩ := hr
    exact ⟨v, fun e => ha (by rw [e, smul_zero]), rfl, hi (pushDisc_apply hi v ▸ h)⟩
  · exact absurd ⟨(8 : ℝ)⁻¹ • x, by
      rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul, ← h]
      exact extend_apply' _ _ _ hr⟩ hr

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The push does not reach the centre. -/
theorem pushDisc_ne {a : M} (ha : a ≠ i 0) : pushDisc i a ≠ i 0 := fun h => by
  obtain ⟨v, hv, -, e⟩ := exists_of_pushDisc_eq hi ha h
  exact radialPush_ne_zero hv e

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The push is injective off the centre. -/
theorem injOn_pushDisc : InjOn (pushDisc i) {i 0}ᶜ := by
  intro a ha b hb h
  by_cases hr : ∃ x, pushDisc i a = i x
  · obtain ⟨x, hx⟩ := hr
    obtain ⟨v, hv, rfl, rfl⟩ := exists_of_pushDisc_eq hi ha hx
    obtain ⟨w, hw, rfl, e⟩ := exists_of_pushDisc_eq hi hb (h ▸ hx)
    rw [injOn_radialPush hv hw e.symm]
  · have key : ∀ c, pushDisc i c = pushDisc i a → c = pushDisc i a := fun c hc => by
      rw [← hc]
      exact (pushDisc_of_forall hi fun v e =>
        absurd ⟨_, hc.symm.trans (e ▸ pushDisc_apply hi v)⟩ hr).symm
    exact (key a rfl).trans (key b h.symm).symm

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Every point outside the chart's closed ball of radius one half is a pushed one. -/
theorem exists_pushDisc_eq {b : M} (hb : ∀ x, b = i x → 1 / 2 < ‖x‖) :
    ∃ a, a ≠ i 0 ∧ pushDisc i a = b := by
  by_cases hr : ∃ x, b = i x
  · obtain ⟨x, rfl⟩ := hr
    obtain ⟨v, hv, rfl⟩ := exists_radialPush_eq (hb x rfl)
    exact ⟨_, fun e => smul_ne_zero (by norm_num) hv (hi e), pushDisc_apply hi v⟩
  · exact ⟨b, fun e => hr ⟨0, e⟩, pushDisc_of_forall hi fun v e => absurd ⟨_, e.symm⟩ hr⟩

omit [IsManifold I ∞ M] in
/-- Near a point outside the chart the push is the identity. -/
theorem pushDisc_eventuallyEq [T2Space M] (hc : Continuous i) {a : M} (ha : a ∉ range i) :
    pushDisc i =ᶠ[𝓝 a] id := by
  have hK : IsClosed ((fun v => i ((8 : ℝ) • v)) '' closedBall 0 2) :=
    ((isCompact_closedBall 0 2).image (hc.comp (continuous_const_smul (8 : ℝ)))).isClosed
  refine eventually_of_mem (hK.isOpen_compl.mem_nhds
    fun ⟨v, _, e⟩ => ha ⟨_, e⟩) fun b hb => pushDisc_of_forall hi fun v e => ?_
  by_contra hv
  exact hb ⟨v, mem_closedBall_zero_iff.2 (not_le.1 hv).le, e⟩

variable [T2Space M] (hl : IsLocalDiffeomorph (𝓡 (m + 1)) I ∞ i)
include hl

omit [IsManifold I ∞ M] in
/-- The push is a local diffeomorphism off the centre. -/
theorem isLocalDiffeomorphAt_pushDisc {a : M} (ha : a ≠ i 0) :
    IsLocalDiffeomorphAt I I ∞ (pushDisc i) a := by
  by_cases hr : a ∈ range i
  · obtain ⟨x, rfl⟩ := hr
    obtain ⟨v, rfl⟩ : ∃ v, (8 : ℝ) • v = x := ⟨(8 : ℝ)⁻¹ • x, by
      rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]⟩
    have hv : v ≠ 0 := fun e => ha (by rw [e, smul_zero])
    refine IsLocalDiffeomorphAt.of_comp_right (f := fun v => i ((8 : ℝ) • v)) (x := v)
      (((eightfold m).isLocalDiffeomorph v).comp (K := I) (P := M) (hl _)) ?_
    rw [show pushDisc i ∘ (fun v => i ((8 : ℝ) • v)) = i ∘ radialPush from
      funext (pushDisc_apply hi)]
    exact (isLocalDiffeomorphAt_radialPush hv).comp (K := I) (P := M) (hl _)
  · exact ((Diffeomorph.refl I M ∞).isLocalDiffeomorph a).congr_of_eventuallyEq
      (pushDisc_eventuallyEq hi hl.contMDiff.continuous hr)

/-- The push preserves orientation off the centre. -/
theorem preservesOrientationAt_pushDisc (hm : m ≠ 0)
    (ho : IsOrientationPreserving (standardOrientation (m + 1)) oM i) {a : M} (ha : a ≠ i 0) :
    PreservesOrientationAt oM oM (pushDisc i) a := by
  have hpa := isLocalDiffeomorphAt_pushDisc hi hl ha
  by_cases hr : a ∈ range i
  · obtain ⟨x, rfl⟩ := hr
    obtain ⟨v, rfl⟩ : ∃ v, (8 : ℝ) • v = x := ⟨(8 : ℝ)⁻¹ • x, by
      rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]⟩
    have hv : v ≠ 0 := fun e => ha (by rw [e, smul_zero])
    have hd := ((eightfold m).isLocalDiffeomorph v).comp (K := I) (P := M) (hl _)
    refine PreservesOrientationAt.of_comp_right (o := standardOrientation (m + 1))
      (f := i ∘ eightfold m) (x := v) ?_ ?_ (hpa.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))
    · exact PreservesOrientationAt.comp (ho (eightfold m v)) (isOrientationPreserving_eightfold v)
        ((hl _).mdifferentiableAt (by simp))
        (((eightfold m).isLocalDiffeomorph v).mdifferentiableAt (by simp))
    · rw [show pushDisc i ∘ (i ∘ eightfold m) = i ∘ radialPush from
        funext (pushDisc_apply hi)]
      exact PreservesOrientationAt.comp (ho (radialPush v))
        (preservesOrientationAt_radialPush (by simp; omega) _ hv)
        ((hl _).mdifferentiableAt (by simp))
        ((isLocalDiffeomorphAt_radialPush hv).mdifferentiableAt (by simp))
  · exact (preservesOrientationAt_id a).congr
      (pushDisc_eventuallyEq hi hl.contMDiff.continuous hr)

end PushDisc

/-- Inversion in the unit sphere commutes with linear isometries. -/
theorem inversion_map (L : V m ≃ₗᵢ[ℝ] V m) (v : V m) :
    inversion 0 1 (L v) = L (inversion 0 1 v) := by
  simp [inversion, dist_zero_right]

/-- The centre of the sphere excepted, inversion sends the ball of radius one half beyond two. -/
theorem half_lt_norm_inversion {v : V m} (hv : v ≠ 0) (h : ‖v‖ ≤ 1 / 2) :
    1 / 2 < ‖inversion 0 1 v‖ := by
  have e := EuclideanGeometry.dist_inversion_center (0 : V m) v 1
  rw [dist_zero_right, dist_zero_right, one_pow] at e
  rw [e, lt_div_iff₀ (norm_pos_iff.2 hv)]
  nlinarith

variable [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]

/-- Two summands with their charts glued by inversion form a connected sum glued by reversing
the radius. -/
theorem IsOrientedConnectedSum.of_inversion (hm : m ≠ 0) {i₁ : V m → M} {i₂ : V m → N}
    {j₁ : M → P} {j₂ : N → P} (hl₁ : IsLocalDiffeomorph (𝓡 (m + 1)) I ∞ i₁)
    (hi₁ : Injective i₁) (hl₂ : IsLocalDiffeomorph (𝓡 (m + 1)) I ∞ i₂) (hi₂ : Injective i₂)
    (ho₁ : IsOrientationPreserving (standardOrientation (m + 1)) oM i₁)
    (ho₂ : IsOrientationPreserving (standardOrientation (m + 1)) (-oN) i₂)
    (hj₁ : IsLocalDiffeomorphOn I I ∞ j₁ {i₁ 0}ᶜ) (hjinj₁ : InjOn j₁ {i₁ 0}ᶜ)
    (hj₂ : IsLocalDiffeomorphOn I I ∞ j₂ {i₂ 0}ᶜ) (hjinj₂ : InjOn j₂ {i₂ 0}ᶜ)
    (hp₁ : ∀ x, x ≠ i₁ 0 → PreservesOrientationAt oM oP j₁ x)
    (hp₂ : ∀ y, y ≠ i₂ 0 → PreservesOrientationAt oN oP j₂ y)
    (hcover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ)
    (hinter : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ))
    (hglue : ∀ x : V m, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (inversion 0 1 x))) :
    IsOrientedConnectedSum oM oN oP := by
  have hz₁ : (i₁ ∘ eightfold m) 0 = i₁ 0 := by simp [eightfold_apply]
  have hz₂ : (i₂ ∘ eightfold m) 0 = i₂ 0 := by simp [eightfold_apply]
  set U := puncturedAt I ((i₁ ∘ eightfold m) 0)
  set W := puncturedAt I ((i₂ ∘ eightfold m) 0)
  have hU : ∀ p : U, (p : M) ≠ i₁ 0 := fun p e => p.2 (e.trans hz₁.symm)
  have hW : ∀ q : W, (q : N) ≠ i₂ 0 := fun q e => q.2 (e.trans hz₂.symm)
  have hP₁ := fun p : U => isLocalDiffeomorphAt_pushDisc hi₁ hl₁ (hU p)
  have hP₂ := fun q : W => isLocalDiffeomorphAt_pushDisc hi₂ hl₂ (hW q)
  have hJ₁ := fun p : U => hj₁ ⟨_, pushDisc_ne hi₁ (hU p)⟩
  have hJ₂ := fun q : W => hj₂ ⟨_, pushDisc_ne hi₂ (hW q)⟩
  have hoJ₁ : ∀ p : U, PreservesOrientationAt oM oP (j₁ ∘ pushDisc i₁) p := fun p =>
    (hp₁ _ (pushDisc_ne hi₁ (hU p))).comp
      (preservesOrientationAt_pushDisc hi₁ hl₁ hm ho₁ (hU p))
      ((hJ₁ p).mdifferentiableAt (by simp)) ((hP₁ p).mdifferentiableAt (by simp))
  have hoJ₂ : ∀ q : W, PreservesOrientationAt oN oP (j₂ ∘ pushDisc i₂) q := fun q =>
    (hp₂ _ (pushDisc_ne hi₂ (hW q))).comp
      (preservesOrientationAt_neg_neg_iff.1
        (preservesOrientationAt_pushDisc hi₂ hl₂ hm ho₂ (hW q)))
      ((hJ₂ q).mdifferentiableAt (by simp)) ((hP₂ q).mdifferentiableAt (by simp))
  have hq : ∀ (b : N), b ≠ i₂ 0 → (∀ x, b = i₂ x → 1 / 2 < ‖x‖) →
      ∃ q : W, pushDisc i₂ q = b := fun b _ h => by
    obtain ⟨a, ha, e⟩ := exists_pushDisc_eq hi₂ h
    exact ⟨⟨a, fun e' => ha (e'.trans hz₂)⟩, e⟩
  have hp : ∀ (b : M), b ≠ i₁ 0 → (∀ x, b = i₁ x → 1 / 2 < ‖x‖) →
      ∃ p : U, pushDisc i₁ p = b := fun b _ h => by
    obtain ⟨a, ha, e⟩ := exists_pushDisc_eq hi₁ h
    exact ⟨⟨a, fun e' => ha (e'.trans hz₁)⟩, e⟩
  refine ⟨inferInstance, inferInstance, i₁ ∘ eightfold m, i₂ ∘ eightfold m,
    fun p : U => j₁ (pushDisc i₁ p), fun q : W => j₂ (pushDisc i₂ q),
    { disc₁ := (IsOrientedDisc.of_isOrientationPreserving
        (.of_continuous_injective_isOpenMap hl₁.contMDiff.continuous hi₁ hl₁.isOpenMap)
        hl₁ ho₁).comp_diffeomorph _ isOrientationPreserving_eightfold
      disc₂ := (IsOrientedDisc.of_isOrientationPreserving
        (.of_continuous_injective_isOpenMap hl₂.contMDiff.continuous hi₂ hl₂.isOpenMap)
        hl₂ ho₂).comp_diffeomorph _ isOrientationPreserving_eightfold
      isLocalDiffeomorph₁ := fun p => ((U.isLocalDiffeomorph_val p).comp (K := I) (P := P)
        ((hP₁ p).comp (K := I) (P := P) (hJ₁ p)))
      isLocalDiffeomorph₂ := fun q => ((W.isLocalDiffeomorph_val q).comp (K := I) (P := P)
        ((hP₂ q).comp (K := I) (P := P) (hJ₂ q)))
      injective₁ := fun p p' e => Subtype.ext <| injOn_pushDisc hi₁ (hU p) (hU p')
        (hjinj₁ (pushDisc_ne hi₁ (hU p)) (pushDisc_ne hi₁ (hU p')) e)
      injective₂ := fun q q' e => Subtype.ext <| injOn_pushDisc hi₂ (hW q) (hW q')
        (hjinj₂ (pushDisc_ne hi₂ (hW q)) (pushDisc_ne hi₂ (hW q')) e)
      orientation₁ := fun p => (hoJ₁ p).comp (oM.isOrientationPreserving_restrict U p)
        (((hP₁ p).comp (K := I) (P := P) (hJ₁ p)).mdifferentiableAt (by simp))
        ((U.isLocalDiffeomorph_val (n := ∞) p).mdifferentiableAt (by simp))
      orientation₂ := fun q => (hoJ₂ q).comp (oN.isOrientationPreserving_restrict W q)
        (((hP₂ q).comp (K := I) (P := P) (hJ₂ q)).mdifferentiableAt (by simp))
        ((W.isLocalDiffeomorph_val (n := ∞) q).mdifferentiableAt (by simp))
      cover := ?_
      eq_iff := ?_ }⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases hcover.symm ▸ mem_univ z with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · by_cases h : ∀ x, a = i₁ x → 1 / 2 < ‖x‖
      · obtain ⟨p, rfl⟩ := hp a ha h
        exact .inl ⟨p, rfl⟩
      · push Not at h
        obtain ⟨x, rfl, hx⟩ := h
        have hx0 : x ≠ 0 := fun e => ha (by rw [e]; rfl)
        obtain ⟨q, hq'⟩ := hq _
          (fun e => (EuclideanGeometry.inversion_eq_center one_ne_zero).not.2 hx0 (hi₂ e))
          fun y e => hi₂ e ▸ half_lt_norm_inversion hx0 hx
        exact .inr ⟨q, by simp only [hq', hglue x hx0]⟩
    · by_cases h : ∀ x, b = i₂ x → 1 / 2 < ‖x‖
      · obtain ⟨q, rfl⟩ := hq b hb h
        exact .inr ⟨q, rfl⟩
      · push Not at h
        obtain ⟨x, rfl, hx⟩ := h
        have hx0 : x ≠ 0 := fun e => hb (by rw [e]; rfl)
        have hy0 : inversion 0 1 x ≠ 0 :=
          (EuclideanGeometry.inversion_eq_center one_ne_zero).not.2 hx0
        obtain ⟨p, hp'⟩ := hp _ (fun e => hy0 (hi₁ e))
          fun y e => hi₁ e ▸ half_lt_norm_inversion hx0 hx
        exact .inl ⟨p, by simp only [hp', hglue _ hy0,
          EuclideanGeometry.inversion_inversion _ one_ne_zero]⟩
  · intro p q
    constructor
    · intro e
      obtain ⟨-, ⟨x, hx, rfl⟩, hxe⟩ := hinter.subset
        (show j₁ (pushDisc i₁ p) ∈ _ from ⟨mem_image_of_mem j₁ (pushDisc_ne hi₁ (hU p)),
          ⟨_, pushDisc_ne hi₂ (hW q), e.symm⟩⟩)
      have e₁ : pushDisc i₁ p = i₁ x :=
        hjinj₁ (pushDisc_ne hi₁ (hU p)) (fun h => hx (hi₁ h)) hxe.symm
      have hy := (EuclideanGeometry.inversion_eq_center one_ne_zero).not.2 hx
      have e₂ : pushDisc i₂ q = i₂ (inversion 0 1 x) :=
        hjinj₂ (pushDisc_ne hi₂ (hW q)) (fun h => hy (hi₂ h))
          (e.symm.trans (hxe.symm.trans (hglue x hx)))
      obtain ⟨v, hv, hpv, rfl⟩ := exists_of_pushDisc_eq hi₁ (hU p) e₁
      obtain ⟨w, hw, hqw, hwv⟩ := exists_of_pushDisc_eq hi₂ (hW q) e₂
      obtain ⟨u, hu, t, ht, rfl, rfl⟩ := (radialPush_eq_inversion_iff hv hw).1 hwv
      exact ⟨u, hu, t, ht, hpv, hqw⟩
    · rintro ⟨u, hu, t, ht, hpv, hqw⟩
      have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
      have hv : t • u ≠ 0 := smul_ne_zero ht.1.ne' hu0
      have hw : (1 - t) • u ≠ 0 := smul_ne_zero (sub_pos.2 ht.2).ne' hu0
      change j₁ (pushDisc i₁ p) = j₂ (pushDisc i₂ q)
      simp only [comp_apply, eightfold_apply] at hpv hqw
      rw [hpv, hqw, pushDisc_apply hi₁, pushDisc_apply hi₂, hglue _ (radialPush_ne_zero hv),
        (radialPush_eq_inversion_iff hv hw).2 ⟨u, hu, t, ht, rfl, rfl⟩]

/-- Some linear isometry carries the standard orientation to a given one. -/
theorem exists_isometry_isOrientationPreserving
    (oE : _root_.Orientation ℝ (V m) (Fin (finrank ℝ (V m)))) :
    ∃ L : V m ≃ₗᵢ[ℝ] V m, IsOrientationPreserving (standardOrientation (m + 1))
      (ManifoldOrientation.ofVectorSpace oE) L := by
  rcases ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation_eq_or_eq_neg oE with h | h
  · exact ⟨.refl ℝ (V m), h.symm ▸ isOrientationPreserving_id (standardOrientation (m + 1))⟩
  · exact ⟨reflect m, h.symm ▸ isOrientationPreserving_reflect m⟩

end Canon

namespace Manifold3

open Canon Canon.PuncturedSum

variable {m : ℕ} {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (V m) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {oM : Manifold.Orientation I M} {oN : Manifold.Orientation I N} {oP : Manifold.Orientation I P}
  [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]

/-- A connected sum of connected Hausdorff manifolds of dimension two or more, glued by inversion,
is one glued by reversing the radius. -/
theorem IsConnectedSum.toOther (hm : m ≠ 0) (h : IsConnectedSum oM oN oP) :
    IsOrientedConnectedSum oM.toOther oN.toOther oP.toOther := by
  obtain ⟨i₁, i₂, j₁, j₂, hl₁, hi₁, hl₂, hi₂, ⟨oE, ho₁, ho₂⟩, hj₁, hji₁, hj₂, hji₂, hp₁, hp₂,
    hc, hn, hg⟩ := isConnectedSum_iff_mapsInto.1 h
  rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_ofModel] at ho₁
  rw [← Manifold.Orientation.reverses_toOther_iff, Manifold.Orientation.toOther_ofModel] at ho₂
  obtain ⟨L, hL⟩ := exists_isometry_isOrientationPreserving oE
  have hLd := L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  have h0 : L (0 : V m) = 0 := map_zero _
  refine IsOrientedConnectedSum.of_inversion hm (i₁ := i₁ ∘ L) (i₂ := i₂ ∘ L) (j₁ := j₁) (j₂ := j₂)
    (fun v => (hLd v).comp (K := I) (P := M) (hl₁ _)) (hi₁.comp L.injective)
    (fun v => (hLd v).comp (K := I) (P := N) (hl₂ _)) (hi₂.comp L.injective)
    (fun v => PreservesOrientationAt.comp (ho₁ (L v)) (hL v)
      ((hl₁ _).mdifferentiableAt (by simp)) ((hLd v).mdifferentiableAt (by simp)))
    (fun v => PreservesOrientationAt.comp (ho₂ (L v)) (hL v)
      ((hl₂ _).mdifferentiableAt (by simp)) ((hLd v).mdifferentiableAt (by simp)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [comp_apply, h0]
  · rwa [comp_apply, h0]
  · rwa [comp_apply, h0]
  · rwa [comp_apply, h0]
  · intro x hx
    rw [comp_apply, h0] at hx
    exact (oM.preservesAt_iff_other oP j₁ x).1 (hp₁ x hx)
  · intro y hy
    rw [comp_apply, h0] at hy
    exact (oN.preservesAt_iff_other oP j₂ y).1 (hp₂ y hy)
  · rwa [comp_apply, comp_apply, h0]
  · rw [comp_apply, comp_apply, h0, hn, image_comp, image_compl_eq L.bijective, image_singleton,
      h0]
  · intro x hx
    rw [comp_apply, comp_apply, ← inversion_map]
    exact hg _ fun e => hx (L.injective (e.trans h0.symm))

end Manifold3
