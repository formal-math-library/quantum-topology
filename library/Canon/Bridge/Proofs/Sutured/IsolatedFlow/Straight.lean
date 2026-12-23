/-
A sign that is constant across a sheet next to its rim.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FingerFamily
import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Scaled
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Straight signs at a sheet

Near a sheet there is a field that turns the angle of the sheet map at unit speed, keeps the
height next to the rim and, where sutures cross the rim, the sign.  Read at the point of the
sheet on the same orbit, the sign becomes constant across the sheet next to the whole rim; it is
zero, positive and negative where the old sign is, so a finger family leads from one to the other.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_straight`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The rate along a combination of two fields is that combination of their rates. -/
private theorem rateAlong_combination (a : N → ℝ) (X Y : N → E3) (u : N → ℝ) (x : N) :
    rateAlong (fun y => a y • X y + (1 - a y) • Y y) u x =
      a x * rateAlong X u x + (1 - a x) * rateAlong Y u x := by
  let A : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  show A (a x • X x + (1 - a x) • Y x) = a x * A (X x) + (1 - a x) * A (Y x)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- A multiple of the second function keeps a pair submersive. -/
private theorem surjective_mfderiv_const_mul {f g : N → ℝ} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    {c : ℝ} (hc : c ≠ 0)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, c * g y)) x) := by
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [show (fun y => (f y, c * g y)) = L ∘ fun y => (f y, g y) from funext fun y => by simp [L],
    mfderiv_comp x L.differentiableAt.mdifferentiableAt (hf.prodMk_space hg), L.mfderiv_eq]
  exact Surjective.comp (g := L) (fun p => ⟨(p.1, p.2 / c), by simp [L, mul_div_cancel₀ _ hc]⟩) h

/-- A multiple of the middle function keeps a triple submersive. -/
private theorem surjective_mfderiv_const_mul_middle {f g k : N → ℝ} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x) {c : ℝ} (hc : c ≠ 0)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (f y, g y, k y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (f y, c * g y, k y)) x) := by
  set L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((c • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  rw [show (fun y => (f y, c * g y, k y)) = L ∘ fun y => (f y, g y, k y) from
      funext fun y => by simp [L],
    mfderiv_comp x L.differentiableAt.mdifferentiableAt
      (hf.prodMk_space (hg.prodMk_space hk)), L.mfderiv_eq]
  exact Surjective.comp (g := L)
    (fun p => ⟨(p.1, p.2.1 / c, p.2.2), by simp [L, mul_div_cancel₀ _ hc]⟩) h

/-- Multiplying by a constant multiplies the rate. -/
private theorem rateAlong_const_mul {u : N → ℝ} {x : N}
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x) (X : N → E3) (c : ℝ) :
    rateAlong X (fun y => c * u y) x = c * rateAlong X u x := by
  let L : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  exact DFunLike.congr_fun (L.hasMFDerivAt.comp x hu.hasMFDerivAt).mfderiv (X x)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A function with a constant rate along a field changes linearly along its orbit. -/
private theorem map_orbit_eq_add_mul {X : N → E3} {γ : ℝ → N}
    (hγ : IsMIntegralCurve (I := 𝓡 3) γ fun y => X y) {u : N → ℝ} {c δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ t ∈ Icc (-δ) δ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (γ t) ∧
      rateAlong X u (γ t) = c) : ∀ t ∈ Icc (-δ) δ, u (γ t) = u (γ 0) + t * c := by
  intro t ht
  have hder : ∀ r ∈ Icc (-δ) δ,
      HasDerivWithinAt (fun r => u (γ r) - r * c) 0 (Icc (-δ) δ) r := fun r hr => by
    have h := (hasDerivAt_map_curve hγ (hu r hr).1 (hu r hr).2).fun_sub
      ((hasDerivAt_id' r).mul_const c)
    simpa using h.hasDerivWithinAt
  have h := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder
    (fun r _ => by simp) (⟨by linarith, hδ⟩ : (0 : ℝ) ∈ Icc (-δ) δ) ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  linarith

variable [CompactSpace N]

/-- A smooth cut-off that is one near a closed set and vanishes outside an open one. -/
private theorem exists_cutoff {C V : Set N} (hC : IsClosed C) (hV : IsOpen V) (hCV : C ⊆ V) :
    ∃ a : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a ∧ (∀ x, a x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝ˢ C, a x = 1) ∧ tsupport a ⊆ V := by
  obtain ⟨f, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hV.isClosed_compl hC (disjoint_left.2 fun x hx hxC => hx (hCV hxC))
  refine ⟨f, f.contMDiff, h01, h1, fun x hx => by_contra fun hxV => ?_⟩
  obtain ⟨O, hO, hVO, hOf⟩ := eventually_nhdsSet_iff_exists.1 h0
  have : closure (support f) ⊆ Oᶜ :=
    closure_minimal (fun y hy hyO => hy (hOf y hyO)) hO.isClosed_compl
  exact this hx (hVO hxV)

namespace Piece

variable {P : Piece N} {φ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The angle of a sheet map is smooth where its value is in the slit plane. -/
private theorem contMDiffOn_angle (hφ : P.IsSheet φ) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (φ y).arg) (φ ⁻¹' Complex.slitPlane) :=
  fun y hy => by
    have h : ContDiffAt ℝ ∞ (fun z : ℂ => z.arg) (φ y) := by
      simp_rw [← Complex.log_im]
      exact Complex.imCLM.contDiff.contDiffAt.comp _
        ((Complex.contDiffAt_log hy).restrict_scalars ℝ)
    exact (h.contMDiffAt.comp y (hφ.contMDiff y)).contMDiffWithinAt

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- On the sheet the angle has the differential of `Im φ`. -/
private theorem mfderiv_angle (hφ : P.IsSheet φ) {x : N} (hx : φ x = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).arg) x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x := by
  have h : HasFDerivAt (fun z : ℂ => z.arg) Complex.imCLM (φ x) := by
    rw [hx]
    exact ((Complex.imCLM.hasFDerivAt.comp (1 : ℂ)
      (Complex.hasStrictFDerivAt_log_real Complex.one_mem_slitPlane).hasFDerivAt).congr_fderiv
        (by ext z; simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (Complex.log_im z).symm)
  have hd := ((hφ.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (h.hasMFDerivAt.comp x hd).mfderiv.trans
    (Complex.imCLM.hasMFDerivAt.comp x hd).mfderiv.symm

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- At the rim the height and the angle are transversal. -/
private theorem surjective_height_angle (hφ : P.IsSheet φ) {x : N} (hx : x ∈ P.rim φ) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).arg)) x) := by
  intro z
  obtain ⟨w, hw⟩ := hφ.transverse x hx.1 hx.2 z
  have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x :=
    (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).arg) x :=
    ((contMDiffOn_angle hφ).contMDiffAt ((Complex.isOpen_slitPlane.preimage
      hφ.contMDiff.continuous).mem_nhds (by simp [hx.2]))).mdifferentiableAt (by simp)
  refine ⟨w, ?_⟩
  rw [← hw]
  refine (mfderiv_pair_apply hh ha w).trans
    (Eq.trans ?_ (mfderiv_pair_apply hh ((hφ.contMDiff_im x).mdifferentiableAt (by simp)) w).symm)
  rw [mfderiv_angle hφ hx.2]
  rfl

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- Where a suture crosses the rim the height, the sign and the angle are transversal. -/
private theorem surjective_height_sign_angle (hφ : P.IsSheet φ) {x : N} (hx : x ∈ P.rim φ)
    (hs : P.sign x = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, (φ y).arg)) x) := by
  intro z
  obtain ⟨w, hw⟩ := hφ.transverse_sutures x hx.1 hs hx.2 z
  have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x :=
    (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.sign x :=
    (P.contMDiff_sign x).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).arg) x :=
    ((contMDiffOn_angle hφ).contMDiffAt ((Complex.isOpen_slitPlane.preimage
      hφ.contMDiff.continuous).mem_nhds (by simp [hx.2]))).mdifferentiableAt (by simp)
  have him : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
    (hφ.contMDiff_im x).mdifferentiableAt (by simp)
  refine ⟨w, ?_⟩
  rw [← hw]
  refine (mfderiv_pair_apply (g := fun y => (P.sign y, (φ y).arg)) hh (hsd.prodMk_space ha)
    w).trans (Eq.trans ?_ (mfderiv_pair_apply (g := fun y => (P.sign y, (φ y).im)) hh
      (hsd.prodMk_space him) w).symm)
  refine congrArg (Prod.mk _) ((mfderiv_pair_apply hsd ha w).trans
    (Eq.trans ?_ (mfderiv_pair_apply hsd him w).symm))
  rw [mfderiv_angle hφ hx.2]
  rfl

/-- A field that turns the angle at unit speed next to the sheet, keeps the height next to the
rim, and keeps the sign next to the crossings of sutures and rim. -/
private theorem exists_straightField (hφ : P.IsSheet φ) :
    ∃ v : N → E3,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) N)) ∧
      (∀ᶠ x in 𝓝ˢ (P.sheet φ), φ x ∈ Complex.slitPlane ∧
        rateAlong v (fun y => (φ y).arg) x = 1) ∧
      (∀ᶠ x in 𝓝ˢ (P.rim φ), rateAlong v P.height x = 0) ∧
      ∀ᶠ x in 𝓝ˢ {x ∈ P.rim φ | P.sign x = 0}, rateAlong v P.sign x = 0 := by
  set T := φ ⁻¹' Complex.slitPlane
  have hT : IsOpen T := Complex.isOpen_slitPlane.preimage hφ.contMDiff.continuous
  have hφc := hφ.contMDiff.continuous
  have hhc := P.isCompactSide.contMDiff.continuous
  have hsheet : IsClosed (P.sheet φ) :=
    (isClosed_le continuous_const hhc).inter (isClosed_eq hφc continuous_const)
  have hrim : IsClosed (P.rim φ) :=
    (isClosed_eq hhc continuous_const).inter (isClosed_eq hφc continuous_const)
  have hZ : IsClosed {x ∈ P.rim φ | P.sign x = 0} :=
    hrim.inter (isClosed_eq P.contMDiff_sign.continuous continuous_const)
  have hrs : P.rim φ ⊆ P.sheet φ := fun x hx => ⟨hx.1.ge, hx.2⟩
  have hone : ∀ x ∈ P.sheet φ, x ∈ T := fun x hx => by simp [T, hx.2]
  have hθ := contMDiffOn_angle hφ
  have hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height T := P.isCompactSide.contMDiff.contMDiffOn
  obtain ⟨vS, -, VS, hvS, -, -, hVS, hSV, hVST, hvS1⟩ := exists_field_mfderiv_eq hT hθ
    hsheet.isCompact hone (fun x hx => by
      rw [mfderiv_angle hφ hx.2]
      exact LinearMap.surjective (f := (show E3 →L[ℝ] ℝ from
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x).toLinearMap)
        fun h => hφ.regular x hx.1 hx.2 (ContinuousLinearMap.coe_injective h)) (1 : ℝ)
  obtain ⟨vR, -, VR, hvR, -, -, hVR, hRV, hVRT, hvR1⟩ := exists_field_mfderiv_eq hT
    (hH.prodMk_space hθ) hrim.isCompact (fun x hx => hone x (hrs hx))
    (fun x hx => surjective_height_angle hφ hx) ((0, 1) : ℝ × ℝ)
  obtain ⟨vZ, -, VZ, hvZ, -, -, hVZ, hZV, hVZT, hvZ1⟩ := exists_field_mfderiv_eq hT
    (hH.prodMk_space (P.contMDiff_sign.contMDiffOn.prodMk_space hθ)) hZ.isCompact
    (fun x hx => hone x (hrs hx.1))
    (fun x hx => surjective_height_sign_angle hφ hx.1 hx.2) ((0, 0, 1) : ℝ × ℝ × ℝ)
  have hdh : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x := fun x =>
    (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)
  have hds : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.sign x := fun x =>
    (P.contMDiff_sign x).mdifferentiableAt (by simp)
  have hdθ : ∀ x ∈ T, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).arg) x := fun x hx =>
    (hθ.contMDiffAt (hT.mem_nhds hx)).mdifferentiableAt (by simp)
  have hR1 : ∀ x ∈ VR, rateAlong vR P.height x = 0 ∧
      rateAlong vR (fun y => (φ y).arg) x = 1 := fun x hx =>
    Prod.ext_iff.1 ((mfderiv_pair_apply (hdh x) (hdθ x (hVRT hx)) (vR x)).symm.trans
      (hvR1 x hx))
  have hZ1 : ∀ x ∈ VZ, rateAlong vZ P.height x = 0 ∧ rateAlong vZ P.sign x = 0 ∧
      rateAlong vZ (fun y => (φ y).arg) x = 1 := fun x hx => by
    have h := Prod.ext_iff.1 ((mfderiv_pair_apply (g := fun y => (P.sign y, (φ y).arg)) (hdh x)
      ((hds x).prodMk_space (hdθ x (hVZT hx))) (vZ x)).symm.trans (hvZ1 x hx))
    exact ⟨h.1, Prod.ext_iff.1
      ((mfderiv_pair_apply (hds x) (hdθ x (hVZT hx)) (vZ x)).symm.trans h.2)⟩
  obtain ⟨b, hb, -, hb1, hbV⟩ := exists_cutoff hrim hVR hRV
  obtain ⟨a, ha, -, ha1, haV⟩ := exists_cutoff hZ hVZ hZV
  let w : N → E3 := fun y => b y • (show E3 from vR y) + (1 - b y) • (show E3 from vS y)
  refine ⟨fun y => a y • (show E3 from vZ y) + (1 - a y) • w y,
    (ha.smul_section hvZ).add_section ((contMDiff_const.sub ha).smul_section
      ((hb.smul_section hvR).add_section ((contMDiff_const.sub hb).smul_section hvS))), ?_, ?_, ?_⟩
  · filter_upwards [hVS.mem_nhdsSet.2 hSV] with x hx
    refine ⟨hVST hx, ?_⟩
    have hwx : rateAlong w (fun y => (φ y).arg) x = 1 := by
      refine (rateAlong_combination b vR vS _ x).trans ?_
      rw [show rateAlong vS (fun y => (φ y).arg) x = 1 from hvS1 x hx]
      by_cases hbx : x ∈ tsupport b
      · rw [(hR1 x (hbV hbx)).2]; ring
      · rw [image_eq_zero_of_notMem_tsupport hbx]; ring
    refine (rateAlong_combination a vZ w _ x).trans ?_
    rw [hwx]
    by_cases hax : x ∈ tsupport a
    · rw [(hZ1 x (haV hax)).2.2]; ring
    · rw [image_eq_zero_of_notMem_tsupport hax]; ring
  · filter_upwards [hb1, hVR.mem_nhdsSet.2 hRV] with x hbx hx
    have hwx : rateAlong w P.height x = 0 := by
      refine (rateAlong_combination b vR vS _ x).trans ?_
      rw [hbx, (hR1 x hx).1]; ring
    refine (rateAlong_combination a vZ w _ x).trans ?_
    rw [hwx]
    by_cases hax : x ∈ tsupport a
    · rw [(hZ1 x (haV hax)).1]; ring
    · rw [image_eq_zero_of_notMem_tsupport hax]; ring
  · filter_upwards [ha1, hVZ.mem_nhdsSet.2 hZV] with x hax hx
    refine (rateAlong_combination a vZ w _ x).trans ?_
    rw [hax, (hZ1 x hx).2.1]; ring

/-- **Straight signs at a sheet.**  Up to a finger family that keeps all signs, the sign of a
piece is constant next to the rim along a field that turns the angle of the sheet map at unit
speed next to the sheet and keeps the height next to the rim; near the zeros of the old sign the new one
is a positive multiple of it. -/
theorem IsSheet.exists_straight (hφ : P.IsSheet φ) :
    ∃ (Q : Piece N) (v : N → E3), Q.height = P.height ∧ Q.filled = P.filled ∧
      (∀ x, (0 < Q.sign x ↔ 0 < P.sign x) ∧ (Q.sign x = 0 ↔ P.sign x = 0)) ∧
      (∃ c > 0, ∀ x, P.sign x = 0 → Q.sign =ᶠ[𝓝 x] fun y => c * P.sign y) ∧
      Q.IsSheet φ ∧ (∃ S, P.IsFingerFamily φ S ∧ S 0 = P.sign ∧ S 1 = Q.sign) ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) N)) ∧
      (∀ᶠ x in 𝓝ˢ (P.sheet φ), φ x ∈ Complex.slitPlane ∧
        rateAlong v (fun y => (φ y).arg) x = 1) ∧
      ∀ᶠ x in 𝓝ˢ (P.rim φ), rateAlong v P.height x = 0 ∧ rateAlong v Q.sign x = 0 := by
  obtain ⟨v, hv, hvS, hvR, hvZ⟩ := exists_straightField hφ
  obtain ⟨Φ, hΦ0, hΦadd, hΦint, -⟩ := exists_flow_of_eq_zero (I := 𝓡 3) (v := fun y => v y) hv
    (isCompact_univ (X := N)) fun x hx => (hx (mem_univ x)).elim
  have hΦs := contMDiff_flow_of_eq_zero (I := 𝓡 3) (v := fun y => v y) hv hΦ0 hΦint
    (isCompact_univ (X := N)) fun x hx => (hx (mem_univ x)).elim
  obtain ⟨A, hA, hSA, hA1⟩ := eventually_nhdsSet_iff_exists.1 hvS
  obtain ⟨B, hB, hZB, hB1⟩ := eventually_nhdsSet_iff_exists.1 hvZ
  set T := φ ⁻¹' Complex.slitPlane
  set θ := fun y => (φ y).arg with hθdef
  set s := P.sign with hsdef
  have hφc := hφ.contMDiff.continuous
  have hT : IsOpen T := Complex.isOpen_slitPlane.preimage hφc
  have hAT : A ⊆ T := fun x hx => (hA1 x hx).1
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s := P.contMDiff_sign
  have hrim : IsClosed (P.rim φ) :=
    (isClosed_eq P.isCompactSide.contMDiff.continuous continuous_const).inter
      (isClosed_eq hφc continuous_const)
  have hRA : P.rim φ ⊆ A := fun x hx => hSA ⟨hx.1.ge, hx.2⟩
  have hθs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ T := contMDiffOn_angle hφ
  -- the sign read on the sheet
  set σ := fun y => s (Φ (-θ y) y) with hσdef
  have hσs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ T :=
    (hs.comp hΦs).comp_contMDiffOn (hθs.neg.prodMk contMDiffOn_id)
  have hΦc : Continuous fun p : ℝ × N => Φ p.1 p.2 := hΦs.continuous
  -- it is invariant next to the sheet
  have hσv : ∀ y ∈ A, rateAlong v σ y = 0 := fun y hy => by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (((hΦc.comp (continuous_id.prodMk
      continuous_const)).tendsto (0 : ℝ)) (hA.mem_nhds (show Φ 0 y ∈ A by rwa [hΦ0])))
    have hmem : ∀ t ∈ Icc (-(δ / 2)) (δ / 2), Φ t y ∈ A := fun t ht => hball (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      linarith [abs_le.2 ⟨ht.1, ht.2⟩])
    have hlin := map_orbit_eq_add_mul (hΦint y) (u := θ) (c := 1) (half_pos hδ).le fun t ht =>
      ⟨(hθs.contMDiffAt (hT.mem_nhds (hAT (hmem t ht)))).mdifferentiableAt (by simp),
        (hA1 _ (hmem t ht)).2⟩
    have hev : (fun t => σ (Φ t y)) =ᶠ[𝓝 (0 : ℝ)] fun _ => σ y := by
      filter_upwards [Icc_mem_nhds (neg_lt_zero.2 (half_pos hδ)) (half_pos hδ)] with t ht
      simp only [hσdef]
      rw [← hΦadd, hlin t ht, hΦ0]
      congr 2
      ring
    have hd := hasDerivAt_map_curve (hΦint y) (t := 0) (G := σ)
      (by rw [hΦ0]; exact (hσs.contMDiffAt (hT.mem_nhds (hAT hy))).mdifferentiableAt (by simp))
      (v := rateAlong v σ y) (by
        show rateAlong v σ (Φ 0 y) = rateAlong v σ y
        rw [hΦ0])
    exact hd.unique ((hasDerivAt_const (0 : ℝ) (σ y)).congr_of_eventuallyEq hev)
  -- where it has the sign of `s`
  set E := interior (T ∩ {y | σ y = s y}) ∪ (T ∩ {y | 0 < σ y * s y})
  have hE : IsOpen E := isOpen_interior.union
    ((hσs.continuousOn.mul hs.continuous.continuousOn).isOpen_inter_preimage hT isOpen_Ioi)
  have hRE : P.rim φ ⊆ E := fun x hx => by
    have hxT := hAT (hRA hx)
    have hθx : θ x = 0 := by simp [hθdef, hx.2]
    by_cases hs0 : s x = 0
    · refine Or.inl (mem_interior_iff_mem_nhds.2 ?_)
      have hxB : Φ 0 x ∈ B := by rw [hΦ0]; exact hZB ⟨hx, hs0⟩
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
        ((hΦc.tendsto (0, x)) (hB.mem_nhds hxB))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
      have hsmall : ∀ᶠ y in 𝓝 x, |θ y| < δ / 2 := by
        have hc := ((hθs.contMDiffAt (hT.mem_nhds hxT)).continuousAt).abs
        exact hc.eventually_lt_const (show |θ x| < δ / 2 by rw [hθx, abs_zero]; positivity)
      filter_upwards [hV, hsmall, hT.mem_nhds hxT] with y hyV hy hyT
      refine ⟨hyT, ?_⟩
      have hlin := map_orbit_eq_add_mul (hΦint y) (u := s) (c := 0) (half_pos hδ).le fun t ht =>
        ⟨(hs _).mdifferentiableAt (by simp), hB1 (Φ t y) (hUV (show (t, y) ∈ U ×ˢ V from
          ⟨hball (by
            rw [mem_ball_zero_iff, Real.norm_eq_abs]
            linarith [abs_le.2 ⟨ht.1, ht.2⟩]), hyV⟩))⟩
      simpa [hσdef, hΦ0] using hlin (-θ y) (abs_le.1 (by rw [abs_neg]; exact hy.le))
    · refine Or.inr ⟨hxT, ?_⟩
      show 0 < σ x * s x
      simp only [hσdef, hθx, neg_zero, hΦ0]
      exact mul_self_pos.2 hs0
  obtain ⟨χ, hχ, hχ01, hχ1, hχV⟩ := exists_cutoff hrim (hE.inter hA) (subset_inter hRE hRA)
  -- the blended sign
  set s₁ := fun y => s y + χ y * (σ y - s y) with hs₁def
  have hs₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₁ := fun x => by
    by_cases hx : x ∈ tsupport χ
    · exact (hs x).add ((hχ x).mul
        ((hσs.contMDiffAt (hT.mem_nhds (hAT (hχV hx).2))).sub (hs x)))
    · exact (hs x).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by simp [hs₁def, hy])
  -- between the old sign and the new one all signs agree, and equality holds near the zeros
  have hsigns : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y,
      (0 < s y + r * (s₁ y - s y) ↔ 0 < s y) ∧ (s y + r * (s₁ y - s y) = 0 ↔ s y = 0) := by
    intro r hr y
    by_cases hy : y ∈ tsupport χ
    · rcases (hχV hy).1 with h | h
      · have he : σ y = s y := (interior_subset h).2
        simp [hs₁def, he]
      · set q := r * χ y
        have hq0 : 0 ≤ q := mul_nonneg hr.1 (hχ01 y).1
        have hq1 : q ≤ 1 := mul_le_one₀ hr.2 (hχ01 y).1 (hχ01 y).2
        have hprod : 0 < σ y * s y := h.2
        have he : s y + r * (s₁ y - s y) = (1 - q) * s y + q * σ y := by
          simp only [hs₁def, q]; ring
        rw [he]
        rcases mul_pos_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : 0 < (1 - q) * s y + q * σ y :=
            (lt_min h2 h1).trans_le (Convex.min_le_combo (s y) (σ y) (sub_nonneg.2 hq1) hq0
              (sub_add_cancel 1 q))
          exact ⟨iff_of_true this h2, iff_of_false this.ne' h2.ne'⟩
        · have : (1 - q) * s y + q * σ y < 0 :=
            (Convex.combo_le_max (s y) (σ y) (sub_nonneg.2 hq1) hq0
              (sub_add_cancel 1 q)).trans_lt (max_lt h2 h1)
          exact ⟨iff_of_false this.not_gt h2.not_gt, iff_of_false this.ne h2.ne⟩
    · simp [hs₁def, image_eq_zero_of_notMem_tsupport hy]
  have hnear : ∀ x, s x = 0 → s₁ =ᶠ[𝓝 x] s := fun x hx => by
    by_cases hy : x ∈ tsupport χ
    · rcases (hχV hy).1 with h | h
      · filter_upwards [isOpen_interior.mem_nhds h] with y hy'
        have he : σ y = s y := (interior_subset hy').2
        simp [hs₁def, he]
      · simp [hx] at h
    · exact (notMem_tsupport_iff_eventuallyEq.1 hy).mono fun y hy => by simp [hs₁def, hy]
  have hsig1 : ∀ y, (0 < s₁ y ↔ 0 < s y) ∧ (s₁ y = 0 ↔ s y = 0) := fun y => by
    simpa using hsigns 1 ⟨zero_le_one, le_rfl⟩ y
  have hdh : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x := fun x =>
    (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)
  have hds : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) s x := fun x =>
    (hs x).mdifferentiableAt (by simp)
  have htr : ∀ x, P.height x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, s y)) x) := fun x hx h0 =>
    P.transverse x hx (by simp [← hsdef, h0])
  obtain ⟨Q₀, c, hc, hQh, hQs, -⟩ := exists_piece_of_transverse P.isCompactSide P.isConnected hs₁
    fun x hx h0 => by
      rw [((EventuallyEq.refl _ P.height).prodMk (hnear x ((hsig1 x).2.1 h0))).mfderiv_eq]
      exact htr x hx ((hsig1 x).2.1 h0)
  have hQ0 : ∀ y, c * s₁ y = 0 ↔ s y = 0 := fun y => by
    rw [mul_eq_zero, or_iff_right hc.ne', (hsig1 y).2]
  let Q : Piece N :=
    { height := P.height
      sign := fun y => c * s₁ y
      filled := P.filled
      isCompactSide := P.isCompactSide
      contMDiff_sign := contMDiff_const.mul hs₁
      transverse := fun x hx hxs => by
        have h := Q₀.transverse x (by rwa [hQh]) (by rwa [hQs])
        rwa [hQh, hQs] at h
      isConnected := P.isConnected
      filled_subset := fun x hx => ⟨(P.filled_subset hx).1, (hQ0 x).2 (P.filled_subset hx).2⟩
      filled_components := fun x hx => by
        rw [show {y | P.height y = 0 ∧ c * s₁ y = 0} = {y | P.height y = 0 ∧ P.sign y = 0} from
          ext fun y => and_congr_right fun _ => hQ0 y]
        exact P.filled_components x hx }
  have hsgn : ∀ x, (0 < Q.sign x ↔ 0 < P.sign x) ∧ (Q.sign x = 0 ↔ P.sign x = 0) := fun x =>
    ⟨(mul_pos_iff_of_pos_left hc).trans (hsig1 x).1, hQ0 x⟩
  have hsheet : Q.IsSheet φ :=
    ⟨hφ.contMDiff, hφ.norm_eq_one, hφ.regular, hφ.transverse, fun x hx hQ h1 => by
      have h0 : s x = 0 := (hQ0 x).1 hQ
      have hev : (fun y => c * s₁ y) =ᶠ[𝓝 x] fun y => c * s y :=
        (hnear x h0).mono fun y hy => congrArg (c * ·) hy
      show Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, c * s₁ y, (φ y).im)) x)
      rw [((EventuallyEq.refl _ P.height).prodMk
        (hev.prodMk (EventuallyEq.refl _ fun y => (φ y).im))).mfderiv_eq]
      exact surjective_mfderiv_const_mul_middle (hdh x) (hds x)
        ((hφ.contMDiff_im x).mdifferentiableAt (by simp)) hc.ne'
        (hφ.transverse_sutures x hx h0 h1),
      hφ.ne_one_of_filled⟩
  -- the family
  set τ := Real.smoothTransition with hτdef
  set μ := fun t => 1 + (c - 1) * τ t with hμdef
  let S : ℝ → N → ℝ := fun t y => μ t * (s y + τ t * (s₁ y - s y))
  have hμ : ∀ t, 0 < μ t := fun t => by
    have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    have h := (lt_min one_pos hc).trans_le (Convex.min_le_combo (1 : ℝ) c (sub_nonneg.2 h1) h0
      (sub_add_cancel 1 (Real.smoothTransition t)))
    simp only [smul_eq_mul] at h
    show 0 < 1 + (c - 1) * Real.smoothTransition t
    linarith
  have hS0 : ∀ t x, S t x = 0 → s x = 0 := fun t x h =>
    (hsigns (τ t) ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩ x).2.1
      ((mul_eq_zero.1 h).resolve_left (hμ t).ne')
  have hSev : ∀ t x, s x = 0 → S t =ᶠ[𝓝 x] fun y => μ t * s y := fun t x h0 =>
    (hnear x h0).mono fun y hy => by simp [S, hy]
  have hfam : P.IsFingerFamily φ S := by
    refine ⟨?_, fun t ht => ?_, fun t ht => ?_, fun t x hx h0 => ?_, fun t x hx h0 => ?_⟩
    · have hτs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => τ p.1 :=
        Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
      exact ((contMDiff_const.add (contMDiff_const.mul hτs))).mul
        ((hs.comp contMDiff_snd).add (hτs.mul
          ((hs₁.comp contMDiff_snd).sub (hs.comp contMDiff_snd))))
    · simp [S, μ, hτdef, Real.smoothTransition.zero_of_nonpos ht]
    · simp [S, μ, hτdef, Real.smoothTransition.one_of_one_le ht]
    · have h0' := hS0 t x h0
      rw [((EventuallyEq.refl _ P.height).prodMk (hSev t x h0')).mfderiv_eq]
      exact surjective_mfderiv_const_mul (hdh x) (hds x) (hμ t).ne' (htr x hx h0')
    · have h0' := hS0 t x h0
      have hcr : P.IsCrossingSign φ s := ⟨hs, htr, fun y hy h => hφ.transverse_sutures y hy.1 h
        hy.2⟩
      obtain ⟨w, hw1, hw2, hw3⟩ := hcr.exists_allowed hφ.contMDiff_im hx h0'
      refine ⟨w, hw1, hw2, ?_⟩
      rw [(hSev t x h0').mfderiv_eq]
      exact lt_of_lt_of_eq (mul_pos (hμ t) hw3)
        (rateAlong_const_mul (hds x) (fun _ => w) (μ t)).symm
  refine ⟨Q, v, rfl, rfl, hsgn, ⟨c, hc, fun x hx => (hnear x hx).mono fun y hy => ?_⟩, hsheet,
    ⟨S, hfam, ?_, ?_⟩, hv, hvS, ?_⟩
  · show c * s₁ y = c * P.sign y
    rw [hy]
  · funext y
    simp [S, μ, hτdef]
  · funext y
    simp [S, μ, hτdef, Q]
  · obtain ⟨O, hO, hRO, hO1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
    filter_upwards [hvR, (hO.inter hA).mem_nhdsSet.2 (subset_inter hRO hRA)] with x hxh hx
    refine ⟨hxh, ?_⟩
    have hev : Q.sign =ᶠ[𝓝 x] fun y => c * σ y := by
      filter_upwards [hO.mem_nhds hx.1] with y hy
      simp [Q, hs₁def, hO1 y hy]
    show rateAlong v Q.sign x = 0
    rw [rateAlong, hev.mfderiv_eq]
    exact (rateAlong_const_mul ((hσs.contMDiffAt (hT.mem_nhds (hAT hx.2))).mdifferentiableAt
      (by simp)) v c).trans (by rw [hσv x hx.2, mul_zero])

end Piece

end Canon.Sutured
