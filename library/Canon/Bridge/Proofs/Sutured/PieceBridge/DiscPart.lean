/-
A disc on a suture makes the sides next to it discs.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Parts
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Parts

/-!
# A disc on a suture

Let `R(γ)` be incompressible and let a disc in the manifold meet the boundary in a suture, its
rim.  With the part of the annulus up to the edge it is a disc meeting `R(γ)` in its rim, so that
edge bounds a disc in `R(γ)`, which is then the whole component of `R₊`, or of `R₋`, there.

## Main results

* `Sutured.SuturedManifold.exists_disc_in_side`: the disc in `R(γ)` on the edge of the annulus.
* `Sutured.SuturedManifold.IsPieceModel.sideComponent_of_suture_disc`: it is the component.
-/

open scoped Manifold ContDiff
open Set Filter Function Metric Topology

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- A disc meeting the boundary in a suture, widened along the annulus to the edge at `a = ±1`,
gives by incompressibility a disc in `R(γ)` bounded by that edge. -/
theorem exists_disc_in_side (hI : Manifold3.IsLoopIncompressible γ.surfaceR) {a : ℝ} (ha : |a| = 1)
    {k : closedBall (0 : ℂ) 1 → M} (hk : IsEmbedding k)
    (hkb : ∀ z, k z ∈ (𝓡∂ 3).boundary M ↔ ‖(z : ℂ)‖ = 1) {i : Fin γ.numAnnuli}
    (hki : k '' {z | ‖(z : ℂ)‖ = 1} = range (γ.suture i)) :
    ∃ f : closedBall (0 : ℂ) 1 → γ.surfaceR, IsEmbedding f ∧
      Subtype.val '' (f '' {z | ‖(z : ℂ)‖ = 1}) = range fun w => γ.collar i (w, a) := by
  have hRb : γ.surfaceR ⊆ (𝓡∂ 3).boundary M := fun x hx =>
    γ.boundary_eq.superset (Or.inl (Or.inl hx))
  have hcol : ∀ (w : Circle) (t : ℝ), γ.collar i (w, t) ∈ γ.surfaceR ↔ 1 ≤ |t| := fun w t => by
    rw [le_abs]
    exact or_congr (γ.mem_rPlus_iff i (w, t)) ((γ.mem_rMinus_iff i (w, t)).trans le_neg.symm)
  have hchoose : ∀ z : {z : closedBall (0 : ℂ) 1 // ‖(z : ℂ)‖ = 1},
      ∃ w, γ.suture i w = k z := fun z => hki.subset ⟨z, z.2, rfl⟩
  choose w hw using hchoose
  have hwc : Continuous w := by
    have h : IsEmbedding (γ.suture i) :=
      (γ.collar_isEmbedding i).comp (isEmbedding_prodMkLeft 0)
    refine h.isInducing.continuous_iff.2 ?_
    rw [show γ.suture i ∘ w = fun z => k z.1 from funext hw]
    exact hk.continuous.comp continuous_subtype_val
  let r : closedBall (0 : ℂ) 1 → ℝ := fun z => max ‖(z : ℂ)‖ (1 / 2)
  have hrpos : ∀ z, 0 < r z := fun z => lt_max_of_lt_right one_half_pos
  let u : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨(r z)⁻¹ • (z : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (hrpos z), inv_mul_le_one₀ (hrpos z)]
      exact le_max_left _ _⟩
  have hrc : Continuous r := continuous_subtype_val.norm.max continuous_const
  have huc : Continuous u :=
    ((hrc.inv₀ fun z => (hrpos z).ne').smul continuous_subtype_val).subtype_mk _
  have hu : ∀ z : closedBall (0 : ℂ) 1, (1 : ℝ) / 2 ≤ ‖(z : ℂ)‖ → ‖(u z : ℂ)‖ = 1 := fun z hz => by
    show ‖(r z)⁻¹ • (z : ℂ)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hrpos z), show r z = ‖(z : ℂ)‖ from
      max_eq_left hz, inv_mul_cancel₀ (by linarith)]
  have hu2 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 → (u z : ℂ) = (2 : ℝ) • (z : ℂ) :=
      fun z hz => by
    show (r z)⁻¹ • (z : ℂ) = _
    rw [show r z = 1 / 2 from max_eq_right hz, one_div, inv_inv]
  let d : closedBall (0 : ℂ) 1 → M := fun z =>
    if h : ‖(z : ℂ)‖ ≤ 1 / 2 then k (u z)
    else γ.collar i (w ⟨u z, hu z (not_le.1 h).le⟩, a * (2 * ‖(z : ℂ)‖ - 1))
  have houter : ∀ (z : closedBall (0 : ℂ) 1) (hz : (1 : ℝ) / 2 ≤ ‖(z : ℂ)‖),
      d z = γ.collar i (w ⟨u z, hu z hz⟩, a * (2 * ‖(z : ℂ)‖ - 1)) := fun z hz => by
    by_cases h : ‖(z : ℂ)‖ ≤ 1 / 2
    · simp only [d, dif_pos h]
      rw [show 2 * ‖(z : ℂ)‖ - 1 = 0 by linarith, mul_zero]
      exact (hw ⟨u z, hu z hz⟩).symm
    · simp only [d, dif_neg h]
  have hdc : Continuous d := by
    have h₁ : IsClosed {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ ≤ 1 / 2} :=
      isClosed_le continuous_subtype_val.norm continuous_const
    have h₂ : IsClosed {z : closedBall (0 : ℂ) 1 | (1 : ℝ) / 2 ≤ ‖(z : ℂ)‖} :=
      isClosed_le continuous_const continuous_subtype_val.norm
    have hcov : ({z | ‖(z : ℂ)‖ ≤ 1 / 2} ∪ {z | (1 : ℝ) / 2 ≤ ‖(z : ℂ)‖} :
        Set (closedBall (0 : ℂ) 1)) = univ := eq_univ_of_forall fun z => le_total ‖(z : ℂ)‖ (1 / 2)
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ h₁ h₂
    · exact (hk.continuous.comp huc).continuousOn.congr fun z (hz : ‖(z : ℂ)‖ ≤ 1 / 2) =>
        dif_pos hz
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr ((γ.collar i).contMDiff.continuous.comp
        ((hwc.comp ((huc.comp continuous_subtype_val).subtype_mk fun z => hu z.1 z.2)).prodMk
          (continuous_const.mul ((continuous_const.mul
            (continuous_subtype_val.norm.comp continuous_subtype_val)).sub continuous_const))))
        fun z => (houter z.1 z.2).symm
  have hinner : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 → d z = k (u z) :=
    fun z hz => dif_pos hz
  have hcross : ∀ z z' : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 →
      (1 : ℝ) / 2 < ‖(z' : ℂ)‖ → d z ≠ d z' := by
    intro z z' hz hz' h
    rw [hinner z hz, houter z' hz'.le] at h
    have hb : ‖(u z : ℂ)‖ = 1 :=
      (hkb _).1 (h ▸ γ.collar_subset i (mem_range_self _))
    rw [← hw ⟨u z, hb⟩] at h
    have h0 := congrArg Prod.snd ((γ.collar_isEmbedding i).injective h)
    rcases mul_eq_zero.1 h0.symm with h1 | h1
    · rw [h1, abs_zero] at ha
      exact zero_ne_one ha
    · linarith
  have hdi : Injective d := by
    intro z z' h
    rcases le_or_gt ‖(z : ℂ)‖ (1 / 2) with hz | hz <;>
      rcases le_or_gt ‖(z' : ℂ)‖ (1 / 2) with hz' | hz'
    · rw [hinner z hz, hinner z' hz'] at h
      have h' := congrArg (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) (hk.injective h)
      rw [hu2 z hz, hu2 z' hz'] at h'
      exact Subtype.ext (smul_right_injective ℂ (two_ne_zero (α := ℝ)) h')
    · exact absurd h (hcross z z' hz hz')
    · exact absurd h.symm (hcross z' z hz' hz)
    · rw [houter z hz.le, houter z' hz'.le] at h
      obtain ⟨hw', ht⟩ := Prod.ext_iff.1 ((γ.collar_isEmbedding i).injective h)
      have ha0 : a ≠ 0 := fun h0 => by rw [h0, abs_zero] at ha; exact zero_ne_one ha
      have hn : ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ := by linarith [mul_left_cancel₀ ha0 ht]
      have hk' : k (u z) = k (u z') :=
        (hw ⟨u z, hu z hz.le⟩).symm.trans ((congrArg (γ.suture i) hw').trans (hw _))
      have h' := congrArg (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) (hk.injective hk')
      refine Subtype.ext (smul_right_injective ℂ (inv_ne_zero (hrpos z).ne') ?_)
      have hr : r z = r z' := congrArg (fun x => max x (1 / 2 : ℝ)) hn
      show (r z)⁻¹ • (z : ℂ) = (r z)⁻¹ • (z' : ℂ)
      conv_rhs => rw [hr]
      exact h'
  have hdR : d ⁻¹' γ.surfaceR = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    ext z
    have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    show d z ∈ γ.surfaceR ↔ ‖(z : ℂ)‖ = 1
    rcases le_or_gt ‖(z : ℂ)‖ (1 / 2) with hz | hz
    · refine iff_of_false (fun h => ?_) (by linarith)
      rw [hinner z hz] at h
      have hb : ‖(u z : ℂ)‖ = 1 := (hkb _).1 (hRb h)
      rw [← hw ⟨u z, hb⟩] at h
      exact absurd ((hcol _ 0).1 h) (by simp)
    · rw [houter z hz.le, hcol, abs_mul, ha, one_mul, abs_of_nonneg (by linarith)]
      constructor <;> intro h <;> linarith
  obtain ⟨f, hf, hfC⟩ := hI d (hdc.isClosedEmbedding hdi).isEmbedding hdR
  refine ⟨f, hf, ?_⟩
  rw [hfC, Subtype.image_preimage_coe, inter_eq_right.2 (by
    rintro _ ⟨z, hz, rfl⟩
    exact hdR.superset hz)]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 : ‖(z : ℂ)‖ = 1 := hz
    have hz2 : a * (2 * ‖(z : ℂ)‖ - 1) = a := by rw [hz1]; norm_num
    have hz3 : (1 : ℝ) / 2 ≤ ‖(z : ℂ)‖ := by linarith
    refine ⟨w ⟨u z, hu z hz3⟩, ?_⟩
    rw [houter z hz3, hz2]
  · rintro ⟨v, rfl⟩
    obtain ⟨z, hz, hzv⟩ := hki.superset (mem_range_self v)
    have hzu : u z = z := Subtype.ext (by
      show (r z)⁻¹ • (z : ℂ) = z
      rw [show r z = 1 from (max_eq_left (by rw [hz]; norm_num)).trans hz, inv_one, one_smul])
    refine ⟨z, hz, ?_⟩
    have hz2 : a * (2 * ‖(z : ℂ)‖ - 1) = a := by rw [show ‖(z : ℂ)‖ = 1 from hz]; norm_num
    rw [houter z (by linarith [show ‖(z : ℂ)‖ = 1 from hz]), hz2]
    refine congrArg (γ.collar i) (Prod.ext ?_ rfl)
    refine ((γ.collar_isEmbedding i).comp (isEmbedding_prodMkLeft 0)).injective ?_
    show γ.suture i _ = γ.suture i v
    rw [hw]
    exact (congrArg k hzu).trans hzv

variable {γ} {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Canon.Sutured.Piece N} {e : M → N}

/-- A part of the edge is a surface with boundary in the sutures. -/
theorem IsSideOfPiece.isTopologicalManifoldWithBoundary_part {R : Set M} {a : ℝ}
    (hs : γ.IsSideOfPiece P e R a) :
    Canon.IsTopologicalManifoldWithBoundary 2 {n : N | P.height n = 0 ∧ 0 ≤ a * P.sign n} ∧
      Canon.manifoldBoundary 2 {n : N | P.height n = 0 ∧ 0 ≤ a * P.sign n} =
        {n | a * P.sign n.1 = 0} := by
  refine Canon.isTopologicalManifoldWithBoundary_halfLevel P.isCompactSide.contMDiff
    (contMDiff_const.mul P.contMDiff_sign) P.isCompactSide.regular fun x h h' => ?_
  have ha0 : a ≠ 0 := fun h0 => by
    have := hs.abs_eq
    rw [h0, abs_zero] at this
    exact zero_ne_one this
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.sign y)) x :=
    ((P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign) x).mdifferentiableAt (by simp)
  have hc : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, a * P.sign y)) x
      (L.comp (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.sign y)) x)) :=
    HasMFDerivAt.comp x (g := L) L.hasFDerivAt.hasMFDerivAt hd.hasMFDerivAt
  rw [hc.mfderiv]
  exact Surjective.comp (g := L) (fun v => ⟨(v.1, a⁻¹ * v.2), by simp [L, ha0]⟩)
    (P.transverse x h (by rw [(mul_eq_zero.1 h').resolve_left ha0, abs_zero]; exact zero_le_one))

/-- A disc in a side with rim an edge of the annuli is the component of the side there, and that
component has no other edge. -/
theorem IsPieceModel.exists_component_of_disc (hm : γ.IsPieceModel P e) {R : Set M} {a : ℝ}
    (hs : γ.IsSideOfPiece P e R a) {f : closedBall (0 : ℂ) 1 → γ.surfaceR} (hf : IsEmbedding f)
    (hfR : ∀ z, (f z : M) ∈ R) {i : Fin γ.numAnnuli}
    (hrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∃ v, (f z : M) = γ.collar i (v, a)) :
    ∃ x : R, (∃ v, (x : M) = γ.collar i (v, a)) ∧
      Nonempty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) ∧
      ∀ j v, ∀ h : γ.collar j (v, a) ∈ R, ⟨_, h⟩ ∈ connectedComponent x → j = i := by
  have haa : a * a = 1 := by nlinarith [sq_abs a, hs.abs_eq]
  have hmemR : ∀ j v, γ.collar j (v, a) ∈ R := fun j v => (hs.mem_collar j (v, a)).2 haa.ge
  obtain ⟨φ, hφ⟩ := hm.exists_partHomeomorph hs
  let A : Set N := {n : N | P.height n = 0 ∧ 0 ≤ a * P.sign n}
  let g : closedBall (0 : ℂ) 1 → A := fun z => φ ⟨f z, hfR z⟩
  have hgc : Continuous g :=
    φ.continuous.comp ((continuous_subtype_val.comp hf.continuous).subtype_mk _)
  have hgi : Injective g := fun z z' h =>
    hf.injective (Subtype.ext (congrArg (fun y : R => (y : M)) (φ.injective h)))
  -- its image in the piece, as a map of the plane
  let ret : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_one₀ (lt_max_of_lt_left one_pos)]
    exact le_max_right _ _⟩
  have hretc : Continuous ret := (((continuous_const.max continuous_norm).inv₀ fun z =>
    (lt_max_of_lt_left one_pos).ne').smul continuous_id).subtype_mk _
  have hret : ∀ z : closedBall (0 : ℂ) 1, ret z = z := fun z => Subtype.ext (by
    show (max 1 ‖(z : ℂ)‖)⁻¹ • (z : ℂ) = z
    rw [max_eq_left (mem_closedBall_zero_iff.1 z.2), inv_one, one_smul])
  let F : ℂ → N := fun z => (g (ret z) : N)
  have hF : ∀ z : closedBall (0 : ℂ) 1, F z = g z := fun z => congrArg (fun w => (g w : N)) (hret z)
  have hFc : ContinuousOn F (closedBall 0 1) :=
    (continuous_subtype_val.comp (hgc.comp hretc)).continuousOn
  have hFi : InjOn F (closedBall 0 1) := fun z hz z' hz' h => by
    rw [hF ⟨z, hz⟩, hF ⟨z', hz'⟩] at h
    exact congrArg Subtype.val (hgi (Subtype.ext h))
  have hsut : ∀ j v, (φ ⟨γ.collar j (v, a), hmemR j v⟩ : N) ∈ P.sutures := fun j v => by
    refine mem_of_eq_of_mem (hφ j v (hmemR j v)) ?_
    exact ⟨hm.image_boundary.subset (mem_image_of_mem e (γ.collar_subset j (mem_range_self _))),
      (hm.sign_collar j (v, 0)).trans ((Profile.sign_saturate _).1.2 rfl)⟩
  have hFrim : MapsTo F (sphere 0 1) P.sutures := fun z hz => by
    obtain ⟨v, hv⟩ := hrim ⟨z, sphere_subset_closedBall hz⟩ (mem_sphere_zero_iff_norm.1 hz)
    rw [hF ⟨z, sphere_subset_closedBall hz⟩]
    show (φ ⟨f _, _⟩ : N) ∈ P.sutures
    rw [show (⟨(f ⟨z, sphere_subset_closedBall hz⟩ : M), hfR _⟩ : R) =
      ⟨_, hmemR i v⟩ from Subtype.ext hv]
    exact hsut i v
  obtain ⟨hAm, hAb⟩ := hs.isTopologicalManifoldWithBoundary_part
  have hin : ∀ z ∈ ball (0 : ℂ) 1, 0 < a * P.sign (F z) := fun z hz => by
    let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    have hL : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ ball 0 1 → L v ∈ closedBall (0 : ℂ) 1 :=
      fun v hv => by
        rw [mem_closedBall_zero_iff, L.norm_map]
        exact (mem_ball_zero_iff.1 hv).le
    let G : EuclideanSpace ℝ (Fin 2) → A := fun v => g (ret (L v))
    have hG : ContinuousOn G (ball 0 1) :=
      ((hgc.comp hretc).comp L.continuous).continuousOn
    have hGi : InjOn G (ball 0 1) := fun v hv v' hv' h => by
      have h' := hgi h
      rw [show ret (L v) = ⟨L v, hL v hv⟩ from hret ⟨L v, hL v hv⟩,
        show ret (L v') = ⟨L v', hL v' hv'⟩ from hret ⟨L v', hL v' hv'⟩] at h'
      exact L.injective (congrArg Subtype.val h')
    have hzb : L.symm z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff, L.symm.norm_map]
      exact mem_ball_zero_iff.1 hz
    have hmem := (Canon.isOpen_image_and_subset_manifoldInterior hAm isOpen_ball hG hGi).2
      (mem_image_of_mem G hzb)
    have hG' : (G (L.symm z) : N) = F z :=
      congrArg F (L.apply_symm_apply z)
    rw [← hG']
    refine lt_of_le_of_ne (G (L.symm z)).2.2 fun h0 => ?_
    have hb : G (L.symm z) ∈ Canon.manifoldBoundary 2 A := by
      rw [hAb]
      exact h0.symm
    exact hb hmem
  obtain ⟨W, hWo, hKW, hW⟩ := P.exists_nhds_part_subset_disc hs.abs_eq hFc hFi
    (fun z hz => by rw [hF ⟨z, hz⟩]; exact (g _).2.1) hFrim hin
  -- so it is a component
  let z₁ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  refine ⟨⟨f z₁, hfR z₁⟩, hrim z₁ (by simp [z₁]), ?_⟩
  let D : Set R := range fun z => (⟨f z, hfR z⟩ : R)
  have hD : connectedComponent (⟨f z₁, hfR z₁⟩ : R) = D := by
    have hxD : (⟨f z₁, hfR z₁⟩ : R) ∈ D := mem_range_self z₁
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    have hfc : Continuous fun z => (⟨f z, hfR z⟩ : R) :=
      (continuous_subtype_val.comp hf.continuous).subtype_mk _
    refine subset_antisymm (IsClopen.connectedComponent_subset
      ⟨(isCompact_range hfc).isClosed, ?_⟩ hxD)
      ((isPreconnected_range hfc).subset_connectedComponent hxD)
    have hDW : D = φ ⁻¹' (Subtype.val ⁻¹' W) := by
      ext y
      refine ⟨fun ⟨z, hz⟩ => hz ▸ hKW ⟨z, z.2, hF z⟩, fun hy => ?_⟩
      obtain ⟨z, hz, hzy⟩ := hW _ hy (φ y).2.1 (φ y).2.2
      exact ⟨⟨z, hz⟩, φ.injective (Subtype.ext (((hF ⟨z, hz⟩).symm.trans hzy)))⟩
    rw [hDW]
    exact (hWo.preimage continuous_subtype_val).preimage φ.continuous
  refine ⟨?_, fun j v h hj => ?_⟩
  · rw [hD]
    have hfc : Continuous fun z => (⟨f z, hfR z⟩ : R) :=
      (continuous_subtype_val.comp hf.continuous).subtype_mk _
    exact ⟨(hfc.isClosedEmbedding fun z z' h => hf.injective (Subtype.ext
      (congrArg (fun y : R => (y : M)) h))).isEmbedding.toHomeomorph.symm⟩
  · obtain ⟨z, hz⟩ := hD.subset hj
    have hz1 : ‖(z : ℂ)‖ = 1 := by
      by_contra hne
      have hpos := hin z (mem_ball_zero_iff.2
        (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) hne))
      rw [hF z, show g z = φ ⟨_, hmemR j v⟩ from congrArg φ hz, (hsut j v).2, mul_zero] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨v', hv'⟩ := hrim z hz1
    by_contra hne
    exact (γ.collar_disjoint hne).ne_of_mem (mem_range_self (v, a)) (mem_range_self (v', a))
      ((congrArg Subtype.val hz).symm.trans hv')


/-- **A disc on a suture.**  With incompressible `R(γ)`, a disc that meets the boundary in a suture
makes the component of each side at that annulus a disc with no other edge. -/
theorem IsPieceModel.sideComponent_of_suture_disc (hm : γ.IsPieceModel P e)
    (hI : Manifold3.IsLoopIncompressible γ.surfaceR) {R : Set M} {a : ℝ}
    (hs : γ.IsSideOfPiece P e R a) (hRc : IsClosed (γ.surfaceR \ R))
    {k : closedBall (0 : ℂ) 1 → M} (hk : IsEmbedding k)
    (hkb : ∀ z, k z ∈ (𝓡∂ 3).boundary M ↔ ‖(z : ℂ)‖ = 1) {i : Fin γ.numAnnuli}
    (hki : k '' {z | ‖(z : ℂ)‖ = 1} = range (γ.suture i)) :
    ∃ x : R, (∃ v, (x : M) = γ.collar i (v, a)) ∧
      Nonempty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) ∧
      ∀ j v, ∀ h : γ.collar j (v, a) ∈ R, ⟨_, h⟩ ∈ connectedComponent x → j = i := by
  have haa : a * a = 1 := by nlinarith [sq_abs a, hs.abs_eq]
  have hmemR : ∀ j v, γ.collar j (v, a) ∈ R := fun j v => (hs.mem_collar j (v, a)).2 haa.ge
  obtain ⟨f, hf, hfC⟩ := γ.exists_disc_in_side hI hs.abs_eq hk hkb hki
  -- the disc lies in the side
  have hrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∃ v, (f z : M) = γ.collar i (v, a) :=
    fun z hz => (hfC.subset ⟨f z, ⟨z, hz, rfl⟩, rfl⟩).imp fun _ h => h.symm
  have hfR : ∀ z, (f z : M) ∈ R := by
    have hpre : IsPreconnected (range fun z => (f z : M)) :=
      haveI : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      isPreconnected_range (continuous_subtype_val.comp hf.continuous)
    intro z
    by_contra hz
    let z₁ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
    obtain ⟨v, hv⟩ := hrim z₁ (by simp [z₁])
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hpre R (γ.surfaceR \ R) hs.isClosed hRc
      (by
        rintro _ ⟨z', rfl⟩
        by_cases h : (f z' : M) ∈ R
        · exact Or.inl h
        · exact Or.inr ⟨(f z').2, h⟩)
      ⟨f z₁, mem_range_self z₁, hv ▸ hmemR i v⟩ ⟨f z, mem_range_self z, (f z).2, hz⟩
    exact hy'.2 hy
  exact hm.exists_component_of_disc hs hf hfR hrim

end Sutured.SuturedManifold
