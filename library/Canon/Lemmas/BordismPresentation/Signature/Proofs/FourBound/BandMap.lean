/-
The maps of the levels and of the handles into a band of saddles.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.BandTime
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleGerm
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The levels and the handles in a band

A time of a band maps the product of the line and the first slice, off the upper half lines over
the cores, along the orbits, and each handle into the moved box, so that these agree where the two
meet.

## Main definitions and results

* `BordismPresentation.Signature.bandLevel`, `bandHandle`.
* `BordismPresentation.Signature.IsFlowBand.bandHandle_eq`: they agree.
* `BordismPresentation.Signature.IsFlowBand.preservesAt_exitMap`: the exit map is positive.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Module
open Canon
open Canon.RokhlinTrace
open Canon.FlowHandle (boxFlow boxOrbits boxExtend)
open Canon.BorromeanTubes (squeeze)

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace BordismPresentation.Signature

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {o : Manifold.Orientation (𝓡 4) X}
  {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} {A K A' K' : Set X}
  {Y Y' : BordismB.ClosedOrientedManifold 3} {κ : Y.carrier → X} {κ' : Y'.carrier → X}
  {J : Type} {c : J → ℂ × ℂ → X} [Nonempty Y.carrier] [Nonempty Y'.carrier]
  {C M : ℝ} {S : ℝ × Y.carrier → ℝ} {D : J → ℂ × ℂ → ℝ}

open IsFlowBand (cores)

/-- The levels sent along the orbits by a time. -/
def bandLevel (φ : ℝ → X → X) (κ : Y.carrier → X) (S : ℝ × Y.carrier → ℝ)
    (p : ℝ × Y.carrier) : X :=
  orbitPoint φ κ (S p, p.2)

/-- The point of a handle with its second plane squeezed by the radius of its tube point. -/
def squeezedPoint (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1, (√(1 + ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2))⁻¹ • p.2)

/-- The squeezed point is smooth. -/
theorem contDiff_squeezedPoint : ContDiff ℝ ∞ squeezedPoint :=
  contDiff_fst.prodMk ((((contDiff_const.add (((contDiff_fst (𝕜 := ℝ)).norm_sq ℝ).mul
    (contDiff_snd.norm_sq ℝ))).sqrt fun p => by positivity).inv fun p =>
      (Real.sqrt_pos.2 (by positivity)).ne').smul contDiff_snd)

/-- The squeezed point lies among the points brought into the box. -/
theorem squeezedPoint_mem (p : ℂ × ℂ) : squeezedPoint p ∈ boxOrbits := by
  have h : 0 ≤ ‖p.1‖ * ‖p.2‖ := by positivity
  show ‖p.1‖ * ‖(√(1 + ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2))⁻¹ • p.2‖ < 1
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
    mul_comm ‖p.1‖ (√_)⁻¹, mul_assoc, inv_mul_lt_iff₀ (Real.sqrt_pos.2 (by positivity)), mul_one,
    Real.lt_sqrt h, mul_pow]
  linarith

/-- A point of a handle in a moved box. -/
def bandHandle (φ : ℝ → X → X) (c : ℂ × ℂ → X) (D : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : X :=
  boxExtend φ c (boxFlow (D p) (squeezedPoint p))

/-- Off the cocore the squeezed point is the side point moved by the flow of the box. -/
theorem boxFlow_sidePoint_handleTube {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    boxFlow (-Real.log ‖p.1‖) (sidePoint (handleTube p).1) = squeezedPoint p := by
  have hn : 0 < ‖p.1‖ := norm_pos_iff.2 hp
  simp only [Canon.FlowHandle.boxFlow_apply, sidePoint, squeezedPoint, neg_neg,
    Real.exp_log hn, Real.exp_neg, squeeze_one, squeezeScale, handleTube, norm_mul,
    Complex.norm_real, norm_norm, mul_pow, Complex.real_smul]
  refine Prod.ext (norm_mul_circleDir p.1) ?_
  show ((‖p.1‖⁻¹ : ℝ) : ℂ) * _ = _
  rw [← mul_assoc, ← mul_assoc, mul_comm ((‖p.1‖⁻¹ : ℝ) : ℂ), mul_assoc _ _ (‖p.1‖ : ℂ),
    ← Complex.ofReal_mul, inv_mul_cancel₀ hn.ne', Complex.ofReal_one, mul_one]

namespace IsFlowBand

variable (hA : IsFlowEnd φ V o A K κ) (hA' : IsFlowEnd φ V o A' K' κ')
  (h : IsFlowBand φ A A' κ κ' c) (hS : IsBandTime φ κ κ' c C M S D)

include hA h hS

/-- The levels are sent by a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_bandLevel [Finite J] {p : ℝ × Y.carrier}
    (hp : p ∈ bandDomain φ κ c) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (bandLevel φ κ S) p := by
  have hU := (h.isOpen_bandDomain hA).mem_nhds hp
  have hSp : ∀ q ∈ bandDomain φ κ c, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ S q :=
    fun q hq => hS.contMDiffOn.contMDiffAt ((h.isOpen_bandDomain hA).mem_nhds hq)
  have hshear : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × Y.carrier => (S q, q.2)) p := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hU] with q hq
      exact (hSp q hq).prodMk contMDiffAt_snd
    · obtain ⟨d, hd, hder⟩ := hS.deriv_pos p hp
      obtain ⟨T, y⟩ := p
      let B : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) S (T, y)
      have hfst : ∀ a : ℝ, B (a, 0) = a • d := fun a => by
        have hin : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun T : ℝ => (T, y)) T
            ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
          (hasMFDerivAt_id T).prodMk (hasMFDerivAt_const y T)
        have h1 := ((hSp _ hp).mdifferentiableAt (by simp)).hasMFDerivAt.comp T hin
        have h2 := DFunLike.congr_fun
          (h1.mfderiv.symm.trans hder.hasFDerivAt.hasMFDerivAt.mfderiv) a
        exact h2
      let L : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
        B.prod (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
      have hL : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
          (fun q : ℝ × Y.carrier => (S q, q.2)) (T, y) = L :=
        (((hSp _ hp).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
          (hasMFDerivAt_snd (T, y))).mfderiv
      rw [hL]
      have hinj : Injective L := by
        refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
        obtain ⟨a, w⟩ := v
        obtain ⟨h1, rfl⟩ : B (a, w) = 0 ∧ w = 0 := Prod.ext_iff.1 hv
        rw [hfst, smul_eq_mul, mul_eq_zero] at h1
        rw [h1.resolve_right hd.ne']
        rfl
      exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩
  exact hshear.comp (𝓡 4) X (hA.isLocalDiffeomorph_orbitPoint _)

/-- The levels are sent preserving orientation, the line first. -/
theorem preservesAt_bandLevel [Finite J] {p : ℝ × Y.carrier} (hp : p ∈ bandDomain φ κ c) :
    (Manifold.lineOrientation.prod Y.orientation).PreservesAt o (bandLevel φ κ S) p := by
  obtain ⟨T, y⟩ := p
  have hlow : (-M - 1 : ℝ) < 0 := by linarith [hS.two_le]
  have hconv : Convex ℝ {T : ℝ | (T, y) ∈ bandDomain φ κ c} := by
    by_cases hy : y ∈ cores φ κ c
    · have e : {T : ℝ | (T, y) ∈ bandDomain φ κ c} = Iio 0 := Set.ext fun T =>
        ⟨fun hT : T < 0 ∨ y ∉ cores φ κ c => hT.resolve_right (not_not.2 hy), fun hT => .inl hT⟩
      exact e ▸ convex_Iio 0
    · have e : {T : ℝ | (T, y) ∈ bandDomain φ κ c} = univ :=
        eq_univ_of_forall fun T => .inr hy
      exact e ▸ convex_univ
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) (U := (fun T : ℝ => (T, y)) '' {T : ℝ | (T, y) ∈ bandDomain φ κ c})
    (hconv.isPreconnected.image _ (by fun_prop))
    (fun q ⟨T', hT', e⟩ => e ▸ h.isLocalDiffeomorphAt_bandLevel hA hS hT')
    (mem_image_of_mem _ (show (-M - 1, y) ∈ bandDomain φ κ c from .inl hlow)) ?_
    (mem_image_of_mem _ hp)
  refine (preserves_orbits hA.isFlow hA.slice _).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
    (show ((-M - 1, y) : ℝ × Y.carrier).1 < -M by simp)] with q (hq : q.1 < -M)
  show _ = φ (S q) (κ q.2)
  rw [show S q = q.1 from hS.low q.1 q.2 hq.le]

/-- Off the cocores the handles are sent as the levels they are glued to. -/
theorem bandHandle_eq (j : J) {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    bandHandle φ (c j) (D j) p =
      bandLevel φ κ S ((handleTube p).2, (sideCoord φ κ (c j) (handleTube p).1).2) := by
  have hc := h.isFlowBox j
  have hφ := hA.isFlow
  rw [bandHandle, bandLevel, orbitPoint, hS.handle_eq j p hp,
    ← boxFlow_sidePoint_handleTube hp, ← Canon.FlowHandle.boxFlow_add,
    ← hc.flow_boxExtend hφ (sidePoint_mem_orbits _),
    hc.boxExtend_of_mem hφ (sidePoint_mem_orbits _) (sidePoint_mem _), ← h.flow_foot j,
    ← hφ.map_add]
  congr 1
  ring

/-- A handle is sent by a local diffeomorphism. -/
theorem isLocalDiffeomorph_bandHandle [Finite J] (j : J) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (bandHandle φ (c j) (D j)) := by
  intro p
  by_cases hp : p.1 ≠ 0
  · have hmem : ((handleTube p).2, (sideCoord φ κ (c j) (handleTube p).1).2) ∈
        bandDomain φ κ c := (handleTube_mem hp).elim
      (fun h0 => .inr fun hm => h0 ((h.foot_mem_cores_iff hA).1 hm)) .inl
    refine ((isLocalDiffeomorphAt_tubeHeight (h.isLocalDiffeomorph_foot hA j) hp).comp (𝓡 4) X
      (h.isLocalDiffeomorphAt_bandLevel hA hS hmem)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hp] with w hw
    exact h.bandHandle_eq hA hS j hw
  replace hp : p.1 = 0 := not_not.1 hp
  obtain ⟨a₀, b₀⟩ := p
  obtain rfl : a₀ = 0 := hp
  set F : ℂ × ℂ → ℂ × ℂ := fun p => boxFlow (D j p) (squeezedPoint p)
  have hF : ContDiff ℝ ∞ F := by
    show ContDiff ℝ ∞ fun p => (Real.exp (-D j p) • (squeezedPoint p).1,
      Real.exp (D j p) • (squeezedPoint p).2)
    exact ((hS.contDiff j).neg.exp.smul contDiff_squeezedPoint.fst).prodMk
      ((hS.contDiff j).exp.smul contDiff_squeezedPoint.snd)
  refine IsLocalDiffeomorphAt.comp (𝓡 4) X (g := boxExtend φ (c j)) (f := F) ?_
    ((h.isFlowBox j).isLocalDiffeomorphAt_boxExtend hA.isFlow
      (Canon.FlowHandle.boxFlow_mem_boxOrbits (squeezedPoint_mem _) _))
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hF.contMDiff q) ?_
  rw [mfderiv_eq_fderiv]
  set D' := fderiv ℝ (D j) (0, b₀)
  have hD : HasFDerivAt (D j) D' (0, b₀) :=
    ((hS.contDiff j).differentiable (by simp) _).hasFDerivAt
  -- on the cocore the squeeze has the identity as its differential
  have hu : HasFDerivAt (fun p : ℂ × ℂ => ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) (0 : ℂ × ℂ →L[ℝ] ℝ) (0, b₀) := by
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => ‖p.1‖ ^ 2) (0 : ℂ × ℂ →L[ℝ] ℝ) (0, b₀) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℂ), b₀))).norm_sq.congr_fderiv (by ext <;> simp)
    have h2 : DifferentiableAt ℝ (fun p : ℂ × ℂ => ‖p.2‖ ^ 2) ((0 : ℂ), b₀) :=
      differentiableAt_snd.norm_sq ℝ
    refine (h1.mul h2.hasFDerivAt).congr_fderiv ?_
    simp
  have hk : HasFDerivAt (fun p : ℂ × ℂ => (√(1 + ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2))⁻¹)
      (0 : ℂ × ℂ →L[ℝ] ℝ) (0, b₀) :=
    ((hasDerivAt_inv (x := √(1 + ‖((0 : ℂ), b₀).1‖ ^ 2 * ‖((0 : ℂ), b₀).2‖ ^ 2))
      (by simp)).comp_hasFDerivAt ((0 : ℂ), b₀) ((hu.const_add 1).sqrt (by simp))).congr_fderiv
        (by simp)
  have hK : HasFDerivAt squeezedPoint (ContinuousLinearMap.id ℝ (ℂ × ℂ)) (0, b₀) := by
    refine (hasFDerivAt_fst.prodMk (hk.smul hasFDerivAt_snd)).congr_fderiv ?_
    ext <;> simp
  have hd : HasFDerivAt F
      ((Real.exp (-D j (0, b₀)) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        (Real.exp (D j (0, b₀)) • ContinuousLinearMap.snd ℝ ℂ ℂ +
          (Real.exp (D j (0, b₀)) • D').smulRight b₀)) (0, b₀) := by
    refine HasFDerivAt.congr_fderiv (HasFDerivAt.prodMk (hD.neg.exp.smul hK.fst)
      (hD.exp.smul hK.snd)) ?_
    ext <;> simp
  rw [hd.fderiv]
  set L := (Real.exp (-D j (0, b₀)) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    (Real.exp (D j (0, b₀)) • ContinuousLinearMap.snd ℝ ℂ ℂ +
      (Real.exp (D j (0, b₀)) • D').smulRight b₀)
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    obtain ⟨a, b⟩ := v
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    have ha : a = 0 := by simpa [L, Real.exp_ne_zero] using h1
    subst ha
    have hb : b = -(D' (0, b) • b₀) := by
      have : Real.exp (D j (0, b₀)) • (b + D' (0, b) • b₀) = 0 := by
        rw [smul_add, smul_smul]
        simpa [L] using h2
      exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 this).resolve_left (Real.exp_ne_zero _))
    rcases eq_or_ne b₀ 0 with rfl | h0
    · rw [smul_zero, neg_zero] at hb
      rw [hb]
      rfl
    · obtain ⟨d, hder, hpos⟩ := hS.cocore_deriv j (circleDir b₀) ‖b₀‖ (norm_pos_iff.2 h0)
      have hray : HasDerivAt (fun r : ℝ => ((0 : ℂ), r • (circleDir b₀ : ℂ)))
          (0, (circleDir b₀ : ℂ)) ‖b₀‖ := by
        refine (hasDerivAt_const _ _).prodMk ?_
        simpa using (hasDerivAt_id ‖b₀‖).smul_const (circleDir b₀ : ℂ)
      have hat : ((0 : ℂ), ‖b₀‖ • (circleDir b₀ : ℂ)) = (0, b₀) := by
        rw [Complex.real_smul, norm_mul_circleDir]
      have hd' : D' (0, (circleDir b₀ : ℂ)) = d :=
        HasDerivAt.unique ((hat ▸ hD).comp_hasDerivAt _ hray) hder
      set l := -D' (0, b) with hl
      have hbl : b = l • b₀ := by rw [hl, neg_smul]; exact hb
      have e : D' (0, b) = l * ‖b₀‖ * d := by
        have : ((0 : ℂ), b) = (l * ‖b₀‖) • ((0 : ℂ), (circleDir b₀ : ℂ)) := by
          rw [Prod.smul_mk, smul_zero, mul_smul, hbl, Complex.real_smul (x := ‖b₀‖),
            norm_mul_circleDir]
        rw [this, map_smul, smul_eq_mul, hd']
      have hl0 : l * (1 + ‖b₀‖ * d) = 0 := by linear_combination hl - e
      rw [hbl, (mul_eq_zero.1 hl0).resolve_right hpos.ne', zero_smul]
      rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩

include hA' in
/-- Far up the levels are sent to the orbits of the second slice, moved by a constant. -/
theorem bandLevel_high {T : ℝ} {y : Y.carrier} (hy : y ∉ cores φ κ c) (hT : M ≤ T) :
    bandLevel φ κ S (T, y) = orbitPoint φ κ' (T + C, exitMap φ κ κ' y) := by
  rw [bandLevel, orbitPoint, orbitPoint, hS.high T y hy hT,
    show T + (exitTime φ κ κ' y + C) = T + C + exitTime φ κ κ' y by ring, hA.isFlow.map_add,
    h.flow_exit hA hA' hy]

include hA' in
/-- The exit map preserves orientation. -/
theorem preservesAt_exitMap [Finite J] {y : Y.carrier} (hy : y ∉ cores φ κ c) :
    Y.orientation.PreservesAt Y'.orientation (exitMap φ κ κ') y := by
  set P : ℝ × Y.carrier → ℝ × Y'.carrier := Prod.map (fun T => T + C) (exitMap φ κ κ')
  have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) (exitMap φ κ κ') y :=
    ((contMDiffAt_snd.comp y (h.contMDiffAt_exit hA hA' hy))).mdifferentiableAt (by simp)
  have htd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun T : ℝ => T + C) (M + 1) :=
    (differentiableAt_id.add_const C).mdifferentiableAt
  have hPd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) P (M + 1, y) :=
    htd.prodMap hψd
  have hlev : (Manifold.lineOrientation.prod Y.orientation).PreservesAt o
      (orbitPoint φ κ' ∘ P) (M + 1, y) := by
    refine (h.preservesAt_bandLevel hA hS (p := (M + 1, y)) (.inr hy)).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_lt continuous_const continuous_fst).inter
      ((h.isClosed_cores hA).isOpen_compl.preimage continuous_snd)).mem_nhds
        (show (M + 1, y) ∈ {q : ℝ × Y.carrier | M < q.1} ∩ Prod.snd ⁻¹' (cores φ κ c)ᶜ from
          ⟨lt_add_one M, hy⟩)] with q hq
    exact h.bandLevel_high hA hA' hS hq.2 hq.1.le
  have hPp : (Manifold.lineOrientation.prod Y.orientation).PreservesAt
      (Manifold.lineOrientation.prod Y'.orientation) P (M + 1, y) :=
    Manifold.Orientation.PreservesAt.of_comp_left (g := orbitPoint φ κ')
      (preserves_orbits hA'.isFlow hA'.slice _) hlev
      ((hA'.isLocalDiffeomorph_orbitPoint _).mdifferentiableAt (by simp)) hPd
  have hbij : Bijective (mfderiv (𝓡 3) (𝓡 3) (exitMap φ κ κ') y) := by
    obtain ⟨Φ, hΦ, -⟩ := id hPp
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (exitMap φ κ κ') y
    have hinj : Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
      have h0 : Φ ((0 : ℝ), w) = 0 := by
        refine (hΦ _).trans ?_
        rw [mfderiv_prodMap htd hψd]
        exact Prod.ext (map_zero (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun T : ℝ => T + C) (M + 1))) hw
      exact congrArg Prod.snd (LinearEquiv.map_eq_zero_iff Φ |>.1 h0)
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩
  refine (Manifold.Orientation.preservesAt_or_neg Y.orientation Y'.orientation hbij).resolve_right
    fun hneg => ?_
  have h' := Manifold.Orientation.PreservesAt.prodMap (p := (M + 1, y))
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
      ((hasDerivAt_id (M + 1)).add_const C) one_pos _ :
        Manifold.lineOrientation.PreservesAt Manifold.lineOrientation (fun T : ℝ => T + C) (M + 1))
    hneg htd hψd
  rw [Manifold.Orientation.prod_neg] at h'
  exact hPp.not_neg h'

end IsFlowBand

end BordismPresentation.Signature

end
