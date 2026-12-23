import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.EquivalenceDiffeo
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleSystem
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.TurnedBy
import Canon.CobordismLow.Framed.Examples
import Canon.Lemmas.CobordismLow.AmbientDiffeo

/-!
# Reframings by maps into the circle

A smooth map into the unit circle with compact support turns the framing of a framed 2-bordism
between closed framed curves. Homotopic maps give equivalent reframings, equivalent reframings
differ up to homotopy of coframings by a diffeomorphism with compact support, and every framed
2-bordism with the same oriented surface is equivalent to a reframing.

## Main definitions

* `CobordismLow.IsCircleMap`: smooth maps into the circle, one outside a compact set.
* `CobordismLow.FramedTwoBordism.reframe`: the reframing of a framed 2-bordism by a map.

## Main results

* `CobordismLow.FramedTwoBordism.isEquivalent_reframe_of_homotopy`
* `CobordismLow.FramedTwoBordism.exists_diffeomorph_of_isEquivalent_reframe`
* `CobordismLow.FramedTwoBordism.exists_isEquivalent_reframe`
* `CobordismLow.FramedTwoBordism.eq_reframe_of_isTurnedBy`: the map is determined by the
  reframing.
* `CobordismLow.FramedSurface.isPositiveFor_coframe_iff`
-/

open Set Function Filter Bundle
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace CobordismLow

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A smooth map into the unit circle which is one outside a compact set. -/
structure IsCircleMap (h : F → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ h
  norm_eq_one : ∀ p, ‖h p‖ = 1
  exists_isCompact : ∃ K, IsCompact K ∧ ∀ p ∉ K, h p = 1

namespace IsCircleMap

variable {h h' : F → ℂ}

/-- A map into the circle does not vanish. -/
theorem ne_zero (hh : IsCircleMap h) (p : F) : h p ≠ 0 := fun e ↦ by
  simpa [e] using hh.norm_eq_one p

/-- The constant map one is a map into the circle. -/
protected theorem one : IsCircleMap (1 : F → ℂ) :=
  ⟨contMDiff_const, fun _ ↦ norm_one, ∅, isCompact_empty, fun _ _ ↦ rfl⟩

/-- The product of two maps into the circle is one. -/
protected theorem mul (hh : IsCircleMap h) (hh' : IsCircleMap h') : IsCircleMap (h * h') := by
  obtain ⟨K, hK, e⟩ := hh.exists_isCompact
  obtain ⟨K', hK', e'⟩ := hh'.exists_isCompact
  exact ⟨(contDiff_fst.mul contDiff_snd).contMDiff.comp (hh.contMDiff.prodMk_space
    hh'.contMDiff), fun p ↦ by simp [hh.norm_eq_one, hh'.norm_eq_one],
    K ∪ K', hK.union hK', fun p hp ↦ by
      simp [e p fun h ↦ hp (.inl h), e' p fun h ↦ hp (.inr h)]⟩

/-- The inverse of a map into the circle is one. -/
protected theorem inv (hh : IsCircleMap h) : IsCircleMap h⁻¹ := by
  obtain ⟨K, hK, e⟩ := hh.exists_isCompact
  have he : h⁻¹ = Complex.conjCLE ∘ h := funext fun p ↦
    Complex.inv_eq_conj (hh.norm_eq_one p)
  exact ⟨he ▸ Complex.conjCLE.contDiff.contMDiff.comp hh.contMDiff,
    fun p ↦ by simp [hh.norm_eq_one], K, hK, fun p hp ↦ by simp [e p hp]⟩

/-- The natural powers of a map into the circle are such maps. -/
protected theorem pow (hh : IsCircleMap h) : ∀ n : ℕ, IsCircleMap (h ^ n)
  | 0 => by simpa using IsCircleMap.one
  | n + 1 => pow_succ h n ▸ (hh.pow n).mul hh

/-- The integral powers of a map into the circle are such maps. -/
protected theorem zpow (hh : IsCircleMap h) : ∀ m : ℤ, IsCircleMap (h ^ m)
  | .ofNat n => by simpa using hh.pow n
  | .negSucc n => by simpa using (hh.pow (n + 1)).inv

variable [IsManifold (𝓡 2) ∞ F] {Θ : TangentBundle (𝓡 2) F → ℂ}

/-- A coframing multiplied by a map into the circle is a reframing of it. -/
theorem isReframingOf (hh : IsCircleMap h) (hΘ : IsCoframing Θ) :
    IsReframingOf (fun w ↦ h w.proj * Θ w) Θ where
  isCoframing :=
    { continuous := (hh.contMDiff.continuous.comp
        (FiberBundle.continuous_proj _ _)).mul hΘ.continuous
      map_add := fun p v w ↦ by simp [hΘ.map_add p v w, mul_add]
      map_smul := fun p c v ↦ by simp [hΘ.map_smul p c v, mul_left_comm]
      eq_zero := fun p v hv ↦ hΘ.eq_zero p v ((mul_eq_zero.1 hv).resolve_left (hh.ne_zero p)) }
  exists_isCompact :=
    let ⟨K, hK, e⟩ := hh.exists_isCompact
    ⟨K, hK, fun w hw ↦ by simp [e w.proj hw]⟩
  isPositiveFor p v w hvw := by
    have e : conj (h p * Θ ⟨p, v⟩) * (h p * Θ ⟨p, w⟩) =
        conj (Θ ⟨p, v⟩) * Θ ⟨p, w⟩ * (conj (h p) * h p) := by
      rw [map_mul]
      ring
    change 0 < (conj (h p * Θ ⟨p, v⟩) * (h p * Θ ⟨p, w⟩)).im
    rw [e, Complex.conj_mul', hh.norm_eq_one]
    simpa [IsPositiveFor] using hvw

end IsCircleMap

/-- The array that multiplies the coordinates in a framing by a number of norm one. -/
def rotationArray (z : ℂ) : Fin 2 → Fin 2 → ℝ := ![![z.re, -z.im], ![z.im, z.re]]

/-- Multiplication by one changes nothing. -/
theorem rotationArray_one : rotationArray 1 = one2 := by
  simp [rotationArray, one2]

/-- The determinant is the square of the norm. -/
theorem det2_rotationArray {z : ℂ} (hz : ‖z‖ = 1) : det2 (rotationArray z) = 1 := by
  have h := Complex.normSq_eq_norm_sq z
  rw [hz, one_pow, Complex.normSq_apply] at h
  simp only [det2, rotationArray, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- The coordinates in the recombined frame are those in the old one times the number. -/
theorem frameCoord_rotationArray {z : ℂ} (hz : ‖z‖ = 1) {v : Fin 2 → SurfaceSpace}
    (hv : LinearIndependent ℝ v) (a b : ℝ) :
    frameCoord (recombine (rotationArray z) v) (a • v 0 + b • v 1) = z * ⟨a, b⟩ := by
  have hd : z.re * z.re + z.im * z.im = 1 := by
    have h := det2_rotationArray hz
    simp only [det2, rotationArray, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith
  have e : a • v 0 + b • v 1 = (z.re * a - z.im * b) • recombine (rotationArray z) v 0 +
      (z.im * a + z.re * b) • recombine (rotationArray z) v 1 := by
    simp only [recombine, Fin.sum_univ_two, rotationArray, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    match_scalars
    · linear_combination -a * hd
    · linear_combination -b * hd
  rw [e, frameCoord_combination (linearIndependent_recombine hv
    (by rw [det2_rotationArray hz]; exact one_ne_zero))]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Twice the part of an array that commutes with rotations, as a number. -/
def rotationPart (A : Fin 2 → Fin 2 → ℝ) : ℂ := ⟨A 0 0 + A 1 1, A 1 0 - A 0 1⟩

/-- The unit number closest to an array of positive determinant: every array between it and the
array is invertible. -/
def arrayDirection (A : Fin 2 → Fin 2 → ℝ) : ℂ := ‖rotationPart A‖⁻¹ • rotationPart A

/-- For positive determinant the part that commutes with rotations does not vanish. -/
theorem rotationPart_ne_zero {A : Fin 2 → Fin 2 → ℝ} (hA : 0 < det2 A) : rotationPart A ≠ 0 := by
  intro h
  have h1 : A 0 0 + A 1 1 = 0 := congrArg Complex.re h
  have h2 : A 1 0 - A 0 1 = 0 := congrArg Complex.im h
  simp only [det2] at hA
  rw [show A 1 1 = -A 0 0 by linarith, show A 1 0 = A 0 1 by linarith] at hA
  nlinarith [mul_self_nonneg (A 0 0), mul_self_nonneg (A 0 1)]

/-- The direction of an array of positive determinant has norm one. -/
theorem norm_arrayDirection {A : Fin 2 → Fin 2 → ℝ} (hA : 0 < det2 A) :
    ‖arrayDirection A‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (rotationPart_ne_zero hA)

/-- The direction of the identity is one. -/
theorem arrayDirection_one2 : arrayDirection one2 = 1 := by
  have h : rotationPart one2 = 2 := by
    apply Complex.ext <;> norm_num [rotationPart, one2]
  norm_num [arrayDirection, h]

/-- The segment from an array of positive determinant to the rotation by its direction consists
of arrays of positive determinant. -/
theorem det2_segment_pos {A : Fin 2 → Fin 2 → ℝ} (hA : 0 < det2 A) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < det2 ((1 - r) • A + r • rotationArray (arrayDirection A)) := by
  set c := ‖rotationPart A‖⁻¹
  have hc : 0 < c := inv_pos.2 (norm_pos_iff.2 (rotationPart_ne_zero hA))
  have hre : (arrayDirection A).re = c * (A 0 0 + A 1 1) := by
    simp [arrayDirection, rotationPart, c]
  have him : (arrayDirection A).im = c * (A 1 0 - A 0 1) := by
    simp [arrayDirection, rotationPart, c]
  have hone := det2_rotationArray (norm_arrayDirection hA)
  simp only [det2, rotationArray, Matrix.cons_val_zero, Matrix.cons_val_one, hre, him] at hone
  simp only [det2] at hA
  simp only [det2, rotationArray, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, hre, him]
  obtain ⟨hr0, hr1⟩ := hr
  have hmix : 0 ≤ (1 - r) * r * c * ((A 0 0 + A 1 1) ^ 2 + (A 1 0 - A 0 1) ^ 2) := by
    have : (0 : ℝ) ≤ 1 - r := by linarith
    positivity
  rcases eq_or_lt_of_le hr0 with h0 | h0
  · subst h0
    linear_combination hA
  · nlinarith [mul_pos h0 h0, mul_nonneg (sq_nonneg (1 - r)) hA.le]

namespace FramedSurface

variable (S : FramedSurface) {h : S.orientation.Space → ℂ}

/-- A function on the space of a framed surface, continued by one off the surface. -/
def extendOne (h : S.orientation.Space → ℂ) : SurfaceSpace → ℂ :=
  Function.extend S.orientation.incl h 1

/-- The continued function at a point of the surface. -/
theorem extendOne_incl (h : S.orientation.Space → ℂ) (p : S.orientation.Space) :
    S.extendOne h (S.orientation.incl p) = h p :=
  S.orientation.incl_injective.extend_apply _ _ p

/-- A function that is one where the height and time are outside a set is continued by one. -/
theorem extendOne_eq_one (h : S.orientation.Space → ℂ) {q : SurfaceSpace}
    (hq : ∀ p, S.orientation.incl p = q → h p = 1) : S.extendOne h q = 1 := by
  by_cases he : ∃ p, S.orientation.incl p = q
  · obtain ⟨p, rfl⟩ := he
    rw [extendOne_incl, hq p rfl]
  · exact Function.extend_apply' _ _ _ he

/-- The continuation of a smooth function is smooth on the surface. -/
theorem contDiffOn_extendOne (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ h) :
    ContDiffOn ℝ ∞ (S.extendOne h) S.carrier :=
  S.orientation.contDiffOn_of_comp_incl
    (by rwa [show S.extendOne h ∘ S.orientation.incl = h from funext (S.extendOne_incl h)])

/-- The arrays of a function with values in the circle are smooth on the surface. -/
theorem contDiffOn_rotationArray (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ h) :
    ContDiffOn ℝ ∞ (fun q ↦ rotationArray (S.extendOne h q)) S.carrier := by
  have hre := Complex.reCLM.contDiff.comp_contDiffOn (S.contDiffOn_extendOne hh)
  have him := Complex.imCLM.contDiff.comp_contDiffOn (S.contDiffOn_extendOne hh)
  refine contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j
  exacts [hre, him.neg, him, hre]

/-- The arrays of a function with values in the circle are invertible. -/
theorem det2_extendOne (hn : ∀ p, ‖h p‖ = 1) {q : SurfaceSpace} (hq : q ∈ S.carrier) :
    det2 (rotationArray (S.extendOne h q)) ≠ 0 := by
  obtain ⟨p, rfl⟩ := (S.orientation.range_incl.symm.subset hq : q ∈ range S.orientation.incl)
  rw [S.extendOne_incl, det2_rotationArray (hn p)]
  exact one_ne_zero

/-- The framed surface whose coframing is that of `S` times a function with values in the
circle. -/
def turn (h : S.orientation.Space → ℂ) (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ h)
    (hn : ∀ p, ‖h p‖ = 1) : FramedSurface :=
  S.reframe (fun q ↦ rotationArray (S.extendOne h q)) (S.contDiffOn_rotationArray hh)
    fun _ hq ↦ S.det2_extendOne hn hq

variable {hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ h} {hn : ∀ p, ‖h p‖ = 1}

/-- Turning the framing keeps the orientation. -/
theorem orientation_turn : (S.turn h hh hn).orientation = S.orientation := by
  refine orientation_eq rfl fun q hq ↦ ⟨hq, Matrix.of (rotationArray (S.extendOne h q)), ?_, ?_, ?_⟩
  all_goals
    obtain ⟨p, rfl⟩ := (S.orientation.range_incl.symm.subset hq : q ∈ range S.orientation.incl)
    have hd := det2_rotationArray (hn p)
    rw [← S.extendOne_incl h p] at hd
  · rw [Matrix.det_fin_two]
    exact (congrArg (· ≠ 0) hd).mpr one_ne_zero
  · rfl
  · rw [Matrix.det_fin_two]
    exact (congrArg detSign hd).symm ▸ (detSign_of_pos one_pos).symm

/-- A tangent vector is the combination of the framing by its coordinates. -/
theorem tangentMap_eq_coframe (p : S.orientation.Space) (v : EuclideanSpace ℝ (Fin 2)) :
    S.orientation.tangentMap p v = (S.coframe ⟨p, v⟩).re • S.frame (S.orientation.incl p) 0 +
      (S.coframe ⟨p, v⟩).im • S.frame (S.orientation.incl p) 1 := by
  have hfr := S.isTangentFrame _ (S.orientation.incl_mem p)
  obtain ⟨a, b, hab⟩ := S.exists_eq_combination hfr (S.orientation.tangentMap_mem_span p v)
  have : S.coframe ⟨p, v⟩ = ⟨a, b⟩ := (congrArg (frameCoord _) hab).trans
    (frameCoord_combination hfr.2.1 a b)
  rw [this]
  exact hab

/-- The coframing of the turned surface is multiplied by the function. -/
theorem coframeIn_turn :
    (S.turn h hh hn).coframeIn S.orientation = fun w ↦ h w.proj * S.coframe w := by
  funext ⟨p, v⟩
  change frameCoord (recombine (rotationArray (S.extendOne h (S.orientation.incl p)))
    (S.frame (S.orientation.incl p))) (S.orientation.tangentMap p v) = h p * S.coframe ⟨p, v⟩
  rw [S.extendOne_incl]
  exact (congrArg (frameCoord _) (S.tangentMap_eq_coframe p v)).trans
    (frameCoord_rotationArray (hn p) (S.isTangentFrame _ (S.orientation.incl_mem p)).2.1 _ _)

/-- Two tangent vectors are positive for the coframing if and only if they form a positive frame
of the orientation. -/
theorem isPositiveFor_coframe_iff (p : S.orientation.Space) (v w : EuclideanSpace ℝ (Fin 2)) :
    IsPositiveFor S.coframe ⟨p, v⟩ ⟨p, w⟩ ↔
      S.orientation.HasSign (S.orientation.incl p)
        ![S.orientation.tangentMap p v, S.orientation.tangentMap p w] 1 := by
  set x := S.coframe ⟨p, v⟩
  set y := S.coframe ⟨p, w⟩
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![x.re, x.im; y.re, y.im]
  have hq := S.orientation.incl_mem p
  have hB : Canon.frameComb B (S.frame (S.orientation.incl p)) =
      ![S.orientation.tangentMap p v, S.orientation.tangentMap p w] := by
    funext i
    fin_cases i <;> simp [Canon.frameComb, B, x, y, ← S.tangentMap_eq_coframe]
  have hdet : (conj x * y).im = B.det := by
    simp [B, Matrix.det_fin_two]
    ring
  rw [IsPositiveFor, hdet]
  refine ⟨fun h ↦ ⟨hq, B, h.ne', hB.symm, (detSign_of_pos h).symm⟩, ?_⟩
  rintro ⟨-, A, hA, he, hs⟩
  rw [Canon.frameComb_injective (S.isTangentFrame _ hq).2.1 (hB.trans he)]
  by_contra hneg
  rw [detSign_of_neg (lt_of_le_of_ne (not_lt.1 hneg) hA)] at hs
  exact absurd hs (by decide)

/-- A linear map preserves orientation into the surface if and only if the images of the
coordinate vectors are positive for the coframing. -/
theorem preservesOrientation_iff_isPositiveFor (p : S.orientation.Space)
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Canon.PreservesOrientation A (Canon.SignedSubmanifold.signedOrientation 2 1)
        (S.orientation.orientation.orient p) ↔
      IsPositiveFor S.coframe ⟨p, A (EuclideanSpace.basisFun (Fin 2) ℝ 0)⟩
        ⟨p, A (EuclideanSpace.basisFun (Fin 2) ℝ 1)⟩ := by
  rw [S.isPositiveFor_coframe_iff, Canon.SignedSubmanifold.orientation_orient,
    Canon.SignedSubmanifold.preservesOrientation_signedOrientation_iff]
  have he : ![S.orientation.tangentMap p (A (EuclideanSpace.basisFun (Fin 2) ℝ 0)),
      S.orientation.tangentMap p (A (EuclideanSpace.basisFun (Fin 2) ℝ 1))] =
      fun i ↦ S.orientation.tangentMap p (A (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [he]
  constructor
  · rintro (⟨hd, hs⟩ | ⟨hd, hs⟩)
    · have := S.orientation.hasSign_tangentMap_comp p A hd.ne'
      rwa [if_pos hd, ← hs] at this
    · have := S.orientation.hasSign_tangentMap_comp p A hd.ne
      rwa [if_neg hd.not_gt, ← hs] at this
  · intro h
    have hd : LinearMap.det A ≠ 0 := by
      intro h0
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1
        (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
      have hli : LinearIndependent ℝ fun i ↦ A (EuclideanSpace.basisFun (Fin 2) ℝ i) :=
        LinearIndependent.of_comp (S.orientation.tangentMap p).toLinearMap
          (S.orientation.isTangentFrame h).2.1
      refine hu0 ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext_elem fun i ↦ ?_)
      rw [LinearMap.mem_ker, ← (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.sum_repr u, map_sum]
        at hu
      simp only [map_smul] at hu
      simpa using Fintype.linearIndependent_iff.1 hli _ hu i
    have h' := Canon.SignedSubmanifold.hasSign_unique h
      (S.orientation.hasSign_tangentMap_comp p A hd)
    rcases hd.lt_or_gt with hn | hp
    · rw [if_neg hn.not_gt] at h'
      exact .inr ⟨hn, h'⟩
    · rw [if_pos hp] at h'
      exact .inl ⟨hp, h'⟩

/-- Framings of one set with the same coordinates of every tangent vector are equal. -/
theorem eq_of_frameCoord_eq {T R : FramedSurface} (hc : T.carrier = R.carrier)
    (h : ∀ q ∈ R.carrier, ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ R.carrier q),
      frameCoord (T.frame q) w = frameCoord (R.frame q) w) : T = R := by
  refine FramedSurface.ext hc (funext fun q ↦ ?_)
  by_cases hq : q ∈ R.carrier
  · funext i
    have hw : T.frame q i ∈ Submodule.span ℝ (tangentConeAt ℝ R.carrier q) :=
      hc ▸ (T.isTangentFrame q (hc.symm ▸ hq)).2.2 i
    rw [show T.frame q i = _ from (comb_frameCoord (S := R) hq hw).symm, ← h q hq _ hw]
    have hT := (T.isTangentFrame q (hc.symm ▸ hq)).2.1
    fin_cases i
    · have e : frameCoord (T.frame q) (T.frame q 0) = 1 := by
        simpa [Complex.ext_iff] using frameCoord_combination hT 1 0
      simp [e]
    · have e : frameCoord (T.frame q) (T.frame q 1) = Complex.I := by
        simpa [Complex.ext_iff] using frameCoord_combination hT 0 1
      simp [e]
  · rw [T.frame_eq_zero q (hc.symm ▸ hq), R.frame_eq_zero q hq]

/-- The turned surface is turned by the continued function. -/
theorem isTurnedBy_turn : IsTurnedBy (S.turn h hh hn) S (S.extendOne h) where
  carrier_eq := rfl
  frameCoord_eq q hq w hw := by
    obtain ⟨p, rfl⟩ := (S.orientation.range_incl.symm.subset hq : q ∈ range S.orientation.incl)
    obtain ⟨x, y, rfl⟩ := S.exists_eq_combination (S.isTangentFrame _ hq) hw
    change frameCoord (recombine (rotationArray _) _) _ = _
    rw [S.extendOne_incl, frameCoord_rotationArray (hn p) (S.isTangentFrame _ hq).2.1,
      frameCoord_combination (S.isTangentFrame _ hq).2.1]

end FramedSurface

namespace FramedTwoBordism

variable {M N : FramedBordism FramedPoints.empty FramedPoints.empty} (S : FramedTwoBordism M N)
  {h h' : S.toSurface.orientation.Space → ℂ}

open FramedSurface

/-- Where `S` is empty the turned surface agrees with what `S` agrees with. -/
theorem agreeOn_turn {U : Set SurfaceSpace} {T : FramedSurface}
    (hU : AgreeOn U S.toSurface T) {hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ h} {hn : ∀ p, ‖h p‖ = 1}
    (hone : ∀ q ∈ U, q ∈ S.toSurface.carrier → S.toSurface.extendOne h q = 1) :
    AgreeOn U (S.toSurface.turn h hh hn) T := fun q hq ↦ by
  refine ⟨(hU q hq).1, Eq.trans ?_ (hU q hq).2⟩
  change recombine (rotationArray (S.toSurface.extendOne h q)) (S.toSurface.frame q) = _
  by_cases hq' : q ∈ S.toSurface.carrier
  · rw [hone q hq hq', rotationArray_one, recombine_one2]
  · rw [S.toSurface.frame_eq_zero q hq', recombine_zero]

/-- The reframing of a framed 2-bordism between closed curves by a map into the circle. -/
def reframe (h : S.toSurface.orientation.Space → ℂ) (hh : IsCircleMap h) :
    FramedTwoBordism M N where
  toSurface := S.toSurface.turn h hh.contMDiff hh.norm_eq_one
  isCompact_inter := S.isCompact_inter
  exists_bottom := by
    obtain ⟨a, ha⟩ := S.exists_bottom
    obtain ⟨K, hK, hone⟩ := hh.exists_isCompact
    obtain ⟨a', ha'⟩ :=
      (hK.image (continuous_fst.comp S.toSurface.orientation.isEmbedding_incl.continuous)).bddBelow
    refine ⟨min a a', S.agreeOn_turn (U := belowHeight _) (fun q hq ↦ ha q
      (lt_of_lt_of_le (show q.1 < min a a' from hq) (min_le_left a a')))
      fun q hq _ ↦ S.toSurface.extendOne_eq_one h fun p hp ↦ hone p fun hpK ↦ ?_⟩
    have : a' ≤ q.1 := hp ▸ ha' ⟨p, hpK, rfl⟩
    exact absurd (lt_of_lt_of_le (show q.1 < min a a' from hq) (min_le_right a a')) this.not_gt
  exists_top := by
    obtain ⟨b, hb⟩ := S.exists_top
    obtain ⟨K, hK, hone⟩ := hh.exists_isCompact
    obtain ⟨b', hb'⟩ :=
      (hK.image (continuous_fst.comp S.toSurface.orientation.isEmbedding_incl.continuous)).bddAbove
    refine ⟨max b b', S.agreeOn_turn (U := aboveHeight _) (fun q hq ↦ hb q
      (lt_of_le_of_lt (le_max_left b b') (show max b b' < q.1 from hq)))
      fun q hq _ ↦ S.toSurface.extendOne_eq_one h fun p hp ↦ hone p fun hpK ↦ ?_⟩
    have : q.1 ≤ b' := hp ▸ hb' ⟨p, hpK, rfl⟩
    exact absurd (lt_of_le_of_lt (le_max_right b b') (show max b b' < q.1 from hq)) this.not_gt
  exists_left := by
    obtain ⟨δ, hδ, hl⟩ := S.exists_left
    exact ⟨δ, hδ, S.agreeOn_turn hl fun q hq hq' ↦
      absurd ((hl q hq).1.1 hq') (Finset.notMem_empty _)⟩
  exists_right := by
    obtain ⟨R, hr⟩ := S.exists_right
    exact ⟨R, S.agreeOn_turn hr fun q hq hq' ↦
      absurd ((hr q hq).1.1 hq') (Finset.notMem_empty _)⟩

/-- Reframing keeps the oriented surface. -/
theorem orientation_reframe (hh : IsCircleMap h) :
    (S.reframe h hh).toSurface.orientation = S.toSurface.orientation :=
  S.toSurface.orientation_turn (hh := hh.contMDiff) (hn := hh.norm_eq_one)

/-- The coframing of a reframing is the coframing times the map. -/
theorem coframeIn_reframe (hh : IsCircleMap h) :
    (S.reframe h hh).toSurface.coframeIn S.toSurface.orientation =
      fun w ↦ h w.proj * S.toSurface.coframe w :=
  S.toSurface.coframeIn_turn (hh := hh.contMDiff) (hn := hh.norm_eq_one)

/-- Maps into the circle joined by a homotopy of such maps that is one outside a compact set give
equivalent reframings. -/
theorem isEquivalent_reframe_of_homotopy (hh : IsCircleMap h) (hh' : IsCircleMap h')
    {H : ℝ → S.toSurface.orientation.Space → ℂ} (hc : Continuous (uncurry H))
    (hs : ∀ τ, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (H τ)) (hn : ∀ τ p, ‖H τ p‖ = 1)
    (hsupp : ∃ K, IsCompact K ∧ ∀ τ, ∀ p ∉ K, H τ p = 1) (h0 : H 0 = h) (h1 : H 1 = h') :
    (S.reframe h hh).IsEquivalent (S.reframe h' hh') := by
  obtain ⟨K, hK, hone⟩ := hsupp
  have hK' := hK.image
    (continuous_heightTime.comp S.toSurface.orientation.isEmbedding_incl.continuous)
  refine isEquivalent_of_framingsIsotopic hK' rfl
    ⟨fun τ q ↦ recombine (rotationArray (S.toSurface.extendOne (H τ) q)) (S.toSurface.frame q),
      ⟨?_, fun τ ↦ contDiffOn_recombine (S.toSurface.contDiffOn_rotationArray (hs τ))
        S.toSurface.contDiffOn_frame, fun τ q hq ↦
        (S.toSurface.isTangentFrame q hq).recombine (S.toSurface.det2_extendOne (hn τ) hq), ?_⟩,
      fun q _ ↦ ?_, fun q _ ↦ ?_⟩
  · have hrot : Continuous fun x : ℂ × (Fin 2 → SurfaceSpace) ↦
        recombine (rotationArray x.1) x.2 := by
      refine continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦ ?_
      have h1 : Continuous fun x : ℂ × (Fin 2 → SurfaceSpace) ↦ rotationArray x.1 i j := by
        fin_cases i <;> fin_cases j <;> simp [rotationArray] <;> fun_prop
      exact h1.smul ((continuous_apply j).comp continuous_snd)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hp : Continuous fun x : ↥((univ : Set ℝ) ×ˢ (S.reframe h' hh').toSurface.carrier) ↦
        ((x.1.1, S.toSurface.orientation.point x.1.2 x.2.2) : ℝ × S.toSurface.orientation.Space) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    refine (hrot.comp ((hc.comp hp).prodMk (S.toSurface.contDiffOn_frame.continuousOn
      |>.comp_continuous
      (continuous_snd.comp continuous_subtype_val) fun x ↦ x.2.2))).congr fun x ↦ ?_
    change recombine (rotationArray (H x.1.1 (S.toSurface.orientation.point x.1.2 x.2.2)))
        (S.toSurface.frame x.1.2) =
      recombine (rotationArray (S.toSurface.extendOne (H x.1.1) x.1.2)) (S.toSurface.frame x.1.2)
    rw [← S.toSurface.extendOne_incl (H x.1.1) (S.toSurface.orientation.point x.1.2 x.2.2)]
    rfl
  · intro τ q hq hout
    have hq' : ∀ p, S.toSurface.orientation.incl p = q → p ∉ K := fun p hp hpK ↦
      hout (hp ▸ ⟨p, hpK, rfl⟩)
    change recombine (rotationArray (S.toSurface.extendOne (H τ) q)) (S.toSurface.frame q) =
      recombine (rotationArray (S.toSurface.extendOne h' q)) (S.toSurface.frame q)
    rw [S.toSurface.extendOne_eq_one _ fun p hp ↦ hone τ p (hq' p hp),
      S.toSurface.extendOne_eq_one _ fun p hp ↦ h1 ▸ hone 1 p (hq' p hp)]
  · change recombine (rotationArray (S.toSurface.extendOne (H 0) q)) _ =
      recombine (rotationArray (S.toSurface.extendOne h q)) _
    rw [h0]
  · change recombine (rotationArray (S.toSurface.extendOne (H 1) q)) _ =
      recombine (rotationArray (S.toSurface.extendOne h' q)) _
    rw [h1]

/-- Equivalent reframings differ, up to homotopy of coframings, by an orientation-preserving
diffeomorphism with compact support. -/
theorem exists_diffeomorph_of_isEquivalent_reframe (hh : IsCircleMap h) (hh' : IsCircleMap h')
    (he : (S.reframe h hh).IsEquivalent (S.reframe h' hh')) :
    ∃ φ : S.toSurface.orientation.Space ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.toSurface.orientation.Space,
      Canon.IsOrientationPreserving S.toSurface.orientation.orientation
        S.toSurface.orientation.orientation φ ∧
      HasCompactSupportIn univ φ ∧
      CoframesHomotopic (fun w ↦ h w.proj * S.toSurface.coframe w)
        ((fun w ↦ h' w.proj * S.toSurface.coframe w) ∘ tangentMap (𝓡 2) (𝓡 2) φ) := by
  obtain ⟨φ, ho, hc, hhom⟩ := FramedSurface.IsEquivalent.exists_diffeomorph
    (S.orientation_reframe hh) (S.orientation_reframe hh') he S.isCompact_inter
  rw [S.coframeIn_reframe hh, S.coframeIn_reframe hh'] at hhom
  exact ⟨φ, ho, hc, hhom⟩

/-- A framed 2-bordism turned from `S` by a function is the reframing of `S` by it. -/
theorem eq_reframe_of_isTurnedBy {T : FramedTwoBordism M N} {u : SurfaceSpace → ℂ}
    (hT : IsTurnedBy T.toSurface S.toSurface u)
    (hu : IsCircleMap (u ∘ S.toSurface.orientation.incl)) :
    T = S.reframe (u ∘ S.toSurface.orientation.incl) hu := by
  refine FramedTwoBordism.ext (eq_of_frameCoord_eq hT.carrier_eq fun q hq w hw ↦ ?_)
  have h1 := (S.toSurface.isTurnedBy_turn (hh := hu.contMDiff)
    (hn := hu.norm_eq_one)).frameCoord_eq q hq w hw
  rw [show S.toSurface.extendOne (u ∘ S.toSurface.orientation.incl) q = u q from
    S.toSurface.extendOne_incl _ (S.toSurface.orientation.point q hq)] at h1
  exact (hT.frameCoord_eq q hq w hw).trans h1.symm

/-- A framed 2-bordism with the oriented surface of `S` is equivalent to a reframing of `S`. -/
theorem exists_isEquivalent_reframe (T : FramedTwoBordism M N)
    (hO : T.toSurface.orientation = S.toSurface.orientation) :
    ∃ h hh, T.IsEquivalent (S.reframe h hh) := by
  have hcar : S.toSurface.carrier = T.toSurface.carrier :=
    congrArg Canon.SignedSubmanifold.carrier hO.symm
  set A := changeMatrix S.toSurface T.toSurface
  have hrec : ∀ q, recombine (A q) (S.toSurface.frame q) = T.toSurface.frame q :=
    recombine_changeMatrix hcar
  have hA : ContDiffOn ℝ ∞ A S.toSurface.carrier := contDiffOn_changeMatrix hcar
  have hpos : ∀ q ∈ S.toSurface.carrier, 0 < det2 (A q) := fun q hq ↦ by
    have hs := hasSign_frame (S := T.toSurface) (hcar ▸ hq : q ∈ T.toSurface.carrier)
    rw [hO] at hs
    obtain ⟨-, B, hB, he, hs⟩ := hs
    have hAB : A q = fun i j ↦ B i j := changeMatrix_eq hq (he.symm : _)
    rcases hB.lt_or_gt with hn | hp
    · rw [detSign_of_neg hn] at hs
      exact absurd hs (by decide)
    · rw [hAB]
      rwa [Matrix.det_fin_two] at hp
  obtain ⟨a₁, ha₁⟩ := S.exists_bottom
  obtain ⟨a₂, ha₂⟩ := T.exists_bottom
  obtain ⟨b₁, hb₁⟩ := S.exists_top
  obtain ⟨b₂, hb₂⟩ := T.exists_top
  obtain ⟨δ, -, hl⟩ := S.exists_left
  obtain ⟨R, hr⟩ := S.exists_right
  set box := Icc (min a₁ a₂) (max b₁ b₂) ×ˢ Icc δ R
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hout : ∀ q ∈ S.toSurface.carrier, heightTime q ∉ box → A q = one2 := by
    intro q hq hqb
    have ht : δ ≤ q.2.1 ∧ q.2.1 ≤ R :=
      ⟨not_lt.1 fun h ↦ Finset.notMem_empty _ ((hl q h).1.1 hq),
        not_lt.1 fun h ↦ Finset.notMem_empty _ ((hr q h).1.1 hq)⟩
    refine changeMatrix_eq_one2 ?_
    rcases not_and_or.1 fun h : min a₁ a₂ ≤ q.1 ∧ q.1 ≤ max b₁ b₂ ↦ hqb ⟨h, ht⟩ with h | h
    · simp only [not_le, lt_min_iff] at h
      exact (ha₁ q h.1).2.trans (ha₂ q h.2).2.symm
    · simp only [not_le, max_lt_iff] at h
      exact (hb₁ q h.1).2.trans (hb₂ q h.2).2.symm
  set O := S.toSurface.orientation
  set g : SurfaceSpace → ℂ := fun q ↦ arrayDirection (A q)
  have hg : ContDiffOn ℝ ∞ g S.toSurface.carrier := by
    have he : ∀ i j, ContDiffOn ℝ ∞ (fun q ↦ A q i j) S.toSurface.carrier := fun i j ↦
      contDiffOn_pi.1 (contDiffOn_pi.1 hA i) j
    have ht := Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
      (((he 0 0).add (he 1 1)).prodMk ((he 1 0).sub (he 0 1)))
    exact ((ht.norm ℝ fun q hq ↦ rotationPart_ne_zero (hpos q hq)).inv fun q hq ↦
      norm_ne_zero_iff.2 (rotationPart_ne_zero (hpos q hq))).smul ht
  have hh : IsCircleMap (g ∘ O.incl) :=
    ⟨O.contMDiff_comp_incl hg, fun p ↦ norm_arrayDirection (hpos _ (O.incl_mem p)),
      O.incl ⁻¹' (O.carrier ∩ heightTime ⁻¹' box),
      O.isEmbedding_incl.isInducing.isCompact_preimage' (S.isCompact_inter box hbox)
        (inter_subset_left.trans O.range_incl.symm.subset),
      fun p hp ↦ by
        simp [g, hout _ (O.incl_mem p) fun h ↦ hp ⟨O.incl_mem p, h⟩, arrayDirection_one2]⟩
  refine ⟨g ∘ O.incl, hh, isEquivalent_of_framingsIsotopic hbox hcar.symm ?_⟩
  set W := S.reframe (g ∘ O.incl) hh
  have hW : ∀ q ∈ S.toSurface.carrier,
      W.toSurface.frame q = recombine (rotationArray (g q)) (S.toSurface.frame q) := fun q hq ↦ by
    change recombine (rotationArray (S.toSurface.extendOne _ (O.incl (O.point q hq)))) _ = _
    rw [S.toSurface.extendOne_incl]
    rfl
  have hgone : ∀ q ∈ S.toSurface.carrier, heightTime q ∉ box → g q = 1 := fun q hq hqb ↦ by
    simp [g, hout q hq hqb, arrayDirection_one2]
  refine framingsIsotopic_of_segment (hcar ▸ T.toSurface.contDiffOn_frame)
    W.toSurface.contDiffOn_frame (fun q hq r hr ↦ ?_)
    (fun q hq hqb ↦ ?_) fun _ _ _ ↦ rfl
  · rw [hW q hq, ← hrec q]
    rw [show (1 - r) • recombine (A q) (S.toSurface.frame q) +
        r • recombine (rotationArray (g q)) (S.toSurface.frame q) =
        recombine ((1 - r) • A q + r • rotationArray (g q)) (S.toSurface.frame q) from
        funext fun i ↦ by simp [recombine, Fin.sum_univ_two, add_smul, mul_smul, smul_add]; abel]
    exact (S.toSurface.isTangentFrame q hq).recombine (det2_segment_pos (hpos q hq) hr).ne'
  · rw [hW q hq, hgone q hq hqb, ← hrec q, hout q hq hqb, rotationArray_one]

end FramedTwoBordism

end CobordismLow
