/-
The layers over the twist bands of a collar.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarLayers
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerGradient
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.WallStep
import Canon.Lemmas.Manifold.CircleExp

/-!
# The layers of a collar

Over each twist band of a collar and at each height there is a layer, the band thickened by the
height, turned upside down when that is needed to make it positive in the frame.  The layers of a
word sit at the odd heights, so that they are disjoint and the collar is free of them below the
height `1/2` and above the last one.

## Main definitions

* `FarTopology.InstantonClosed.Casson.CollarLayers.bandMap`: a band thickened by the height.
* `FarTopology.InstantonClosed.Casson.CollarLayers.bandSign`: its orientation in a frame.
* `FarTopology.InstantonClosed.Casson.CollarLayers.layerMap`: the layer at a height.
* `FarTopology.InstantonClosed.Casson.layerHeight`: the height of a letter.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.isLayer_layerMap`: they are layers.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_height_of_mem`: their heights.
-/

noncomputable section

open Set Metric InstantonFloer.Closed
open scoped Manifold ContDiff

namespace FarTopology.InstantonClosed.Casson

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The height of the letter `k`. -/
def layerHeight (k : ℕ) : ℝ :=
  2 * k + 1

/-- Distinct letters are two or more apart. -/
theorem two_le_abs_layerHeight_sub {k l : ℕ} (h : k ≠ l) :
    2 ≤ |layerHeight k - layerHeight l| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
    simp only [layerHeight]
    linarith
  · refine le_trans ?_ (le_abs_self _)
    have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
    simp only [layerHeight]
    linarith

namespace CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} (C : CollarLayers o g)
  {o' : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o') (T : SU2Rep.TwistCurve g) (c : ℝ)

/-- A twist band thickened by the height. -/
def bandMap (t : ℝ × E2) : M :=
  C.collar ((C.band T).band (t.1, t.2 0), t.2 1)

/-- The orientation of a thickened band in the frame. -/
def bandSign : ℝ :=
  if 0 < layerJacobian e (C.bandMap T) 0 then 1 else -1

/-- The layer over a twist band at the height `c`. -/
def layerMap (t : ℝ × E2) : M :=
  C.bandMap T (t.1, !₂[t.2 0, c + C.bandSign e T * t.2 1])

/-- The sign is `1` or `-1`. -/
theorem bandSign_mul_self : C.bandSign e T * C.bandSign e T = 1 := by
  unfold bandSign
  split_ifs <;> norm_num

/-- The position of a layer in the surface and the height. -/
theorem layerMap_eq (t : ℝ × E2) :
    C.layerMap e T c t =
      C.collar ((C.band T).band (t.1, t.2 0), c + C.bandSign e T * t.2 1) := by
  simp [layerMap, bandMap]

/-- The time, the position across and the height of a layer, as a diffeomorphism. -/
private def position (a c : ℝ) (ha : a * a = 1) :
    (ℝ × E2) ≃ₘ^∞⟮𝓘(ℝ, ℝ × E2), 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)⟯ ((ℝ × ℝ) × ℝ) where
  toFun t := ((t.1, t.2 0), c + a * t.2 1)
  invFun s := (s.1.1, !₂[s.1.2, a * (s.2 - c)])
  left_inv t := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i
    · simp
    · simp [← mul_assoc, ha]
  right_inv s := by
    simp [← mul_assoc, ha]
  contMDiff_toFun := by
    have h0 : ∀ i : Fin 2, ContDiff ℝ ∞ fun t : ℝ × E2 => t.2 i := fun i =>
      (contDiff_piLp_apply (p := 2)).comp contDiff_snd
    exact (contDiff_fst.prodMk (h0 0)).contMDiff.prodMk
      (contDiff_const.add (contDiff_const.mul (h0 1))).contMDiff
  contMDiff_invFun := by
    have hp : ∀ v : ℝ × ℝ, ∀ w : ℝ, (v.1, !₂[v.2, a * (w - c)]) =
        (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (a * (p.2 - c)) • EuclideanSpace.single 1 1)) (v, w) := fun v w => by
      refine Prod.ext rfl ?_
      ext i
      fin_cases i <;> simp
    simp only [hp]
    have h1 := contMDiff_fst (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ)) (M := ℝ × ℝ) (N := ℝ) (n := ∞)
    have h2 := contMDiff_snd (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ)) (M := ℝ × ℝ) (N := ℝ) (n := ∞)
    refine ((contDiff_fst.contMDiff.comp h1).prodMk_space (ContMDiff.add ?_ ?_))
    · exact (contDiff_snd.smul contDiff_const).contMDiff.comp h1
    · exact ((contDiff_const.mul (contDiff_id.sub contDiff_const)).smul
        contDiff_const).contMDiff.comp h2

/-- A band thickened by an affine height is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_thickened (a c : ℝ) (ha : a * a = 1) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞
      fun t : ℝ × E2 => C.collar ((C.band T).band (t.1, t.2 0), c + a * t.2 1) := by
  intro t
  have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
  exact IsLocalDiffeomorphAt.comp (𝓡 3) M
    (IsLocalDiffeomorphAt.comp ((𝓡 2).prod 𝓘(ℝ)) (C.surface × ℝ)
      ((position a c ha).isLocalDiffeomorph t)
      (((C.band T).isLocalDiffeomorph.prodMap hid) _))
    (C.isLocalDiffeomorph _)

/-- A layer is a local diffeomorphism. -/
theorem isLocalDiffeomorph_layerMap :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞ (C.layerMap e T c) := by
  rw [show C.layerMap e T c = _ from funext (C.layerMap_eq e T c)]
  exact C.isLocalDiffeomorph_thickened T _ c (C.bandSign_mul_self e T)

/-- A thickened band is a local diffeomorphism. -/
theorem isLocalDiffeomorph_bandMap :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞ (C.bandMap T) := by
  rw [show C.bandMap T = fun t : ℝ × E2 =>
    C.collar ((C.band T).band (t.1, t.2 0), 0 + 1 * t.2 1) from funext fun t => by simp [bandMap]]
  exact C.isLocalDiffeomorph_thickened T 1 0 (one_mul 1)

/-- The loops of a layer close up. -/
theorem periodic_layerMap (y : E2) :
    Function.Periodic (fun τ => C.layerMap e T c (τ, y)) (2 * Real.pi) := fun τ => by
  simp only [layerMap_eq]
  exact congrArg (fun p => C.collar (p, _)) ((C.band T).periodic (y 0) τ)

/-- A layer is injective up to the period. -/
theorem injective_layerMap {t t' : ℝ × E2} (h : C.layerMap e T c t = C.layerMap e T c t') :
    t.2 = t'.2 ∧ ∃ k : ℤ, t'.1 = t.1 + k * (2 * Real.pi) := by
  rw [layerMap_eq, layerMap_eq] at h
  obtain ⟨hb, hh⟩ := Prod.ext_iff.1 (C.injective h)
  obtain ⟨h0, hk⟩ := (C.band T).injective_mod _ _ hb
  refine ⟨?_, hk⟩
  ext i
  fin_cases i
  · exact h0
  · have := congrArg (C.bandSign e T * ·) (add_left_cancel hh)
    simpa [← mul_assoc, C.bandSign_mul_self e T] using this

/-- The Jacobian of a layer is that of the thickened band, signed. -/
theorem layerJacobian_layerMap (t : ℝ × E2) :
    layerJacobian e (C.layerMap e T c) t = C.bandSign e T *
      layerJacobian e (C.bandMap T) (t.1, !₂[t.2 0, c + C.bandSign e T * t.2 1]) := by
  set s := C.bandSign e T
  let L : (ℝ × E2) →L[ℝ] (ℝ × E2) := (ContinuousLinearMap.id ℝ ℝ).prodMap
    (LinearMap.toContinuousLinearMap
      { toFun := fun y => !₂[y 0, s * y 1]
        map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun r x => by ext i; fin_cases i <;> simp [mul_left_comm] })
  set w : ℝ × E2 := (0, !₂[0, c])
  have hfun : C.layerMap e T c = C.bandMap T ∘ fun u => w + L u := by
    funext u
    simp [layerMap, bandMap, L, w, s]
  have hpt : w + L t = (t.1, !₂[t.2 0, c + s * t.2 1]) := by
    refine Prod.ext (by simp [L, w]) ?_
    ext i
    fin_cases i <;> simp [L, w]
  have hd : ∀ v, mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 3) (C.layerMap e T c) t v =
      mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 3) (C.bandMap T) (w + L t) (L v) := fun v => by
    have hL : HasFDerivAt (fun u => w + L u) L t := L.hasFDerivAt.const_add w
    have h1 := mfderiv_comp t (g := C.bandMap T) (f := fun u => w + L u)
      ((C.isLocalDiffeomorph_bandMap T).contMDiff.mdifferentiableAt (by simp))
      hL.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hL.fderiv, ← hfun] at h1
    exact congrFun (congrArg DFunLike.coe h1) v
  have hcoe : ∀ v a, layerCoeff e (C.layerMap e T c) t v a =
      layerCoeff e (C.bandMap T) (w + L t) (L v) a := fun v a => by
    show e.isFrame.coeff a (C.layerMap e T c t) _ = _
    refine (congrArg (e.isFrame.coeff a (C.layerMap e T c t)) (hd v)).trans ?_
    rw [show C.layerMap e T c t = C.bandMap T (w + L t) from congrFun hfun t]
    rfl
  have hL : ∀ i, L (layerVec i) = (![1, 1, s] : Fin 3 → ℝ) i • layerVec i := fun i => by
    refine Prod.ext ?_ ?_
    · fin_cases i <;> simp [layerVec, L]
    · ext j
      fin_cases i <;> fin_cases j <;> simp [layerVec, L]
  have hlin : ∀ (r : ℝ) (v : ℝ × E2) a, layerCoeff e (C.bandMap T) (w + L t) (r • v) a =
      r * layerCoeff e (C.bandMap T) (w + L t) v a := fun r v a => by
    let F : (ℝ × E2) →ₗ[ℝ] ℝ :=
      (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ from
        e.isFrame.coeff a (C.bandMap T (w + L t))).comp
        (show (ℝ × E2) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ × E2) (𝓡 3) (C.bandMap T) (w + L t)).toLinearMap
    exact F.map_smul r v
  rw [← hpt]
  simp only [layerJacobian, hcoe, hL, hlin]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  ring

/-- **The layers of a collar are layers.** -/
theorem isLayer_layerMap : IsLayer e (C.layerMap e T c) where
  contMDiff := (C.isLocalDiffeomorph_layerMap e T c).contMDiff
  periodic := C.periodic_layerMap e T c
  injective _ _ _ _ h := C.injective_layerMap e T c h
  jacobian_pos t _ := by
    rw [layerJacobian_layerMap]
    have hne := layerJacobian_ne_zero e (C.isLocalDiffeomorph_bandMap T)
    have hc : Continuous (layerJacobian e (C.bandMap T)) := Continuous.matrix_det
      (continuous_matrix fun a i =>
        (contDiff_layerCoeff (C.isLocalDiffeomorph_bandMap T).contMDiff _ a).continuous)
    set p : ℝ × E2 := (t.1, !₂[t.2 0, c + C.bandSign e T * t.2 1])
    rcases (hne 0).lt_or_gt with h0 | h0
    · rw [bandSign, if_neg h0.not_gt, neg_one_mul, neg_pos]
      by_contra hp
      obtain ⟨q, hq⟩ := intermediate_value_univ 0 p hc ⟨h0.le, not_lt.1 hp⟩
      exact hne q hq
    · rw [bandSign, if_pos h0, one_mul]
      by_contra hp
      obtain ⟨q, hq⟩ := intermediate_value_univ p 0 hc ⟨not_lt.1 hp, h0.le⟩
      exact hne q hq

/-- The disc of radius `1/2` of a layer lies within `1/2` of its height. -/
theorem exists_height_of_mem {x : M}
    (hx : x ∈ C.layerMap e T c '' (univ ×ˢ closedBall 0 (1 / 2))) :
    ∃ p h, x = C.collar (p, h) ∧ h ∈ Icc (c - 1 / 2) (c + 1 / 2) := by
  obtain ⟨t, ⟨-, ht⟩, rfl⟩ := hx
  refine ⟨_, _, C.layerMap_eq e T c t, ?_⟩
  have h1 : |t.2 1| ≤ 1 / 2 :=
    (PiLp.norm_apply_le t.2 1).trans (mem_closedBall_zero_iff.1 ht)
  have h2 : |C.bandSign e T * t.2 1| ≤ 1 / 2 := by
    have : |C.bandSign e T| = 1 := by unfold bandSign; split_ifs <;> norm_num
    rwa [abs_mul, this, one_mul]
  have := abs_le.1 h2
  constructor <;> linarith

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
