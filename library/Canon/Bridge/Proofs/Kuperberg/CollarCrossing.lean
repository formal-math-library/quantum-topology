/-
Crossings of transverse curves on a smoothly collared Heegaard surface.
-/
import Canon.Bridge.Proofs.Kuperberg.NodeOrientation
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Manifold3.HeegaardCode
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Corner

/-!
# Straightened crossings from a collar

Two transverse curves of a surface are the axes of a parametrised square at each common point.
The square, stretched over the plane, times the collar of the surface straightens space at the
point, and turned round along the second axis if necessary it keeps orientation.

## Main results

* `Manifold3.squeeze`: the line shrunk into an interval;
* `Manifold3.exists_isHeegaardCrossing_of_collar`.
-/

noncomputable section

open Set Function Module Topology
open scoped Manifold ContDiff Real

namespace Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The line shrunk into the interval of radius `r`. -/
def squeeze (r y : ℝ) : ℝ := r * (2 / π) * Real.arctan y

theorem contDiff_squeeze (r : ℝ) : ContDiff ℝ ∞ (squeeze r) :=
  contDiff_const.mul Real.contDiff_arctan

theorem abs_squeeze_lt {r : ℝ} (hr : 0 < r) (y : ℝ) : |squeeze r y| < r := by
  rw [squeeze, abs_mul, abs_of_pos (by positivity)]
  have h : |Real.arctan y| < π / 2 :=
    abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩
  calc r * (2 / π) * |Real.arctan y| < r * (2 / π) * (π / 2) :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ = r := by field_simp

theorem hasDerivAt_squeeze (r y : ℝ) :
    HasDerivAt (squeeze r) (r * (2 / π) * (1 / (1 + y ^ 2))) y :=
  (Real.hasDerivAt_arctan y).const_mul _

theorem squeeze_injective {r : ℝ} (hr : 0 < r) : Injective (squeeze r) :=
  (mul_right_injective₀ (mul_pos hr (by positivity)).ne').comp Real.arctan_strictMono.injective

theorem squeeze_zero (r : ℝ) : squeeze r 0 = 0 := by simp [squeeze]

theorem mul_squeeze_nonneg {r : ℝ} (hr : 0 < r) (y : ℝ) : 0 ≤ y * squeeze r y := by
  have h : 0 ≤ y * Real.arctan y := by
    rcases le_total 0 y with hy | hy
    · exact mul_nonneg hy (Real.arctan_nonneg.2 hy)
    · exact mul_nonneg_of_nonpos_of_nonpos hy
        (Real.arctan_zero ▸ Real.arctan_strictMono.monotone hy)
  rw [squeeze, mul_left_comm]
  exact mul_nonneg (by positivity) h

/-- At a common point of two transverse curves on a collared Heegaard surface the curves, read
through the collar, cross transversely with some sign. -/
theorem exists_isHeegaardCrossing_of_collar (T : Canon.ClosedOrientedManifold 3)
    {S : Canon.ClosedOrientedManifold 2} {C : S.carrier × ℝ → T.carrier}
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    {g : ℕ} {H₁ H₂ : Set T.carrier} (hs : IsHeegaardSplitting g H₁ H₂)
    (h₁ : ∀ p t, C (p, t) ∈ H₁ ↔ t ≤ 0) (h₂ : ∀ p t, C (p, t) ∈ H₂ ↔ 0 ≤ t)
    {a b : Canon.SimpleClosedCurve (𝓡 2) S.carrier} (ht : a.IsTransverse b) {x₀ φ₀ : ℝ}
    (h₀ : a x₀ = b φ₀) {α β : Circle → T.carrier} (hαe : IsEmbedding α) (hβe : IsEmbedding β)
    (hαs : range α ⊆ H₁ ∩ H₂) (hβs : range β ⊆ H₁ ∩ H₂) {s t : Circle}
    (hα : ∀ u : ℝ, α (s * Circle.exp (2 * π * u)) = C (a (x₀ + u), 0))
    (hβ : ∀ u : ℝ, β (t * Circle.exp (2 * π * u)) = C (b (φ₀ + u), 0)) :
    ∃ ε : ℤˣ, IsHeegaardCrossing (Manifold.Orientation.ofOther T.orientation) H₁ H₂ α β s t ε := by
  obtain ⟨κ, ρ, hρ, hκi, hκa, hκb, hκ⟩ :=
    Canon.exists_cornerChart S.orientation ht h₀ isOpen_univ (mem_univ _)
  set r := min (ρ / 2) (1 / 4) with hrdef
  have hr : 0 < r := lt_min (half_pos hρ) (by norm_num)
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  let q : E3 → ℝ × ℝ := fun v => (squeeze r (v 0), squeeze r (v 1))
  have hq : ContDiff ℝ ∞ q :=
    ((contDiff_squeeze r).comp ((EuclideanSpace.proj (0 : Fin 3)).contDiff)).prodMk
      ((contDiff_squeeze r).comp ((EuclideanSpace.proj (1 : Fin 3)).contDiff))
  have hqb : ∀ v, q v ∈ Metric.ball (0 : ℝ × ℝ) ρ := fun v => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨(abs_squeeze_lt hr _).trans hrρ, (abs_squeeze_lt hr _).trans hrρ⟩
  let ψ : E3 → T.carrier := fun v => C (κ (q v), v 2)
  have hψs : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := fun v =>
    (hC.contMDiff.contMDiffAt).comp v ((((hκ _ (hqb v)).1).comp v hq.contMDiff.contMDiffAt).prodMk
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contMDiff.contMDiffAt (x := v)))
  have hψi : Injective ψ := fun v w e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hinj e)
    have e3 := Prod.ext_iff.1 (hκi (hqb v) (hqb w) e1)
    ext i
    fin_cases i
    exacts [squeeze_injective hr e3.1, squeeze_injective hr e3.2, e2]
  have hψd : ∀ v, Bijective (mfderiv (𝓡 3) (𝓡 3) ψ v) := fun v => by
    let d : ℝ → ℝ := fun y => r * (2 / π) * (1 / (1 + y ^ 2))
    have hd : ∀ y, d y ≠ 0 := fun y => ne_of_gt <| by
      show 0 < r * (2 / π) * (1 / (1 + y ^ 2))
      positivity
    let Dq : E3 →L[ℝ] ℝ × ℝ := (d (v 0) • EuclideanSpace.proj (0 : Fin 3)).prod
      (d (v 1) • EuclideanSpace.proj (1 : Fin 3))
    have hc : ∀ i : Fin 3, HasFDerivAt (fun w : E3 => squeeze r (w i))
        (d (v i) • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) v := fun i =>
      HasDerivAt.comp_hasFDerivAt (h₂ := squeeze r) (f := fun w : E3 => w i) v
        (hasDerivAt_squeeze r (v i)) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
    have hDq : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) q v Dq :=
      ((hc 0).prodMk (hc 1)).hasMFDerivAt
    have hin : HasMFDerivAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) (fun w => (κ (q w), w 2)) v
        (((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ (q v)).comp Dq).prod (EuclideanSpace.proj (2 : Fin 3))) :=
      (((hκ _ (hqb v)).1.mdifferentiableAt (by simp)).hasMFDerivAt.comp v hDq).prodMk
        (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
    rw [show ψ = C ∘ fun w => (κ (q w), w 2) from rfl,
      ((hC.mdifferentiable (by simp) (κ (q v), v 2)).hasMFDerivAt.comp v hin).mfderiv]
    refine Bijective.comp (g := mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (κ (q v), v 2)) ?_ ?_
    · rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hC (κ (q v), v 2))
        (by simp)]
      exact ((hC (κ (q v), v 2)).mfderivToContinuousLinearEquiv (by simp)).bijective
    set L : E3 →L[ℝ] E2 × ℝ :=
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ (q v)).comp Dq).prod (EuclideanSpace.proj (2 : Fin 3))
    have hinj' : Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
      have h3 : Dq w = 0 := (hκ _ (hqb v)).2.1.1 (h1.trans (map_zero _).symm)
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
      ext i
      fin_cases i
      exacts [(mul_eq_zero.1 h4).resolve_left (hd _), (mul_eq_zero.1 h5).resolve_left (hd _), h2]
    exact ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hinj'⟩
  have hψ1 : Manifold.Orientation.euclidean 3 =
      Manifold.Orientation.ofOther (T.orientation.comap ψ (hψs.of_le (by simp)) hψd) ∨
      Manifold.Orientation.euclidean 3 =
      -Manifold.Orientation.ofOther (T.orientation.comap ψ (hψs.of_le (by simp)) hψd) :=
    Manifold.Orientation.eq_or_eq_neg _ _
  have hψo := T.orientation.isOrientationPreserving_comap ψ (hψs.of_le (by simp)) hψd
  have hax : ∀ x : ℝ, κ (q !₂[x, 0, 0]) = a (x₀ + squeeze r x) := fun x => by
    rw [← hκa _ ((abs_squeeze_lt hr x).trans hrρ)]
    simp [q, squeeze_zero]
  have hay : ∀ y : ℝ, κ (q !₂[0, y, 0]) = b (φ₀ + squeeze r y) := fun y => by
    rw [← hκb _ ((abs_squeeze_lt hr y).trans hrρ)]
    simp [q, squeeze_zero]
  have hθ : ∀ y : ℝ, |2 * π * squeeze r y| < π := fun y => by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [abs_squeeze_lt hr y, min_le_right (ρ / 2) (1 / 4 : ℝ), Real.pi_pos,
      mul_pos Real.pi_pos hr]
  have hψ0 : ψ 0 = α s ∧ ψ 0 = β t := by
    have e : (0 : E3) = !₂[0, 0, 0] := by ext i; fin_cases i <;> simp
    have hαs' : α s = C (a x₀, 0) := by simpa using hα 0
    have hβt : β t = C (b φ₀, 0) := by simpa using hβ 0
    constructor
    · show C (κ (q 0), (0 : E3) 2) = _
      rw [e, hax, squeeze_zero, add_zero, hαs']
      simp
    · show C (κ (q 0), (0 : E3) 2) = _
      rw [e, hay, squeeze_zero, add_zero, hβt]
      simp
  have key : ∀ (ε : ℤˣ) (R : E3 ≃L[ℝ] E3), R 0 = 0 → (∀ v, R v 2 = v 2) →
      (∀ x : ℝ, R !₂[x, 0, 0] = !₂[x, 0, 0]) →
      (∀ y : ℝ, R !₂[0, y, 0] = !₂[0, ((ε : ℤ) : ℝ) * y, 0]) →
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) T.orientation (ψ ∘ R) →
      IsHeegaardCrossing (Manifold.Orientation.ofOther T.orientation) H₁ H₂ α β s t ε := by
    intro ε R hR0 hR2 hRx hRy hRo
    refine ⟨⟨inferInstance, g, hs⟩, hαe, hβe, hαs, hβs, ψ ∘ R,
      hψs.comp R.toContinuousLinearMap.contMDiff, hψi.comp R.injective, ?_, ?_, ?_,
      fun v => ?_, fun v => ?_, fun x => ?_, fun y => ?_⟩
    · refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
      rw [Manifold.Orientation.toOther_euclidean]
      exact hRo
    · rw [comp_apply, hR0, hψ0.1]
    · rw [comp_apply, hR0, hψ0.2]
    · show C (κ (q (R v)), R v 2) ∈ H₁ ↔ _
      rw [h₁, hR2]
    · show C (κ (q (R v)), R v 2) ∈ H₂ ↔ _
      rw [h₂, hR2]
    · refine ⟨2 * π * squeeze r x, hθ x, ?_, ?_⟩
      · rw [mul_left_comm]
        exact mul_nonneg (by positivity) (mul_squeeze_nonneg hr x)
      · rw [comp_apply, hRx]
        show C (κ (q !₂[x, 0, 0]), (!₂[x, 0, 0] : E3) 2) = _
        rw [hax, hα]
        simp
    · refine ⟨2 * π * squeeze r (((ε : ℤ) : ℝ) * y), hθ _, ?_, ?_⟩
      · rw [mul_left_comm]
        exact mul_nonneg (by positivity) (mul_squeeze_nonneg hr _)
      · rw [comp_apply, hRy]
        show C (κ (q !₂[0, _, 0]), (!₂[0, ((ε : ℤ) : ℝ) * y, 0] : E3) 2) = _
        rw [hay, hβ]
        simp
  rcases hψ1 with h | h
  · refine ⟨1, key 1 (ContinuousLinearEquiv.refl ℝ E3) rfl (fun _ => rfl) (fun _ => rfl)
      (fun y => by simp) ?_⟩
    rw [← Manifold.Orientation.toOther_euclidean, h]
    exact hψo
  · refine ⟨-1, key (-1) (Canon.flipAt (1 : Fin 3)) (map_zero _)
      (fun v => by simp [Canon.flipAt_apply]) (fun x => ?_) (fun y => ?_) fun v => ?_⟩
    · ext i; fin_cases i <;> simp [Canon.flipAt_apply]
    · ext i; fin_cases i <;> simp [Canon.flipAt_apply]
    · have h3 := hψo (Canon.flipAt (1 : Fin 3) v)
      have h4 : (T.orientation.comap ψ (hψs.of_le (by simp)) hψd).orient
          (Canon.flipAt (1 : Fin 3) v) = -Canon.euclideanOrientation 3 := by
        have h5 := congrArg (fun o => o.toOther.orient (Canon.flipAt (1 : Fin 3) v)) h
        simp only [Manifold.Orientation.toOther_euclidean, Manifold.Orientation.toOther_neg,
          Manifold.Orientation.toOther_ofOther, Canon.ManifoldOrientation.neg_orient] at h5
        change Canon.euclideanOrientation 3 = _ at h5
        rw [h5]
        exact (neg_neg ((T.orientation.comap ψ (hψs.of_le (by simp)) hψd).orient
          (Canon.flipAt (1 : Fin 3) v))).symm
      rw [h4] at h3
      clear_value ψ
      set R : E3 →L[ℝ] E3 := (Canon.flipAt (1 : Fin 3)).toContinuousLinearMap
      have hd : HasMFDerivAt (𝓡 3) (𝓡 3) (ψ ∘ R) v
          ((mfderiv (𝓡 3) (𝓡 3) ψ (R v)).comp R) :=
        HasMFDerivAt.comp v ((hψs.mdifferentiable (by simp) (R v)).hasMFDerivAt)
          R.hasMFDerivAt
      show Canon.PreservesOrientation _ (Canon.euclideanOrientation 3) _
      rw [Canon.differential, show (ψ ∘ Canon.flipAt (1 : Fin 3)) = ψ ∘ R from rfl, hd.mfderiv]
      refine Canon.PreservesOrientation.comp ?_ h3
      have h6 := Canon.preservesOrientation_neg_iff.2
        (Canon.preservesOrientation_flipAt (1 : Fin 3))
      rwa [show - -Canon.euclideanOrientation 3 = Canon.euclideanOrientation 3 from
        neg_neg (Canon.euclideanOrientation 3)] at h6

end Manifold3

end
