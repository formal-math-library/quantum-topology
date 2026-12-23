import Canon.Lemmas.Kirby.TwistLinking
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Braid.AngularForm

/-!
# The twists of all the components of a link about one of them

Full twists about a component on the great circle `z₂ = 0` fix that component and carry the
others to the components of a new link.  Its linking numbers are
`lk (a, b) + m lk (a, U) lk (U, b)`, also when one of the two components is the great circle `U`
itself, around which the twisted components wind as often as before.

## Main results

* `Kirby.exists_twistedLink`
* `Kirby.sphereLinkingNumber_twistedLink`
-/

noncomputable section

open scoped Manifold ContDiff Real
open Metric Knot.SphereTube Knot Real

namespace Kirby

variable {n : ℕ} {Z Z' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {k : Fin n}

/-- A point of the great circle is fixed by the twists. -/
theorem fullTwistSphere_greatCircle (m : ℤ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {t : ℝ} (h : (x : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0]) :
    fullTwistSphere m x = x :=
  Subtype.ext (fullTwist_of_snd_eq_zero m (by rw [h]; rfl) (by rw [h]; rfl))

/-- The twists of a link with a component on the great circle form a link, with that component
kept. -/
theorem exists_twistedLink
    (hk : ∀ t, (Z k t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0]) (m : ℤ) :
    ∃ Z' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      ∀ i t, Z' i t = fullTwistSphere m (Z i t) := by
  obtain ⟨T, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere Z isOpen_univ (Set.subset_univ _)
  have hmem : ∀ i, i ≠ k → ∀ t, Z i t ∈ greatCircle.complement := fun i hi t => by
    have := tube_mem_complement_greatCircle T hk hi (t, 0)
    rwa [T.core] at this
  have hfix : (fun t => fullTwistSphere m (Z k t)) = Z k :=
    funext fun t => fullTwistSphere_greatCircle m (hk t)
  refine ⟨{ toFun := fun i t => fullTwistSphere m (Z i t)
            contMDiff' := fun i => ?_
            periodic' := fun i t => congrArg (fullTwistSphere m) (Z.periodic i t)
            mfderiv_ne_zero' := fun i t => ?_
            injective' := fun i j s t h => Z.injective (fullTwistSphere_injective m h) },
    fun i t => rfl⟩
  · rcases eq_or_ne i k with rfl | hi
    · rw [hfix]; exact Z.contMDiff i
    · exact fun t => (contMDiffAt_fullTwistSphere m (hmem i hi t)).comp t (Z.contMDiff i t)
  · rcases eq_or_ne i k with rfl | hi
    · rw [hfix]; exact Z.mfderiv_ne_zero i t
    · have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (fullTwistSphere m) (Z i t) :=
        (contMDiffAt_fullTwistSphere m (hmem i hi t)).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (Z i) t :=
        (Z.contMDiff i t).mdifferentiableAt (by simp)
      obtain ⟨A, hA, -⟩ := preservesAt_fullTwistSphere m (Manifold.sphereOrientation 3)
        (hmem i hi t)
      intro h
      rw [show (fun s => fullTwistSphere m (Z i s)) = fullTwistSphere m ∘ Z i from rfl,
        mfderiv_comp t h1 h2] at h
      refine Z.mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v => A.injective ?_)
      rw [hA]
      exact (congrArg (fun f => f v) h).trans (map_zero A).symm

/-- The twisted components wind around the great circle as often as before. -/
theorem sphereLinkingNumber_twistedLink_greatCircle
    (hk : ∀ t, (Z k t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0]) {m : ℤ}
    (hZ' : ∀ i t, Z' i t = fullTwistSphere m (Z i t)) {c : Fin n} (hkc : k ≠ c) :
    Z'.sphereLinkingNumber k c = Z.sphereLinkingNumber k c := by
  have hk' : ∀ t, (Z' k t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0] := fun t => by
    rw [hZ', fullTwistSphere_greatCircle m (hk t), hk]
  have hco : ∀ (W : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (∀ t, (W k t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0]) →
      ∀ (Θ : ℝ → ℝ) (ρ : ℝ → ℝ) (q : ℤ), Continuous Θ → (∀ t, 0 < ρ t) →
      (∀ t, (W c t).1 2 = ρ t * cos (Θ t) ∧ (W c t).1 3 = ρ t * sin (Θ t)) →
      Θ (2 * π) = Θ 0 + q * (2 * π) → W.sphereLinkingNumber k c = q := by
    intro W hW Θ ρ q hΘ hρ hpol hq
    have hmem : ∀ t, W c t ∈ greatCircle.complement := fun t =>
      mem_complement_greatCircle_of_notMem_range hW fun ⟨s, hs⟩ => hkc (W.injective hs).1
    let y : greatCircle.complement := ⟨W c 0, hmem 0⟩
    let l : Path y y :=
      { toFun := fun s => ⟨W c (2 * π * s), hmem _⟩
        continuous_toFun := ((W.contMDiff c).continuous.comp (by fun_prop)).subtype_mk _
        source' := by apply Subtype.ext; simp [y]
        target' := by
          apply Subtype.ext
          simpa [y] using W.periodic c 0 }
    have h1 := groupEquiv_component_eq_sphereLinkingNumber hW hkc l fun s => rfl
    rw [(groupEquiv_eq_iff l ⟨fun s => Θ (2 * π * s), by fun_prop⟩ (fun s => ρ (2 * π * s))
      (fun s => hρ _) (fun s => (hpol _).1) (fun s => (hpol _).2) q).2 (by simpa using hq)] at h1
    exact (Multiplicative.ofAdd.injective h1).symm
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  have hx : ∀ j : Fin 4, ContDiff ℝ ∞ fun t => (Z c t).1 j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (Z.contDiff_coe_sphere c)
  have hp : ∀ j : Fin 4, Function.Periodic (fun t => (Z c t).1 j) (2 * π) := fun j t =>
    congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => y.1 j) (Z.periodic c t)
  have hN : ∀ t, 0 < (Z c t).1 2 ^ 2 + (Z c t).1 3 ^ 2 := fun t => by
    have h0 : wCoord (Z c t : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
      intro h
      obtain ⟨s, hs⟩ := exists_eq_cos_sin_of_norm_eq_one (mem_sphere_zero_iff_norm.1 (Z c t).2)
        (congrArg Complex.re h) (congrArg Complex.im h)
      exact hkc (Z.injective (Subtype.ext (hs.trans (hk s).symm))).1.symm
    by_contra hle
    refine h0 (Complex.ext ?_ ?_)
    · show (Z c t).1 2 = 0
      exact (pow_eq_zero_iff two_ne_zero).1
        (le_antisymm (by nlinarith [sq_nonneg ((Z c t).1 3)]) (sq_nonneg _))
    · show (Z c t).1 3 = 0
      exact (pow_eq_zero_iff two_ne_zero).1
        (le_antisymm (by nlinarith [sq_nonneg ((Z c t).1 2)]) (sq_nonneg _))
  obtain ⟨Θ, q, hΘ, hper, hpol⟩ := Knot.Link.AngularForm.exists_polar_angle (hx 2) (hx 3) (hp 2)
    (hp 3) hN
  have hq : Θ (2 * π) = Θ 0 + q * (2 * π) := by simpa using hper 0
  rw [hco Z' hk' Θ _ q hΘ.continuous (fun t => sqrt_pos.2 (hN t)) (fun t => ?_) hq,
    hco Z hk Θ _ q hΘ.continuous (fun t => sqrt_pos.2 (hN t)) hpol hq]
  rw [hZ', coe_fullTwistSphere, fullTwist_apply_two, fullTwist_apply_three]
  exact hpol t

/-- The linking numbers of the twists of all components about one of them. -/
theorem sphereLinkingNumber_twistedLink
    (hk : ∀ t, (Z k t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0]) {m : ℤ}
    (hZ' : ∀ i t, Z' i t = fullTwistSphere m (Z i t)) {i j : Fin n} (hij : i ≠ j) :
    Z'.sphereLinkingNumber i j = Z.sphereLinkingNumber i j +
      m * Z.sphereLinkingNumber i k * Z.sphereLinkingNumber k j := by
  rcases eq_or_ne i k with rfl | hi
  · rw [sphereLinkingNumber_twistedLink_greatCircle hk hZ' hij, Link.sphereLinkingNumber_self,
      mul_zero, zero_mul, add_zero]
  rcases eq_or_ne j k with rfl | hj
  · rw [Link.sphereLinkingNumber_symm, sphereLinkingNumber_twistedLink_greatCircle hk hZ' hi.symm,
      Link.sphereLinkingNumber_self, mul_zero, add_zero, Link.sphereLinkingNumber_symm]
  let f : Fin 2 ↪ Fin n := ⟨![i, j], fun a b h => by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h hij | exact absurd h.symm hij⟩
  have h := sphereLinkingNumber_fullTwist (M := Z) hk (L' := Z'.sublink f) (ι := f)
    (fun a => by fin_cases a <;> assumption) f.injective
    (fun a t => (congrArg Subtype.val (hZ' (f a) t)).trans (coe_fullTwistSphere m _))
    (i := 0) (j := 1) (by decide)
  rw [Link.sphereLinkingNumber_sublink] at h
  exact h

end Kirby
