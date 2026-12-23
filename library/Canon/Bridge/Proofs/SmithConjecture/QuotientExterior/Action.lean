/-
A periodic rotation of a tube of a knot of the 3-sphere, on the exterior of the tube.
-/
import Canon.Bridge.Proofs.Knot.LinkExteriorAtlas
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Sphere
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A periodic map on the exterior of an invariant tube

Let `g` be a map of prime period `p` of the 3-sphere whose fixed set is a knot and which in a tube
`T` of the knot is the rotation of the discs by a primitive `p`-th root of unity.  Some power of
`g` is the rotation by `exp (2πi/p)`; the exterior of `T` is invariant, and on it the map is
smooth, free of fixed points in all its powers other than the identity and orientation
preserving.

## Main results

* `Knot.Tube.exists_iterate_rotation`: the power that turns the discs by `exp (2πi/p)`.
* `Knot.Tube.exists_smooth_restriction`: the restriction to the exterior.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Knot.Tube

variable {K : Link (𝓡 3) S3 1} (T : Tube K) {g : S3 → S3} {p : ℕ} {ζ : ℂ}

/-- The powers of a rotation of the discs of a tube rotate by the powers of the root of unity. -/
theorem iterate_apply_of_rotation (hrot : ∀ t w, g (T 0 (t, w)) = T 0 (t, ζ * w)) (i : ℕ) (t : ℝ)
    (w : ℂ) : g^[i] (T 0 (t, w)) = T 0 (t, ζ ^ i * w) := by
  induction i generalizing w with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply, hrot, ih, pow_succ, mul_assoc]

/-- A power, prime to the period, of a rotation of the discs by a primitive root of unity turns
them by `exp (2πi/p)`; it has the same orbits and the same fixed points. -/
theorem exists_iterate_rotation (hp : p.Prime) (hper : g^[p] = id) (hζ : IsPrimitiveRoot ζ p)
    (hrot : ∀ t w, g (T 0 (t, w)) = T 0 (t, ζ * w)) :
    ∃ j, (g^[j])^[p] = id ∧ fixedPoints g^[j] = fixedPoints g ∧
      (∀ t w, g^[j] (T 0 (t, w)) = T 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) * w)) ∧
      ∀ a b, (∃ i, (g^[j])^[i] a = b) ↔ ∃ i, g^[i] a = b := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hω := Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨j, hjp, hj⟩ := hζ.eq_pow_of_pow_eq_one hω.pow_eq_one
  obtain ⟨k, hkp, hk⟩ := hω.eq_pow_of_pow_eq_one hζ.pow_eq_one
  -- `g` is again a power of `g^[j]`, as `j * k` is `1` modulo `p`
  have hmod : j * k % p = 1 % p := by
    have h1 : ζ ^ (j * k) = ζ ^ 1 := by rw [pow_mul, hj, hk, pow_one]
    refine hζ.pow_inj (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos) ?_
    have := pow_mod_orderOf ζ (j * k)
    have h2 := pow_mod_orderOf ζ 1
    rw [← hζ.eq_orderOf] at this h2
    rw [this, h2, h1]
  have hback : (g^[j])^[k] = g := by
    rw [← iterate_mul]
    funext x
    have hx : IsPeriodicPt g p x := congr_fun hper x
    rw [← hx.iterate_mod_apply (j * k), hmod, hx.iterate_mod_apply 1, iterate_one]
  refine ⟨j, ?_, ?_, fun t w => by rw [T.iterate_apply_of_rotation hrot, hj], fun a b => ⟨?_, ?_⟩⟩
  · rw [← iterate_mul, mul_comm, iterate_mul, hper, iterate_id]
  · refine Subset.antisymm (fun x hx => ?_) fun x hx => hx.iterate j
    have h := IsFixedPt.iterate hx k
    rwa [hback] at h
  · rintro ⟨i, rfl⟩
    exact ⟨j * i, by rw [iterate_mul]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨k * i, by rw [iterate_mul, hback]⟩

/-- The exterior of a tube is invariant under a rotation of its discs. -/
theorem mapsTo_exterior (hp : 0 < p) (hper : g^[p] = id) (hζ : ‖ζ‖ = 1)
    (hrot : ∀ t w, g (T 0 (t, w)) = T 0 (t, ζ * w)) : MapsTo g T.exterior T.exterior := by
  intro x hx h
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 h
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine hx (mem_iUnion.2 ⟨0, (t, ζ ^ (p - 1) * w), ⟨trivial, ?_⟩, ?_⟩)
  · simpa [mem_ball_zero_iff, hζ] using hw
  · rw [← T.iterate_apply_of_rotation hrot, he, ← iterate_succ_apply,
      show (p - 1).succ = p by omega, hper, id]

/-- A map of prime period whose fixed set is the knot has no power other than the identity with a
fixed point in the exterior. -/
theorem iterate_ne_of_mem_exterior (hp : p.Prime) (hper : g^[p] = id)
    (hfix : fixedPoints g = K.carrier) {x : S3} (hx : x ∈ T.exterior) {i : ℕ} (h0 : 0 < i)
    (hip : i < p) : g^[i] x ≠ x := by
  intro h
  have h3 := IsPeriodicPt.gcd (show IsPeriodicPt g i x from h) (congr_fun hper x)
  rw [Nat.Coprime.gcd_eq_one
    ((hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt h0 hip)).symm)] at h3
  obtain ⟨i, t, ht⟩ : ∃ i t, K i t = x := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hfix.le h3)
    exact ⟨i, hi⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact hx (mem_iUnion.2 ⟨0, (t, 0), ⟨trivial, by simp⟩, (T.core 0 t).trans ht⟩)

/-- A smooth, orientation-preserving map of prime period that rotates a tube of its fixed knot
restricts to a smooth orientation-preserving map of the exterior, all of whose powers other than
the identity are free of fixed points; the atlas of the exterior makes the inclusion smooth, with
bijective differentials. -/
theorem exists_smooth_restriction (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hp : p.Prime) (hper : g^[p] = id) (hfix : fixedPoints g = K.carrier) (hζ : ‖ζ‖ = 1)
    (hrot : ∀ t w, g (T 0 (t, w)) = T 0 (t, ζ * w)) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior)
      (_ : IsManifold (𝓡∂ 3) ∞ ↥T.exterior) (o : Manifold.Orientation (𝓡∂ 3) ↥T.exterior)
      (f : ↥T.exterior → ↥T.exterior),
      ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ f ∧ o.Preserves o f ∧ (∀ x, (f x : S3) = g x) ∧
        (∀ x, f^[p] x = x) ∧ (∀ x i, 0 < i → i < p → f^[i] x ≠ x) ∧
        ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : ↥T.exterior → S3) ∧
        ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ↥T.exterior → S3) x) := by
  classical
  obtain ⟨cs, hM, hval, hret⟩ := T.exists_linkExteriorAtlas
  have hg' : MapsTo g T.exterior T.exterior := T.mapsTo_exterior hp.pos hper hζ hrot
  let f : ↥T.exterior → ↥T.exterior := hg'.restrict
  have hit : ∀ i x, (f^[i] x : S3) = g^[i] x := fun i x => by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply, iterate_succ_apply, ih]; rfl
  have hd : ∀ (r : S3 → ↥T.exterior), (∀ x : ↥T.exterior, r x = x) →
      ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ↥T.exterior → S3) x) := fun r hr x => by
    have hd := ((hret r hr x x.2).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hcomp := hd.comp x ((hval x).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
      (s := univ) fun y _ => y.2
    rw [hasMFDerivWithinAt_univ] at hcomp
    rw [show r ∘ Subtype.val = id from funext hr] at hcomp
    have he := hcomp.mfderiv.symm.trans mfderiv_id
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ↥T.exterior → S3) x
    have hinj : Injective A := fun v w hvw =>
      (DFunLike.congr_fun he v).symm.trans ((congrArg _ hvw).trans (DFunLike.congr_fun he w))
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hinj⟩
  let r : S3 → ↥T.exterior := fun y =>
    if h : y ∈ T.exterior then ⟨y, h⟩ else ⟨T 0 (0, 1), T.boundaryTorus_subset_exterior 0
      ⟨(0, 1), ⟨trivial, by simp⟩, rfl⟩⟩
  have hr : ∀ x : ↥T.exterior, r x = x := fun x => dif_pos x.2
  have hf : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ f := by
    have h : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ fun x : ↥T.exterior => r (g x) :=
      (hret r hr).comp_contMDiff (hg.comp hval) fun x => hg' x.2
    exact h.congr fun x => (hr (f x)).symm
  have hval1 : ContMDiff (𝓡∂ 3) (𝓡 3) 1 (Subtype.val : ↥T.exterior → S3) := hval.of_le (by simp)
  have hpv := Manifold.Orientation.preserves_comap (Manifold.sphereOrientation 3) _ hval1 (hd r hr)
  refine ⟨cs, hM, (Manifold.sphereOrientation 3).comap _ hval1 (hd r hr), f, hf, fun x => ?_, fun _ => rfl, fun x => Subtype.ext ?_,
    fun x i h0 hip h => T.iterate_ne_of_mem_exterior hp hper hfix x.2 h0 hip
      ((hit i x).symm.trans (congrArg Subtype.val h)), hval, hd r hr⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left (hpv (f x)) ?_
      ((hval (f x)).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp (g := g) (hor _) (hpv x)
      ((hg _).mdifferentiableAt (by simp)) ((hval x).mdifferentiableAt (by simp))
  · rw [hit, hper, id]

end Knot.Tube
