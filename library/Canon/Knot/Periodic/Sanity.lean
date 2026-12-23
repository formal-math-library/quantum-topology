/-
Tests for periodic links in the 3-sphere.
-/
import Canon.Knot.Periodic
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.UnknotGroup
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Knot.Torus.Witnesses.Trefoil

/-!
# Tests for periodic links

The rotations of the coordinates `(x₂, x₃)` fix the great circle `x₂ = x₃ = 0` and carry to itself
the great circle `x₀ = x₁ = 0`, which so has every period `p ≥ 2`.  Two circles that a half turn
exchanges have period two whatever their directions are, and the half turn preserves the oriented
pair only when the directions agree.  A torus knot `T(m, q)` has
the divisors `≥ 2` of `q` as periods; in particular the trefoil, a knotted circle, has periods `2` and `3`.
A diffeomorphism of the sphere that keeps the orientation and moves the round circle by an
isotopy carries periodic links to periodic links: the axis may be any such circle.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Real

namespace Knot

namespace PeriodicSanity

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The rotation of `S³` by the angle `θ` in the plane of the last two coordinates. -/
def turn (θ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv (Manifold.rotLastTwo (Circle.exp θ))
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) _).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 3)
    (Manifold.rotLastTwo (Circle.exp θ)).symm).of_le le_top

/-- The exchange of the two pairs of coordinates of `S³`. -/
def exchange : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv Manifold.swapPairs
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) _).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 3)
    Manifold.swapPairs.symm).of_le le_top

theorem coe_turn (θ : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (turn θ x : EuclideanSpace ℝ (Fin 4)) =
      !₂[(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1,
        cos θ * (x : EuclideanSpace ℝ (Fin 4)) 2 - sin θ * (x : EuclideanSpace ℝ (Fin 4)) 3,
        sin θ * (x : EuclideanSpace ℝ (Fin 4)) 2 + cos θ * (x : EuclideanSpace ℝ (Fin 4)) 3] := by
  ext i
  show Manifold.rotLastTwo (Circle.exp θ) (x : EuclideanSpace ℝ (Fin 4)) i = _
  fin_cases i <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem coe_exchange (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (exchange x : EuclideanSpace ℝ (Fin 4)) =
      Manifold.swapPairs (x : EuclideanSpace ℝ (Fin 4)) :=
  rfl

theorem preserves_turn (θ : ℝ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (turn θ) := by
  refine (Manifold.preserves_sphereEquiv_iff 3 _).2 ?_
  have h : ((Manifold.rotLastTwo (Circle.exp θ)).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        ((Manifold.rotLastTwo (Circle.exp (θ / 2))).toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
        ((Manifold.rotLastTwo (Circle.exp (θ / 2))).toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    refine LinearMap.ext fun x => ?_
    show Manifold.rotLastTwo _ x = Manifold.rotLastTwo _ (Manifold.rotLastTwo _ x)
    rw [← Manifold.rotLastTwo_mul_apply, ← Circle.exp_add, add_halves]
  rw [h, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

theorem preserves_exchange :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) exchange := by
  refine (Manifold.preserves_sphereEquiv_iff 3 _).2 ?_
  let c : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 4)
  have h : (Manifold.swapPairs.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        (c.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
          (c.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    refine LinearMap.ext fun x => ?_
    show Manifold.swapPairs x = c (c x)
    ext i
    fin_cases i <;>
      simp [c, Manifold.swapPairs_apply, LinearIsometryEquiv.piLpCongrLeft_apply] <;> rfl
  rw [h, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

/-- The iterates of a turn are the turns by the multiples of its angle. -/
theorem turn_iterate (θ : ℝ) (k : ℕ) : (⇑(turn θ))^[k] = ⇑(turn (k * θ)) := by
  induction k with
  | zero =>
    funext x
    refine Subtype.ext ?_
    rw [coe_turn]
    ext i
    fin_cases i <;> simp
  | succ k ih =>
    rw [Function.iterate_succ', ih]
    funext x
    refine Subtype.ext ?_
    show Manifold.rotLastTwo (Circle.exp θ) (Manifold.rotLastTwo (Circle.exp (k * θ))
      (x : EuclideanSpace ℝ (Fin 4))) =
        Manifold.rotLastTwo (Circle.exp (((k + 1 : ℕ) : ℝ) * θ)) (x : EuclideanSpace ℝ (Fin 4))
    rw [← Manifold.rotLastTwo_mul_apply, ← Circle.exp_add]
    push_cast
    ring_nf

/-- A turn that is not the identity fixes exactly the great circle `x₂ = x₃ = 0`. -/
theorem turn_fixed {θ : ℝ} (h : cos θ ≠ 1) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    turn θ x = x ↔
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
  constructor
  · intro hx
    have hc := coe_turn θ x
    rw [hx] at hc
    have e2 : (x : EuclideanSpace ℝ (Fin 4)) 2 = _ :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) hc
    have e3 : (x : EuclideanSpace ℝ (Fin 4)) 3 = _ :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hc
    simp only [Matrix.cons_val] at e2 e3
    have h0 : 0 < 1 - cos θ := sub_pos.2 (lt_of_le_of_ne (cos_le_one θ) h)
    have hs := sin_sq_add_cos_sq θ
    constructor
    · have : (1 - cos θ) * (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
        linear_combination (1 - cos θ) / 2 * e2 - sin θ / 2 * e3 -
          (x : EuclideanSpace ℝ (Fin 4)) 2 / 2 * hs
      exact (mul_eq_zero.1 this).resolve_left h0.ne'
    · have : (1 - cos θ) * (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
        linear_combination sin θ / 2 * e2 + (1 - cos θ) / 2 * e3 -
          (x : EuclideanSpace ℝ (Fin 4)) 3 / 2 * hs
      exact (mul_eq_zero.1 this).resolve_left h0.ne'
  · rintro ⟨h2, h3⟩
    exact Subtype.ext (Manifold.rotLastTwo_apply_of_eq_zero _ h2 h3)

theorem cos_ne_one {p k : ℕ} (hk : 0 < k) (hkp : k < p) :
    cos ((k : ℝ) * (2 * π / p)) ≠ 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast hk.trans hkp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkp' : (k : ℝ) < p := by exact_mod_cast hkp
  have h1 : 0 < (k : ℝ) * (2 * π / p) := by positivity
  have h2 : (k : ℝ) * (2 * π / p) < 2 * π := by
    rw [mul_div_assoc', div_lt_iff₀ hp]
    nlinarith [pi_pos]
  intro h
  exact h1.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith) h2).1 h)

/-- The parts of a symmetry that do not depend on the link, for the turn by `2π / p`. -/
theorem turn_axis {p : ℕ} (hp : 2 ≤ p) :
    (⇑(turn (2 * π / p)))^[p] = id ∧
      (∀ k, 0 < k → k < p → (⇑(turn (2 * π / p)))^[k] ≠ id) ∧
      (∃ A : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        A.IsotopicB unknot.toSphere ∧ A.carrier = {x | turn (2 * π / p) x = x}) ∧
      ∃ (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k : ℕ),
        (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ ∧ k.Coprime p ∧
          ∀ x, (φ (turn (2 * π / p) x) : EuclideanSpace ℝ (Fin 4)) =
            fourTurnBy (2 * π * k / p) (φ x) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  refine ⟨?_, fun k hk hkp he => ?_, ⟨unknot.toSphere, Link.IsotopicB.refl _, ?_⟩,
    exchange, 1, preserves_exchange, Nat.coprime_one_left p, fun x => ?_⟩
  · rw [turn_iterate]
    funext x
    refine Subtype.ext ?_
    show Manifold.rotLastTwo (Circle.exp _) (x : EuclideanSpace ℝ (Fin 4)) = _
    rw [show (p : ℝ) * (2 * π / p) = 2 * π by field_simp, Circle.exp_two_pi,
      Manifold.rotLastTwo_one_apply]
    rfl
  · rw [turn_iterate] at he
    have hx := (turn_fixed (cos_ne_one hk hkp) (Link.poleCircle 0 0)).1 (congrFun he _)
    simp [Link.coe_poleCircle_apply] at hx
  · rw [carrier_unknot_toSphere_eq_greatCircle]
    ext x
    have := turn_fixed (θ := 2 * π / p)
      (by simpa using cos_ne_one (k := 1) Nat.one_pos (by omega : 1 < p)) x
    exact this.symm
  · rw [coe_exchange, coe_exchange, coe_turn, Manifold.swapPairs_apply, Manifold.swapPairs_apply]
    simp only [fourTurnBy, Nat.cast_one, mul_one]
    ext i
    fin_cases i <;> simp

/-- The velocity in the sphere of a curve moved by a translation of the parameter. -/
theorem mfderiv_comp_sub (f : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ f) (c t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => f (u - c)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f (t - c) (1 : ℝ) := by
  have hd : HasDerivAt (fun u : ℝ => u - c) 1 t := (hasDerivAt_id t).sub_const c
  have h := mfderiv_comp t (hf.mdifferentiableAt (by simp) (x := t - c))
    hd.differentiableAt.mdifferentiableAt
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ fun u => u - c) t (1 : ℝ) = _
  rw [h, mfderiv_eq_fderiv]
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f (t - c) (fderiv ℝ (fun u : ℝ => u - c) t 1) = _
  rw [hd.hasFDerivAt.fderiv]
  simp

/-- A diffeomorphism of finite order that sends every point of a link to a point of it carries the
link onto itself. -/
theorem image_carrier_eq {n p : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : 0 < p) (hper : (⇑h)^[p] = id) (hmem : ∀ i t, h (L i t) ∈ L.carrier) :
    h '' L.carrier = L.carrier := by
  have hmaps : Set.MapsTo h L.carrier L.carrier := fun x hx => by
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    exact hmem i t
  refine Set.Subset.antisymm hmaps.image_subset fun x hx => ⟨(⇑h)^[p - 1] x,
    hmaps.iterate (p - 1) hx, ?_⟩
  rw [← Function.iterate_succ_apply' h, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hper]
  rfl

/-- Such a diffeomorphism preserves the oriented link if at some parameter of each image point the
velocity points forwards: the parameters of a point differ by whole periods. -/
theorem isPreservedBy_of_forall {n p : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : 0 < p) (hper : (⇑h)^[p] = id)
    (hmove : ∀ i t, ∃ (j : Fin n) (s : ℝ), h (L i t) = L j s ∧ ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => h (L i u)) t (1 : ℝ) =
        r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L j) s (1 : ℝ)) : L.IsPreservedBy h := by
  refine ⟨image_carrier_eq hp hper fun i t => ?_, fun i t j s hjs => ?_⟩
  · obtain ⟨j, s, hs, -⟩ := hmove i t
    exact Set.mem_iUnion.2 ⟨j, s, hs.symm⟩
  · obtain ⟨j', s', hs, r, hr, hv⟩ := hmove i t
    obtain ⟨rfl, k, hk⟩ := L.injective (hjs.symm.trans hs)
    refine ⟨r, hr, hv.trans (congrArg (r • ·) ?_)⟩
    have hshift : (fun u => L j (u - k * (2 * π))) = L j :=
      funext fun u => (L.periodic j).sub_int_mul_eq k
    have hd := mfderiv_comp_sub (L j) (L.contMDiff j) (k * (2 * π)) s
    rw [hshift] at hd
    rw [show s' = s - k * (2 * π) by linarith]
    exact hd.symm

theorem turn_poleCircle (θ t : ℝ) : turn θ (Link.poleCircle 0 t) = Link.poleCircle 0 (t - θ) := by
  refine Subtype.ext ?_
  rw [coe_turn, Link.coe_poleCircle_apply, Link.coe_poleCircle_apply]
  ext i
  fin_cases i <;> simp [sin_sub, cos_sub] <;> ring

/-- The turn by `2π / p` carries the great circle `x₀ = x₁ = 0` to itself with its direction. -/
theorem isPreservedBy_poleCircle {p : ℕ} (hp : 2 ≤ p) :
    Link.poleCircle.IsPreservedBy (turn (2 * π / p)) := by
  refine isPreservedBy_of_forall (p := p) (by omega) (turn_axis hp).1 fun i t => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨0, t - 2 * π / p, turn_poleCircle _ _, 1, one_pos, ?_⟩
  rw [one_smul, show (fun u => turn (2 * π / p) (Link.poleCircle 0 u)) =
    fun u => Link.poleCircle 0 (u - 2 * π / p) from funext fun u => turn_poleCircle _ u]
  exact mfderiv_comp_sub _ (Link.poleCircle.contMDiff 0) _ _

/-- The great circle `x₀ = x₁ = 0` has the turn by `2π / p` as a symmetry of period `p`, for
every `p ≥ 2`. -/
theorem isPeriodicSymmetry_poleCircle {p : ℕ} (hp : 2 ≤ p) :
    Link.IsPeriodicSymmetry p Link.poleCircle (turn (2 * π / p)) := by
  obtain ⟨h1, h2, h3, h4⟩ := turn_axis hp
  refine ⟨by omega, preserves_turn _, h1, h2, h3, h4, fun x hx hfix => ?_,
    (isPreservedBy_poleCircle hp).1⟩
  obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have := (turn_fixed (by simpa using cos_ne_one (k := 1) Nat.one_pos (by omega : 1 < p)) _).1
    hfix
  rw [Link.coe_poleCircle_apply] at this
  simp at this
  nlinarith [sin_sq_add_cos_sq t]

/-- Example. The great circle `x₀ = x₁ = 0` has every period `p ≥ 2`. -/
theorem isPeriodic_poleCircle {p : ℕ} (hp : 2 ≤ p) : Link.IsPeriodic p Link.poleCircle :=
  ⟨_, isPeriodicSymmetry_poleCircle hp⟩

/-- The conjugate `ψ ∘ h ∘ ψ⁻¹` of a diffeomorphism of `S³`. -/
def conj (ψ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ψ.symm.trans (h.trans ψ)

theorem conj_apply (ψ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    conj ψ h (ψ x) = ψ (h x) := by
  simp [conj]

theorem conj_iterate (ψ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (⇑(conj ψ h))^[k] (ψ x) = ψ ((⇑h)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, conj_apply, Function.iterate_succ_apply']

/-- A diffeomorphism of `S³` that keeps the orientation and moves the round circle by an isotopy
carries a link with a symmetry of period `p` to one with the conjugate symmetry. -/
theorem isPeriodicSymmetry_mapDiffeo {n p : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hL : L.IsPeriodicSymmetry p h)
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hψ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ)
    (hU : (unknot.toSphere.mapDiffeo ψ).IsotopicB unknot.toSphere) :
    (L.mapDiffeo ψ).IsPeriodicSymmetry p (conj ψ h) := by
  obtain ⟨hp, hor, hper, hmin, ⟨A, hA, hfix⟩, ⟨φ, k, hφ, hk, hrot⟩, hoff, hinv⟩ := hL
  have hd : ∀ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, MDifferentiable (𝓡 3) (𝓡 3) f :=
    fun f => f.contMDiff.mdifferentiable (by simp)
  have hs : ∀ y, ∃ x, ψ x = y := fun y => ⟨ψ.symm y, ψ.apply_symm_apply y⟩
  have hψ' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ.symm :=
    hψ.of_inverse ψ.apply_symm_apply (hd ψ) (hd ψ.symm)
  refine ⟨hp, (hψ.comp hor (hd ψ) (hd h)).comp hψ' ((hd ψ).comp (hd h)) (hd ψ.symm), ?_,
    fun j hj hjp he => hmin j hj hjp (funext fun x => ψ.injective ?_),
    ⟨A.mapDiffeo ψ, (hA.mapDiffeo ψ).trans hU, ?_⟩,
    ⟨ψ.symm.trans φ, k, hφ.comp hψ' (hd φ) (hd ψ.symm), hk, fun x => ?_⟩, ?_, ?_⟩
  · funext y
    obtain ⟨x, rfl⟩ := hs y
    rw [conj_iterate, hper]
    rfl
  · show ψ _ = ψ _
    rw [← conj_iterate, he]
    rfl
  · rw [Link.carrier_mapDiffeo, hfix]
    ext y
    obtain ⟨x, rfl⟩ := hs y
    have hinj : Function.Injective ψ := ψ.injective
    rw [hinj.mem_set_image, Set.mem_ofPred_eq, Set.mem_ofPred_eq, conj_apply, hinj.eq_iff]
  · obtain ⟨y, rfl⟩ := hs x
    simp [conj_apply, hrot y]
  · rw [Link.carrier_mapDiffeo]
    rintro _ ⟨x, hx, rfl⟩ he
    exact hoff x hx (ψ.injective ((conj_apply ψ h x).symm.trans he))
  · rw [Link.carrier_mapDiffeo, Set.image_image]
    simp only [conj_apply]
    rw [← Set.image_image ψ h, hinv]

/-- A diffeomorphism carries an oriented link and a map that preserves it to a link preserved by
the conjugate map. -/
theorem isPreservedBy_mapDiffeo {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hL : L.IsPreservedBy h)
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (L.mapDiffeo ψ).IsPreservedBy (conj ψ h) := by
  have hd : ∀ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, MDifferentiable (𝓡 3) (𝓡 3) f :=
    fun f => f.contMDiff.mdifferentiable (by simp)
  refine ⟨?_, fun i t j s hjs => ?_⟩
  · rw [Link.carrier_mapDiffeo, Set.image_image]
    simp only [conj_apply]
    rw [← Set.image_image ψ h, hL.1]
  · have hpt : h (L i t) = L j s := ψ.injective ((conj_apply ψ h _).symm.trans hjs)
    obtain ⟨r, hr, hv⟩ := hL.2 i t j s hpt
    refine ⟨r, hr, ?_⟩
    have e1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (I'' := 𝓡 3) (f := fun u => h (L i u))
      (g := ψ) t (hd ψ _) ((h.contMDiff.comp (L.contMDiff i)).mdifferentiableAt (by simp))
    have e2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (I'' := 𝓡 3) (f := L j)
      (g := ψ) s (hd ψ _) ((L.contMDiff j).mdifferentiableAt (by simp))
    rw [show (fun u => conj ψ h (L.mapDiffeo ψ i u)) = ψ ∘ fun u => h (L i u) from
      funext fun u => conj_apply ψ h _, e1]
    show mfderiv (𝓡 3) (𝓡 3) ψ (h (L i t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => h (L i u)) t (1 : ℝ)) = _
    rw [hv, show (L.mapDiffeo ψ) j = ψ ∘ L j from rfl, e2, hpt]
    exact map_smul _ r _

/-- The tilt of `S³` by the angle `π / 4` in the plane of the first and last coordinates. -/
def tilt : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv (InnerProductGeometry.coordRotation (0 : Fin 4) 3 (by decide) (π / 4))
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) _).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 3)
    (InnerProductGeometry.coordRotation (0 : Fin 4) 3 (by decide) (π / 4)).symm).of_le le_top

theorem coe_tilt (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k : Fin 4) :
    (tilt x : EuclideanSpace ℝ (Fin 4)) k =
      InnerProductGeometry.coordRotation (0 : Fin 4) 3 (by decide) (π / 4)
        (x : EuclideanSpace ℝ (Fin 4)) k :=
  rfl

theorem preserves_tilt :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) tilt := by
  refine (Manifold.preserves_sphereEquiv_iff 3 _).2 ?_
  set R := fun φ => (InnerProductGeometry.coordRotation (ι := Fin 4) 0 3 (by decide) φ
    ).toLinearEquiv.toLinearMap with hR
  have hadd : ∀ a b, R (a + b) = R a ∘ₗ R b := by
    intro a b
    refine LinearMap.ext fun x => ?_
    show InnerProductGeometry.coordRotation (0 : Fin 4) 3 (by decide) (a + b) x =
      InnerProductGeometry.coordRotation (0 : Fin 4) 3 (by decide) a
        (InnerProductGeometry.coordRotation (0 : Fin 4) 3 (by decide) b x)
    ext i
    simp only [InnerProductGeometry.coordRotation_apply, cos_add, sin_add]
    fin_cases i <;> simp <;> ring_nf
  have h : R (π / 4) = R (π / 4 / 2) ∘ₗ R (π / 4 / 2) := by rw [← hadd, add_halves]
  show 0 < LinearMap.det (R (π / 4))
  rw [h, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

/-- Example. A great circle tilted out of both coordinate planes has every period `p ≥ 2`, about
the tilted axis, although neither half turn of a pair of coordinates carries it to itself. -/
theorem isPeriodic_tilted {p : ℕ} (hp : 2 ≤ p) :
    (Link.poleCircle.mapDiffeo tilt).IsPeriodicSymmetry p (conj tilt (turn (2 * π / p))) ∧
      turn π (Link.poleCircle.mapDiffeo tilt 0 0) ∉ (Link.poleCircle.mapDiffeo tilt).carrier ∧
      exchange (turn π (exchange (Link.poleCircle.mapDiffeo tilt 0 0))) ∉
        (Link.poleCircle.mapDiffeo tilt).carrier := by
  have hU : (unknot.toSphere.mapDiffeo tilt).IsotopicB unknot.toSphere :=
    (Link.isotopic_rotate_coordRotation (n := 3) unknot.toSphere _ _).symm
  refine ⟨isPeriodicSymmetry_mapDiffeo (isPeriodicSymmetry_poleCircle hp) tilt preserves_tilt hU,
    ?_, ?_⟩
  all_goals
    intro hmem
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hmem
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have key : ∀ k, _ := fun k => congrArg
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (v : EuclideanSpace ℝ (Fin 4)) k) ht
    have e0 := key 0
    have e3 := key 3
    simp [coe_turn, coe_exchange, coe_tilt, Manifold.swapPairs_apply,
      InnerProductGeometry.coordRotation_apply, Link.coe_poleCircle_apply] at e0 e3
    nlinarith [sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]

/-- Example. For every divisor `d ≥ 2` of `q` the torus knot `T(m, q)` has the turn by `2π / d` as a
symmetry of period `d`: the turn moves it along itself, forwards. -/
theorem isPeriodicSymmetry_torusKnot (m : ℤ) {d q : ℕ} (hd : 2 ≤ d) (hdq : d ∣ q)
    (h : Int.gcd m q = 1) :
    Link.IsPeriodicSymmetry d (torusKnot m q h) (turn (2 * π / d)) ∧
      (torusKnot m q h).IsPreservedBy (turn (2 * π / d)) := by
  obtain ⟨h1, h2, h3, h4⟩ := turn_axis hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hval : ∀ t : ℝ, (torusKnot m q h 0 t : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos (q * t) / √2, sin (q * t) / √2, cos (m * t) / √2, sin (m * t) / √2] := fun t => by
    show torusCurve m q 0 t = _
    simp [torusCurve, torusPoint, h, div_eq_inv_mul]
  obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_gcd_eq_one.2 h
  obtain ⟨e, he⟩ := hdq
  set c : ℝ := 2 * π * a / d with hc
  have hmove : ∀ t, turn (2 * π / d) (torusKnot m q h 0 t) = torusKnot m q h 0 (t + c) := by
    intro t
    have he' : (q : ℝ) = d * e := by exact_mod_cast he
    have e1 : (q : ℝ) * (t + c) = q * t + ((a * e : ℤ) : ℝ) * (2 * π) := by
      rw [hc, he']
      push_cast
      field_simp
    have hab' : (a : ℝ) * m + b * q = 1 := by exact_mod_cast hab
    have e2 : (m : ℝ) * (t + c) = (m * t + 2 * π / d) - ((b * e : ℤ) : ℝ) * (2 * π) := by
      rw [hc]
      push_cast
      field_simp
      linear_combination 2 * π * hab' - 2 * π * (b : ℝ) * he'
    refine Subtype.ext ?_
    rw [coe_turn, hval, hval, e1, e2, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi,
      cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi, cos_add, sin_add]
    ext i
    fin_cases i <;> simp <;> ring
  have hpres : (torusKnot m q h).IsPreservedBy (turn (2 * π / d)) := by
    refine isPreservedBy_of_forall (p := d) (by omega) h1 fun i t => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨0, t + c, hmove t, 1, one_pos, ?_⟩
    rw [one_smul, show (fun u => turn (2 * π / d) (torusKnot m q h 0 u)) =
      fun u => torusKnot m q h 0 (u - -c) from funext fun u => by rw [hmove, sub_neg_eq_add],
      ← sub_neg_eq_add]
    exact mfderiv_comp_sub _ ((torusKnot m q h).contMDiff 0) _ _
  refine ⟨⟨by omega, preserves_turn _, h1, h2, h3, h4, fun x hx hfix => ?_, hpres.1⟩, hpres⟩
  · obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hne : cos (2 * π / d) ≠ 1 := by
      simpa using cos_ne_one (k := 1) Nat.one_pos (by omega : 1 < d)
    obtain ⟨f2, f3⟩ := (turn_fixed hne _).1 hfix
    rw [hval] at f2 f3
    simp at f2 f3
    nlinarith [sin_sq_add_cos_sq ((m : ℝ) * t)]

/-- Example. The trefoil `T(2, 3)` has period three, the trefoil `T(3, 2)` period two, and these
knots are not trivial. -/
theorem isPeriodic_trefoil :
    Link.IsPeriodic 3 (torusKnot 2 3 (by decide)) ∧
      Link.IsPeriodic 2 (torusKnot 3 2 (by decide)) ∧
      ¬ (torusKnot 2 3 (by decide)).IsotopicB unknot.toSphere ∧
      ¬ (torusKnot 3 2 (by decide)).IsotopicB unknot.toSphere :=
  ⟨⟨_, (isPeriodicSymmetry_torusKnot 2 (q := 3) (by norm_num) dvd_rfl (by decide)).1⟩,
    ⟨_, (isPeriodicSymmetry_torusKnot 3 (q := 2) le_rfl dvd_rfl (by decide)).1⟩,
    fun hiso => TrefoilTorus.not_isotopic_torusKnot_three_two_unknot (by decide)
      ((torusKnot_isotopic_swap 3 2 (by decide) (by decide)).trans hiso),
    TrefoilTorus.not_isotopic_torusKnot_three_two_unknot (by decide)⟩

/-- A link with a component has neither period `0` nor period `1`. -/
theorem not_isPeriodic_zero_one {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    ¬ L.IsPeriodic 0 ∧ ¬ L.IsPeriodic 1 := by
  refine ⟨fun ⟨_, h⟩ => absurd h.1 (lt_irrefl 0), ?_⟩
  rintro ⟨h, -, -, h1, -, -, -, hoff, -⟩
  refine hoff (L 0 0) (Set.mem_iUnion.2 ⟨0, 0, rfl⟩) ?_
  exact congrFun h1 (L 0 0)

/-- A symmetry has one period only. -/
theorem period_unique {n p q : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : L.IsPeriodicSymmetry p h) (hq : L.IsPeriodicSymmetry q h) : p = q := by
  rcases lt_trichotomy p q with hlt | heq | hlt
  · exact absurd hp.2.2.1 (hq.2.2.2.1 p hp.1 hlt)
  · exact heq
  · exact absurd hq.2.2.1 (hp.2.2.2.1 q hq.1 hlt)

/-- The fixed circle is no periodic link for the turn that fixes it. -/
theorem not_isPeriodicSymmetry_axis (p q : ℕ) :
    ¬ Link.IsPeriodicSymmetry q unknot.toSphere (turn (2 * π / p)) := by
  rintro ⟨-, -, -, -, -, -, hoff, -⟩
  refine hoff (unknot.toSphere 0 0) (Set.mem_iUnion.2 ⟨0, 0, rfl⟩) ?_
  refine Subtype.ext ?_
  rw [coe_turn, Link.coe_unknot_toSphere_apply]
  ext i
  fin_cases i <;> simp

/-- Non-example. The tilted great circle avoids the axis of the half turn of the last two
coordinates, which does not carry it to itself: its set of points is not invariant. -/
theorem not_isPeriodicSymmetry_tilted :
    (∀ x ∈ (Link.poleCircle.mapDiffeo tilt).carrier, turn π x ≠ x) ∧
      ¬ (Link.poleCircle.mapDiffeo tilt).IsPeriodicSymmetry 2 (turn π) ∧
      ¬ (Link.poleCircle.mapDiffeo tilt).IsPreservedBy (turn π) := by
  refine ⟨fun x hx hfix => ?_, fun h => (isPeriodic_tilted le_rfl).2.1
      (h.2.2.2.2.2.2.2.subset (Set.mem_image_of_mem _ (Set.mem_iUnion.2 ⟨0, 0, rfl⟩))),
    fun h => (isPeriodic_tilted le_rfl).2.1
      (h.1.subset (Set.mem_image_of_mem _ (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)))⟩
  obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨f2, f3⟩ := (turn_fixed (by norm_num) _).1 hfix
  simp [coe_tilt, InnerProductGeometry.coordRotation_apply, Link.coe_poleCircle_apply] at f2 f3
  nlinarith [sin_sq_add_cos_sq t]

/-- Example. The identity preserves every oriented link. -/
theorem isPreservedBy_refl {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    L.IsPreservedBy (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) _) :=
  isPreservedBy_of_forall one_pos rfl fun i t => ⟨i, t, rfl, 1, one_pos, (one_smul ℝ _).symm⟩

/-- Non-example. The exchange of the two pairs of coordinates carries the great circle
`x₀ = x₁ = 0` to the circle disjoint from it, so it does not preserve it. -/
theorem not_isPreservedBy_exchange : ¬ Link.poleCircle.IsPreservedBy exchange := by
  intro h
  obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1
    (h.1.subset (Set.mem_image_of_mem _ (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have e1 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (v : EuclideanSpace ℝ (Fin 4)) 1) ht
  simp [coe_exchange, Manifold.swapPairs_apply, Link.coe_poleCircle_apply] at e1

/-- The antipodal map of `S³`. -/
def antipode : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv (LinearIsometryEquiv.neg ℝ)
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) _).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 3)
    (LinearIsometryEquiv.neg ℝ).symm).of_le le_top

/-- Only zero is its own negative. -/
theorem eq_zero_of_neg_eq {v : EuclideanSpace ℝ (Fin 4)} (h : -v = v) : v = 0 := by
  refine (smul_eq_zero.1 (show (2 : ℝ) • v = 0 from ?_)).resolve_left two_ne_zero
  rw [two_smul]
  nth_rewrite 1 [← h]
  exact neg_add_cancel v

/-- The antipodal map carries the great circle `x₀ = x₁ = 0` to itself and has order two, but it
fixes no point, so it is no symmetry of a periodic link. -/
theorem not_isPeriodicSymmetry_antipode :
    ¬ Link.IsPeriodicSymmetry 2 Link.poleCircle antipode := by
  rintro ⟨-, -, -, -, ⟨A, -, hfix⟩, -, -, -⟩
  have hx : A 0 0 ∈ {x | antipode x = x} := hfix ▸ Set.mem_iUnion.2 ⟨0, 0, rfl⟩
  have hneg : -(A 0 0 : EuclideanSpace ℝ (Fin 4)) = A 0 0 := congrArg Subtype.val hx
  exact ne_zero_of_mem_unit_sphere (A 0 0) (eq_zero_of_neg_eq hneg)

/-- The height `1` or `-1` of the two circles exchanged by the half turn. -/
def side (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The `i`-th of two circles that the half turn exchanges, run in the direction `e i`. -/
def pairCurve (e : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos t / 2, e i * sin t / 2, side i * (√3 / 2), 0]

theorem hasDerivAt_pairCurve (e : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    HasDerivAt (pairCurve e i) !₂[-sin t / 2, e i * cos t / 2, 0, 0] t := by
  rw [hasDerivAt_euclidean_iff]
  intro j
  fin_cases j <;> simp [pairCurve]
  · exact (hasDerivAt_cos t).div_const 2
  · exact ((hasDerivAt_sin t).const_mul (e i)).div_const 2
  · exact hasDerivAt_const t _
  · exact hasDerivAt_const t _

/-- Two circles that the half turn exchanges, each run in the direction given by a sign. -/
def pairLink (e : Fin 2 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) :
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  Link.ofSphereCurve (pairCurve e)
    (fun i => contDiff_euclidean.2 fun j => by
      fin_cases j <;> simp [pairCurve] <;> fun_prop)
    (fun i t => by
      have h3 : (√3) ^ 2 = 3 := sq_sqrt (by norm_num)
      have hs : side i ^ 2 = 1 := by unfold side; split <;> norm_num
      have he2 : e i ^ 2 = 1 := by rcases he i with h | h <;> rw [h] <;> norm_num
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
      simp [Fin.sum_univ_four, pairCurve]
      nlinarith [sin_sq_add_cos_sq t])
    (fun i t => by simp [pairCurve])
    (fun i t h => by
      rw [(hasDerivAt_pairCurve e i t).deriv] at h
      have h0 : sin t = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
      have h1 : e i * cos t = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
      have hc : cos t = 0 := (mul_eq_zero.1 h1).resolve_left
        (by rcases he i with h | h <;> rw [h] <;> norm_num)
      nlinarith [sin_sq_add_cos_sq t])
    (fun i j s t h => by
      have h2 : side i = side j := by
        simpa [pairCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
      have hij : i = j := by
        fin_cases i <;> fin_cases j <;> simp [side] at h2 ⊢ <;> norm_num at h2
      subst hij
      have h0 : cos s = cos t := by
        simpa [pairCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
      have h1 : e i * sin s = e i * sin t := by
        simpa [pairCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
      have h1' : sin s = sin t :=
        mul_left_cancel₀ (by rcases he i with h | h <;> rw [h] <;> norm_num) h1
      refine ⟨rfl, ?_⟩
      obtain ⟨k, hk⟩ := (cos_eq_one_iff (s - t)).1
        (by rw [cos_sub, h0, h1']; nlinarith [sin_sq_add_cos_sq t])
      exact ⟨k, hk.symm⟩)

@[simp] theorem coe_pairLink (e : Fin 2 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (i : Fin 2) (t : ℝ) :
    (pairLink e he i t : EuclideanSpace ℝ (Fin 4)) = pairCurve e i t :=
  rfl

theorem turn_pairLink {e : Fin 2 → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) (h : e 0 = e 1) (i : Fin 2)
    (t : ℝ) : turn π (pairLink e he i t) = pairLink e he (i + 1) t := by
  refine Subtype.ext ?_
  rw [coe_turn]
  show _ = pairCurve e (i + 1) t
  ext j
  fin_cases i <;> fin_cases j <;> simp [coe_pairLink, pairCurve, side, h]

/-- Example. Two circles exchanged by a half turn have period two, whatever their directions:
only the set of points counts. -/
theorem isPeriodicSymmetry_pair (e : Fin 2 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) :
    Link.IsPeriodicSymmetry 2 (pairLink e he) (turn π) := by
  obtain ⟨h1, h2, h3, h4⟩ := turn_axis (le_refl 2)
  rw [show 2 * π / ((2 : ℕ) : ℝ) = π by push_cast; ring] at h1 h2 h3 h4
  refine ⟨two_pos, preserves_turn _, h1, h2, h3, h4, fun x hx hfix => ?_,
    image_carrier_eq two_pos h1 fun i t => ?_⟩
  · obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    have := ((turn_fixed (by norm_num) _).1 hfix).1
    simp only [coe_pairLink] at this
    fin_cases i <;> simp [pairCurve, side] at this
  · refine Set.mem_iUnion.2 ⟨i + 1, e (i + 1) * e i * t, Subtype.ext ?_⟩
    rw [coe_turn]
    show pairCurve e (i + 1) _ = _
    ext j
    rcases he 0 with h | h <;> rcases he 1 with h' | h' <;> fin_cases i <;> fin_cases j <;>
      simp [coe_pairLink, pairCurve, side, h, h']

/-- Example. Two circles exchanged by a half turn with their directions are preserved by it. -/
theorem isPreservedBy_pair :
    (pairLink (fun _ => 1) fun _ => Or.inl rfl).IsPreservedBy (turn π) := by
  have h1 := (turn_axis (le_refl 2)).1
  rw [show 2 * π / ((2 : ℕ) : ℝ) = π by push_cast; ring] at h1
  refine isPreservedBy_of_forall two_pos h1 fun i t =>
    ⟨i + 1, t, turn_pairLink _ rfl i t, 1, one_pos, ?_⟩
  rw [one_smul, show (fun u => turn π (pairLink (fun _ => 1) (fun _ => Or.inl rfl) i u)) =
    pairLink (fun _ => 1) (fun _ => Or.inl rfl) (i + 1) from
      funext fun u => turn_pairLink _ rfl i u]
  rfl

/-- A half turn that exchanges two circles against their directions is a symmetry of period two
and does not preserve the oriented link. -/
theorem not_isPreservedBy_pair_opposite :
    Link.IsPeriodicSymmetry 2 (pairLink (fun i => side i) fun i => by
      unfold side; split <;> simp) (turn π) ∧
    ¬ (pairLink (fun i => side i) fun i => by
      unfold side; split <;> simp).IsPreservedBy (turn π) := by
  refine ⟨isPeriodicSymmetry_pair _ _, ?_⟩
  rintro ⟨himg, hmap⟩
  obtain ⟨j, s, hpt⟩ := Set.mem_iUnion.1
    (himg.subset (Set.mem_image_of_mem _ (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)))
  replace hpt := hpt.symm
  obtain ⟨r, hr, hv⟩ := hmap 0 0 j s hpt
  set L := pairLink (fun i => side i) (fun i => by unfold side; split <;> simp) with hL
  have hd : ∀ f : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ t,
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) f t →
      deriv (fun u => (f u : EuclideanSpace ℝ (Fin 4))) t =
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          (f t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ)) := by
    intro f t hf
    rw [← fderiv_apply_one_eq_deriv, Manifold.mfderiv_coe_sphere_comp hf]
    rfl
  have e1 := hd (fun u => turn π (L 0 u)) 0
    (((turn π).contMDiff.comp (L.contMDiff 0)).mdifferentiableAt (by simp))
  have e2 := hd (L j) s ((L.contMDiff j).mdifferentiableAt (by simp))
  have e3 : deriv (fun u => (turn π (L 0 u) : EuclideanSpace ℝ (Fin 4))) 0 =
      r • deriv (fun u => (L j u : EuclideanSpace ℝ (Fin 4))) s := by
    rw [e1, e2, hv, hpt]
    exact map_smul _ r _
  have a1 : deriv (fun u => (turn π (L 0 u) : EuclideanSpace ℝ (Fin 4))) 0 =
      !₂[0, 1 / 2, 0, 0] := by
    have hf : (fun u => (turn π (L 0 u) : EuclideanSpace ℝ (Fin 4))) =
        pairCurve (fun _ => 1) 1 := by
      funext u
      rw [coe_turn]
      ext i
      fin_cases i <;> simp [hL, coe_pairLink, pairCurve, side]
    rw [hf, (hasDerivAt_pairCurve _ _ _).deriv]
    ext i
    fin_cases i <;> simp
  have hp := congrArg Subtype.val hpt
  rw [coe_turn] at hp
  have p2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) hp
  have p0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hp
  simp [hL, coe_pairLink, pairCurve] at p2 p0
  have hj : j = 1 := by
    fin_cases j
    · simp [side] at p2
      nlinarith [sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
    · rfl
  subst hj
  rw [a1, show (fun u => (L 1 u : EuclideanSpace ℝ (Fin 4))) = pairCurve (fun i => side i) 1
    from rfl, (hasDerivAt_pairCurve _ _ _).deriv] at e3
  have q1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) e3
  simp [side] at q1
  nlinarith [p0]

/-- The axis of the turns and the great circle of the last two coordinates. -/
def axisPairCurve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if i = 0 then !₂[cos t, sin t, 0, 0] else !₂[0, 0, cos t, sin t]

theorem hasDerivAt_axisPairCurve (i : Fin 2) (t : ℝ) :
    HasDerivAt (axisPairCurve i) (axisPairCurve i (t + π / 2)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [axisPairCurve, cos_add_pi_div_two, sin_add_pi_div_two, hasDerivAt_cos, hasDerivAt_sin,
      hasDerivAt_const]

theorem axisPairCurve_mem (i : Fin 2) (t : ℝ) :
    axisPairCurve i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
  fin_cases i <;> simp [axisPairCurve, Fin.sum_univ_four]

/-- The Hopf link of the two circles. -/
def axisPairLink : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  Link.ofSphereCurve axisPairCurve
    (fun i => contDiff_euclidean.2 fun j => by
      fin_cases i <;> fin_cases j <;> simp [axisPairCurve] <;> fun_prop)
    axisPairCurve_mem
    (fun i t => by fin_cases i <;> simp [axisPairCurve])
    (fun i t h => by
      rw [(hasDerivAt_axisPairCurve i t).deriv] at h
      have := axisPairCurve_mem i (t + π / 2)
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this)
    (fun i j s t h => by
      have e := fun k : Fin 4 => congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v k) h
      have h0 := e 0
      have h1 := e 1
      have h2 := e 2
      have h3 := e 3
      have key : ∀ {x y : ℝ}, cos x = cos y → sin x = sin y → ∃ k : ℤ, k * (2 * π) = x - y :=
        fun {x y} hc hs => (cos_eq_one_iff (x - y)).1
          (by rw [cos_sub, hc, hs]; nlinarith [sin_sq_add_cos_sq y])
      fin_cases i <;> fin_cases j <;> simp [axisPairCurve] at h0 h1 h2 h3
      · obtain ⟨k, hk⟩ := key h0 h1
        exact ⟨rfl, k, hk.symm⟩
      · nlinarith [sin_sq_add_cos_sq s]
      · nlinarith [sin_sq_add_cos_sq t]
      · obtain ⟨k, hk⟩ := key h2 h3
        exact ⟨rfl, k, hk.symm⟩)

theorem coe_axisPairLink (i : Fin 2) (t : ℝ) :
    (axisPairLink i t : EuclideanSpace ℝ (Fin 4)) = axisPairCurve i t :=
  rfl

/-- Non-example. The Hopf link of the axis and a great circle around it is carried to itself by
the half turn and is moved by it, and this is no symmetry of period two: all components have to
avoid the axis. -/
theorem not_isPeriodicSymmetry_axisPair :
    turn π '' axisPairLink.carrier = axisPairLink.carrier ∧
      (∃ x ∈ axisPairLink.carrier, turn π x ≠ x) ∧
      ¬ axisPairLink.IsPeriodicSymmetry 2 (turn π) := by
  have h2 := (turn_axis (le_refl 2)).1
  rw [show 2 * π / ((2 : ℕ) : ℝ) = π by push_cast; ring] at h2
  have hstep : ∀ i t, ∃ s, turn π (axisPairLink i t) = axisPairLink i s := by
    intro i t
    refine ⟨if i = 0 then t else t + π, Subtype.ext ?_⟩
    rw [coe_turn, coe_axisPairLink, coe_axisPairLink]
    ext k
    fin_cases i <;> fin_cases k <;> simp [axisPairCurve]
  refine ⟨image_carrier_eq two_pos h2 fun i t => ?_,
    ⟨axisPairLink 1 0, Set.mem_iUnion.2 ⟨1, 0, rfl⟩, fun h => ?_⟩,
    fun h => h.2.2.2.2.2.2.1 (axisPairLink 0 0) (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)
      ((turn_fixed (by norm_num) _).2 (by simp [coe_axisPairLink, axisPairCurve]))⟩
  · obtain ⟨s, hs⟩ := hstep i t
    exact Set.mem_iUnion.2 ⟨i, s, hs.symm⟩
  · simpa [coe_axisPairLink, axisPairCurve] using ((turn_fixed (by norm_num) _).1 h).1

end PeriodicSanity

end Knot

end
