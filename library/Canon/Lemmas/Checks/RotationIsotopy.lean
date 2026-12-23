/-
Equivariant isotopy of links in a symmetric position is deformation through diffeomorphisms of
space that commute with the rotation.
-/
import Canon.Lemmas.Checks.RotationIsotopy.EquivariantExtension
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.RotationIsotopicEquiv
import Canon.Lemmas.Knot.RotationSymmetryLift

/-!
# Equivariant isotopy of periodic links

`Knot.Link.RotationIsotopic` asks for a smooth family of links each of which the rotation carries
to itself; the changes of parameter may depend on the time, so nothing says at first that the
deformation commutes with the rotation.  It does, up to the parameters: the family is followed by
diffeomorphisms of space that commute with the rotation, and conversely.

## Main results

* `Checks.RotationIsotopy.rotationIsotopic_of_reparam`: the parameters do not matter.
* `Checks.RotationIsotopy.rotationIsotopic_iff`: equivariant isotopy and commuting deformations.
-/

open Set Function
open scoped Manifold ContDiff

namespace Checks.RotationIsotopy

open Knot

variable {n p : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The links of a symmetric position do not depend on the parameters. -/
theorem isRotationInvariant_iff_of_reparam {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, Differentiable ℝ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t) (hsurj : ∀ i, Surjective (φ i))
    (h : ∀ i t, L' i t = L i (φ i t)) : L'.IsRotationInvariant p ↔ L.IsRotationInvariant p := by
  have hd : ∀ i t, deriv (L' i) t = deriv (φ i) t • deriv (L i) (φ i t) := fun i t => by
    rw [show L' i = L i ∘ φ i from funext (h i)]
    exact (((L.contDiff i).differentiable (by simp) _).hasDerivAt.scomp t
      (hφ i t).hasDerivAt).deriv
  have hd' : ∀ i t, deriv (fun u => axisTurnBy p (L' i u)) t =
      deriv (φ i) t • deriv (fun u => axisTurnBy p (L i u)) (φ i t) := fun i t => by
    have h1 : Differentiable ℝ fun u => axisTurnBy p (L i u) :=
      ((rotZ (2 * Real.pi / p)).contDiff.comp (L.contDiff i)).differentiable (n := ∞) (by simp)
    rw [show (fun u => axisTurnBy p (L' i u)) = (fun u => axisTurnBy p (L i u)) ∘ φ i from
      funext fun u => congrArg _ (h i u)]
    exact ((h1 _).hasDerivAt.scomp t (hφ i t).hasDerivAt).deriv
  refine and_congr Iff.rfl (and_congr ⟨fun h0 i t => ?_, fun h0 i t => h i t ▸ h0 i _⟩
    ⟨fun h1 i t => ?_, fun h1 i t => ?_⟩)
  · obtain ⟨t, rfl⟩ := hsurj i t
    exact h i t ▸ h0 i t
  · obtain ⟨t, rfl⟩ := hsurj i t
    obtain ⟨j, s, hs, r, hr, hrs⟩ := h1 i t
    refine ⟨j, φ j s, by rw [← h, ← h, hs], (deriv (φ i) t)⁻¹ * (r * deriv (φ j) s),
      mul_pos (inv_pos.2 (hpos i t)) (mul_pos hr (hpos j s)), ?_⟩
    rw [hd', hd] at hrs
    rw [mul_smul, mul_smul, ← hrs, inv_smul_smul₀ (hpos i t).ne']
  · obtain ⟨j, s, hs, r, hr, hrs⟩ := h1 i (φ i t)
    obtain ⟨s, rfl⟩ := hsurj j s
    refine ⟨j, s, by rw [h, h, hs], deriv (φ i) t * (r * (deriv (φ j) s)⁻¹),
      mul_pos (hpos i t) (mul_pos hr (inv_pos.2 (hpos j s))), ?_⟩
    rw [hd', hd, hrs, mul_smul, mul_smul, inv_smul_smul₀ (hpos j s).ne']

/-- Invariant links that differ by the parameters are equivariantly isotopic. -/
theorem rotationIsotopic_of_reparam (hL : L.IsRotationInvariant p) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (h : ∀ i t, L' i t = L i (φ i t)) : L.RotationIsotopic p L' := by
  let χ : ℝ → Fin n → ℝ → ℝ := fun u i t =>
    (1 - Real.smoothTransition u) * t + Real.smoothTransition u * φ i t
  have hχ : ∀ u i, ContDiff ℝ ∞ (χ u i) := fun u i =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hφ i))
  have hχpos : ∀ u i t, 0 < deriv (χ u i) t := fun u i t => by
    have hd : HasDerivAt (χ u i)
        ((1 - Real.smoothTransition u) * 1 + Real.smoothTransition u * deriv (φ i) t) t :=
      ((hasDerivAt_id t).const_mul _).add
        (((hφ i).differentiable (by simp) t).hasDerivAt.const_mul _)
    rw [hd.deriv, mul_one]
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases h1.lt_or_eq with h | h
    · linarith [mul_nonneg h0 (hpos i t).le]
    · simp [h, hpos i t]
  have hχper : ∀ u i t, χ u i (t + 2 * Real.pi) = χ u i t + 2 * Real.pi := fun u i t => by
    simp only [χ, hper]
    ring
  refine ⟨fun u => L.reparam (χ u) (hχ u) (hχpos u) (hχper u), fun i => ?_, ?_, ?_, fun u => ?_⟩
  · refine Link.contMDiff_prod_iff_contDiff.2 ((L.contDiff i).comp ?_)
    have hη : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hη).mul contDiff_snd).add (hη.mul ((hφ i).comp contDiff_snd))
  · ext i t
    simp [χ]
  · ext i t
    simp [χ, h]
  · exact (isRotationInvariant_iff_of_reparam (fun i => (hχ u i).differentiable (by simp))
      (hχpos u) (fun i => surjective_of_add_period (hχ u i).continuous one_ne_zero
        (by simpa using hχper u i)) fun _ _ => rfl).2 hL

/-- The points that the rotation fixes are those of the axis. -/
theorem axisTurnBy_eq_iff (hp : 1 < p) (x : EuclideanSpace ℝ (Fin 3)) :
    axisTurnBy p x = x ↔ IsOnAxis x := by
  have h0 : IsOnAxis x ↔ horiz x = 0 := by rw [← not_iff_not, ← horiz_ne_zero_iff]
  rw [h0, axisTurnBy_eq_rotZ]
  constructor
  · intro h
    have h1 := congrArg horiz h
    rw [horiz_rotZ] at h1
    exact (mul_left_eq_self₀.1 h1).resolve_left (exp_two_pi_div_ne_one hp)
  · intro h
    exact eq_of_horiz_eq (by rw [horiz_rotZ, h, mul_zero]) (rotZ_apply_two _ _)

/-- Diffeomorphisms that commute with the rotation keep symmetric positions. -/
theorem isRotationInvariant_mapDiffeo (hL : L.IsRotationInvariant p)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hΦ : ∀ x, Φ (axisTurnBy p x) = axisTurnBy p (Φ x)) :
    (L.mapDiffeo Φ).IsRotationInvariant p := by
  have hd : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t}, DifferentiableAt ℝ f t →
      deriv (fun u => Φ (f u)) t = fderiv ℝ Φ (f t) (deriv f t) := fun {f t} hf =>
    (((contMDiff_iff_contDiff.1 Φ.contMDiff).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      t hf.hasDerivAt).deriv
  refine ⟨hL.1, fun i t h => hL.2.1 i t ?_, fun i t => ?_⟩
  · rw [← axisTurnBy_eq_iff hL.1] at h ⊢
    exact Φ.injective ((hΦ _).trans h)
  · obtain ⟨j, s, hs, r, hr, hrs⟩ := hL.2.2 i t
    refine ⟨j, s, by rw [Link.mapDiffeo_apply, ← hΦ, hs, Link.mapDiffeo_apply], r, hr, ?_⟩
    have h1 : DifferentiableAt ℝ (fun u => axisTurnBy p (L i u)) t :=
      ((rotZ (2 * Real.pi / p)).contDiff.comp (L.contDiff i)).differentiable (n := ∞) (by simp) t
    rw [show (fun u => axisTurnBy p (L.mapDiffeo Φ i u)) = fun u => Φ (axisTurnBy p (L i u)) from
      funext fun u => (hΦ _).symm, hd h1, hrs, map_smul, hs]
    exact congrArg (r • ·) (hd ((L.contDiff j).differentiable (by simp) s)).symm

/-- **Equivariant isotopy is deformation that commutes with the rotation.**  Two links are
equivariantly isotopic exactly when the first is invariant and an isotopy of space through
diffeomorphisms that commute with the rotation carries it to the second, up to the parameters. -/
theorem rotationIsotopic_iff : L.RotationIsotopic p L' ↔ L.IsRotationInvariant p ∧
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => ψ q.1 q.2) ∧ (∀ x, ψ 0 x = x) ∧
      (∀ u x, ψ u (axisTurnBy p x) = axisTurnBy p (ψ u x)) ∧
      ∃ φ : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (φ i)) ∧ (∀ i t, 0 < deriv (φ i) t) ∧
        (∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) ∧
        ∀ i t, ψ 1 (L i t) = L' i (φ i t) := by
  constructor
  · rintro ⟨F, hF, rfl, rfl, hFp⟩
    have hp := (hFp 0).1
    let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearEquiv.equivOfInverse (rotZ (2 * Real.pi / p)) (rotZ (-(2 * Real.pi / p)))
        (rotZ_neg_rotZ _) fun x => by
          have h := rotZ_neg_rotZ (-(2 * Real.pi / p)) x
          rwa [neg_neg] at h
    have hAk : ∀ (k : ℕ) x, (A ^ k) x = (rotZ (2 * Real.pi / p))^[k] x := fun k => by
      induction k with
      | zero => exact fun x => rfl
      | succ k ih =>
        intro x
        rw [iterate_succ_apply, ← ih, pow_succ]
        rfl
    have hAp : A ^ p = 1 := by
      refine ContinuousLinearEquiv.ext (funext fun x => ?_)
      obtain ⟨h1, h2⟩ := horiz_rotZ_iterate (2 * Real.pi / p) p x
      rw [exp_two_pi_div_pow (Nat.zero_lt_of_lt hp).ne', one_mul] at h1
      rw [hAk]
      exact eq_of_horiz_eq h1 h2
    obtain ⟨θ, θi, hθ, hθi, hli, hri, h0, hA, φ, hφ⟩ := exists_commuting hF A
      (Nat.zero_lt_of_lt hp).ne' hAp fun u i t => by
        obtain ⟨j, s, hs, r, hr, hrs⟩ := (hFp u).2.2 i t
        refine ⟨j, s, r, hr, hs, hrs ▸ ?_⟩
        exact ((rotZ (2 * Real.pi / p)).hasFDerivAt.comp_hasDerivAt t
          (((F u).contDiff i).differentiable (by simp) t).hasDerivAt).deriv.symm
    exact ⟨hFp 0, fun u => ⟨⟨θ u, θi u, hli u, hri u⟩,
      (hθ.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
      (hθi.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩, hθ, h0, hA, φ, hφ⟩
  · rintro ⟨hL, ψ, hψ, h0, hψp, φ, hφ, hpos, hper, h1⟩
    have hinv := fun u => isRotationInvariant_mapDiffeo hL (ψ u) (hψp u)
    have hL' : L'.IsRotationInvariant p :=
      (isRotationInvariant_iff_of_reparam (fun i => (hφ i).differentiable (by simp)) hpos
        (fun i => surjective_of_add_period (hφ i).continuous one_ne_zero (by simpa using hper i))
        h1).1 (hinv 1)
    refine Link.RotationIsotopic.trans (L' := L.mapDiffeo (ψ 1)) ⟨fun u => L.mapDiffeo (ψ u),
      fun i => Link.contMDiff_prod_iff_contDiff.2 (hψ.comp (contDiff_fst.prodMk
        ((L.contDiff i).comp contDiff_snd))), Link.ext fun i t => h0 _, rfl, hinv⟩
      (rotationIsotopic_of_reparam hL' hφ hpos hper h1).symm

end Checks.RotationIsotopy
