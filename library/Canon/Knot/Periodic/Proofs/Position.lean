/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Periodic
import Canon.Bridge.Proofs.Kirby.SphereDiffeo
import Canon.Lemmas.Knot.RotationSymmetryLift
import Canon.Lemmas.Knot.StereographicParallel

/-!
# A periodic link in the position invariant under a rotation

A periodic symmetry is, in suitable coordinates of the sphere, a rotation of the standard sphere.
An orientation-preserving change of coordinates moves the link by an isotopy, and the
stereographic chart turns the rotation of the sphere into the rotation about the vertical axis.

## Main results

* `Knot.Link.isRotationInvariant_of_multiple`: invariance under a multiple of the angle `2π / p`
  prime to `p` is invariance under `2π / p`.
* `Knot.Link.IsPeriodicSymmetry.exists_rotationInvariant`: a link of prime period is isotopic to a
  rotation invariant one.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot

/-- Rotations about the vertical axis compose. -/
theorem rotZ_rotZ_eq_add (a b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotZ a (rotZ b x) = rotZ (a + b) x := by
  refine eq_of_horiz_eq ?_ (by rw [rotZ_apply_two, rotZ_apply_two, rotZ_apply_two])
  rw [horiz_rotZ, horiz_rotZ, horiz_rotZ, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- A rotation by whole turns is the identity. -/
theorem rotZ_add_int_turns (a : ℝ) (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotZ (a + k * (2 * Real.pi)) x = rotZ a x := by
  refine eq_of_horiz_eq ?_ (by rw [rotZ_apply_two, rotZ_apply_two])
  rw [horiz_rotZ, horiz_rotZ]
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc (k : ℂ) _ Complex.I, Complex.exp_int_mul_two_pi_mul_I,
    mul_one]

/-- The stereographic chart turns the rotation about the vertical axis into the rotation of the
sphere in the first two coordinates. -/
theorem fourTurnBy_stereoInv (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fourTurnBy θ (stereoInv x : EuclideanSpace ℝ (Fin 4)) = stereoInv (rotZ θ x) := by
  have hn : ‖rotZ θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_three, norm_sq_eq_sum_three, rotZ_apply_zero, rotZ_apply_one,
      rotZ_apply_two]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  rw [stereoInv_apply, stereoInv_apply, hn]
  ext i
  fin_cases i <;> simp [fourTurnBy, rotZ_apply_zero, rotZ_apply_one, rotZ_apply_two] <;> ring

namespace Link

variable {n p : ℕ}

/-- Invariance under the rotation by `2πk / p`, `k` prime to `p`, is invariance under the
rotation by `2π / p`. -/
theorem isRotationInvariant_of_multiple (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hp : 1 < p) {k : ℕ} (hk : k.Coprime p) (hoff : ∀ i t, ¬ IsOnAxis (L i t))
    (h : ∀ i t, ∃ (j : Fin n) (s : ℝ), Knot.rotZ (2 * Real.pi * k / p) (L i t) = L j s ∧
      ∃ r : ℝ, 0 < r ∧
        Knot.rotZ (2 * Real.pi * k / p) (deriv (L i) t) = r • deriv (L j) s) :
    L.IsRotationInvariant p := by
  have hmul : ∀ (c : ℕ) i t, ∃ (j : Fin n) (s : ℝ),
      Knot.rotZ (c * (2 * Real.pi * k / p)) (L i t) = L j s ∧ ∃ r : ℝ, 0 < r ∧
        Knot.rotZ (c * (2 * Real.pi * k / p)) (deriv (L i) t) = r • deriv (L j) s := by
    intro c
    induction c with
    | zero =>
      exact fun i t => ⟨i, t, by simp [Knot.rotZ_zero], 1, one_pos, by simp [Knot.rotZ_zero]⟩
    | succ c ih =>
      intro i t
      obtain ⟨j, s, hs, r, hr, hd⟩ := ih i t
      obtain ⟨j', s', hs', r', hr', hd'⟩ := h j s
      refine ⟨j', s', ?_, r * r', mul_pos hr hr', ?_⟩
      · rw [Nat.cast_succ, add_mul, one_mul, add_comm, ← rotZ_rotZ_eq_add, hs, hs']
      · rw [Nat.cast_succ, add_mul, one_mul, add_comm, ← rotZ_rotZ_eq_add, hd, map_smul, hd',
          smul_smul]
  obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hk hp
  have hdm := Nat.div_add_mod (k * c) p
  rw [hc] at hdm
  have hdmR : (k : ℝ) * c = p * ((k * c / p : ℕ) : ℝ) + 1 := by exact_mod_cast hdm.symm
  have hang : (c : ℝ) * (2 * Real.pi * k / p) =
      2 * Real.pi / p + ((k * c / p : ℕ) : ℤ) * (2 * Real.pi) := by
    rw [Int.cast_natCast]
    field_simp
    linear_combination hdmR
  refine ⟨hp, hoff, fun i t => ?_⟩
  obtain ⟨j, s, hs, r, hr, hd⟩ := hmul c i t
  rw [hang, rotZ_add_int_turns] at hs hd
  refine ⟨j, s, hs, r, hr, ?_⟩
  rw [← hd]
  exact (((Knot.rotZ (2 * Real.pi / p)).hasFDerivAt.comp_hasDerivAt t
    (((L.contDiff i).differentiable (by simp) t).hasDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => axisTurnBy_eq_rotZ p _)).deriv

/-- **Every oriented link of prime period, its orientation kept by the symmetry, is isotopic to
a rotation invariant one.** -/
theorem IsPeriodicSymmetry.exists_rotationInvariant (hp : p.Prime)
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hh : L.IsPeriodicSymmetry p h) (hpres : L.IsPreservedBy h) :
    ∃ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L₁.IsRotationInvariant p ∧ L.IsotopicB L₁.toSphere := by
  obtain ⟨-, -, -, -, -, ⟨Φ, k, hor, hk, hconj⟩, hoff, -⟩ := hh
  have hmove : ∀ i t, ∃ (j : Fin n) (s : ℝ), h (L i t) = L j s ∧ ∃ r : ℝ, 0 < r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => h (L i u)) t (1 : ℝ) =
        r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L j) s (1 : ℝ) := by
    intro i t
    obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1
      (hpres.1.subset (Set.mem_image_of_mem h (Set.mem_iUnion.2 ⟨i, t, rfl⟩)))
    exact ⟨j, s, hs.symm, hpres.2 i t j s hs.symm⟩
  set θ : ℝ := 2 * Real.pi * k / p with hθ
  have hfix : ∀ i t, ¬ ((Φ (L i t) : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧
      (Φ (L i t) : EuclideanSpace ℝ (Fin 4)) 1 = 0) := by
    rintro i t ⟨h0, h1⟩
    refine hoff (L i t) (Set.mem_iUnion.2 ⟨i, t, rfl⟩) (Φ.injective (Subtype.ext ?_))
    change (Φ (h (L i t)) : EuclideanSpace ℝ (Fin 4)) = Φ (L i t)
    rw [hconj]
    ext a
    fin_cases a <;> simp [fourTurnBy, h0, h1]
  obtain ⟨L₁, hL₁, -⟩ := exists_toSphere_eq (L.mapDiffeo Φ) fun i t he => hfix i t <| by
    have he' := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) he
    simp only [mapDiffeo_apply] at he'
    rw [he']
    simp [spherePole]
  have happ : ∀ i t, stereoInv (L₁ i t) = Φ (L i t) := fun i t => by
    rw [← toSphere_apply, hL₁, mapDiffeo_apply]
  have hax : ∀ i t, ¬ IsOnAxis (L₁ i t) := by
    rintro i t ⟨h0, h1⟩
    refine hfix i t ?_
    rw [← happ, stereoInv_apply]
    simp [h0, h1]
  refine ⟨L₁, isRotationInvariant_of_multiple L₁ hp.one_lt hk hax fun i t => ?_,
    hL₁ ▸ (isotopicB_mapDiffeo_sphere L Φ hor).symm⟩
  obtain ⟨j, s, hjs, r, hr, hd⟩ := hmove i t
  have hfun : ∀ u, Φ (h (L i u)) = stereoInv (Knot.rotZ θ (L₁ i u)) := fun u => Subtype.ext (by
    rw [hconj, ← happ, fourTurnBy_stereoInv])
  have hpt : Knot.rotZ θ (L₁ i t) = L₁ j s :=
    stereoInv_injective (by rw [← hfun, hjs, happ])
  refine ⟨j, s, hpt, r, hr, ?_⟩
  have hstereo : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ), DifferentiableAt ℝ γ u →
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => stereoInv (γ x)) u (1 : ℝ) =
        mfderiv (𝓡 3) (𝓡 3) stereoInv (γ u) (deriv γ u) := by
    intro γ u hγ
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (I'' := 𝓡 3) (f := γ) (g := stereoInv) u
      (contMDiff_stereoInv.mdifferentiable (by simp) _)
      (mdifferentiableAt_iff_differentiableAt.2 hγ)
    rw [show (fun x => stereoInv (γ x)) = stereoInv ∘ γ from rfl, hc, mfderiv_eq_fderiv]
    rfl
  have hΦd : ∀ (γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (u : ℝ),
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ u →
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => Φ (γ x)) u (1 : ℝ) =
        mfderiv (𝓡 3) (𝓡 3) Φ (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)) := by
    intro γ u hγ
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (I'' := 𝓡 3) (f := γ) (g := Φ) u
      (Φ.mdifferentiable (by simp) _) hγ
    rw [show (fun x => Φ (γ x)) = Φ ∘ γ from rfl, hc]
    rfl
  have hLd : ∀ i u, DifferentiableAt ℝ (L₁ i) u := fun i u =>
    (L₁.contDiff i).differentiable (by simp) u
  have e1 := hstereo (fun u => Knot.rotZ θ (L₁ i u)) t
    ((Knot.rotZ θ).differentiableAt.comp t (hLd i t))
  have e2 := hstereo (L₁ j) s (hLd j s)
  rw [show (fun x => stereoInv (Knot.rotZ θ (L₁ i x))) = fun x => Φ (h (L i x)) from
      funext fun u => (hfun u).symm] at e1
  replace e1 := (hΦd (fun x => h (L i x)) t ((h.mdifferentiable (by simp) _).comp t
    ((L.contMDiff i).mdifferentiable (by simp) t))).symm.trans e1
  have kS : ∀ (x y : EuclideanSpace ℝ (Fin 3)), x = y → ∀ v,
      mfderiv (𝓡 3) (𝓡 3) stereoInv x v = mfderiv (𝓡 3) (𝓡 3) stereoInv y v := by
    rintro x y rfl v
    rfl
  have kΦ : ∀ (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), x = y →
      ∀ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) (𝓡 3) Φ x v = mfderiv (𝓡 3) (𝓡 3) Φ y v := by
    rintro x y rfl v
    rfl
  have hder : deriv (fun u => Knot.rotZ θ (L₁ i u)) t = Knot.rotZ θ (deriv (L₁ i) t) :=
    ((Knot.rotZ θ).hasFDerivAt.comp_hasDerivAt t (hLd i t).hasDerivAt).deriv
  rw [show (fun x => stereoInv (L₁ j x)) = fun x => Φ (L j x) from funext (happ j)] at e2
  replace e2 := (hΦd (L j) s ((L.contMDiff j).mdifferentiable (by simp) s)).symm.trans e2
  refine mfderiv_stereoInv_injective (L₁ j s) ?_
  refine (((kS _ _ hpt _).symm.trans ((congrArg _ hder.symm).trans e1.symm)).trans
    ((congrArg _ hd).trans ((kΦ _ _ hjs _).trans ?_)))
  refine (map_smul _ r _).trans ((congrArg (r • ·) e2).trans (map_smul _ r _).symm)

end Link

end Knot
