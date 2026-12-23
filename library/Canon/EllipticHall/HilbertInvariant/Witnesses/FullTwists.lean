/-
Full twists of torus knots in the K-theory of the Hilbert schemes.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.RepresentationExists
import Canon.FurtherNotions.HilbertAction.Sanity

/-!
# Full twists

A full twist takes the torus knot `(n, m)` to `(n, m + n)`.  In the K-theory of the Hilbert schemes
it is the multiplication by the line bundle `O(1)`.

## Main results

* `EllipticHall.HilbertInvariantTests.apply_rayMap_add`: the classes of `(n, m)` and `(n, m + n)`.
* `EllipticHall.HilbertInvariantTests.apply_rayMap_add_mul`: those of `(n, m)` and `(n, m + k n)`.
-/

noncomputable section

namespace EllipticHall.HilbertInvariantTests

open FurtherTheory HallAlgebra MvPolynomial FurtherNotions.HilbertAction FurtherNotions.HilbertActionTests
  SkeinStructure SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- A full twist multiplies the class of a torus knot by the line bundle `O(1)`. -/
theorem apply_rayMap_add {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    (hA : IsGeometricAction q t A) {n : ℕ} {m : ℤ} {x y : Index} (hx : (x : ℤ × ℤ) = (↑n, m))
    (hy : (y : ℤ × ℤ) = (↑n, m + n)) {ι ι' : MvPolynomial ℕ K →ₐ[K] nonnegative q⁻¹ t}
    (hι : IsRayMap (fun k => q ^ k - 1) x ι) (hι' : IsRayMap (fun k => q ^ k - 1) y ι')
    (P : MvPolynomial ℕ K) (μ : YoungDiagram) :
    A (ι' P) (Finsupp.single ⊥ 1) μ =
      (∏ b ∈ μ.cells, q ^ b.2 * t ^ b.1) * A (ι P) (Finsupp.single ⊥ 1) μ := by
  have hqt := hA.independent
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isMacdonaldRepresentation (algebraicIndependent_inv_left hqt)
  obtain ⟨D, hD⟩ := exists_rescaling fun μ => Units.mk0 (∏ b ∈ μ.cells, q ^ b.2 * t ^ b.1)
    (Finset.prod_ne_zero_iff.2 fun b _ =>
      mul_ne_zero (pow_ne_zero _ (hqt.ne_zero 0)) (pow_ne_zero _ (hqt.ne_zero 1)))
  simp only [Units.val_mk0] at hD
  have key : A.comp ι' = ((D.conjAlgEquiv K).toAlgHom.comp A).comp ι :=
    algHom_ext_powerSum fun k hk => by
      have hxk : ((scale x k hk : Index) : ℤ × ℤ) = (((k * n : ℕ) : ℤ), k * m) := by
        simp [scale, hx]
      have hyk : ((scale y k hk : Index) : ℤ × ℤ) =
          (((k * n : ℕ) : ℤ), k * m + ((k * n : ℕ) : ℤ)) := by
        simp [scale, hy, mul_add]
      have hx0 : 0 ≤ ((scale x k hk : Index) : ℤ × ℤ).1 := hxk ▸ Int.natCast_nonneg _
      have hy0 : 0 ≤ ((scale y k hk : Index) : ℤ × ℤ).1 := hyk ▸ Int.natCast_nonneg _
      have e := apply_mul_lineBundle hA (D := D.toLinearMap) hD hx0 hy0 hxk hyk
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rayMap_powerSum hρ.not_root hι hk hx0,
        rayMap_powerSum hρ.not_root hι' hk hy0, map_smul, map_smul]
      refine congrArg _ (LinearMap.ext fun c => ?_)
      simpa using LinearMap.congr_fun e (D.symm c)
  have e0 : D.symm (Finsupp.single ⊥ 1) = Finsupp.single ⊥ 1 := by
    rw [LinearEquiv.symm_apply_eq, hD]
    simp
  refine (DFunLike.congr_fun (LinearMap.congr_fun (AlgHom.congr_fun key P) _) μ).trans ?_
  change D (A (ι P) (D.symm (Finsupp.single ⊥ 1))) μ = _
  rw [e0]
  exact diagonal_apply (D := D.toLinearMap) hD _ μ

/-- Several full twists multiply the class of a torus knot by a power of the line bundle `O(1)`. -/
theorem apply_rayMap_add_mul {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    (hA : IsGeometricAction q t A) {n : ℕ} (hn : 0 < n) {m : ℤ} {x y : Index}
    (hx : (x : ℤ × ℤ) = (↑n, m)) (k : ℤ) (hy : (y : ℤ × ℤ) = (↑n, m + k * n))
    {ι ι' : MvPolynomial ℕ K →ₐ[K] nonnegative q⁻¹ t} (hι : IsRayMap (fun k => q ^ k - 1) x ι)
    (hι' : IsRayMap (fun k => q ^ k - 1) y ι') (P : MvPolynomial ℕ K) (μ : YoungDiagram) :
    A (ι' P) (Finsupp.single ⊥ 1) μ =
      (∏ b ∈ μ.cells, q ^ b.2 * t ^ b.1) ^ k * A (ι P) (Finsupp.single ⊥ 1) μ := by
  have hqt := hA.independent
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isMacdonaldRepresentation (algebraicIndependent_inv_left hqt)
  have hz : ∀ k : ℤ, ((n : ℤ), k) ≠ 0 := fun k h => hn.ne' (by simpa using congrArg Prod.fst h)
  have hw : ∏ b ∈ μ.cells, q ^ b.2 * t ^ b.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ =>
    mul_ne_zero (pow_ne_zero _ (hqt.ne_zero 0)) (pow_ne_zero _ (hqt.ne_zero 1))
  have hmap := fun k : ℤ => existsUnique_isRayMap (t := t) hρ.not_root (fun k => q ^ k - 1)
    ⟨_, hz k⟩ (Int.natCast_nonneg n)
  induction k using Int.induction_on generalizing y ι' with
  | zero =>
    obtain rfl : y = x := Subtype.ext (by rw [hx, hy, zero_mul, add_zero])
    obtain rfl := (existsUnique_isRayMap (t := t) hρ.not_root (fun k => q ^ k - 1) y
      (hx ▸ Int.natCast_nonneg n)).unique hι hι'
    rw [zpow_zero, one_mul]
  | succ k ih =>
    obtain ⟨φ, hφ, -⟩ := hmap (m + k * n)
    rw [apply_rayMap_add hA rfl (hy.trans (by ring_nf)) hφ hι', ih rfl hφ, ← mul_assoc,
      zpow_add_one₀ hw, mul_comm (_ ^ _)]
  | pred k ih =>
    obtain ⟨φ, hφ, -⟩ := hmap (m + -k * n)
    refine mul_left_cancel₀ hw ?_
    rw [← apply_rayMap_add hA hy (by ring_nf) hι' hφ, ih rfl hφ, ← mul_assoc, ← zpow_one_add₀ hw,
      add_sub_cancel]

end EllipticHall.HilbertInvariantTests

end
