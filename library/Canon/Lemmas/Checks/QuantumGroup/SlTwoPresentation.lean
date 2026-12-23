import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.RootLattice
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The presentation of `U_q(𝔰𝔩₂)`

The quantum group of the Cartan datum of `𝔰𝔩₂` on its root lattice is the algebra with the
generators `E`, `F` and an invertible `K`, and with the three relations `K E K⁻¹ = q² E`,
`K F K⁻¹ = q⁻² F` and `E F - F E = (K - K⁻¹) / (q - q⁻¹)`: there is exactly one algebra map to an
algebra with given values at the generators if the values satisfy the relations, and none if they
do not.
-/

namespace QuantumGroup.Checks.SlTwoPresentation

open Finsupp
open RootDatum (rootLattice)
open CartanDatum (slTwo)

variable {k : Type*} [Field k] (q : kˣ)

/-- The pairing of `n α` with the simple root `α` is `2 n`. -/
theorem pairing_eq (i : Fin 1) (μ : Fin 1 →₀ ℤ) :
    LatticeDatum.pairing (rootLattice slTwo) i μ = 2 * μ 0 := by
  have h : CartanMatrix.A 1 0 0 = 2 := congrFun (CartanMatrix.A_diag 1) 0
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨n, rfl⟩ : ∃ n, μ = single 0 n := ⟨μ 0, by ext; simp⟩
  simp [RootDatum.rootLattice, LatticeDatum.pairing, LatticeDatum.mk, CartanDatum.slTwo,
    CartanDatum.typeA, CartanDatum.ofSymm, h, mul_comm]

/-- The relation `x y x⁻¹ = c y` for all powers of `x`. -/
theorem zpow_mul_eq {B : Type*} [Ring B] [Algebra k B] {e : B} {t : Bˣ} {c : kˣ}
    (h : t * e * (t⁻¹ : Bˣ) = (c : k) • e) (n : ℤ) :
    ((t ^ n : Bˣ) : B) * e = ((c ^ n : kˣ) : k) • (e * (t ^ n : Bˣ)) := by
  let s : Bˣ := Units.map (algebraMap k B : k →* B) c
  have hs : Commute s t := Units.ext (Algebra.commutes _ _)
  have h' : SemiconjBy e t (s⁻¹ * t : Bˣ) := by
    rw [SemiconjBy, Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq,
      (Units.mul_inv_eq_iff_eq_mul t).1 h, Algebra.smul_def, ← mul_assoc]
    rfl
  have hn : e * (t ^ n : Bˣ) = ((s ^ n)⁻¹ : Bˣ) * ((t ^ n : Bˣ) * e) := by
    rw [← mul_assoc, ← Units.val_mul, ← inv_zpow, ← hs.inv_left.mul_zpow]
    exact h'.units_zpow_right n
  rw [hn, Algebra.smul_def, show algebraMap k B (c ^ n : kˣ) = (s ^ n : Bˣ) by
    rw [← map_zpow]; rfl, Units.mul_inv_cancel_left]

/-- **The presentation of `U_q(𝔰𝔩₂)`.**  Elements `e`, `f` and an invertible element `t` of an
algebra are the values of an algebra map at `E`, `F`, `K`, and of only one, if and only if they
satisfy the three relations. -/
theorem existsUnique_algHom_iff {B : Type*} [Ring B] [Algebra k B] (e f : B) (t : Bˣ) :
    (∃! φ : Uq k q (rootLattice slTwo) →ₐ[k] B,
      φ (Uq.E k q _ 0) = e ∧ φ (Uq.F k q _ 0) = f ∧ φ (Uq.K k q _ (single 0 1)) = t) ↔
      t * e * (t⁻¹ : Bˣ) = ((q ^ 2 : kˣ) : k) • e ∧
        t * f * (t⁻¹ : Bˣ) = (((q ^ 2)⁻¹ : kˣ) : k) • f ∧
        e * f - f * e = ((q : k) - (q⁻¹ : kˣ))⁻¹ • ((t : B) - (t⁻¹ : Bˣ)) := by
  have hd : CartanDatum.slTwo.d (0 : Fin 1) = 1 := rfl
  have hroot : LatticeDatum.root (rootLattice slTwo) 0 = single 0 1 := rfl
  constructor
  · rintro ⟨φ, ⟨rfl, rfl, ht⟩, -⟩
    have ht' : φ (Uq.K k q _ (-single 0 1)) = (t⁻¹ : Bˣ) := by
      rw [← Units.mul_right_inj t, ← ht, ← map_mul, Uq.K_mul_K_neg, map_one, ht, Units.mul_inv]
    refine ⟨?_, ?_, ?_⟩
    · rw [← ht, ← ht', ← map_mul, Uq.K_mul_E, map_smul, smul_mul_assoc, ← map_mul, mul_assoc,
        Uq.K_mul_K_neg, mul_one, pairing_eq]
      simp
    · rw [← ht, ← ht', ← map_mul, Uq.K_mul_F, map_smul, smul_mul_assoc, ← map_mul, mul_assoc,
        Uq.K_mul_K_neg, mul_one, pairing_eq]
      simp
    · have h := congrArg φ (Uq.E_mul_F_sub (k := k) (q := q) (R := rootLattice slTwo) 0)
      rw [hd, pow_one, hroot, map_smul, map_sub, map_sub, map_mul, map_mul, ht, ht'] at h
      exact h
  · rintro ⟨he, hf, hef⟩
    have hK (μ : Fin 1 →₀ ℤ) (φ : Uq k q (rootLattice slTwo) →ₐ[k] B)
        (h : φ (Uq.K k q _ (single 0 1)) = t) : φ (Uq.K k q _ μ) = (t ^ μ 0 : Bˣ) := by
      let ψ : Multiplicative ℤ →* B :=
        { toFun n := φ (Uq.K k q _ (single 0 n.toAdd))
          map_one' := by simp [Uq.K_zero]
          map_mul' m n := by simp [← map_mul, Uq.K_mul_K] }
      have hψ : ψ = (Units.coeHom B).comp (zpowersHom Bˣ t) :=
        MonoidHom.ext_mint (by simpa [ψ] using h)
      have h' := DFunLike.congr_fun hψ (.ofAdd (μ 0))
      rwa [show φ (Uq.K k q _ μ) = ψ (.ofAdd (μ 0)) by
        refine congrArg (fun ν => φ (Uq.K k q _ ν)) ?_
        ext
        simp]
    refine ⟨Uq.lift (fun _ => e) (fun _ => f) (fun μ => (t ^ μ 0 : Bˣ)) (by simp)
      (fun μ ν => by simp [zpow_add]) (fun μ i => ?_) (fun μ i => ?_) (fun i => ?_)
      (fun i j h => absurd (Subsingleton.elim i j) h)
      (fun i j h => absurd (Subsingleton.elim i j) h)
      (fun i j h => absurd (Subsingleton.elim i j) h), ⟨by simp, by simp, by simp⟩,
      fun φ hφ => Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_⟩
    · rw [pairing_eq, zpow_mul_eq he, ← zpow_natCast q 2, ← zpow_mul]
      rfl
    · rw [pairing_eq, zpow_mul_eq hf, ← zpow_natCast q 2, ← zpow_neg, ← zpow_mul]
      simp
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [hd, pow_one, hroot]
      simpa using hef
    · rw [Uq.lift_E, Subsingleton.elim i 0, hφ.1]
    · rw [Uq.lift_F, Subsingleton.elim i 0, hφ.2.1]
    · rw [Uq.lift_K, hK μ φ hφ.2.2]

end QuantumGroup.Checks.SlTwoPresentation
