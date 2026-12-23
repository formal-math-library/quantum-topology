/-
Semisimple cohomological field theories: rank one, idempotents and the Euler class.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT

/-!
# Semisimple theories

## Main results

* `UnitalCohFT.pairing_mul_unit`: `η(u · w, 1) = η(u, w)`.
* `UnitalCohFT.isSemisimple_of_finrank_eq_one`: a theory of rank one is semisimple.
* `UnitalCohFT.exists_idempotents_of_isSemisimple`: the idempotents of a semisimple theory are
  orthogonal, their squares `θ i` are not zero and the Euler class is `∑ θ i⁻¹ • P i`, which
  has an inverse.
-/

noncomputable section

open DirectSum AlgebraicTopology

namespace UnitalCohFT

variable {M : ModuliIntersectionData.{1}} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (F : UnitalCohFT M V) [PathConnectedSpace (M.space 0 3)]

/-- The number `Ω_{0,3}(u, w, 1)` is `η(u, w)`. -/
theorem threePoint_unit (u w : V) : F.threePoint ![u, w, F.unit] = F.pairing u w := by
  have h1 : ∀ p : M.space 0 3,
      ComplexCohomology.valueAt p (1 : ComplexCohomology (M.space 0 3)) = 1 := fun p => by
    show singularCohomologyZeroEquiv ℂ (M.space 0 3) ℂ
      (DirectSum.component ℂ ℕ (singularCohomologyB ℂ (M.space 0 3) ℂ) 0
        (1 : ComplexCohomology (M.space 0 3))) (ZerothHomotopy.mk p) = 1
    erw [DirectSum.component.lof_self]
    rfl
  rw [threePoint, dif_pos ‹_›, LinearMap.compMultilinearMap_apply, F.omega_three, map_smul, h1,
    smul_eq_mul, mul_one]

omit [PathConnectedSpace (M.space 0 3)] in
/-- Pairing with the product gives the three-point number. -/
theorem pairing_mul_eq (u w x : V) : F.pairing (F.mul u w) x = F.threePoint ![u, w, x] := by
  have e : Function.update ![u, w, (0 : V)] (Fin.last 2) x = ![u, w, x] := by
    funext i; fin_cases i <;> simp [Function.update]
  rw [mul, LinearMap.BilinForm.apply_toDual_symm_apply, MultilinearMap.toLinearMap_apply, e]

/-- `η(u · w, 1) = η(u, w)`. -/
theorem pairing_mul_unit (u w : V) : F.pairing (F.mul u w) F.unit = F.pairing u w := by
  rw [pairing_mul_eq, threePoint_unit]

omit [PathConnectedSpace (M.space 0 3)] in
/-- The product is linear in its second factor. -/
theorem mul_smul_right (c : ℂ) (u w : V) : F.mul u (c • w) = c • F.mul u w := by
  refine (F.pairing.toDual F.pairing_nondegenerate).injective (LinearMap.ext fun x => ?_)
  show F.pairing (F.mul u (c • w)) x = F.pairing (c • F.mul u w) x
  rw [map_smul, LinearMap.smul_apply, pairing_mul_eq, pairing_mul_eq, smul_eq_mul]
  have e : ∀ y, ![u, y, x] = Function.update ![u, w, x] 1 y := fun y => by
    funext i; fin_cases i <;> simp [Function.update]
  rw [e (c • w), MultilinearMap.map_update_smul, smul_eq_mul, ← e]

omit [PathConnectedSpace (M.space 0 3)] in
/-- The product is linear in its first factor. -/
theorem mul_smul_left (c : ℂ) (u w : V) : F.mul (c • u) w = c • F.mul u w := by
  refine (F.pairing.toDual F.pairing_nondegenerate).injective (LinearMap.ext fun x => ?_)
  show F.pairing (F.mul (c • u) w) x = F.pairing (c • F.mul u w) x
  rw [map_smul, LinearMap.smul_apply, pairing_mul_eq, pairing_mul_eq, smul_eq_mul]
  have e : ∀ y, ![y, w, x] = Function.update ![u, w, x] 0 y := fun y => by
    funext i; fin_cases i <;> simp [Function.update]
  rw [e (c • u), MultilinearMap.map_update_smul, smul_eq_mul, ← e]

/-- **A theory of rank one is semisimple.** -/
theorem isSemisimple_of_finrank_eq_one (hV : Module.finrank ℂ V = 1) : F.IsSemisimple := by
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 hV
  have hvv : F.pairing v v ≠ 0 := fun h => hv (F.pairing_nondegenerate.1 v fun y => by
    obtain ⟨c, rfl⟩ := hspan y
    rw [map_smul, h, smul_zero])
  have hu : F.unit ≠ 0 := fun h => by
    have := F.pairing_mul_unit v v
    rw [h, map_zero] at this
    exact hvv this.symm
  have hs : ∀ y : V, ∃ c : ℂ, c • F.unit = y := (finrank_eq_one_iff_of_nonzero' _ hu).1 hV
  have huu : F.pairing F.unit F.unit ≠ 0 := fun h => hu (F.pairing_nondegenerate.1 _ fun y => by
    obtain ⟨c, rfl⟩ := hs y
    rw [map_smul, h, smul_zero])
  have h1 : F.mul F.unit F.unit = F.unit := by
    obtain ⟨c, hc⟩ := hs (F.mul F.unit F.unit)
    have := F.pairing_mul_unit F.unit F.unit
    rw [← hc, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    rw [← hc, mul_left_eq_self₀.1 this |>.resolve_right huu, one_smul]
  let b : Module.Basis (Fin 1) ℂ V := FiniteDimensional.basisSingleton (Fin 1) hV F.unit hu
  refine ⟨b.equivFun.trans (LinearEquiv.funCongrLeft ℂ ℂ (finCongr hV)), fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨c, rfl⟩ := hs y
  have hb : b.equivFun F.unit = fun _ => 1 := by
    funext i
    conv_lhs => rw [show F.unit = b i by simp [b]]
    simp
  rw [mul_smul_left, mul_smul_right, h1, smul_smul]
  funext i
  simp only [LinearEquiv.trans_apply, map_smul, hb, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The idempotents of a semisimple theory**: they are orthogonal for the pairing, the numbers
`θ i = η(P i, P i)` are not zero, and the Euler class `∑ P i · θ i⁻¹ P i` is invertible. -/
theorem exists_idempotents_of_isSemisimple (h : F.IsSemisimple) :
    ∃ P : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
      (∀ i j, F.mul (P i) (P j) = if i = j then P i else 0) ∧
      (∀ i j, i ≠ j → F.pairing (P i) (P j) = 0) ∧
      (∀ i, F.pairing (P i) (P i) ≠ 0) ∧
      ∃ w, F.mul (∑ i, F.mul (P i) ((F.pairing (P i) (P i))⁻¹ • P i)) w = ∑ i, P i := by
  obtain ⟨e, he⟩ := h
  set P : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V := Module.Basis.ofEquivFun e with hP
  have hPe : ∀ i, e (P i) = Pi.single i 1 := fun i => by
    simp [hP, Module.Basis.coe_ofEquivFun]
  have hmul : ∀ i j, F.mul (P i) (P j) = if i = j then P i else 0 := fun i j => by
    apply e.injective
    rw [he, hPe, hPe]
    split_ifs with hij
    · subst hij
      rw [hPe, ← Pi.single_mul, one_mul]
    · rw [map_zero]
      funext k
      rcases eq_or_ne k i with rfl | hk <;> simp [*]
  have horth : ∀ i j, i ≠ j → F.pairing (P i) (P j) = 0 := fun i j hij => by
    rw [← pairing_mul_unit, hmul, if_neg hij, map_zero, LinearMap.zero_apply]
  have hθ : ∀ i, F.pairing (P i) (P i) ≠ 0 := fun i h0 => P.ne_zero i
    (F.pairing_nondegenerate.1 (P i) fun y => by
      rw [← P.sum_repr y, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul]
      rcases eq_or_ne i j with rfl | hij
      · rw [h0, smul_zero]
      · rw [horth i j hij, smul_zero])
  refine ⟨P, hmul, horth, hθ, ∑ i, F.pairing (P i) (P i) • P i, e.injective ?_⟩
  simp only [he, map_sum, map_smul, hPe]
  funext k
  simp [Finset.sum_apply, Pi.single_apply, hθ k]

end UnitalCohFT
