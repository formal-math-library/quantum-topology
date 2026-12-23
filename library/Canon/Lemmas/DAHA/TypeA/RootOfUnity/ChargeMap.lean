/-
The matrices of SU(N) and the operators on the space of the torus.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.ChargeVectors

/-!
# The theories of `SU(N)` and of `GL_N`

## Main results

* `DAHA.TypeA.exists_torus_units`: the Fourier transform and the twist as units.
* `DAHA.TypeA.fourier_chargeMap`: the matrix `S` of `SU(N)` and the Fourier transform.
* `DAHA.TypeA.twist_chargeMap`: the matrix `T` of `SU(N)` and the twist.
-/

noncomputable section

open MvPolynomial Finset

namespace DAHA.TypeA

/-! ### The two theories -/

section Comparison

variable {n k β : ℕ} {r v z : ℂˣ} {B : Finset YoungDiagram} {M : B → symmetricLaurent ℂ n}

/-- **The Fourier transform and the twist as units**, with their conjugations. -/
theorem exists_torus_units (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
    {E : (Fin (n + 1) → ZMod (k + β * (n + 1))) → Laurent ℂ n}
    (hE : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (E p)) :
    ∃ (F W : Module.End ℂ (TorusSpace n r v)) (S T : (Module.End ℂ (TorusSpace n r v))ˣ),
      InducesOnTorus (fourierMap (r ^ 2) v β E) F ∧
      InducesOnTorus (twistMap (r ^ 2) v (r ^ (1 - ((k + β * (n + 1) : ℕ) : ℤ))) β E) W ∧
      S.val = (pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β) : ℂ)⁻¹ • F ∧
      T.val = ((r ^ (∑ j : Fin (n + 1), (β : ℤ) * ((n : ℤ) - j) * (k + β + β * j)) : ℂˣ) : ℂ) • W ∧
      ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A,
        (ActsOnTorusSpace H A →
          ActsOnTorusSpace (tauWord n r v sigmaWord H) (S.val * A * (S⁻¹).val)) ∧
        (ActsOnTorusSpace (scaleHom (r ^ (k + β))⁻¹ 1 H) A →
          ActsOnTorusSpace (tauWord n r v (FreeGroup.of 1) H) ((T⁻¹).val * A * T.val)) := by
  classical
  have hq := hL.isPrimitiveRoot_sq
  have hc := pointWeight_rhoPoint_ne_zero (K := ℂ) hL.lt_order hq
  have hunit : ∀ {c : ℂ} {X : Module.End ℂ (TorusSpace n r v)}, c ≠ 0 → IsUnit X →
      ∃ S : (Module.End ℂ (TorusSpace n r v))ˣ, S.val = c • X := fun {c X} hc hX => by
    obtain ⟨X, rfl⟩ := hX
    exact ⟨Units.map (algebraMap ℂ (Module.End ℂ (TorusSpace n r v))).toMonoidHom
      (Units.mk0 c hc) * X, (Algebra.smul_def _ _).symm⟩
  obtain ⟨F, hF⟩ := exists_fourier_unit hL.beta_pos hL.lt_order hq hL.sq_root hE
  obtain ⟨W, hW⟩ := exists_twist_induces hL.beta_pos hL.lt_order hq hL.sq_root hE
    (r ^ (1 - ((k + β * (n + 1) : ℕ) : ℤ)))
  have hWunit : IsUnit W := by
    have := finiteDimensional_torusSpace hL.beta_pos hL.lt_order hq hL.sq_root hE
    obtain ⟨e, he⟩ := exists_torusEquiv hL.beta_pos hL.lt_order hq hL.sq_root hE
    have hinj : Function.Injective W := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨g, hg, hWf⟩ := hW f
      refine e.injective (funext fun S => ?_)
      obtain ⟨p, hp, hpS⟩ := mem_image.1 S.2
      replace hp := (mem_filter.1 hp).2
      obtain rfl : S = ⟨univ.image p, image_mem_admissibleSets hp⟩ := Subtype.ext hpS.symm
      have h := pointCoefficient_twistMap hL.beta_pos hL.lt_order hq hL.sq_root hE hg hp
      rw [← he, ← he, ← hWf, hx, map_zero, Pi.zero_apply, eq_comm, mul_eq_zero] at h
      rw [map_zero, Pi.zero_apply]
      exact h.resolve_left (prod_ne_zero_iff.2 fun j _ => Units.ne_zero _)
    exact (Module.End.isUnit_iff W).2 ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  obtain ⟨S, hS⟩ := hunit (inv_ne_zero hc) F.isUnit
  obtain ⟨T, hT⟩ := hunit (Units.ne_zero
    (r ^ (∑ j : Fin (n + 1), (β : ℤ) * ((n : ℤ) - j) * (k + β + β * j)))) hWunit
  have hc' : (r * r ^ (k + β))⁻¹ =
      (r ^ 2)⁻¹ * r ^ (1 - ((k + β * (n + 1) : ℕ) : ℤ)) * v ^ n := by
    rw [hL.root_eq, ← pow_mul, ← pow_succ', ← zpow_natCast r, ← zpow_natCast r 2,
      ← zpow_natCast r (β * n), ← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add]
    congr 1
    push_cast
    ring
  exact ⟨F.val, W, S, T, hF, hW, hS, hT, fun H hH A =>
    ⟨actsOnTorusSpace_sigma hL.beta_pos hL.lt_order hq hL.sq_root hE hF hS hH, fun hA =>
      actsOnTorusSpace_tauMinus hL.beta_pos hL.lt_order hq hL.sq_root hE
        (gaussian_periodic_sub _ r) hc' hW hT hH (by rwa [mul_inv, mul_inv_cancel_left])⟩⟩

/-- The value at `t^(-ρ)` on the space of the torus. -/
theorem exists_torus_evaluation (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))] :
    ∃ ε : TorusSpace n r v →ₗ[ℂ] ℂ, ∀ f : symmetricLaurent ℂ n,
      ε (Submodule.Quotient.mk f) = evalRho v (f : Laurent ℂ n) := by
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  have hq := hL.isPrimitiveRoot_sq
  refine ⟨(evaluationKernel n r v).liftQ ((evalRho v).toLinearMap ∘ₗ
    (symmetricLaurent ℂ n).val.toLinearMap) fun f hf => ?_, fun f => rfl⟩
  rw [mem_evaluationKernel_iff hL.beta_pos hL.lt_order hq hL.sq_root hE] at hf
  have h := hf _ (isAdmissiblePoint_rhoPoint hL.lt_order)
  rwa [evalPoint_rhoPoint hq.pow_eq_one hL.sq_root] at h

/-- The vectors of one charge for all coefficients. -/
def chargeMap (r v : ℂˣ) (M : B → symmetricLaurent ℂ n) (s : ℤ) :
    (B → ℂ) →ₗ[ℂ] TorusSpace n r v :=
  Fintype.linearCombination ℂ fun i => chargeVector r v M i s

/-- The value at a basis vector. -/
theorem chargeMap_single [DecidableEq B] (s : ℤ) (i : B) :
    chargeMap r v M s (Pi.single i 1) = chargeVector r v M i s := by
  rw [chargeMap, Fintype.linearCombination_apply_single, one_smul]

end Comparison

section Comparison

variable {n k β : ℕ} {r v z : ℂˣ} {B : Finset YoungDiagram} {M : B → symmetricLaurent ℂ n}
  (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
  (hB : ∀ i : YoungDiagram, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
  (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n))

include hL hB hM in
/-- A charge separates the diagrams of its residue. -/
theorem apply_eq_zero_of_chargeMap {w : B → ℂ} {i : B} (h : chargeMap r v M i.1.card w = 0) :
    w i = 0 := by
  classical
  have hB' := fun i : B => (hB i).1 i.2
  have hq := hL.isPrimitiveRoot_sq
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨e, he⟩ := exists_torusEquiv hL.beta_pos hL.lt_order hq hL.sq_root hE
  obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_chargePoint hL hB' i i.1.card
  set S : {S // S ∈ admissibleSets n (k + β * (n + 1)) β} := ⟨_, image_mem_admissibleSets hσ⟩
  have hi : HasCharge n (k + β * (n + 1)) β S.1 i.1 i.1.card := by
    refine ⟨by simp, (?_ : _ = univ.image (_ ∘ σ))⟩
    rw [← image_image, image_univ_of_surjective σ.surjective]
  have h1 := congrFun (congrArg e h) S
  rw [chargeMap, Fintype.linearCombination_apply, map_sum, Finset.sum_apply,
    sum_eq_single i (fun j _ hj => ?_) (by simp), map_smul, Pi.smul_apply,
    coordinate_chargeVector hL hB' hM he, if_pos hi, map_zero, Pi.zero_apply, smul_eq_mul,
    mul_eq_zero] at h1
  · exact h1.resolve_right ((hM i).isPointEigenvector hL ((hB' i).1.trans n.le_succ)
      ((hB' i).2.trans (Nat.le_add_left _ _))).2.1
  · rw [map_smul, Pi.smul_apply, coordinate_chargeVector hL hB' hM he,
      if_neg fun h' => hj (Subtype.ext (h'.unique hL.beta_pos rfl (hB' j) (hB' i) hi)), smul_zero]

include hL hB hM in
/-- The vectors of a charge are periodic. -/
theorem chargeMap_add (s : ℤ) :
    chargeMap r v M (s + ((n + 1) * (k + β * (n + 1)) : ℕ)) = chargeMap r v M s := by
  classical
  have hB' := fun i : B => (hB i).1 i.2
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨e, he⟩ := exists_torusEquiv hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE
  rw [chargeMap, chargeMap]
  congr 1
  refine funext fun i => e.injective (funext fun S => ?_)
  have h := HasCharge.add_mul (n := n) (M := k + β * (n + 1)) (β := β) (S := S.1) (i := i.1)
    (s := s) 1
  rw [coordinate_chargeVector hL hB' hM he, coordinate_chargeVector hL hB' hM he]
  refine if_congr ?_ rfl rfl
  rw [← h]
  push_cast
  rw [mul_one]

variable (hz : z ^ (n + 1) = r) (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1))))
  (hn : 1 ≤ n)
  {E : (Fin (n + 1) → ZMod (k + β * (n + 1))) → Laurent ℂ n}
  (hE : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (E p))

include hL hB hM hz hζ hn hE in
/-- **The matrix `S` of `SU(N)` and the Fourier transform.** -/
theorem fourier_chargeMap {F S : Module.End ℂ (TorusSpace n r v)}
    (hF : InducesOnTorus (fourierMap (r ^ 2) v β E) F)
    (hS : S = (pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β) : ℂ)⁻¹ • F)
    {X : Matrix B B ℂ} (hX : ∀ i j, X i j = refinedSMatrix hM (Or.inr hz) 1 i j /
      macdonaldNormRatio n β (r ^ 2) i.1) (s : ℤ) (w : B → ℂ) :
    ((n + 1 : ℕ) : ℂ) • S (chargeMap r v M s w) =
      ∑ s' ∈ range ((n + 1) * (k + β * (n + 1))),
        ((z ^ (2 * s' * s) : ℂˣ) : ℂ) • chargeMap r v M s' (X.mulVec w) := by
  classical
  have hB' := fun i : B => (hB i).1 i.2
  have hq := hL.isPrimitiveRoot_sq
  have hc := pointWeight_rhoPoint_ne_zero (K := ℂ) hL.lt_order hq
  obtain ⟨e, he⟩ := exists_torusEquiv hL.beta_pos hL.lt_order hq hL.sq_root hE
  suffices h : ((n + 1 : ℕ) : ℂ) • S ∘ₗ chargeMap r v M s =
      ∑ s' ∈ range ((n + 1) * (k + β * (n + 1))),
        ((z ^ (2 * s' * s) : ℂˣ) : ℂ) • chargeMap r v M s' ∘ₗ X.mulVecLin by
    simpa using LinearMap.congr_fun h w
  refine (Pi.basisFun ℂ B).ext fun j => ?_
  have h1 := fourier_chargeVector hL hB' hM he hz hζ hB hn hE hF j s
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply, Pi.basisFun_apply,
    chargeMap_single, hS, smul_comm (_ : ℂ) (pointWeight _ _ _ : ℂ)⁻¹, h1, smul_sum]
  refine sum_congr rfl fun s' _ => ?_
  rw [chargeMap, Fintype.linearCombination_apply, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_comm, smul_smul _ (_ * _ : ℂ), inv_mul_cancel_left₀ hc, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, hX, refinedSMatrix, Units.val_one, one_mul]

include hL hB hM hz hE in
/-- **The matrix `T` of `SU(N)` and the twist.** -/
theorem twist_chargeMap {W T : Module.End ℂ (TorusSpace n r v)}
    (hW : InducesOnTorus (twistMap (r ^ 2) v (r ^ (1 - ((k + β * (n + 1) : ℕ) : ℤ))) β E) W)
    (hT : T = ((r ^ (∑ j : Fin (n + 1), (β : ℤ) * ((n : ℤ) - j) * (k + β + β * j)) : ℂˣ) : ℂ) • W)
    (s : ℤ) (w : B → ℂ) :
    T (chargeMap r v M s w) = ((z ^ s ^ 2 * (r ^ (k + β)) ^ (-s) : ℂˣ) : ℂ) •
      chargeMap r v M s ((refinedTMatrix hM (Or.inr hz) 1).mulVec w) := by
  classical
  have hB' := fun i : B => (hB i).1 i.2
  suffices h : T ∘ₗ chargeMap r v M s = ((z ^ s ^ 2 * (r ^ (k + β)) ^ (-s) : ℂˣ) : ℂ) •
      chargeMap r v M s ∘ₗ (refinedTMatrix hM (Or.inr hz) 1).mulVecLin by
    simpa using LinearMap.congr_fun h w
  refine (Pi.basisFun ℂ B).ext fun j => ?_
  have h1 := twist_chargeVector hL hB' hM hE hz hW j s
  have h2 : (refinedTMatrix hM (Or.inr hz) 1).mulVec (Pi.single j 1) =
      ((weightEigenvalue n r v z j : ℂˣ) : ℂ) • Pi.single j (1 : ℂ) := by
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, refinedTMatrix, Matrix.diagonal_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [h, one_mul, weightEigenvalue]
    · rfl
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Pi.basisFun_apply, chargeMap_single, hT,
    h1, Matrix.mulVecLin_apply, h2, map_smul]
  rw [smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← zpow_add,
    add_neg_cancel, zpow_zero, one_mul]

end Comparison

end DAHA.TypeA

end
