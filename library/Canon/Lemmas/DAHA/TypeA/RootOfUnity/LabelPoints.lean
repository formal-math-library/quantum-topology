/-
Macdonald polynomials with full columns at the points of the space of the torus.
-/
import Canon.DAHA.TypeA.RefinedChernSimons
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Level
import Canon.Lemmas.DAHA.TypeA.Stable.TorusExistence

/-!
# Labels with full columns

A Macdonald polynomial times a power of `X_1 ⋯ X_N` is an eigenvector at the point of its partition
moved by the power.  Its degree is the number of boxes, so the value at the weight of `SU(N)` of a
label is the value at its point, up to a power of `z`.

## Main definitions

* `DAHA.TypeA.fullColumn`: the product `X_1 ⋯ X_N`.

## Main results

* `DAHA.TypeA.IsPointEigenvector.leadingProd_pow_mul`: the eigenvector at the moved point.
* `DAHA.TypeA.valueAtWeight_of_mem_degreePart`: the values at the weights.
* `DAHA.TypeA.valueAtWeight_vacuum`: the values at the weight of the vacuum.
* `DAHA.TypeA.pointCoefficient_fullColumn_pow_mul`: the coordinates in the space of the torus.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

/-- A power with a sum as exponent. -/
theorem zpow_sum_eq_prod {G ι : Type*} [CommGroup G] (c : G) (s : Finset ι) (a : ι → ℤ) :
    c ^ ∑ j ∈ s, a j = ∏ j ∈ s, c ^ a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj, zpow_add, ih]

section Values

variable {K : Type*} [Field K] {n M β : ℕ}

/-- The product of all variables moves the point of an eigenvector by `-1`. -/
theorem IsPointEigenvector.leadingProd_mul [NeZero M] {q v : Kˣ} (hq : q ^ M = 1)
    {p : Fin (n + 1) → ZMod M} {Q : Laurent K n} (h : IsPointEigenvector q v p Q) :
    IsPointEigenvector q v (fun j => p j - 1) (leadingProd K n (n + 1) * Q) := by
  refine ⟨fun i => by rw [map_mul, h.1, simpleSwap_leadingProd_all],
    by rw [map_mul, evalRho_leadingProd_all, one_mul]; exact h.2.1, fun b hb => ?_⟩
  rw [polynomialRep_yLaurent_leadingProd_mul,
    h.2.2 _ fun i => by rw [simpleSwap_degreeTwist, hb], mul_smul_comm]
  refine congrArg (· • _) (DFunLike.congr_fun (f := (evalPoint _).comp (degreeTwist q))
    (laurent_algHom_ext fun j => ?_) b)
  have h1 : q ^ (-1 : ZMod M).val = q⁻¹ := by
    rw [← zpow_neg_one, ← pow_val_eq_zpow hq, Int.cast_neg, Int.cast_one]
  rw [AlgHom.comp_apply, degreeTwist_mon, map_smul, evalPoint_mon_eps, evalPoint_mon_eps,
    pointCoord, pointCoord, sub_eq_add_neg, pow_val_add hq, h1, smul_eq_mul, ← Units.val_mul,
    mul_comm (q ^ _) q⁻¹, mul_left_comm]
  simp [eps]

/-- Full columns move the point of an eigenvector. -/
theorem IsPointEigenvector.leadingProd_pow_mul [NeZero M] {q v : Kˣ} (hq : q ^ M = 1)
    {p : Fin (n + 1) → ZMod M} {Q : Laurent K n} (h : IsPointEigenvector q v p Q) (s : ℕ) :
    IsPointEigenvector q v (fun j => p j - (s : ZMod M)) (leadingProd K n (n + 1) ^ s * Q) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    have := ih.leadingProd_mul hq
    simp only [sub_sub, ← Nat.cast_succ] at this
    rwa [pow_succ', mul_assoc]

/-- A factor of all coordinates on a homogeneous polynomial. -/
theorem evalPoint_mul_of_mem_degreePart (c : Kˣ) (x : Fin (n + 1) → Kˣ) {f : Laurent K n} {d : ℤ}
    (hf : f ∈ degreePart K n d) :
    evalPoint (fun j => c * x j) f = ((c ^ d : Kˣ) : K) * evalPoint x f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, ha, rfl⟩ := hf
    rw [evalPoint_mon, evalPoint_mon, ← Units.val_mul, ← Set.mem_ofPred_eq.mp ha,
      zpow_sum_eq_prod, ← prod_mul_distrib]
    simp only [mul_zpow]
  | zero => simp
  | add f g _ _ hf hg => rw [map_add, map_add, hf, hg, mul_add]
  | smul c f _ hf => rw [map_smul, map_smul, hf, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- Inverted variables have the values at the inverse point. -/
theorem evalPoint_invertVars_inv (x : Fin (n + 1) → Kˣ) (f : Laurent K n) :
    evalPoint x (invertVars f) = evalPoint (fun j => (x j)⁻¹) f := by
  refine DFunLike.congr_fun (f := (evalPoint x).comp invertVars.toAlgHom)
    (laurent_algHom_ext fun j => ?_) f
  show evalPoint x (invertVars (mon (eps j))) = _
  rw [invertVars_mon, evalPoint_mon, evalPoint_mon]
  simp

/-- The value of a homogeneous polynomial in the inverse variables at a moved point. -/
theorem evalPoint_invertVars_sub [NeZero M] {q v : Kˣ} (hq : q ^ M = 1) (p : Fin (n + 1) → ZMod M)
    (s : ℕ) {f : Laurent K n} {d : ℤ} (hf : f ∈ degreePart K n d) :
    evalPoint (pointCoord q v fun j => p j - (s : ZMod M)) (invertVars f) =
      ((q ^ (s * d) : Kˣ) : K) * evalPoint (pointCoord q v p) (invertVars f) := by
  have h1 : q ^ (-(s : ZMod M)).val = (q ^ s)⁻¹ := by
    rw [← zpow_natCast q s, ← zpow_neg, ← pow_val_eq_zpow hq, Int.cast_neg, Int.cast_natCast]
  rw [evalPoint_invertVars_inv, evalPoint_invertVars_inv, zpow_mul, zpow_natCast,
    ← evalPoint_mul_of_mem_degreePart _ _ hf]
  congr 2
  funext j
  rw [pointCoord, pointCoord, sub_eq_add_neg, pow_val_add hq, h1]
  simp [mul_comm, mul_left_comm]

variable (K n) in
/-- The product of all variables, the polynomial of a full column. -/
def fullColumn : symmetricLaurent K n :=
  ⟨leadingProd K n (n + 1), mem_symmetricLaurent.2 simpleSwap_leadingProd_all⟩

end Values

variable {n k β : ℕ} {r v z : ℂˣ}

/-- A specialised Macdonald polynomial has at most `N` rows. -/
theorem IsMacdonaldSpecialization.colLen_le {μ : YoungDiagram} {Q : Laurent ℂ n}
    (h : IsMacdonaldSpecialization r v μ Q) : μ.colLen 0 ≤ n + 1 := by
  obtain ⟨R, V, G, -, -, hG, -⟩ := h
  exact hG.length_le

/-- A specialised Macdonald polynomial is homogeneous. -/
theorem IsMacdonaldSpecialization.mem_degreePart {μ : YoungDiagram} {Q : Laurent ℂ n}
    (h : IsMacdonaldSpecialization r v μ Q) : Q ∈ degreePart ℂ n μ.card := by
  obtain ⟨R, V, G, -, -, hG, hv⟩ := h
  refine mem_degreePart_of_coeff fun a ha => ?_
  have h0 : G.coeff a ≠ 0 := (hv a).ne_zero ha
  rw [(hG.triangular a h0).2.2, partialSum, YoungDiagram.card_eq_sum hG.length_le, Nat.cast_sum]

/-- The value at the weight of the vacuum is that at `t^(-ρ)` for symmetric polynomials. -/
theorem valueAtWeight_vacuum {f : Laurent ℂ n} (hf : ∀ i, simpleSwap i f = f) :
    valueAtWeight r v z ⊥ f = evalRho v f := by
  have h0 : ∀ j, (⊥ : YoungDiagram).rowLen j = 0 := fun j => by simp [YoungDiagram.rowLen]
  have h2 : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  refine algHom_apply_eq_of_symmetric hf Fin.revPerm fun j => ?_
  show evalPoint _ (mon (eps j)) = _
  rw [evalPoint_mon_eps]
  have h1 : (n : ℤ) - 2 * (j : ℕ) = 2 * ((Fin.revPerm j : Fin (n + 1)) : ℕ) - n := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  simp [evalRho, mon, rhoScalar, eps, h0, h1, h2, Pi.single_apply, -Fin.revPerm_apply]

section Points

variable [NeZero (k + β * (n + 1))] (hL : IsRefinedLevel n k β r v)
include hL

/-- The weight of a label as a point. -/
theorem weight_coord_eq (i : YoungDiagram) (j : Fin (n + 1)) :
    r ^ (2 * i.rowLen j) * v ^ ((n : ℤ) - 2 * j) / z ^ (2 * i.card) = (z ^ (2 * i.card))⁻¹ *
      (pointCoord (r ^ 2) v (partitionPoint n (k + β * (n + 1)) β i) j)⁻¹ := by
  rw [pointCoord, partitionPoint, pow_val_eq_zpow hL.isPrimitiveRoot_sq.pow_eq_one, div_eq_inv_mul,
    hL.root_eq]
  congr 1
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_neg]
  congr 1
  push_cast
  ring

/-- The value at the weight of a label is that at its point, up to a power of `z`. -/
theorem valueAtWeight_of_mem_degreePart (i : YoungDiagram) {f : Laurent ℂ n} {d : ℤ}
    (hf : f ∈ degreePart ℂ n d) :
    valueAtWeight r v z i f = ((z ^ (-(2 * i.card * d)) : ℂˣ) : ℂ) *
      evalPoint (pointCoord (r ^ 2) v (partitionPoint n (k + β * (n + 1)) β i)) (invertVars f) := by
  have h : valueAtWeight r v z i f = evalPoint (fun j => (z ^ (2 * i.card))⁻¹ *
      (pointCoord (r ^ 2) v (partitionPoint n (k + β * (n + 1)) β i) j)⁻¹) f := by
    simp only [← weight_coord_eq hL]
    rfl
  rw [h, evalPoint_mul_of_mem_degreePart _ _ hf, evalPoint_invertVars_inv]
  congr 2
  rw [← zpow_natCast, ← zpow_neg, ← zpow_mul]
  congr 1
  push_cast
  ring

/-- The point of a label with `s` full columns is admissible in some order. -/
theorem exists_perm_isAdmissiblePoint_sub {i : YoungDiagram} (hgap : i.rowLen 0 ≤ i.rowLen n + k)
    (s : ℕ) : ∃ σ : Equiv.Perm (Fin (n + 1)), IsAdmissiblePoint β
      ((fun j => partitionPoint n (k + β * (n + 1)) β i j - (s : ZMod (k + β * (n + 1)))) ∘ σ) := by
  obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_partitionPoint hL.lt_order (μ := i) (by omega)
  exact ⟨σ, fun a b hab => by simpa using hσ a b hab⟩

/-- The residues of a partition are different. -/
theorem partitionPoint_injective {μ : YoungDiagram} (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) :
    Function.Injective (partitionPoint n (k + β * (n + 1)) β μ) := by
  obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_partitionPoint hL.lt_order (μ := μ) (by omega)
  simpa [Function.comp_assoc] using (hσ.injective hL.beta_pos).comp σ.symm.injective

/-- The residues of a partition determine its number of boxes modulo `k + β N`. -/
theorem card_eq_of_residues {μ i : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1)
    (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) (hi : i.colLen 0 ≤ n + 1)
    (hgap' : i.rowLen 0 ≤ i.rowLen n + k) {s : ℕ}
    (h : (univ.image fun j => partitionPoint n (k + β * (n + 1)) β i j -
        (s : ZMod (k + β * (n + 1)))) = univ.image (partitionPoint n (k + β * (n + 1)) β μ)) :
    ((i.card + s * (n + 1) : ℕ) : ZMod (k + β * (n + 1))) = μ.card := by
  have h1 := congrArg (fun S => ∑ a ∈ S, a) h
  beta_reduce at h1
  rw [sum_image fun a _ b _ hab => partitionPoint_injective hL hgap' (sub_left_injective hab),
    sum_image fun a _ b _ hab => partitionPoint_injective hL hgap hab] at h1
  rw [YoungDiagram.card_eq_sum hi, YoungDiagram.card_eq_sum hμ, ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  simp only [partitionPoint, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1 ⊢
  linear_combination -h1

/-- The value of the product of all inverse variables at the point of a partition. -/
theorem evalPoint_invertVars_leadingProd {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1) :
    evalPoint (pointCoord (r ^ 2) v (partitionPoint n (k + β * (n + 1)) β μ))
      (invertVars (leadingProd ℂ n (n + 1))) = (((r ^ 2) ^ μ.card : ℂˣ) : ℂ) := by
  have h1 : rhoScalar v (-fun _ : Fin (n + 1) => (1 : ℤ)) = 1 := by
    have h := evalRho_leadingProd_all (n := n) v
    rw [leadingProd_all_eq_mon] at h
    have h' : rhoScalar v (fun _ : Fin (n + 1) => (1 : ℤ)) = 1 :=
      Units.ext (by simpa [evalRho, mon] using h)
    rw [← inv_eq_one, ← h', rhoScalar, rhoScalar, ← zpow_neg]
    simp
  rw [evalPoint_partitionPoint hL.isPrimitiveRoot_sq.pow_eq_one hL.sq_root, leadingProd_all_eq_mon,
    invertVars_mon, spectralEval_mon, spectralScalar, h1, mul_one, YoungDiagram.card_eq_sum hμ,
    ← Fin.sum_univ_eq_sum_range, ← zpow_natCast (r ^ 2)]
  congr 2
  simp

/-- The weight of a set does not change when the residues are moved. -/
theorem setWeight_sub {i : YoungDiagram} (hgap : i.rowLen 0 ≤ i.rowLen n + k) (s : ℕ) :
    setWeight (r ^ 2) β n (univ.image fun j => partitionPoint n (k + β * (n + 1)) β i j -
        (s : ZMod (k + β * (n + 1)))) =
      setWeight (r ^ 2) β n (univ.image (partitionPoint n (k + β * (n + 1)) β i)) := by
  obtain ⟨C, hC⟩ := exists_setWeight_eq hL.isPrimitiveRoot_sq hL.beta_pos
    (show β < k + β * (n + 1) by have := hL.level_pos; nlinarith) n
  obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_partitionPoint hL.lt_order (μ := i) (by omega)
  have hd : ∀ a b, a ≠ b → β ≤ (partitionPoint n (k + β * (n + 1)) β i b -
      partitionPoint n (k + β * (n + 1)) β i a).val := fun a b hab => by
    simpa using hσ.le_val_sub (a := σ.symm a) (b := σ.symm b) (by simpa using hab)
  have h0 := hC (fun j => (β : ℤ) * (j : ℕ) - i.rowLen j) hd
  have h1 := hC (fun j => (β : ℤ) * (j : ℕ) - i.rowLen j - s) fun a b hab => by
    have := hd a b hab
    simp only [partitionPoint] at this
    simpa using this
  simp only [sub_sub_sub_cancel_right] at h1
  rw [show partitionPoint n (k + β * (n + 1)) β i = fun j : Fin (n + 1) =>
    (((β : ℤ) * (j : ℕ) - i.rowLen j : ℤ) : ZMod (k + β * (n + 1))) from rfl, h0, ← h1]
  simp

/-- The weight of the set of residues of a label with full columns. -/
theorem setWeight_label {i : YoungDiagram} (hi : i.colLen 0 ≤ n + 1)
    (hgap : i.rowLen 0 ≤ i.rowLen n + k) {P : Laurent ℂ n} (hP : IsMacdonaldSpecialization r v i P)
    (s : ℕ) :
    setWeight (r ^ 2) β n (univ.image fun j => partitionPoint n (k + β * (n + 1)) β i j -
        (s : ZMod (k + β * (n + 1)))) =
      pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β) *
        (evalRho v P ^ 2 / macdonaldNormRatio n β (r ^ 2) i) := by
  obtain ⟨P', hP', hv, -, hw⟩ := exists_isMacdonaldSpecialization hL hi hgap
  obtain rfl := hP.unique hP'
  rw [setWeight_sub hL hgap, ← div_mul_cancel₀ (setWeight _ _ _ _) hv.2.1, hw]
  ring

/-- The coordinates of a Macdonald polynomial with `s` full columns. -/
theorem pointCoefficient_fullColumn_pow_mul {i : YoungDiagram} (hi : i.colLen 0 ≤ n + 1)
    (hgap : i.rowLen 0 ≤ i.rowLen n + k) {Q : symmetricLaurent ℂ n}
    (hQ : IsMacdonaldSpecialization r v i (Q : Laurent ℂ n)) (s : ℕ)
    (S : {S // S ∈ admissibleSets n (k + β * (n + 1)) β}) :
    pointCoefficient r v β (k + β * (n + 1)) (fullColumn ℂ n ^ s * Q) S =
      if (univ.image fun j => partitionPoint n (k + β * (n + 1)) β i j -
        (s : ZMod (k + β * (n + 1)))) = S.1 then evalRho v (Q : Laurent ℂ n) else 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_sub hL hgap s
  have h := ((hQ.isPointEigenvector hL hi hgap).leadingProd_pow_mul
    hL.isPrimitiveRoot_sq.pow_eq_one s).comp_perm σ
  rw [IsPointEigenvector.pointCoefficient_eq hL.beta_pos hL.isPrimitiveRoot_sq hσ
    (Q := fullColumn ℂ n ^ s * Q) (by simpa [fullColumn] using h)]
  have h1 : evalRho v ((fullColumn ℂ n ^ s * Q : symmetricLaurent ℂ n) : Laurent ℂ n) =
      evalRho v (Q : Laurent ℂ n) := by
    simp [fullColumn, evalRho_leadingProd_all]
  rw [Pi.smul_apply, h1, Pi.single_apply]
  simp only [Subtype.ext_iff, ← image_image, image_univ_equiv, smul_eq_mul, mul_ite, mul_one,
    mul_zero, eq_comm]

end Points

end DAHA.TypeA

end
