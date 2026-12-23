/-
Type D structures of parallel copies of a cyclic word with a transport on every arc.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Words

/-!
# Transports on all arcs

The type D structure of a decorated word carries its local system on the last arc only.  Parallel
copies of the word that are joined by an invertible matrix along every arc give a structure as well.
Up to homotopy equivalence it depends only on the conjugacy class of the product of these matrices
once round the word, so it is the structure of the word with this product as local system.

## Main definitions

* `BorderedFloer.TrainTrack.HasTransports`: structures with given matrices along the arcs.

## Main results

* `BorderedFloer.TrainTrack.isHomotopyEquivalent_of_scalars`: change of basis.
* `BorderedFloer.TrainTrack.HasTransports.isHomotopyEquivalent`: the product determines the
  structure.
* `BorderedFloer.TrainTrack.HasTransports.isHomotopyEquivalent_wordPiece`: it is the structure of
  the word with the product on its last arc.
-/

noncomputable section

namespace BorderedFloer.TrainTrack

open TorusAlgebra CurveClassification CurveUniqueness CurvePairing CurveTwist

section Scalars

variable {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']

omit [Fintype G] [DecidableEq G] [DecidableEq G'] in
/-- Multiplying by scalars on the left multiplies the coefficient matrices. -/
theorem block_map_algebraMap_mul {K : Type*} (P : Matrix G G' (ZMod 2))
    (f : Matrix G' K TorusAlgebra) (a b : Fin 4) :
    block (P.map (algebraMap (ZMod 2) TorusAlgebra) * f) a b = P * block f a b := by
  ext x y
  simp only [block, Matrix.map_apply, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Algebra.smul_def]
  rfl

omit [DecidableEq G] [Fintype G'] [DecidableEq G'] in
/-- Multiplying by scalars on the right multiplies the coefficient matrices. -/
theorem block_mul_map_algebraMap {K : Type*} (f : Matrix K G TorusAlgebra)
    (P : Matrix G G' (ZMod 2)) (a b : Fin 4) :
    block (f * P.map (algebraMap (ZMod 2) TorusAlgebra)) a b = block f a b * P := by
  ext x y
  simp only [block, Matrix.map_apply, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Algebra.commutes, ← Algebra.smul_def, mul_comm]
  rfl

/-- A matrix is compatible when the two identities fix it. -/
theorem isCompatible_iff {N : TypeD G} {N' : TypeD G'} {f : Matrix G G' TorusAlgebra} :
    N.IsCompatible N' f ↔ N.idMatrix * f * N'.idMatrix = f := by
  simp only [TypeD.IsCompatible, TypeD.idMatrix, ← Matrix.ext_iff, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

/-- **Change of basis.**  Two type D structures whose coefficient matrices agree after an
invertible change of the generators in each idempotent are homotopy equivalent. -/
theorem isHomotopyEquivalent_of_scalars {N : TypeD G} {N' : TypeD G'} (P : Matrix G G' (ZMod 2))
    (Q : Matrix G' G (ZMod 2)) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hidem : ∀ x y, P x y ≠ 0 → N.idem x = N'.idem y)
    (hδ : ∀ a b, block N.δ a b * P = P * block N'.δ a b) : N.IsHomotopyEquivalent N' := by
  set S := P.map (algebraMap (ZMod 2) TorusAlgebra)
  set T := Q.map (algebraMap (ZMod 2) TorusAlgebra)
  have hST : S * T = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
  have hTS : T * S = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
  have hS : N.idMatrix * S = S * N'.idMatrix := by
    ext1 x y
    rw [TypeD.idMatrix, TypeD.idMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
    show ι (N.idem x) * algebraMap (ZMod 2) TorusAlgebra (P x y) =
      algebraMap (ZMod 2) TorusAlgebra (P x y) * ι (N'.idem y)
    rw [← Algebra.commutes]
    by_cases h : P x y = 0
    · rw [h, map_zero, zero_mul, zero_mul]
    · rw [hidem x y h]
  have hT : T * N.idMatrix = N'.idMatrix * T := by
    rw [← Matrix.one_mul (N'.idMatrix * T), ← hTS, Matrix.mul_assoc T S, ← Matrix.mul_assoc S,
      ← hS, Matrix.mul_assoc, hST, Matrix.mul_one]
  have hi : N.idMatrix * N.idMatrix = N.idMatrix :=
    CurveExistence.idMatrix_mul isCompatible_idMatrix
  have hi' : N'.idMatrix * N'.idMatrix = N'.idMatrix :=
    CurveExistence.idMatrix_mul isCompatible_idMatrix
  have hd : N.δ * S = S * N'.δ := by
    refine Matrix.ext fun x y => Subtype.ext (Matrix.ext fun a b => ?_)
    have h := hδ a b
    rw [← block_mul_map_algebraMap, ← block_map_algebraMap_mul] at h
    exact congrFun (congrFun h x) y
  refine isHomotopyEquivalent_of_contraction (f := N.idMatrix * S) (g := T * N.idMatrix) (h := 0)
    (isCompatible_iff.2 ?_) (isCompatible_iff.2 ?_) CurveExistence.isCompatible_zero ?_ ?_ ?_
  · rw [← Matrix.mul_assoc, hi, Matrix.mul_assoc, ← hS, ← Matrix.mul_assoc, hi]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, hi, hT, ← Matrix.mul_assoc, hi']
  · rw [← Matrix.mul_assoc, CurveExistence.mul_idMatrix isCompatible_δ, hd, Matrix.mul_assoc, ← hd,
      ← Matrix.mul_assoc, CurveExistence.idMatrix_mul isCompatible_δ, hd]
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero, ← Matrix.mul_assoc,
      Matrix.mul_assoc N.idMatrix, hST, Matrix.mul_one, hi]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc T, hi, hT, Matrix.mul_assoc, hTS, Matrix.mul_one]

end Scalars

section Words

variable {k n : ℕ} {w : Fin (k + 1) → ZMod 4}

/-- The type D structure `N` lives on `n` parallel copies of the crossings of a cyclic word, and
its coefficients are those of the arcs between consecutive crossings: along the arc from the
crossing `i` to the crossing `i + 1` the copies are joined by the matrix `Φ i`, with the entry from
the copy `p` to the copy `q` at `(q, p)`, and backwards by its inverse. -/
def HasTransports (w : Fin (k + 1) → ZMod 4) (Φ : Fin (k + 1) → GL (Fin n) (ZMod 2))
    (N : TypeD (Fin (k + 1) × Fin n)) : Prop :=
  (∀ x, N.idem x = ((w x.1).val : ZMod 2) + 1) ∧
    ∀ x y a b, (N.δ x y).1 a b = ∑ i : Fin (k + 1),
      ((if x.1 = i ∧ y.1 = i + 1 ∧ a = inSide (w i) ∧ b = outSide (w (i + 1)) ∧ a < b then
          (Φ i).1 y.2 x.2 else 0) +
        (if x.1 = i + 1 ∧ y.1 = i ∧ a = outSide (w (i + 1)) ∧ b = inSide (w i) ∧ a < b then
          ((Φ i)⁻¹).1 y.2 x.2 else 0))

/-- The transports of the structure of a word: the local system on the last arc. -/
theorem hasTransports_wordPiece (hw : IsReducedWord w) (A : GL (Fin n) (ZMod 2)) :
    HasTransports w (arcMatrix A) (wordPiece hw A) :=
  ⟨fun _ => rfl, coe_wordArrows hw A⟩

/-- Elements of a group round a cycle whose products are conjugate differ by a change at each place
of the cycle. -/
theorem exists_mul_eq_mul {M : Type*} [Group M] (φ φ' : Fin (k + 1) → M) (c : M)
    (h : (List.ofFn φ').reverse.prod * c = c * (List.ofFn φ).reverse.prod) :
    ∃ g : Fin (k + 1) → M, ∀ i, φ' i * g i = g (i + 1) * φ i := by
  let p : (Fin (k + 1) → M) → ℕ → M := fun ψ j => ((List.ofFn ψ).take j).reverse.prod
  have hs : ∀ (ψ : Fin (k + 1) → M) (i : Fin (k + 1)), p ψ (i + 1) = ψ i * p ψ i := fun ψ i => by
    have hi : (i : ℕ) < (List.ofFn ψ).length := by
      rw [List.length_ofFn]; exact i.isLt
    simp only [p, List.take_succ_eq_append_getElem hi, List.reverse_append, List.prod_append,
      List.getElem_ofFn, Fin.eta, List.reverse_singleton, List.prod_singleton]
  have hl : ∀ ψ : Fin (k + 1) → M, ψ (Fin.last k) * p ψ k = (List.ofFn ψ).reverse.prod :=
    fun ψ => by
      refine (hs ψ (Fin.last k)).symm.trans ?_
      simp only [p, Fin.val_last]
      rw [List.take_of_length_le (by simp)]
  refine ⟨fun i => p φ' i * c * (p φ i)⁻¹, fun i => ?_⟩
  rcases eq_or_ne i (Fin.last k) with rfl | hi
  · show φ' (Fin.last k) * (p φ' k * c * (p φ k)⁻¹) =
      p φ' (Fin.last k + 1 : Fin (k + 1)) * c * (p φ (Fin.last k + 1 : Fin (k + 1)))⁻¹ *
        φ (Fin.last k)
    have h0 : ∀ ψ, p ψ (0 : Fin (k + 1)) = 1 := fun _ => rfl
    rw [Fin.last_add_one, h0, h0, ← mul_assoc, ← mul_assoc, hl, h, ← hl φ]
    simp [mul_assoc]
  · show φ' i * (p φ' i * c * (p φ i)⁻¹) =
      p φ' (i + 1 : Fin (k + 1)) * c * (p φ (i + 1 : Fin (k + 1)))⁻¹ * φ i
    rw [Fin.val_add_one_of_lt (Fin.val_lt_last hi), hs, hs]
    simp [mul_assoc]

/-- **Structures with conjugate products of transports once round are homotopy equivalent.** -/
theorem HasTransports.isHomotopyEquivalent {Φ Φ' : Fin (k + 1) → GL (Fin n) (ZMod 2)}
    {N N' : TypeD (Fin (k + 1) × Fin n)} (hN : HasTransports w Φ N) (hN' : HasTransports w Φ' N')
    (h : IsConj (List.ofFn Φ).reverse.prod (List.ofFn Φ').reverse.prod) :
    N.IsHomotopyEquivalent N' := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  obtain ⟨g, hg⟩ := exists_mul_eq_mul Φ Φ' c (by rw [← hc]; simp)
  have hg' : ∀ i, g i * (Φ i)⁻¹ = (Φ' i)⁻¹ * g (i + 1) := fun i => by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hg, mul_inv_cancel_right]
  let P : (Fin (k + 1) → GL (Fin n) (ZMod 2)) →
      Matrix (Fin (k + 1) × Fin n) (Fin (k + 1) × Fin n) (ZMod 2) := fun f =>
    unblock fun x y => if x = y then (f x).1.transpose else 0
  have hP : ∀ f f', P f * P f' = P (f' * f) := fun f f' => by
    simp only [P, unblock_mul]
    refine congrArg unblock (funext fun x => funext fun z => ?_)
    rcases eq_or_ne x z with rfl | hxz
    · simp [Matrix.transpose_mul]
    · simp [hxz]
  have h1 : P 1 = 1 := by
    ext x y
    by_cases h : x.1 = y.1 <;> simp [P, unblock, Matrix.one_apply, Prod.ext_iff, h, eq_comm]
  refine isHomotopyEquivalent_of_scalars (P g) (P g⁻¹) (by rw [hP, inv_mul_cancel, h1])
    (by rw [hP, mul_inv_cancel, h1]) (fun x y h => ?_) fun a b => ?_
  · have hxy : x.1 = y.1 := by
      by_contra hne
      exact h (by simp [P, unblock, hne])
    rw [hN.1, hN'.1, hxy]
  · have hD : ∀ {Ψ : Fin (k + 1) → GL (Fin n) (ZMod 2)} {M : TypeD (Fin (k + 1) × Fin n)},
        HasTransports w Ψ M → block M.δ a b = unblock fun x y => ∑ i : Fin (k + 1),
          ((if x = i ∧ y = i + 1 ∧ a = inSide (w i) ∧ b = outSide (w (i + 1)) ∧ a < b then
              (Ψ i).1.transpose else 0) +
            (if x = i + 1 ∧ y = i ∧ a = outSide (w (i + 1)) ∧ b = inSide (w i) ∧ a < b then
              ((Ψ i)⁻¹).1.transpose else 0)) := fun hM => by
      ext x y
      refine (hM.2 x y a b).trans ?_
      simp only [unblock, Matrix.of_apply, Matrix.sum_apply, Matrix.add_apply]
      refine Finset.sum_congr rfl fun i _ => congrArg₂ _ ?_ ?_ <;> split_ifs <;> rfl
    rw [hD hN, hD hN', unblock_mul, unblock_mul]
    refine congrArg unblock (funext fun x => funext fun z => ?_)
    refine ((Finset.sum_eq_single z (fun y _ hy => by rw [if_neg hy, mul_zero]) (by simp)).trans
      ?_).trans (Finset.sum_eq_single x (fun y _ hy => by rw [if_neg hy.symm, zero_mul])
        (by simp)).symm
    rw [if_pos rfl, if_pos rfl, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, mul_add, ite_mul, ite_mul, mul_ite, mul_ite, zero_mul, mul_zero]
    refine congrArg₂ _ ?_ ?_
    · split_ifs with h
      · obtain ⟨rfl, rfl, -⟩ := h
        rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Units.val_mul, ← Units.val_mul, hg]
      · rfl
    · split_ifs with h
      · obtain ⟨rfl, rfl, -⟩ := h
        rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Units.val_mul, ← Units.val_mul, hg']
      · rfl

/-- The transports of a word once round are its local system. -/
theorem prod_arcMatrix (A : GL (Fin n) (ZMod 2)) :
    (List.ofFn (arcMatrix (k := k) A)).reverse.prod = A := by
  rw [List.ofFn_succ_last, List.reverse_append, List.prod_append, List.reverse_singleton,
    List.prod_singleton]
  simp [arcMatrix]

/-- **A structure with transports on all arcs is the structure of the word with a local system
conjugate to their product once round.** -/
theorem HasTransports.isHomotopyEquivalent_wordPiece (hw : IsReducedWord w)
    {Φ : Fin (k + 1) → GL (Fin n) (ZMod 2)} {N : TypeD (Fin (k + 1) × Fin n)}
    (hN : HasTransports w Φ N) {A : GL (Fin n) (ZMod 2)}
    (hA : IsConj (List.ofFn Φ).reverse.prod A) : N.IsHomotopyEquivalent (wordPiece hw A) :=
  hN.isHomotopyEquivalent (hasTransports_wordPiece hw A) (by rwa [prod_arcMatrix])

end Words

end BorderedFloer.TrainTrack
