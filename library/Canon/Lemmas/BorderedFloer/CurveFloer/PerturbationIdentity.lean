/-
The perturbation identity of a noncrossing matching.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.BlockAlgebra
import Canon.Lemmas.BorderedFloer.CurveFloer.Blocks
import Canon.Lemmas.BorderedFloer.CurveFloer.Matching
import Mathlib.Tactic.Abel

/-!
# The perturbation identity of a noncrossing matching

Let `R` be a noncrossing matching, `X` any strictly lower matrix, `K` the chains along `Rᵀ` and
`X`, `d` the differential `meanderMatrix R X` and `W` the part of `d * d` below the diagonal.  In
characteristic two the part of `d * d` above the diagonal is that of `K W G + G W K`, with `G` the
side matrix, and `d K + K d` is the projection to the points plus `K W K` and a term at the
unmatched points.  So the square vanishes as soon as this holds on both sides of the line, and then
the chains contract the complex to the unmatched points.

## Main results

* `BorderedFloer.CurveFloer.IsMatching.perturbation`.
-/

open Matrix

namespace BorderedFloer.CurveFloer

variable {ι k : Type*} [Fintype ι] [LinearOrder ι] [CommRing k] [CharP k 2]

omit [Fintype ι] [LinearOrder ι] in
/-- A matrix over a ring of characteristic two is its own negative. -/
theorem add_self_eq_zero (M : Matrix ι ι k) : M + M = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (M i j)

omit [Fintype ι] [LinearOrder ι] in
/-- Adding a matrix twice changes nothing in characteristic two. -/
theorem add_add_self (M N : Matrix ι ι k) : M + (M + N) = N := by
  rw [← add_assoc, add_self_eq_zero, zero_add]

omit [Fintype ι] [LinearOrder ι] in
/-- A summand may cross to the other side of an equation in characteristic two. -/
theorem eq_add_of_add_eq {A B C : Matrix ι ι k} (h : A + B = C) : A = C + B := by
  rw [← h, add_assoc, add_self_eq_zero, add_zero]

omit [CharP k 2] in
/-- The side matrix written out. -/
theorem sideMatrix_eq (R X : Matrix ι ι k) : sideMatrix R X =
    R + chainSum Rᵀ X * X * R + R * X * chainSum Rᵀ X +
      chainSum Rᵀ X * X * R * X * chainSum Rᵀ X := by
  simp only [sideMatrix, mul_add, add_mul, one_mul, mul_one, mul_assoc]
  abel

/-- The two identities for a matching with points `s`, unmatched points `u` and matrix `R`. -/
def HasPerturbation (s u : Finset ι) (R : Matrix ι ι k) : Prop :=
  ∀ X : Matrix ι ι k, IsLower X → proj s * X = X → X * proj s = X →
    upperPart (meanderMatrix R X * meanderMatrix R X) =
        upperPart (chainSum Rᵀ X * lowerPart (meanderMatrix R X * meanderMatrix R X) *
            sideMatrix R X +
          sideMatrix R X * lowerPart (meanderMatrix R X * meanderMatrix R X) * chainSum Rᵀ X) ∧
      meanderMatrix R X * chainSum Rᵀ X + chainSum Rᵀ X * meanderMatrix R X =
        proj s + chainSum Rᵀ X * lowerPart (meanderMatrix R X * meanderMatrix R X) * chainSum Rᵀ X +
          (proj u + chainSum Rᵀ X * X * proj u + proj u * X * chainSum Rᵀ X +
            chainSum Rᵀ X * X * proj u * X * chainSum Rᵀ X)

/-- The identities for a matching of no or one point without an arc. -/
theorem hasPerturbation_of_card_le_one {s : Finset ι} (hs : s.card ≤ 1) :
    HasPerturbation s s (0 : Matrix ι ι k) := by
  intro X hX hl hr
  have hX0 : X = 0 := by
    have hZ : proj s * X * proj s = X := by rw [hl, hr]
    ext i j
    rw [← hZ, proj_mul_mul_apply]
    split_ifs with h
    · exact hX i j (Finset.card_le_one.1 hs i h.1 j h.2).le
    · rfl
  subst hX0
  simp [meanderMatrix, sideMatrix, chainSum, add_self_eq_zero]

/-- The identities for one arc around a perfect matching. -/
theorem hasPerturbation_wrap {a b : Finset ι} {R : Matrix ι ι k} {l r : ι}
    (hR : IsMatching a b ∅ R) (hlr : l < r) (hin : ∀ i ∈ a ∪ b, l < i ∧ i < r)
    (ih : HasPerturbation (a ∪ b) ∅ R) :
    HasPerturbation (insert l a ∪ insert r b) ∅ (R + Matrix.single l r 1) := by
  classical
  intro X hX hXl hXr
  obtain ⟨s, hs⟩ : ∃ s : Fin 3 → Finset ι, s = ![{l}, a ∪ b, {r}] := ⟨_, rfl⟩
  have hord : ∀ i j, i < j → ∀ x ∈ s i, ∀ y ∈ s j, x < y := by
    subst hs
    intro i j hij x hx y hy
    fin_cases i <;> fin_cases j <;> simp at hij hx hy <;> first
      | exact hx ▸ hy ▸ hlr
      | exact hx ▸ (hin y (Finset.mem_union.2 hy)).1
      | exact hy ▸ (hin x (Finset.mem_union.2 hx)).2
  have hdis : ∀ i j, i ≠ j → Disjoint (s i) (s j) := fun i j hne =>
    Finset.disjoint_left.2 fun x hx hy => by
      rcases hne.lt_or_gt with h | h
      · exact (hord i j h x hx x hy).ne rfl
      · exact (hord j i h x hy x hx).ne rfl
  have hsum : (proj (insert l a ∪ insert r b) : Matrix ι ι k) = ∑ i, proj (s i) := by
    have e : insert l a ∪ insert r b = s 0 ∪ s 1 ∪ s 2 := by subst hs; ext; simp; tauto
    rw [Fin.sum_univ_three, e, proj_union (Finset.disjoint_union_left.2
      ⟨hdis 0 2 (by decide), hdis 1 2 (by decide)⟩), proj_union (hdis 0 1 (by decide))]
  obtain ⟨p, hp⟩ : ∃ p : Matrix ι ι k, p = proj (a ∪ b) := ⟨_, rfl⟩
  obtain ⟨el, hel⟩ : ∃ e : Matrix ι ι k, e = proj {l} := ⟨_, rfl⟩
  obtain ⟨er, her⟩ : ∃ e : Matrix ι ι k, e = proj {r} := ⟨_, rfl⟩
  have hs0 : proj (s 0) = el := by subst hs hel; rfl
  have hs1 : proj (s 1) = p := by subst hs hp; rfl
  have hs2 : proj (s 2) = er := by subst hs her; rfl
  -- the arc
  obtain ⟨τ, hτ⟩ : ∃ e : Matrix ι ι k, e = Matrix.single l r 1 := ⟨_, rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ e : Matrix ι ι k, e = Matrix.single r l 1 := ⟨_, rfl⟩
  have hsingle : ∀ m : ι, (Matrix.single m m 1 : Matrix ι ι k) = proj {m} := fun m => by
    ext i j
    simp only [proj, Matrix.single_apply, Matrix.diagonal_apply, Finset.mem_singleton]
    split_ifs <;> aesop
  have hτl : el * τ = τ := by
    rw [hel, hτ, ← hsingle, Matrix.single_mul_single_same, one_mul]
  have hτr : τ * er = τ := by
    rw [her, hτ, ← hsingle, Matrix.single_mul_single_same, one_mul]
  have hτ'l : er * τ' = τ' := by
    rw [her, hτ', ← hsingle, Matrix.single_mul_single_same, one_mul]
  have hτ'r : τ' * el = τ' := by
    rw [hel, hτ', ← hsingle, Matrix.single_mul_single_same, one_mul]
  have ττ' : τ * τ' = el := by
    rw [hel, hτ, hτ', Matrix.single_mul_single_same, one_mul, hsingle]
  have τ'τ : τ' * τ = er := by
    rw [her, hτ, hτ', Matrix.single_mul_single_same, one_mul, hsingle]
  -- the data
  rw [hsum] at hXl hXr
  have hzero : ∀ i j, i ≤ j → i ≠ 1 ∨ j ≠ 1 → proj (s i) * X * proj (s j) = 0 := by
    intro i j hij hne
    ext x y
    rw [proj_mul_mul_apply]
    split_ifs with h
    · refine hX x y ?_
      rcases hij.lt_or_eq with hlt | heq
      · exact (hord i j hlt x h.1 y h.2).le
      · subst heq hs
        fin_cases i <;> simp_all
    · rfl
  obtain ⟨hXB, hXsum⟩ := exists_blocks hXl hXr
  obtain ⟨U, hU⟩ : ∃ Y, Y = proj (s 1) * X * proj (s 0) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ Y, Y = proj (s 2) * X * proj (s 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ Y, Y = proj (s 2) * X * proj (s 0) := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ Y, Y = proj (s 1) * X * proj (s 1) := ⟨_, rfl⟩
  have z00 := hzero 0 0 (by decide) (by decide)
  have z01 := hzero 0 1 (by decide) (by decide)
  have z02 := hzero 0 2 (by decide) (by decide)
  have z12 := hzero 1 2 (by decide) (by decide)
  have z22 := hzero 2 2 (by decide) (by decide)
  have hX3 : (Matrix.of fun i j => proj (s i) * X * proj (s j)) =
      !![0, 0, 0; U, X', 0; M, V, 0] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [hU, hV, hM, hX', z00, z01, z02, z12, z22]
  rw [hX3] at hXB hXsum
  have cUl : p * U = U := by rw [← hs1]; exact (hXB 1 0).1
  have cUr : U * el = U := by rw [← hs0]; exact (hXB 1 0).2
  have cVl : er * V = V := by rw [← hs2]; exact (hXB 2 1).1
  have hX'low : IsLower X' := fun i j hij => by
    rw [hX', proj_mul_mul_apply]; simp [hX i j hij]
  have cX'l : p * X' = X' := by rw [← hs1]; exact (hXB 1 1).1
  have cX'r : X' * p = X' := by rw [← hs1]; exact (hXB 1 1).2
  -- the chains of the inner matching
  obtain ⟨pA, hpA⟩ : ∃ e : Matrix ι ι k, e = proj a := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ e : Matrix ι ι k, e = proj b := ⟨_, rfl⟩
  have oab : pA * pB = 0 := by rw [hpA, hpB, proj_mul_proj_of_disjoint hR.disjoint.1]
  have ipA' : pA * p = pA := by
    rw [hp, hpA, proj_mul_proj, Finset.inter_eq_left.2 Finset.subset_union_left]
  have ipA : p * pA = pA := by
    rw [hp, hpA, proj_mul_proj, Finset.inter_eq_right.2 Finset.subset_union_left]
  have ipB : p * pB = pB := by
    rw [hp, hpB, proj_mul_proj, Finset.inter_eq_right.2 Finset.subset_union_right]
  have ipB' : pB * p = pB := by
    rw [hp, hpB, proj_mul_proj, Finset.inter_eq_left.2 Finset.subset_union_right]
  obtain ⟨K, hK⟩ : ∃ Y, Y = chainSum Rᵀ X' := ⟨_, rfl⟩
  have cKb : pB * K = K := by rw [hpB, hK, hR.proj_right_mul_chainSum hX'low]
  have cKa : K * pA = K := by rw [hpA, hK, hR.chainSum_mul_proj_left]
  have cKl : p * K = K := by rw [← cKb, ← mul_assoc, ipB]
  have cKr : K * p = K := by rw [← cKa, mul_assoc, ipA']
  have hKa0 : ∀ Z, pB * Z = Z → K * Z = 0 := fun Z hZ => by
    rw [← cKa, ← hZ, mul_assoc, ← mul_assoc pA, oab, zero_mul, mul_zero]
  have hK0b : ∀ Z, Z * pA = Z → Z * K = 0 := fun Z hZ => by
    rw [← cKb, ← hZ, mul_assoc, ← mul_assoc pA, oab, zero_mul, mul_zero]
  have KK : K * K = 0 := hKa0 K cKb
  have hKeq : K = Rᵀ + Rᵀ * X' * K := by rw [hK]; exact chainSum_eq hR.isLower_transpose hX'low
  have cRl : p * R = R := by rw [← hR.proj_left_mul, ← hpA, ← mul_assoc, ipA]
  have cRr : R * p = R := by rw [← hR.mul_proj_right, ← hpB, mul_assoc, ipB']
  have cTl : p * Rᵀ = Rᵀ := by rw [← hR.proj_right_mul_transpose, ← hpB, ← mul_assoc, ipB]
  have cTr : Rᵀ * p = Rᵀ := by rw [← hR.transpose_mul_proj_left, ← hpA, mul_assoc, ipA']
  -- the chains and the side matrix of the larger matching
  have hT : (R + Matrix.single l r 1)ᵀ = Rᵀ + τ' := by
    rw [Matrix.transpose_add, Matrix.transpose_single, hτ']
  have hTlow : IsLower (Rᵀ + τ') := by
    refine hR.isLower_transpose.add fun i j hij => ?_
    rw [hτ', Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hlr.not_ge hij
  obtain ⟨T₃, hT₃⟩ : ∃ Y : Matrix (Fin 3) (Fin 3) (Matrix ι ι k),
      Y = !![0, 0, 0; 0, Rᵀ, 0; τ', 0, 0] := ⟨_, rfl⟩
  obtain ⟨K₃, hK₃⟩ : ∃ Y : Matrix (Fin 3) (Fin 3) (Matrix ι ι k),
      Y = !![0, 0, 0; 0, K, 0; τ', 0, 0] := ⟨_, rfl⟩
  obtain ⟨R₃, hR₃⟩ : ∃ Y : Matrix (Fin 3) (Fin 3) (Matrix ι ι k),
      Y = !![0, 0, τ; 0, R, 0; 0, 0, 0] := ⟨_, rfl⟩
  have hTB : IsBlocked s T₃ := by
    subst hT₃
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hs0, hs1, hs2, cTl, cTr, hτ'l, hτ'r]
  have hKB : IsBlocked s K₃ := by
    subst hK₃
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hs0, hs1, hs2, cKl, cKr, hτ'l, hτ'r]
  have hRB : IsBlocked s R₃ := by
    subst hR₃
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hs0, hs1, hs2, cRl, cRr, hτl, hτr]
  have hKfull : chainSum (R + Matrix.single l r 1)ᵀ X = blockSum K₃ := by
    rw [hT]
    refine (eq_chainSum hTlow hX ?_).symm
    have e : K₃ = T₃ + T₃ * !![0, 0, 0; U, X', 0; M, V, 0] * K₃ := by
      subst hT₃ hK₃
      exact arc_chain _ _ _ _ _ _ _ hKeq
    have e' : blockSum T₃ = Rᵀ + τ' := by
      subst hT₃; simp [blockSum, Fin.sum_univ_three]
    conv_lhs => rw [e, blockSum_add, blockSum_mul hdis (hTB.mul hXB) hKB,
      blockSum_mul hdis hTB hXB, hXsum, e']
  obtain ⟨G, hG⟩ : ∃ Y, Y = sideMatrix R X' := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Y, Y = K * (U * (τ * (V * K))) := ⟨_, rfl⟩
  obtain ⟨G₃, hG₃⟩ : ∃ Y : Matrix (Fin 3) (Fin 3) (Matrix ι ι k),
      Y = !![0, τ * (V * K), τ; 0, G + Γ, K * (U * τ); 0, 0, 0] := ⟨_, rfl⟩
  have hGexp : G₃ = R₃ + K₃ * !![0, 0, 0; U, X', 0; M, V, 0] * R₃ +
      R₃ * !![0, 0, 0; U, X', 0; M, V, 0] * K₃ +
      K₃ * !![0, 0, 0; U, X', 0; M, V, 0] * R₃ * !![0, 0, 0; U, X', 0; M, V, 0] * K₃ := by
    rw [hG₃, hG, hΓ, sideMatrix_eq, ← hK, hK₃, hR₃]
    exact arc_side _ _ _ _ _ _ _ _
  have hGB : IsBlocked s G₃ := by
    rw [hGexp]
    exact ((hRB.add ((hKB.mul hXB).mul hRB)).add ((hRB.mul hXB).mul hKB)).add
      ((((hKB.mul hXB).mul hRB).mul hXB).mul hKB)
  have hGfull : sideMatrix (R + Matrix.single l r 1) X = blockSum G₃ := by
    rw [hGexp, blockSum_add, blockSum_add, blockSum_add,
      blockSum_mul hdis (((hKB.mul hXB).mul hRB).mul hXB) hKB,
      blockSum_mul hdis ((hKB.mul hXB).mul hRB) hXB, blockSum_mul hdis (hKB.mul hXB) hRB,
      blockSum_mul hdis (hRB.mul hXB) hKB, blockSum_mul hdis hKB hXB,
      blockSum_mul hdis hRB hXB, hXsum, sideMatrix_eq, hKfull]
    have e : blockSum R₃ = R + Matrix.single l r 1 := by
      subst hR₃; simp [blockSum, Fin.sum_univ_three, hτ, add_comm]
    rw [e]
  -- the inner identities at shifted data
  have cGl : p * G = G := by
    rw [hG, sideMatrix_eq, ← hK]
    simp only [mul_add, ← mul_assoc, cKl, cRl]
  have cGr : G * p = G := by
    rw [hG, sideMatrix_eq, ← hK]
    simp only [add_mul, mul_assoc, cKr, cRr]
  have hΓl : pB * Γ = Γ := by rw [hΓ, ← mul_assoc, cKb]
  have hΓr : Γ * pA = Γ := by rw [hΓ]; simp only [mul_assoc, cKa]
  obtain ⟨E, hE⟩ : ∃ Y, Y = lowerPart Γ := ⟨_, rfl⟩
  have hEl : pB * E = E := by rw [hE, hpB, ← lowerPart_proj_mul, ← hpB, hΓl]
  have hEr : E * pA = E := by rw [hE, hpA, ← lowerPart_mul_proj, ← hpA, hΓr]
  have hEl' : p * E = E := by rw [← hEl, ← mul_assoc, ipB]
  have hEr' : E * p = E := by rw [← hEr, mul_assoc, ipA']
  have hXhl : p * (X' + E) = X' + E := by rw [mul_add, cX'l, hEl']
  have hXhr : (X' + E) * p = X' + E := by rw [add_mul, cX'r, hEr']
  have hXhlow : IsLower (X' + E) := hE ▸ hX'low.add (isLower_lowerPart _)
  have hTE : Rᵀ * E = 0 := by
    rw [← hR.transpose_mul_proj_left, ← hpA, ← hEl, mul_assoc, ← mul_assoc pA, oab, zero_mul,
      mul_zero]
  have hKh : chainSum Rᵀ (X' + E) = K := by
    refine (eq_chainSum hR.isLower_transpose hXhlow ?_).symm
    rw [mul_add, add_mul, hTE, zero_mul, add_zero]
    exact hKeq
  have hGh : sideMatrix R (X' + E) = G := by
    simp only [sideMatrix, hKh, hG, ← hK]
    rw [mul_add K X' E, hKa0 E hEl, add_mul X' E K, hK0b E hEr, add_zero, add_zero]
  obtain ⟨D, hD⟩ : ∃ Y, Y = meanderMatrix R (X' + E) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ Y, Y = lowerPart (D * D) := ⟨_, rfl⟩
  have cDl : p * D = D := by
    rw [hD, meanderMatrix, hGh, mul_add, hXhl, hp, ← upperPart_proj_mul, ← hp, cGl]
  have cDr : D * p = D := by
    rw [hD, meanderMatrix, hGh, add_mul, hXhr, hp, ← upperPart_mul_proj, ← hp, cGr]
  obtain ⟨ihA, ihB⟩ := ih (X' + E) hXhlow (by rw [← hp, hXhl]) (by rw [← hp, hXhr])
  rw [hKh, ← hD, ← hW, hGh] at ihA
  rw [hKh, ← hD, ← hW, ← hp] at ihB
  simp only [proj_empty, mul_zero, zero_mul, add_zero] at ihB
  -- the differential
  have hΓdiag : upperPart Γ + E = Γ := by
    subst hE
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [upperPart, lowerPart, h, h.not_gt]
    · subst h
      have h0 : (proj b * Γ * proj a : Matrix ι ι k) i i = Γ i i := by
        rw [← hpA, ← hpB, hΓl, hΓr]
      rw [proj_mul_mul_apply, if_neg fun h => Finset.disjoint_left.1 hR.disjoint.1 h.2 h.1] at h0
      simp [upperPart, lowerPart, ← h0]
    · simp [upperPart, lowerPart, h, h.not_gt]
  obtain ⟨d₃, hd₃⟩ : ∃ Y : Matrix (Fin 3) (Fin 3) (Matrix ι ι k),
      Y = !![0, τ * (V * K), τ; U, D + Γ, K * (U * τ); M, V, 0] := ⟨_, rfl⟩
  have hdexp : d₃ = upperBlocks G₃ + !![0, 0, 0; U, X', 0; M, V, 0] := by
    rw [hd₃, hG₃, hD, meanderMatrix, hGh]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [upperBlocks, upperPart_add]
    rw [eq_add_of_add_eq hΓdiag]
    abel
  have hdB : IsBlocked s d₃ := hdexp ▸ hGB.upperBlocks.add hXB
  have hdfull : meanderMatrix (R + Matrix.single l r 1) X = blockSum d₃ := by
    rw [meanderMatrix, hGfull, upperPart_blockSum hGB hord, hdexp, blockSum_add, hXsum]
  -- the square
  obtain ⟨z, hz⟩ : ∃ Y, Y = U + D * (K * U) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ Y, Y = V + V * (K * D) := ⟨_, rfl⟩
  have cVr : V * p = V := by rw [← hs1]; exact (hXB 2 1).2
  have hz' : z = K * (D * U) + K * (W * (K * U)) := by
    rw [hz, ← mul_assoc D, eq_add_of_add_eq ihB]
    simp only [add_mul, mul_assoc, cUl]
    simp [add_comm, add_left_comm, add_add_self]
  have hy' : y = V * (D * K) + V * (K * (W * K)) := by
    rw [hy, eq_add_of_add_eq ((add_comm _ _).trans ihB)]
    simp only [mul_add, cVr, mul_assoc]
    simp [add_comm, add_left_comm, add_add_self]
  obtain ⟨J, hJ⟩ : ∃ Y, Y = lowerPart (z * (τ * (V * K)) + K * (U * (τ * y))) := ⟨_, rfl⟩
  have czl : pB * z = z := by rw [hz']; simp only [mul_add, ← mul_assoc, cKb]
  have cyr : y * pA = y := by rw [hy']; simp only [add_mul, mul_assoc, cKa]
  have KJ : K * J = 0 := hKa0 J (by
    rw [hJ, hpB, ← lowerPart_proj_mul, ← hpB]
    simp only [mul_add, ← mul_assoc, czl, cKb])
  have JK : J * K = 0 := hK0b J (by
    rw [hJ, hpA, ← lowerPart_mul_proj, ← hpA, add_mul]
    simp only [mul_assoc, cKa, cyr])
  obtain ⟨Q₃, hQ₃⟩ : ∃ Y : Matrix (Fin 3) (Fin 3) (Matrix ι ι k),
      Y = !![τ * M + τ * (V * (K * U)), τ * y, 0;
        D * U + Γ * U + K * (U * (τ * M)), D * D + (z * (τ * (V * K)) + K * (U * (τ * y))), z * τ;
        V * U, M * (τ * (V * K)) + V * D + V * Γ, M * τ + V * (K * (U * τ))] := ⟨_, rfl⟩
  have hQexp : Q₃ = d₃ * d₃ := by
    rw [hQ₃, hd₃, hz, hy, hΓ]
    exact arc_square KK
  have hQB : IsBlocked s Q₃ := hQexp ▸ hdB.mul hdB
  have hQfull : meanderMatrix (R + Matrix.single l r 1) X *
      meanderMatrix (R + Matrix.single l r 1) X = blockSum Q₃ := by
    rw [hdfull, hQexp, blockSum_mul hdis hdB hdB]
  have hdiag : ∀ i, i = 0 ∨ i = 2 →
      upperPart (Q₃ i i) = 0 ∧ lowerPart (Q₃ i i) = 0 := by
    intro i hi
    have hZ : proj (s i) * Q₃ i i * proj (s i) = Q₃ i i := by rw [(hQB i i).1, (hQB i i).2]
    have hle : ∀ x ∈ s i, ∀ y ∈ s i, x ≤ y := by
      subst hs; rcases hi with rfl | rfl <;> simp
    exact ⟨hZ ▸ upperPart_proj_mul_mul_eq_zero (fun x hx y hy => hle y hy x hx) _,
      hZ ▸ lowerPart_proj_mul_mul_eq_zero hle _⟩
  have hd0 := hdiag 0 (Or.inl rfl)
  have hd2 := hdiag 2 (Or.inr rfl)
  simp only [hQ₃, Matrix.of_apply, Matrix.cons_val] at hd0 hd2
  obtain ⟨W₃, hW₃⟩ : ∃ Y : Matrix (Fin 3) (Fin 3) (Matrix ι ι k),
      Y = !![0, 0, 0; D * U + Γ * U + K * (U * (τ * M)), W + J, 0;
        V * U, M * (τ * (V * K)) + V * D + V * Γ, 0] := ⟨_, rfl⟩
  have hWexp : W₃ = lowerBlocks Q₃ := by
    rw [hW₃, hQ₃, hW, hJ]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [lowerBlocks, lowerPart_add, hd0.2, hd2.2]
  have hWB : IsBlocked s W₃ := hWexp ▸ hQB.lowerBlocks
  have hWfull : lowerPart (meanderMatrix (R + Matrix.single l r 1) X *
      meanderMatrix (R + Matrix.single l r 1) X) = blockSum W₃ := by
    rw [hQfull, hWexp, lowerPart_blockSum hQB hord]
  rw [hWfull, hKfull, hGfull]
  constructor
  · obtain ⟨S₃, hS₃⟩ : ∃ Y : Matrix (Fin 3) (Fin 3) (Matrix ι ι k),
        Y = !![0, τ * y, 0;
          0, K * W * G + G * W * K + (z * (τ * (V * K)) + K * (U * (τ * y))), z * τ;
          0, 0, 0] := ⟨_, rfl⟩
    have hSexp : S₃ = K₃ * W₃ * G₃ + G₃ * W₃ * K₃ := by
      rw [hS₃, hz', hy', hK₃, hW₃, hG₃, hΓ]
      exact arc_lower KK KJ JK
    have hSB : IsBlocked s S₃ :=
      hSexp ▸ ((hKB.mul hWB).mul hGB).add ((hGB.mul hWB).mul hKB)
    rw [← blockSum_mul hdis hKB hWB, ← blockSum_mul hdis (hKB.mul hWB) hGB,
      ← blockSum_mul hdis hGB hWB, ← blockSum_mul hdis (hGB.mul hWB) hKB, ← blockSum_add,
      ← hSexp, hQfull, upperPart_blockSum hQB hord, upperPart_blockSum hSB hord]
    refine congrArg blockSum ?_
    rw [hQ₃, hS₃]
    simp only [upperPart_add] at ihA
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [upperBlocks, upperPart_add, hd0.1, hd2.1, ihA]
  · rw [hdfull, hsum]
    simp only [proj_empty, mul_zero, zero_mul, add_zero]
    obtain ⟨N₃, hN₃⟩ : ∃ Y : Matrix (Fin 3) (Fin 3) (Matrix ι ι k),
        Y = !![el, 0, 0; 0, p + K * W * K, 0; 0, 0, er] := ⟨_, rfl⟩
    have hKWK : blockSum (K₃ * W₃ * K₃) = K * W * K := by
      subst hK₃ hW₃
      have KJ' : K * (J * K) = 0 := by rw [JK, mul_zero]
      simp [blockSum, Fin.sum_univ_three, mul_assoc, mul_add, add_mul, KJ']
    have hNexp : N₃ = d₃ * K₃ + K₃ * d₃ := by
      rw [hN₃, hd₃, hK₃, ← ihB, hΓ]
      exact arc_contraction add_self_eq_zero KK ττ' τ'τ cUr cVl
    rw [← blockSum_mul hdis hdB hKB, ← blockSum_mul hdis hKB hdB, ← blockSum_add, ← hNexp,
      ← blockSum_mul hdis hKB hWB, ← blockSum_mul hdis (hKB.mul hWB) hKB, hKWK, hN₃]
    simp [blockSum, Fin.sum_univ_three, hs0, hs1, hs2]
    abel

/-- The identities for two matchings side by side. -/
theorem hasPerturbation_append {a b u a' b' u' : Finset ι} {R R' : Matrix ι ι k}
    (hR : IsMatching a b u R) (hR' : IsMatching a' b' u' R')
    (hlt : ∀ i ∈ a ∪ b ∪ u, ∀ j ∈ a' ∪ b' ∪ u', i < j)
    (ih : HasPerturbation (a ∪ b ∪ u) u R) (ih' : HasPerturbation (a' ∪ b' ∪ u') u' R') :
    HasPerturbation ((a ∪ a') ∪ (b ∪ b') ∪ (u ∪ u')) (u ∪ u') (R + R') := by
  classical
  intro X hX hXl hXr
  obtain ⟨s, hs⟩ : ∃ s : Fin 2 → Finset ι, s = ![a ∪ b ∪ u, a' ∪ b' ∪ u'] := ⟨_, rfl⟩
  have hord : ∀ i j, i < j → ∀ x ∈ s i, ∀ y ∈ s j, x < y := by
    subst hs
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact hlt
  have hdis : ∀ i j, i ≠ j → Disjoint (s i) (s j) := fun i j hne =>
    Finset.disjoint_left.2 fun x hx hy => by
      rcases hne.lt_or_gt with h | h
      · exact (hord i j h x hx x hy).ne rfl
      · exact (hord j i h x hy x hx).ne rfl
  have hsum : (proj ((a ∪ a') ∪ (b ∪ b') ∪ (u ∪ u')) : Matrix ι ι k) = ∑ i, proj (s i) := by
    have e : (a ∪ a') ∪ (b ∪ b') ∪ (u ∪ u') = s 0 ∪ s 1 := by subst hs; ext; simp; tauto
    rw [Fin.sum_univ_two, e, proj_union (hdis 0 1 (by decide))]
  obtain ⟨p, hp⟩ : ∃ p : Matrix ι ι k, p = proj (s 0) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Matrix ι ι k, q = proj (s 1) := ⟨_, rfl⟩
  rw [hsum] at hXl hXr
  obtain ⟨hXB, hXsum⟩ := exists_blocks hXl hXr
  obtain ⟨X₁, hX₁⟩ : ∃ Y, Y = proj (s 0) * X * proj (s 0) := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ Y, Y = proj (s 1) * X * proj (s 1) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Z, Z = proj (s 1) * X * proj (s 0) := ⟨_, rfl⟩
  have h01 : proj (s 0) * X * proj (s 1) = 0 := by
    ext x y
    rw [proj_mul_mul_apply]
    split_ifs with h
    · exact hX x y (hord 0 1 (by decide) x h.1 y h.2).le
    · rfl
  have hX2 : (Matrix.of fun i j => proj (s i) * X * proj (s j)) = !![X₁, 0; Y, X₂] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> first
      | exact h01 | exact hX₁.symm | exact hX₂.symm | exact hY.symm
  rw [hX2] at hXB hXsum
  have cYl : q * Y = Y := by rw [hq]; exact (hXB 1 0).1
  have cYr : Y * p = Y := by rw [hp]; exact (hXB 1 0).2
  have hX₁low : IsLower X₁ := fun i j hij => by
    rw [hX₁, proj_mul_mul_apply]; simp [hX i j hij]
  have hX₂low : IsLower X₂ := fun i j hij => by
    rw [hX₂, proj_mul_mul_apply]; simp [hX i j hij]
  have hsA : s 0 = a ∪ b ∪ u := by subst hs; rfl
  have hsB : s 1 = a' ∪ b' ∪ u' := by subst hs; rfl
  obtain ⟨ihA, ihB⟩ := ih X₁ hX₁low (by rw [← hsA]; exact (hXB 0 0).1)
    (by rw [← hsA]; exact (hXB 0 0).2)
  obtain ⟨ihA', ihB'⟩ := ih' X₂ hX₂low (by rw [← hsB]; exact (hXB 1 1).1)
    (by rw [← hsB]; exact (hXB 1 1).2)
  rw [← hsA, ← hp] at ihB
  rw [← hsB, ← hq] at ihB'
  -- supports
  have hsub : ∀ {t t' : Finset ι} (Z : Matrix ι ι k), t ⊆ t' →
      (proj t * Z = Z → proj t' * Z = Z) ∧ (Z * proj t = Z → Z * proj t' = Z) := by
    intro t t' Z ht
    constructor
    · intro h; rw [← h, ← mul_assoc, proj_mul_proj, Finset.inter_eq_right.2 ht]
    · intro h; rw [← h, mul_assoc, proj_mul_proj, Finset.inter_eq_left.2 ht]
  have ha : a ⊆ s 0 := by rw [hsA]; intro x hx; simp [hx]
  have hb : b ⊆ s 0 := by rw [hsA]; intro x hx; simp [hx]
  have ha' : a' ⊆ s 1 := by rw [hsB]; intro x hx; simp [hx]
  have hb' : b' ⊆ s 1 := by rw [hsB]; intro x hx; simp [hx]
  have hu : u ⊆ s 0 := by rw [hsA]; intro x hx; simp [hx]
  have hu' : u' ⊆ s 1 := by rw [hsB]; intro x hx; simp [hx]
  obtain ⟨K₁, hK₁⟩ : ∃ Z, Z = chainSum Rᵀ X₁ := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ Z, Z = chainSum R'ᵀ X₂ := ⟨_, rfl⟩
  have hK₁eq : K₁ = Rᵀ + Rᵀ * X₁ * K₁ := by
    rw [hK₁]; exact chainSum_eq hR.isLower_transpose hX₁low
  have hK₂eq : K₂ = R'ᵀ + R'ᵀ * X₂ * K₂ := by
    rw [hK₂]; exact chainSum_eq hR'.isLower_transpose hX₂low
  have cR := (hsub R ha).1 hR.proj_left_mul
  have cR₂ := (hsub R hb).2 hR.mul_proj_right
  have cR' := (hsub R' ha').1 hR'.proj_left_mul
  have cR'₂ := (hsub R' hb').2 hR'.mul_proj_right
  have cT := (hsub Rᵀ hb).1 hR.proj_right_mul_transpose
  have cT₂ := (hsub Rᵀ ha).2 hR.transpose_mul_proj_left
  have cT' := (hsub R'ᵀ hb').1 hR'.proj_right_mul_transpose
  have cT'₂ := (hsub R'ᵀ ha').2 hR'.transpose_mul_proj_left
  have cK : proj (s 0) * K₁ = K₁ := (hsub K₁ hb).1 (hK₁ ▸ hR.proj_right_mul_chainSum hX₁low)
  have cK₂ : K₁ * proj (s 0) = K₁ := (hsub K₁ ha).2 (hK₁ ▸ hR.chainSum_mul_proj_left)
  have cK' : proj (s 1) * K₂ = K₂ := (hsub K₂ hb').1 (hK₂ ▸ hR'.proj_right_mul_chainSum hX₂low)
  have cK'₂ : K₂ * proj (s 1) = K₂ := (hsub K₂ ha').2 (hK₂ ▸ hR'.chainSum_mul_proj_left)
  have ce : proj (s 0) * proj u = (proj u : Matrix ι ι k) := (hsub _ hu).1 (proj_mul_self u)
  have ce₂ : proj u * proj (s 0) = (proj u : Matrix ι ι k) := (hsub _ hu).2 (proj_mul_self u)
  have ce' : proj (s 1) * proj u' = (proj u' : Matrix ι ι k) := (hsub _ hu').1 (proj_mul_self u')
  have ce'₂ : proj u' * proj (s 1) = (proj u' : Matrix ι ι k) :=
    (hsub _ hu').2 (proj_mul_self u')
  obtain ⟨X₀, hX₀⟩ : ∃ Z : Matrix (Fin 2) (Fin 2) (Matrix ι ι k), Z = !![X₁, 0; Y, X₂] :=
    ⟨_, rfl⟩
  rw [← hX₀] at hXB hXsum
  obtain ⟨T₀, hT₀⟩ : ∃ Z : Matrix (Fin 2) (Fin 2) (Matrix ι ι k), Z = !![Rᵀ, 0; 0, R'ᵀ] :=
    ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ Z : Matrix (Fin 2) (Fin 2) (Matrix ι ι k), Z = !![R, 0; 0, R'] :=
    ⟨_, rfl⟩
  obtain ⟨e₀, he₀⟩ : ∃ Z : Matrix (Fin 2) (Fin 2) (Matrix ι ι k),
      Z = !![proj u, 0; 0, proj u'] := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ Z : Matrix (Fin 2) (Fin 2) (Matrix ι ι k),
      Z = !![K₁, 0; K₂ * (Y * K₁), K₂] := ⟨_, rfl⟩
  have hTB : IsBlocked s T₀ := by
    subst hT₀; intro i j; fin_cases i <;> fin_cases j <;> simp [cT, cT₂, cT', cT'₂]
  have hRB : IsBlocked s R₀ := by
    subst hR₀; intro i j; fin_cases i <;> fin_cases j <;> simp [cR, cR₂, cR', cR'₂]
  have heB : IsBlocked s e₀ := by
    subst he₀; intro i j; fin_cases i <;> fin_cases j <;> simp [ce, ce₂, ce', ce'₂]
  have hKB : IsBlocked s K₀ := by
    subst hK₀; intro i j
    fin_cases i <;> fin_cases j <;> simp [cK, cK₂, cK', cK'₂, mul_assoc]
    rw [← mul_assoc, cK']
  have hTlow : IsLower (Rᵀ + R'ᵀ) := hR.isLower_transpose.add hR'.isLower_transpose
  have hKfull : chainSum (R + R')ᵀ X = blockSum K₀ := by
    rw [Matrix.transpose_add]
    refine (eq_chainSum hTlow hX ?_).symm
    have e : K₀ = T₀ + T₀ * X₀ * K₀ := by
      rw [hK₀, hT₀, hX₀]
      exact split_chain _ _ _ _ _ _ _ hK₁eq hK₂eq
    have e' : blockSum T₀ = Rᵀ + R'ᵀ := by subst hT₀; simp [blockSum, Fin.sum_univ_two]
    conv_lhs => rw [e, blockSum_add, blockSum_mul hdis (hTB.mul hXB) hKB,
      blockSum_mul hdis hTB hXB, hXsum, e']
  obtain ⟨G₁, hG₁⟩ : ∃ Z, Z = sideMatrix R X₁ := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ Z, Z = sideMatrix R' X₂ := ⟨_, rfl⟩
  obtain ⟨G₀, hG₀⟩ : ∃ Z : Matrix (Fin 2) (Fin 2) (Matrix ι ι k),
      Z = R₀ + K₀ * X₀ * R₀ + R₀ * X₀ * K₀ + K₀ * X₀ * R₀ * X₀ * K₀ := ⟨_, rfl⟩
  have hGB : IsBlocked s G₀ := hG₀ ▸
    ((hRB.add ((hKB.mul hXB).mul hRB)).add ((hRB.mul hXB).mul hKB)).add
      ((((hKB.mul hXB).mul hRB).mul hXB).mul hKB)
  have g00 : G₀ 0 0 = G₁ := by
    rw [hG₀, hG₁, sideMatrix_eq, ← hK₁, hR₀, hK₀, hX₀]
    simp [mul_assoc]
  have g01 : G₀ 0 1 = 0 := by
    rw [hG₀, hR₀, hK₀, hX₀]
    simp [mul_assoc]
  have g11 : G₀ 1 1 = G₂ := by
    rw [hG₀, hG₂, sideMatrix_eq, ← hK₂, hR₀, hK₀, hX₀]
    simp [mul_assoc]
  have hGfull : sideMatrix (R + R') X = blockSum G₀ := by
    rw [hG₀, blockSum_add, blockSum_add, blockSum_add,
      blockSum_mul hdis (((hKB.mul hXB).mul hRB).mul hXB) hKB,
      blockSum_mul hdis ((hKB.mul hXB).mul hRB) hXB, blockSum_mul hdis (hKB.mul hXB) hRB,
      blockSum_mul hdis (hRB.mul hXB) hKB, blockSum_mul hdis hKB hXB,
      blockSum_mul hdis hRB hXB, hXsum, sideMatrix_eq, hKfull]
    have e : blockSum R₀ = R + R' := by subst hR₀; simp [blockSum, Fin.sum_univ_two]
    rw [e]
  obtain ⟨d₁, hd₁⟩ : ∃ Z, Z = meanderMatrix R X₁ := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ Z, Z = meanderMatrix R' X₂ := ⟨_, rfl⟩
  obtain ⟨d₀, hd₀⟩ : ∃ Z : Matrix (Fin 2) (Fin 2) (Matrix ι ι k), Z = !![d₁, 0; Y, d₂] :=
    ⟨_, rfl⟩
  have hdexp : d₀ = upperBlocks G₀ + X₀ := by
    rw [hd₀, hd₁, hd₂, meanderMatrix, meanderMatrix, ← hG₁, ← hG₂, hX₀]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [upperBlocks, g00, g01, g11]
  have hdB : IsBlocked s d₀ := hdexp ▸ hGB.upperBlocks.add hXB
  have hdfull : meanderMatrix (R + R') X = blockSum d₀ := by
    rw [meanderMatrix, hGfull, upperPart_blockSum hGB hord, hdexp, blockSum_add, hXsum]
  obtain ⟨W₁, hW₁⟩ : ∃ Z, Z = lowerPart (d₁ * d₁) := ⟨_, rfl⟩
  obtain ⟨W₂, hW₂⟩ : ∃ Z, Z = lowerPart (d₂ * d₂) := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ Z : Matrix (Fin 2) (Fin 2) (Matrix ι ι k),
      Z = !![W₁, 0; Y * d₁ + d₂ * Y, W₂] := ⟨_, rfl⟩
  have hWexp : W₀ = lowerBlocks (d₀ * d₀) := by
    rw [hW₀, hW₁, hW₂, hd₀]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [lowerBlocks, Matrix.mul_apply, Fin.sum_univ_two]
  have hWB : IsBlocked s W₀ := hWexp ▸ (hdB.mul hdB).lowerBlocks
  have hWfull : lowerPart (meanderMatrix (R + R') X * meanderMatrix (R + R') X) = blockSum W₀ := by
    rw [hdfull, ← blockSum_mul hdis hdB hdB, hWexp, lowerPart_blockSum (hdB.mul hdB) hord]
  rw [hWfull, hKfull, hGfull, hdfull]
  rw [← hd₁, ← hW₁, ← hK₁, ← hG₁] at ihA
  rw [← hd₂, ← hW₂, ← hK₂, ← hG₂] at ihA'
  rw [← hd₁, ← hW₁, ← hK₁] at ihB
  rw [← hd₂, ← hW₂, ← hK₂] at ihB'
  constructor
  · rw [← blockSum_mul hdis hKB hWB, ← blockSum_mul hdis (hKB.mul hWB) hGB,
      ← blockSum_mul hdis hGB hWB, ← blockSum_mul hdis (hGB.mul hWB) hKB, ← blockSum_add,
      ← blockSum_mul hdis hdB hdB, upperPart_blockSum (hdB.mul hdB) hord,
      upperPart_blockSum (((hKB.mul hWB).mul hGB).add ((hGB.mul hWB).mul hKB)) hord]
    refine congrArg blockSum ?_
    simp only [upperPart_add] at ihA ihA'
    have hG0' : G₀ = !![G₁, 0; G₀ 1 0, G₂] := by
      conv_lhs => rw [Matrix.eta_fin_two G₀, g00, g01, g11]
    rw [hd₀, hK₀, hW₀, hG0']
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [upperBlocks, upperPart_add, Matrix.mul_apply, Fin.sum_univ_two, ihA, ihA']
  · have key : d₀ * K₀ + K₀ * d₀ = !![proj (s 0), 0; 0, proj (s 1)] + K₀ * W₀ * K₀ +
        (e₀ + K₀ * X₀ * e₀ + e₀ * X₀ * K₀ + K₀ * X₀ * e₀ * X₀ * K₀) := by
      rw [hd₀, hK₀, hW₀, hX₀, he₀]
      exact split_contraction add_self_eq_zero (hp ▸ ihB) (hq ▸ ihB') (hq ▸ cYl) (hp ▸ cYr)
    have e1 : blockSum (k := k) !![proj (s 0), 0; 0, proj (s 1)] =
        proj ((a ∪ a') ∪ (b ∪ b') ∪ (u ∪ u')) := by
      rw [hsum]; simp [blockSum, Fin.sum_univ_two]
    have e2 : blockSum e₀ = proj (u ∪ u') := by
      subst he₀
      rw [proj_union ((hdis 0 1 (by decide)).mono hu hu')]
      simp [blockSum, Fin.sum_univ_two]
    rw [← blockSum_mul hdis hdB hKB, ← blockSum_mul hdis hKB hdB, ← blockSum_add, key,
      blockSum_add, blockSum_add, blockSum_add, blockSum_add, blockSum_add, e1, e2,
      blockSum_mul hdis (hKB.mul hWB) hKB, blockSum_mul hdis hKB hWB,
      blockSum_mul hdis (((hKB.mul hXB).mul heB).mul hXB) hKB,
      blockSum_mul hdis ((hKB.mul hXB).mul heB) hXB, blockSum_mul hdis (hKB.mul hXB) heB,
      blockSum_mul hdis (heB.mul hXB) hKB, blockSum_mul hdis hKB hXB,
      blockSum_mul hdis heB hXB, e2, hXsum]

/-- **The perturbation identity.**  For a noncrossing matching and strictly lower data on its
points, the square of the differential above the diagonal is determined by the square below it,
and the chains contract the differential up to that and up to the unmatched points. -/
theorem IsMatching.perturbation {a b u : Finset ι} {R : Matrix ι ι k} (h : IsMatching a b u R) :
    HasPerturbation (a ∪ b ∪ u) u R := by
  induction h with
  | empty => simpa using hasPerturbation_of_card_le_one (s := (∅ : Finset ι)) (k := k) (by simp)
  | point i =>
    simpa using hasPerturbation_of_card_le_one (s := ({i} : Finset ι)) (k := k) (by simp)
  | @wrap a b R l r h hlr hin ih =>
    simpa using hasPerturbation_wrap h hlr hin (by simpa using ih)
  | append h h' hlt ih ih' => exact hasPerturbation_append h h' hlt ih ih'

end BorderedFloer.CurveFloer
