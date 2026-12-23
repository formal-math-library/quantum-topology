import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift.Lambda

universe u

namespace OrthogonalSpectrum.ShiftBuild

open OnePoint OrthogonalSpectrum OrthogonalSpectrum.ShiftBuild

/-- The permutation of `τ_{k,m}` at level `n`, on `Fin (n + m + k)`: `twistPerm n k m`
read through `n + (k + m) = n + m + k`. -/
def tauPerm (n k m : ℕ) : Equiv.Perm (Fin (n + m + k)) :=
  ((finCongr (by omega : n + (k + m) = n + m + k)).symm.trans (twistPerm n k m)).trans
    (finCongr (by omega : n + (k + m) = n + m + k))

/-- The coordinates of `tauPerm n k m`: fixed below `n`, up by `k` on `[n, n + m)`, down by `m`
above. -/
theorem tauPerm_val (n k m : ℕ) (i : Fin (n + m + k)) :
    (tauPerm n k m i : ℕ) =
      if (i : ℕ) < n then (i : ℕ) else if (i : ℕ) < n + m then (i : ℕ) + k else (i : ℕ) - m := by
  simp only [tauPerm, twistPerm, Equiv.trans_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast]
  by_cases h1 : (i : ℕ) < n
  · rw [finSumFinEquiv_symm_of_lt _ (by simp; omega)]
    simp [h1]
  · rw [finSumFinEquiv_symm_of_le _ (by simp; omega)]
    by_cases h2 : (i : ℕ) < n + m
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd]
      rw [val_finAddFlip_of_lt _ (by simp; omega)]
      simp only [Fin.val_cast]
      split_ifs
      omega
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd]
      rw [val_finAddFlip_of_le _ (by simp; omega)]
      simp only [Fin.val_cast]
      split_ifs
      omega

/-- The flip of `Fin (m + k)`: up by `k` below `m`, down by `m` above. -/
def flipPerm (m k : ℕ) : Equiv.Perm (Fin (m + k)) :=
  finAddFlip.trans (finCongr (Nat.add_comm k m))

/-- The coordinates of the flip `flipPerm m k`. -/
theorem flipPerm_val (m k : ℕ) (j : Fin (m + k)) :
    (flipPerm m k j : ℕ) = if (j : ℕ) < m then (j : ℕ) + k else (j : ℕ) - m := by
  simp only [flipPerm, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  split_ifs with h
  · exact val_finAddFlip_of_lt j h
  · exact val_finAddFlip_of_le j (by omega)

/-- `tauPerm n k m` is `1_n ⊕ flip`. -/
theorem tauPerm_eq_blockPermRight (n k m : ℕ) :
    tauPerm n k m = blockPermRight (by omega : n + (m + k) = n + m + k) (flipPerm m k) := by
  ext i
  simp only [blockPermRight_val, tauPerm_val, flipPerm_val]
  split_ifs <;> omega

/-- The permutations of `τ_{k,m}` (read on `Fin (n + k + m)`) and `τ_{m,k}` are mutually
inverse. -/
theorem tauPerm_mul_tauPerm (n k m : ℕ) :
    ((finCongr (by omega : n + m + k = n + k + m)).symm.trans (tauPerm n k m)).trans
        (finCongr (by omega : n + m + k = n + k + m)) * tauPerm n m k = 1 := by
  ext i
  simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast, tauPerm_val, Equiv.Perm.coe_one, id_eq]
  split_ifs <;> omega

variable (X : OrthogonalSpectrum.{u})

/-- The level `n` of `τ_{k,m}` is the action of `tauPerm n k m` after reading `X_{n+k+m}` as
`X_{n+m+k}`. -/
theorem tauFun_eq (k m n : ℕ) (x : X.X (n + k + m)) :
    tauFun X k m n x = X.act (n + m + k) (permOrth (tauPerm n k m))
      (cast (congrArg X.X (by omega : n + k + m = n + m + k)) x) := by
  unfold tauFun twist
  rw [cast_act_permOrth, cast_cast_level]
  all_goals first | rfl | omega

/-- Two permutation actions in a row are the action of the product, taken the other way round. -/
theorem act_permOrth_act_permOrth {N : ℕ} (π ρ : Equiv.Perm (Fin N)) (x : X.X N) :
    X.act N (permOrth π) (X.act N (permOrth ρ) x) = X.act N (permOrth (ρ * π)) x := by
  rw [← X.act_mul, ← permOrth_mul]

end OrthogonalSpectrum.ShiftBuild

namespace OrthogonalSpectrum.ShiftBuild

open OnePoint OrthogonalSpectrum OrthogonalSpectrum.ShiftBuild

/-- The entries of `A ⊕ 1`: those of `A` on the first block, of the unit matrix off it. -/
theorem blockSum_one_apply {a b N : ℕ} (h : a + b = N) (A : Matrix (Fin a) (Fin a) ℝ)
    (i j : Fin N) :
    blockSum h A 1 i j =
      if hi : (i : ℕ) < a then (if hj : (j : ℕ) < a then A ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else (if (i : ℕ) = j then 1 else 0) := by
  subst h
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [blockSum, Matrix.one_apply, Fin.ext_iff]
  split_ifs with hh
  · have := j.isLt
    omega
  · exact (if_neg hh).symm

/-- `(A ⊕ 1_b) ⊕ 1_c`, read along `a + b + c = N`, is `A ⊕ 1_d` for `a + d = N`. -/
theorem reindex_blockSum_blockSum_one {a b c d N : ℕ} (e : a + b + c = N) (hN : a + d = N)
    (A : Matrix (Fin a) (Fin a) ℝ) :
    Matrix.reindex (finCongr e) (finCongr e)
        (blockSum rfl (blockSum rfl A (1 : Matrix (Fin b) (Fin b) ℝ))
          (1 : Matrix (Fin c) (Fin c) ℝ)) = blockSum hN A 1 := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
    blockSum_one_apply, Fin.val_cast]
  split_ifs <;> first | rfl | omega

/-- `(A ⊕ 1_m) ⊕ 1_k` is `A ⊕ 1_{m+k}` in `O(n + m + k)`. -/
theorem blockOrth_blockOrth_one (n m k : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    blockOrth (rfl : n + m + k = n + m + k)
        (blockOrth (rfl : n + m = n + m) A (1 : Matrix.orthogonalGroup (Fin m) ℝ))
        (1 : Matrix.orthogonalGroup (Fin k) ℝ) =
      blockOrth (by omega : n + (m + k) = n + m + k) A 1 := by
  apply Subtype.ext
  have e := reindex_blockSum_blockSum_one (b := m) (c := k) (rfl : n + m + k = n + m + k)
    (by omega : n + (m + k) = n + m + k) A.1
  simp only [finCongr_refl, Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl,
    Matrix.submatrix_id_id] at e
  exact e

variable (X : OrthogonalSpectrum.{u})

/-- The level `n` of `τ_{k,m}` is `O(n)`-equivariant: it carries `(A ⊕ 1_k) ⊕ 1_m` to
`(A ⊕ 1_m) ⊕ 1_k`. -/
theorem tauFun_act (k m n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : X.X (n + k + m)) :
    tauFun X k m n (X.act (n + k + m) (blockOrth rfl (blockOrth rfl A 1) 1) x) =
      X.act (n + m + k) (blockOrth rfl (blockOrth rfl A 1) 1) (tauFun X k m n x) := by
  have hN : n + (m + k) = n + m + k := by omega
  rw [tauFun_eq, tauFun_eq, cast_act X (by omega : n + k + m = n + m + k)
      (blockOrth rfl (blockOrth rfl A 1) 1) (blockOrth hN A 1)
      (reindex_blockSum_blockSum_one _ hN A.1).symm, blockOrth_blockOrth_one,
    ← X.act_mul, ← X.act_mul, tauPerm_eq_blockPermRight, permOrth_blockPermRight,
    ← blockOrth_mul, ← blockOrth_mul, one_mul, mul_one, mul_one, one_mul]

end OrthogonalSpectrum.ShiftBuild

namespace OrthogonalSpectrum.ShiftBuild

open CategoryTheory OnePoint OrthogonalSpectrum OrthogonalSpectrum.ShiftBuild

/-- The coordinates of the permutation on the source side of the structure-map square of
`τ_{k,m}`: `X_{l+m+k}` read from the layout `(n, k, m, p)` into `(n, p, m, k)`. -/
theorem tauσ_perm_left (n k m p l : ℕ) (h : n + p = l) (j : Fin (l + m + k)) :
    ((shiftPerm (by omega : n + k + p = l + k) m)
      ((blockPerm (rfl : l + k + m = l + k + m) (shiftPerm h k))
        (Fin.cast (by omega) ((tauPerm l k m) j))) : ℕ) =
      if (j : ℕ) < n then (j : ℕ) else if (j : ℕ) < n + p then (j : ℕ) + k + m
      else if (j : ℕ) < n + p + m then (j : ℕ) + k - p else (j : ℕ) - p - m := by
  have := j.isLt
  simp only [shiftPerm_val, blockPerm_val, tauPerm_val, Fin.val_cast]
  split_ifs <;> omega

/-- The coordinates of the permutation on the target side of the structure-map square of
`τ_{k,m}`: the same as on the source side. -/
theorem tauσ_perm_right (n k m p l : ℕ) (h : n + p = l) (j : Fin (l + m + k)) :
    ((blockPerm (by omega : n + m + k + p = l + m + k) (tauPerm n k m))
      ((shiftPerm (by omega : n + m + p = l + m) k)
        ((blockPerm (rfl : l + m + k = l + m + k) (shiftPerm h m)) j)) : ℕ) =
      if (j : ℕ) < n then (j : ℕ) else if (j : ℕ) < n + p then (j : ℕ) + k + m
      else if (j : ℕ) < n + p + m then (j : ℕ) + k - p else (j : ℕ) - p - m := by
  have := j.isLt
  simp only [shiftPerm_val, blockPerm_val, tauPerm_val]
  split_ifs <;> omega

variable (X : OrthogonalSpectrum.{u})

/-- The level maps of `τ_{k,m}` commute with the structure maps of `sh_k sh_m X` and
`sh_m sh_k X` (both written out on `X`). -/
theorem tauFun_σ (k m n p l : ℕ) (h : n + p = l) (x : X.X (n + k + m))
    (v : OnePoint (Fin p → ℝ)) :
    tauFun X k m l (X.act (l + k + m) (blockOrth rfl (permOrth (shiftPerm h k)) 1)
        (X.act (l + k + m) (permOrth (shiftPerm (by omega : n + k + p = l + k) m))
          (X.σ (n + k + m) p (l + k + m) (by omega) x v))) =
      X.act (l + m + k) (blockOrth rfl (permOrth (shiftPerm h m)) 1)
        (X.act (l + m + k) (permOrth (shiftPerm (by omega : n + m + p = l + m) k))
          (X.σ (n + m + k) p (l + m + k) (by omega) (tauFun X k m n x) v)) := by
  have eL : l + k + m = l + m + k := by omega
  have eN : n + k + m = n + m + k := by omega
  have hσ : n + k + m + p = l + m + k := by omega
  rw [tauFun_eq, tauFun_eq]
  simp only [← permOrth_blockPerm]
  simp only [act_permOrth_act_permOrth]
  rw [cast_act_permOrth X eL, cast_σ_target X _ eL hσ, σ_act_left,
    ← permOrth_blockPerm, σ_cast_source X eN _ hσ]
  simp only [act_permOrth_act_permOrth]
  refine congrArg (fun π => X.act (l + m + k) (permOrth π) _) ?_
  ext i
  simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast]
  exact (tauσ_perm_left n k m p l h i).trans (tauσ_perm_right n k m p l h i).symm

/-- `τ_{m,k} ∘ τ_{k,m}` is the identity on levels. -/
theorem tauFun_tauFun (k m n : ℕ) (x : X.X (n + k + m)) :
    tauFun X m k n (tauFun X k m n x) = x := by
  rw [tauFun_eq X m k n, tauFun_eq X k m n,
    cast_act_permOrth X (by omega : n + m + k = n + k + m),
    act_permOrth_act_permOrth, tauPerm_mul_tauPerm, permOrth_one, X.act_one,
    cast_cast_level X (by omega : n + k + m = n + m + k)
      (by omega : n + m + k = n + k + m)]
  exact cast_eq _ _

/-- The levels `tauFun X k m` are a morphism `sh_k (sh_m X) ⟶ sh_m (sh_k X)`. -/
theorem tauFun_homFields (k m : ℕ) (hm : ShiftAxioms X m) (hk : ShiftAxioms X k)
    (hmk : ShiftAxioms (shift hm) k) (hkm : ShiftAxioms (shift hk) m) :
    HomFields (shift hmk) (shift hkm) (tauFun X k m) where
  continuous_f := continuous_tauFun X k m
  f_base := tauFun_base X k m
  f_act n A x := tauFun_act X k m n A x
  f_σ n p l h x v := tauFun_σ X k m n p l h x v

/-- `τ_{k,m} : sh_k (sh_m X) ≅ sh_m (sh_k X)` (`TwistStatement`), for every `X`, `k` and `m`.
See more: Schwede, Global homotopy theory, (3.1.26).
Catalogue: ht-con-shift-commutation-isomorphism-k-v-sh-k-sh-v-x-sh-v-sh-k-x. -/
theorem twistStatement (k m : ℕ) : TwistStatement X k m := fun hm hk hmk hkm =>
  ⟨tauFun_homFields X k m hm hk hmk hkm, tauFun_homFields X m k hk hm hkm hmk,
    tauFun_tauFun X k m, tauFun_tauFun X m k⟩

/-- The trivial case `k = 0`: `τ_{0,m}` is the identity of `X_{n+m}` up to reading
`n + 0 + m` as `n + m + 0`. -/
theorem tauFun_zero_left (m n : ℕ) (x : X.X (n + 0 + m)) :
    tauFun X 0 m n x = cast (congrArg X.X (by omega : n + 0 + m = n + m + 0)) x := by
  rw [tauFun_eq]
  have e : tauPerm n 0 m = 1 := by
    ext i
    simp only [tauPerm_val, Equiv.Perm.coe_one, id_eq]
    split_ifs <;> omega
  rw [e, permOrth_one, X.act_one]

end OrthogonalSpectrum.ShiftBuild

namespace OrthogonalSpectrum.ShiftBuild

open CategoryTheory OnePoint

/-- The entries of `1 ⊕ B`: those of `B` on the second block, of the unit matrix off it. -/
theorem blockSum_one_left_apply {a b N : ℕ} (h : a + b = N) (B : Matrix (Fin b) (Fin b) ℝ)
    (i j : Fin N) :
    blockSum h 1 B i j =
      if hi : a ≤ (i : ℕ) then
        (if hj : a ≤ (j : ℕ) then
          B ⟨i - a, by have := i.isLt; omega⟩ ⟨j - a, by have := j.isLt; omega⟩ else 0)
      else (if (i : ℕ) = j then 1 else 0) := by
  subst h
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [blockSum, Matrix.one_apply, Fin.ext_iff]
  all_goals have hi : ¬ a ≤ (i : ℕ) := by have := i.isLt; omega
  all_goals rw [dif_neg hi]
  all_goals (split_ifs <;> simp_all)

/-- `1_{a+b} ⊕ B` read along two proofs of `a + b + c = N` and `a + b + c = N'`, `N = N'`. -/
theorem blockSum_congr_target {a b N N' : ℕ} (h : a + b = N) (h' : a + b = N') (e : N = N')
    (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) :
    blockSum h' A B = Matrix.reindex (finCongr e) (finCongr e) (blockSum h A B) := by
  subst e
  simp

/-- `P_τ` conjugates `1_{n+k} ⊕ R` to `(1_n ⊕ R) ⊕ 1_k`, entry by entry. -/
theorem blockSum_tauPerm_conj (n k m : ℕ) (R : Matrix (Fin m) (Fin m) ℝ) :
    (blockSum (by omega : n + k + m = n + m + k) (1 : Matrix (Fin (n + k)) (Fin (n + k)) ℝ)
        R).submatrix (tauPerm n k m) (tauPerm n k m) =
      blockSum rfl (blockSum rfl (1 : Matrix (Fin n) (Fin n) ℝ) R)
        (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext i j
  have hi := tauPerm_val n k m i
  have hj := tauPerm_val n k m j
  have := i.isLt
  have := j.isLt
  simp only [Matrix.submatrix_apply, blockSum_one_apply, blockSum_one_left_apply]
  split_ifs at hi hj <;> split_ifs <;> simp_all <;> first
    | omega
    | (congr 1 <;> ext <;> simp only <;> omega)

/-- `P_τ · (1_{n+k} ⊕ R) = ((1_n ⊕ R) ⊕ 1_k) · P_τ` in `O(n + m + k)`. -/
theorem permOrth_tauPerm_conj (n k m : ℕ) (R : Matrix.orthogonalGroup (Fin m) ℝ) :
    permOrth (tauPerm n k m) * blockOrth (by omega : n + k + m = n + m + k) 1 R =
      blockOrth rfl (blockOrth rfl 1 R) 1 * permOrth (tauPerm n k m) := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, permOrth, blockOrth, OneMemClass.coe_one]
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, ← blockSum_tauPerm_conj,
    Matrix.submatrix_submatrix]
  simp

/-- A morphism commutes with reading `X_a` as `X_b` along `a = b`. -/
theorem hom_f_cast {Y Z : OrthogonalSpectrum.{u}} (f : Y ⟶ Z) {a b : ℕ} (h : a = b)
    (x : Y.X a) : f.f b (cast (congrArg Y.X h) x) = cast (congrArg Z.X h) (f.f a x) := by
  subst h
  rfl

variable {G : Type} [Group G] (X : GSpectrum.{u} G) {m : ℕ}
  (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- `τ_{k,V} : sh_k (sh_V X) → sh_V (sh_k X)` commutes with the actions of `G`
(`TwistGStatement`).
See more: Schwede, Global homotopy theory, (3.1.26).
Catalogue: ht-con-shift-commutation-isomorphism-k-v-sh-k-sh-v-x-sh-v-sh-k-x. -/
theorem twistGStatement (k : ℕ) : TwistGStatement X ρ k := fun g n x => by
  have e : n + k + m = n + m + k := by omega
  rw [tauFun_eq, tauFun_eq, cast_act X.V e (blockOrth rfl 1 (ρ g))
      (blockOrth e 1 (ρ g)) (blockSum_congr_target rfl e e _ _), (X.ρ g).f_act, hom_f_cast,
    ← X.V.act_mul, ← X.V.act_mul, permOrth_tauPerm_conj]
  all_goals omega

end OrthogonalSpectrum.ShiftBuild
