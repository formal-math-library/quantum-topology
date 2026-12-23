import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.Matrix

universe u

namespace OrthogonalSpectrum.ShiftBuild

/-- The entries of an orthogonal matrix lie in `[-1, 1]`. -/
theorem orthogonal_entry_mem_Icc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) : A i j ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (by simpa [Real.norm_eq_abs] using entry_norm_bound_of_unitary hA i j)

/-- The orthogonal group `O(n)` is a compact space. -/
theorem compactSpace_orthogonalGroup (n : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) := by
  have hcube : IsCompact (Set.univ.pi fun _ : Fin n =>
      Set.univ.pi fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆
      Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (-1 : ℝ) 1 :=
    fun A hA i _ j _ => orthogonal_entry_mem_Icc hA i j
  exact isCompact_iff_compactSpace.mp
    (hcube.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin n) (Fin n) ℝ)) hsub)

/-- The orthogonal group `O(n)` is a locally compact space. -/
theorem locallyCompactSpace_orthogonalGroup (n : ℕ) :
    LocallyCompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  haveI := compactSpace_orthogonalGroup n
  inferInstance

/-- The sphere `Sᵖ = (ℝᵖ)⁺` is a locally compact space. -/
theorem locallyCompactSpace_sphere (p : ℕ) : LocallyCompactSpace (OnePoint (Fin p → ℝ)) :=
  inferInstance

end OrthogonalSpectrum.ShiftBuild

namespace OrthogonalSpectrum.ShiftBuild

open CategoryTheory OnePoint

/-- At `p = 0` the permutation `1 ⊕ τ_{ℝᵐ,ℝ⁰}` is the identity. -/
theorem shiftPerm_zero (n m : ℕ) : shiftPerm (n := n) (p := 0) (k := n) rfl m = 1 := by
  ext i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i | i
  · have e : (finSumFinEquiv (m := n) (n := 0)).symm i = Sum.inl i :=
      finSumFinEquiv_symm_apply_castAdd (n := 0) i
    simp [shiftPerm, layoutTarget, layoutSource, e]
  · simp [shiftPerm, layoutTarget, layoutSource]

/-- The permutation matrix of the identity permutation is the unit of `O(N)`. -/
theorem permOrth_one (N : ℕ) : permOrth (1 : Equiv.Perm (Fin N)) = 1 :=
  Subtype.ext Matrix.permMatrix_one

/-- Permutation matrices turn composition of permutations around: `P(π ρ) = P(ρ) P(π)`. -/
theorem permOrth_mul {N : ℕ} (π ρ : Equiv.Perm (Fin N)) :
    permOrth (π * ρ) = permOrth ρ * permOrth π :=
  Subtype.ext (Matrix.permMatrix_mul π ρ)

/-- The block sum of two unit matrices is the unit matrix. -/
theorem blockOrth_one {n m k : ℕ} (h : n + m = k) :
    blockOrth h (1 : Matrix.orthogonalGroup (Fin n) ℝ) (1 : Matrix.orthogonalGroup (Fin m) ℝ)
      = 1 := by
  subst h
  apply Subtype.ext
  simp [blockOrth, blockSum, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- The block sum is multiplicative in both blocks at once. -/
theorem blockOrth_mul {n m k : ℕ} (h : n + m = k) (A A' : Matrix.orthogonalGroup (Fin n) ℝ)
    (B B' : Matrix.orthogonalGroup (Fin m) ℝ) :
    blockOrth h (A * A') (B * B') = blockOrth h A B * blockOrth h A' B' := by
  apply Subtype.ext
  simp only [blockOrth, blockSum, Submonoid.coe_mul, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

/-- The map `A ↦ A ⊕ B` from `O(n)` to `O(k)` is continuous. -/
theorem continuous_blockOrth_left {n m k : ℕ} (h : n + m = k)
    (B : Matrix.orthogonalGroup (Fin m) ℝ) :
    Continuous fun A : Matrix.orthogonalGroup (Fin n) ℝ => blockOrth h A B := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.matrix_fromBlocks continuous_const continuous_const
    continuous_const).matrix_reindex _ _

/-- The conjugation behind `σ_equivariant` of the shift, on matrices: `1 ⊕ τ` carries
`(A ⊕ 1_m) ⊕ B` to `(A ⊕ B) ⊕ 1_m`. -/
theorem blockSum_conj (n q m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin q) (Fin q) ℝ) :
    (blockSum (k := n + q + m) (by omega) (blockSum (k := n + m) rfl A 1) B).submatrix
      (shiftPerm (n := n) (p := q) rfl m) (shiftPerm (n := n) (p := q) rfl m) =
      blockSum rfl (blockSum rfl A B) (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  obtain ⟨i, rfl⟩ := (layoutTarget (n := n) (p := q) rfl m).symm.surjective i
  obtain ⟨j, rfl⟩ := (layoutTarget (n := n) (p := q) rfl m).symm.surjective j
  rcases i with ((i | i) | i) <;> rcases j with ((j | j) | j) <;>
    simp [blockSum, shiftPerm, layoutTarget, layoutSource, Matrix.one_apply]

/-- The conjugation behind `σ_equivariant` of the shift, in `O(k + m)`: for `C = A ⊕ B`,
`(1 ⊕ τ) · ((A ⊕ 1_m) ⊕ B) = (C ⊕ 1_m) · (1 ⊕ τ)`. -/
theorem permOrth_shiftPerm_conj {n q k : ℕ} (h : n + q = k) (m : ℕ)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (B : Matrix.orthogonalGroup (Fin q) ℝ)
    (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = blockSum h A.1 B.1) :
    permOrth (shiftPerm h m) * blockOrth (by omega : n + m + q = k + m) (blockOrth rfl A 1) B =
      blockOrth rfl C 1 * permOrth (shiftPerm h m) := by
  subst h
  apply Subtype.ext
  simp only [Submonoid.coe_mul, permOrth, blockOrth, hC, OneMemClass.coe_one]
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, ← blockSum_conj,
    Matrix.submatrix_submatrix]
  simp

/-- The permutation `π ⊕ 1_b` of `Fin c`, `a + b = c`. -/
def blockPerm {a b c : ℕ} (h : a + b = c) (π : Equiv.Perm (Fin a)) : Equiv.Perm (Fin c) :=
  (finSumFinEquiv.trans (finCongr h)).permCongr (Equiv.sumCongr π 1)

/-- The permutation matrix of `π ⊕ 1_b` is the block sum of the permutation matrix of `π` and
the unit. -/
theorem permOrth_blockPerm {a b c : ℕ} (h : a + b = c) (π : Equiv.Perm (Fin a)) :
    permOrth (blockPerm h π) = blockOrth h (permOrth π) 1 := by
  subst h
  apply Subtype.ext
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [blockPerm, permOrth, blockOrth, blockSum, PEquiv.toMatrix_apply, Matrix.one_apply,
      Equiv.permCongr_apply] <;> simp [Fin.ext_iff] <;> omega

/-- The coordinates of `π ⊕ 1_b`: `π` below `a`, the identity above. -/
theorem blockPerm_val {a b c : ℕ} (h : a + b = c) (π : Equiv.Perm (Fin a)) (i : Fin c) :
    (blockPerm h π i : ℕ) = if hi : (i : ℕ) < a then (π ⟨i, hi⟩ : ℕ) else i := by
  subst h
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i | i <;> simp [blockPerm, Equiv.permCongr_apply]

/-- The coordinates of `1 ⊕ τ_{ℝᵐ,ℝᵖ}`: fixed below `n`, moved up by `m` on the `ℝᵖ` block, and
moved down by `p` on the `ℝᵐ` block. -/
theorem shiftPerm_val {n p k : ℕ} (h : n + p = k) (m : ℕ) (i : Fin (k + m)) :
    (shiftPerm h m i : ℕ) =
      if (i : ℕ) < n then (i : ℕ) else if (i : ℕ) < n + p then (i : ℕ) + m else (i : ℕ) - p := by
  subst h
  obtain ⟨i, rfl⟩ := (layoutTarget (n := n) (p := p) rfl m).symm.surjective i
  rcases i with ((i | i) | i) <;> simp [shiftPerm, layoutTarget, layoutSource] <;>
    (try split_ifs) <;> omega

/-- Two shift permutations compose along `n + q = k`, `k + p = l` to one:
`(1 ⊕ τ_{ℝᵐ,ℝᵖ}) · ((1 ⊕ τ_{ℝᵐ,ℝ^q}) ⊕ 1_p) = 1 ⊕ τ_{ℝᵐ,ℝ^{q+p}}`. -/
theorem permOrth_shiftPerm_assoc {n q p k l : ℕ} (h₁ : n + q = k) (h₂ : k + p = l) (m : ℕ) :
    permOrth (shiftPerm h₂ m) *
        blockOrth (by omega : k + m + p = l + m) (permOrth (shiftPerm h₁ m)) 1 =
      permOrth (shiftPerm (by omega : n + (q + p) = l) m) := by
  rw [← permOrth_blockPerm, ← permOrth_mul]
  congr 1
  ext i
  simp only [Equiv.Perm.mul_apply, blockPerm_val, shiftPerm_val]
  split_ifs <;> omega

end OrthogonalSpectrum.ShiftBuild

namespace OrthogonalSpectrum.ShiftBuild

open OnePoint OrthogonalSpectrum OrthogonalSpectrum.ShiftBuild

variable (X : OrthogonalSpectrum.{u})

/-- Reading `X_a` as `X_b` is continuous. -/
theorem continuous_cast_level {a b : ℕ} (h : a = b) : Continuous (cast (congrArg X.X h)) := by
  subst h
  exact continuous_id

/-- Reading `X_a` as `X_b` sends the basepoint to the basepoint. -/
theorem cast_base {a b : ℕ} (h : a = b) : cast (congrArg X.X h) (X.base a) = X.base b := by
  subst h
  rfl

/-- Reading `X_a` as `X_b` and back is the identity. -/
theorem cast_symm_cast {a b : ℕ} (h : a = b) (x : X.X a) :
    cast (congrArg X.X h.symm) (cast (congrArg X.X h) x) = x := by
  subst h
  rfl

/-- Reading `X_a` as `X_b` and then `X_b` as `X_c` is reading `X_a` as `X_c`. -/
theorem cast_cast_level {a b c : ℕ} (h : a = b) (h' : b = c) (x : X.X a) :
    cast (congrArg X.X h') (cast (congrArg X.X h) x) = cast (congrArg X.X (h.trans h')) x := by
  subst h h'
  rfl

/-- The action on `X_a` is that of the underlying matrix: equal matrices act alike. -/
theorem act_congr_val {a : ℕ} {A B : Matrix.orthogonalGroup (Fin a) ℝ}
    (hAB : (A : Matrix (Fin a) (Fin a) ℝ) = B) (x : X.X a) : X.act a A x = X.act a B x := by
  rw [Subtype.ext hAB]

/-- Reading `X_a` as `X_b` carries the action of `A ∈ O(a)` to that of any `B ∈ O(b)` whose
matrix is `A` reindexed along `Fin a ≃ Fin b`. -/
theorem cast_act {a b : ℕ} (h : a = b) (A : Matrix.orthogonalGroup (Fin a) ℝ)
    (B : Matrix.orthogonalGroup (Fin b) ℝ)
    (hB : (B : Matrix (Fin b) (Fin b) ℝ) = Matrix.reindex (finCongr h) (finCongr h) A.1)
    (x : X.X a) : cast (congrArg X.X h) (X.act a A x) = X.act b B (cast (congrArg X.X h) x) := by
  subst h
  refine act_congr_val X ?_ x
  rw [hB]
  rfl

/-- Reading `X_a` as `X_b` carries the action of a permutation matrix `π` to that of the
permutation `π` conjugated by `Fin a ≃ Fin b`. -/
theorem cast_act_permOrth {a b : ℕ} (h : a = b) (π : Equiv.Perm (Fin a)) (x : X.X a) :
    cast (congrArg X.X h) (X.act a (permOrth π) x) =
      X.act b (permOrth (((finCongr h).symm.trans π).trans (finCongr h)))
        (cast (congrArg X.X h) x) := by
  subst h
  rfl

/-- Reading the target `X_k` of a structure map as `X_{k'}` is the structure map into
`X_{k'}`. -/
theorem cast_σ_target {n p k k' : ℕ} (hk : n + p = k) (h : k = k') (hk' : n + p = k')
    (x : X.X n) (v : OnePoint (Fin p → ℝ)) :
    cast (congrArg X.X h) (X.σ n p k hk x v) = X.σ n p k' hk' x v := by
  subst h
  rfl

/-- A structure map out of `X_{n'}` applied to `X_n` read as `X_{n'}` is the structure map
out of `X_n`. -/
theorem σ_cast_source {n n' p k : ℕ} (hn : n = n') (h' : n' + p = k) (h : n + p = k)
    (x : X.X n) (v : OnePoint (Fin p → ℝ)) :
    X.σ n' p k h' (cast (congrArg X.X hn) x) v = X.σ n p k h x v := by
  subst hn
  rfl

/-- Reading both ends of a structure map along `n = n'` and `k = k'`. -/
theorem cast_σ_cast {n n' p k k' : ℕ} (hn : n = n') (hk : k = k') (h : n + p = k)
    (h' : n' + p = k') (x : X.X n) (v : OnePoint (Fin p → ℝ)) :
    cast (congrArg X.X hk) (X.σ n p k h x v) = X.σ n' p k' h' (cast (congrArg X.X hn) x) v := by
  subst hn hk
  rfl

/-- The level `n` of `τ_{k,m}` is continuous. -/
theorem continuous_tauFun (k m n : ℕ) : Continuous (tauFun X k m n) :=
  (continuous_cast_level X (show n + (k + m) = n + m + k by omega)).comp
    (((X.continuous_act _).comp (continuous_const.prodMk continuous_id)).comp
      (continuous_cast_level X (show n + k + m = n + (k + m) by omega)))

/-- The level `n` of `τ_{k,m}` is based. -/
theorem tauFun_base (k m n : ℕ) : tauFun X k m n (X.base (n + k + m)) = X.base (n + m + k) := by
  unfold tauFun twist
  rw [cast_base X (show n + k + m = n + (k + m) by omega), X.act_base,
    cast_base X (show n + (k + m) = n + m + k by omega)]

end OrthogonalSpectrum.ShiftBuild

namespace OrthogonalSpectrum.ShiftBuild

/-- `finSumFinEquiv.symm` sends a coordinate below `a` to the left summand. -/
theorem finSumFinEquiv_symm_of_lt {a b : ℕ} (i : Fin (a + b)) (hi : (i : ℕ) < a) :
    finSumFinEquiv.symm i = Sum.inl ⟨i, hi⟩ := by
  rw [Equiv.symm_apply_eq]
  ext
  simp

/-- `finSumFinEquiv.symm` sends a coordinate at or above `a` to the right summand. -/
theorem finSumFinEquiv_symm_of_le {a b : ℕ} (i : Fin (a + b)) (hi : a ≤ (i : ℕ)) :
    finSumFinEquiv.symm i = Sum.inr ⟨i - a, by omega⟩ := by
  rw [Equiv.symm_apply_eq]
  ext
  simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
  omega

/-- The flip of `Fin (a + b)` moves a coordinate below `a` up by `b`. -/
theorem val_finAddFlip_of_lt {a b : ℕ} (c : Fin (a + b)) (hc : (c : ℕ) < a) :
    ((finAddFlip c : Fin (b + a)) : ℕ) = c + b := by
  have e : c = Fin.castAdd b ⟨c, hc⟩ := Fin.ext rfl
  rw [e, finAddFlip_apply_castAdd]
  simp only [Fin.val_natAdd, Fin.val_castAdd]
  omega

/-- The flip of `Fin (a + b)` moves a coordinate at or above `a` down by `a`. -/
theorem val_finAddFlip_of_le {a b : ℕ} (c : Fin (a + b)) (hc : a ≤ (c : ℕ)) :
    ((finAddFlip c : Fin (b + a)) : ℕ) = c - a := by
  have e : c = Fin.natAdd a ⟨c - a, by omega⟩ := Fin.ext (by simp only [Fin.val_natAdd]; omega)
  rw [e, finAddFlip_apply_natAdd]
  simp only [Fin.val_natAdd, Fin.val_castAdd]
  omega

end OrthogonalSpectrum.ShiftBuild
