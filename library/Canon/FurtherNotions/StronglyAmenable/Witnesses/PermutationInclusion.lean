import Canon.FurtherNotions.StronglyAmenable.Witnesses.DiagonalInclusion
import Canon.Subfactor.Witnesses.TwistedPermutation
import Canon.VonNeumann.Hyperfinite.Sanity

/-!
# Diagonal inclusions of the hyperfinite factor given by permutations

The left translation by a permutation `s` of `ℕ` normalises the hyperfinite factor `L(S_∞)` of the
finitary permutations, and acts on it as an outer automorphism unless `s` is finitary. A family of
`n` permutations `s p` so gives an inclusion `permSmall n ⊆ permLarge s` of index `n²`: the diagonal
copy of `L(S_∞)` in the operators on `n` copies of `ℓ²` whose entries are
`λ (s p) * x p q * λ (s q)⋆`, with `x p q` in `L(S_∞)`.

If the `s p` are the images of elements `g p` of a group `G` that acts on `ℕ` so that no `γ ≠ 1` is
finitary, the relative commutants of its Jones tower consist of the matrices whose entries vanish
between configurations with different words in the `g p`.
-/

open scoped ENNReal TensorProduct
open TensorTower MatrixAmplification Subfactor GroupVonNeumann

namespace ComparisonTheorems.StronglyAmenable

namespace DiagonalTower

/-- The left translations of `ℓ²(G)` are unitary. -/
theorem leftRegular_mem_unitary {G : Type*} [Group G] (s : G) :
    leftRegular G s ∈ unitary (GroupL2 G →L[ℂ] GroupL2 G) :=
  ⟨star_leftRegular_mul_self s, leftRegular_mul_star_self s⟩

/-- The sum of `n` copies of `ℓ²` of the permutations of `ℕ`. -/
abbrev PermSum (n : ℕ) : Type := PiLp 2 (fun _ : Fin n => GroupL2 (Equiv.Perm ℕ))

/-- The coordinates of the sum of `n` copies of `ℓ²` of the permutations of `ℕ`. -/
noncomputable abbrev permCoord (n : ℕ) : Fin n → GroupL2 (Equiv.Perm ℕ) →L[ℂ] PermSum n :=
  summand (Fin n) (GroupL2 (Equiv.Perm ℕ))

/-- The diagonal copy of the von Neumann algebra of the finitary permutations of `ℕ`. -/
noncomputable def permSmall (n : ℕ) : VonNeumannAlgebra (PermSum n) :=
  diagonalAlgebra (Fin n) (groupVN finitaryPerm)

/-- The operators with the entries `λ (s p) * x p q * λ (s q)⋆`, where the `x p q` lie in the von
Neumann algebra of the finitary permutations of `ℕ`. -/
noncomputable def permLarge {n : ℕ} (s : Fin n → Equiv.Perm ℕ) : VonNeumannAlgebra (PermSum n) :=
  matrices (turn (permCoord n) fun p => leftRegular (Equiv.Perm ℕ) (s p)) (groupVN finitaryPerm)

variable {n : ℕ} [NeZero n]

/-- The diagonal operators of the left translations by the permutations of `ℕ`, as unitaries of the
diagonal copy of the von Neumann algebra of all permutations. -/
noncomputable def translation (n : ℕ) [NeZero n] :
    Equiv.Perm ℕ →* unitary (Coeff (permCoord n) (groupVN ⊤)) where
  toFun s := ⟨⟨diag (permCoord n) (leftRegular (Equiv.Perm ℕ) s),
      (mem_diagonal_iff (isIsometryFamily_summand _ _)).2
        ⟨_, leftRegular_mem_groupVN (Subgroup.mem_top s), rfl⟩⟩,
    Subtype.ext (by
      change star (diag (permCoord n) _) * diag (permCoord n) _ = 1
      rw [star_diag, diag_mul (isIsometryFamily_summand _ _), star_leftRegular_mul_self,
        diag_one (isIsometryFamily_summand _ _)]),
    Subtype.ext (by
      change diag (permCoord n) _ * star (diag (permCoord n) _) = 1
      rw [star_diag, diag_mul (isIsometryFamily_summand _ _), leftRegular_mul_star_self,
        diag_one (isIsometryFamily_summand _ _)])⟩
  map_one' := Subtype.ext (Subtype.ext (by
    change diag (permCoord n) (leftRegular (Equiv.Perm ℕ) 1) = 1
    rw [leftRegular_one, diag_one (isIsometryFamily_summand _ _)]))
  map_mul' s t := Subtype.ext (Subtype.ext (by
    change diag (permCoord n) (leftRegular (Equiv.Perm ℕ) (s * t)) =
      diag (permCoord n) (leftRegular (Equiv.Perm ℕ) s) *
        diag (permCoord n) (leftRegular (Equiv.Perm ℕ) t)
    rw [leftRegular_mul, diag_mul (isIsometryFamily_summand _ _)]))

/-- The operator underlying a translation. -/
theorem coe_translation (s : Equiv.Perm ℕ) :
    ((translation n s : Coeff (permCoord n) (groupVN ⊤)) : PermSum n →L[ℂ] PermSum n) =
      diag (permCoord n) (leftRegular (Equiv.Perm ℕ) s) := rfl

/-- The elements of the diagonal copy of the von Neumann algebra of the finitary permutations. -/
noncomputable abbrev permCoeff (n : ℕ) : StarSubalgebra ℂ (Coeff (permCoord n) (groupVN ⊤)) :=
  smallCoeff (permCoord n) (groupVN ⊤) (groupVN finitaryPerm)

/-- The translations normalise the diagonal copy of the von Neumann algebra of the finitary
permutations. -/
theorem translation_mul_mul_star_mem (s : Equiv.Perm ℕ) (a) (ha : a ∈ permCoeff n) :
    (translation n s : Coeff (permCoord n) (groupVN ⊤)) * a *
      star (translation n s : Coeff (permCoord n) (groupVN ⊤)) ∈ permCoeff n := by
  have hv := isIsometryFamily_summand (Fin n) (GroupL2 (Equiv.Perm ℕ))
  obtain ⟨x, hx, hax⟩ := (mem_smallCoeff_iff hv).1 ha
  refine (mem_smallCoeff_iff hv).2 ⟨_, (leftRegular_mul_mul_star_mem finitaryPerm s hx).1, ?_⟩
  rw [← diag_mul hv, ← diag_mul hv, ← star_diag, ← hax]
  rfl

/-- The diagonal copy of the von Neumann algebra of the finitary permutations has trivial centre. -/
theorem exists_eq_smul_one_of_mem_permCoeff (a) (ha : a ∈ permCoeff n)
    (h : ∀ b ∈ permCoeff n, b * a = a * b) :
    ∃ c : ℂ, a = c • (1 : Coeff (permCoord n) (groupVN ⊤)) := by
  have hv := isIsometryFamily_summand (Fin n) (GroupL2 (Equiv.Perm ℕ))
  obtain ⟨c, hc⟩ := (isIIOneFactor_diagonal hv isIIOneFactor_groupVN_finitaryPerm).1
    (a : PermSum n →L[ℂ] PermSum n) ha (VonNeumannAlgebra.mem_commutant_iff.2 fun b hb => by
      obtain ⟨x, hx, rfl⟩ := (mem_diagonal_iff hv).1 hb
      exact congrArg Subtype.val (h ⟨diag (permCoord n) x,
        (mem_diagonal_iff hv).2 ⟨x, groupVN_mono le_top hx, rfl⟩⟩ hb))
  exact ⟨c, Subtype.ext hc⟩

/-- The translation by a permutation that is not finitary does not act on the diagonal copy of the
von Neumann algebra of the finitary permutations as an inner automorphism. -/
theorem eq_zero_of_forall_mul_eq_mul_translation {s : Equiv.Perm ℕ} (hs : s ∉ finitaryPerm) (y)
    (hy : y ∈ permCoeff n) (h : ∀ x ∈ permCoeff n, x * y =
      y * ((translation n s : Coeff (permCoord n) (groupVN ⊤)) * x *
        star (translation n s : Coeff (permCoord n) (groupVN ⊤)))) : y = 0 := by
  have hv := isIsometryFamily_summand (Fin n) (GroupL2 (Equiv.Perm ℕ))
  obtain ⟨z, hz, hyz⟩ := (mem_smallCoeff_iff hv).1 hy
  have h0 : z = 0 := eq_zero_of_forall_mul_eq_mul_conj finitaryPerm
    (fun g hg => finitaryPerm_conjClass_infinite g hg) hs hz fun x hx => by
      have h1 := congrArg Subtype.val (h ⟨diag (permCoord n) x,
        (mem_diagonal_iff hv).2 ⟨x, groupVN_mono le_top hx, rfl⟩⟩
        ((mem_smallCoeff_iff hv).2 ⟨x, hx, rfl⟩))
      refine diag_injective hv ?_
      rw [← diag_mul hv, ← diag_mul hv, ← diag_mul hv, ← diag_mul hv, ← star_diag, ← hyz]
      exact h1
  refine Subtype.ext (hyz.trans ?_)
  rw [h0]
  unfold diag
  simp

/-! ### The inclusion and its Jones tower -/

/-- The trace of the diagonal copy of the von Neumann algebra of all permutations of `ℕ`. -/
noncomputable def permCoeffTr (n : ℕ) [NeZero n] : Coeff (permCoord n) (groupVN ⊤) →ₗ[ℂ] ℂ :=
  JonesAmplification.traceFunctional (isTrace_diagonal (isIsometryFamily_summand (Fin n) _) 0
    (isTrace_groupVN (⊤ : Subgroup (Equiv.Perm ℕ))))

/-- The trace is normalised. -/
theorem permCoeffTr_one : permCoeffTr n 1 = 1 := JonesAmplification.traceFunctional_one _

/-- The trace is tracial. -/
theorem permCoeffTr_mul_comm (a b) : permCoeffTr n (a * b) = permCoeffTr n (b * a) :=
  JonesAmplification.traceFunctional_mul_comm _ a b

/-- The trace is positive and faithful. -/
theorem exists_pos_permCoeffTr (a : Coeff (permCoord n) (groupVN ⊤)) (ha : a ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ permCoeffTr n (star a * a) = r :=
  JonesAmplification.exists_pos_traceFunctional _ a ha

/-- The small algebra is a factor of type II₁. -/
theorem isIIOneFactor_permSmall : (permSmall n).IsIIOneFactor :=
  isIIOneFactor_diagonalAlgebra _ isIIOneFactor_groupVN_finitaryPerm

/-- The large algebra is a factor of type II₁. -/
theorem isIIOneFactor_permLarge (s : Fin n → Equiv.Perm ℕ) : (permLarge s).IsIIOneFactor :=
  isIIOneFactor_matrices (isIsometryFamily_turn (isIsometryFamily_summand _ _)
    fun p => leftRegular_mem_unitary (s p)) isIIOneFactor_groupVN_finitaryPerm

/-- The small algebra is hyperfinite. -/
theorem isHyperfiniteB_permSmall : (permSmall n).IsHyperfiniteB :=
  isHyperfinite_diagonalAlgebra _ VonNeumannAlgebra.isHyperfinite_groupVN_finitaryPerm

/-- The large algebra is hyperfinite. -/
theorem isHyperfiniteB_permLarge (s : Fin n → Equiv.Perm ℕ) : (permLarge s).IsHyperfiniteB :=
  isHyperfinite_matrices (isIsometryFamily_turn (isIsometryFamily_summand _ _)
    fun p => leftRegular_mem_unitary (s p))
    VonNeumannAlgebra.isHyperfinite_groupVN_finitaryPerm

/-- The index is `n²`. -/
theorem jonesIndex_permSmall_permLarge (s : Fin n → Equiv.Perm ℕ) :
    VonNeumannAlgebra.jonesIndex (permSmall n) (permLarge s) = (n : ℝ≥0∞) ^ 2 :=
  jonesIndex_diagonal_matrices_turn (isIsometryFamily_summand _ _)
    (fun p => leftRegular_mem_unitary (s p))
    (fun p _ hx => (leftRegular_mul_mul_star_mem finitaryPerm (s p) hx).1)
    (fun p _ hx => (leftRegular_mul_mul_star_mem finitaryPerm (s p) hx).2)
    isIIOneFactor_groupVN_finitaryPerm.2.2

/-- The tower of words in the translations is the Jones tower of the inclusion. -/
theorem isJonesTower_permSmall_permLarge {G : Type*} [Group G] (σ : G →* Equiv.Perm ℕ)
    (g : Fin n → G) :
    IsJonesTower (permSmall n) (permLarge fun p => σ (g p))
      (wordLevel (permCoeff n) fun p => (translation n).comp σ (g p))
      (fun k => jones n k ⊗ₜ[ℂ] (1 : Coeff (permCoord n) (groupVN ⊤)))
      (JonesAmplification.ampTr TensorTower.tr (permCoeffTr n)) :=
  isJonesTower_wordLevel (isIsometryFamily_summand _ _)
    (fun p => leftRegular_mem_unitary (σ (g p)))
    (fun p => leftRegular_mem_groupVN (Subgroup.mem_top (σ (g p))))
    (fun p _ hx => (leftRegular_mul_mul_star_mem finitaryPerm (σ (g p)) hx).1)
    (fun p _ hx => (leftRegular_mul_mul_star_mem finitaryPerm (σ (g p)) hx).2)
    isIIOneFactor_groupVN_finitaryPerm (groupVN_mono le_top) (fun _ => rfl) _

/-- A countable infinite group acts on `ℕ` so that no element but the unit is finitary: by left
translations of the group. -/
theorem exists_hom_perm_notMem_finitaryPerm (G : Type*) [Group G] [Countable G] [Infinite G] :
    ∃ σ : G →* Equiv.Perm ℕ, ∀ γ, γ ≠ 1 → σ γ ∉ finitaryPerm := by
  obtain ⟨e⟩ : Nonempty (G ≃ ℕ) := nonempty_equiv_of_countable
  refine ⟨e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G), fun γ hγ ⟨m, hm⟩ => hγ ?_⟩
  have h1 : e (γ * e.symm m) = m := hm m le_rfl
  exact mul_eq_right.1 (e.injective (h1.trans (e.apply_symm_apply m).symm))

end DiagonalTower

end ComparisonTheorems.StronglyAmenable
