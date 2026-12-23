import Canon.Lemmas.ComplementaryLemmas.Automorphic.EisensteinTwo
import Canon.Lemmas.ComplementaryLemmas.Automorphic.LevelGroup
import Canon.Lemmas.ComplementaryLemmas.Automorphic.WeightTwo

/-!
# The class of the Eisenstein series of weight two of level `K₀(N)`

For `G = GL₂` over `ℚ`, `K_∞ = SO(2)` and the level `K₀(N)` with `N > 1`, the smooth automorphic
function `φ` of the Eisenstein series `E₂(τ) - N E₂(N τ)`, which is invariant under `GL₂(ℚ)` and the
positive scalars, gives a nonzero class `X ↦ η(X) φ` of degree one with trivial coefficients. The
form `η` on the Lie algebra of `GL₂(ℝ)` is complex-valued: it is the holomorphic differential of the
upper half plane at `i`.

## Main results

* `ComplementaryLemmas.isNonzeroClass_eisensteinTwo`: the class is nonzero.
-/

open AutomorphicForm IsDedekindDomain ModularForm UpperHalfPlane
open scoped Manifold MatrixGroups

noncomputable section

namespace ComplementaryLemmas

/-- The group `GL₂(ℚ)` in `GL₂(ℝ) × GL₂(𝔸_f)`, embedded diagonally. -/
def rationalGroup : Subgroup (PlaneEndˣ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :=
  ((planeToGL.symm.toMonoidHom.comp (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ))).prod
    (Matrix.GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)))).range

/-- The positive scalars in `GL₂(ℝ)`. -/
def planeScalars : Subgroup PlaneEndˣ :=
  (Units.posSubgroup ℝ).map (Units.map (algebraMap ℝ PlaneEnd : ℝ →* PlaneEnd))

/-- The group `SO(2)` of rotations in `GL₂(ℝ)`. -/
def planeRotations : Subgroup PlaneEndˣ :=
  (Matrix.specialOrthogonalGroup (Fin 2) ℝ).units.comap planeToGL.toMonoidHom

/-- The entries of a rotation. -/
theorem entry_of_mem_planeRotations {k : PlaneEndˣ} (hk : k ∈ planeRotations) :
    entry 0 0 k = entry 1 1 k ∧ entry 0 1 k = -entry 1 0 k := by
  have h := Matrix.mem_specialOrthogonalGroup_fin_two_iff.1 hk.1
  exact ⟨h.1, h.2.1⟩

/-- The Lie algebra of the skew-symmetric matrices in that of `GL₂(ℝ)`. -/
def planeSkew : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, PlaneEnd) PlaneEndˣ) where
  carrier := {X | ∀ i j, entry i j (@id PlaneEnd X) = -entry j i (@id PlaneEnd X)}
  zero_mem' i j := by
    change entry i j 0 = -entry j i 0
    rw [map_zero, map_zero, neg_zero]
  add_mem' {X Y} hX hY i j := by
    change entry i j (@id PlaneEnd X + @id PlaneEnd Y) =
      -entry j i (@id PlaneEnd X + @id PlaneEnd Y)
    rw [map_add, map_add, hX i j, hY i j, neg_add]
  smul_mem' c X hX i j := by
    change entry i j (c • @id PlaneEnd X) = -entry j i (c • @id PlaneEnd X)
    rw [map_smul, map_smul, hX i j, smul_neg]
  lie_mem' {X Y} hX hY i j := by
    rw [Units.lie_eq_mul_sub_mul]
    change entry i j (@id PlaneEnd X * @id PlaneEnd Y - @id PlaneEnd Y * @id PlaneEnd X) =
      -entry j i (@id PlaneEnd X * @id PlaneEnd Y - @id PlaneEnd Y * @id PlaneEnd X)
    simp only [map_sub, entry_mul]
    rw [hX i 0, hX i 1, hX 0 j, hX 1 j, hY i 0, hY i 1, hY 0 j, hY 1 j]
    ring

/-- The scalars act trivially in weight two. -/
theorem slash_scalar (f : ℍ → ℂ) (r : ℝˣ) :
    f ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.scalar (Fin 2) r = f := by
  ext τ
  have h0 : (r : ℝ) ≠ 0 := r.ne_zero
  have hr : ((r : ℝ) : ℂ) ≠ 0 := mod_cast h0
  have hd : (Matrix.GeneralLinearGroup.scalar (Fin 2) r).det.val = (r : ℝ) ^ 2 := by simp
  rw [slash_apply, glScalar_smul, denom_scalar, σ, hd, if_pos (by positivity),
    abs_of_nonneg (by positivity)]
  change f τ * _ * _ = f τ
  push_cast
  rw [zpow_one, zpow_neg, zpow_ofNat, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr), mul_one]

/-- The operator on the plane of a scalar matrix. -/
theorem planeToGL_scalar (r : ℝˣ) :
    planeToGL (Units.map (algebraMap ℝ PlaneEnd : ℝ →* PlaneEnd) r) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) r := by
  ext i j
  change algebraMap ℝ PlaneEnd r (Pi.single j 1) i = _
  rw [Algebra.algebraMap_eq_smul_one]
  fin_cases i <;> fin_cases j <;> simp

/-- The positive scalars are central in `GL₂(ℝ)`. -/
instance : (planeScalars.prod (⊥ : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))).Normal := by
  refine ⟨fun x hx g => ?_⟩
  have h : g * x = x * g := by
    obtain ⟨⟨r, -, h1⟩, h2⟩ := hx
    refine Prod.ext (Units.ext ?_) ?_
    · rw [Prod.fst_mul, Prod.fst_mul, ← h1]
      exact (Algebra.commutes (r : ℝ) (g.1 : PlaneEnd)).symm
    · rw [Prod.snd_mul, Prod.snd_mul, Subgroup.mem_bot.1 h2, mul_one, one_mul]
  rwa [h, mul_inv_cancel_right]

variable (N : ℕ) [NeZero N]

/-- The series `E₂(τ) - N E₂(N τ)` is invariant under the elements of `GL₂(ℚ)` and the positive
scalars with finite component in `K₀(N)`. -/
theorem eisensteinTwo_slash_rational (γ : PlaneEndˣ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (hγ : γ ∈ rationalGroup ⊔ planeScalars.prod ⊥) (hK : γ.2 ∈ levelGroup N) :
    eisensteinTwo N ∣[(2 : ℤ)] planeToGL γ.1 = eisensteinTwo N := by
  obtain ⟨x, ⟨δ, rfl⟩, y, ⟨⟨r, -, h1⟩, h2⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hγ
  rw [Prod.snd_mul, Subgroup.mem_bot.1 h2, mul_one] at hK
  obtain ⟨A, hA, hd, hN⟩ := exists_int_of_mem_levelGroup N hK
  rw [Prod.fst_mul, ← h1, map_mul, planeToGL_scalar, SlashAction.slash_mul,
    eisensteinTwo_slash_int N (A := A) ?_ hd hN, slash_scalar]
  change _ = ((planeToGL (planeToGL.symm _) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  rw [MulEquiv.apply_symm_apply]
  ext i j
  change (A i j : ℝ) = algebraMap ℚ ℝ (δ i j)
  rw [← hA]
  simp

/-- A skew-symmetric matrix is tangent to the rotations, which fix `i`. -/
theorem dzForm_of_mem_planeSkew {X : GroupLieAlgebra 𝓘(ℝ, PlaneEnd) PlaneEndˣ}
    (hX : X ∈ planeSkew) : dzForm (@id PlaneEnd X) = 0 := by
  have h0 : entry 0 0 (@id PlaneEnd X) = 0 := self_eq_neg.1 (hX 0 0)
  have h1 : entry 1 1 (@id PlaneEnd X) = 0 := self_eq_neg.1 (hX 1 1)
  rw [dzForm, h0, h1, hX 0 1]
  simp

omit [NeZero N] in
/-- The unipotent matrix `(1, n; 0, 1)` is in `K₀(N)`. -/
theorem upperRightHom_mem_levelGroup (n : ℤ) :
    Matrix.GeneralLinearGroup.upperRightHom (n : FiniteAdeleRing ℤ ℚ) ∈ levelGroup N := by
  have h : ∀ m : ℤ, !![1, (m : FiniteAdeleRing ℤ ℚ); 0, 1] ∈ levelOrder N := fun m => by
    refine ⟨fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      exacts [one_mem _, intCast_mem _ m, zero_mem _, one_mem _]
    · simp [zero_mem]
  refine ⟨h n, ?_⟩
  change !![1, -(n : FiniteAdeleRing ℤ ℚ); 0, 1] ∈ levelOrder N
  rw [← Int.cast_neg]
  exact h (-n)

/-- For `N > 1` the series `E₂(τ) - N E₂(N τ)` gives a nonzero class of degree one. -/
theorem isNonzeroClass_eisensteinTwo (hN : 1 < N)
    (b : GKAction (GroupLieAlgebra 𝓘(ℝ, PlaneEnd) PlaneEndˣ) planeRotations
      (unitsAd planeRotations) ℂ) (hbl : ∀ X, b.lie X = 0) (hbr : ∀ k, b.rep k = 1)
    (F : GroupLieAlgebra 𝓘(ℝ, PlaneEnd) PlaneEndˣ [⋀^Fin 1]→ₗ[ℝ] TensorProduct ℂ
      (smoothAutomorphicFunctions 𝓘(ℝ, PlaneEnd) (rationalGroup ⊔ planeScalars.prod ⊥)
        (levelGroup N)) ℂ)
    (hF : ∀ X, F ![X] = dzForm (@id PlaneEnd X) • slashLift (isOpen_levelGroup N)
      (mdifferentiable_eisensteinTwo N) (eisensteinTwo_slash_rational N) ⊗ₜ[ℂ] (1 : ℂ)) :
    ((rightRegular (unitsDatum PlaneEnd) (isOpen_levelGroup N)
      (unitsDatum_exp_ad planeRotations)).tensor b).IsNonzeroClass planeSkew 1 F := by
  refine isNonzeroClass_slashLift (isOpen_levelGroup N) (mdifferentiable_eisensteinTwo N)
    (eisensteinTwo_slash_rational N) (fun k hk => entry_of_mem_planeRotations hk) planeSkew
    (fun X hX => dzForm_of_mem_planeSkew hX) b hbl hbr (upperRightHom_mem_levelGroup N 1)
    (h := 1) (Subgroup.mem_sup_left ⟨Matrix.GeneralLinearGroup.upperRightHom 1, ?_⟩) ?_ F hF
  · refine Prod.ext (congrArg planeToGL.symm ?_) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
  · rw [integral_eisensteinTwo, sub_ne_zero]
    exact_mod_cast hN.ne

end ComplementaryLemmas
