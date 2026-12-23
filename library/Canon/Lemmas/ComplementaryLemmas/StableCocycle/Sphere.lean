/-
A stable cocycle of the sphere spectrum.
-/
import Canon.Lemmas.ComplementaryLemmas.StableCocycle.Basic
import Canon.Lemmas.ComplementaryLemmas.StableCocycle.Volume

/-!
# A stable cocycle of the sphere spectrum

The level `n` of the sphere spectrum is the cube of dimension `n` with its boundary collapsed. The
signed volume of a simplex, with a factor, is a stable cocycle.

## Main definitions

* `ComplementaryLemmas.StableCocycle.sphereCocycle`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.SymmetricSpectrum ComplementaryLemmas.SymmetricSmash

noncomputable section

namespace ComplementaryLemmas.StableCocycle

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {n m : ℕ}

/-- The values of a simplex of the interval on the vertices. -/
def heights (t : (Δ[1] : SSet.{u}) _⦋m⦌) (i : Fin (m + 1)) : ℚ :=
  ((t i : Fin 2) : ℕ)

/-- The factor of the volume. -/
def factor (n : ℕ) : ℚ :=
  match n with
  | 0 => 1
  | n + 1 => (-1) ^ n * factor n / (n + 1)

/-- The volume of a simplex of the cube, with a factor. -/
def cubeVolume (v : Fin n → (Δ[1] : SSet.{u}) _⦋n⦌) : ℚ :=
  factor n * volume n fun i => heights (v i)

/-- A simplex of the boundary of the cube has no volume. -/
theorem cubeVolume_eq_zero {v : Fin n → (Δ[1] : SSet.{u}) _⦋n⦌}
    (h : ¬∀ i, CubeInterior _ (v i)) : cubeVolume v = 0 := by
  simp only [not_forall, not_not] at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 hi
  have h (l : Fin (n + 1)) : v i l ≠ j := fun h => hj ⟨l, h⟩
  rw [cubeVolume, volume_eq_zero (j := i) (c := 1 - (j : ℕ)) _ fun l => ?_, mul_zero]
  have := h l
  rw [heights]
  generalize (v i l : Fin 2) = a at this ⊢
  fin_cases a <;> fin_cases j <;> simp at this ⊢

/-- The volume of a simplex of the sphere. -/
def sphereVolume (x : (sphereLevel.{u} n) _⦋n⦌) : ℚ :=
  Option.elim x 0 fun v => cubeVolume v.1

/-- The volume of a tuple, as a simplex of the sphere. -/
theorem sphereVolume_normalize (v : Fin n → (Δ[1] : SSet.{u}) _⦋n⦌) :
    sphereVolume (OpenCube.normalize v) = cubeVolume v := by
  rw [OpenCube.normalize]
  split_ifs with h
  · rfl
  · exact (cubeVolume_eq_zero h).symm

/-- The volume of a suspended tuple. -/
theorem sphereVolume_snoc (v : Fin n → (Δ[1] : SSet.{u}) _⦋n + 1⦌)
    (t : (Δ[1] : SSet.{u}) _⦋n + 1⦌) :
    sphereVolume (OpenCube.lift (fun v => Fin.snoc (α := fun _ => _) v t) (OpenCube.normalize v)) =
      cubeVolume (Fin.snoc (α := fun _ => _) v t) := by
  by_cases h : ∀ i, CubeInterior _ (v i)
  · refine (congrArg (fun x => sphereVolume (OpenCube.lift _ x)) (dif_pos h)).trans ?_
    exact sphereVolume_normalize _
  · refine (congrArg (fun x => sphereVolume (OpenCube.lift _ x)) (dif_neg h)).trans ?_
    exact (cubeVolume_eq_zero fun h' => h fun i => by
      simpa only [Fin.snoc_castSucc] using h' i.castSucc).symm

/-- The volumes of the faces of a simplex of the cube cancel. -/
theorem sum_cubeVolume (v : Fin n → (Δ[1] : SSet.{u}) _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), (-1 : ℚ) ^ (j : ℕ) * cubeVolume (fun i => (Δ[1] : SSet.{u}).δ j (v i)) =
      0 := by
  simp only [cubeVolume, mul_left_comm _ (factor n), ← Finset.mul_sum]
  exact (congrArg _ (sum_volume fun i => heights (v i))).trans (mul_zero _)

/-- A permutation of the coordinates. -/
theorem cubeVolume_perm (v : Fin n → (Δ[1] : SSet.{u}) _⦋n⦌) (γ : Equiv.Perm (Fin n)) :
    cubeVolume (fun i => v (γ.symm i)) = Equiv.Perm.sign γ • cubeVolume v := by
  have h := (volume n).map_perm (fun i => heights (v i)) γ.symm
  rw [Equiv.Perm.sign_symm] at h
  exact (congrArg (factor n * ·) h).trans (mul_smul_comm _ _ _)

/-- The volumes of the simplices of a prism. -/
theorem sum_cubeVolume_snoc (v : Fin n → (Δ[1] : SSet.{u}) _⦋n⦌) :
    ∑ k : Fin (n + 1), (-1 : ℚ) ^ (k : ℕ) * cubeVolume (Fin.snoc (α := fun _ => _)
      (fun i => (Δ[1] : SSet.{u}).σ k (v i)) (stdSimplex.objMk₁ k.succ.castSucc)) =
        cubeVolume v := by
  have h (k : Fin (n + 1)) : (fun i => heights (Fin.snoc (α := fun _ => (Δ[1] : SSet.{u}) _⦋n + 1⦌)
      (fun i => (Δ[1] : SSet.{u}).σ k (v i)) (stdSimplex.objMk₁ k.succ.castSucc) i)) =
        Fin.snoc (fun l i => heights (v l) (k.predAbove i))
          fun i => if i ≤ k.castSucc then 0 else 1 := by
    funext l i
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simp only [Fin.snoc_last, heights]
      refine (congrArg (fun a : Fin 2 => ((a : ℕ) : ℚ)) (stdSimplex.objMk₁_apply _ i)).trans ?_
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.le_castSucc_iff]
      split_ifs <;> rfl
    · simp only [Fin.snoc_castSucc]
      rfl
  have h' (k : Fin (n + 1)) : (-1 : ℚ) ^ (k : ℕ) * (factor (n + 1) * ((-1) ^ (n + k : ℕ) *
      volume n fun i => heights (v i))) = (-1) ^ n * factor (n + 1) *
        volume n fun i => heights (v i) := by
    rw [pow_add]
    linear_combination ((-1) ^ n * factor (n + 1) * volume n fun i => heights (v i)) *
      pow_mul_pow_eq_one (k : ℕ) (show (-1 : ℚ) * -1 = 1 by norm_num)
  simp only [cubeVolume, h, volume_snoc, h', Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h₁ := pow_mul_pow_eq_one n (show (-1 : ℚ) * -1 = 1 by norm_num)
  rw [nsmul_eq_mul, factor, Nat.cast_succ]
  field_simp
  linear_combination (factor n * volume n fun i => heights (v i)) * h₁

/-- The volumes of the faces of a simplex of the sphere cancel. -/
theorem sum_sphereVolume (x : (sphereSpectrum.{u}.X n) _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), (-1 : ℚ) ^ (j : ℕ) * sphereVolume ((sphereSpectrum.X n).δ j x) = 0 := by
  rcases x with _ | w
  · exact Finset.sum_eq_zero fun _ _ => mul_zero _
  · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (sum_cubeVolume w.1)
    exact congrArg _ (sphereVolume_normalize _)

/-- A permutation of a simplex of the sphere. -/
theorem sphereVolume_mv (γ : Equiv.Perm (Fin n)) (x : (sphereSpectrum.{u}.X n) _⦋n⦌) :
    sphereVolume (mv γ x) = Equiv.Perm.sign γ • sphereVolume x := by
  rcases x with _ | w
  · exact (smul_zero _).symm
  · exact (sphereVolume_normalize _).trans (cubeVolume_perm w.1 γ)

/-- The volumes of the simplices of a suspended prism. -/
theorem sum_sphereVolume_st (x : (sphereSpectrum.{u}.X n) _⦋n⦌) :
    ∑ k : Fin (n + 1), (-1 : ℚ) ^ (k : ℕ) * sphereVolume (st ((sphereSpectrum.X n).σ k x)
      (stdSimplex.objMk₁ k.succ.castSucc)) = sphereVolume x := by
  rcases x with _ | w
  · exact Finset.sum_eq_zero fun _ _ => mul_zero _
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (sum_cubeVolume_snoc w.1)
    exact congrArg _ (sphereVolume_snoc _ _)

/-- The stable cocycle of the sphere spectrum with a given value. -/
def sphereCocycle (v : V) : cocycles V sphereSpectrum.{u} where
  val _ x := sphereVolume x • v
  property := by
    have h {m : ℕ} (a : Fin m → ℚ) : ∑ j : Fin m, (-1 : ℤ) ^ (j : ℕ) • a j • v =
        (∑ j : Fin m, (-1 : ℚ) ^ (j : ℕ) * a j) • v := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      simp
    refine ⟨fun n => ⟨zero_smul ℚ v, funext fun x => ?_, fun γ x => ?_⟩,
      fun n => funext fun x => ?_⟩
    · exact (h _).trans ((congrArg (· • v) (sum_sphereVolume x)).trans (zero_smul ℚ v))
    · exact (congrArg (· • v) (sphereVolume_mv γ x)).trans (smul_assoc _ _ _)
    · exact (h _).trans (congrArg (· • v) (sum_sphereVolume_st x))

/-- The vertex of the sphere of dimension zero that is not the base point. -/
def spherePoint : (sphereSpectrum.{u}.X 0) _⦋0⦌ :=
  some ⟨Fin.elim0, fun i => i.elim0⟩

/-- The value of the stable cocycle. -/
theorem sphereCocycle_spherePoint (v : V) : (sphereCocycle v).1 0 spherePoint.{u} = v := by
  have h : sphereVolume spherePoint.{u} = 1 := by
    refine (congrArg (1 * ·) (volume_apply _)).trans ?_
    simp
  exact (congrArg (· • v) h).trans (one_smul ℚ v)

end ComplementaryLemmas.StableCocycle
