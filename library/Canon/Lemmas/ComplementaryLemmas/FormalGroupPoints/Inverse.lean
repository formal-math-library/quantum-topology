import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LogarithmLaw
import Canon.RingTheory.FormalGroup.OneDimensional

/-!
# The formal inverse of a formal group law in one variable

Every formal group law `F(X, Y)` over a commutative ring has a series `ι(X)` without constant term
with `F(X, ι(X)) = 0`. Hence `FormalGroup.inverse` is one, and the points of `F` with values in a
power series ring form a group with `-f = ι(f)`.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.FormalGroup

open ComplementaryLemmas.FunctionalEquation

variable {A : Type*} [CommRing A] (F : FormalGroup A)

/-- The pair `(X, F(X, Y) - X)`. -/
def shear : Fin 2 → MvPowerSeries (Fin 2) A :=
  ![X 0, F.toPowerSeries - X 0]

/-- `(X, F(X, Y) - X)` is `(X, Y)` modulo degree `2`. -/
theorem modEqDegree_shear (j : Fin 2) : ModEqDegree 2 (shear F j) (X j) := by
  classical
  fin_cases j
  · exact fun _ _ => rfl
  · intro n hn
    have hn2 : n.degree = n 0 + n 1 := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    have key : n = 0 ∨ n = Finsupp.single 0 1 ∨ n = Finsupp.single 1 1 := by
      have : (n 0 = 0 ∧ n 1 = 0) ∨ (n 0 = 1 ∧ n 1 = 0) ∨ (n 0 = 0 ∧ n 1 = 1) := by omega
      rcases this with h | h | h
      · left; ext i; fin_cases i <;> simp [h.1, h.2]
      · right; left; ext i; fin_cases i <;> simp [h.1, h.2]
      · right; right; ext i; fin_cases i <;> simp [h.1, h.2]
    simp only [shear, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub]
    rcases key with rfl | rfl | rfl
    · simp [F.zero_constantCoeff]
    · simp [F.lin_coeff_X, coeff_index_single_X]
    · simp [F.lin_coeff_Y, coeff_index_single_X]

/-- There is a series `ι` without constant term with `F(X, ι(X)) = 0`. -/
theorem exists_inverse : ∃ ι : PowerSeries A, ι.constantCoeff = 0 ∧
    F.toPowerSeries.subst ![PowerSeries.X, ι] = (0 : PowerSeries A) := by
  have hf := modEqDegree_shear F
  have hg := constantCoeff_compInv hf
  have hs := hasSubst_of_constantCoeff_zero hg
  have h0 : (X 0 : MvPowerSeries (Fin 2) A).subst (FormalAModule.compInv (shear F)) = X 0 :=
    subst_compInv hf 0
  have h1 : (F.toPowerSeries - X 0).subst (FormalAModule.compInv (shear F)) = X 1 :=
    subst_compInv hf 1
  rw [subst_X hs] at h0
  rw [subst_sub hs, subst_X hs, h0, sub_eq_iff_eq_add'] at h1
  have ha (i : Fin 2) :
      constantCoeff ((![PowerSeries.X, -PowerSeries.X] : Fin 2 → PowerSeries A) i) = 0 := by
    fin_cases i <;> simp [PowerSeries.X]
  have has := hasSubst_of_constantCoeff_zero ha
  refine ⟨(FormalAModule.compInv (shear F) 1).subst ![PowerSeries.X, -PowerSeries.X],
    constantCoeff_subst_eq_zero has ha (hg 1), ?_⟩
  have h := congrArg (subst (![PowerSeries.X, -PowerSeries.X] : Fin 2 → PowerSeries A)) h1
  rw [subst_comp_subst_apply hs has, subst_add has, subst_X has, subst_X has, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, add_neg_cancel] at h
  rw [← h]
  congr 1
  funext i
  fin_cases i
  · simp [h0, subst_X has]
  · rfl

/-- The chosen series `F.inverse` satisfies `F(X, ι(X)) = 0`. -/
theorem subst_inverse :
    F.toPowerSeries.subst ![PowerSeries.X, F.inverse.1] = (0 : PowerSeries A) :=
  Classical.epsilon_spec (p := fun ι : {ι : PowerSeries A // ι.constantCoeff = 0} =>
    F.toPowerSeries.subst ![PowerSeries.X, ι.1] = (0 : PowerSeries A))
    ((exists_inverse F).elim fun ι h => ⟨⟨ι, h.1⟩, h.2⟩)

variable {σ : Type*}

/-- `f +_F ι(f) = 0` for every point `f` of `F` with values in a power series ring. -/
theorem point_add_neg (f : F.Point σ) : f + -f = 0 := by
  refine Subtype.ext ?_
  have hf := f.2
  have hX : HasSubst ![PowerSeries.X, F.inverse.1] := hasSubst_of_constantCoeff_zero fun i => by
    fin_cases i
    · simp [PowerSeries.X]
    · exact F.inverse.2
  have h := congrArg (subst fun _ : Unit => f.1) (subst_inverse F)
  rw [subst_comp_subst_apply hX hf.const] at h
  refine (Eq.trans ?_ h).trans ?_
  · rw [FormalGroup.add_apply]
    congr 1
    funext i
    fin_cases i
    · simp [PowerSeries.X, subst_X hf.const]
    · rfl
  · rw [← coe_substAlgHom (R := A) hf.const, map_zero]
    rfl

/-- `ι(f) +_F f = 0` for every point `f` of `F` with values in a power series ring. -/
theorem point_neg_add (f : F.Point σ) : -f + f = 0 := by
  calc -f + f = -f + (f + (-f + - -f)) := by rw [point_add_neg, add_zero]
    _ = 0 := by rw [← add_assoc f, point_add_neg, zero_add, point_add_neg]

end ComplementaryLemmas.FormalGroup
