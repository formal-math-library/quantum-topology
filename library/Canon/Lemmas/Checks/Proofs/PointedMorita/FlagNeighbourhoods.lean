import Canon.FactorizationHomology.ConstructibleAlgebra
import Canon.Lemmas.Checks.PointedMorita.FlagConstructible
import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagBoxes
import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagSpheres

/-!
# Factorization algebras on Euclidean space with a flag

An open box in `ℝⁿ`, stratified by the flag of the subspaces on which the first `r` coordinates
vanish, is a basic neighbourhood of a point that lies on all subspaces that the box meets.  So a
constructible factorization algebra on this stratified space does not change when an open box gets
larger and meets the same subspaces.

## Main results

* `FactorizationHomology.IsOpenBox.exists_isStratifiedBasicNbhd`: boxes are basic neighbourhoods.
* `FactorizationHomology.isFlagConstructible_of_isConstructible`: constructible factorization
  algebras are constructible for the flag.
-/

universe u

open TopologicalSpace Set

namespace FactorizationHomology

open CategoryTheory Opposite Simplicial InfinityCat Topology

variable {n k : ℕ}

/-- An open box is a basic neighbourhood of a point that lies on all subspaces of the flag that the
box meets. -/
theorem IsOpenBox.exists_isStratifiedBasicNbhd (hk : k ≤ n) {U : Opens (ULift.{u} (Fin n → ℝ))}
    (hU : IsOpenBox U) : ∃ x, IsStratifiedBasicNbhd (n + 1) (flagStrata n k) U x ∧
      ∀ r ≤ k, ((U : Set _) ∩ flagSubspace n r).Nonempty ↔ x ∈ flagSubspace n r := by
  obtain ⟨lo, hi, hlt, h⟩ := hU
  have hU (x : ULift.{u} (Fin n → ℝ)) : x ∈ U ↔ ∀ d, lo d < x.down d ∧ x.down d < hi d := by
    rw [← SetLike.mem_coe, h]
    exact mem_univ_pi
  let Q (r : ℕ) : Prop := ∀ d : Fin n, (d : ℕ) < r → lo d < 0 ∧ 0 < hi d
  classical
  let r := Nat.findGreatest Q k
  have hr : r ≤ k := Nat.findGreatest_le k
  have hQ : Q r := Nat.findGreatest_spec (P := Q) (Nat.zero_le k) fun _ h =>
    absurd h (Nat.not_lt_zero _)
  have hmax {y : ULift.{u} (Fin n → ℝ)} (hy : y ∈ U) {j : ℕ} (hj : j ≤ k)
      (h : ∀ d : Fin n, (d : ℕ) < j → y.down d = 0) : j ≤ r :=
    Nat.le_findGreatest hj fun d hd => by simpa only [h d hd] using (hU y).1 hy d
  let x : ULift.{u} (Fin n → ℝ) := ⟨fun d => if (d : ℕ) < r then 0 else (lo d + hi d) / 2⟩
  have hx₀ (d : Fin n) (hd : (d : ℕ) < r) : x.down d = 0 := if_pos hd
  have hx : x ∈ U := (hU x).2 fun d => by
    by_cases hd : (d : ℕ) < r
    · rw [hx₀ d hd]
      exact hQ d hd
    · rw [show x.down d = (lo d + hi d) / 2 from if_neg hd]
      constructor <;> linarith [hlt d]
  refine ⟨x, ?_, fun j hj => ⟨fun ⟨y, hy, hy'⟩ d hd => hx₀ d (hd.trans_le (hmax hy hj hy')),
    fun h => ⟨x, hx, h⟩⟩⟩
  refine (isBasicNbhd_box_flag (hr.trans hk) ?_ hU hx hx₀).congr fun y hy => ?_
  · rw [show n + 1 - (n - r + 1) = r by omega]
    exact isFilteredStratification_link r
  · exact congrArg (n - ·) (le_antisymm
      (le_flagDepth (hmax hy (flagDepth_le k _) fun _ => apply_eq_zero_of_lt_flagDepth)
        fun _ => apply_eq_zero_of_lt_flagDepth)
      (le_flagDepth ((flagDepth_le r _).trans hr) fun _ => apply_eq_zero_of_lt_flagDepth))

/-- **Constructible factorization algebras** on `ℝⁿ` with a flag are constructible for the flag. -/
theorem isFlagConstructible_of_isConstructible (hk : k ≤ n)
    {C : SymmetricMonoidalInfinityCategory.{u}}
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total}
    (hF : IsConstructibleFactorizationAlgebra (n + 1) (flagStrata n k) C F) :
    IsFlagConstructible k C F := by
  refine ⟨⟨hF.2.1, hF.2.2.1, hF.2.2.2.1⟩, fun U W h hU hW hUW => ?_⟩
  obtain ⟨x, hx, hx'⟩ := hU.exists_isStratifiedBasicNbhd hk
  obtain ⟨y, hy, hy'⟩ := hW.exists_isStratifiedBasicNbhd hk
  have key {r : ℕ} (hr : r ≤ k) : x ∈ flagSubspace n r ↔ y ∈ flagSubspace n r :=
    (hx' r hr).symm.trans ((hUW r hr).trans (hy' r hr))
  have h₁ := (key (flagDepth_le k x.down)).1 fun _ => apply_eq_zero_of_lt_flagDepth
  have h₂ := (key (flagDepth_le k y.down)).2 fun _ => apply_eq_zero_of_lt_flagDepth
  exact hF.2.2.2.2 x y U W h (congrArg (n - ·) (le_antisymm
    (le_flagDepth (flagDepth_le k _) h₁) (le_flagDepth (flagDepth_le k _) h₂))) hx hy

end FactorizationHomology
