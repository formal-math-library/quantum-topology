/-
The coproduct and the antipode of the truncated quantum group against its grading.
-/
import Canon.Bridge.Proofs.HenningsSmall.GradedAlgebra
import Canon.Bridge.Proofs.HenningsSmall.TruncatedHopf
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# The Hopf structure of `U_q(sl₂) / (E^ℓ, F^ℓ)` and the degree

The coproduct of a homogeneous element is a sum of tensors of homogeneous elements whose degrees
add to its degree, the antipode keeps the degree, and its square is the conjugation by `K`.

## Main results

* `UqSl2.TruncU.comul_mem_homPairs`: the coproduct respects the degree.
* `UqSl2.TruncU.IsHom.antipode`: the antipode respects the degree.
* `UqSl2.TruncU.antipode_antipode_mul_K`: `S² x K = K x`.
* `UqSl2.TruncU.sum_right_mul_conj_antipode_left`: `∑ x₂ (K⁻¹ S x₁ K) = ε x`.
-/

noncomputable section

open TensorProduct
open scoped Coalgebra

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

namespace TruncU

variable (q ℓ) in
/-- The span of the tensors `x ⊗ y` of homogeneous elements whose degrees add to `d`. -/
def homPairs (d : ℤ) : Submodule k (TruncU q ℓ ⊗[k] TruncU q ℓ) :=
  Submodule.span k {z | ∃ (e : ℤ) (x y : TruncU q ℓ),
    x ∈ piece q ℓ e ∧ y ∈ piece q ℓ (d - e) ∧ z = x ⊗ₜ[k] y}

/-- A tensor of homogeneous elements. -/
theorem tmul_mem_homPairs {d e : ℤ} {x y : TruncU q ℓ} (hx : IsHom d x) (hy : IsHom e y) :
    x ⊗ₜ[k] y ∈ homPairs q ℓ (d + e) :=
  Submodule.subset_span ⟨d, x, y, hx, by rwa [add_sub_cancel_left, mem_piece], rfl⟩

/-- A tensor of homogeneous elements, with the sum of the degrees given. -/
theorem tmul_mem_homPairs_of_eq {d e f : ℤ} {x y : TruncU q ℓ} (hx : IsHom d x) (hy : IsHom e y)
    (h : d + e = f) : x ⊗ₜ[k] y ∈ homPairs q ℓ f :=
  h ▸ tmul_mem_homPairs hx hy

/-- The spans multiply by adding degrees. -/
theorem mul_mem_homPairs {d d' : ℤ} {z w : TruncU q ℓ ⊗[k] TruncU q ℓ}
    (hz : z ∈ homPairs q ℓ d) (hw : w ∈ homPairs q ℓ d') : z * w ∈ homPairs q ℓ (d + d') := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨e, x, y, hx, hy, rfl⟩ := hz
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨e', x', y', hx', hy', rfl⟩ := hw
      rw [Algebra.TensorProduct.tmul_mul_tmul,
        show d + d' = (e + e') + (d - e + (d' - e')) by ring]
      exact tmul_mem_homPairs (IsHom.mul hx hx') (IsHom.mul hy hy')
    | zero => rw [mul_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
  | zero => rw [zero_mul]; exact zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

variable [IsSmallRoot q ℓ]

/-- The powers of `K` are group-like. -/
theorem isGroupLikeElem_kUnit_zpow (b : ℤ) :
    IsGroupLikeElem k ((kUnit q ℓ ^ b : (TruncU q ℓ)ˣ) : TruncU q ℓ) := by
  have hK : IsGroupLikeElem k (toTrunc q ℓ (gen .K)) := ⟨by simp [counit_toTrunc_gen, counitGen],
    by simp [comul_toTrunc_gen, comulGen]⟩
  have hKi : IsGroupLikeElem k (toTrunc q ℓ (gen .Kinv)) :=
    ⟨by simp [counit_toTrunc_gen, counitGen], by simp [comul_toTrunc_gen, comulGen]⟩
  induction b with
  | zero => simpa using IsGroupLikeElem.one
  | succ n ih => rw [zpow_add_one, Units.val_mul, kUnit_val]; exact ih.mul hK
  | pred n ih => rw [zpow_sub_one, Units.val_mul, kUnit_inv_val]; exact ih.mul hKi

/-- The antipode inverts the powers of `K`. -/
theorem antipode_kUnit_zpow (b : ℤ) :
    HopfAlgebra.antipode k ((kUnit q ℓ ^ b : (TruncU q ℓ)ˣ) : TruncU q ℓ) =
      ((kUnit q ℓ ^ (-b) : (TruncU q ℓ)ˣ) : TruncU q ℓ) :=
  left_inv_eq_right_inv (isGroupLikeElem_kUnit_zpow b).antipode_mul_cancel
    (by rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one])

/-- The coproduct of a homogeneous element respects the degree. -/
theorem comul_mem_homPairs (hℓ : 2 ≤ ℓ) {d : ℤ} {x : TruncU q ℓ} (hx : IsHom d x) :
    Coalgebra.comul (R := k) x ∈ homPairs q ℓ d := by
  have hg : ∀ g, Coalgebra.comul (R := k) (toTrunc q ℓ (gen g)) ∈ homPairs q ℓ (genDeg g) := by
    intro g
    rw [comul_toTrunc_gen]
    cases g <;> simp only [comulGen, map_add, Algebra.TensorProduct.map_tmul, map_one]
    · exact add_mem (tmul_mem_homPairs_of_eq (isHom_gen .E) (isHom_gen .K) rfl)
        (tmul_mem_homPairs_of_eq isHom_one (isHom_gen .E) rfl)
    · exact add_mem (tmul_mem_homPairs_of_eq (isHom_gen .F) isHom_one rfl)
        (tmul_mem_homPairs_of_eq (isHom_gen .Kinv) (isHom_gen .F) rfl)
    · exact tmul_mem_homPairs_of_eq (isHom_gen .K) (isHom_gen .K) rfl
    · exact tmul_mem_homPairs_of_eq (isHom_gen .Kinv) (isHom_gen .Kinv) rfl
  have hp : ∀ (g : Gen) (n : ℕ),
      Coalgebra.comul (R := k) (toTrunc q ℓ (gen g) ^ n) ∈ homPairs q ℓ (n * genDeg g) := by
    intro g n
    induction n with
    | zero =>
      rw [pow_zero, Bialgebra.comul_one, Algebra.TensorProduct.one_def, Nat.cast_zero, zero_mul]
      exact tmul_mem_homPairs_of_eq isHom_one isHom_one (zero_add 0)
    | succ n ih =>
      rw [pow_succ, Bialgebra.comul_mul, Nat.cast_succ, add_mul, one_mul]
      exact mul_mem_homPairs ih (hg g)
  refine hx.induction_on hℓ (p := fun x => Coalgebra.comul (R := k) x ∈ homPairs q ℓ d)
    (by simp) (fun y z hy hz => by simpa using add_mem hy hz)
    (fun c y hy => by simpa using Submodule.smul_mem _ c hy) fun σ hσ => ?_
  rw [truncPbw_eq, Bialgebra.comul_mul, Bialgebra.comul_mul,
    (isGroupLikeElem_kUnit_zpow σ.2.1).comul_eq_tmul_self]
  have h := mul_mem_homPairs (mul_mem_homPairs (hp .F σ.1)
    (tmul_mem_homPairs (isHom_kUnit_zpow σ.2.1) (isHom_kUnit_zpow σ.2.1))) (hp .E σ.2.2)
  convert h using 2
  rw [← hσ, pbwDeg, genDeg, genDeg]
  ring

/-- The antipode keeps the degree. -/
theorem IsHom.antipode (hℓ : 2 ≤ ℓ) {d : ℤ} {x : TruncU q ℓ} (hx : IsHom d x) :
    IsHom d (HopfAlgebra.antipode k x) := by
  have hg : ∀ g, IsHom (genDeg g) (HopfAlgebra.antipode k (toTrunc q ℓ (gen g))) := by
    intro g
    rw [antipode_toTrunc_gen]
    cases g <;> simp only [antipodeGen, MulOpposite.unop_op, map_neg, map_mul]
    · have h := ((isHom_gen (q := q) (ℓ := ℓ) .E).mul (isHom_gen .Kinv)).neg
      simpa [genDeg] using h
    · have h := ((isHom_gen (q := q) (ℓ := ℓ) .K).mul (isHom_gen .F)).neg
      simpa [genDeg] using h
    · exact isHom_gen .Kinv
    · exact isHom_gen .K
  have hp : ∀ (g : Gen) (n : ℕ),
      IsHom (n * genDeg g) (HopfAlgebra.antipode k (toTrunc q ℓ (gen g) ^ n)) := by
    intro g n
    induction n with
    | zero => simpa using isHom_one
    | succ n ih =>
      rw [pow_succ, HopfAlgebra.antipode_mul_antidistrib, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (hg g).mul ih
  refine hx.induction_on hℓ (p := fun x => IsHom d (HopfAlgebra.antipode k x))
    (by simpa using isHom_zero d) (fun y z hy hz => by simpa using hy.add hz)
    (fun c y hy => by simpa using hy.smul c) fun σ hσ => ?_
  rw [truncPbw_eq, HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib,
    antipode_kUnit_zpow]
  have h := (hp .E σ.2.2).mul ((isHom_kUnit_zpow (-σ.2.1)).mul (hp .F σ.1))
  convert h using 1
  rw [← hσ, pbwDeg, genDeg, genDeg]
  ring

/-- The square of the antipode is the conjugation by `K`. -/
theorem antipode_antipode_mul_K (x : TruncU q ℓ) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) * toTrunc q ℓ (gen .K) =
      toTrunc q ℓ (gen .K) * x := by
  obtain ⟨y, rfl⟩ := toTrunc_surjective (q := q) (ℓ := ℓ) x
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel q) y
  have e1 : toTrunc q ℓ (gen .K : U q) * toTrunc q ℓ (gen .Kinv) = 1 := by
    rw [← map_mul, K_mul_Kinv, map_one]
  have e2 : toTrunc q ℓ (gen .Kinv : U q) * toTrunc q ℓ (gen .K) = 1 := by
    rw [← map_mul, Kinv_mul_K, map_one]
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, HopfAlgebra.antipode_one,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  | grade1 g =>
    change HopfAlgebra.antipode k (HopfAlgebra.antipode k (toTrunc q ℓ (gen g))) *
      toTrunc q ℓ (gen .K) = toTrunc q ℓ (gen .K) * toTrunc q ℓ (gen g)
    have hneg : ∀ w : TruncU q ℓ, -w = (-1 : k) • w := fun w => (neg_one_smul k w).symm
    rw [antipode_toTrunc_gen]
    cases g <;>
      simp only [antipodeGen, MulOpposite.unop_op, map_neg (toTrunc q ℓ), map_mul, hneg, map_smul,
        HopfAlgebra.antipode_mul_antidistrib, antipode_toTrunc_gen, smul_mul_assoc, mul_smul_comm,
        smul_smul, neg_mul_neg, one_smul, mul_assoc, e1, e2, mul_one]
  | mul a b ha hb =>
    simp only [map_mul, HopfAlgebra.antipode_mul_antidistrib]
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]

/-- The antipode is injective. -/
theorem antipode_injective :
    Function.Injective (HopfAlgebra.antipode k : TruncU q ℓ →ₗ[k] TruncU q ℓ) := fun x y h => by
  have := congrArg (HopfAlgebra.antipode k · * toTrunc q ℓ (gen .K)) h
  simp only [antipode_antipode_mul_K] at this
  exact (kUnit q ℓ).mul_right_inj.mp this

/-- `∑ x₂ (K⁻¹ S x₁ K) = ε x`. -/
theorem sum_right_mul_conj_antipode_left (a : TruncU q ℓ) :
    ∑ i ∈ (ℛ k a).index, (ℛ k a).right i *
        (((kUnit q ℓ ^ (-1 : ℤ) : (TruncU q ℓ)ˣ) : TruncU q ℓ) *
          HopfAlgebra.antipode k ((ℛ k a).left i) *
          ((kUnit q ℓ ^ (1 : ℤ) : (TruncU q ℓ)ˣ) : TruncU q ℓ)) =
      algebraMap k (TruncU q ℓ) (Coalgebra.counit (R := k) a) := by
  refine antipode_injective ?_
  rw [map_sum, Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one,
    ← Algebra.algebraMap_eq_smul_one, ← HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (ℛ k a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib,
    HopfAlgebra.antipode_mul_antidistrib, antipode_kUnit_zpow, antipode_kUnit_zpow, neg_neg,
    zpow_one, kUnit_val, antipode_antipode_mul_K, ← mul_assoc, zpow_neg_one, kUnit_inv_val,
    ← map_mul, Kinv_mul_K, map_one, one_mul]

end TruncU

end UqSl2

end
