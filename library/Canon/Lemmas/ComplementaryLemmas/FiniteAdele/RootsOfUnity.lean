import Canon.Lemmas.ComplementaryLemmas.FiniteAdele.TateSystem
import Canon.NumberTheory.ClassFieldTheory.SplitPrime
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Compatible systems of roots of unity and the finite adeles

Over an algebraically closed field of characteristic zero the compatible systems of roots of unity
are isomorphic to the integral finite adeles of `ℚ`.
-/

open CategoryTheory IsDedekindDomain
open scoped FiniteAdeleRing TensorProduct

namespace ComplementaryLemmas.FiniteAdele

variable (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]

/-- There is a compatible system of primitive roots of unity of factorial order. -/
theorem exists_factorial_system : ∃ z : ℕ → Kˣ, ∀ n, IsPrimitiveRoot (z n) n.factorial ∧
    z (n + 1) ^ (n + 1) = z n := by
  let F : ℕᵒᵖ ⥤ Type _ := Functor.ofOpSequence
    (X := fun n => {z : Kˣ // IsPrimitiveRoot z n.factorial}) fun n =>
      ↾fun z => ⟨z.1 ^ (n + 1), z.2.pow (Nat.factorial_pos _) (Nat.factorial_succ n)⟩
  have (n : ℕ) : Finite {z : Kˣ // IsPrimitiveRoot z n.factorial} :=
    have : NeZero n.factorial := ⟨n.factorial_ne_zero⟩
    Finite.of_injective (fun z => (⟨z.1, z.2.pow_eq_one⟩ : rootsOfUnity n.factorial K))
      fun _ _ h => Subtype.ext (congrArg (fun z => z.1) h)
  have (n : ℕᵒᵖ) : Finite (F.obj n) := this n.unop
  have (n : ℕᵒᵖ) : Nonempty (F.obj n) := by
    have : NeZero (n.unop.factorial : K) := ⟨Nat.cast_ne_zero.2 n.unop.factorial_ne_zero⟩
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n.unop.factorial
    exact ⟨⟨_, hz.isUnit_unit n.unop.factorial_ne_zero⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun n => (s (.op n)).1, fun n => ⟨(s (.op n)).2, ?_⟩⟩
  have h := hs (homOfLE n.le_succ).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  exact congrArg Subtype.val h

/-- There is a compatible system of primitive roots of unity. -/
theorem exists_primitive_system : ∃ ζ : ℕ+ → Kˣ, ∀ m n : ℕ+, IsPrimitiveRoot (ζ m) m ∧
    ζ (m * n) ^ (n : ℕ) = ζ m := by
  obtain ⟨z, hz⟩ := exists_factorial_system K
  have h (k N : ℕ) (hk : 0 < k) (hN : k ≤ N) :
      z N ^ (N.factorial / k) = z k ^ (k.factorial / k) := by
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih =>
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.dvd_factorial hk hN), pow_mul, (hz N).2, ih]
  refine ⟨fun k => z k ^ ((k : ℕ).factorial / k), fun m n => ⟨(hz m).1.pow (Nat.factorial_pos _)
    (Nat.div_mul_cancel (Nat.dvd_factorial m.pos le_rfl)).symm, ?_⟩⟩
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (m * n).pos le_rfl
  beta_reduce
  rw [← h m (m * n : ℕ+) m.pos (Nat.le_mul_of_pos_right _ n.pos), ← pow_mul, hq,
    Nat.mul_div_cancel_left _ (m * n).pos, PNat.mul_coe, mul_assoc, Nat.mul_div_cancel_left _ m.pos,
    mul_comm q]

/-- The compatible systems of roots of unity are generated, in the limit, by one of them. -/
theorem exists_isTateSystem : ∃ τ : ℤ →+ Additive (rootsOfUnityLimit K),
    IsTateSystem (rootsOfUnityLimit K) τ := by
  obtain ⟨ζ, hζ⟩ := exists_primitive_system K
  let x : rootsOfUnityLimit K := ⟨ζ, fun n => (mem_rootsOfUnity _ _).2 (hζ n 1).1.pow_eq_one,
    fun m n => (hζ m n).2⟩
  have hx (k : ℤ) (n : ℕ+) : (zmultiplesHom _ (Additive.ofMul x) k).toMul.1 n = ζ n ^ k := by
    rw [zmultiplesHom_apply, toMul_zsmul]
    rfl
  refine ⟨zmultiplesHom _ (.ofMul x),
    fun y => ⟨fun hy => ⟨?_, hy.2⟩, fun hy => ⟨fun n => ?_, hy.2⟩⟩,
    fun n k hk => ?_, fun n p hp => ?_⟩
  · simpa using hy.1 1
  · rw [mem_rootsOfUnity, ← hy.1, ← hy.2 1 n, one_mul]
  · rw [hx, (hζ n 1).1.zpow_eq_one_iff_dvd] at hk
    obtain ⟨l, hl⟩ := hk
    exact ⟨l, by rw [hl, nsmul_eq_mul]⟩
  · obtain ⟨k, hk⟩ : p ∈ Subgroup.zpowers (ζ n) := by
      rw [(hζ n 1).1.zpowers_eq]
      exact (mem_rootsOfUnity _ _).2 hp
    exact ⟨k, by rw [hx]; exact hk⟩

/-- The compatible systems of roots of unity with fractions are isomorphic to the finite adeles of
`ℚ`, and the systems without fractions to the integral ones. -/
theorem exists_linearEquiv_rootsOfUnityLimit :
    ∃ ε : ℚ ⊗[ℤ] Additive (rootsOfUnityLimit K) ≃ₗ[ℚ] 𝔸ᶠ[ℤ, ℚ],
      ∀ z, (∃ ζ, (1 : ℚ) ⊗ₜ[ℤ] ζ = z) ↔ ∀ v, ε z v ∈ v.adicCompletionIntegers ℚ := by
  obtain ⟨τ, h⟩ := exists_isTateSystem K
  let b := Module.Basis.singleton Unit ℚ
  let c := Module.Basis.singleton Unit ℤ
  have e (x : 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] ℚ) (j : Unit) :
      (b.baseChange 𝔸ᶠ[ℤ, ℚ]).repr x j = TensorProduct.rid ℚ _ x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, Finsupp.zero_apply]
    | tmul a q => rw [Module.Basis.baseChange_repr_tmul, TensorProduct.rid_tmul]; simp [b]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  refine ⟨tateEquiv h c b ≪≫ₗ TensorProduct.rid ℚ _, fun z => ?_⟩
  rw [exists_tmul_eq_iff h c b (Int.castAddHom ℚ) fun j => by simp [b, c],
    mem_span_iff c b (Int.castAddHom ℚ) fun j => by simp [b, c]]
  simp_rw [e]
  exact ⟨fun hz => hz (), fun hz _ => hz⟩

end ComplementaryLemmas.FiniteAdele
