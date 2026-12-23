import Canon.Lemmas.BraidRep.GenericVerma.Integral
import Canon.Lemmas.LinearAlgebra.AdjacentOperatorSum
import Canon.Lemmas.YangBaxter.GenericVermaCommute

/-!
# The braid group action on the tensor powers commutes with quantum sl(2)

For `q` not a root of unity and a weight `s` for which no coefficient of `F` vanishes, as for
generic parameters, the braidings of neighbouring factors give an action of the braid group
on `V^{⊗n}` that commutes with `U_q(sl₂)` and preserves the number of steps below the top
(`QuantumGroup.GenericVerma.exists_braidGroup`, `adjacentOperator_mem_level`), so it preserves
the highest weight spaces (`adjacentOperator_mem_highest`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace GenericVerma

noncomputable section

variable {k : Type*} [Field k] {q s : kˣ}

/-- A vector is `l` steps below the top when its coordinates vanish off the index sum `l`. -/
theorem mem_level_iff {n l : ℕ} {x : ⨂[k]^n (ℕ →₀ k)} :
    x ∈ level k n l ↔ ∀ j, (tensorBasis k n).repr x j ≠ 0 → ∑ i, j i = l := by
  rw [level_eq_span, Module.Basis.mem_span_image]
  simp [Set.subset_def]

/-- An operator that acts factorwise commutes with the action of `X` on two neighbouring factors
when its two-factor version commutes with `X`. -/
theorem adjacentOperator_commute_map {n : ℕ} (i : Fin (n - 1))
    (X : Module.End k ((ℕ →₀ k) ⊗[k] (ℕ →₀ k))) (g : Module.End k (ℕ →₀ k))
    (hX : ∀ z, X (TensorProduct.map g g z) = TensorProduct.map g g (X z))
    (Z : Module.End k (⨂[k]^n (ℕ →₀ k)))
    (hZ : ∀ f, Z (PiTensorProduct.tprod k f) = PiTensorProduct.tprod k fun m => g (f m)) :
    TensorPower.adjacentOperator k (ℕ →₀ k) n i X * Z =
      Z * TensorPower.adjacentOperator k (ℕ →₀ k) n i X := by
  have hi : (i : ℕ) + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  have hab : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := by simp [Fin.ext_iff]
  have hins : ∀ (f : Fin n → ℕ →₀ k) z, Z (TensorPower.insertTwo hab f z) =
      TensorPower.insertTwo hab (fun m => g (f m)) (TensorProduct.map g g z) := by
    intro f z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y =>
      rw [TensorProduct.map_tmul, TensorPower.insertTwo_tmul, TensorPower.insertTwo_tmul, hZ]
      congr 1
      funext m
      simp only [Function.update_apply]
      split_ifs <;> rfl
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, hZ,
    TensorPower.adjacentOperator_tprod i hab rfl rfl, hins, ← TensorProduct.map_tmul, hX]

/-- The braiding of two neighbouring factors commutes with `U_q(sl₂)`. -/
theorem adjacentOperator_commute_powRep (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hs : ∀ j : ℕ, lowerCoeff q s j ≠ 0) {n : ℕ}
    (i : Fin (n - 1)) (u : Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) :
    Commute (TensorPower.adjacentOperator k (ℕ →₀ k) n i (braiding q s)) (powRep q s n u) := by
  obtain ⟨γ, hγ₀, hγ, hB⟩ := braiding_vermaBasis hs hq
  let b : Module.Basis ℕ k (ℕ →₀ k) := vermaBasis hs
  have hB' : ∀ a c, braiding q s (b a ⊗ₜ[k] b c) = ∑ n ∈ Finset.range (a + 1),
      (((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * (a - n) * (c + n)) * γ a n) •
        (b (c + n) ⊗ₜ[k] b (a - n)) := hB
  have hK : ∀ m, rep q s (Uq.K k q _ (Finsupp.single 0 1)) (b m) =
      ((s : k) * ((q⁻¹ : kˣ) : k) ^ (2 * m)) • b m := rep_K_vermaBasis hs
  have hL : ∀ m, rep q s (Uq.K k q _ (-Finsupp.single 0 1)) (b m) =
      (((s⁻¹ : kˣ) : k) * (q : k) ^ (2 * m)) • b m := rep_K_neg_vermaBasis hs
  have hKK : ∀ z, braiding q s (TensorProduct.map (rep q s (Uq.K k q _ (Finsupp.single 0 1)))
      (rep q s (Uq.K k q _ (Finsupp.single 0 1))) z) =
        TensorProduct.map (rep q s (Uq.K k q _ (Finsupp.single 0 1)))
          (rep q s (Uq.K k q _ (Finsupp.single 0 1))) (braiding q s z) :=
    YangBaxter.genericVerma_commute_diagonal b (braiding q s) hB' _ _ hK fun a c m hm => by
      rw [mul_mul_mul_comm, ← pow_add, show 2 * (c + m) + 2 * (a - m) = 2 * a + 2 * c by omega]
      ring
  have hLL : ∀ z, braiding q s (TensorProduct.map (rep q s (Uq.K k q _ (-Finsupp.single 0 1)))
      (rep q s (Uq.K k q _ (-Finsupp.single 0 1))) z) =
        TensorProduct.map (rep q s (Uq.K k q _ (-Finsupp.single 0 1)))
          (rep q s (Uq.K k q _ (-Finsupp.single 0 1))) (braiding q s z) :=
    YangBaxter.genericVerma_commute_diagonal b (braiding q s) hB' _ _ hL fun a c m hm => by
      rw [mul_mul_mul_comm, ← pow_add, show 2 * (c + m) + 2 * (a - m) = 2 * a + 2 * c by omega]
      ring
  have h1 : ∀ z, braiding q s (TensorProduct.map (1 : Module.End k (ℕ →₀ k)) 1 z) =
      TensorProduct.map (1 : Module.End k (ℕ →₀ k)) 1 (braiding q s z) := by
    intro z
    simp only [Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_apply]
  induction u using Uq.induction_on with
  | algebraMap r => simp [Algebra.commute_algebraMap_right]
  | E i' =>
    rw [Subsingleton.elim i' 0]
    refine TensorPower.adjacentOperator_commute_sum _ 1 _ _ (fun f => powRep_E_tprod n f) _ ?_ h1
      hKK i
    exact fun z => YangBaxter.genericVerma_commute_raise b (braiding q s) hγ₀ hγ hB' hq _ _
      (((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2)⁻¹
      (rep_E_vermaBasis hs) hK z
  | F i' =>
    rw [Subsingleton.elim i' 0]
    refine TensorPower.adjacentOperator_commute_sum _ _ 1 _ (fun f => powRep_F_tprod n f) _ ?_ hLL
      h1 i
    exact fun z => YangBaxter.genericVerma_commute_lower b (braiding q s) hγ₀ hγ hB' hq _ _
      (rep_F_vermaBasis hs) hL z
  | K μ =>
    have hμ : μ ∈ AddSubgroup.closure (Set.range fun i : Fin 1 => Finsupp.single i (1 : ℤ)) := by
      rw [addSubgroup_closure_range_single_one]
      trivial
    induction hμ using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i', rfl⟩ := hx
      simp only [Subsingleton.elim i' 0]
      exact adjacentOperator_commute_map i _ _ hKK _ fun f => powRep_K_tprod n _ f
    | zero => simp [Uq.K_zero]
    | add x y _ _ hx hy =>
      rw [← Uq.K_mul_K, map_mul]
      exact hx.mul_right hy
    | neg x _ hx =>
      let w : (Module.End k (⨂[k]^n (ℕ →₀ k)))ˣ :=
        ⟨powRep q s n (Uq.K k q _ x), powRep q s n (Uq.K k q _ (-x)),
          by rw [← map_mul, Uq.K_mul_K_neg, map_one],
          by rw [← map_mul, Uq.K_neg_mul_K, map_one]⟩
      exact (show Commute _ (w : Module.End k (⨂[k]^n (ℕ →₀ k))) from hx).units_inv_right
  | add x y hx hy => rw [map_add]; exact hx.add_right hy
  | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy

/-- The action of the braid group on `V^{⊗n}` by the braidings of neighbouring factors exists
and commutes with `U_q(sl₂)`. -/
theorem exists_braidGroup (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hs : ∀ j : ℕ, lowerCoeff q s j ≠ 0) (n : ℕ) :
    ∃ ρ : Braid.BraidGroup n →* (Module.End k (⨂[k]^n (ℕ →₀ k)))ˣ,
      (∀ i : Fin (n - 1), (ρ (Braid.BraidGroup.σ i)).val =
        TensorPower.adjacentOperator k (ℕ →₀ k) n i (braiding q s)) ∧
      ∀ b u, Commute (ρ b).val (powRep q s n u) := by
  obtain ⟨γ, hγ₀, hγ, hB⟩ := braiding_vermaBasis hs hq
  obtain ⟨ρ, hρ⟩ := YangBaxter.exists_braidGroup_genericVerma hγ₀ (vermaBasis hs)
    (braiding q s) hB hq hγ n
  refine ⟨ρ, hρ, fun b u => ?_⟩
  have hb : b ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ (n := n))) := by
    rw [Braid.BraidGroup.closure_range_σ]
    trivial
  induction hb using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hρ]
    exact adjacentOperator_commute_powRep hq hs i u
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, Units.val_mul]; exact hx.mul_left hy
  | inv x _ hx => rw [map_inv]; exact hx.units_inv_left

/-- The braiding of two neighbouring factors preserves the number of steps below the top. -/
theorem adjacentOperator_mem_level (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) {n l : ℕ} (i : Fin (n - 1))
    {x : ⨂[k]^n (ℕ →₀ k)} (hx : x ∈ level k n l) :
    TensorPower.adjacentOperator k (ℕ →₀ k) n i (braiding q s) x ∈ level k n l := by
  have hi : (i : ℕ) + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  let a : Fin n := ⟨i, by omega⟩
  let c : Fin n := ⟨i + 1, hi⟩
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, hj, rfl⟩ := hz
    rw [TensorPower.adjacentOperator_tprod i hac rfl rfl, braiding_single hq, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [map_smul, TensorPower.insertTwo_tmul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Function.update
      (Function.update j a (j c + m)) c (j a - m), ?_, ?_⟩)
    · have hma : m ≤ j a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have h2 : ∀ g : Fin n → ℕ, ∑ x, g x = g a + g c +
          ∑ x ∈ (Finset.univ.erase a).erase c, g x := fun g => by
        rw [add_assoc, Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hac.symm, Finset.mem_univ c⟩),
          Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      rw [Set.mem_ofPred_eq, h2, Function.update_of_ne hac, Function.update_self,
        Function.update_self, Finset.sum_congr rfl (g := fun x => j x) fun x hx => ?_]
      · rw [Set.mem_ofPred_eq, h2] at hj
        omega
      · rw [Finset.mem_erase, Finset.mem_erase] at hx
        rw [Function.update_of_ne hx.1, Function.update_of_ne hx.2.1]
    · beta_reduce
      congr 1
      funext x
      simp only [Function.update_apply]
      split_ifs <;> rfl
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-- The braiding of two neighbouring factors preserves the highest weight spaces over the field. -/
theorem adjacentOperator_mem_highest (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hs : ∀ j : ℕ, lowerCoeff q s j ≠ 0) {n l : ℕ}
    (i : Fin (n - 1)) {x : ⨂[k]^n (ℕ →₀ k)} (hx : x ∈ highestBaseChange q s n l) :
    TensorPower.adjacentOperator k (ℕ →₀ k) n i (braiding q s) x ∈
      highestBaseChange q s n l := by
  rw [highestBaseChange_eq, Submodule.mem_inf, LinearMap.mem_ker] at hx ⊢
  refine ⟨adjacentOperator_mem_level hq i hx.1, ?_⟩
  rw [← Module.End.mul_apply, ← (adjacentOperator_commute_powRep hq hs i _).eq,
    Module.End.mul_apply, hx.2, map_zero]

end

end GenericVerma

end QuantumGroup
