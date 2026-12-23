/-
Lie subalgebras over a smaller field whose adjoint action has eigenvalues in that field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.ConstantRoots
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Weights over a smaller field

Let the elements of a finite-dimensional Lie subalgebra over `k` of a Lie algebra over `K` act with
eigenvalues in `k`. For a generic element `h` of a Cartan subalgebra, the elements of the subalgebra
in the generalised centraliser of `h` are nilpotent on a subspace of small codimension.

## Main result

* `LieAlgebra.exists_nilpotent_subspace`.
-/

open Module Polynomial Set

namespace LieAlgebra

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [CharZero k] [LieRing V]
  [LieAlgebra k V] [LieAlgebra K V] [IsScalarTower k K V] [FiniteDimensional K V]

/-- **Nilpotent elements of small codimension.** -/
theorem exists_nilpotent_subspace (h0 : ∀ v : V, LinearMap.trace K V (ad K V v) = 0)
    (A : LieSubalgebra k V) [FiniteDimensional k A] (hA : ∀ s ∈ A, ∃ p : k[X],
      p.Splits ∧ p.map (algebraMap k K) = (ad K V s).charpoly) :
    ∃ h ∈ A, ∃ U : Submodule k V, (∀ s ∈ U, s ∈ A ∧ IsNilpotent (ad K V s) ∧
      s ∈ (ad K V h).maxGenEigenspace 0) ∧
      finrank k (A.toSubmodule ⊓ ((ad K V h).maxGenEigenspace 0).restrictScalars k :
        Submodule k V) ≤
          finrank k U + (finrank K V - finrank K ((ad K V h).maxGenEigenspace 0) - 1) := by
  classical
  obtain ⟨h₀, hc⟩ := exists_isCartanSubalgebra_engel k A
  set H := LieSubalgebra.engel k h₀
  let f (y : H) : End K V := ad K V (y : A)
  -- the subalgebra acts nilpotently on itself
  obtain ⟨n, hn⟩ := LieModule.exists_forall_pow_toEnd_eq_zero k H H
  have h1 (x y : H) : (f x ^ n) (y : A) = 0 := by
    have h2 (n : ℕ) (y : H) : (f x ^ n) (y : A) = (((LieModule.toEnd k H H x ^ n) y : H) : A) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', End.mul_apply, ih, pow_succ', End.mul_apply]; rfl
    rw [h2, hn]
    rfl
  have h2 (x y : H) (φ : K) :
      MapsTo (f x) ((f y).maxGenEigenspace φ) ((f y).maxGenEigenspace φ) := fun v hv => by
    have h3 := LieModule.lie_mem_maxGenEigenspace_toEnd (R := K) (L := V) (M := V) (χ₁ := 0)
      (χ₂ := φ) (x := (y : A)) (y := (x : A)) (m := v)
      (End.mem_maxGenEigenspace _ _ _ |>.2 ⟨n, by rw [zero_smul, sub_zero]; exact h1 y x⟩) hv
    rwa [zero_add] at h3
  have h3 (y : H) : ⨆ μ, (f y).maxGenEigenspace μ = ⊤ := by
    obtain ⟨p, hp, hp'⟩ := hA _ (y : A).2
    exact End.iSup_maxGenEigenspace_eq_top_of_splits (hp' ▸ hp.map _)
  let W (χ : H → K) : Submodule K V := ⨅ y, (f y).maxGenEigenspace (χ y)
  have hW1 : iSupIndep W := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f h2
  have hW2 : ⨆ χ, W χ = ⊤ := End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f h2 h3
  have hW3 (χ y) : MapsTo (f y) (W χ) (W χ) := fun v hv => by
    rw [SetLike.mem_coe, Submodule.mem_iInf] at hv ⊢
    exact fun z => h2 y z _ (hv z)
  have hW := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hW1 hW2
  have hfin : {χ | W χ ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hW1
  -- the eigenvalues are traces
  have h4 (χ y) : LinearMap.trace K (W χ) ((f y).restrict (hW3 χ y)) = finrank K (W χ) * χ y := by
    have h5 : IsNilpotent ((f y).restrict (hW3 χ y) - χ y • 1) := by
      have h6 (n : ℕ) (v : W χ) : ((((f y).restrict (hW3 χ y) - χ y • 1) ^ n) v : V) =
          ((f y - χ y • 1) ^ n) v := by
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', End.mul_apply, pow_succ', End.mul_apply, ← ih]; rfl
      refine ⟨(f y).maxGenEigenspaceIndex (χ y), LinearMap.ext fun v => Subtype.ext ?_⟩
      have h7 := (Submodule.mem_iInf _).1 v.2 y
      rw [End.maxGenEigenspace_eq, End.mem_genEigenspace_nat] at h7
      exact (h6 _ v).trans h7
    have h6 := (LinearMap.isNilpotent_trace_of_isNilpotent h5).eq_zero
    rw [map_sub, map_smul, LinearMap.trace_one, sub_eq_zero] at h6
    rw [h6, smul_eq_mul, mul_comm]
  have h5 (y) : ∑ χ ∈ hfin.toFinset, finrank K (W χ) * χ y = 0 := by
    rw [← h0 (y : A), LinearMap.trace_eq_sum_trace_restrict' hW hfin (f := f y) (hW3 · y)]
    exact Finset.sum_congr rfl fun χ _ => (h4 χ y).symm
  have h6 : ∑ χ ∈ hfin.toFinset, finrank K (W χ) = finrank K V := by
    have h7 := LinearMap.trace_eq_sum_trace_restrict' hW hfin (f := 1) fun χ v hv => hv
    rw [LinearMap.trace_one] at h7
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    refine (Nat.cast_injective (R := K) ?_).symm
    rw [h7, Nat.cast_sum]
    exact Finset.sum_congr rfl fun χ _ => LinearMap.trace_one K (W χ)
  have hK : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  -- the weights are linear, with values in the smaller field
  have h7 (χ) (hχ : W χ ≠ ⊥) : ∃ l : Dual k H, ∀ y, algebraMap k K (l y) = χ y := by
    have h8 : (finrank K (W χ) : K) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (Submodule.one_le_finrank_iff.2 hχ))
    have h9 (y) : ∃ c, algebraMap k K c = χ y := by
      obtain ⟨p, hp, hp'⟩ := hA _ (y : A).2
      have h10 : (f y).HasEigenvalue (χ y) :=
        End.HasUnifEigenvalue.lt (k := ⊤) zero_lt_one fun h =>
          hχ (eq_bot_iff.2 ((iInf_le _ y).trans h.le))
      rw [End.hasEigenvalue_iff_isRoot_charpoly, ← hp'] at h10
      have h11 := (mem_roots (hp' ▸ (LinearMap.charpoly_monic _).ne_zero)).2 h10
      rw [hp.roots_map, Multiset.mem_map] at h11
      exact h11.imp fun _ h => h.2
    choose l hl using h9
    refine ⟨⟨⟨l, fun y z => (algebraMap k K).injective (mul_left_cancel₀ h8 ?_)⟩,
      fun c y => (algebraMap k K).injective (mul_left_cancel₀ h8 ?_)⟩, hl⟩
    · rw [map_add, mul_add, hl, hl, hl, ← h4, ← h4, ← h4, ← map_add]
      congr 1
      ext v
      exact add_lie ((y : A) : V) ((z : A) : V) (v : V)
    · rw [RingHom.id_apply, smul_eq_mul, map_mul, mul_left_comm, hl, hl, ← h4, ← h4,
        ← smul_eq_mul, ← map_smul]
      congr 1
      ext v
      exact (smul_lie c ((y : A) : V) (v : V)).trans (algebraMap_smul K c _).symm
  choose! l hl using h7
  let J : Finset (H → K) := hfin.toFinset.erase 0
  have hJ {χ} : χ ∈ J ↔ χ ≠ 0 ∧ W χ ≠ ⊥ := by rw [Finset.mem_erase, Finite.mem_toFinset]; rfl
  -- an element on which no nonzero weight vanishes
  obtain ⟨h, hh⟩ := Dual.exists_forall_ne_zero_of_forall_exists (fun χ : J => l χ) fun χ => by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 (hJ.1 χ.2).1
    exact ⟨y, fun h => hy (by rw [← hl _ (hJ.1 χ.2).2, h, map_zero]; rfl)⟩
  have h8 : (f h).maxGenEigenspace 0 = W 0 := by
    have h9 : W 0 ≤ (f h).maxGenEigenspace 0 := iInf_le _ h
    have h10 : ⨆ χ, W χ ≤ W 0 ⊔ ⨆ μ ≠ 0, (f h).maxGenEigenspace μ := iSup_le fun χ => by
      by_cases hχ : χ = 0
      · exact hχ ▸ le_sup_left
      by_cases hχ' : W χ = ⊥
      · exact hχ' ▸ bot_le
      refine le_sup_of_le_right ((iInf_le _ h).trans (le_iSup₂_of_le (χ h) ?_ le_rfl))
      exact hl _ hχ' h ▸ (_root_.map_ne_zero _).2 (hh ⟨χ, hJ.2 ⟨hχ, hχ'⟩⟩)
    refine le_antisymm ?_ h9
    rw [← top_inf_eq ((f h).maxGenEigenspace 0)]
    refine (inf_le_inf_right _ (hW2.ge.trans h10)).trans ?_
    rw [sup_inf_assoc_of_le _ h9, inf_comm, ((f h).independent_maxGenEigenspace 0).eq_bot,
      sup_bot_eq]
  let i : H →ₗ[k] V := A.toSubmodule.subtype ∘ₗ H.toSubmodule.subtype
  have hi : Function.Injective i := Subtype.val_injective.comp Subtype.val_injective
  let Φ : H →ₗ[k] (J → k) := LinearMap.pi fun χ => l χ
  refine ⟨(h : A), (h : A).2, (LinearMap.ker Φ).map i, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(y : A).2, ?_, ?_⟩
    · have h9 : (f y).maxGenEigenspace 0 = ⊤ := by
        rw [← top_le_iff, ← hW2]
        refine iSup_le fun χ => ?_
        by_cases hχ' : W χ = ⊥
        · exact hχ' ▸ bot_le
        suffices h10 : χ y = 0 from h10 ▸ iInf_le _ y
        by_cases hχ : χ = 0
        · rw [hχ]; rfl
        have h10 := congr_fun hy ⟨χ, hJ.2 ⟨hχ, hχ'⟩⟩
        rw [← hl _ hχ', show l χ y = 0 from h10, map_zero]
      refine ⟨(f y).maxGenEigenspaceIndex 0, LinearMap.ext fun v => ?_⟩
      have h10 := (h9.ge : (⊤ : Submodule K V) ≤ _) (Submodule.mem_top (x := v))
      rw [End.maxGenEigenspace_eq, End.mem_genEigenspace_nat, zero_smul, sub_zero] at h10
      exact h10
    · rw [End.mem_maxGenEigenspace]
      exact ⟨n, by rw [zero_smul, sub_zero]; exact h1 h y⟩
  · have h9 : A.toSubmodule ⊓ ((ad K V (h : A)).maxGenEigenspace 0).restrictScalars k ≤
        LinearMap.range i := fun v hv => by
      have h10 : v ∈ W 0 := h8 ▸ hv.2
      obtain ⟨m, hm⟩ := (End.mem_maxGenEigenspace _ _ _).1
        ((Submodule.mem_iInf _).1 h10 ⟨h₀, LieSubalgebra.self_mem_engel k h₀⟩)
      rw [Pi.zero_apply, zero_smul, sub_zero] at hm
      refine ⟨⟨⟨v, hv.1⟩, (LieSubalgebra.mem_engel_iff ..).2 ⟨m, Subtype.ext ?_⟩⟩, rfl⟩
      have h11 (m : ℕ) (v : A) :
          (((ad k A h₀ ^ m) v : A) : V) = (ad K V (h₀ : V) ^ m) v := by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', End.mul_apply, pow_succ', End.mul_apply, ← ih]; rfl
      exact (h11 m _).trans hm
    have h10 : ∑ χ ∈ J, finrank K (W χ) + finrank K (W 0) = finrank K V := by
      rw [← h6]
      by_cases h10 : W 0 = ⊥
      · rw [h10, finrank_bot, add_zero]
        exact Finset.sum_erase _ (by rw [h10, finrank_bot])
      · exact Finset.sum_erase_add _ _ (hfin.mem_toFinset.2 h10)
    have h11 : J.card ≤ ∑ χ ∈ J, finrank K (W χ) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun χ hχ => Submodule.one_le_finrank_iff.2 (hJ.1 hχ).2
    have h12 : finrank k (LinearMap.range Φ) ≤ J.card - 1 := by
      rcases isEmpty_or_nonempty J with hJ' | ⟨⟨χ, hχ⟩⟩
      · exact (finrank_zero_of_subsingleton (R := k) (M := LinearMap.range Φ)).trans_le zero_le
      let g : Dual k (J → k) := ∑ χ : J, (finrank K (W χ) : k) • LinearMap.proj χ
      have hg (c) : g c = ∑ χ : J, (finrank K (W χ) : k) * c χ := by
        simp [g]
      have h13 : g ≠ 0 := fun h => by
        have h14 := hg (Pi.single ⟨χ, hχ⟩ 1)
        rw [h, Finset.sum_eq_single ⟨χ, hχ⟩ (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero])
          (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same, mul_one] at h14
        exact (hJ.1 hχ).2 (Submodule.finrank_eq_zero.1 (Nat.cast_eq_zero.1 h14.symm))
      have h14 : LinearMap.range Φ ≤ LinearMap.ker g := by
        rintro _ ⟨y, rfl⟩
        have h15 : ∑ χ ∈ J, finrank K (W χ) * χ y = 0 := by
          rw [← h5 y]
          exact Finset.sum_erase _ (mul_zero _)
        refine (algebraMap k K).injective ?_
        rw [hg, map_zero, map_sum, ← h15, ← Finset.sum_coe_sort J]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [map_mul, map_natCast, ← hl _ (hJ.1 χ.2).2]
        rfl
      have h15 := Dual.finrank_ker_add_one_of_ne_zero h13
      rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h15
      have := Submodule.finrank_mono h14
      lia
    have h13 := Φ.finrank_range_add_finrank_ker
    have h14 := (Submodule.finrank_mono h9).trans_eq (LinearMap.finrank_range_of_inj hi)
    rw [← (Submodule.equivMapOfInjective i hi _).finrank_eq]
    rw [← h8] at h10
    change _ ≤ _ + (_ - finrank K ((f h).maxGenEigenspace 0) - 1)
    lia

end LieAlgebra
