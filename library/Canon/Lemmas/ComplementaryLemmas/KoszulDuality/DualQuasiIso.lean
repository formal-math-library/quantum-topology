import Canon.AlgebraicGeometry.IndCoh.KoszulDuality
import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.QuasiIso
import Canon.Lemmas.LinearAlgebra.InternalSum
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Koszul duality respects quasi-isomorphisms of bounded below modules

The Koszul dual of a DG module over an exterior algebra is its tensor product with a symmetric
algebra. For modules that are bounded below only finitely many degrees of the symmetric algebra
matter at a time, and Koszul duality takes quasi-isomorphisms to quasi-isomorphisms.
-/

universe u v w w'

open TensorProduct

namespace ComplementaryLemmas.KoszulDuality

section Symmetric

variable (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V]

/-- The symmetric algebra is the direct sum of its homogeneous parts. -/
theorem isInternal_sym : DirectSum.IsInternal (SymmetricAlgebra.sym R V) := by
  -- multiply the generators by a variable and read off the coefficients
  let φ : SymmetricAlgebra R V →ₐ[R] Polynomial (SymmetricAlgebra R V) :=
    SymmetricAlgebra.lift ((Polynomial.monomial 1).restrictScalars R ∘ₗ SymmetricAlgebra.ι R V)
  have hφ {k : ℕ} {x : SymmetricAlgebra R V} (hx : x ∈ SymmetricAlgebra.sym R V k) :
      φ x = Polynomial.monomial k x := by
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r => exact φ.commutes r
    | add x y i hx hy ihx ihy => rw [map_add, ihx, ihy, map_add]
    | mem_mul m hm i x hx ih =>
      obtain ⟨v, rfl⟩ := hm
      rw [map_mul, ih, SymmetricAlgebra.lift_ι_apply, Nat.succ_eq_one_add]
      exact Polynomial.monomial_mul_monomial _ _ _ _
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · refine iSupIndep_def.2 fun k => Submodule.disjoint_def.2 fun x hx hx' => ?_
    have h : ⨆ (j) (_ : j ≠ k), SymmetricAlgebra.sym R V j ≤
        LinearMap.ker ((Polynomial.lcoeff _ k).restrictScalars R ∘ₗ φ.toLinearMap) :=
      iSup₂_le fun j hj y hy => by
        simp [hφ hy, Polynomial.coeff_monomial, hj]
    simpa [hφ hx] using h hx'
  · refine eq_top_iff.2 fun x _ => ?_
    induction x using SymmetricAlgebra.induction with
    | algebraMap r => exact Submodule.mem_iSup_of_mem 0 (by simp)
    | ι v => exact Submodule.mem_iSup_of_mem 1 (by simp)
    | mul x y hx hy =>
      have h (P : Submodule R (SymmetricAlgebra R V)) : (⨆ k : ℕ, P ^ k) * (⨆ k : ℕ, P ^ k) ≤
          ⨆ k : ℕ, P ^ k := by
        simp only [Submodule.iSup_mul, Submodule.mul_iSup, ← pow_add]
        exact iSup₂_le fun i j => le_iSup (fun k : ℕ => P ^ k) _
      exact h _ (Submodule.mul_mem_mul (hx trivial) (hy trivial))
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

end Symmetric

variable {R : Type u} {W : Type v} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type*}
  [Fintype κ] (b : Module.Basis κ R W) {M : Type w} [AddCommGroup M] [Module R M]
  (A : ExteriorAlgebra.DGModule R W M)

/-- The differential of the Koszul dual is that of the module up to terms of higher degree in the
symmetric algebra. -/
theorem koszulDual_d_tmul_sub_mem (p : ℕ) (s : SymmetricAlgebra R (Module.Dual R W))
    (hs : s ∈ SymmetricAlgebra.sym R (Module.Dual R W) p) (u : M) :
    (A.koszulDual b).d.restrictScalars R (s ⊗ₜ u) - s ⊗ₜ A.d u ∈
      degreesGE M (SymmetricAlgebra.sym R (Module.Dual R W)) (p + 1) := by
  simp only [ExteriorAlgebra.DGModule.koszulDual, LinearMap.restrictScalars_apply,
    LinearMap.add_apply, LinearMap.sum_apply, AlgebraTensorModule.map_tmul, LinearMap.id_apply,
    LinearMap.mul_apply', add_sub_cancel_left]
  refine sum_mem fun i _ => tmul_mem_degreesGE le_rfl ?_ _
  rw [SymmetricAlgebra.sym, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hs

/-- Tensors of high degree in the symmetric algebra have no part in a given degree. -/
theorem decompose_eq_zero [DirectSum.Decomposition (A.koszulDual b).grade] {n₀ n : ℤ}
    (hA : ∀ j < n₀, A.grade j = ⊥) {m : ℕ} (hm : n - 2 * m < n₀)
    {x : SymmetricAlgebra R (Module.Dual R W) ⊗[R] M}
    (hx : x ∈ degreesGE M (SymmetricAlgebra.sym R (Module.Dual R W)) m) :
    (DirectSum.decompose (A.koszulDual b).grade x n : SymmetricAlgebra R (Module.Dual R W) ⊗[R] M) =
      0 := by
  let f : SymmetricAlgebra R (Module.Dual R W) ⊗[R] M →ₗ[R]
      SymmetricAlgebra R (Module.Dual R W) ⊗[R] M := ((A.koszulDual b).grade n).subtype ∘ₗ
    DirectSum.component R ℤ (fun j => (A.koszulDual b).grade j) n ∘ₗ
      (DirectSum.decomposeLinearEquiv (A.koszulDual b).grade).toLinearMap
  refine (Submodule.mem_bot R).1 (map_mem_of_tmul (f := f) (fun q hq s hs c => ?_) hx)
  have hc : c ∈ ⨆ j, A.grade j := A.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  induction hc using Submodule.iSup_induction' with
  | mem j c hc =>
    have h : s ⊗ₜ c ∈ (A.koszulDual b).grade (j + 2 * q) :=
      Submodule.subset_span ⟨q, s, c, hs, by rwa [add_sub_cancel_right], rfl⟩
    by_cases hj : j + 2 * q = n
    · rw [hA j (by lia), Submodule.mem_bot] at hc
      rw [hc, tmul_zero, map_zero]
      exact zero_mem _
    · exact (Submodule.mem_bot R).2 (DirectSum.decompose_of_mem_ne _ h hj)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [tmul_add, map_add]
    exact add_mem hx hy

variable {A} {M' : Type w'} [AddCommGroup M'] [Module R M'] {A' : ExteriorAlgebra.DGModule R W M'}

/-- **Koszul duality takes quasi-isomorphisms between bounded below modules to
quasi-isomorphisms.** -/
theorem isQuasiIso_koszulDualMap (φ : A.Hom A') (hA : A.IsBoundedBelow) (hA' : A'.IsBoundedBelow)
    (h : IsQuasiIso A.d A'.d φ.toLinearMap) :
    IsQuasiIso (A.koszulDual b).d (A'.koszulDual b).d
      (ExteriorAlgebra.DGModule.koszulDualMap b φ).toLinearMap := by
  classical
  have : Module.Free R (Module.Dual R W) := .of_basis b.dualBasis
  let := (A.koszulDual b).isInternal.chooseDecomposition
  let := (A'.koszulDual b).isInternal.chooseDecomposition
  let D := (A.koszulDual b).d.restrictScalars R
  let D' := (A'.koszulDual b).d.restrictScalars R
  let F := (ExteriorAlgebra.DGModule.koszulDualMap b φ).toLinearMap.restrictScalars R
  obtain ⟨n₀, hn₀⟩ := hA
  obtain ⟨n₁, hn₁⟩ := hA'
  refine isQuasiIso_of_forall fun x y hx hxy => ?_
  -- finitely many degrees matter
  let P (n : ℤ) (x : SymmetricAlgebra R (Module.Dual R W) ⊗[R] M) :
      SymmetricAlgebra R (Module.Dual R W) ⊗[R] M :=
    DirectSum.decompose (A.koszulDual b).grade x n
  let P' (n : ℤ) (x : SymmetricAlgebra R (Module.Dual R W) ⊗[R] M') :
      SymmetricAlgebra R (Module.Dual R W) ⊗[R] M' :=
    DirectSum.decompose (A'.koszulDual b).grade x n
  obtain ⟨I, hI, hI'⟩ : ∃ I : Finset ℤ, x = ∑ n ∈ I, P n x ∧ y = ∑ n ∈ I, P' (n - 1) y := by
    refine ⟨(DirectSum.decompose (A.koszulDual b).grade x).support ∪
      (DirectSum.decompose (A'.koszulDual b).grade y).support.image (· + 1), ?_, ?_⟩
    · refine (DirectSum.sum_support_decompose (A.koszulDual b).grade x).symm.trans
        (Finset.sum_subset Finset.subset_union_left fun n _ hn => ?_)
      rw [DFinsupp.notMem_support_iff.1 hn, ZeroMemClass.coe_zero]
    · refine (DirectSum.sum_support_decompose (A'.koszulDual b).grade y).symm.trans
        (Eq.trans ?_ (Finset.sum_subset Finset.subset_union_right fun n _ hn => ?_))
      · rw [Finset.sum_image (add_left_injective 1).injOn]
        simp only [P', add_sub_cancel_right]
      · have hn' : n - 1 ∉ (DirectSum.decompose (A'.koszulDual b).grade y).support := fun h =>
          hn (Finset.mem_image.2 ⟨n - 1, h, sub_add_cancel n 1⟩)
        simp only [P', DFinsupp.notMem_support_iff.1 hn', ZeroMemClass.coe_zero]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ n ∈ I, n - 2 * m < n₀ ∧ n - 1 - 2 * m < n₁ := by
    obtain ⟨B, hB⟩ := I.bddAbove
    refine ⟨(B - min n₀ n₁ + 1).toNat, fun n hn => ?_⟩
    have : n ≤ B := hB hn
    omega
  obtain ⟨u, v, hu, hv⟩ := exists_mem_degreesGE_of_isQuasiIso (isInternal_sym R (Module.Dual R W))
    (fun _ => A.d_comp_d) (fun _ => A'.d_comp_d) (fun _ => φ.comp_d) (fun _ => h) (D := D)
    (D' := D') (LinearMap.ext fun x => LinearMap.congr_fun (A.koszulDual b).d_comp_d x)
    (LinearMap.ext fun x => LinearMap.congr_fun (A'.koszulDual b).d_comp_d x)
    (LinearMap.ext fun x => LinearMap.congr_fun
      (ExteriorAlgebra.DGModule.koszulDualMap b φ).comp_d x)
    (koszulDual_d_tmul_sub_mem b A) (koszulDual_d_tmul_sub_mem b A') hx hxy m
  have hD (n : ℤ) : P n (D u) = D (P (n - 1) u) :=
    DirectSum.coe_decompose_map _ _ (add_left_injective 1) (fun n _ h =>
      (A.koszulDual b).d_grade n (Submodule.mem_map_of_mem h)) u (sub_add_cancel n 1)
  have hD' (n : ℤ) : P' (n - 1) (D' v) = D' (P' (n - 2) v) :=
    DirectSum.coe_decompose_map _ _ (add_left_injective 1) (fun n _ h =>
      (A'.koszulDual b).d_grade n (Submodule.mem_map_of_mem h)) v (by ring)
  have hF (n : ℤ) : P' n (F u) = F (P n u) := DirectSum.coe_decompose_map _ _ Function.injective_id
    (fun n _ h => (ExteriorAlgebra.DGModule.koszulDualMap b φ).map_grade n
      (Submodule.mem_map_of_mem h)) u rfl
  refine ⟨∑ n ∈ I, P (n - 1) u, ∑ n ∈ I, P' (n - 2) v, ?_, ?_⟩
  · refine (congrArg₂ (· + ·) hI (map_sum D _ I)).trans
      (Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun n hn => ?_))
    have h₁ := decompose_eq_zero b A hn₀ (hm n hn).1 hu
    rw [DirectSum.decompose_add] at h₁
    exact (congrArg (P n x + ·) (hD n).symm).trans h₁
  · have h₂ : ∑ n ∈ I, (P' (n - 1) y - (F (P (n - 1) u) + D' (P' (n - 2) v))) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have h₁ := decompose_eq_zero b A' hn₁ (hm n hn).2 hv
        rw [DirectSum.decompose_sub, DirectSum.decompose_add] at h₁
        rw [← hF, ← hD']
        exact h₁
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hI', ← map_sum, ← map_sum] at h₂
    exact h₂

end ComplementaryLemmas.KoszulDuality
