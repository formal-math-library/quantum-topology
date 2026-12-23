import Canon.Lemmas.ClassicalLanglands.DetCohomology.Lattice.Chart
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.IsTensorProduct

/-!
# Laurent frames

A Laurent frame writes a module with an automorphism `t` as an equivariant direct summand of
`R[T;T⁻¹]^k`, by elements `v i` and coordinates along the `tⁿ v i`. A frame is adapted to a chart
when the `v i` lie in it and its elements have no coordinates of negative degree. A finite
projective chart has an adapted frame; frames pass to every change of base.

## Main statements

* `ClassicalLanglands.DetCohomology.Lattice.IsChart.exists_frame`.
* `ClassicalLanglands.DetCohomology.Lattice.LaurentFrame.baseChange`.
-/

open Polynomial
open scoped LaurentPolynomial

universe u v w

namespace ClassicalLanglands.DetCohomology.Lattice

variable {R : Type u} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]

/-- An equivariant presentation of `(M, t)` as a direct summand of `R[T;T⁻¹]^k`. -/
structure LaurentFrame (t : M ≃ₗ[R] M) (k : ℕ) where
  /-- The images of the standard basis vectors. -/
  v : Fin k → M
  /-- The coordinates. -/
  c : M →ₗ[R] (Fin k × ℤ →₀ R)
  sum_eq : ∀ m, Finsupp.linearCombination R (fun p : Fin k × ℤ => (t ^ p.2) (v p.1)) (c m) = m
  coord_map : ∀ m i n, c (t m) (i, n + 1) = c m (i, n)

namespace LaurentFrame

variable {t : M ≃ₗ[R] M} {k : ℕ} (F : LaurentFrame t k)

/-- A coordinate functional. -/
noncomputable def coord (p : Fin k × ℤ) : M →ₗ[R] R :=
  (Finsupp.lapply p).comp F.c

/-- Powers of `t` shift the coordinates. -/
theorem coord_zpow (z : ℤ) (m : M) (i : Fin k) (n : ℤ) :
    F.c ((t ^ z) m) (i, n + z) = F.c m (i, n) := by
  induction z using Int.induction_on generalizing n with
  | zero => simp
  | succ z ih =>
    rw [add_comm (z : ℤ) 1, zpow_add, zpow_one, LinearEquiv.mul_apply,
      show n + (1 + (z : ℤ)) = (n + z) + 1 by ring, F.coord_map, ih]
  | pred z ih =>
    have h : (t ^ (-(z : ℤ) - 1)) m = t.symm ((t ^ (-(z : ℤ))) m) := by
      rw [show t.symm = t⁻¹ from rfl, ← LinearEquiv.mul_apply, ← zpow_neg_one, ← zpow_add]
      congr 2
      ring
    have := F.coord_map (t.symm ((t ^ (-(z : ℤ))) m)) i (n + (-(z : ℤ) - 1))
    rw [LinearEquiv.apply_symm_apply, show n + (-(z : ℤ) - 1) + 1 = n + -z by ring, ih] at this
    rw [h, ← this]

/-- A frame is adapted to a chart when it spans it with coordinates of degree at least `0`. -/
structure IsAdapted {M₀ : Type v} [AddCommGroup M₀] [Module R M₀] (F : LaurentFrame t k)
    (ι : M₀ →ₗ[R] M) : Prop where
  zpow_mem : ∀ i (n : ℤ), 0 ≤ n → (t ^ n) (F.v i) ∈ LinearMap.range ι
  coord_neg : ∀ p i n, n < 0 → F.c (ι p) (i, n) = 0

/-- A module with a frame is projective. -/
theorem projective (F : LaurentFrame t k) : Module.Projective R M :=
  Module.Projective.of_split F.c
    (Finsupp.linearCombination R (fun p : Fin k × ℤ => (t ^ p.2) (F.v p.1)))
    (LinearMap.ext F.sum_eq)

section BaseChange

variable {S : Type*} [CommRing S] [Algebra R S] {M' : Type*} [AddCommGroup M'] [Module R M']
  [Module S M'] [IsScalarTower R S M'] {t' : M' ≃ₗ[S] M'} {j : M →ₗ[R] M'}

omit [Algebra R S] [IsScalarTower R S M'] in
/-- A map intertwining two automorphisms intertwines their powers. -/
theorem _root_.ClassicalLanglands.DetCohomology.Lattice.map_zpow_eq
    (ht : ∀ m, j (t m) = t' (j m)) (z : ℤ) (m : M) : j ((t ^ z) m) = (t' ^ z) (j m) := by
  induction z using Int.induction_on generalizing m with
  | zero => simp
  | succ z ih => rw [zpow_add, zpow_one, LinearEquiv.mul_apply, ih, ht, zpow_add, zpow_one,
      LinearEquiv.mul_apply]
  | pred z ih =>
    rw [zpow_sub, zpow_one, LinearEquiv.mul_apply, ih, zpow_sub, zpow_one, LinearEquiv.mul_apply]
    congr 1
    refine t'.injective ?_
    rw [← ht]
    show j (t (t.symm m)) = t' (t'.symm (j m))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The base change of a frame. -/
noncomputable def baseChange (hj : IsBaseChange S j) (ht : ∀ m, j (t m) = t' (j m)) :
    LaurentFrame t' k where
  v i := j (F.v i)
  c := hj.lift ((Finsupp.mapRange.linearMap (Algebra.linearMap R S)).comp F.c)
  sum_eq := LinearMap.congr_fun (hj.algHom_ext
    ((Finsupp.linearCombination S fun p : Fin k × ℤ => (t' ^ p.2) (j (F.v p.1))).comp
      (hj.lift ((Finsupp.mapRange.linearMap (Algebra.linearMap R S)).comp F.c))) LinearMap.id
    fun m => by
      conv_rhs => rw [LinearMap.id_apply, ← F.sum_eq m]
      rw [LinearMap.comp_apply, hj.lift_eq, LinearMap.comp_apply]
      simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum,
        map_zpow_eq ht, algebraMap_smul])
  coord_map m i n := LinearMap.congr_fun (hj.algHom_ext
    ((Finsupp.lapply (i, n + 1)).comp ((hj.lift
      ((Finsupp.mapRange.linearMap (Algebra.linearMap R S)).comp F.c)).comp t'.toLinearMap))
    ((Finsupp.lapply (i, n)).comp (hj.lift
      ((Finsupp.mapRange.linearMap (Algebra.linearMap R S)).comp F.c))) fun m => by
    simp [← ht, hj.lift_eq, F.coord_map]) m

/-- The coordinates of the image of an element. -/
theorem baseChange_c_map (hj : IsBaseChange S j) (ht : ∀ m, j (t m) = t' (j m)) (m : M)
    (p : Fin k × ℤ) : (F.baseChange hj ht).c (j m) p = algebraMap R S (F.c m p) := by
  show hj.lift ((Finsupp.mapRange.linearMap (Algebra.linearMap R S)).comp F.c) (j m) p = _
  rw [hj.lift_eq]
  simp

variable {M₀ : Type v} [AddCommGroup M₀] [Module R M₀] {ι : M₀ →ₗ[R] M} {M₀' : Type*}
  [AddCommGroup M₀'] [Module R M₀'] [Module S M₀'] [IsScalarTower R S M₀'] {ι' : M₀' →ₗ[S] M'}
  {j₀ : M₀ →ₗ[R] M₀'}

/-- An adapted frame stays adapted after base change. -/
theorem IsAdapted.baseChange {F : LaurentFrame t k} (hF : F.IsAdapted ι) (hj : IsBaseChange S j)
    (ht : ∀ m, j (t m) = t' (j m)) (hj₀ : IsBaseChange S j₀) (hι : ∀ p, j (ι p) = ι' (j₀ p)) :
    (F.baseChange hj ht).IsAdapted ι' where
  zpow_mem i n hn := by
    obtain ⟨p, hp⟩ := hF.zpow_mem i n hn
    exact ⟨j₀ p, by rw [← hι, hp]; exact map_zpow_eq ht n _⟩
  coord_neg p i n hn := LinearMap.congr_fun (hj₀.algHom_ext
    ((Finsupp.lapply (i, n)).comp ((F.baseChange hj ht).c.comp ι')) 0 fun q => by
      simp [← hι, baseChange_c_map, hF.coord_neg q i n hn]) p

end BaseChange

end LaurentFrame

variable {M₀ : Type v} [AddCommGroup M₀] [Module R[X] M₀] [Module R M₀] [IsScalarTower R R[X] M₀]
  {t : M ≃ₗ[R] M} {ι : M₀ →ₗ[R] M}

/-- A finite projective chart has an adapted frame. -/
theorem IsChart.exists_frame [Module.Finite R[X] M₀] [Module.Projective R[X] M₀]
    (h : IsChart t ι) : ∃ (k : ℕ) (F : LaurentFrame t k), F.IsAdapted ι := by
  classical
  obtain ⟨k, s, e, -, -, hse⟩ := Module.Finite.exists_comp_eq_id_of_projective R[X] M₀
  choose ψ hψι hψt using fun i ↦ h.exists_extend ((LinearMap.proj i).comp e)
  let v : Fin k → M := fun i => ι (s (Pi.single i 1))
  let c : M →ₗ[R] (Fin k × ℤ →₀ R) := ∑ i, (Finsupp.lmapDomain R R (Prod.mk i)).comp
    ((AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap.comp (ψ i))
  have hc : ∀ m i n, c m (i, n) = (ψ i m).coeff n := by
    intro m i n
    simp only [c, LinearMap.coe_sum, Finset.sum_apply, Finsupp.coe_finsetSum, LinearMap.comp_apply,
      Finsupp.lmapDomain_apply, LinearEquiv.coe_coe]
    rw [Finset.sum_eq_single i (fun b _ hb => Finsupp.mapDomain_of_notMem_range _ _ (by simp [hb]))
      (by simp), Finsupp.mapDomain_apply (Prod.mk_right_injective i)]
    rfl
  let Φ : M →ₗ[R] M :=
    (Finsupp.linearCombination R fun p : Fin k × ℤ => (t ^ p.2) (v p.1)).comp c
  have hΦ : ∀ m, Φ m = ∑ i, (ψ i m).coeff.sum fun n a => a • (t ^ n) (v i) := by
    intro m
    simp only [Φ, c, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, map_sum,
      Finsupp.lmapDomain_apply, LinearEquiv.coe_coe, Finsupp.linearCombination_mapDomain]
    rfl
  have hιΦ : ∀ q, Φ (ι q) = ι q := by
    intro q
    have key : ∀ (f : R[X]) i,
        f.toLaurent.coeff.sum (fun n a => a • (t ^ n) (v i)) = ι (f • s (Pi.single i 1)) := by
      intro f i
      induction f using Polynomial.induction_on' with
      | add f g hf hg =>
        rw [add_smul, map_add, map_add, ← hf, ← hg, AddMonoidAlgebra.coeff_add,
          Finsupp.sum_add_index] <;> intros <;> simp [add_smul]
      | monomial n a =>
        rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
          ← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
          IsScalarTower.algebraMap_smul, map_smul, h.map_X_pow]
    rw [hΦ]
    simp only [hψι, key, ← map_sum]
    congr 1
    conv_rhs => rw [← LinearMap.id_apply (R := R[X]) q, ← hse, LinearMap.comp_apply,
      pi_eq_sum_univ' (e q), map_sum]
    simp
  have hcs : ∀ m i n, c (t m) (i, n + 1) = c m (i, n) := by
    intro m i n
    have e₁ := hψt i (t m)
    rw [LinearEquiv.symm_apply_apply] at e₁
    rw [hc, hc, e₁, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
    congr 1
    ring
  have hΦt : ∀ m, Φ (t m) = t (Φ m) := by
    intro m
    have hd : c (t m) =
        (c m).mapDomain (fun p : Fin k × ℤ => (p.1, p.2 + 1)) := by
      ext ⟨i, n⟩
      have hinj : Function.Injective (fun p : Fin k × ℤ => (p.1, p.2 + 1)) :=
        fun p q hpq => by simpa [Prod.ext_iff] using hpq
      conv_rhs => rw [show ((i, n) : Fin k × ℤ) = (fun p : Fin k × ℤ => (p.1, p.2 + 1)) (i, n - 1)
        from by simp, Finsupp.mapDomain_apply hinj]
      rw [← hcs m i (n - 1), sub_add_cancel]
    simp only [Φ, LinearMap.comp_apply, hd, Finsupp.linearCombination_mapDomain]
    simp only [Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun p _ => ?_
    rw [map_smul, Function.comp_apply, add_comm, zpow_add, zpow_one, LinearEquiv.mul_apply]
  refine ⟨k, ⟨v, c, fun m => ?_, hcs⟩,
    fun i _ hn => h.zpow_map_mem hn ⟨_, rfl⟩, fun p i n hn => ?_⟩
  · obtain ⟨n, q, hq⟩ := h.exists_pow_mem m
    have hn : ∀ (n : ℕ) m, Φ ((t ^ (n : ℤ)) m) = (t ^ (n : ℤ)) (Φ m) := by
      intro n m
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, add_comm, zpow_add, zpow_one, LinearEquiv.mul_apply,
          hΦt, ih, LinearEquiv.mul_apply]
    refine (t ^ (n : ℤ)).injective ?_
    show (t ^ (n : ℤ)) (Φ m) = _
    rw [← hn, ← hq, hιΦ]
  · show c (ι p) (i, n) = 0
    rw [hc, hψι]
    by_contra hne
    have hmem := Finsupp.mem_support_iff.2 hne
    rw [LaurentPolynomial.support_coeff_toLaurent, Finset.mem_map] at hmem
    obtain ⟨l, -, rfl⟩ := hmem
    exact absurd hn (by simp)

end ClassicalLanglands.DetCohomology.Lattice
