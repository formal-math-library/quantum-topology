import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.Lie.NormalisedForm
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.Tilting.Linkage.Separation
import Canon.QuantumGroup.DefiningForm
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.IsSimple

/-!
# The Cartan datum and the defining form of a simple Lie algebra

For Chevalley generators of a simple Lie algebra of finite dimension over an algebraically closed
field of characteristic zero the Dynkin diagram is connected, so a Cartan datum with the Cartan
matrix is indecomposable and of finite type, its symmetrizers are fixed up to a factor, and a
multiple of the Killing form is the form that defines the quantum group.

## Main results

* `Bridge.SimpleLie.isIndecomposable`, `Bridge.SimpleLie.isFiniteType`: the Cartan datum.
* `Bridge.SimpleLie.exists_isDefiningForm`: a defining form exists.
-/

noncomputable section

open LieAlgebra LieModule Matrix QuantumGroup

namespace Bridge.SimpleLie

variable {ι K g : Type*} [Fintype ι] [Field K] [IsAlgClosed K] [CharZero K] [LieRing g]
  [LieAlgebra K g] [FiniteDimensional K g] [IsSimple K g] {H : LieSubalgebra K g}
  (b : LieAlgebra.Basis ι H)

/-- The Dynkin diagram of Chevalley generators of a simple Lie algebra is connected. -/
theorem forall_of_A_ne_zero (p : ι → Prop) {i j : ι} (hi : p i)
    (hp : ∀ i j, p i → b.A j i ≠ 0 → p j) : p j := by
  have : H.IsCartanSubalgebra := b.isCartanSubalgebra
  have h := b.base.induction_on_cartanMatrix (fun k => p (b.baseSupportEquiv.symm k))
    (i := b.baseSupportEquiv i) (j := b.baseSupportEquiv j) (by simpa using hi) fun k l hk hne => by
      rw [b.cartanMatrix_base_eq] at hne
      exact hp _ _ hk hne
  simpa using h

variable {C : CartanDatum ι} (hC : ∀ i j, C.cartan i j = b.A j i)

include hC

/-- A datum with the Cartan matrix of a simple Lie algebra is indecomposable. -/
theorem isIndecomposable [Nonempty ι] : C.IsIndecomposable := by
  refine ⟨inferInstance, fun S ⟨i, hi⟩ hS => Finset.eq_univ_iff_forall.2 fun j => ?_⟩
  refine forall_of_A_ne_zero b (· ∈ S) hi fun k l hk hne => ?_
  by_contra hl
  exact hne (by rw [← hC k l]; exact hS k hk l hl)

/-- A datum with the Cartan matrix of a simple Lie algebra is of finite type. -/
theorem isFiniteType : C.IsFiniteType := by
  classical
  intro β hβ
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hβ
  have : H.IsCartanSubalgebra := b.isCartanSubalgebra
  obtain ⟨d', hd', hpd⟩ := b.base.exists_cartanMatrix_diagaonal_mul_posDef
  set u : ι → ℤ := fun i => d' (b.baseSupportEquiv i) with hu
  have hA : ∀ i j, b.base.cartanMatrix (b.baseSupportEquiv i) (b.baseSupportEquiv j) = b.A i j :=
    fun i j => by simp [b.cartanMatrix_base_eq]
  have hsymm : ∀ i j, u i * b.A i j = u j * b.A j i := fun i j => by
    have := congrFun (congrFun hpd.isHermitian (b.baseSupportEquiv i)) (b.baseSupportEquiv j)
    simpa [hu, hA] using this.symm
  have hCs : ∀ i j, (C.d i : ℤ) * b.A j i = C.d j * b.A i j := fun i j => by
    rw [← hC i j, ← hC j i]; exact C.symm i j
  have hconst : ∀ i, u i * C.d i = u i₀ * C.d i₀ := fun i =>
    forall_of_A_ne_zero b (fun k => u k * C.d k = u i₀ * C.d i₀) (i := i₀) rfl fun k l hk hne => by
      refine (mul_right_cancel₀ hne ?_).trans hk
      linear_combination (C.d l : ℤ) * hsymm l k + u k * hCs k l * (-1)
  set y : b.base.support → ℤ := fun k => C.d (b.baseSupportEquiv.symm k) *
    β (b.baseSupportEquiv.symm k) with hy
  have hy0 : y ≠ 0 := fun h => hi₀ (by
    have h' := congrFun h (b.baseSupportEquiv i₀)
    simpa [hy, (C.d_pos i₀).ne'] using h')
  have hpos := hpd.dotProduct_mulVec_pos hy0
  have key : star y ⬝ᵥ (diagonal d' * b.base.cartanMatrix) *ᵥ y =
      u i₀ * C.d i₀ * C.rootNorm β := by
    rw [CartanDatum.rootNorm_eq_sum]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, diagonal_mul,
      Finset.mul_sum]
    rw [← b.baseSupportEquiv.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← b.baseSupportEquiv.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hy, Equiv.symm_apply_apply, hA, hC]
    rw [← hconst i, show d' (b.baseSupportEquiv i) = u i from rfl]
    linear_combination (-(β i * β j * u i * C.d i : ℤ)) * hCs i j
  rw [key] at hpos
  exact pos_of_mul_pos_right hpos (mul_nonneg (hd' _).le (Nat.cast_nonneg _))

omit hC

omit [IsAlgClosed K] [CharZero K] [IsSimple K g] [FiniteDimensional K g] in
/-- A symmetric form induces a symmetric form on the dual of a subalgebra. -/
theorem dualForm_comm {B : LinearMap.BilinForm K g} (hB : ∀ x y, B x y = B y x)
    (l m : Module.Dual K H) : H.dualForm B l m = H.dualForm B m l := by
  by_cases hbij : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] g) (H.incl : H →ₗ[K] g))
  · obtain ⟨x, hx⟩ := hbij.2 l
    obtain ⟨y, hy⟩ := hbij.2 m
    rw [H.dualForm_eq_apply_of_forall_apply_eq hbij (fun z => LinearMap.congr_fun hx z)
      (fun z => LinearMap.congr_fun hy z), H.dualForm_eq_apply_of_forall_apply_eq hbij
      (fun z => LinearMap.congr_fun hy z) (fun z => LinearMap.congr_fun hx z), hB]
  · unfold LieSubalgebra.dualForm LinearMap.BilinForm.dualForm
    rw [dif_neg hbij]
    rfl

omit [IsAlgClosed K] in
/-- An invariant form is nonzero on the pair `f j`, `e j` if it identifies the Cartan subalgebra
with its dual; the Killing form does. -/
theorem killingForm_f_e_ne_zero (j : ι) : killingForm K g (b.f j) (b.e j) ≠ 0 := by
  have : H.IsCartanSubalgebra := b.isCartanSubalgebra
  refine b.apply_f_e_ne_zero_of_bijective (LieModule.traceForm_lieInvariant K g g) ?_ j
  have hinj : Function.Injective ((killingForm K g).compl₁₂ (H.incl : H →ₗ[K] g)
      (H.incl : H →ₗ[K] g)) := by
    rw [← LinearMap.ker_eq_bot]
    exact IsKilling.ker_restrict_eq_bot_of_isCartanSubalgebra K g H
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj⟩

/-- The Chevalley generators numbered through a bijection of the index types. -/
def reindex {κ : Type*} [Fintype κ] (e : κ ≃ ι) : LieAlgebra.Basis κ H where
  A := b.A.submatrix e e
  h := b.h ∘ e
  e := b.e ∘ e
  f := b.f ∘ e
  cartan_eq_lieSpan := by rw [e.surjective.range_comp]; exact b.cartan_eq_lieSpan
  span_ef := by rw [e.surjective.range_comp, e.surjective.range_comp]; exact b.span_ef
  linInd := b.linInd.comp e e.injective
  nondegen := by
    classical
    rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.det_submatrix_equiv_self,
      ← Matrix.nondegenerate_iff_det_ne_zero]
    exact b.nondegen
  sl2 i := b.sl2 (e i)
  lie_h_h i j := b.lie_h_h (e i) (e j)
  lie_h_e i j := b.lie_h_e (e i) (e j)
  lie_h_f i j := b.lie_h_f (e i) (e j)
  lie_e_f_ne i j hij := b.lie_e_f_ne (e i) (e j) (e.injective.ne hij)

/-- Chevalley generators of a simple Lie algebra have a Cartan datum and a defining form. -/
theorem exists_isDefiningForm_of_basis [Nonempty ι] :
    ∃ (C : CartanDatum ι) (B : LinearMap.BilinForm K g), IsDefiningForm b C B := by
  classical
  have : H.IsCartanSubalgebra := b.isCartanSubalgebra
  have : IsAddTorsionFree g := .of_isTorsionFree K g
  obtain ⟨dd, hdd, hpd⟩ := b.base.exists_cartanMatrix_diagaonal_mul_posDef
  set d' : ι → ℤ := fun i => dd (b.baseSupportEquiv i)
  have hd' : ∀ i, 0 < d' i := fun i => hdd _
  have hsymm : ∀ i j, d' i * b.A i j = d' j * b.A j i := fun i j => by
    have := congrFun (congrFun hpd.isHermitian (b.baseSupportEquiv i)) (b.baseSupportEquiv j)
    simpa [d', b.cartanMatrix_base_eq] using this.symm
  let P : ℤ := ∏ k, d' k
  let d₀ : ι → ℕ := fun i => (∏ k ∈ Finset.univ.erase i, d' k).toNat
  have hd₀ : ∀ i, (d₀ i : ℤ) * d' i = P := fun i => by
    rw [Int.toNat_of_nonneg (Finset.prod_nonneg fun k _ => (hd' k).le)]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hd₀pos : ∀ i, 0 < d₀ i := fun i =>
    Int.pos_iff_toNat_pos.1 (Finset.prod_pos fun k _ => hd' k)
  have hd₀symm : ∀ i j, (d₀ i : ℤ) * b.A j i = d₀ j * b.A i j := fun i j => by
    refine mul_right_cancel₀ (mul_ne_zero (hd' i).ne' (hd' j).ne') ?_
    linear_combination d' j * b.A j i * hd₀ i - d' i * b.A i j * hd₀ j - P * hsymm i j
  let C₀ : CartanDatum ι :=
    { cartan := fun i j => b.A j i
      d := d₀
      cartan_diag := fun i => b.A_diag_eq_two i
      cartan_nonpos := fun i j hij => by
        have := b.base.cartanMatrix_le_zero_of_ne (b.baseSupportEquiv j) (b.baseSupportEquiv i)
          (b.baseSupportEquiv.injective.ne (Ne.symm hij))
        simpa [b.cartanMatrix_base_eq] using this
      d_pos := hd₀pos
      symm := hd₀symm }
  have hF : C₀.IsFiniteType := isFiniteType b (fun _ _ => rfl)
  have hI : C₀.IsIndecomposable := isIndecomposable b (fun _ _ => rfl)
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ d₀ Finset.univ_nonempty
  have hdvd : ∀ j, d₀ i₀ ∣ d₀ j := fun j => by
    obtain ⟨r, hr, h | h⟩ := hF.exists_d_eq_mul hI i₀ j
    · exact ⟨r, h.trans (mul_comm _ _)⟩
    · have hle := hmin j (Finset.mem_univ j)
      have h1 : d₀ i₀ = r * d₀ j := h
      rcases hr with rfl | rfl | rfl <;> [exact ⟨1, by omega⟩; skip; skip] <;>
        (have := hd₀pos j; omega)
  let C : CartanDatum ι :=
    { cartan := fun i j => b.A j i
      d := fun i => d₀ i / d₀ i₀
      cartan_diag := C₀.cartan_diag
      cartan_nonpos := C₀.cartan_nonpos
      d_pos := fun i => Nat.div_pos (Nat.le_of_dvd (hd₀pos i) (hdvd i)) (hd₀pos i₀)
      symm := fun i j => by
        refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (hd₀pos i₀).ne' : (d₀ i₀ : ℤ) ≠ 0) ?_
        rw [← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
          Nat.mul_div_cancel' (hdvd i), Nat.mul_div_cancel' (hdvd j)]
        exact hd₀symm i j }
  have hc := killingForm_f_e_ne_zero b
  have hAK := b.dualForm_baseSupp_of_lieInvariant (LieModule.traceForm_lieInvariant K g g) hc
  have hcsymm : ∀ i j, (b.A i j : K) * killingForm K g (b.f i) (b.e i) =
      b.A j i * killingForm K g (b.f j) (b.e j) := fun i j => by
    have hsd : H.dualForm (killingForm K g) (b.baseSupp i) (b.baseSupp j) =
        H.dualForm (killingForm K g) (b.baseSupp j) (b.baseSupp i) :=
      dualForm_comm (LieModule.traceForm_comm K g g) _ _
    rw [hAK, hAK, div_eq_div_iff (hc j) (hc i)] at hsd
    exact hsd
  set κ := (C.d i₀ : K) * killingForm K g (b.f i₀) (b.e i₀) with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i₀).ne') (hc i₀)
  have hall : ∀ i, (C.d i : K) * killingForm K g (b.f i) (b.e i) = κ := fun i =>
    forall_of_A_ne_zero b (fun k => (C.d k : K) * killingForm K g (b.f k) (b.e k) = κ)
      (i := i₀) rfl fun k l hk hne => by
        refine (mul_right_cancel₀ (Int.cast_ne_zero.2 hne) ?_).trans hk
        have h1 : (C.d k : K) * b.A l k = C.d l * b.A k l := by exact_mod_cast C.symm k l
        linear_combination (-(killingForm K g (b.f k) (b.e k))) * h1 +
          (C.d l : K) * hcsymm l k
  have hB : ∀ i, (κ⁻¹ • killingForm K g) (b.f i) (b.e i) = (C.d i : K)⁻¹ := fun i => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, ← hall i, mul_inv, mul_assoc,
      inv_mul_cancel₀ (hc i), mul_one]
  have hinv : (κ⁻¹ • killingForm K g).lieInvariant g := fun x y z => by
    simp [LieModule.traceForm_lieInvariant K g g x y z]
  have hC : IsDefiningForm b C (κ⁻¹ • killingForm K g) := by
    refine ⟨fun _ _ => rfl, b.isRootBase,
      LinearMap.BilinForm.isSymm_smul ⟨LieModule.traceForm_comm K g g⟩ _, hinv,
      LinearMap.BilinForm.nondegenerate_smul (IsKilling.killingForm_nondegenerate K g)
        (inv_ne_zero hκ0), fun i j => ?_, ⟨i₀, Nat.div_self (hd₀pos i₀)⟩⟩
    have key : ∀ i j, H.dualForm (κ⁻¹ • killingForm K g) (b.baseSupp i) (b.baseSupp j) =
        C.d i * (C.cartan i j : K) := fun i j => by
      rw [b.dualForm_baseSupp_of_lieInvariant hinv fun j => by
        rw [hB]; exact inv_ne_zero (Nat.cast_ne_zero.2 (C.d_pos j).ne'), hB, div_inv_eq_mul]
      have h1 : (C.d i : K) * b.A j i = C.d j * b.A i j := by exact_mod_cast C.symm i j
      change _ = (C.d i : K) * (b.A j i : K)
      linear_combination -h1
    have hd0 : (C.d i : K) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
    rw [key, key, C.cartan_diag]
    refine ⟨by push_cast; ring, ?_⟩
    field_simp
    push_cast
    ring
  exact ⟨C, _, hC⟩

omit [IsAlgClosed K] in
/-- In a defining form the simple roots have `(α i, α j) = d i * a i j`. -/
theorem dualForm_baseSupp {C : CartanDatum ι} {B : LinearMap.BilinForm K g}
    (h : IsDefiningForm b C B) (i j : ι) :
    H.dualForm B (b.baseSupp i) (b.baseSupp j) = C.d i * C.cartan i j := by
  obtain ⟨h1, h2⟩ := h.2.2.2.2.2.1 i j
  rw [h2, h1]
  field_simp [Nat.cast_ne_zero.2 (C.d_pos i).ne']

/-- **A simple Lie algebra has Chevalley generators, a Cartan datum and a defining form.** -/
theorem exists_isDefiningForm : ∃ (r : ℕ) (H : LieSubalgebra K g)
    (b : LieAlgebra.Basis (Fin r) H) (C : CartanDatum (Fin r)) (B : LinearMap.BilinForm K g),
    IsDefiningForm b C B := by
  classical
  obtain ⟨H, hH, base, bb, -⟩ := IsKilling.exists_cartanSubalgebra_base_basis K g
  let b' := reindex bb (Fintype.equivFin base.support).symm
  have : Nonempty (Fin (Fintype.card base.support)) := by
    by_contra hc
    have : IsEmpty (Fin (Fintype.card base.support)) := not_nonempty_iff.1 hc
    have hle : LieSubalgebra.lieSpan K g (Set.range b'.e ∪ Set.range b'.f) ≤ ⊥ :=
      LieSubalgebra.lieSpan_le.2 (by simp [Set.range_eq_empty])
    rw [b'.span_ef] at hle
    exact IsSimple.non_abelian (R := K) (L := g) ⟨fun x y => by
      rw [(LieSubalgebra.mem_bot x).1 (hle (LieSubalgebra.mem_top x)), zero_lie]⟩
  obtain ⟨C, B, h⟩ := exists_isDefiningForm_of_basis b'
  exact ⟨_, H, b', C, B, h⟩

end Bridge.SimpleLie
