import Canon.AlgebraicGeometry.Group.Reductive.AdjointQuotient
import Canon.AlgebraicGeometry.Group.Reductive.PrincipalSL2.Sanity
import Canon.Algebra.Lie.SLTwoTriple.Principal
import Canon.AlgebraicGeometry.GIT.Quotient
import Canon.RepresentationTheory.GeometricLanglands.Satake.Classical
import Canon.NumberTheory.GaloisRepresentation.LocalSystem
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open LieSubalgebra LieAlgebra Representation CategoryTheory AlgebraicGeometry

noncomputable section

namespace AdjointQuotientSanity

attribute [local instance 100] LieRing.ofAssociativeRing

theorem finrank_lieSubalgebra_eq {L : Type*} [LieRing L] [LieAlgebra ℚ L] (L' : LieSubalgebra ℚ L) :
    Module.finrank ℚ L' = Module.finrank ℚ L'.toSubmodule := rfl

theorem iota_injective {V : Type*} [AddCommGroup V] [Module ℚ V] :
    Function.Injective (SymmetricAlgebra.ι ℚ (Module.Dual ℚ V)) := fun φ ψ h =>
  LinearMap.ext fun v => by
    simpa using congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℚ V v)) h

theorem lift_eval_comp_dual {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) (g : G) (y : V) :
    (SymmetricAlgebra.lift (Module.Dual.eval ℚ V y)).comp
        (SymmetricAlgebra.lift (SymmetricAlgebra.ι ℚ _ ∘ₗ ρ.dual g)) =
      SymmetricAlgebra.lift (Module.Dual.eval ℚ V (ρ g⁻¹ y)) := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ => ?_
  simp [Module.Dual.transpose_apply]

theorem biSup_Ioo_zero_one {M : Type*} [AddCommGroup M] [Module ℚ M] (f : ℕ → Submodule ℚ M) :
    ⨆ i ∈ Finset.Ioo 0 (0 + 1), f i = ⊥ := by
  have h0 : Finset.Ioo 0 (0 + 1) = (∅ : Finset ℕ) := by decide
  rw [h0]; simp

/-- `𝔤𝔩₂(ℚ)`. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℚ

/-- `E = E₁₂`. -/
def E : M2 := !![0, 1; 0, 0]
/-- `F = E₂₁`. -/
def F : M2 := !![0, 0; 1, 0]
/-- `H = diag(1, -1)`. -/
def H : M2 := !![1, 0; 0, -1]
/-- `D = diag(1, 0)`, regular semisimple in `𝔤𝔩₂`. -/
def D : M2 := !![1, 0; 0, 0]

/-- The adjoint action of `GL₂(ℚ)` on `𝔤𝔩₂(ℚ)`, `x ↦ g x g⁻¹`. -/
def conj : Representation ℚ (GL (Fin 2) ℚ) M2 where
  toFun g :=
    { toFun := fun x => (g : M2) * x * (↑g⁻¹ : M2)
      map_add' := fun x y => by simp only [mul_add, add_mul]
      map_smul' := fun c x => by simp }
  map_one' := LinearMap.ext fun x => by simp
  map_mul' g h := LinearMap.ext fun x => by simp [mul_assoc]

/-- `W = {±1}` acting on `𝔱 = ℚ` by sign. -/
def sign : Representation ℚ ℤˣ ℚ where
  toFun u := ((u : ℤ) : ℚ) • LinearMap.id
  map_one' := by simp; rfl
  map_mul' u v := LinearMap.ext fun x => by simp [mul_smul]; ring

/-- The trivial action on `𝔤𝔩₂(ℚ)`. -/
abbrev trivM : Representation ℚ Unit M2 := Representation.trivial ℚ Unit M2
/-- The trivial action on `𝔱 = ℚ²` (the Weyl group of a rank-2 torus). -/
abbrev triv2 : Representation ℚ Unit (Fin 2 → ℚ) := Representation.trivial ℚ Unit (Fin 2 → ℚ)

/-- The trace as a linear form on `𝔤𝔩₂`. -/
def trace2 : Module.Dual ℚ M2 := Matrix.traceLinearMap (Fin 2) ℚ ℚ
/-- The coordinate `x ↦ x₂₁` on `𝔤𝔩₂`. -/
def coord21 : Module.Dual ℚ M2 where
  toFun x := x 1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- The root `α = id` of `𝔰𝔩₂` on `𝔱 = ℚ`, and the roots `±α`. -/
def alpha : Module.Dual ℚ ℚ := LinearMap.id
/-- The roots `![α, -α]`. -/
def roots : Fin 2 → Module.Dual ℚ ℚ := ![alpha, -alpha]

/-- `diag(t, 1)` as an element of `GL₂(ℚ)`. -/
def diagUnit (t : ℚ) (ht : t ≠ 0) : GL (Fin 2) ℚ :=
  ⟨!![t, 0; 0, 1], !![t⁻¹, 0; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [ht],
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [ht]⟩

/-- The centraliser of `H` in `𝔤𝔩₂` is the diagonal Cartan subalgebra. -/
theorem centralizer_H : centralizer ℚ H = ComplementaryLemmas.diagonalSubalgebra ℚ (Fin 2) := by
  have hH : H = Matrix.diagonal ![1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  ext A
  change ⁅H, A⁆ = 0 ↔ A.IsDiag
  rw [PrincipalSL2Sanity.isDiag_fin_two_iff, hH, ← Matrix.ext_iff]
  simp only [ComplementaryLemmas.lie_diagonal_apply, Fin.forall_fin_two]
  norm_num

/-- The pinning of `𝔤𝔩₂` with Cartan subalgebra `𝔤^H` and simple root vector `E` has the principal
triple `(H, E, F)`. -/
theorem triple_gl2 : IsPrincipalSl2Triple (centralizer ℚ H) (fun _ : Unit => E) H E F := by
  rw [centralizer_H]
  exact PrincipalSL2Sanity.isPrincipalSl2Triple_comp_equiv
    PrincipalSL2Sanity.isPrincipalSl2Triple_gl2 (Equiv.ofUnique Unit (Fin 1))

/-- Evaluation of a polynomial function on `𝔤𝔩₂(ℚ)` at `x`. -/
abbrev evalM2 (x : M2) : SymmetricAlgebra ℚ (Module.Dual ℚ M2) →ₐ[ℚ] ℚ :=
  SymmetricAlgebra.lift (Module.Dual.eval ℚ M2 x)

/-- The coordinate `x ↦ x i j` on `𝔤𝔩₂`. -/
def coordM2 (i j : Fin 2) : Module.Dual ℚ M2 where
  toFun x := x i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The standard basis of `𝔤𝔩₂(ℚ)`. -/
abbrev stdBasisM2 : Module.Basis (Fin 2 × Fin 2) ℚ M2 := Matrix.stdBasis ℚ (Fin 2) (Fin 2)

/-- `det ∈ k[𝔤𝔩₂]`. -/
def detPoly : SymmetricAlgebra ℚ (Module.Dual ℚ M2) :=
  SymmetricAlgebra.ι ℚ _ (coordM2 0 0) * SymmetricAlgebra.ι ℚ _ (coordM2 1 1) -
    SymmetricAlgebra.ι ℚ _ (coordM2 0 1) * SymmetricAlgebra.ι ℚ _ (coordM2 1 0)

/-- For `x₁₀ ≠ 0`, the `g ∈ GL₂(ℚ)` with columns `x e₁, e₁`, so that `g E g⁻¹ = x` when `x² = 0`. -/
def nilConj (x : M2) (hx : x 1 0 ≠ 0) : GL (Fin 2) ℚ :=
  ⟨!![x 0 0, 1; x 1 0, 0], !![0, (x 1 0)⁻¹; 1, -x 0 0 / x 1 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hx] <;> ring,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hx] <;> ring⟩

theorem mvEval_equivMvPolynomial (v : Fin 2 × Fin 2 → ℚ)
    (f : SymmetricAlgebra ℚ (Module.Dual ℚ M2)) :
    MvPolynomial.eval v (SymmetricAlgebra.equivMvPolynomial stdBasisM2.dualBasis f) =
      evalM2 (stdBasisM2.equivFun.symm v) f := by
  have h : (MvPolynomial.aeval v).comp
      (SymmetricAlgebra.equivMvPolynomial stdBasisM2.dualBasis).toAlgHom =
        evalM2 (stdBasisM2.equivFun.symm v) := by
    apply SymmetricAlgebra.algHom_ext
    refine stdBasisM2.dualBasis.ext fun i => ?_
    show MvPolynomial.aeval v (SymmetricAlgebra.equivMvPolynomial stdBasisM2.dualBasis
        (SymmetricAlgebra.ι ℚ _ (stdBasisM2.dualBasis i))) =
      evalM2 (stdBasisM2.equivFun.symm v) (SymmetricAlgebra.ι ℚ _ (stdBasisM2.dualBasis i))
    rw [SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.aeval_X,
      SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply, Module.Basis.dualBasis_apply]
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun h f

/-- Over the infinite field `ℚ`, polynomial functions on `𝔤𝔩₂` agreeing at every point are equal. -/
theorem symM2_eq_of_eval (f g : SymmetricAlgebra ℚ (Module.Dual ℚ M2))
    (h : ∀ x, evalM2 x f = evalM2 x g) : f = g := by
  have h0 : SymmetricAlgebra.equivMvPolynomial stdBasisM2.dualBasis (f - g) = 0 :=
    MvPolynomial.funext fun v => by rw [mvEval_equivMvPolynomial, map_sub, h, sub_self, map_zero]
  exact sub_eq_zero.mp
    ((SymmetricAlgebra.equivMvPolynomial stdBasisM2.dualBasis).injective
      (h0.trans (map_zero _).symm))

theorem evalM2_detPoly (x : M2) : evalM2 x detPoly = Matrix.det x := by
  simp [detPoly, Matrix.det_fin_two]
  rfl

theorem lift_sign_dual_iota (u : ℤˣ) (φ : Module.Dual ℚ ℚ) :
    SymmetricAlgebra.lift (SymmetricAlgebra.ι ℚ _ ∘ₗ sign.dual u) (SymmetricAlgebra.ι ℚ _ φ) =
      ((u : ℤ) : ℚ) • SymmetricAlgebra.ι ℚ _ φ := by
  rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, ← map_smul]
  congr 1
  refine LinearMap.ext fun x => ?_
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sign, Module.Dual.transpose_apply]

theorem range_iota_rat : LinearMap.range (SymmetricAlgebra.ι ℚ (Module.Dual ℚ ℚ)) =
    Submodule.span ℚ {SymmetricAlgebra.ι ℚ _ alpha} := by
  ext f
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨φ 1, ?_⟩
    rw [← map_smul]
    congr 1
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.smul_apply, alpha, LinearMap.id_apply, smul_eq_mul]
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  · rintro ⟨c, rfl⟩
    exact ⟨c • alpha, map_smul _ _ _⟩

/-- The centralizer of `0` is all of `𝔤`. Fails for a centralizer taken in a smaller
ambient (a Cartan, the derived algebra) or with a nonzero basepoint.
Catalogue: nt-def-centralizer-in-a-lie-algebra. -/
theorem centralizer_zero_eq_top {L : Type*} [LieRing L] [LieAlgebra ℚ L] :
    centralizer ℚ (0 : L) = ⊤ :=
  eq_top_iff.mpr fun y _ => zero_lie y

/-- Elements commuting with `E` lie in `span {1, E}`. Fails for the Engel subalgebra of `E`
(the generalized kernel of `ad E`, all of `𝔤𝔩₂`).
Catalogue: nt-def-centralizer-in-a-lie-algebra. -/
theorem centralizer_E_le : (centralizer ℚ E).toSubmodule ≤ Submodule.span ℚ {1, E} := by
  intro y hy
  have hy' : E * y - y * E = 0 := hy
  have h00 := congrArg (· 0 0) hy'
  have h01 := congrArg (· 0 1) hy'
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h00 h01
  simp [E] at h00 h01
  have hy : y = y 0 0 • (1 : M2) + y 0 1 • E := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, h00]
    linarith
  rw [hy]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Elements commuting with `D = diag(1, 0)` lie in `span {1, D}` (the diagonal matrices).
Fails for a centralizer that is not the kernel of `ad D`.
Catalogue: nt-def-centralizer-in-a-lie-algebra. -/
theorem centralizer_D_le : (centralizer ℚ D).toSubmodule ≤ Submodule.span ℚ {1, D} := by
  intro y hy
  have hy' : D * y - y * D = 0 := hy
  have h01 := congrArg (· 0 1) hy'
  have h10 := congrArg (· 1 0) hy'
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h01 h10
  simp [D] at h01 h10
  have hy : y = y 1 1 • (1 : M2) + (y 0 0 - y 1 1) • D := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, h01, h10]
  rw [hy]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- A centralizer inside `span {1, x}` has dimension at most `2`.
Catalogue: nt-def-centralizer-in-a-lie-algebra. -/
theorem finrank_le_two {x : M2} (h : (centralizer ℚ x).toSubmodule ≤ Submodule.span ℚ {1, x}) :
    Module.finrank ℚ (centralizer ℚ x) ≤ 2 := by
  rw [finrank_lieSubalgebra_eq]
  refine (Submodule.finrank_mono h).trans ?_
  have := finrank_span_finset_le_card (R := ℚ) ({1, x} : Finset M2)
  simp only [Finset.coe_insert, Finset.coe_singleton] at this
  exact this.trans (Finset.card_le_two)

/-- Every centralizer in `𝔤𝔩₂` has dimension at least `2` (the rank). Fails for a
centralizer missing the centre or `x` itself.
Catalogue: nt-def-centralizer-in-a-lie-algebra. -/
theorem two_le_finrank_centralizer (y : M2) : 2 ≤ Module.finrank ℚ (centralizer ℚ y) := by
  obtain ⟨z, hz, hind⟩ : ∃ z : M2, ⁅y, z⁆ = 0 ∧ LinearIndependent ℚ ![(1 : M2), z] := by
    by_cases h : ∃ c : ℚ, y = c • 1
    · obtain ⟨c, rfl⟩ := h
      refine ⟨E, by rw [Ring.lie_def]; simp, LinearIndependent.pair_iff.mpr fun s t hst => ?_⟩
      have h00 := congrArg (· 0 0) hst
      have h01 := congrArg (· 0 1) hst
      simp [E] at h00 h01
      exact ⟨h00, h01⟩
    · refine ⟨y, lie_self y, LinearIndependent.pair_iff.mpr fun s t hst => ?_⟩
      by_cases ht : t = 0
      · subst ht
        simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at hst
        exact ⟨hst, rfl⟩
      · refine absurd ⟨-s / t, ?_⟩ h
        have hty : t • y = (-s) • (1 : M2) := by
          rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hst
        calc y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = (-s / t) • (1 : M2) := by rw [hty, smul_smul, div_eq_inv_mul]
  have h1 : (1 : M2) ∈ (centralizer ℚ y).toSubmodule := by
    show ⁅y, (1 : M2)⁆ = 0; rw [Ring.lie_def]; simp
  have hsub : LinearIndependent ℚ
      ![(⟨1, h1⟩ : (centralizer ℚ y).toSubmodule), ⟨z, hz⟩] := by
    rw [LinearIndependent.pair_iff] at hind ⊢
    intro s t hst
    exact hind s t (by simpa using congrArg Subtype.val hst)
  rw [finrank_lieSubalgebra_eq]
  simpa using hsub.fintype_card_le_finrank

/-- The centralizer of the regular nilpotent `E` is `2`-dimensional. Fails for the
Engel subalgebra of `E`, which is all of `𝔤𝔩₂` (dimension `4`).
Catalogue: nt-def-centralizer-in-a-lie-algebra. -/
theorem finrank_centralizer_E : Module.finrank ℚ (centralizer ℚ E) = 2 :=
  le_antisymm (finrank_le_two centralizer_E_le) (two_le_finrank_centralizer E)

/-- Agreement with the library's `LieAlgebra.centralizer` (Canon.Algebra.Lie.SLTwoTriple.Principal):
`𝔤^x` is the centralizer of the set `{x}`. Fails for the Engel subalgebra.
Catalogue: nt-def-centralizer-in-a-lie-algebra. -/
theorem centralizer_eq_lieAlgebra_centralizer (R : Type*) {L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (x : L) :
    LieSubalgebra.centralizer R x = LieAlgebra.centralizer R {x} := by
  ext y; simp [LieSubalgebra.centralizer, LieAlgebra.centralizer]

/-- Characterisation on `𝔤𝔩₂`: `x` is regular iff `dim 𝔤^x = 2 = rank`. Fails for Engel
regularity (`LieAlgebra.IsRegular`), under which `E` is not regular.
Catalogue: nt-def-regular-element-of-a-lie-algebra. -/
theorem isCentralizerRegular_iff (x : M2) :
    IsCentralizerRegular ℚ x ↔ Module.finrank ℚ (centralizer ℚ x) = 2 :=
  ⟨fun h => le_antisymm ((h E).trans finrank_centralizer_E.le) (two_le_finrank_centralizer x),
    fun h y => by rw [h]; exact two_le_finrank_centralizer y⟩

/-- The regular nilpotent `E` is regular. Fails for Engel regularity, under which
it is not.
Catalogue: nt-def-regular-element-of-a-lie-algebra. -/
theorem isCentralizerRegular_E : IsCentralizerRegular ℚ E :=
  (isCentralizerRegular_iff E).mpr finrank_centralizer_E

/-- The regular semisimple `D = diag(1, 0)` is regular (its centralizer is the
Cartan of dimension `r = 2`). Fails if the inequality is reversed (greatest centralizer).
Catalogue: nt-def-regular-element-of-a-lie-algebra. -/
theorem isCentralizerRegular_D : IsCentralizerRegular ℚ D :=
  (isCentralizerRegular_iff D).mpr
    (le_antisymm (finrank_le_two centralizer_D_le) (two_le_finrank_centralizer D))

/-- Non-instance: `0` is not regular (`dim 𝔤^0 = 4`). Fails if the inequality is
reversed or the condition is vacuous.
Catalogue: nt-def-regular-element-of-a-lie-algebra. -/
theorem not_isCentralizerRegular_zero : ¬ IsCentralizerRegular ℚ (0 : M2) := by
  rw [isCentralizerRegular_iff, finrank_lieSubalgebra_eq]
  have : (centralizer ℚ (0 : M2)).toSubmodule = ⊤ := eq_top_iff.mpr fun y _ => zero_lie y
  rw [this, finrank_top, Module.finrank_matrix]
  simp

/-- The trace is a `GL₂`-invariant linear form.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem iota_trace_mem : SymmetricAlgebra.ι ℚ _ trace2 ∈ invariantPolynomials conj := by
  intro g
  rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  congr 1
  refine LinearMap.ext fun x => ?_
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
  show Matrix.trace ((↑(g⁻¹) : M2) * x * (↑((g⁻¹)⁻¹ : GL (Fin 2) ℚ) : M2)) = Matrix.trace x
  rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

/-- Non-instance: the root `α` is not `W`-invariant for `W = {±1}` on `ℚ`. Fails when the
invariance condition is dropped or checked only at `1`.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem iota_alpha_not_mem : SymmetricAlgebra.ι ℚ _ alpha ∉ invariantPolynomials sign := by
  intro h
  have h1 := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℚ ℚ 1)) (h (-1))
  simp [sign, alpha, Module.Dual.transpose_apply] at h1
  norm_num at h1

/-- Degenerate case: for the trivial action every polynomial is invariant (`c = V`).
Fails if `ρ.dual` is replaced by a non-identity for the identity action.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem invariantPolynomials_trivial {V : Type*} [AddCommGroup V] [Module ℚ V] :
    invariantPolynomials (Representation.trivial ℚ Unit V) = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  intro g
  have : SymmetricAlgebra.ι ℚ (Module.Dual ℚ V) ∘ₗ (Representation.trivial ℚ Unit V).dual g =
      SymmetricAlgebra.ι ℚ _ := LinearMap.ext fun φ => congrArg _ (LinearMap.ext fun v => rfl)
  rw [this, SymmetricAlgebra.lift_ι]
  rfl

/-- Agreement with the library's `AlgebraicGeometry.symInvariants`
(Canon.AlgebraicGeometry.GIT.Quotient, rt-def-adjoint-quotient): `k[V]^G = Sym(V^∨)^G` for the
contragredient `ρ.dual`. Fails when the invariance condition is dropped.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem invariantPolynomials_eq_symInvariants {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℚ V] (ρ : Representation ℚ G V) :
    invariantPolynomials ρ = AlgebraicGeometry.symInvariants ρ.dual := by
  ext f; rw [AlgebraicGeometry.symInvariants, Algebra.mem_iInf]; exact Iff.rfl

/-- Agreement with the library's `Representation.polynomialFunctionInvariants`
(Canon.RepresentationTheory.GeometricLanglands.Satake.Classical): the same subalgebra of
`Sym(V^∨)`, `g` acting on linear forms by `ℓ ↦ ℓ ∘ ρ(g⁻¹)`. Fails when the invariance condition
is dropped.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem invariantPolynomials_eq_polynomialFunctionInvariants {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℚ V] (ρ : Representation ℚ G V) :
    invariantPolynomials ρ = ρ.polynomialFunctionInvariants := by
  ext f; rw [Representation.polynomialFunctionInvariants, Algebra.mem_iInf]; exact Iff.rfl

/-- Agreement with the library's `AlgebraicGeometry.chevalleyMap`
(Canon.AlgebraicGeometry.GIT.Quotient): `χ` is `ϖ` for `ρ.dual`, after identifying the two
invariant rings. Fails for `Spec` of the constant-term map.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem chevalleyMap_dual_eq {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) :
    AlgebraicGeometry.chevalleyMap ρ.dual = chevalleyMorphism ρ ≫ Spec.map (CommRingCat.ofHom
      (Subalgebra.equivOfEq _ _ (invariantPolynomials_eq_symInvariants ρ).symm).toRingHom) := by
  rw [AlgebraicGeometry.chevalleyMap, chevalleyMorphism, ← Spec.map_comp]
  rfl

/-- The determinant is a `GL₂`-invariant polynomial function on `𝔤𝔩₂`. Fails when `k[V]^G` is
not the invariants of the contragredient action.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem detPoly_mem : detPoly ∈ invariantPolynomials conj := by
  intro g
  refine symM2_eq_of_eval _ _ fun x => ?_
  rw [← AlgHom.comp_apply, lift_eval_comp_dual, evalM2_detPoly, evalM2_detPoly]
  show Matrix.det ((↑g⁻¹ : M2) * x * (↑(g⁻¹)⁻¹ : M2)) = Matrix.det x
  rw [inv_inv, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul,
    Units.mul_inv, Matrix.det_one, one_mul]

/-- Degenerate case: `A_G = 𝔱/W` for a rank-2 torus (`W = 1`) has all of `k[𝔱]`.
Catalogue: nt-con-the-affine-space-a-g-t-w. -/
theorem invariantPolynomials_triv2 : invariantPolynomials triv2 = ⊤ := invariantPolynomials_trivial

/-- Degenerate case: the trivial action on `𝔤𝔩₂` has all of `k[𝔤𝔩₂]`.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem invariantPolynomials_trivM : invariantPolynomials trivM = ⊤ := invariantPolynomials_trivial

/-- Invariant polynomials are constant on orbits: `χ(g x) = χ(x)`. Fails if `χ`
evaluates at a moved point or `k[V]^G` is not the invariants.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem chevalleyPoint_apply_smul {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) (g : G) (x : V) : chevalleyPoint ρ (ρ g x) = chevalleyPoint ρ x := by
  ext ⟨f, hf⟩
  have h := DFunLike.congr_fun (lift_eval_comp_dual ρ g (ρ g x)) f
  rw [AlgHom.comp_apply, hf g] at h
  have hx : ρ g⁻¹ (ρ g x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [hx] at h
  exact h

/-- Agreement: `χ` is `Spec` of the inclusion `k[V]^G → k[V]`. Fails for `Spec` of
any other ring map (the constant-term map collapsing `V` to `χ(0)`).
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem chevalleyMorphism_eq_spec_map :
    chevalleyMorphism conj = Spec.map (CommRingCat.ofHom
      (algebraMap (invariantPolynomials conj) (SymmetricAlgebra ℚ (Module.Dual ℚ M2)))) := rfl

/-- Degenerate case: for `W = 1` on a torus `𝔱 = ℚ²`, `π : 𝔱 → 𝔱/W = A_G` is an
isomorphism. Fails for a `χ` that collapses `V` to a point.
Catalogue: nt-con-the-affine-space-a-g-t-w. -/
theorem chevalleyMorphism_trivial_isIso : IsIso (chevalleyMorphism triv2) := by
  have hb : Function.Bijective (invariantPolynomials triv2).val :=
    ⟨fun a b h => Subtype.ext h,
      fun f => ⟨⟨f, by simp [invariantPolynomials_triv2]⟩, rfl⟩⟩
  have : IsIso (CommRingCat.ofHom (invariantPolynomials triv2).val.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  unfold chevalleyMorphism
  infer_instance

/-- `χ(x)` at the invariant `tr` is `tr x` (for `GL_n`, `χ` records the characteristic
polynomial). Fails for evaluation at `-x` or at `0`.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem chevalleyPoint_trace (x : M2) :
    chevalleyPoint conj x ⟨_, iota_trace_mem⟩ = Matrix.trace x := by
  show SymmetricAlgebra.lift (Module.Dual.eval ℚ M2 x) (SymmetricAlgebra.ι ℚ _ trace2) = _
  rw [SymmetricAlgebra.lift_ι_apply]
  rfl

/-- `χ(!![1, 2; 3, 4])` takes the value `5` at `tr` (the coefficient of the
characteristic polynomial). Fails for evaluation at `-x` (value `-5`).
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem chevalleyPoint_trace_value :
    chevalleyPoint conj !![1, 2; 3, 4] ⟨_, iota_trace_mem⟩ = 5 := by
  rw [chevalleyPoint_trace, Matrix.trace_fin_two_of]; norm_num

/-- Agreement: `χ(x)` is evaluation at `x` (`SymmetricAlgebra.lift` of `Dual.eval x`).
Fails for evaluation at any other point.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem chevalleyPoint_eq_lift (x : M2) (f : invariantPolynomials conj) :
    chevalleyPoint conj x f = SymmetricAlgebra.lift (Module.Dual.eval ℚ M2 x) f := rfl

/-- The discriminant `∏ α = -α²` of type `A₁` is `W`-invariant.
Catalogue: nt-con-weyl-quotient-map-and-regular-semisimple-locus. -/
theorem prod_roots_mem : (∏ i, SymmetricAlgebra.ι ℚ _ (roots i)) ∈ invariantPolynomials sign := by
  intro u
  have hneg : ∀ φ : Module.Dual ℚ ℚ, Module.Dual.transpose (R := ℚ) (sign (-1)) φ = -φ :=
    fun φ => LinearMap.ext fun x => by simp [sign, Module.Dual.transpose_apply]
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [Module.Dual.transpose_apply]; rfl
  · simp [Fin.prod_univ_two, roots, hneg]

/-- Non-instance: the origin `π(0)` of `c = 𝔱/W` (type `A₁`) is not regular semisimple. Fails if
`c^rs` is the image of the root hyperplanes instead of their complement, or all of `c`.
Catalogue: nt-con-weyl-quotient-map-and-regular-semisimple-locus. -/
theorem origin_not_mem_regularSemisimpleLocus :
    (⟨RingHom.ker (chevalleyPoint sign 0), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (invariantPolynomials sign)) ∉
      weylQuotientRegularSemisimpleLocus sign roots := by
  rintro ⟨q, hq, hqp⟩
  have hmem : (⟨_, prod_roots_mem⟩ : invariantPolynomials sign) ∈
      (PrimeSpectrum.comap (invariantPolynomials sign).val.toRingHom q).asIdeal := by
    rw [hqp]
    show chevalleyPoint sign 0 ⟨_, prod_roots_mem⟩ = 0
    simp [chevalleyPoint, roots]
  exact hq hmem

/-- Agreement with `PrimeSpectrum.comap`: `π(1)`, the image of the regular
point `1 ∈ 𝔱`, is regular semisimple. Fails for the image of the root hyperplanes.
Catalogue: nt-con-weyl-quotient-map-and-regular-semisimple-locus. -/
theorem comap_one_mem_regularSemisimpleLocus :
    PrimeSpectrum.comap (invariantPolynomials sign).val.toRingHom
      ⟨RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval ℚ ℚ 1)), RingHom.ker_isPrime _⟩ ∈
      weylQuotientRegularSemisimpleLocus sign roots := by
  refine ⟨_, ?_, rfl⟩
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  show SymmetricAlgebra.lift (Module.Dual.eval ℚ ℚ 1) _ ≠ 0
  simp [Fin.prod_univ_two, roots, alpha]

/-- Degenerate case: for a torus (`W = 1` on `𝔱 = ℚ²`, no roots) `c^rs = c`. Fails if `c^rs` is
the image of the root hyperplanes, which is empty here.
Catalogue: nt-con-weyl-quotient-map-and-regular-semisimple-locus. -/
theorem weylQuotientRegularSemisimpleLocus_triv2_elim0 :
    weylQuotientRegularSemisimpleLocus triv2 (Fin.elim0 : Fin 0 → Module.Dual ℚ (Fin 2 → ℚ)) =
      Set.univ := by
  have hb : Function.Bijective (invariantPolynomials triv2).val :=
    ⟨fun a b h => Subtype.ext h, fun f => ⟨⟨f, by simp [invariantPolynomials_triv2]⟩, rfl⟩⟩
  let e := RingEquiv.ofBijective (invariantPolynomials triv2).val.toRingHom hb
  refine Set.eq_univ_of_forall fun p => ⟨PrimeSpectrum.comap (e.symm : _ →+* _) p, ?_, ?_⟩
  · simp [PrimeSpectrum.basicOpen_one]
  · ext x
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    rw [show (e.symm : _ →+* _) ((invariantPolynomials triv2).val.toRingHom x) = x from
      e.symm_apply_apply x]

/-- The nilpotent `E` lies in the nilpotent cone of `𝔤𝔩₂`. Fails if the cone asks
every invariant (constants included) to vanish, or `k[V]^G` is not the invariants.
Catalogue: nt-con-nilpotent-cone. -/
theorem E_mem_nilpotentCone : E ∈ nilpotentCone conj := by
  show chevalleyPoint conj E = chevalleyPoint conj 0
  ext ⟨f, hf⟩
  let ψ := SymmetricAlgebra.lift ((Module.Dual.eval ℚ M2 E).smulRight (Polynomial.X : Polynomial ℚ))
  have heval : ∀ t : ℚ, (Polynomial.aeval t).comp ψ =
      SymmetricAlgebra.lift (Module.Dual.eval ℚ M2 (t • E)) := fun t => by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun φ => ?_
    simp [ψ, mul_comm]
  have hscale : ∀ t : ℚ, t ≠ 0 → SymmetricAlgebra.lift (Module.Dual.eval ℚ M2 (t • E)) f =
      SymmetricAlgebra.lift (Module.Dual.eval ℚ M2 E) f := fun t ht => by
    have h := chevalleyPoint_apply_smul conj (diagUnit t ht) E
    have h2 : conj (diagUnit t ht) E = t • E := by
      show (!![t, 0; 0, 1] : M2) * E * !![t⁻¹, 0; 0, 1] = t • E
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply]
    rw [h2] at h
    exact DFunLike.congr_fun h ⟨f, hf⟩
  have hpoly : ψ f = Polynomial.C (SymmetricAlgebra.lift (Module.Dual.eval ℚ M2 E) f) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℚ)).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    show Polynomial.eval t (ψ f) = Polynomial.eval t (Polynomial.C _)
    rw [Polynomial.eval_C, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, heval, hscale t ht]
  have h0 := DFunLike.congr_fun (heval 0) f
  rw [AlgHom.comp_apply, hpoly, Polynomial.aeval_C, zero_smul] at h0
  exact h0

/-- Non-instance: the central `1` is not nilpotent (though `ad 1 = 0` is nilpotent).
Fails for the `ad`-nilpotent cone, or an empty condition.
Catalogue: nt-con-nilpotent-cone. -/
theorem one_not_mem_nilpotentCone : (1 : M2) ∉ nilpotentCone conj := by
  intro h
  have := DFunLike.congr_fun h ⟨_, iota_trace_mem⟩
  rw [chevalleyPoint_trace, chevalleyPoint_trace, Matrix.trace_one, Matrix.trace_zero] at this
  simp at this

/-- Degenerate case: for the trivial action the nilpotent cone is `{0}` (every linear form is
invariant). Fails if the cone asks every invariant (constants included) to vanish (then the cone is empty).
Catalogue: nt-con-nilpotent-cone. -/
theorem nilpotentCone_trivM : nilpotentCone trivM = {0} := by
  ext x
  refine ⟨fun hx => ?_, fun hx => by rw [Set.mem_singleton_iff.mp hx]; rfl⟩
  refine (Module.forall_dual_apply_eq_zero_iff ℚ x).mp fun φ => ?_
  have h := DFunLike.congr_fun hx ⟨SymmetricAlgebra.ι ℚ _ φ, by simp [invariantPolynomials_trivM]⟩
  simpa [chevalleyPoint] using h

/-- Example: on `𝔤𝔩₂(ℚ)` under conjugation the nilpotent cone is `{x | x² = 0}` (its
trace-zero part is the quadric cone `a² + bc = 0` of `𝔰𝔩₂`). Fails for the `ad`-nilpotent cone
(which contains `1`), or if the cone asks every invariant to vanish.
Catalogue: nt-con-nilpotent-cone. -/
theorem nilpotentCone_conj : nilpotentCone conj = {x : M2 | x * x = 0} := by
  ext x
  constructor
  · intro hx
    have ht := DFunLike.congr_fun hx ⟨_, iota_trace_mem⟩
    rw [chevalleyPoint_trace, chevalleyPoint_trace, Matrix.trace_zero, Matrix.trace_fin_two] at ht
    have hd := DFunLike.congr_fun hx ⟨_, detPoly_mem⟩
    change evalM2 x detPoly = evalM2 0 detPoly at hd
    rw [evalM2_detPoly, evalM2_detPoly] at hd
    simp only [Matrix.det_fin_two, Matrix.zero_apply, mul_zero, sub_zero] at hd
    show x * x = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination x 0 0 * ht - hd
    · linear_combination x 0 1 * ht
    · linear_combination x 1 0 * ht
    · linear_combination x 1 1 * ht - hd
  · intro hx
    have hx' : x * x = 0 := hx
    have h00 := congrArg (· 0 0) hx'
    have h10 := congrArg (· 1 0) hx'
    have h11 := congrArg (· 1 1) hx'
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h00 h10 h11
    show chevalleyPoint conj x = chevalleyPoint conj 0
    by_cases hc : x 1 0 = 0
    · have ha : x 0 0 = 0 :=
        pow_eq_zero_iff two_ne_zero |>.mp (by rw [hc] at h00; linear_combination h00)
      have hd : x 1 1 = 0 :=
        pow_eq_zero_iff two_ne_zero |>.mp (by rw [hc] at h11; linear_combination h11)
      by_cases hb : x 0 1 = 0
      · have : x = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
        rw [this]
      · have hg : conj (diagUnit (x 0 1) hb) E = x := by
          show (!![x 0 1, 0; 0, 1] : M2) * E * !![(x 0 1)⁻¹, 0; 0, 1] = x
          ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, ha, hc, hd]
        rw [← hg, chevalleyPoint_apply_smul]
        exact E_mem_nilpotentCone
    · have hd : x 1 1 = -x 0 0 := mul_left_cancel₀ hc (by linear_combination h10)
      have hg : conj (nilConj x hc) E = x := by
        show (!![x 0 0, 1; x 1 0, 0] : M2) * E * !![0, (x 1 0)⁻¹; 1, -x 0 0 / x 1 0] = x
        ext i j
        fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply]
        · field_simp; linear_combination -h00
        · field_simp; linear_combination -hd
      rw [← hg, chevalleyPoint_apply_smul]
      exact E_mem_nilpotentCone

/-- Agreement with `Module.finrank`: for a torus `𝔱 = ℚ²` (`W = 1`), the exponent `0`
has multiplicity `dim 𝔱`. Fails for a count in degree `m` instead of `m + 1`.
Catalogue: nt-def-exponents-of-a-root-system. -/
theorem exponentMultiplicity_torus_zero :
    exponentMultiplicity triv2 0 = Module.finrank ℚ (Fin 2 → ℚ) := by
  rw [exponentMultiplicity, biSup_Ioo_zero_one, Submodule.comap_bot, Submodule.ker_subtype,
    (Submodule.quotEquivOfEqBot _ rfl).finrank_eq, homogeneousInvariantPolynomials,
    invariantPolynomials_triv2,
    Algebra.top_toSubmodule, top_inf_eq, zero_add, pow_one,
    LinearMap.finrank_range_of_inj iota_injective, Subspace.dual_finrank_eq]

/-- A rank-2 torus has the exponent `0` twice (degrees `1, 1`).
Fails for a count in degree `m`.
Catalogue: nt-def-exponents-of-a-root-system. -/
theorem exponentMultiplicity_torus_zero_eq_two : exponentMultiplicity triv2 0 = 2 := by
  rw [exponentMultiplicity_torus_zero]; simp

/-- For a torus there is no exponent `1`: every invariant of degree `2` is
decomposable. Fails when `I₊²` is not divided out (all invariants of degree `m + 1`).
Catalogue: nt-def-exponents-of-a-root-system. -/
theorem exponentMultiplicity_torus_one : exponentMultiplicity triv2 1 = 0 := by
  simp only [exponentMultiplicity]
  rw [Submodule.comap_subtype_eq_top.mpr ?_]
  · exact Module.finrank_zero_of_subsingleton
  · refine le_iSup₂_of_le 1 (by decide) ?_
    simp only [homogeneousInvariantPolynomials]
    rw [invariantPolynomials_triv2, Algebra.top_toSubmodule]
    simp [pow_two]

/-- The grading in degree `1` for type `A₁` (`W = {±1}` on `𝔱 = ℚ`): no linear form is
invariant. Fails if the grading forgets the invariance condition (all of `𝔱^∨`).
Catalogue: nt-def-exponents-of-a-root-system. -/
theorem homogeneousInvariantPolynomials_sign_one : homogeneousInvariantPolynomials sign 1 = ⊥ := by
  refine eq_bot_iff.mpr fun f hf => ?_
  obtain ⟨hinv, hr⟩ := Submodule.mem_inf.mp hf
  rw [pow_one] at hr
  obtain ⟨φ, rfl⟩ := hr
  have h := (Subalgebra.mem_toSubmodule _).mp hinv (-1)
  rw [lift_sign_dual_iota, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
    ← map_neg] at h
  have h1 := congrArg (· 1) (iota_injective h)
  simp only [LinearMap.neg_apply] at h1
  have hφ : φ = 0 := LinearMap.ext_ring (by simp only [LinearMap.zero_apply]; linarith)
  rw [hφ, map_zero]
  exact zero_mem _

/-- The grading in degree `2` for type `A₁` is the line spanned by the basic invariant
`α²` (the `𝔾_m`-weight `2` on `c = 𝔱/W`). Fails if the grading forgets the invariance condition
or takes the wrong power of `𝔱^∨`.
Catalogue: nt-def-exponents-of-a-root-system. -/
theorem homogeneousInvariantPolynomials_sign_two : homogeneousInvariantPolynomials sign 2 =
    Submodule.span ℚ {SymmetricAlgebra.ι ℚ _ alpha * SymmetricAlgebra.ι ℚ _ alpha} := by
  rw [homogeneousInvariantPolynomials, range_iota_rat, pow_two, Submodule.span_mul_span,
    Set.singleton_mul_singleton]
  refine inf_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule]
  intro u
  rw [map_mul, lift_sign_dual_iota, smul_mul_smul_comm, ← Int.cast_mul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]

/-- Type `A₁` (`W = {±1}` on `𝔱 = ℚ`, `k[𝔱]^W = ℚ[α²]`) has the exponent `1` once
(degree `2`). Fails for a count in degree `m` or without the invariance condition.
Catalogue: nt-def-exponents-of-a-root-system. -/
theorem exponentMultiplicity_sign_one : exponentMultiplicity sign 1 = 1 := by
  have hsup : (⨆ i ∈ Finset.Ioo 0 (1 + 1),
      homogeneousInvariantPolynomials sign i *
        homogeneousInvariantPolynomials sign (1 + 1 - i)) = ⊥ := by
    have h : Finset.Ioo 0 (1 + 1) = {1} := by decide
    rw [h]
    simp [homogeneousInvariantPolynomials_sign_one]
  rw [exponentMultiplicity, hsup, Submodule.comap_bot, Submodule.ker_subtype,
    (Submodule.quotEquivOfEqBot _ rfl).finrank_eq, homogeneousInvariantPolynomials_sign_two,
    finrank_span_singleton]
  intro h
  have h1 := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℚ ℚ 1)) h
  simp [alpha] at h1

/-- Type `A₁` has no exponent `0` (no invariant linear form). Fails if the grading forgets the
invariance condition (then `0` has multiplicity `1`).
Catalogue: nt-def-exponents-of-a-root-system. -/
theorem exponentMultiplicity_sign_zero : exponentMultiplicity sign 0 = 0 := by
  rw [exponentMultiplicity]
  rw [show (0 : ℕ) + 1 = 1 from rfl, homogeneousInvariantPolynomials_sign_one]
  exact Nat.le_zero.mp ((Submodule.finrank_quotient_le _).trans_eq (finrank_bot ℚ _))

/-- Agreement with `Representation.homogeneousInvariants`
(Canon.NumberTheory.GaloisRepresentation.LocalSystem): the same degree-`d` invariants, over any
field. Fails when the invariance condition is dropped.
Catalogue: nt-def-exponents-of-a-root-system. -/
theorem homogeneousInvariantPolynomials_eq_homogeneousInvariants {K G V : Type*} [Field K]
    [Group G] [AddCommGroup V] [Module K V] (ρ : Representation K G V) (d : ℕ) :
    homogeneousInvariantPolynomials ρ d = ρ.homogeneousInvariants d := by
  ext f
  simp only [homogeneousInvariantPolynomials, Representation.homogeneousInvariants,
    Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_eqLocus, Subalgebra.mem_toSubmodule]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

/-- Agreement with `Representation.indecomposableInvariants`
(Canon.NumberTheory.GaloisRepresentation.LocalSystem): the multiplicity of the exponent `m` is the
dimension of the degree-`(m + 1)` indecomposable invariants. Fails for a count in degree `m`
or without the quotient by `I₊²`.
Catalogue: nt-def-exponents-of-a-root-system. -/
theorem exponentMultiplicity_eq_finrank_indecomposableInvariants {K G V : Type*} [Field K]
    [Group G] [AddCommGroup V] [Module K V] (ρ : Representation K G V) (m : ℕ) :
    exponentMultiplicity ρ m = Module.finrank K (ρ.indecomposableInvariants (m + 1)) := by
  have hH : homogeneousInvariantPolynomials ρ = ρ.homogeneousInvariants :=
    funext (homogeneousInvariantPolynomials_eq_homogeneousInvariants ρ)
  have hS : (⨆ i ∈ Finset.Ioo 0 (m + 1), ρ.homogeneousInvariants i *
      ρ.homogeneousInvariants (m + 1 - i)) = ⨆ (a : ℕ) (_ : 0 < a) (_ : a < m + 1),
      ρ.homogeneousInvariants a * ρ.homogeneousInvariants (m + 1 - a) := by
    refine iSup_congr fun a => ?_
    rw [Finset.mem_Ioo, iSup_and]
  rw [exponentMultiplicity, hH, hS]

/-- Non-instance: with the trivial action (`k[c] = k[𝔤]`) no section of `χ`
lands in the proper slice `F + 𝔤^E`. Fails when the slice condition or the section law is dropped.
Catalogue: nt-con-kostant-section. -/
theorem isEmpty_kostantSection_trivial_gl2 : IsEmpty (KostantSection trivM triple_gl2) := by
  refine ⟨fun κ => ?_⟩
  have hann : coord21 ∈ (centralizer ℚ E).toSubmodule.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    have hw' : E * w - w * E = 0 := hw
    have h00 := congrArg (· 0 0) hw'
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h00
    simp [E] at h00
    exact h00
  have h1 := κ.mem_slice coord21 hann
  have h2 := DFunLike.congr_fun κ.comp_val
    ⟨SymmetricAlgebra.ι ℚ _ coord21, by simp [invariantPolynomials_trivM]⟩
  simp only [AlgHom.comp_apply, Subalgebra.coe_val, AlgHom.id_apply] at h2
  rw [h2] at h1
  have h3 := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℚ M2 0))
    (congrArg Subtype.val h1)
  have hF : coord21 F = 1 := rfl
  simp [hF] at h3

@[simp] theorem coordM2_apply (i j : Fin 2) (x : M2) : coordM2 i j x = x i j := rfl

theorem trace2_eq : trace2 = coordM2 0 0 + coordM2 1 1 :=
  LinearMap.ext fun x => by simp [trace2, Matrix.trace_fin_two]

/-- A polynomial function on `𝔤𝔩₂(ℚ)` vanishing wherever `x₁₀ ≠ 0` vanishes everywhere (restrict
to the line `x + tF`). -/
theorem evalM2_eq_zero_of_ne (f : SymmetricAlgebra ℚ (Module.Dual ℚ M2))
    (h : ∀ y : M2, y 1 0 ≠ 0 → evalM2 y f = 0) (x : M2) : evalM2 x f = 0 := by
  let ψ : SymmetricAlgebra ℚ (Module.Dual ℚ M2) →ₐ[ℚ] Polynomial ℚ := SymmetricAlgebra.lift
    ((Module.Dual.eval ℚ M2 x).smulRight (1 : Polynomial ℚ) +
      (Module.Dual.eval ℚ M2 F).smulRight (Polynomial.X : Polynomial ℚ))
  have heval : ∀ t : ℚ, (Polynomial.aeval t).comp ψ = evalM2 (x + t • F) := fun t => by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun φ => ?_
    simp [ψ, mul_comm]
  have hpoly : ψ f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.finite_singleton (-x 1 0)).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    show Polynomial.eval t (ψ f) = 0
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, heval]
    refine h _ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, F, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_one]
    intro h'
    exact ht (by linarith)
  have h0 := DFunLike.congr_fun (heval 0) f
  rw [AlgHom.comp_apply, hpoly, map_zero, zero_smul, add_zero] at h0
  exact h0.symm

/-- The slice point `(tr x/2)·1 + (tr x²/4 - det x)·E + F ∈ F + 𝔤^E`, with the characteristic
polynomial of `x`. -/
def sliceGL2 (x : M2) : M2 :=
  (Matrix.trace x / 2) • (1 : M2) + (Matrix.trace x ^ 2 / 4 - Matrix.det x) • E + F

/-- `κ^*` on linear forms: `φ ↦ φ(1)·tr/2 + φ(E)·(tr²/4 - det) + φ(F)`. -/
def kostantLinGL2 : Module.Dual ℚ M2 →ₗ[ℚ] SymmetricAlgebra ℚ (Module.Dual ℚ M2) :=
  (Module.Dual.eval ℚ M2 1).smulRight ((1 / 2 : ℚ) • SymmetricAlgebra.ι ℚ _ trace2) +
    (Module.Dual.eval ℚ M2 E).smulRight
      ((1 / 4 : ℚ) • SymmetricAlgebra.ι ℚ _ trace2 ^ 2 - detPoly) +
    (Module.Dual.eval ℚ M2 F).smulRight 1

/-- `κ^* : k[𝔤𝔩₂] → k[𝔤𝔩₂]`, the pull-back along `x ↦ κ(χ(x))`. -/
def kostantSymGL2 : SymmetricAlgebra ℚ (Module.Dual ℚ M2) →ₐ[ℚ]
    SymmetricAlgebra ℚ (Module.Dual ℚ M2) :=
  SymmetricAlgebra.lift kostantLinGL2

/-- For `x₁₀ ≠ 0`, a `g ∈ GL₂(ℚ)` with `g x g⁻¹ = κ(χ(x))`. -/
def sliceConjGL2 (x : M2) (hx : x 1 0 ≠ 0) : GL (Fin 2) ℚ :=
  ⟨!![x 1 0, (x 1 1 - x 0 0) / 2; 0, 1], !![(x 1 0)⁻¹, -(x 1 1 - x 0 0) / (2 * x 1 0); 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hx]; field_simp; ring,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hx]; field_simp; ring⟩

theorem evalM2_comp_kostantSymGL2 (x : M2) :
    (evalM2 x).comp kostantSymGL2 = evalM2 (sliceGL2 x) := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ => ?_
  simp only [kostantSymGL2, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply, kostantLinGL2, sliceGL2]
  simp [evalM2_detPoly, trace2, smul_eq_mul]
  ring

theorem conj_sliceConjGL2 (x : M2) (hx : x 1 0 ≠ 0) : conj (sliceConjGL2 x hx) x = sliceGL2 x := by
  show (!![x 1 0, (x 1 1 - x 0 0) / 2; 0, 1] : M2) * x *
    !![(x 1 0)⁻¹, -(x 1 1 - x 0 0) / (2 * x 1 0); 0, 1] = sliceGL2 x
  rw [Matrix.eta_fin_two x]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sliceGL2, E, F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> field_simp <;> ring

/-- An invariant polynomial takes the same value at `x` and at the slice point `κ(χ(x))` when
`x₁₀ ≠ 0` (the two are `GL₂`-conjugate).
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem evalM2_sliceGL2_of_mem {f : SymmetricAlgebra ℚ (Module.Dual ℚ M2)}
    (hf : f ∈ invariantPolynomials conj) (x : M2) (hx : x 1 0 ≠ 0) :
    evalM2 (sliceGL2 x) f = evalM2 x f := by
  have h := DFunLike.congr_fun (chevalleyPoint_apply_smul conj (sliceConjGL2 x hx) x) ⟨f, hf⟩
  rw [conj_sliceConjGL2] at h
  exact h

/-- `κ^*` is the identity on `GL₂`-invariants (`χ ∘ κ = id`).
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem kostantSymGL2_of_mem {f : SymmetricAlgebra ℚ (Module.Dual ℚ M2)}
    (hf : f ∈ invariantPolynomials conj) : kostantSymGL2 f = f := by
  refine symM2_eq_of_eval _ _ fun x => sub_eq_zero.mp ?_
  rw [← map_sub]
  refine evalM2_eq_zero_of_ne _ (fun y hy => ?_) x
  rw [map_sub, sub_eq_zero, ← AlgHom.comp_apply, evalM2_comp_kostantSymGL2]
  exact evalM2_sliceGL2_of_mem hf y hy

/-- `κ^*` takes values in `ℚ[tr, det]`.
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem kostantSymGL2_mem_adjoin (f : SymmetricAlgebra ℚ (Module.Dual ℚ M2)) :
    kostantSymGL2 f ∈ Algebra.adjoin ℚ {SymmetricAlgebra.ι ℚ _ trace2, detPoly} := by
  have hT : SymmetricAlgebra.ι ℚ _ trace2 ∈
      Algebra.adjoin ℚ {SymmetricAlgebra.ι ℚ _ trace2, detPoly} :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hD : detPoly ∈ Algebra.adjoin ℚ {SymmetricAlgebra.ι ℚ _ trace2, detPoly} :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  induction f using SymmetricAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | ι φ =>
    rw [kostantSymGL2, SymmetricAlgebra.lift_ι_apply]
    simp only [kostantLinGL2, LinearMap.add_apply, LinearMap.smulRight_apply,
      Module.Dual.eval_apply]
    exact add_mem (add_mem (Subalgebra.smul_mem _ (Subalgebra.smul_mem _ hT _) _)
      (Subalgebra.smul_mem _ (sub_mem (Subalgebra.smul_mem _ (pow_mem hT 2) _) hD) _))
      (Subalgebra.smul_mem _ (one_mem _) _)
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- Test (`c ≅ 𝔸²` for `GL₂`): the invariant polynomials of `GL₂(ℚ)` acting on `𝔤𝔩₂(ℚ)` by
conjugation are generated by `tr` and `det`, the coefficients of the characteristic polynomial.
Fails when the invariance condition is checked only at `g = 1` (which gives all of `k[𝔤𝔩₂]`).
Catalogue: nt-con-adjoint-quotient-of-a-lie-algebra. -/
theorem invariantPolynomials_conj_eq_adjoin : invariantPolynomials conj =
    Algebra.adjoin ℚ {SymmetricAlgebra.ι ℚ _ trace2, detPoly} := by
  refine le_antisymm (fun f hf => ?_) (Algebra.adjoin_le ?_)
  · rw [← kostantSymGL2_of_mem hf]; exact kostantSymGL2_mem_adjoin f
  · rintro _ (rfl | rfl)
    · exact iota_trace_mem
    · exact detPoly_mem

/-- The Kostant section of `𝔤𝔩₂(ℚ)` under `GL₂(ℚ)`-conjugation for the triple `(H, E, F)`:
`κ(t, d) = (t/2)·1 + (t²/4 - d)·E + F ∈ F + 𝔤^E`.
Catalogue: nt-con-kostant-section. -/
def kostantSectionSliceGL2 : KostantSection conj triple_gl2 where
  toAlgHom := kostantSymGL2.codRestrict (invariantPolynomials conj) fun f => by
    rw [invariantPolynomials_conj_eq_adjoin]; exact kostantSymGL2_mem_adjoin f
  comp_val := AlgHom.ext fun f => Subtype.ext (kostantSymGL2_of_mem f.2)
  mem_slice φ hφ := by
    rw [Submodule.mem_dualAnnihilator] at hφ
    have h1 : φ 1 = 0 := hφ 1 (by show ⁅E, (1 : M2)⁆ = 0; rw [Ring.lie_def]; simp)
    have hE : φ E = 0 := hφ E (lie_self E)
    apply Subtype.ext
    simp [kostantSymGL2, kostantLinGL2, h1, hE, Algebra.algebraMap_eq_smul_one]

/-- A linear form vanishing at `1` and `E` annihilates `𝔤^E = span {1, E}`.
Catalogue: nt-con-kostant-section. -/
theorem mem_dualAnnihilator_centralizer_E {ψ : Module.Dual ℚ M2} (h1 : ψ 1 = 0) (hE : ψ E = 0) :
    ψ ∈ (centralizer ℚ E).toSubmodule.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  intro w hw
  have hspan : Submodule.span ℚ {1, E} ≤ LinearMap.ker ψ := Submodule.span_le.mpr (by
    rintro _ (rfl | rfl)
    · exact h1
    · exact hE)
  exact hspan (centralizer_E_le hw)

/-- Test (Lemme 1.2.1 at `GL₂`: uniqueness and value): every Kostant section of `𝔤𝔩₂(ℚ)` for
`(H, E, F)` sends a linear form `φ` to `φ(1)·tr/2 + φ(E)·(tr²/4 - det) + φ(F)`, i.e.
`κ(t, d) = (t/2)·1 + (t²/4 - d)·E + F`. Fails when the section law is dropped or the slice is
taken relative to `𝔤^h`.
Catalogue: nt-con-kostant-section. -/
theorem kostantSection_gl2_iota (κ : KostantSection conj triple_gl2) (φ : Module.Dual ℚ M2) :
    (κ.toAlgHom (SymmetricAlgebra.ι ℚ _ φ) : SymmetricAlgebra ℚ (Module.Dual ℚ M2)) =
      φ 1 • ((1 / 2 : ℚ) • SymmetricAlgebra.ι ℚ _ trace2) +
      φ E • ((1 / 4 : ℚ) • SymmetricAlgebra.ι ℚ _ trace2 ^ 2 - detPoly) +
      algebraMap ℚ _ (φ F) := by
  let K := (invariantPolynomials conj).val.comp κ.toAlgHom
  have hinv : ∀ f ∈ invariantPolynomials conj, K f = f := fun f hf => by
    have h := DFunLike.congr_fun κ.comp_val ⟨f, hf⟩
    exact congrArg Subtype.val h
  have hsl : ∀ ψ : Module.Dual ℚ M2, ψ 1 = 0 → ψ E = 0 →
      K (SymmetricAlgebra.ι ℚ _ ψ) = algebraMap ℚ _ (ψ F) := fun ψ h1 hE =>
    congrArg Subtype.val (κ.mem_slice ψ (mem_dualAnnihilator_centralizer_E h1 hE))
  show K (SymmetricAlgebra.ι ℚ _ φ) = _
  have hT := hinv _ iota_trace_mem
  have hD := hinv _ detPoly_mem
  have h10 : K (SymmetricAlgebra.ι ℚ _ (coordM2 1 0)) = 1 := by
    rw [hsl _ (by simp) (by simp [E])]; simp [F]
  have hdiff : K (SymmetricAlgebra.ι ℚ _ (coordM2 0 0)) =
      K (SymmetricAlgebra.ι ℚ _ (coordM2 1 1)) := by
    have h := hsl (coordM2 0 0 - coordM2 1 1) (by simp) (by simp [E])
    rw [map_sub, map_sub] at h
    rw [← sub_eq_zero, h]; simp [F]
  have hsum : K (SymmetricAlgebra.ι ℚ _ (coordM2 0 0)) + K (SymmetricAlgebra.ι ℚ _ (coordM2 1 1)) =
      SymmetricAlgebra.ι ℚ _ trace2 := by
    rw [← map_add, ← map_add, ← trace2_eq]; exact hT
  have hdet : K (SymmetricAlgebra.ι ℚ _ (coordM2 0 0)) * K (SymmetricAlgebra.ι ℚ _ (coordM2 1 1)) -
      K (SymmetricAlgebra.ι ℚ _ (coordM2 0 1)) * K (SymmetricAlgebra.ι ℚ _ (coordM2 1 0)) =
      detPoly := by
    rw [← map_mul K, ← map_mul K, ← map_sub K]; exact hD
  have ha : K (SymmetricAlgebra.ι ℚ _ (coordM2 0 0)) =
      (1 / 2 : ℚ) • SymmetricAlgebra.ι ℚ _ trace2 := by
    rw [← hsum, ← hdiff, ← two_smul ℚ, smul_smul]; norm_num
  have hb : K (SymmetricAlgebra.ι ℚ _ (coordM2 0 1)) =
      (1 / 4 : ℚ) • SymmetricAlgebra.ι ℚ _ trace2 ^ 2 - detPoly := by
    rw [← hdet, h10, mul_one, ← hdiff, ha, smul_mul_smul_comm]; norm_num
    rw [pow_two, sub_sub_cancel]
  set ψ := φ - (φ 1 / 2) • trace2 - φ E • coordM2 0 1 with hψ
  have hφ : φ = (φ 1 / 2) • trace2 + φ E • coordM2 0 1 + ψ := by rw [hψ]; abel
  have hψ1 : ψ 1 = 0 := by
    simp [hψ, trace2]
  have hψE : ψ E = 0 := by simp [hψ, trace2, E, Matrix.trace_fin_two]
  have hψF : ψ F = φ F := by simp [hψ, trace2, F, Matrix.trace_fin_two]
  conv_lhs => rw [hφ]
  rw [map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hT, hb,
    hsl ψ hψ1 hψE, hψF, smul_smul, div_eq_mul_one_div]

/-- The companion matrix of the characteristic polynomial, `!![0, -det x; 1, tr x]`, is a section
of `χ` that is no Kostant section, for any pinning of `𝔤𝔩₂` and its principal triple `(h, e, f)`:
`E₁₂` and `E₂₂` would lie in `𝔤^e`, so that `e` would be scalar.
Catalogue: nt-con-kostant-section. -/
theorem kostantSection_ne_companion {Δ : Type*} [Fintype Δ] {𝔱 : LieSubalgebra ℚ M2} {x : Δ → M2}
    {h e f : M2} (hp : IsPrincipalSl2Triple 𝔱 x h e f) (κ : KostantSection conj hp) :
    ¬ ∀ (y : M2) (φ : Module.Dual ℚ M2), evalM2 y (κ.toAlgHom (SymmetricAlgebra.ι ℚ _ φ)).1 =
      φ !![0, -y.det; 1, y.trace] := by
  intro hκ
  have hcon : ∀ φ ∈ (centralizer ℚ e).toSubmodule.dualAnnihilator, ∀ y : M2,
      φ !![0, -y.det; 1, y.trace] = φ f := fun φ hφ y => by
    rw [← hκ, κ.mem_slice φ hφ]
    exact AlgHom.commutes _ _
  have hmem : ∀ y : M2, !![0, -y.det; 1, y.trace] - !![0, 0; 1, 0] ∈ centralizer ℚ e := fun y =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => by
      have h0 := hcon φ hφ 0
      rw [Matrix.det_zero, neg_zero, Matrix.trace_zero] at h0
      rw [map_sub, hcon φ hφ, h0, sub_self]
  have hE : e * E = E * e := sub_eq_zero.1 <| by
    have := hmem H
    rwa [show (!![0, -H.det; 1, H.trace] - !![0, 0; 1, 0] : M2) = E by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, E, Matrix.det_fin_two,
        Matrix.trace_fin_two]] at this
  have hD : e * !![0, 0; 0, 1] = !![0, 0; 0, 1] * e := sub_eq_zero.1 <| by
    have := hmem D
    rwa [show (!![0, -D.det; 1, D.trace] - !![0, 0; 1, 0] : M2) = !![0, 0; 0, 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.det_fin_two,
        Matrix.trace_fin_two]] at this
  have h00 := congrFun (congrFun hE 0) 1
  have h01 := congrFun (congrFun hD 0) 1
  have h10 := congrFun (congrFun hD 1) 0
  simp [Matrix.mul_apply, E] at h00 h01 h10
  have he : e = e 0 0 • (1 : M2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10.symm]
  have he0 : e = 0 := by
    have := hp.lie_h_e_nsmul
    rw [he, lie_smul, Ring.lie_def, mul_one, one_mul, sub_self, smul_zero, ← he, eq_comm,
      two_nsmul, ← two_smul ℚ] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  subst he0
  have hab := (PrincipalSL2Sanity.isLieAbelian_of_isPrincipalSl2Triple_zero hp).trivial H E
  have := congrFun (congrFun hab 0) 1
  norm_num [Ring.lie_def, H, E, Matrix.mul_apply] at this

section Twisted

open Opposite Scheme

variable {S : Scheme.{u}} {O ρ : Over S} [GrpObj O] [RightActObj O ρ] [IsTorsor O ρ]
  {𝔤 c 𝔱 : Over S} [ModObj O 𝔤] [ModObj O c] [ModObj O 𝔱] {χ : 𝔤 ⟶ c} {κ : c ⟶ 𝔤} {π : 𝔱 ⟶ c}

/-- Characterisation: when `κ` is a section of `χ`, the twisted `κ̄` is a section of the twisted
`χ̄` on every generator `[s, a]` of `c̄ = ρ ∧^{Out} c`. Fails when the twist forgets the law
`κ̄[s, a] = [s, κ a]` (or `χ̄[s, x] = [s, χ x]`).
Catalogue: nt-con-characteristic-polynomial-space-chevalley-map-and-kostant-se. -/
theorem twistedChevalley_kostant_chevalley_mk (T : TwistedChevalley O ρ χ κ π)
    (hκ : κ ≫ χ = 𝟙 c) {U : Over S} (s : U ⟶ ρ) (a : U ⟶ c) :
    (show U ⟶ T.char.obj from (T.char.π.app (op U)).hom (Quot.mk _ (s, a))) ≫ T.kostant ≫
      T.chevalley = (show U ⟶ T.char.obj from (T.char.π.app (op U)).hom (Quot.mk _ (s, a))) := by
  rw [← Category.assoc]
  refine (congrArg (· ≫ T.chevalley) (T.mk_kostant s a)).trans ?_
  refine (T.mk_chevalley s (a ≫ κ)).trans ?_
  rw [Category.assoc, hκ, Category.comp_id]

/-- Characterisation: `χ̄ ∘ κ̄ ∘ π̄` sends a generator `[s, t]` of `𝔱̄` to `[s, π t]` (the twisted
`π̄` is the twist of `π`). Fails when the twist forgets the law `π̄[s, t] = [s, π t]`.
Catalogue: nt-con-characteristic-polynomial-space-chevalley-map-and-kostant-se. -/
theorem twistedChevalley_weylQuotient_kostant_chevalley_mk (T : TwistedChevalley O ρ χ κ π)
    (hκ : κ ≫ χ = 𝟙 c) {U : Over S} (s : U ⟶ ρ) (t : U ⟶ 𝔱) :
    (show U ⟶ T.cartan.obj from (T.cartan.π.app (op U)).hom (Quot.mk _ (s, t))) ≫
      T.weylQuotient ≫ T.kostant ≫ T.chevalley =
      (show U ⟶ T.char.obj from (T.char.π.app (op U)).hom (Quot.mk _ (s, t ≫ π))) := by
  rw [← Category.assoc]
  refine (congrArg (· ≫ T.kostant ≫ T.chevalley) (T.mk_weylQuotient s t)).trans ?_
  exact twistedChevalley_kostant_chevalley_mk T hκ s (t ≫ π)

end Twisted

section TwistedModel

open Opposite Scheme MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

attribute [local instance] RightActObj.regular

/-- `[s, y] ↦ s • y`: the contracted product `O ∧^O X` of an `O`-object `X` with the regular
torsor `O` is `X`. -/
def selfPi {S : Scheme.{u}} (O : Over S) [GrpObj O] (X : Over S) [ModObj O X] :
    contractedProductPresheaf O O X ⟶ yoneda.obj X where
  app U := TypeCat.ofHom (Quot.lift (fun p => p.1 • p.2) (by
    rintro p q ⟨g, h₁, h₂⟩
    change p.1 • p.2 = q.1 • q.2
    rw [h₁, h₂]
    exact (mul_smul p.1 g q.2).symm))
  naturality U V f := by
    ext ⟨x⟩
    exact (ModObj.comp_smul f.unop x.1 x.2).symm

/-- Right translation `x ↦ x u` by a global point `u` of a group scheme. -/
def rightMul {S : Scheme.{u}} {O : Over S} [GrpObj O] (u : 𝟙_ (Over S) ⟶ O) : O ⟶ O :=
  𝟙 O * (toUnit O ≫ u)

/-- The base `Spec ℚ`. -/
abbrev specQ : Scheme.{0} := Spec (CommRingCat.of ℚ)

/-- `μ₂ = Spec ℚ[ℤˣ]` over `Spec ℚ`, the diagonalizable group of `ℤˣ = {±1}`; over `ℚ` it is the
constant group `ℤ/2`, the group `Out(G)` of a split group of type `A_n` (`n ≥ 2`), `D_n`, `E₆`. -/
abbrev muTwo : Over specQ := (Spec (CommRingCat.of (MonoidAlgebra ℚ ℤˣ))).asOver specQ

/-- The character `ℤˣ → ℚ`, `±1 ↦ ±1`, as an algebra map `ℚ[ℤˣ] → ℚ`. -/
def signAlgHom : MonoidAlgebra ℚ ℤˣ →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ ℤˣ ((Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ))

/-- The rational point `-1` of `μ₂`. -/
def negOne : 𝟙_ (Over specQ) ⟶ muTwo :=
  Over.homMk (Spec.map (CommRingCat.ofHom signAlgHom.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : signAlgHom.toRingHom.comp (algebraMap ℚ (MonoidAlgebra ℚ ℤˣ)) = RingHom.id ℚ :=
      RingHom.ext fun x => signAlgHom.commutes x
    exact (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h).trans (Spec.map_id _))

theorem isTorsor_self {S : Scheme.{u}} (O : Over S) [GrpObj O] : IsTorsor O O where
  isIso_shear := by
    refine ⟨⟨lift (fst O O) ((fst O O)⁻¹ * snd O O), ?_, ?_⟩⟩
    · change lift (fst O O) μ ≫ _ = _
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [MonObj.comp_mul, GrpObj.comp_inv, MonObj.mul_eq_mul]
    · change _ ≫ lift (fst O O) μ = _
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [MonObj.comp_mul, MonObj.mul_eq_mul]
  generate_mem_fpqcTopology := by
    have : IsSplitEpi O.hom := IsSplitEpi.mk' ⟨η[O].left, Over.w η[O]⟩
    rw [Sieve.generate_of_singleton_isSplitEpi]
    exact fpqcTopology.top_mem S

theorem selfPi_injective {S : Scheme.{u}} (O : Over S) [GrpObj O] (X : Over S) [ModObj O X]
    (U : (Over S)ᵒᵖ) : Function.Injective ((selfPi O X).app U) := by
  rintro ⟨s, x⟩ ⟨s', x'⟩ h
  change s • x = s' • x' at h
  refine Quot.sound ⟨s⁻¹ * s', ?_, ?_⟩
  · change s' = lift s (s⁻¹ * s') ≫ μ
    rw [← Hom.mul_def, mul_inv_cancel_left]
  · change x = (s⁻¹ * s') • x'
    rw [mul_smul, ← h, inv_smul_smul]

theorem selfPi_surjective {S : Scheme.{u}} (O : Over S) [GrpObj O] (X : Over S) [ModObj O X]
    (U : (Over S)ᵒᵖ) : Function.Surjective ((selfPi O X).app U) :=
  fun y => ⟨Quot.mk _ (1, y), by
    change (1 : U.unop ⟶ O) • (show U.unop ⟶ X from y) = y; exact one_smul _ _⟩

theorem comp_rightMul {S : Scheme.{u}} {O : Over S} [GrpObj O] {U : Over S} (x : U ⟶ O)
    (u : 𝟙_ (Over S) ⟶ O) : x ≫ rightMul u = x * (toUnit U ≫ u) := by
  rw [rightMul, MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (x ≫ _)]

theorem rightMul_inv_comp {S : Scheme.{u}} {O : Over S} [GrpObj O] (u : 𝟙_ (Over S) ⟶ O) :
    rightMul u⁻¹ ≫ rightMul u = 𝟙 O := by
  rw [comp_rightMul, rightMul, GrpObj.comp_inv, mul_assoc, inv_mul_cancel, mul_one]

theorem negOne_ne_one : negOne ≠ 1 := by
  intro h
  have h1 : (1 : 𝟙_ (Over specQ) ⟶ muTwo) = η[muTwo] := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  rw [h1] at h
  have h2 := Spec.map_injective ((congrArg CommaMorphism.left h).trans
    (one_spec_asOver_spec_left (R := CommRingCat.of ℚ)
      (A := CommRingCat.of (MonoidAlgebra ℚ ℤˣ))))
  have h3 := congrArg (fun f => CommRingCat.Hom.hom f (MonoidAlgebra.single (-1 : ℤˣ) (1 : ℚ))) h2
  simp [signAlgHom] at h3
  norm_num at h3

/-- The contracted product `O ∧^O X = X`, `[s, y] ↦ s • y`, for the regular `O`-torsor. -/
def selfContracted {S : Scheme.{u}} (O : Over S) [GrpObj O] (X : Over S) [ModObj O X] :
    ContractedProduct O O X where
  obj := X
  π := selfPi O X
  isLocallyInjective := Presheaf.isLocallyInjective_of_injective _ _ (selfPi_injective O X)
  isLocallySurjective := Presheaf.isLocallySurjective_of_surjective _ _ (selfPi_surjective O X)

attribute [local instance] isTorsor_self

/-- The twisted Chevalley data of `O`-equivariant `χ`, `κ`, `π` for the regular `O`-torsor: the
twists are the objects themselves via `[s, y] ↦ s • y`, and `χ̄ = χ`, `κ̄ = κ`, `π̄ = π`, the laws
`χ̄[s, y] = [s, χ y]` being the equivariance `χ(s • y) = s • χ(y)`. -/
def selfTwistedChevalley {S : Scheme.{u}} {O : Over S} [GrpObj O] {𝔤 c 𝔱 : Over S}
    [ModObj O 𝔤] [ModObj O c] [ModObj O 𝔱] (χ : 𝔤 ⟶ c) (κ : c ⟶ 𝔤) (π : 𝔱 ⟶ c)
    [IsModHom O χ] [IsModHom O κ] [IsModHom O π] : TwistedChevalley O O χ κ π where
  lie := selfContracted O 𝔤
  char := selfContracted O c
  cartan := selfContracted O 𝔱
  chevalley := χ
  kostant := κ
  weylQuotient := π
  mk_chevalley s y := IsModHom.map_smul χ s y
  mk_kostant s a := IsModHom.map_smul κ s a
  mk_weylQuotient s t := IsModHom.map_smul π s t

attribute [local instance] ModObj.regular

/-- Right translations commute with left translations. -/
instance isModHom_rightMul {S : Scheme.{u}} {O : Over S} [GrpObj O] (u : 𝟙_ (Over S) ⟶ O) :
    IsModHom O (rightMul u) where
  smul_hom := by
    change μ ≫ rightMul u = O ◁ rightMul u ≫ μ
    have h1 : O ◁ rightMul u ≫ μ = fst O O * (snd O O ≫ rightMul u) := by
      rw [Hom.mul_def]; congr 1
    have h2 : μ[O] = fst O O * snd O O := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [comp_rightMul, h1, comp_rightMul, h2, mul_assoc]

/-- The twisting data of `Out = μ₂ = Spec ℚ[ℤˣ]` over `ℚ` (the constant group `ℤ/2`) twisted by
its regular torsor, with `𝔤 = c = 𝔱 = μ₂` acting on itself by left translation (a non-trivial
action of a non-trivial group), `χ = π` right translation by the point `-1` and `κ` right
translation by `(-1)⁻¹`, so that `κ ≫ χ = 𝟙`. The contracted products are `μ₂` via
`[s, y] ↦ s y`, not the identity. A toy model of the torsor-level data only: the twist of an
actual adjoint quotient `c` by a non-trivial `Out`-torsor (the `A₂` diagram involution twisted
by `Spec ℚ(i) → Spec ℚ`) needs the contracted product of a non-trivial torsor, an fppf quotient.
Not the source's objects (`μ₂` stands in for `𝔤`, `c` and `𝔱`): the model at the source's objects is
`gl2Chevalley` below. -/
def mu2Chevalley :
    TwistedChevalley muTwo muTwo (rightMul negOne) (rightMul negOne⁻¹) (rightMul negOne) :=
  selfTwistedChevalley _ _ _

/-- Non-degeneracy of the model: its twisted Chevalley morphism is not the identity (it is
translation by the point `-1 ≠ 1` of `μ₂`). Fails for the identity model `twistedChevalleySl2`
of the trivial group.
Catalogue: nt-con-characteristic-polynomial-space-chevalley-map-and-kostant-se. -/
theorem mu2Chevalley_chevalley_ne_id : mu2Chevalley.chevalley ≠ 𝟙 muTwo := by
  intro h
  apply negOne_ne_one
  have h1 := congrArg (η[muTwo] ≫ ·) h
  change η[muTwo] ≫ rightMul negOne = η[muTwo] ≫ 𝟙 muTwo at h1
  rw [comp_rightMul, Category.comp_id, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp] at h1
  have h2 : (1 : 𝟙_ (Over specQ) ⟶ muTwo) = η[muTwo] := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  rw [← h2, one_mul] at h1
  rw [h1, h2]

/-- `twistedChevalley_kostant_chevalley_mk` on the model: `κ̄` is a section of `χ̄` on every
generator `[s, a]` of `c̄`. Fails when the twist forgets the law `κ̄[s, a] = [s, κ a]`.
Catalogue: nt-con-characteristic-polynomial-space-chevalley-map-and-kostant-se. -/
theorem mu2Chevalley_kostant_chevalley_mk {U : Over specQ} (s a : U ⟶ muTwo) :
    (show U ⟶ mu2Chevalley.char.obj from
      (mu2Chevalley.char.π.app (op U)).hom (Quot.mk _ (s, a))) ≫ mu2Chevalley.kostant ≫
        mu2Chevalley.chevalley =
      (show U ⟶ mu2Chevalley.char.obj from
        (mu2Chevalley.char.π.app (op U)).hom (Quot.mk _ (s, a))) :=
  twistedChevalley_kostant_chevalley_mk mu2Chevalley (rightMul_inv_comp negOne) s a

/-- `twistedChevalley_weylQuotient_kostant_chevalley_mk` on the model: `χ̄ ∘ κ̄ ∘ π̄` sends
`[s, t]` to `[s, π t]`. Fails when the twist forgets `π̄[s, t] = [s, π t]` or `κ̄`.
Catalogue: nt-con-characteristic-polynomial-space-chevalley-map-and-kostant-se. -/
theorem mu2Chevalley_weylQuotient_kostant_chevalley_mk {U : Over specQ} (s t : U ⟶ muTwo) :
    (show U ⟶ mu2Chevalley.cartan.obj from
      (mu2Chevalley.cartan.π.app (op U)).hom (Quot.mk _ (s, t))) ≫
        mu2Chevalley.weylQuotient ≫ mu2Chevalley.kostant ≫ mu2Chevalley.chevalley =
      (show U ⟶ mu2Chevalley.char.obj from
        (mu2Chevalley.char.π.app (op U)).hom (Quot.mk _ (s, t ≫ rightMul negOne))) :=
  twistedChevalley_weylQuotient_kostant_chevalley_mk mu2Chevalley (rightMul_inv_comp negOne) s t

section Transport

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] (M : C) [MonObj M]

open scoped CategoryTheory.Obj

/-- The image of a module object under a lax monoidal functor. -/
abbrev modObjObj (X : C) [ModObj M X] : ModObj (F.obj M) (F.obj X) where
  smul := Functor.LaxMonoidal.μ F M X ≫ F.map γ[M, X]
  one_smul := by
    have h := ModObj.one_smul (M := M) X
    change η ▷ X ≫ γ[M, X] = (λ_ X).hom at h
    change (Functor.LaxMonoidal.ε F ≫ F.map η) ▷ F.obj X ≫ _ = (λ_ (F.obj X)).hom
    rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
      ← F.map_comp, h]
    exact (Functor.LaxMonoidal.left_unitality F X).symm
  mul_smul := by
    have h := ModObj.mul_smul (M := M) X
    change μ ▷ X ≫ γ[M, X] = (α_ M M X).hom ≫ M ◁ γ[M, X] ≫ γ[M, X] at h
    change (Functor.LaxMonoidal.μ F M M ≫ F.map μ) ▷ F.obj X ≫ _ =
      (α_ _ _ _).hom ≫ F.obj M ◁ (Functor.LaxMonoidal.μ F M X ≫ F.map γ[M, X]) ≫ _
    rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
      ← F.map_comp, h, F.map_comp, F.map_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
      ← Functor.LaxMonoidal.associativity_assoc]

theorem isModHom_map {X Y : C} [ModObj M X] [ModObj M Y] (f : X ⟶ Y) [IsModHom M f] :
    letI := modObjObj F M X; letI := modObjObj F M Y; IsModHom (F.obj M) (F.map f) := by
  let _ := modObjObj F M X; let _ := modObjObj F M Y
  have h := IsModHom.smul_hom (A := M) (f := f)
  change γ[M, X] ≫ f = M ◁ f ≫ γ[M, Y] at h
  refine ⟨?_⟩
  change (Functor.LaxMonoidal.μ F M X ≫ F.map γ[M, X]) ≫ F.map f =
    F.obj M ◁ F.map f ≫ Functor.LaxMonoidal.μ F M Y ≫ F.map γ[M, Y]
  rw [Category.assoc, ← F.map_comp, h, F.map_comp,
    Functor.LaxMonoidal.μ_natural_right_assoc]

end Transport

section Involution

open Algebra.TensorProduct TensorProduct

/-- `Out = ℤ/2 = Spec ℚ[ℤˣ]`. -/
abbrev H2 := MonoidAlgebra ℚ ℤˣ

/-- The coordinate `u = [-1]` of `μ₂`. -/
def uH : H2 := MonoidAlgebra.of ℚ ℤˣ (-1)

/-- The idempotent `(1 + u)/2` (the identity component). -/
def eH : H2 := (1 / 2 : ℚ) • (1 + uH)
/-- The idempotent `(1 - u)/2` (the component of `-1`). -/
def sH : H2 := (1 / 2 : ℚ) • (1 - uH)

theorem uH_mul_uH : uH * uH = 1 := by
  rw [uH, ← map_mul, show ((-1 : ℤˣ) * -1) = 1 by decide, map_one]

theorem eH_mul_eH : eH * eH = eH := by
  simp only [eH, smul_mul_smul_comm, mul_add, add_mul, one_mul, mul_one, uH_mul_uH]
  rw [show (1 : H2) + uH + (uH + 1) = (2 : ℚ) • (1 + uH) by module, smul_smul]; norm_num

theorem sH_mul_sH : sH * sH = sH := by
  simp only [sH, smul_mul_smul_comm, mul_sub, sub_mul, one_mul, mul_one, uH_mul_uH]
  rw [show (1 : H2) - uH - (uH - 1) = (2 : ℚ) • (1 - uH) by module, smul_smul]; norm_num

theorem eH_mul_sH : eH * sH = 0 := by
  have h : (1 + uH) * (1 - uH) = 0 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, uH_mul_uH]; abel
  rw [eH, sH, smul_mul_smul_comm, h, smul_zero]

theorem eH_add_sH : eH + sH = 1 := by
  simp only [eH, sH, ← smul_add]; rw [show (1 : H2) + uH + (1 - uH) = (2 : ℚ) • 1 by module,
    smul_smul]; norm_num

variable {A : Type} [CommRing A] [Algebra ℚ A]

/-- The coaction `f ↦ e ⊗ f + s ⊗ θ f` of `ℚ[ℤˣ]` on `A` for an involution `θ`. -/
def coact (θ : A →ₐ[ℚ] A) : A →ₐ[ℚ] H2 ⊗[ℚ] A :=
  AlgHom.ofLinearMap
    ((TensorProduct.mk ℚ H2 A eH) + (TensorProduct.mk ℚ H2 A sH) ∘ₗ θ.toLinearMap)
    (by simp only [LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
      AlgHom.toLinearMap_apply, map_one, ← add_tmul, eH_add_sH, Algebra.TensorProduct.one_def])
    (fun f g => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
        AlgHom.toLinearMap_apply, map_mul, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        eH_mul_eH, sH_mul_sH, eH_mul_sH, mul_comm sH eH, zero_tmul, add_zero, zero_add])

theorem coact_apply (θ : A →ₐ[ℚ] A) (f : A) : coact θ f = eH ⊗ₜ f + sH ⊗ₜ θ f := rfl

end Involution

section OpModule

open Algebra.TensorProduct TensorProduct

attribute [local ext] Quiver.Hom.unop_inj

theorem counit_eH : Coalgebra.counit (R := ℚ) eH = 1 := by
  simp [eH, uH, MonoidAlgebra.of_apply]; norm_num
theorem counit_sH : Coalgebra.counit (R := ℚ) sH = 0 := by
  simp [sH, uH, MonoidAlgebra.of_apply]
theorem comul_uH : Coalgebra.comul (R := ℚ) uH = uH ⊗ₜ uH := by
  simp [uH, MonoidAlgebra.of_apply]
theorem comul_eH : Coalgebra.comul (R := ℚ) eH = eH ⊗ₜ eH + sH ⊗ₜ sH := by
  simp only [eH, sH, map_smul, map_add, Bialgebra.comul_one, comul_uH,
    Algebra.TensorProduct.one_def]
  simp only [← smul_tmul', tmul_smul, smul_smul, add_tmul, tmul_add, sub_tmul, tmul_sub, smul_add,
    smul_sub]
  module

theorem comul_sH : Coalgebra.comul (R := ℚ) sH = eH ⊗ₜ sH + sH ⊗ₜ eH := by
  simp only [eH, sH, map_smul, map_sub, Bialgebra.comul_one, comul_uH,
    Algebra.TensorProduct.one_def]
  simp only [← smul_tmul', tmul_smul, smul_smul, add_tmul, tmul_add, sub_tmul, tmul_sub, smul_add,
    smul_sub]
  module

variable {A : Type} [CommRing A] [Algebra ℚ A]

/-- `μ₂` acting on `Spec A` through an involution `θ` of `A`. -/
abbrev invModObj (θ : A →ₐ[ℚ] A) (hθ : θ.comp θ = AlgHom.id ℚ A) :
    ModObj (op (CommAlgCat.of ℚ H2)) (op (CommAlgCat.of ℚ A)) where
  smul := (CommAlgCat.ofHom (coact θ)).op
  one_smul := by
    ext x
    dsimp
    rw [coact_apply, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply, counit_eH, counit_sH,
      zero_tmul, add_zero]
    rfl
  mul_smul := by
    ext x
    dsimp
    have hx : θ (θ x) = x := DFunLike.congr_fun hθ x
    simp only [coact_apply, map_add, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
      comul_eH, comul_sH, AlgHom.id_apply, tmul_add, add_tmul, hx,
      Algebra.TensorProduct.assoc_symm_tmul]
    abel

theorem isModHom_inv {B : Type} [CommRing B] [Algebra ℚ B] (θA : A →ₐ[ℚ] A)
    (hA : θA.comp θA = AlgHom.id ℚ A) (θB : B →ₐ[ℚ] B) (hB : θB.comp θB = AlgHom.id ℚ B)
    (φ : B →ₐ[ℚ] A) (h : θA.comp φ = φ.comp θB) :
    letI := invModObj θA hA; letI := invModObj θB hB
    IsModHom (op (CommAlgCat.of ℚ H2)) (CommAlgCat.ofHom φ).op := by
  let _ := invModObj θA hA; let _ := invModObj θB hB
  refine ⟨?_⟩
  ext x
  dsimp
  have hx : θA (φ x) = φ (θB x) := DFunLike.congr_fun h x
  change coact θA (φ x) = Algebra.TensorProduct.map (AlgHom.id ℚ H2) φ (coact θB x)
  rw [coact_apply, coact_apply, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, hx]
  rfl

abbrev QR : CommRingCat := CommRingCat.of ℚ

/-- `Spec : (CommAlgCat ℚ)ᵒᵖ ⥤ Over (Spec ℚ)` is braided monoidal (`braidedAlgSpec`, restated at
the instances found here). -/
@[instance_reducible]
def braidedAlgSpecQ : (algSpec QR).Braided := braidedAlgSpec

attribute [local instance] braidedAlgSpecQ

example : (algSpec QR).obj (op (CommAlgCat.of ℚ H2)) = muTwo := rfl

section GL2Model

open MvPolynomial Opposite Scheme

/-- `ℚ[𝔤𝔩₂] = ℚ[x₀₀, x₀₁, x₁₀, x₁₁]`. -/
abbrev RingG := MvPolynomial (Fin 2 × Fin 2) ℚ
/-- `ℚ[c] = ℚ[t, d]` (trace and determinant). -/
abbrev RingC := MvPolynomial (Fin 2) ℚ
/-- `ℚ[𝔱] = ℚ[t₁, t₂]` (the diagonal torus of `𝔤𝔩₂`), `t₁ = X (inl ())`, `t₂ = X (inr ())`; indexed
by `Unit ⊕ Unit` so that it is not the same type as `ℚ[c]`. -/
abbrev RingT := MvPolynomial (Unit ⊕ Unit) ℚ

/-- The pinned involution `θ(x) = -J xᵀ J⁻¹` on `ℚ[𝔤𝔩₂]`: `!![a, b; c, d] ↦ !![-d, b; c, -a]`. -/
def thetaG : RingG →ₐ[ℚ] RingG :=
  aeval fun p => ![![-X (1, 1), X (0, 1)], ![X (1, 0), -X (0, 0)]] p.1 p.2
/-- `θ` on `ℚ[t, d]`: `(t, d) ↦ (-t, d)`. -/
def thetaC : RingC →ₐ[ℚ] RingC := aeval ![-X 0, X 1]
/-- `θ` on `ℚ[t₁, t₂]`: `diag(t₁, t₂) ↦ diag(-t₂, -t₁)`. -/
def thetaT : RingT →ₐ[ℚ] RingT := aeval (Sum.elim (fun _ => -X (.inr ())) fun _ => -X (.inl ()))

/-- `χ^*`: `t ↦ x₀₀ + x₁₁`, `d ↦ x₀₀ x₁₁ - x₀₁ x₁₀`. -/
def chiGL2Star : RingC →ₐ[ℚ] RingG :=
  aeval ![X (0, 0) + X (1, 1), X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)]
/-- `κ^*`: `κ(t, d) = (t/2)·1 + (t²/4 - d)·E + F`. -/
def kappaGL2Star : RingG →ₐ[ℚ] RingC :=
  aeval fun p => ![![C (1 / 2) * X 0, C (1 / 4) * X 0 ^ 2 - X 1], ![1, C (1 / 2) * X 0]] p.1 p.2
/-- `π^*`: `t ↦ t₁ + t₂`, `d ↦ t₁ t₂`. -/
def piGL2Star : RingC →ₐ[ℚ] RingT :=
  aeval ![X (.inl ()) + X (.inr ()), X (.inl ()) * X (.inr ())]

theorem thetaG_invol : thetaG.comp thetaG = AlgHom.id ℚ RingG := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [thetaG]
theorem thetaC_invol : thetaC.comp thetaC = AlgHom.id ℚ RingC := by
  ext i; fin_cases i <;> simp [thetaC]
theorem thetaT_invol : thetaT.comp thetaT = AlgHom.id ℚ RingT := by
  refine MvPolynomial.algHom_ext fun i => ?_; rcases i with ⟨⟩ | ⟨⟩ <;> simp [thetaT]

theorem chiGL2Star_equivariant : thetaG.comp chiGL2Star = chiGL2Star.comp thetaC := by
  refine MvPolynomial.algHom_ext fun i => ?_; fin_cases i <;> simp [thetaG, thetaC, chiGL2Star]
  · ring
theorem kappaGL2Star_equivariant : thetaC.comp kappaGL2Star = kappaGL2Star.comp thetaG := by
  refine MvPolynomial.algHom_ext fun ⟨i, j⟩ => ?_
  fin_cases i <;> fin_cases j <;> simp [thetaG, thetaC, kappaGL2Star]
theorem piGL2Star_equivariant : thetaT.comp piGL2Star = piGL2Star.comp thetaC := by
  refine MvPolynomial.algHom_ext fun i => ?_; fin_cases i <;> simp [thetaT, thetaC, piGL2Star]
  · ring

theorem kappaGL2Star_comp_chiGL2Star : kappaGL2Star.comp chiGL2Star = AlgHom.id ℚ RingC := by
  have h2 : (C 2⁻¹ : RingC) + C 2⁻¹ = 1 := by rw [← C_add]; norm_num
  have h4 : (C 2⁻¹ : RingC) ^ 2 = C 4⁻¹ := by rw [← C_pow]; norm_num
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [kappaGL2Star, chiGL2Star]
    linear_combination X 0 * h2
  · simp [kappaGL2Star, chiGL2Star]
    linear_combination X 0 ^ 2 * h4

/-- `𝔤 = 𝔤𝔩₂ = 𝔸⁴` over `Spec ℚ`. -/
abbrev gl2Over : Over specQ := (algSpec QR).obj (op (CommAlgCat.of ℚ RingG))
/-- `c = 𝔸²` over `Spec ℚ`, coordinates `(t, d)`. -/
abbrev charGL2Over : Over specQ := (algSpec QR).obj (op (CommAlgCat.of ℚ RingC))
/-- `𝔱 = 𝔸²` over `Spec ℚ`, coordinates `(t₁, t₂)`. -/
abbrev cartanGL2Over : Over specQ := (algSpec QR).obj (op (CommAlgCat.of ℚ RingT))

/-- `χ = (tr, det) : 𝔤𝔩₂ → c`. -/
def chiGL2 : gl2Over ⟶ charGL2Over := (algSpec QR).map (CommAlgCat.ofHom chiGL2Star).op
/-- The Kostant section `κ : c → 𝔤𝔩₂`. -/
def kappaGL2 : charGL2Over ⟶ gl2Over := (algSpec QR).map (CommAlgCat.ofHom kappaGL2Star).op
/-- `π : 𝔱 → c`, `(t₁, t₂) ↦ (t₁ + t₂, t₁ t₂)`. -/
def piGL2 : cartanGL2Over ⟶ charGL2Over := (algSpec QR).map (CommAlgCat.ofHom piGL2Star).op

/-- `ℚ[ℤˣ]` coacting on `ℚ[𝔤𝔩₂]` through `θ`. -/
@[instance_reducible]
def opModG : ModObj (op (CommAlgCat.of ℚ H2)) (op (CommAlgCat.of ℚ RingG)) :=
  invModObj thetaG thetaG_invol
/-- `ℚ[ℤˣ]` coacting on `ℚ[t, d]` through `θ`. -/
@[instance_reducible]
def opModC : ModObj (op (CommAlgCat.of ℚ H2)) (op (CommAlgCat.of ℚ RingC)) :=
  invModObj thetaC thetaC_invol
/-- `ℚ[ℤˣ]` coacting on `ℚ[t₁, t₂]` through `θ`. -/
@[instance_reducible]
def opModT : ModObj (op (CommAlgCat.of ℚ H2)) (op (CommAlgCat.of ℚ RingT)) :=
  invModObj thetaT thetaT_invol

attribute [local instance] opModG opModC opModT

instance : IsModHom (op (CommAlgCat.of ℚ H2)) (CommAlgCat.ofHom chiGL2Star).op :=
  isModHom_inv thetaG thetaG_invol thetaC thetaC_invol _ chiGL2Star_equivariant
instance : IsModHom (op (CommAlgCat.of ℚ H2)) (CommAlgCat.ofHom kappaGL2Star).op :=
  isModHom_inv thetaC thetaC_invol thetaG thetaG_invol _ kappaGL2Star_equivariant
instance : IsModHom (op (CommAlgCat.of ℚ H2)) (CommAlgCat.ofHom piGL2Star).op :=
  isModHom_inv thetaT thetaT_invol thetaC thetaC_invol _ piGL2Star_equivariant

/-- `Out = μ₂` acting on `𝔤𝔩₂` by the pinned involution. -/
@[instance_reducible]
def modObjGL2 : ModObj muTwo gl2Over :=
  modObjObj (algSpec QR) (op (CommAlgCat.of ℚ H2))
    (op (CommAlgCat.of ℚ RingG))
/-- `Out = μ₂` acting on `c` by `(t, d) ↦ (-t, d)`. -/
@[instance_reducible]
def modObjCharGL2 : ModObj muTwo charGL2Over :=
  modObjObj (algSpec QR) (op (CommAlgCat.of ℚ H2))
    (op (CommAlgCat.of ℚ RingC))
/-- `Out = μ₂` acting on `𝔱` by `(t₁, t₂) ↦ (-t₂, -t₁)`. -/
@[instance_reducible]
def modObjCartanGL2 : ModObj muTwo cartanGL2Over :=
  modObjObj (algSpec QR) (op (CommAlgCat.of ℚ H2))
    (op (CommAlgCat.of ℚ RingT))

attribute [local instance] modObjGL2 modObjCharGL2 modObjCartanGL2

instance isModHom_chiGL2 : IsModHom muTwo chiGL2 :=
  isModHom_map (algSpec QR) (op (CommAlgCat.of ℚ H2)) (CommAlgCat.ofHom chiGL2Star).op
instance isModHom_kappaGL2 : IsModHom muTwo kappaGL2 :=
  isModHom_map (algSpec QR) (op (CommAlgCat.of ℚ H2)) (CommAlgCat.ofHom kappaGL2Star).op
instance isModHom_piGL2 : IsModHom muTwo piGL2 :=
  isModHom_map (algSpec QR) (op (CommAlgCat.of ℚ H2)) (CommAlgCat.ofHom piGL2Star).op

theorem kappaGL2_comp_chiGL2 : kappaGL2 ≫ chiGL2 = 𝟙 charGL2Over := by
  rw [kappaGL2, chiGL2, ← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp,
    kappaGL2Star_comp_chiGL2Star]
  exact (algSpec QR).map_id _

/-- The twisted Chevalley data of `GL₂` over `ℚ` for its `Out`-torsor, at the source's objects:
`Out = μ₂` (the constant group `ℤ/2`) acts on `𝔤 = 𝔤𝔩₂ = 𝔸⁴` by the pinned involution
`θ(x) = -J xᵀ J⁻¹` (`J = !![0, 1; -1, 0]`, which fixes `E`), on `c = 𝔸² = Spec ℚ[t, d]` by
`(t, d) ↦ (-t, d)` and on `𝔱 = 𝔸²` by `(t₁, t₂) ↦ (-t₂, -t₁)`; `χ = (tr, det)`, `κ` the slice
map `(t, d) ↦ (t/2)·1 + (t²/4 - d)·E + F` and `π(t₁, t₂) = (t₁ + t₂, t₁ t₂)` are equivariant.
The torsor is the regular one (the split case, `ρ_G` trivial, `Out` still acting), so the
contracted products are the objects via `[s, y] ↦ s • y`. -/
def gl2Chevalley : TwistedChevalley muTwo muTwo chiGL2 kappaGL2 piGL2 :=
  selfTwistedChevalley _ _ _

/-- Non-degeneracy of the model: `Out = μ₂` acts non-trivially on `c` (the coaction of `ℚ[ℤˣ]` on
`ℚ[t, d]` is not `f ↦ 1 ⊗ f`: the point `-1` sends `t` to `-t`).
Catalogue: nt-con-characteristic-polynomial-space-chevalley-map-and-kostant-se. -/
theorem coact_thetaC_ne : coact thetaC ≠ Algebra.TensorProduct.includeRight := by
  intro h
  have h1 := congrArg (Algebra.TensorProduct.lift signAlgHom (aeval ![(1 : ℚ), 0])
    (fun _ _ => Commute.all _ _)) (DFunLike.congr_fun h (X 0))
  simp [coact_apply, thetaC, eH, sH, uH, signAlgHom] at h1
  norm_num at h1

/-- `twistedChevalley_kostant_chevalley_mk` on the `GL₂` model: `κ̄` is a section of `χ̄` on every
generator `[s, a]` of `c̄`. Fails when the twist forgets the law `κ̄[s, a] = [s, κ a]`.
Catalogue: nt-con-characteristic-polynomial-space-chevalley-map-and-kostant-se. -/
theorem gl2Chevalley_kostant_chevalley_mk {U : Over specQ} (s : U ⟶ muTwo)
    (a : U ⟶ charGL2Over) :
    (show U ⟶ gl2Chevalley.char.obj from
      (gl2Chevalley.char.π.app (op U)).hom (Quot.mk _ (s, a))) ≫ gl2Chevalley.kostant ≫
        gl2Chevalley.chevalley =
      (show U ⟶ gl2Chevalley.char.obj from
        (gl2Chevalley.char.π.app (op U)).hom (Quot.mk _ (s, a))) :=
  twistedChevalley_kostant_chevalley_mk gl2Chevalley kappaGL2_comp_chiGL2 s a

/-- `twistedChevalley_weylQuotient_kostant_chevalley_mk` on the `GL₂` model: `χ̄ ∘ κ̄ ∘ π̄` sends
`[s, t]` to `[s, π t]`. Fails when the twist forgets `π̄[s, t] = [s, π t]` or `κ̄`.
Catalogue: nt-con-characteristic-polynomial-space-chevalley-map-and-kostant-se. -/
theorem gl2Chevalley_weylQuotient_kostant_chevalley_mk {U : Over specQ} (s : U ⟶ muTwo)
    (t : U ⟶ cartanGL2Over) :
    (show U ⟶ gl2Chevalley.cartan.obj from
      (gl2Chevalley.cartan.π.app (op U)).hom (Quot.mk _ (s, t))) ≫
        gl2Chevalley.weylQuotient ≫ gl2Chevalley.kostant ≫ gl2Chevalley.chevalley =
      (show U ⟶ gl2Chevalley.char.obj from
        (gl2Chevalley.char.π.app (op U)).hom (Quot.mk _ (s, t ≫ piGL2))) :=
  twistedChevalley_weylQuotient_kostant_chevalley_mk gl2Chevalley kappaGL2_comp_chiGL2 s t

end GL2Model

end OpModule

end TwistedModel

end AdjointQuotientSanity

