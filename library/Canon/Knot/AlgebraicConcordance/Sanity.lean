/-
Tests for abstract Seifert forms, metabolic forms and algebraic concordance.
-/
import Canon.Knot.AlgebraicConcordance
import Canon.Knot.AlgebraicallySlice
import Canon.Knot.SphereSeifertMatrix.Sanity
import Canon.Lemmas.AlgebraicConcordance.Integral
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for algebraic concordance

* A form on `ℤ ^ n` is an abstract Seifert form exactly when `det (S - Sᵀ) = ±1` for its matrix
  `S` in the standard basis, so the Seifert matrices of knots give abstract Seifert forms; the
  form on the zero module and the trefoil's are ones; a symmetric form, one with skew
  determinant `4` and a form on `ℤ / 2` are not.
* A form on `ℤ ^ (2g)` is metabolic exactly when it vanishes on a direct summand of rank `g`; so
  a knot is algebraically slice exactly when one of its Seifert forms is metabolic.
* The matrices with rows `0, 1` and `0, 0`, and `0, 2` and `1, 1`, give metabolic forms; the
  trefoil's form is not metabolic and is not algebraically concordant to the form on the zero
  module or to its own negative; algebraic concordance is reflexive, symmetric and transitive.
* A form with `V x x = 0` on a direct summand of half rank need not be metabolic.
-/

namespace LinearMap.BilinForm

open Module Matrix

/-- In any basis: a form on `ℤ ^ n` is an abstract Seifert form exactly when the skew part of its
matrix in the standard basis is unimodular. -/
theorem isSeifertForm_toBilin'_iff {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) :
    IsSeifertForm (Matrix.toBilin' S) ↔ IsUnit (S - Sᵀ).det := by
  have e : LinearMap.BilinForm.toMatrix (Pi.basisFun ℤ (Fin n))
      (Matrix.toBilin' S - LinearMap.BilinForm.flip (Matrix.toBilin' S)) = S - Sᵀ := by
    ext i j
    simp [Matrix.toBilin'_apply, Pi.single_apply]
  constructor
  · rintro ⟨m, b, hb⟩
    obtain rfl : m = n := by
      simpa using (Module.finrank_eq_card_basis b).symm.trans
        (Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin n)))
    rw [← e, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b (Pi.basisFun ℤ (Fin m))]
    have hu : IsUnit (b.toMatrix (Pi.basisFun ℤ (Fin m))).det :=
      Matrix.isUnit_det_of_right_inverse (b.toMatrix_mul_toMatrix_flip (Pi.basisFun ℤ (Fin m)))
    rw [det_mul, det_mul, det_transpose]
    exact (hu.mul hb).mul hu
  · exact fun h => ⟨n, Pi.basisFun ℤ (Fin n), by rwa [e]⟩

/-- Seifert matrices of knots give abstract Seifert forms. -/
theorem isSeifertForm_of_isSphereSeifertMatrix
    {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (h : Knot.IsSphereSeifertMatrix K S) :
    IsSeifertForm (Matrix.toBilin' S) :=
  (isSeifertForm_toBilin'_iff S).2 (h.det_sub_transpose.1 ▸ isUnit_one)

/-- The form on the zero module is an abstract Seifert form. -/
theorem isSeifertForm_zero_module : IsSeifertForm (0 : LinearMap.BilinForm ℤ (Fin 0 → ℤ)) :=
  ⟨0, Pi.basisFun ℤ (Fin 0), by simp⟩

/-- The trefoil's form is an abstract Seifert form; a symmetric form, and one whose skew part
has determinant `4`, are not. -/
theorem isSeifertForm_values :
    IsSeifertForm (Matrix.toBilin' (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)) ∧
      ¬ IsSeifertForm (Matrix.toBilin' (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)) ∧
      ¬ IsSeifertForm (Matrix.toBilin' (!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ)) ∧
      ¬ IsSeifertForm (Matrix.toBilin' (!![1] : Matrix (Fin 1) (Fin 1) ℤ)) := by
  simp [isSeifertForm_toBilin'_iff, det_fin_two, Int.isUnit_iff]

/-- A form on a module with torsion is not an abstract Seifert form. -/
theorem not_isSeifertForm_zmod : ¬ IsSeifertForm (0 : LinearMap.BilinForm ℤ (ZMod 2)) := by
  rintro ⟨n, b, -⟩
  have := Module.Free.of_basis b
  exact two_ne_zero ((smul_eq_zero.1 (show (2 : ℤ) • (1 : ZMod 2) = 0 by decide)).resolve_right
    one_ne_zero)

/-- A module of coordinates has no metabolizer unless its rank is even. -/
theorem IsMetabolic.even_rank {n : ℕ} {V : LinearMap.BilinForm ℤ (Fin n → ℤ)}
    (h : V.IsMetabolic) : Even n := by
  obtain ⟨M₁, M₂, hc, ⟨f⟩, -⟩ := h
  have := (Submodule.prodEquivOfIsCompl M₁ M₂ hc).finrank_eq
  rw [Module.finrank_prod, f.finrank_eq, Module.finrank_fin_fun] at this
  exact ⟨_, this.symm⟩

/-- **Metabolizers are direct summands of half rank.** -/
theorem isMetabolic_toBilin'_iff {g : ℕ} (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) :
    IsMetabolic (Matrix.toBilin' S) ↔
      ∃ M N : Submodule ℤ (Fin (2 * g) → ℤ), IsCompl M N ∧ finrank ℤ M = g ∧
        ∀ x ∈ M, ∀ y ∈ M, x ⬝ᵥ S *ᵥ y = 0 := by
  constructor
  · rintro ⟨M₁, M₂, hc, ⟨f⟩, h0⟩
    refine ⟨M₁, M₂, hc, ?_, fun x hx y hy => (Matrix.toBilin'_apply' S x y).symm.trans (h0 x hx y hy)⟩
    have := (Submodule.prodEquivOfIsCompl M₁ M₂ hc).finrank_eq
    rw [Module.finrank_prod, ← f.finrank_eq, Module.finrank_fin_fun] at this
    omega
  · rintro ⟨M, N, hc, hM, h0⟩
    have := (Submodule.prodEquivOfIsCompl M N hc).finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun, hM] at this
    exact ⟨M, N, hc, ⟨LinearEquiv.ofFinrankEq _ _ (by omega)⟩, fun x hx y hy =>
      (Matrix.toBilin'_apply' S x y).trans (h0 x hx y hy)⟩

/-- **Algebraically slice knots** are those with a metabolic Seifert form. -/
theorem isAlgebraicallySlice_iff_isMetabolic
    (K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Knot.IsAlgebraicallySlice K ↔ ∃ (g : ℕ) (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
      Knot.IsSphereSeifertMatrix K S ∧ IsMetabolic (Matrix.toBilin' S) := by
  simp only [Knot.IsAlgebraicallySlice, isMetabolic_toBilin'_iff]

/-- Two vectors of `ℤ ^ 2` of determinant `±1` span complementary lines; if the form vanishes on
the first, it is metabolic. -/
theorem isMetabolic_of_two {S : Matrix (Fin 2) (Fin 2) ℤ} {x y : Fin 2 → ℤ}
    (hd : x 0 * y 1 - x 1 * y 0 = 1) (h : x ⬝ᵥ S *ᵥ x = 0) :
    IsMetabolic (Matrix.toBilin' S) := by
  have hx : x ≠ 0 := by rintro rfl; simp at hd
  have hy : y ≠ 0 := by rintro rfl; simp at hd
  refine ⟨Submodule.span ℤ {x}, Submodule.span ℤ {y}, ⟨?_, ?_⟩,
    ⟨(LinearEquiv.toSpanNonzeroSingleton ℤ _ x hx).symm ≪≫ₗ
      LinearEquiv.toSpanNonzeroSingleton ℤ _ y hy⟩, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hv hv'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hv'
    have h0 : b * y 0 = a * x 0 := congrFun hb 0
    have h1 : b * y 1 = a * x 1 := congrFun hb 1
    have : a = 0 := by linear_combination (-a) * hd + y 0 * h1 - y 1 * h0
    simp [this]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    refine Submodule.mem_sup.2 ⟨(v 0 * y 1 - v 1 * y 0) • x, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self x), (x 0 * v 1 - x 1 * v 0) • y, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self y), funext fun i => ?_⟩
    fin_cases i <;> simp
    · linear_combination v 0 * hd
    · linear_combination v 1 * hd
  · intro v hv w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [map_smul, map_smul, LinearMap.smul_apply, Matrix.toBilin'_apply', h, smul_zero, smul_zero]

/-- A metabolic form on `ℤ ^ 2` vanishes on some nonzero vector. -/
theorem IsMetabolic.exists_isotropic {n : ℕ} (hn : 0 < n) {V : LinearMap.BilinForm ℤ (Fin n → ℤ)}
    (h : V.IsMetabolic) : ∃ x, x ≠ 0 ∧ V x x = 0 := by
  obtain ⟨M₁, M₂, hc, ⟨f⟩, h0⟩ := h
  by_cases hb : M₁ = ⊥
  · subst hb
    have h2 : M₂ = ⊥ := (Submodule.eq_bot_iff M₂).2 fun x hx => by
      simpa [Subsingleton.elim (f.symm ⟨x, hx⟩) 0] using
        (congrArg Subtype.val (f.apply_symm_apply ⟨x, hx⟩)).symm
    have := hc.2.eq_top
    rw [h2, bot_sup_eq] at this
    have h1 : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℤ) ∈ (⊥ : Submodule ℤ (Fin n → ℤ)) := this ▸ trivial
    simp at h1
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    exact ⟨x, hx0, h0 x hx x hx⟩

/-- Examples of metabolic forms: the second has no basis of isotropic vectors. -/
theorem isMetabolic_values :
    IsMetabolic (Matrix.toBilin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ)) ∧
      IsMetabolic (Matrix.toBilin' (!![0, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ)) :=
  ⟨isMetabolic_of_two (x := ![1, 0]) (y := ![0, 1]) (by simp) (by simp [dotProduct, mulVec]),
    isMetabolic_of_two (x := ![1, 0]) (y := ![0, 1]) (by simp) (by simp [dotProduct, mulVec])⟩

/-- The trefoil's form is not metabolic: it has no isotropic vector. -/
theorem not_isMetabolic_trefoil :
    ¬ IsMetabolic (Matrix.toBilin' (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)) := by
  intro h
  obtain ⟨x, hx, h0⟩ := h.exists_isotropic two_pos
  simp [Matrix.toBilin'_apply', dotProduct, mulVec, Fin.sum_univ_two] at h0
  refine hx (funext fun i => ?_)
  have h1 : x 0 = 0 := by nlinarith [sq_nonneg (2 * x 1 - x 0), sq_nonneg (x 0)]
  have h2 : x 1 = 0 := by nlinarith [sq_nonneg (2 * x 0 - x 1), sq_nonneg (x 1)]
  fin_cases i <;> simp [h1, h2]

/-- A form need not be metabolic when `V x x = 0` for all `x` in a direct summand of half rank. -/
theorem not_isMetabolic_of_isotropic :
    let V := Matrix.toBilin' (!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1] :
      Matrix (Fin 4) (Fin 4) ℤ)
    (∀ x, x 2 = 0 → x 3 = 0 → V x x = 0) ∧ ¬ V.IsMetabolic := by
  intro V
  have hV (x y : Fin 4 → ℤ) :
      V x y = x 0 * y 1 - x 1 * y 0 + x 2 * (y 2 + y 3) + x 3 * y 3 := by
    simp [V, Matrix.toBilin'_apply', dotProduct, mulVec, Fin.sum_univ_four]
    ring
  refine ⟨fun x h h' => by rw [hV, h, h']; ring, fun ⟨M₁, M₂, hc, ⟨f⟩, h0⟩ => ?_⟩
  have h1 : ∀ x ∈ M₁, x 2 = 0 ∧ x 3 = 0 := fun x hx => by
    have := (hV x x).symm.trans (h0 x hx x hx)
    exact ⟨by nlinarith [sq_nonneg (2 * x 3 + x 2)], by nlinarith [sq_nonneg (2 * x 2 + x 3)]⟩
  have hr := (Submodule.prodEquivOfIsCompl M₁ M₂ hc).finrank_eq
  rw [Module.finrank_prod, ← f.finrank_eq, Module.finrank_fin_fun] at hr
  let b := Module.finBasisOfFinrankEq ℤ M₁ (n := 2) (by omega)
  have h2 (i : Fin 4) : (b 1 : Fin 4 → ℤ) i = 0 := by
    have hb := hV (b 0) (b 1)
    rw [h0 _ (b 0).2 _ (b 1).2, (h1 _ (b 0).2).1, (h1 _ (b 0).2).2] at hb
    refine Fintype.linearIndependent_iff.1 b.linearIndependent
      ![(b 1 : Fin 4 → ℤ) i, -(b 0 : Fin 4 → ℤ) i] (Subtype.ext (funext fun j => ?_)) 0
    fin_cases i <;> fin_cases j <;> simp [h1 _ (b 0).2, h1 _ (b 1).2] <;> linarith
  exact b.ne_zero 1 (Subtype.ext (funext h2))

/-- The form on a module of odd rank is not metabolic. -/
theorem not_isMetabolic_one : ¬ IsMetabolic (0 : LinearMap.BilinForm ℤ (Fin 1 → ℤ)) := fun h => by
  simpa using h.even_rank

/-- The trefoil's form is algebraically concordant to itself, not to the form on the zero module
and not to its negative. -/
theorem isAlgebraicallyConcordant_trefoil :
    IsAlgebraicallyConcordant (Matrix.toBilin' (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ))
        (Matrix.toBilin' (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)) ∧
      ¬ IsAlgebraicallyConcordant (Matrix.toBilin' (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ))
        (0 : LinearMap.BilinForm ℤ (Fin 0 → ℤ)) ∧
      ¬ IsAlgebraicallyConcordant (Matrix.toBilin' (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ))
        (-Matrix.toBilin' (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)) := by
  set V := Matrix.toBilin' (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)
  refine ⟨IsAlgebraicallyConcordant.refl V, fun h => not_isMetabolic_trefoil ?_, fun h => ?_⟩
  · exact IsMetabolic.of_isometry h
      (LinearEquiv.ofLinearMap (LinearMap.fst ℤ (Fin 2 → ℤ) (Fin 0 → ℤ))
        (LinearMap.inl ℤ (Fin 2 → ℤ) (Fin 0 → ℤ)) (LinearMap.ext fun x => rfl)
        (LinearMap.ext fun x => Prod.ext rfl (Subsingleton.elim _ _)))
      fun x y => by simp [V]
  · obtain ⟨M₁, M₂, hc, ⟨f⟩, h0⟩ := h
    have hz : M₁ = ⊥ := (Submodule.eq_bot_iff M₁).2 fun p hp => by
      have h1 := h0 p hp p hp
      simp [V, Matrix.toBilin'_apply', dotProduct, mulVec, Fin.sum_univ_two] at h1
      have e : p.1 0 = 0 ∧ p.1 1 = 0 ∧ p.2 0 = 0 ∧ p.2 1 = 0 :=
        ⟨by nlinarith [sq_nonneg (2 * p.1 1 - p.1 0), sq_nonneg (2 * p.2 0 - p.2 1),
            sq_nonneg (p.1 0), sq_nonneg (p.2 1)],
          by nlinarith [sq_nonneg (2 * p.1 0 - p.1 1), sq_nonneg (2 * p.2 0 - p.2 1),
            sq_nonneg (p.1 1), sq_nonneg (p.2 1)],
          by nlinarith [sq_nonneg (2 * p.1 0 - p.1 1), sq_nonneg (2 * p.2 1 - p.2 0),
            sq_nonneg (p.1 1), sq_nonneg (p.2 0)],
          by nlinarith [sq_nonneg (2 * p.1 0 - p.1 1), sq_nonneg (2 * p.2 0 - p.2 1),
            sq_nonneg (p.1 1), sq_nonneg (p.2 1)]⟩
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
        fin_cases i <;> simp [e.1, e.2.1, e.2.2.1, e.2.2.2]
    subst hz
    have h2 : M₂ = ⊥ := (Submodule.eq_bot_iff M₂).2 fun x hx => by
      simpa [Subsingleton.elim (f.symm ⟨x, hx⟩) 0] using
        (congrArg Subtype.val (f.apply_symm_apply ⟨x, hx⟩)).symm
    have h3 := hc.2.eq_top
    rw [h2, bot_sup_eq] at h3
    have h4 : ((![1, 0], 0) : (Fin 2 → ℤ) × (Fin 2 → ℤ)) ∈
        (⊥ : Submodule ℤ ((Fin 2 → ℤ) × (Fin 2 → ℤ))) := h3 ▸ trivial
    simp at h4

/-- Algebraic concordance is symmetric and transitive on abstract Seifert forms. -/
theorem isAlgebraicallyConcordant_symm_trans {a b c : ℕ} {U : LinearMap.BilinForm ℤ (Fin a → ℤ)}
    {V : LinearMap.BilinForm ℤ (Fin b → ℤ)} {W : LinearMap.BilinForm ℤ (Fin c → ℤ)}
    (hU : U.IsSeifertForm) (hV : V.IsSeifertForm) (hW : W.IsSeifertForm) :
    (U.IsAlgebraicallyConcordant V → V.IsAlgebraicallyConcordant U) ∧
      (U.IsAlgebraicallyConcordant V → V.IsAlgebraicallyConcordant W →
        U.IsAlgebraicallyConcordant W) :=
  ⟨fun h => h.symm, fun h h' => h.trans hU hV hW h'⟩

end LinearMap.BilinForm
