import Canon.AlgebraicGeometry.Projective.Lefschetz
import Canon.Lemmas.ComplementaryLemmas.PolynomialCompletion
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Quotient

universe u

open MvPolynomial Module Projectivization
open scoped LinearAlgebra.Projectivization

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X] {n : ℕ}

/-- Changing the basis `f` of `L(D₀)` by a matrix `A` changes the rational map by the projective
linear transformation of `A`.
Catalogue: nt-con-rational-map-associated-to-a-linear-system. -/
theorem linearSystemMap_mulVec (A : Matrix (Fin (n + 1)) (Fin (n + 1)) X.functionField)
    (hA : Function.Injective (Matrix.toLin' A)) (f : Fin (n + 1) → X.functionField) (hf : f ≠ 0)
    (hAf : A.mulVec f ≠ 0) :
    linearSystemMap (A.mulVec f) hAf = Projectivization.map (Matrix.toLin' A) hA
      (linearSystemMap f hf) := by
  rw [linearSystemMap, linearSystemMap, Projectivization.map_mk]
  rfl

/-- Replacing `D₀` by `D₀ + div g` replaces `fᵢ` by `fᵢ / g` and gives the same rational map.
Catalogue: nt-con-rational-map-associated-to-a-linear-system. -/
theorem linearSystemMap_div (f : Fin (n + 1) → X.functionField) (hf : f ≠ 0)
    (g : X.functionField) (hg : g ≠ 0) (hfg : (fun i ↦ f i / g) ≠ 0) :
    linearSystemMap (fun i ↦ f i / g) hfg = linearSystemMap f hf := by
  rw [linearSystemMap, linearSystemMap, mk_eq_mk_iff]
  exact ⟨Units.mk0 g⁻¹ (inv_ne_zero hg), funext fun i ↦ by simp [div_eq_mul_inv, mul_comm]⟩

/-- The rational map `(1 : 0) : X ⇢ ℙ¹` is defined at every point.
Catalogue: nt-con-rational-map-associated-to-a-linear-system. -/
theorem isDefinedAt_linearSystemMap_single (P : X) (h : (Pi.single 0 1 : Fin 2 → _) ≠ 0) :
    IsDefinedAt (linearSystemMap (X := X) (n := 1) (Pi.single 0 1) h) P := by
  refine ⟨Pi.single 0 1, ⟨0, by simp⟩, fun h' ↦ by simpa using congrFun h' 0, ?_⟩
  simp only [linearSystemMap]
  congr 1
  funext i
  fin_cases i <;> simp

end AlgebraicGeometry.Scheme

namespace Projectivization

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- `[v]` lies on the hyperplane `[φ]` iff `φ(v) = 0`.
Catalogue: nt-def-pencil-of-hyperplanes. -/
theorem mk_mem_hyperplane_mk_iff (φ : Dual k V) (hφ : φ ≠ 0) (v : V) (hv : v ≠ 0) :
    mk k v hv ∈ hyperplane (mk k φ hφ) ↔ φ v = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k v hv
  obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep k φ hφ
  simp only [hyperplane, Set.mem_ofPred_eq, ← ha, ← hb, Units.smul_def, LinearMap.smul_apply,
    map_smul, smul_eq_mul, mul_eq_zero, Units.ne_zero, false_or]

/-- The axis of a pencil has codimension 2.
Catalogue: nt-def-pencil-of-hyperplanes. -/
theorem Pencil.finrank_axis_add_two [FiniteDimensional k V] (D : Pencil k V) :
    finrank k D.axis + 2 = finrank k V := by
  rw [← D.finrank_forms, add_comm]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq D.forms

/-- The hyperplanes of a pencil are exactly those containing its axis.
Catalogue: nt-def-pencil-of-hyperplanes. -/
theorem Pencil.mem_forms_iff [FiniteDimensional k V] (D : Pencil k V) (φ : Dual k V) :
    φ ∈ D.forms ↔ ∀ v ∈ D.axis, φ v = 0 := by
  have h := Subspace.dualCoannihilator_dualAnnihilator_eq (W := D.forms)
  refine ⟨fun hφ v hv ↦ (Submodule.mem_dualCoannihilator v).mp hv φ hφ, fun hφ ↦ ?_⟩
  rw [← h]
  exact (Submodule.mem_dualAnnihilator φ).mpr hφ

/-- There is no pencil of hyperplanes when `dim V < 2`: `ℙ(V)` is a point or empty.
Catalogue: nt-def-pencil-of-hyperplanes. -/
theorem Pencil.isEmpty [FiniteDimensional k V] (h : finrank k V < 2) : IsEmpty (Pencil k V) := by
  refine ⟨fun D ↦ ?_⟩
  have hle := Submodule.finrank_le D.forms
  rw [D.finrank_forms, Subspace.dual_finrank_eq] at hle
  omega

private theorem eval_smul_monomial (a : k) {σ : Type*} (v : σ → k) (s : σ →₀ ℕ) :
    eval (a • v) (monomial s 1) = a ^ s.degree * eval v (monomial s 1) := by
  simp only [eval_monomial, one_mul, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

/-- The Veronese map may be computed on any representative: `i_r[v] = [(v^s)_{|s| = r}]`.
Catalogue: nt-con-veronese-embedding. -/
theorem veronese_mk {σ : Type*} (r : ℕ) (v : σ → k) (hv : v ≠ 0)
    (hw : (fun s : {s : σ →₀ ℕ // s.degree = r} ↦ eval v (monomial s.1 1)) ≠ 0) :
    veronese r (mk k v hv) =
      mk k (fun s : {s : σ →₀ ℕ // s.degree = r} ↦ eval v (monomial s.1 1)) hw := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k v hv
  rw [veronese, mk_eq_mk_iff]
  refine ⟨a ^ r, funext fun s ↦ ?_⟩
  rw [← ha, Pi.smul_apply, Units.smul_def, Units.smul_def, eval_smul_monomial, s.2]
  simp

private theorem monomial_eq_X_mul_X :
    (monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) : MvPolynomial (Fin 2) ℚ) =
      X 0 * X 1 := by
  rw [X, X, monomial_mul, one_mul]

/-- Catalogue: nt-con-veronese-embedding. -/
theorem veronese_two_ne (h₁ : (![1, 1] : Fin 2 → ℚ) ≠ 0) (h₂ : (![1, -1] : Fin 2 → ℚ) ≠ 0) :
    veronese 2 (mk ℚ ![1, 1] h₁) ≠ veronese 2 (mk ℚ ![1, -1] h₂) := by
  have hne : ∀ v : Fin 2 → ℚ, v 0 = 1 →
      (fun s : {s : Fin 2 →₀ ℕ // s.degree = 2} ↦ eval v (monomial s.1 1)) ≠ 0 := fun v hv h ↦ by
    simpa [← X_pow_eq_monomial, hv] using congrFun h ⟨Finsupp.single 0 2, by simp⟩
  rw [veronese_mk 2 _ _ (hne _ rfl), veronese_mk 2 _ _ (hne _ rfl)]
  intro h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff ℚ _ _ _ _).mp h
  have h0 := congrFun ha ⟨Finsupp.single 0 2, by simp⟩
  have h1 := congrFun ha ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]⟩
  simp [← X_pow_eq_monomial] at h0
  simp [monomial_eq_X_mul_X, h0] at h1
  norm_num at h1

/-- The Veronese map of degree 0 is constant (onto the single point of `ℙ⁰`).
Catalogue: nt-con-veronese-embedding. -/
theorem veronese_zero {σ : Type*} (x y : ℙ k (σ → k)) : veronese 0 x = veronese 0 y := by
  rw [veronese, veronese, mk_eq_mk_iff]
  refine ⟨1, funext fun s ↦ ?_⟩
  have : s.1 = 0 := (Finsupp.degree_eq_zero_iff _).mp s.2
  simp [this]

end Projectivization

namespace MvPolynomial

variable {k : Type*} [Field k]

/-- The pair of points `T₀T₁ = 0` is a nonsingular hypersurface of `ℙ¹`.
Catalogue: nt-def-smooth-hypersurface. -/
theorem isSmoothHypersurface_X_mul_X [IsAlgClosed k] :
    (X 0 * X 1 : MvPolynomial (Fin 2) k).IsSmoothHypersurface := by
  refine ⟨⟨2, two_pos, (isHomogeneous_X (R := k) 0).mul (isHomogeneous_X (R := k) 1)⟩,
    fun v hv ⟨_, hd⟩ ↦ hv ?_⟩
  have h0 := hd 0
  have h1 := hd 1
  simp [Derivation.leibniz, pderiv_X] at h0 h1
  funext i
  fin_cases i <;> simp [h0, h1]

/-- A nonzero constant does not define a hypersurface (it has degree 0).
Catalogue: nt-def-smooth-hypersurface. -/
theorem not_isSmoothHypersurface_one [IsAlgClosed k] :
    ¬ (1 : MvPolynomial (Fin 2) k).IsSmoothHypersurface := by
  rintro ⟨⟨d, hd, h⟩, -⟩
  have := h.coeff_eq_zero (d := 0) (by simp; omega)
  simp at this

/-- The double line `T₀² = 0` is singular, at the point `[0 : 1]` outside the chart `T₀ ≠ 0`.
Catalogue: nt-def-smooth-hypersurface. -/
theorem not_isSmoothHypersurface_X_sq [IsAlgClosed k] :
    ¬ (X 0 ^ 2 : MvPolynomial (Fin 2) k).IsSmoothHypersurface := by
  rintro ⟨-, h⟩
  exact h ![0, 1] (fun h ↦ by simpa using congrFun h 1)
    ⟨by simp, fun i ↦ by simp [Derivation.leibniz_pow]⟩

private theorem ringKrullDim_mvPolynomial_fin :
    ∀ n : ℕ, ringKrullDim (MvPolynomial (Fin n) k) = n
  | 0 => by simp [ringKrullDim_eq_zero_of_field]
  | n + 1 => by
    rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.finSuccEquiv k n).toRingEquiv,
      Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_mvPolynomial_fin n]
    norm_cast

/-- `ℙᴺ` itself is a complete intersection, cut out by no equation.
Catalogue: nt-def-complete-intersection-2. -/
theorem isCompleteIntersection_bot (N : ℕ) :
    IsCompleteIntersection (⊥ : Ideal (MvPolynomial (Fin (N + 1)) k)) := by
  refine ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), ringKrullDim_mvPolynomial_fin]
  simp

/-- A complete intersection in `ℙᴺ` is cut out by at most `N + 1` hypersurfaces.
Catalogue: nt-def-complete-intersection-2. -/
theorem IsCompleteIntersection.exists_card_le {N : ℕ} {𝔞 : Ideal (MvPolynomial (Fin (N + 1)) k)}
    (h : IsCompleteIntersection 𝔞) :
    ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin (N + 1)) k),
      r ≤ N + 1 ∧ 𝔞 = Ideal.span (Set.range f) := by
  obtain ⟨r, f, hdeg, rfl, hdim⟩ := h
  refine ⟨r, f, ?_, rfl⟩
  have hne : Ideal.span (Set.range f) ≠ ⊤ := by
    intro htop
    have hle : Ideal.span (Set.range f) ≤
        RingHom.ker (constantCoeff : MvPolynomial (Fin (N + 1)) k →+* k) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨d, hd, hfd⟩ := hdeg i
      rw [SetLike.mem_coe, RingHom.mem_ker, constantCoeff_eq]
      exact hfd.coeff_eq_zero (by simp; omega)
    have := hle (htop ▸ Submodule.mem_top : (1 : MvPolynomial (Fin (N + 1)) k) ∈ _)
    simp at this
  have := Ideal.Quotient.nontrivial_iff.mpr hne
  have h0 := ringKrullDim_nonneg_of_nontrivial (R := MvPolynomial (Fin (N + 1)) k ⧸
    Ideal.span (Set.range f))
  have : (r : WithBot ℕ∞) ≤ ((N + 1 : ℕ) : WithBot ℕ∞) := by
    calc (r : WithBot ℕ∞) = 0 + r := (zero_add _).symm
      _ ≤ ringKrullDim _ + r := add_le_add h0 le_rfl
      _ = ((N + 1 : ℕ) : WithBot ℕ∞) := by rw [hdim]; norm_cast
  exact_mod_cast this

/-- `ℙᴺ` itself is a smooth complete intersection, cut out by no equation (`r = 0`).
Catalogue: nt-def-complete-intersection-2. -/
theorem isSmoothCompleteIntersection_bot [IsAlgClosed k] (N : ℕ) :
    IsSmoothCompleteIntersection (⊥ : Ideal (MvPolynomial (Fin (N + 1)) k)) := by
  refine ⟨0, Fin.elim0, ⟨fun i ↦ i.elim0, by simp, ?_⟩,
    fun _ _ _ _ _ ↦ linearIndependent_empty_type⟩
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), ringKrullDim_mvPolynomial_fin]
  simp

private theorem ringKrullDim_quot_X_zero (N : ℕ) :
    ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸
      Ideal.span {(X 0 : MvPolynomial (Fin (N + 1)) k)}) = N := by
  let e := (MvPolynomial.finSuccEquiv k N).toRingEquiv
  have hmap : (Ideal.span {(X 0 : MvPolynomial (Fin (N + 1)) k)}).map e =
      Ideal.span {Polynomial.X - Polynomial.C 0} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp [e, MvPolynomial.finSuccEquiv_X_zero]
  rw [ringKrullDim_eq_of_ringEquiv ((Ideal.quotientEquiv _ _ e hmap.symm).trans
    (Polynomial.quotientSpanXSubCAlgEquiv (0 : MvPolynomial (Fin N) k)).toRingEquiv),
    ringKrullDim_mvPolynomial_fin]

/-- The hyperplane `V₊(T₀) ⊆ ℙᴺ`, a nonsingular hypersurface, is a smooth complete intersection
(`r = 1`).
Catalogue: nt-def-complete-intersection-2. -/
theorem isSmoothCompleteIntersection_span_X_zero [IsAlgClosed k] (N : ℕ) :
    IsSmoothCompleteIntersection (Ideal.span {(X 0 : MvPolynomial (Fin (N + 1)) k)}) := by
  refine ⟨1, fun _ ↦ X 0, ⟨fun _ ↦ ⟨1, one_pos, isHomogeneous_X k 0⟩, by simp, ?_⟩, ?_⟩
  · rw [ringKrullDim_quot_X_zero]; norm_cast
  · intro j _ v _ _
    rcases Nat.lt_or_ge 0 j with hj | hj
    · have : Subsingleton {i : Fin 1 // i.1 < j} := inferInstance
      refine (linearIndependent_subsingleton_index_iff _).mpr fun i h ↦ ?_
      have := congrFun h 0
      simp [pderiv_X] at this
    · have : IsEmpty {i : Fin 1 // i.1 < j} := ⟨fun i ↦ by omega⟩
      exact linearIndependent_empty_type

/-- The hyperplane `V₊(T₀) ⊆ ℙᴺ` is a complete intersection (`r = 1`): the complete-intersection
part of `isSmoothCompleteIntersection_span_X_zero`.
Catalogue: nt-def-complete-intersection-2. -/
theorem isCompleteIntersection_span_X_zero [IsAlgClosed k] (N : ℕ) :
    IsCompleteIntersection (Ideal.span {(X 0 : MvPolynomial (Fin (N + 1)) k)}) :=
  let ⟨r, f, h, _⟩ := isSmoothCompleteIntersection_span_X_zero (k := k) N
  ⟨r, f, h⟩

/-- The double point `T₀² = 0` of `ℙ¹` is not a smooth complete intersection: every equation has
zero gradient at `[0 : 1]`.
Catalogue: nt-def-complete-intersection-2. -/
theorem not_isSmoothCompleteIntersection_X_sq [IsAlgClosed k] :
    ¬ IsSmoothCompleteIntersection (Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 2) k)}) := by
  rintro ⟨r, f, ⟨-, h𝔞, -⟩, hjac⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : (X 0 ^ 2 : MvPolynomial (Fin 2) k) ∈ Ideal.span (Set.range f) :=
      h𝔞 ▸ Ideal.mem_span_singleton_self _
    simp [Set.range_eq_empty] at this
  · have hz : ∀ i : Fin r, eval ![0, 1] (f i) = 0 ∧ ∀ l, eval ![0, 1] (pderiv l (f i)) = 0 := by
      intro i
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (h𝔞 ▸ Ideal.subset_span ⟨i, rfl⟩ :
        f i ∈ Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 2) k)})
      rw [← hg]
      simp [Derivation.leibniz, Derivation.leibniz_pow]
    have hli := hjac 1 hr ![0, 1] (fun h ↦ by simpa using congrFun h 1) fun i _ ↦ (hz i).1
    exact hli.ne_zero ⟨⟨0, hr⟩, Nat.zero_lt_one⟩ (funext fun l ↦ (hz _).2 l)

/-- The tangent space of `ℙ^σ` (the zero ideal) is everything.
Catalogue: nt-con-dual-variety-of-a-projective-variety. -/
theorem coneTangentSpace_bot {σ : Type*} [Fintype σ] (v : σ → k) :
    coneTangentSpace (⊥ : Ideal (MvPolynomial σ k)) v = ⊤ := by
  refine eq_top_iff.mpr fun w _ ↦ ?_
  simp only [coneTangentSpace, Submodule.mem_iInf, Ideal.mem_bot]
  rintro f rfl
  simp

/-- The tangent space of the hyperplane `Tᵢ = 0` lies in `{wᵢ = 0}`.
Catalogue: nt-con-dual-variety-of-a-projective-variety. -/
theorem coneTangentSpace_span_X_le {σ : Type*} [Fintype σ] [DecidableEq σ] (i : σ) (v : σ → k) :
    coneTangentSpace (Ideal.span {(X i : MvPolynomial σ k)}) v ≤
      LinearMap.ker (LinearMap.proj i : (σ → k) →ₗ[k] k) := by
  intro w hw
  have := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hw (X i))
    (Ideal.mem_span_singleton_self _)
  rw [LinearMap.mem_ker, LinearMap.sum_apply, Finset.sum_eq_single i
    (fun j _ hj ↦ by simp [pderiv_X, hj.symm]) (by simp)] at this
  simpa using this

/-- The dual variety of `ℙᴺ` is empty.
Catalogue: nt-con-dual-variety-of-a-projective-variety. -/
theorem dualVariety_bot [IsAlgClosed k] {σ : Type*} [Fintype σ] :
    dualVariety (⊥ : Ideal (MvPolynomial σ k)) = ∅ := by
  ext H
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨x, H'⟩, ⟨-, hT⟩, rfl⟩
  rw [coneTangentSpace_bot, top_le_iff, LinearMap.ker_eq_top] at hT
  exact H'.rep_nonzero hT

private theorem proj_ne_zero (i : Fin 3) : (LinearMap.proj i : Dual k (Fin 3 → k)) ≠ 0 :=
  fun h ↦ by simpa using LinearMap.congr_fun h (Pi.single i 1)

private theorem rep_mk_apply_eq_zero {v : Fin 3 → k} (hv : v ≠ 0) (h0 : v 0 = 0) :
    (mk k v hv).rep 0 = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k v hv
  rw [← ha]
  simp [h0]

private theorem mem_span_X_zero_of {x : Fin 3 → k} (h0 : x 0 = 0) :
    ∀ f ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k)}, eval x f = 0 := by
  intro f hf
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  simp [h0]

/-- Every point `[v]` of the line `X = V₊(T₀) ⊆ ℙ²` is on the incidence variety with `[T₀]`.
Catalogue: nt-con-dual-variety-of-a-projective-variety. -/
theorem mk_mem_incidenceVariety_span_X_zero [IsAlgClosed k] (v : Fin 3 → k) (hv : v ≠ 0)
    (h0 : v 0 = 0) :
    (mk k v hv, mk k (LinearMap.proj 0) (proj_ne_zero 0)) ∈
      incidenceVariety (Ideal.span {(X 0 : MvPolynomial (Fin 3) k)}) := by
  refine ⟨mem_span_X_zero_of (rep_mk_apply_eq_zero hv h0), fun w hw ↦ ?_⟩
  have hw0 : w 0 = 0 := by simpa using coneTangentSpace_span_X_le 0 _ hw
  obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep k (LinearMap.proj 0 : Dual k (Fin 3 → k)) (proj_ne_zero 0)
  rw [LinearMap.mem_ker, ← hb]
  simp [Units.smul_def, hw0]

/-- The hyperplane `T₀ = 0` is tangent to the line `X = V₊(T₀) ⊆ ℙ²`: `[T₀] ∈ X^`.
Catalogue: nt-con-dual-variety-of-a-projective-variety. -/
theorem mk_proj_zero_mem_dualVariety [IsAlgClosed k] :
    mk k (LinearMap.proj 0) (proj_ne_zero 0) ∈
      dualVariety (Ideal.span {(X 0 : MvPolynomial (Fin 3) k)}) :=
  ⟨_, mk_mem_incidenceVariety_span_X_zero ![0, 1, 0] (fun h ↦ by simpa using congrFun h 1)
    (by simp), rfl⟩

/-- The hyperplane `T₁ = 0` is transversal to the line `X = V₊(T₀) ⊆ ℙ²`: `[T₁] ∉ X^`, although
it meets `X` at `[0 : 0 : 1]`.
Catalogue: nt-con-dual-variety-of-a-projective-variety. -/
theorem mk_proj_one_notMem_dualVariety [IsAlgClosed k] :
    mk k (LinearMap.proj 1) (proj_ne_zero 1) ∉
      dualVariety (Ideal.span {(X 0 : MvPolynomial (Fin 3) k)}) := by
  rintro ⟨⟨x, H⟩, ⟨hx, hT⟩, rfl⟩
  have h0 : x.rep 0 = 0 := by simpa using hx (X 0) (Ideal.mem_span_singleton_self _)
  have hmem : (Pi.single 1 1 : Fin 3 → k) ∈
      coneTangentSpace (Ideal.span {(X 0 : MvPolynomial (Fin 3) k)}) x.rep := by
    simp only [coneTangentSpace, Submodule.mem_iInf]
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    simp [Fin.sum_univ_three, h0, Derivation.leibniz, pderiv_X, Pi.single_apply]
  have := hT hmem
  obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep k (LinearMap.proj 1 : Dual k (Fin 3 → k)) (proj_ne_zero 1)
  rw [LinearMap.mem_ker, ← hb] at this
  simp [Units.smul_def] at this

end MvPolynomial

namespace Ideal

variable {k : Type*} [Field k]

private theorem coeff_mul_coe_eq_zero {d : ℕ} {Q : MvPolynomial (Fin (d + 1)) k}
    (hQ : Q.IsHomogeneous 2) (g : MvPowerSeries (Fin (d + 1)) k) (n : Fin (d + 1) →₀ ℕ)
    (hn : n.degree < 2) : MvPowerSeries.coeff n (g * (Q : MvPowerSeries (Fin (d + 1)) k)) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [MvPolynomial.coeff_coe, hQ.coeff_eq_zero, mul_zero]
  have := congrArg (fun m ↦ Finsupp.degree m) (Finset.mem_antidiagonal.mp hp)
  simp only [map_add] at this
  omega

/-- A point off the scheme (the unit ideal: empty completion) is not an ordinary double point.
Catalogue: nt-def-ordinary-double-point. -/
theorem not_isOrdinaryDoublePoint_top [IsAlgClosed k] {R : Type*} [CommRing R] [Algebra k R] :
    ¬ (⊤ : Ideal R).IsOrdinaryDoublePoint k := by
  rintro ⟨d, Q, hQ, -, ⟨e⟩⟩
  have hsub : ∀ a b : AdicCompletion (⊤ : Ideal R) R, a = b := fun a b ↦
    AdicCompletion.ext fun n ↦ by
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (a.val n)
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (b.val n)
      rw [← hx, ← hy, Submodule.Quotient.eq, Ideal.top_pow, Submodule.top_smul]
      exact Submodule.mem_top
  have h1 : (1 : MvPowerSeries (Fin (d + 1)) k) ∈
      Ideal.span {(Q : MvPowerSeries (Fin (d + 1)) k)} :=
    Ideal.Quotient.eq_zero_iff_mem.mp (e.symm.injective (hsub _ _))
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp h1
  have := congrArg (MvPowerSeries.coeff 0) hg
  rw [coeff_mul_coe_eq_zero hQ g 0 (by simp)] at this
  simp at this

/-- A reduced point (the field `k` at its zero ideal) is not an ordinary double point:
`k⟦T₀, …, T_d⟧/(Q)` has `k`-dimension at least 2.
Catalogue: nt-def-ordinary-double-point. -/
theorem not_isOrdinaryDoublePoint_bot_self [IsAlgClosed k] :
    ¬ (⊥ : Ideal k).IsOrdinaryDoublePoint k := by
  rintro ⟨d, Q, hQ, -, ⟨e⟩⟩
  let q := Ideal.Quotient.mkₐ k (Ideal.span {(Q : MvPowerSeries (Fin (d + 1)) k)})
  have hli : LinearIndependent k ![q 1, q (MvPowerSeries.X 0)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [← map_smul, ← map_smul, ← map_add, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem] at hst
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hst
    have h0 := congrArg (MvPowerSeries.coeff 0) hg
    have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) hg
    rw [coeff_mul_coe_eq_zero hQ g 0 (by simp)] at h0
    rw [coeff_mul_coe_eq_zero hQ g (Finsupp.single 0 1) (by simp)] at h1
    simp [MvPowerSeries.coeff_X, MvPowerSeries.coeff_one] at h0 h1
    exact ⟨by rw [h0], by rw [h1]⟩
  have hli' := hli.map' e.symm.toLinearEquiv.toLinearMap e.symm.toLinearEquiv.ker
  have : Module.Finite k (AdicCompletion (⊥ : Ideal k) k) :=
    Module.Finite.equiv (AdicCompletion.ofLinearEquiv (I := (⊥ : Ideal k)) (M := k))
  have := hli'.fintype_card_le_finrank
  rw [← (AdicCompletion.ofLinearEquiv (I := (⊥ : Ideal k)) (M := k)).finrank_eq,
    Module.finrank_self] at this
  simp at this

/-- The node `T₀T₁ = 0` of the complete ring `k⟦T₀, T₁⟧/(T₀T₁)`, at its zero ideal (the ring is
its own completion), is an ordinary double point.
Catalogue: nt-def-ordinary-double-point. -/
theorem isOrdinaryDoublePoint_bot_X_mul_X [IsAlgClosed k] :
    (⊥ : Ideal (MvPowerSeries (Fin 2) k ⧸ Ideal.span
      {((X 0 * X 1 : MvPolynomial (Fin 2) k) : MvPowerSeries (Fin 2) k)})).IsOrdinaryDoublePoint
        k :=
  ⟨1, X 0 * X 1, (isHomogeneous_X k 0).mul (isHomogeneous_X k 1),
    MvPolynomial.isSmoothHypersurface_X_mul_X,
    ⟨((AdicCompletion.ofAlgEquiv ⊥).restrictScalars k).symm⟩⟩

end Ideal

namespace Projectivization.Pencil

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- `ℙᴺ` itself is a nonsingular projective variety.
Catalogue: nt-def-lefschetz-pencil. -/
theorem _root_.ComplementaryLemmas.isNonsingularVariety_bot (N : ℕ) :
    ComplementaryLemmas.IsNonsingularVariety (⊥ : Ideal (MvPolynomial (Fin (N + 1)) k)) := by
  refine ⟨Ideal.isPrime_bot.isRadical, fun f hf d ↦ ?_,
    ⟨Projectivization.mk k (Pi.single 0 1) ?_, ?_⟩, fun x _ ↦ ?_⟩
  · rw [Ideal.mem_bot.mp hf, map_zero]
    exact Ideal.zero_mem _
  · exact fun h ↦ by simpa using congrFun h 0
  · intro f hf
    rw [Ideal.mem_bot.mp hf, map_zero]
  · rw [MvPolynomial.coneTangentSpace_bot, finrank_top, Module.finrank_fin_fun,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp

/-- The cuspidal cubic `T₁²T₂ = T₀³` is not a nonsingular variety: at the cusp `[0 : 0 : 1]` its
tangent space is the whole plane.
Catalogue: nt-def-lefschetz-pencil. -/
theorem _root_.ComplementaryLemmas.not_isNonsingularVariety_cuspidalCubic :
    ¬ ComplementaryLemmas.IsNonsingularVariety
      (Ideal.span {(X 1 ^ 2 * X 2 - X 0 ^ 3 : MvPolynomial (Fin 3) k)}) := by
  rintro ⟨-, -, -, h⟩
  have hv : (Pi.single 2 1 : Fin 3 → k) ≠ 0 := fun h ↦ by simpa using congrFun h 2
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k (Pi.single 2 1 : Fin 3 → k) hv
  have h0 : (Projectivization.mk k (Pi.single 2 1 : Fin 3 → k) hv).rep 0 = 0 := by simp [← ha]
  have h1 : (Projectivization.mk k (Pi.single 2 1 : Fin 3 → k) hv).rep 1 = 0 := by simp [← ha]
  have hT : MvPolynomial.coneTangentSpace
      (Ideal.span {(X 1 ^ 2 * X 2 - X 0 ^ 3 : MvPolynomial (Fin 3) k)})
      (Projectivization.mk k (Pi.single 2 1 : Fin 3 → k) hv).rep = ⊤ := by
    refine eq_top_iff.mpr fun w _ ↦ ?_
    simp only [MvPolynomial.coneTangentSpace, Submodule.mem_iInf]
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    simp [h0, h1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  have hdim := h (Projectivization.mk k (Pi.single 2 1 : Fin 3 → k) hv) fun f hf ↦ by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    simp [h0, h1]
  have hne : (X 1 ^ 2 * X 2 - X 0 ^ 3 : MvPolynomial (Fin 3) k) ≠ 0 := fun h ↦ by
    simpa using congrArg (eval ![0, 1, 1]) h
  have hle := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hne)
  rw [← hdim, hT, finrank_top, Module.finrank_fin_fun,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at hle
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at hle
  exact absurd hle (by norm_cast)

/-- Every pencil is a Lefschetz pencil for `ℙᴺ` itself: its hyperplane sections are hyperplanes.
Catalogue: nt-def-lefschetz-pencil. -/
theorem isLefschetz_bot {N : ℕ} (D : Pencil k (Fin (N + 1) → k)) : D.IsLefschetz ⊥ := by
  refine ⟨ComplementaryLemmas.isNonsingularVariety_bot N, fun x _ _ ↦ ?_,
    by simp [MvPolynomial.dualVariety_bot], ?_⟩
  · rw [MvPolynomial.coneTangentSpace_bot, top_inf_eq, finrank_top, D.finrank_axis_add_two]
  · intro H _ x y hx
    obtain ⟨-, hT⟩ := hx
    rw [MvPolynomial.coneTangentSpace_bot, top_le_iff, LinearMap.ker_eq_top] at hT
    exact absurd hT H.rep_nonzero

/-- No pencil is a Lefschetz pencil for the cuspidal cubic `T₁²T₂ = T₀³`, not even that of the lines
through the cusp: the cubic is singular, and so are its sections by these lines.
Catalogue: nt-def-lefschetz-pencil. -/
theorem not_isLefschetz_cuspidalCubic (D : Pencil k (Fin 3 → k)) :
    ¬ D.IsLefschetz (Ideal.span {(X 1 ^ 2 * X 2 - X 0 ^ 3 : MvPolynomial (Fin 3) k)}) :=
  fun h ↦ ComplementaryLemmas.not_isNonsingularVariety_cuspidalCubic h.1

/-- The pencil `⟨T₀, T₁⟩` of `ℙ²`.
Catalogue: nt-def-lefschetz-pencil. -/
noncomputable def pencilT₀T₁ (k : Type*) [Field k] : Pencil k (Fin 3 → k) where
  forms := Submodule.span k (Set.range ![(LinearMap.proj 0 : Dual k (Fin 3 → k)), LinearMap.proj 1])
  finrank_forms := by
    have hli : LinearIndependent k
        ![(LinearMap.proj 0 : Dual k (Fin 3 → k)), LinearMap.proj 1] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h0 := LinearMap.congr_fun hst (Pi.single 0 1)
      have h1 := LinearMap.congr_fun hst (Pi.single 1 1)
      simp at h0 h1
      exact ⟨h0, h1⟩
    rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- The pencil `⟨T₀, T₁⟩` is not a Lefschetz pencil for the line `X = V₊(T₀) ⊆ ℙ²`. In the
source's sense (a) fails: the axis point `[0 : 0 : 1]` lies on `X`, and there the axis does not cut
`X` transversally (`X ∩ H₀ = X` itself is a nonsingular line). In the tangency reading of (c) the
member `T₀` is also tangent to `X` at two points, `[0 : 1 : 0]` and `[0 : 0 : 1]`; the proof uses
this.
Catalogue: nt-def-lefschetz-pencil. -/
theorem not_isLefschetz_pencilT₀T₁ :
    ¬ (pencilT₀T₁ k).IsLefschetz (Ideal.span {(X 0 : MvPolynomial (Fin 3) k)}) := by
  rintro ⟨-, -, -, hc⟩
  have hp : ∀ i : Fin 3, (LinearMap.proj i : Dual k (Fin 3 → k)) ≠ 0 := fun i h ↦ by
    simpa using LinearMap.congr_fun h (Pi.single i 1)
  have hH : (Projectivization.mk k (LinearMap.proj 0 : Dual k (Fin 3 → k)) (hp 0)).rep ∈
      (pencilT₀T₁ k).forms := by
    obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep k (LinearMap.proj 0 : Dual k (Fin 3 → k)) (hp 0)
    rw [← hb, Units.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hx := MvPolynomial.mk_mem_incidenceVariety_span_X_zero ![(0 : k), 1, 0]
    (fun h ↦ by simpa using congrFun h 1) (by simp)
  have hy := MvPolynomial.mk_mem_incidenceVariety_span_X_zero ![(0 : k), 0, 1]
    (fun h ↦ by simpa using congrFun h 2) (by simp)
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff k _ _ _ _).mp (hc _ hH _ _ hx hy).1
  have := congrFun ha 1
  simp at this

end Projectivization.Pencil

namespace ComplementaryLemmas.LefschetzQuadric

variable (k : Type*) [Field k]

/-- The equation of the quadric surface. -/
noncomputable def quadricForm : MvPolynomial (Fin 4) k := X 0 * X 3 - X 1 * X 2

/-- The homogeneous ideal of the quadric surface. -/
noncomputable def quadricIdeal : Ideal (MvPolynomial (Fin 4) k) := Ideal.span {quadricForm k}

/-- The equation is a quadratic form. -/
theorem isHomogeneous_quadricForm : (quadricForm k).IsHomogeneous 2 :=
  ((isHomogeneous_X k 0).mul (isHomogeneous_X k 3)).sub
    ((isHomogeneous_X k 1).mul (isHomogeneous_X k 2))

/-- The equation is irreducible. -/
theorem irreducible_quadricForm : Irreducible (quadricForm k) := by
  have h := irreducible_mul_X_add (X 3 : MvPolynomial (Fin 4) k) (-(X 1 * X 2)) 0 (X_ne_zero 3)
    (by simp [vars_X]) (by
      intro h
      have := vars_mul _ _
        (by simpa using h : (0 : Fin 4) ∈ (X 1 * X 2 : MvPolynomial (Fin 4) k).vars)
      simp [vars_X] at this) ?_
  · convert h using 1
    rw [quadricForm]; ring
  · rw [(X_prime (R := k)).irreducible.isRelPrime_iff_not_dvd, dvd_neg]
    rintro ⟨p, hp⟩
    simpa using congrArg (eval ![0, 1, 1, 0]) hp

/-- The ideal of the quadric surface is prime. -/
theorem isPrime_quadricIdeal : (quadricIdeal k).IsPrime :=
  (Ideal.span_singleton_prime (irreducible_quadricForm k).ne_zero).2
    (irreducible_quadricForm k).prime

/-- The ideal of the quadric surface is homogeneous. -/
theorem homogeneousComponent_mem_quadricIdeal {f : MvPolynomial (Fin 4) k}
    (hf : f ∈ quadricIdeal k) (d : ℕ) : homogeneousComponent d f ∈ quadricIdeal k := by
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  rw [← sum_homogeneousComponent g, Finset.sum_mul, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [homogeneousComponent_of_mem (n := i + 2)
    ((homogeneousComponent_isHomogeneous i g).mul (isHomogeneous_quadricForm k))]
  split_ifs
  · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · exact Ideal.zero_mem _

/-- The affine cone over the quadric surface has dimension 3. -/
theorem ringKrullDim_quadric : ringKrullDim (MvPolynomial (Fin 4) k ⧸ quadricIdeal k) = 3 := by
  have := isPrime_quadricIdeal k
  apply le_antisymm
  · have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero (irreducible_quadricForm k).ne_zero)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h
    rw [← ENat.WithBot.add_le_add_one_right_iff]
    refine h.trans (le_of_eq ?_)
    norm_num
  · let f : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![0, 0, X 0, X 1]
    have hf : Function.Surjective f := by
      intro p
      refine ⟨rename ![2, 3] p, ?_⟩
      rw [aeval_rename]
      convert aeval_X_left_apply p
      ext i
      fin_cases i <;> rfl
    have hq : ∀ a ∈ quadricIdeal k, f a = 0 := by
      intro a ha
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp [f, quadricForm]
    have h := ringKrullDim_succ_le_of_surjective
      (Ideal.Quotient.lift (quadricIdeal k) f.toRingHom hq)
      (Ideal.Quotient.lift_surjective_of_surjective _ hq hf)
      (r := Ideal.Quotient.mk _ (X 0)) (mem_nonZeroDivisors_of_ne_zero ?_) ?_
    · rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h
      refine (le_of_eq ?_).trans h
      norm_num
    · intro h
      rw [Ideal.Quotient.eq_zero_iff_mem, quadricIdeal, Ideal.mem_span_singleton'] at h
      obtain ⟨p, hp⟩ := h
      simpa [quadricForm] using congrArg (eval ![1, 1, 0, 0]) hp
    · simp [f]

variable {k}

/-- The gradient of the equation at a point, a linear form. -/
noncomputable def gradient (v : Fin 4 → k) : Dual k (Fin 4 → k) :=
  v 3 • LinearMap.proj 0 - v 2 • LinearMap.proj 1 - v 1 • LinearMap.proj 2 + v 0 • LinearMap.proj 3

/-- The value of the gradient. -/
theorem gradient_apply (v w : Fin 4 → k) :
    gradient v w = v 3 * w 0 - v 2 * w 1 - v 1 * w 2 + v 0 * w 3 := by
  simp [gradient]

/-- The gradient determines the point: the quadratic form is nondegenerate. -/
theorem gradient_injective : Function.Injective (gradient (k := k)) := by
  intro v w h
  have h' (i : Fin 4) : gradient v (Pi.single i 1) = gradient w (Pi.single i 1) := by rw [h]
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  have h3 := h' 3
  simp [gradient_apply] at h0 h1 h2 h3
  ext i
  fin_cases i <;> assumption

/-- The gradient vanishes only at the origin. -/
theorem gradient_ne_zero {v : Fin 4 → k} (hv : v ≠ 0) : gradient v ≠ 0 := by
  intro h
  exact hv (gradient_injective (h.trans (by ext; simp [gradient_apply])))

/-- The tangent space of the cone over the quadric surface is the kernel of the gradient. -/
theorem coneTangentSpace_quadricIdeal {v : Fin 4 → k} (hv : eval v (quadricForm k) = 0) :
    coneTangentSpace (quadricIdeal k) v = LinearMap.ker (gradient v) := by
  have key (f : MvPolynomial (Fin 4) k) (w : Fin 4 → k) :
      (∑ i, eval v (pderiv i (f * quadricForm k)) •
        (LinearMap.proj i : (Fin 4 → k) →ₗ[k] k)) w = eval v f * gradient v w := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hv, zero_mul, add_zero]
    simp [Fin.sum_univ_four, quadricForm, pderiv_X, gradient_apply]
    ring
  apply le_antisymm
  · intro w hw
    rw [coneTangentSpace, Submodule.mem_iInf] at hw
    have := hw (1 * quadricForm k)
    rw [Submodule.mem_iInf] at this
    have := this (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    rw [LinearMap.mem_ker, key] at this
    simpa using this
  · intro w hw
    rw [coneTangentSpace, Submodule.mem_iInf]
    intro f
    rw [Submodule.mem_iInf]
    intro hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    rw [LinearMap.mem_ker, key, LinearMap.mem_ker.1 hw, mul_zero]

/-- The cone over the quadric surface has tangent spaces of dimension 3 off the origin. -/
theorem finrank_coneTangentSpace {v : Fin 4 → k} (hv : eval v (quadricForm k) = 0) (h0 : v ≠ 0) :
    finrank k (coneTangentSpace (quadricIdeal k) v) = 3 := by
  rw [coneTangentSpace_quadricIdeal hv]
  have := Module.Dual.finrank_ker_add_one_of_ne_zero (gradient_ne_zero h0)
  simpa using this

/-- The linear forms `X₀` and `X₃` are linearly independent. -/
theorem linearIndependent_proj : LinearIndependent k
    ![(LinearMap.proj 0 : (Fin 4 → k) →ₗ[k] k), (LinearMap.proj 3 : (Fin 4 → k) →ₗ[k] k)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun φ : (Fin 4 → k) →ₗ[k] k => φ (Pi.single 0 1)) h
  have h3 := congrArg (fun φ : (Fin 4 → k) →ₗ[k] k => φ (Pi.single 3 1)) h
  simp at h0 h3
  exact ⟨h0, h3⟩

variable (k) in
/-- The pencil of planes spanned by the forms `X₀` and `X₃`. -/
noncomputable def quadricPencil : Projectivization.Pencil k (Fin 4 → k) where
  forms := Submodule.span k (Set.range
    ![(LinearMap.proj 0 : (Fin 4 → k) →ₗ[k] k), (LinearMap.proj 3 : (Fin 4 → k) →ₗ[k] k)])
  finrank_forms := by rw [finrank_span_eq_card linearIndependent_proj, Fintype.card_fin]

/-- The forms of the pencil have no terms `X₁` and `X₂`. -/
theorem mem_forms {φ : Dual k (Fin 4 → k)} (h : φ ∈ (quadricPencil k).forms) :
    φ (Pi.single 1 1) = 0 ∧ φ (Pi.single 2 1) = 0 := by
  simp only [quadricPencil, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at h
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 h
  simp

/-- The axis of the pencil is the line `X₀ = X₃ = 0`. -/
theorem mem_axis {v : Fin 4 → k} : v ∈ (quadricPencil k).axis ↔ v 0 = 0 ∧ v 3 = 0 := by
  rw [Projectivization.Pencil.axis, Submodule.mem_dualCoannihilator]
  constructor
  · intro h
    exact ⟨h _ (Submodule.subset_span ⟨0, rfl⟩), h _ (Submodule.subset_span ⟨1, rfl⟩)⟩
  · rintro ⟨h0, h3⟩ φ hφ
    simp only [quadricPencil, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union] at hφ
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hφ
    simp [h0, h3]

/-- The axis cuts the quadric surface transversally. -/
theorem finrank_inf_axis {v : Fin 4 → k} (hv : eval v (quadricForm k) = 0) (h0 : v ≠ 0)
    (ha : v ∈ (quadricPencil k).axis) :
    finrank k ↥(coneTangentSpace (quadricIdeal k) v ⊓ (quadricPencil k).axis) = 1 := by
  have hs : coneTangentSpace (quadricIdeal k) v ⊓ (quadricPencil k).axis =
      Submodule.span k {v} := by
    obtain ⟨hv0, hv3⟩ := mem_axis.1 ha
    have h12 : v 1 * v 2 = 0 := by simpa [quadricForm, hv0] using hv
    ext w
    rw [Submodule.mem_inf, coneTangentSpace_quadricIdeal hv, LinearMap.mem_ker, gradient_apply,
      mem_axis, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨hw, hw0, hw3⟩
      rcases mul_eq_zero.1 h12 with h | h
      · have h2 : v 2 ≠ 0 := fun h2 => h0 (by ext i; fin_cases i <;> assumption)
        refine ⟨w 2 / v 2, ?_⟩
        have hw1 : w 1 = 0 := by simpa [hw0, hw3, h, h2] using hw
        ext i; fin_cases i <;> simp [hv0, hv3, hw0, hw3, h, hw1, h2]
      · have h1 : v 1 ≠ 0 := fun h1 => h0 (by ext i; fin_cases i <;> assumption)
        refine ⟨w 1 / v 1, ?_⟩
        have hw2 : w 2 = 0 := by simpa [hw0, hw3, h, h1] using hw
        ext i; fin_cases i <;> simp [hv0, hv3, hw0, hw3, h, hw2, h1]
    · rintro ⟨a, rfl⟩
      refine ⟨?_, by simp [hv0], by simp [hv3]⟩
      simp only [Pi.smul_apply, smul_eq_mul, hv0, hv3]
      linear_combination (-2 * a) * h12
  rw [hs, finrank_span_singleton h0]

/-- A plane tangent to the quadric surface at a point is given by the gradient there. -/
theorem eq_smul_gradient [IsAlgClosed k] {x : ℙ k (Fin 4 → k)} {H : ℙ k (Dual k (Fin 4 → k))}
    (h : (x, H) ∈ incidenceVariety (quadricIdeal k)) :
    eval x.rep (quadricForm k) = 0 ∧ ∃ c : k, c ≠ 0 ∧ H.rep = c • gradient x.rep := by
  have hx : eval x.rep (quadricForm k) = 0 := h.1 _ (Ideal.mem_span_singleton_self _)
  have hle := h.2
  rw [coneTangentSpace_quadricIdeal hx] at hle
  have hs : H.rep ∈ Submodule.span k (Set.range fun _ : Unit => gradient x.rep) :=
    mem_span_of_iInf_ker_le_ker (by simpa using hle)
  rw [Set.range_const, Submodule.mem_span_singleton] at hs
  obtain ⟨c, hc⟩ := hs
  refine ⟨hx, c, ?_, hc.symm⟩
  rintro rfl
  exact H.rep_nonzero (by rw [← hc, zero_smul])

/-- The point at which a plane of the pencil is tangent to the quadric surface. -/
theorem tangent_point [IsAlgClosed k] {x : ℙ k (Fin 4 → k)} {H : ℙ k (Dual k (Fin 4 → k))}
    (hH : H.rep ∈ (quadricPencil k).forms) (h : (x, H) ∈ incidenceVariety (quadricIdeal k)) :
    x.rep 1 = 0 ∧ x.rep 2 = 0 ∧ x.rep 0 * x.rep 3 = 0 := by
  obtain ⟨hx, c, hc, hHc⟩ := eq_smul_gradient h
  obtain ⟨h1, h2⟩ := mem_forms hH
  rw [hHc] at h1 h2
  simp [gradient_apply, hc] at h1 h2
  refine ⟨h2, h1, ?_⟩
  simpa [quadricForm, h1, h2] using hx

/-- Only finitely many planes of the pencil are tangent to the quadric surface. -/
theorem finite_tangent [IsAlgClosed k] :
    {H | H.rep ∈ (quadricPencil k).forms ∧ H ∈ dualVariety (quadricIdeal k)}.Finite := by
  have hp (i : Fin 4) : (LinearMap.proj i : Dual k (Fin 4 → k)) ≠ 0 := fun h => by
    simpa using congrArg (fun φ : Dual k (Fin 4 → k) => φ (Pi.single i 1)) h
  refine Set.Finite.subset (Set.toFinite
    {Projectivization.mk k _ (hp 0), Projectivization.mk k _ (hp 3)}) ?_
  rintro H ⟨hH, ⟨⟨x, H'⟩, hx, rfl⟩⟩
  obtain ⟨-, c, hc, hHc⟩ := eq_smul_gradient hx
  obtain ⟨h1, h2, h03⟩ := tangent_point hH hx
  dsimp only at hH hHc ⊢
  rw [← H'.mk_rep]
  rcases mul_eq_zero.1 h03 with h | h
  · left
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨c * x.rep 3, by rw [hHc]; ext; simp [gradient, h, h1, h2]; ring⟩
  · right
    rw [Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff']
    exact ⟨c * x.rep 0, by rw [hHc]; ext; simp [gradient, h, h1, h2]; ring⟩

/-- A plane is tangent to the quadric surface in one point at most. -/
theorem tangent_unique [IsAlgClosed k] {x y : ℙ k (Fin 4 → k)} {H : ℙ k (Dual k (Fin 4 → k))}
    (hx : (x, H) ∈ incidenceVariety (quadricIdeal k))
    (hy : (y, H) ∈ incidenceVariety (quadricIdeal k)) : x = y := by
  obtain ⟨-, c, hc, hHc⟩ := eq_smul_gradient hx
  obtain ⟨-, d, hd, hHd⟩ := eq_smul_gradient hy
  rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨c⁻¹ * d, gradient_injective ?_⟩
  have : gradient ((c⁻¹ * d) • y.rep) = (c⁻¹ * d) • gradient y.rep := by
    ext; simp [gradient]; ring
  rw [this, mul_smul, ← hHd, hHc, smul_smul, inv_mul_cancel₀ hc, one_smul]

section Node

open PolynomialCompletion

variable {S : Type*} [CommRing S] [Algebra k S] (φ : MvPolynomial (Fin 2) k →ₐ[k] S)

/-- If a ring is `k[T₀, T₁]/(T₀T₁)`, the point where `T₀` and `T₁` vanish is an ordinary double
point. -/
theorem isOrdinaryDoublePoint_node [IsAlgClosed k] (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span {X 0 * X 1}) :
    ((idealOfVars (Fin 2) k).map φ).IsOrdinaryDoublePoint k := by
  refine ⟨1, X 0 * X 1, (isHomogeneous_X k 0).mul (isHomogeneous_X k 1), ⟨⟨2, two_pos,
    (isHomogeneous_X k 0).mul (isHomogeneous_X k 1)⟩, fun v hv h => hv ?_⟩, ⟨?_⟩⟩
  · have h0 := h.2 0
    have h1 := h.2 1
    simp [Derivation.leibniz, pderiv_X] at h0 h1
    ext i
    fin_cases i
    · exact h1
    · exact h0
  · exact ((Ideal.quotientKerAlgEquivOfSurjective (powerSeriesMap_surjective φ hφ)).symm.trans
      (Ideal.quotientEquivAlgOfEq k (ker_powerSeriesMap φ hφ hker)))

end Node

section Chart

variable {c : k} {i j : Fin 4}

variable (c i j) in
/-- The ideal of the section of the quadric surface by the plane `X_j = 0` in the chart
`X_i = 1`. -/
noncomputable def sectionIdeal : Ideal (MvPolynomial (Fin 4) k) :=
  quadricIdeal k ⊔ Ideal.span {C c * X j, X i - 1}

variable (c i j) in
/-- The coordinates of the section. -/
noncomputable def sectionMap :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 4) k ⧸ sectionIdeal c i j :=
  (Ideal.Quotient.mkₐ k _).comp (rename ![1, 2])

variable (k i) in
/-- Setting `X_i = 1` and `X_j = 0`. -/
noncomputable def sectionEval : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval fun l => if l = 1 then X 0 else if l = 2 then X 1 else if l = i then 1 else 0

/-- Elements of the ideal of the section vanish on it. -/
theorem mk_eq_zero_of_mem {p : MvPolynomial (Fin 4) k} (hp : p ∈ sectionIdeal c i j) :
    Ideal.Quotient.mk (sectionIdeal c i j) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 hp

/-- On the section `X_i = 1`. -/
theorem mk_X_left : Ideal.Quotient.mk (sectionIdeal c i j) (X i) = 1 := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (sectionIdeal c i j)), ← map_sub]
  exact mk_eq_zero_of_mem (Ideal.mem_sup_right (Ideal.subset_span (by simp)))

/-- On the section `X_j = 0`. -/
theorem mk_X_right (hc : c ≠ 0) : Ideal.Quotient.mk (sectionIdeal c i j) (X j) = 0 := by
  have : (X j : MvPolynomial (Fin 4) k) = C c⁻¹ * (C c * X j) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [this]
  exact mk_eq_zero_of_mem (Ideal.mul_mem_left _ _
    (Ideal.mem_sup_right (Ideal.subset_span (by simp))))

/-- Setting `X_i = 1` and `X_j = 0` does not change the restriction to the section. -/
theorem sectionMap_sectionEval (hc : c ≠ 0) (hij : i = 3 ∧ j = 0 ∨ i = 0 ∧ j = 3) :
    (sectionMap c i j).comp (sectionEval k i) = Ideal.Quotient.mkₐ k _ := by
  ext l
  have h1 := mk_X_left (c := c) (i := i) (j := j)
  have h2 := mk_X_right (i := i) (j := j) hc
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases l <;>
    simp [sectionMap, sectionEval, h1, h2]

/-- The section is the pair of lines `T₀T₁ = 0` in the plane with coordinates `X₁` and `X₂`. -/
theorem ker_sectionMap (hc : c ≠ 0) (hij : i = 3 ∧ j = 0 ∨ i = 0 ∧ j = 3) :
    RingHom.ker (sectionMap c i j) = Ideal.span {X 0 * X 1} := by
  apply le_antisymm
  · intro p hp
    have hp' : rename ![1, 2] p ∈ sectionIdeal c i j := Ideal.Quotient.eq_zero_iff_mem.1 hp
    have hid : sectionEval k i (rename ![1, 2] p) = p := by
      rw [sectionEval, aeval_rename]
      convert aeval_X_left_apply p
      ext l
      fin_cases l <;> simp
    have hle : sectionIdeal c i j ≤ (Ideal.span {X 0 * X 1}).comap (sectionEval k i) := by
      rw [sectionIdeal, quadricIdeal, sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_le]
      constructor
      · have : sectionEval k i (quadricForm k) = -(X 0 * X 1) := by
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sectionEval, quadricForm]
        rw [Ideal.mem_comap, this]
        exact neg_mem (Ideal.mem_span_singleton_self _)
      · rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_comap]
        · have : sectionEval k i (C c * X j) = 0 := by
            rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sectionEval]
          rw [this]; exact Ideal.zero_mem _
        · have : sectionEval k i (X i - 1) = 0 := by
            rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sectionEval]
          rw [this]; exact Ideal.zero_mem _
    have := hle hp'
    rwa [Ideal.mem_comap, hid] at this
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    have h1 : sectionMap c i j (X 0 * X 1) = Ideal.Quotient.mk _ (X 0 * X 3 - quadricForm k) := by
      simp [sectionMap, quadricForm]
    rw [h1, map_sub, mk_eq_zero_of_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)),
      sub_zero, map_mul]
    have h2 := mk_X_right (i := i) (j := j) hc
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h2, zero_mul]
    · rw [h2, mul_zero]

/-- The ideal of the point where only `X_i` is not zero is generated by the coordinates `X₁` and
`X₂` of the section. -/
theorem map_ker_eval (hc : c ≠ 0) (hij : i = 3 ∧ j = 0 ∨ i = 0 ∧ j = 3) :
    (RingHom.ker (eval (Pi.single i 1 : Fin 4 → k))).map (Ideal.Quotient.mk (sectionIdeal c i j)) =
      (idealOfVars (Fin 2) k).map (sectionMap c i j) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    have h1 : Ideal.Quotient.mk (sectionIdeal c i j) p = sectionMap c i j (sectionEval k i p) :=
      (DFunLike.congr_fun (sectionMap_sectionEval hc hij) p).symm
    rw [Ideal.mem_comap, h1]
    refine Ideal.mem_map_of_mem _ ?_
    have h2 : (aeval (0 : Fin 2 → k)).comp (sectionEval k i) =
        (aeval (Pi.single i 1 : Fin 4 → k) : MvPolynomial (Fin 4) k →ₐ[k] k) := by
      ext l
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases l <;> simp [sectionEval]
    have h3 : constantCoeff (sectionEval k i p) = 0 := by
      have := DFunLike.congr_fun h2 p
      rw [AlgHom.comp_apply, aeval_zero] at this
      exact this.trans (RingHom.mem_ker.1 hp)
    rw [← pow_one (idealOfVars (Fin 2) k), mem_pow_idealOfVars_iff']
    intro x hx
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hx
    rwa [hx]
  · rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    have : sectionMap c i j (X l) = Ideal.Quotient.mk _ (X (![1, 2] l)) := by simp [sectionMap]
    rw [SetLike.mem_coe, Ideal.mem_comap, this]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, eval_X]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases l <;> simp

/-- The section has an ordinary double point where its two lines cross. -/
theorem isOrdinaryDoublePoint_section [IsAlgClosed k] (hc : c ≠ 0)
    (hij : i = 3 ∧ j = 0 ∨ i = 0 ∧ j = 3) :
    ((RingHom.ker (eval (Pi.single i 1 : Fin 4 → k))).map
      (Ideal.Quotient.mk (sectionIdeal c i j))).IsOrdinaryDoublePoint k := by
  rw [map_ker_eval hc hij]
  refine isOrdinaryDoublePoint_node _ (fun y => ?_) (ker_sectionMap hc hij)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨sectionEval k i p, DFunLike.congr_fun (sectionMap_sectionEval hc hij) p⟩

end Chart

/-- The section by a tangent plane of the pencil has an ordinary double point where it is
tangent. -/
theorem isOrdinaryDoublePoint_of_tangent [IsAlgClosed k] {x : ℙ k (Fin 4 → k)}
    {H : ℙ k (Dual k (Fin 4 → k))} (hH : H.rep ∈ (quadricPencil k).forms)
    (h : (x, H) ∈ incidenceVariety (quadricIdeal k)) : ∃ i, x.rep i ≠ 0 ∧
      ((RingHom.ker (eval ((x.rep i)⁻¹ • x.rep))).map (Ideal.Quotient.mk
        (quadricIdeal k ⊔ Ideal.span {∑ j, C (H.rep (Pi.single j 1)) * X j,
          X i - 1}))).IsOrdinaryDoublePoint k := by
  obtain ⟨-, c, hc, hHc⟩ := eq_smul_gradient h
  obtain ⟨h1, h2, h03⟩ := tangent_point hH h
  have key (i j : Fin 4) (hij : i = 3 ∧ j = 0 ∨ i = 0 ∧ j = 3) (hj : x.rep j = 0) :
      ∃ i, x.rep i ≠ 0 ∧ ((RingHom.ker (eval ((x.rep i)⁻¹ • x.rep))).map (Ideal.Quotient.mk
        (quadricIdeal k ⊔ Ideal.span {∑ j, C (H.rep (Pi.single j 1)) * X j,
          X i - 1}))).IsOrdinaryDoublePoint k := by
    have hi : x.rep i ≠ 0 := fun hi => x.rep_nonzero (by
      ext l
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases l <;> assumption)
    refine ⟨i, hi, ?_⟩
    have e1 : (x.rep i)⁻¹ • x.rep = Pi.single i 1 := by
      ext l
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases l <;> simp [h1, h2, hi, hj]
    have e2 : (∑ l, C (H.rep (Pi.single l 1)) * X l : MvPolynomial (Fin 4) k) =
        C (c * x.rep i) * X j := by
      rw [hHc]
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Fin.sum_univ_four, gradient_apply, h1, h2, hj]
    rw [e1, e2]
    exact isOrdinaryDoublePoint_section (mul_ne_zero hc hi) hij
  rcases mul_eq_zero.1 h03 with h | h
  · exact key 3 0 (.inl ⟨rfl, rfl⟩) h
  · exact key 0 3 (.inr ⟨rfl, rfl⟩) h

/-- The quadric surface is a nonsingular projective variety. -/
theorem isNonsingularVariety_quadricIdeal [IsAlgClosed k] :
    IsNonsingularVariety (quadricIdeal k) := by
  refine ⟨(isPrime_quadricIdeal k).isRadical,
    fun f hf d => homogeneousComponent_mem_quadricIdeal k hf d, ?_, fun x hx => ?_⟩
  · refine ⟨Projectivization.mk k (Pi.single 0 1) (by simp), fun f hf => ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k (Pi.single 0 1 : Fin 4 → k)
      (by simp)
    rw [← ha]
    simp [quadricForm]
  · rw [finrank_coneTangentSpace (hx _ (Ideal.mem_span_singleton_self _)) x.rep_nonzero,
      ringKrullDim_quadric]
    rfl

/-- The planes `aX₀ + bX₃ = 0` form a Lefschetz pencil for the quadric surface `X₀X₃ = X₁X₂`: their
axis `X₀ = X₃ = 0` cuts the surface transversally in two points, and two planes of the pencil are
tangent to it, `X₀ = 0` at `[0 : 0 : 0 : 1]` and `X₃ = 0` at `[1 : 0 : 0 : 0]`, where they cut it in
a pair of crossing lines.
Catalogue: nt-def-lefschetz-pencil. -/
theorem isLefschetz_quadricPencil [IsAlgClosed k] :
    (quadricPencil k).IsLefschetz (quadricIdeal k) := by
  refine ⟨isNonsingularVariety_quadricIdeal, fun x hx hA => ?_, finite_tangent,
    fun H hH x y hx hy => ⟨tangent_unique hx hy, isOrdinaryDoublePoint_of_tangent hH hx⟩⟩
  have h := hx _ (Ideal.mem_span_singleton_self _)
  rw [finrank_inf_axis h x.rep_nonzero hA, finrank_coneTangentSpace h x.rep_nonzero]

end ComplementaryLemmas.LefschetzQuadric
