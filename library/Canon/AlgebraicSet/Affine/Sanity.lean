import Canon.AffineVariety.AlgebraicSet
import Canon.AlgebraicSet.Affine
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NormNum

/-!
# Tests for affine algebraic sets

* Example: a subset of an affine space `k^σ`, `σ` finite, cut out by polynomial equations, with
  the polynomial functions, is an affine algebraic set; so is the affine space itself.
* Every affine algebraic set is of this kind: every finite family of generators of the regular
  functions embeds the points in an affine space, the image is cut out by polynomial equations,
  and the regular functions are the polynomials in the functions of the family.
* The regular functions separate the points.
* Example: the affine line without the origin, with the polynomials in the coordinate and in
  its inverse.
* Two things that are not affine algebraic sets: the affine line without the origin with the
  polynomial functions, on which the value at `0` is a homomorphism that is not the evaluation
  at a point; the affine line with the polynomials in the square of the coordinate, which do
  not separate `1` and `-1`.
-/

namespace AffineAlgebraicSet.Sanity

/-! ### Subsets of affine spaces cut out by polynomial equations -/

variable {k : Type*} [Field k]

/-- The value at a point of a polynomial in a family of functions is the value of the
polynomial at the values of the functions. -/
theorem aeval_fun_apply {σ P : Type*} (c : σ → P → k) (p : MvPolynomial σ k) (x : P) :
    MvPolynomial.aeval c p x = MvPolynomial.eval (fun i => c i x) p := by
  have h : (Pi.evalAlgHom k (fun _ : P => k) x).comp (MvPolynomial.aeval c) =
      MvPolynomial.aeval fun i => c i x :=
    MvPolynomial.algHom_ext fun i => by simp
  have h1 := DFunLike.congr_fun h p
  rwa [MvPolynomial.aeval_eq_eval] at h1

/-- Example: a subset of the affine space `k^σ`, `σ` finite, cut out by polynomial equations,
with the polynomial functions (the restrictions of the functions given by polynomials in the
coordinates), is an affine algebraic set. -/
noncomputable def ofIsAlgebraicSet {σ : Type*} [Finite σ] (V : Set (σ → k))
    (hV : AffineVariety.IsAlgebraicSet V) : AffineAlgebraicSet k where
  Point := V
  regularFunctions := (MvPolynomial.aeval fun (i : σ) (x : V) => x.1 i).range
  fg := by
    rw [← Algebra.map_top]
    exact Algebra.FiniteType.out.map _
  bijective_eval := by
    obtain ⟨S, rfl⟩ := hV
    constructor
    · intro x y h
      refine Subtype.ext (funext fun i => ?_)
      exact DFunLike.congr_fun h ⟨fun x => x.1 i, MvPolynomial.X i, by simp⟩
    · intro φ
      have hφ : ∀ p : MvPolynomial σ k, φ ⟨MvPolynomial.aeval _ p, p, rfl⟩ =
          MvPolynomial.eval (fun i => φ ⟨fun x => x.1 i, MvPolynomial.X i, by simp⟩) p := by
        intro p
        have h : φ.comp (MvPolynomial.aeval _).rangeRestrict =
            MvPolynomial.aeval fun i => φ ⟨fun x => x.1 i, MvPolynomial.X i, by simp⟩ :=
          MvPolynomial.algHom_ext fun i => by
            rw [MvPolynomial.aeval_X]
            exact congrArg φ (Subtype.ext (by simp))
        have h1 := DFunLike.congr_fun h p
        rwa [MvPolynomial.aeval_eq_eval] at h1
      have hy : (fun i => φ ⟨fun x => x.1 i, MvPolynomial.X i, by simp⟩) ∈
          {x : σ → k | ∀ p ∈ S, MvPolynomial.eval x p = 0} := by
        intro p hp
        rw [← hφ p]
        have h0 : (⟨MvPolynomial.aeval _ p, p, rfl⟩ : (MvPolynomial.aeval
            fun (i : σ) (x : {x : σ → k | ∀ p ∈ S, MvPolynomial.eval x p = 0}) => x.1 i).range) =
            0 := by
          exact Subtype.ext (funext fun x => (aeval_fun_apply _ p x).trans (x.2 p hp))
        rw [h0, map_zero]
      refine ⟨⟨_, hy⟩, AlgHom.ext ?_⟩
      rintro ⟨_, p, rfl⟩
      exact (aeval_fun_apply _ p _).trans (hφ p).symm

/-- Example: the affine space `k^m` with the polynomial functions is an affine algebraic set,
whose points are the `m`-tuples of elements of `k`. -/
theorem ofIsAlgebraicSet_univ_point (m : ℕ) :
    (ofIsAlgebraicSet (Set.univ : Set (Fin m → k)) ⟨∅, by simp⟩).Point =
      (Set.univ : Set (Fin m → k)) :=
  rfl

/-- Value: the regular functions of the affine algebraic set of a subset of an affine space are
the restrictions of the polynomial functions. -/
theorem mem_regularFunctions_ofIsAlgebraicSet_iff {σ : Type*} [Finite σ] (V : Set (σ → k))
    (hV : AffineVariety.IsAlgebraicSet V) (f : V → k) :
    f ∈ (ofIsAlgebraicSet V hV).regularFunctions ↔
      ∃ p : MvPolynomial σ k, f = fun x => MvPolynomial.eval x.1 p := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, funext (aeval_fun_apply _ p)⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p, funext (aeval_fun_apply _ p)⟩

/-! ### Every affine algebraic set is cut out by polynomial equations -/

/-- The regular functions of an affine algebraic set separate its points. -/
theorem eq_of_forall_regularFunctions_eq (X : AffineAlgebraicSet k) {x y : X.Point}
    (h : ∀ f ∈ X.regularFunctions, f x = f y) : x = y :=
  X.bijective_eval.1 (AlgHom.ext fun f => h f f.2)

/-- Every finite family of generators of the regular functions of an affine algebraic set
embeds the points in an affine space; the image is cut out by polynomial equations, and the
regular functions are the polynomials in the functions of the family. -/
theorem isAlgebraicSet_range_of_adjoin_eq (X : AffineAlgebraicSet k) {m : ℕ}
    (c : Fin m → X.Point → k) (hc : Algebra.adjoin k (Set.range c) = X.regularFunctions) :
    Function.Injective (fun (x : X.Point) (i : Fin m) => c i x) ∧
      AffineVariety.IsAlgebraicSet (Set.range fun (x : X.Point) (i : Fin m) => c i x) ∧
      ∀ f : X.Point → k, f ∈ X.regularFunctions ↔
        ∃ p : MvPolynomial (Fin m) k, f = fun x => MvPolynomial.eval (fun i => c i x) p := by
  have hA : X.regularFunctions = (MvPolynomial.aeval c).range := by
    rw [← hc, Algebra.adjoin_range_eq_range_aeval]
  have hmem : ∀ f : X.Point → k, f ∈ X.regularFunctions ↔
      ∃ p : MvPolynomial (Fin m) k, f = fun x => MvPolynomial.eval (fun i => c i x) p := by
    intro f
    rw [hA]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, funext (aeval_fun_apply _ p)⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, funext (aeval_fun_apply _ p)⟩
  refine ⟨?_, ?_, hmem⟩
  · intro x y hxy
    refine X.bijective_eval.1 (AlgHom.ext ?_)
    rintro ⟨f, hf⟩
    obtain ⟨p, rfl⟩ := (hmem f).1 hf
    exact congrArg (fun z => MvPolynomial.eval z p) hxy
  · refine ⟨{p | ∀ x, MvPolynomial.eval (fun i => c i x) p = 0}, Set.ext fun y => ⟨?_, ?_⟩⟩
    · rintro ⟨x, rfl⟩ p hp
      exact hp x
    · intro hy
      let g : MvPolynomial (Fin m) k →ₐ[k] X.regularFunctions :=
        (MvPolynomial.aeval c).codRestrict X.regularFunctions
          fun p => (hmem _).2 ⟨p, funext (aeval_fun_apply _ p)⟩
      have hg : Function.Surjective g := by
        rintro ⟨f, hf⟩
        obtain ⟨p, rfl⟩ := (hmem f).1 hf
        exact ⟨p, Subtype.ext (funext (aeval_fun_apply _ p))⟩
      have hker : RingHom.ker g.toRingHom ≤ RingHom.ker (MvPolynomial.aeval y).toRingHom := by
        intro p hp
        rw [RingHom.mem_ker]
        change MvPolynomial.aeval y p = 0
        rw [MvPolynomial.aeval_eq_eval]
        refine hy p fun x => ?_
        have h1 := congrFun (congrArg Subtype.val (RingHom.mem_ker.1 hp)) x
        exact (aeval_fun_apply _ p x).symm.trans h1
      let φ : X.regularFunctions →ₐ[k] k :=
        AlgHom.liftOfSurjective g hg (MvPolynomial.aeval y) hker
      have hφ : ∀ p, φ (g p) = MvPolynomial.aeval y p :=
        AlgHom.liftOfSurjective_apply g hg (MvPolynomial.aeval y) hker
      obtain ⟨x, hx⟩ := X.bijective_eval.2 φ
      refine ⟨x, funext fun i => ?_⟩
      have h1 := DFunLike.congr_fun hx (g (MvPolynomial.X i))
      rw [hφ, MvPolynomial.aeval_X] at h1
      rw [← h1]
      change c i x = MvPolynomial.aeval c (MvPolynomial.X i) x
      rw [MvPolynomial.aeval_X]

/-- Every affine algebraic set is a set of common zeros of polynomials with the polynomial
functions: a finite family of regular functions embeds the points in an affine space, the
image is cut out by polynomial equations, and the regular functions are the polynomials in
the functions of the family. -/
theorem exists_isAlgebraicSet (X : AffineAlgebraicSet k) :
    ∃ (m : ℕ) (c : Fin m → X.Point → k), (∀ i, c i ∈ X.regularFunctions) ∧
      Function.Injective (fun (x : X.Point) (i : Fin m) => c i x) ∧
      AffineVariety.IsAlgebraicSet (Set.range fun (x : X.Point) (i : Fin m) => c i x) ∧
      ∀ f : X.Point → k, f ∈ X.regularFunctions ↔
        ∃ p : MvPolynomial (Fin m) k, f = fun x => MvPolynomial.eval (fun i => c i x) p := by
  obtain ⟨t, htfin, ht⟩ := Subalgebra.fg_def.1 X.fg
  obtain ⟨m, c, hc⟩ := htfin.fin_embedding
  have hadj : Algebra.adjoin k (Set.range (c : Fin m → X.Point → k)) = X.regularFunctions := by
    rw [hc, ht]
  exact ⟨m, c, fun i => hadj ▸ Algebra.subset_adjoin (Set.mem_range_self i),
    isAlgebraicSet_range_of_adjoin_eq X c hadj⟩

/-! ### The affine line without the origin -/

/-- Example: the affine line without the origin, with the polynomials in the coordinate and in
its inverse as regular functions, is an affine algebraic set (the hyperbola `xy = 1`). -/
theorem exists_equiv_units :
    ∃ X : AffineAlgebraicSet.{0, 0} ℂ, ∃ e : X.Point ≃ ℂˣ,
      X.regularFunctions =
        Algebra.adjoin ℂ {fun x => ((e x : ℂˣ) : ℂ), fun x => (((e x)⁻¹ : ℂˣ) : ℂ)} := by
  let A : Subalgebra ℂ (ℂˣ → ℂ) :=
    Algebra.adjoin ℂ {fun x : ℂˣ => (x : ℂ), fun x : ℂˣ => ((x⁻¹ : ℂˣ) : ℂ)}
  let V : A := ⟨fun x : ℂˣ => (x : ℂ), Algebra.subset_adjoin (Or.inl rfl)⟩
  let W : A := ⟨fun x : ℂˣ => ((x⁻¹ : ℂˣ) : ℂ), Algebra.subset_adjoin (Or.inr rfl)⟩
  have hVW : V * W = 1 := Subtype.ext (funext fun x => x.mul_inv)
  refine ⟨⟨ℂˣ, A, Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩, ?_, ?_⟩, Equiv.refl ℂˣ, rfl⟩
  · intro x y hxy
    exact Units.ext (DFunLike.congr_fun hxy V)
  · intro φ
    have hab : φ V * φ W = 1 := by rw [← map_mul, hVW, map_one]
    refine ⟨Units.mkOfMulEqOne (φ V) (φ W) hab, ?_⟩
    refine AlgHom.ext_of_adjoin_eq_top (Algebra.adjoin_adjoin_coe_preimage (R := ℂ)
      (s := {fun x : ℂˣ => (x : ℂ), fun x : ℂˣ => ((x⁻¹ : ℂˣ) : ℂ)})) ?_
    rintro ⟨_, _⟩ (rfl | rfl)
    · rfl
    · rfl

/-! ### Two things that are not affine algebraic sets -/

/-- Something that is not an affine algebraic set: the affine line without the origin, with the
polynomials in the coordinate as regular functions.  The value at `0` is a homomorphism from the
polynomials to `ℂ` which is not the evaluation at a point. -/
theorem not_exists_equiv_units :
    ¬ ∃ X : AffineAlgebraicSet ℂ, ∃ e : X.Point ≃ ℂˣ,
      X.regularFunctions = Algebra.adjoin ℂ {fun x => ((e x : ℂˣ) : ℂ)} := by
  rintro ⟨X, e, hA⟩
  have hbij := X.bijective_eval
  rw [hA, Algebra.adjoin_singleton_eq_range_aeval] at hbij
  have hinj : Function.Injective
      (Polynomial.aeval (R := ℂ) fun x : X.Point => ((e x : ℂˣ) : ℂ)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    refine Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun z hz => ?_)
    have hz' : z ≠ 0 := hz
    have h1 := congrFun hp (e.symm (Units.mk0 z hz'))
    rw [Polynomial.aeval_fn_apply, Equiv.apply_symm_apply, Units.val_mk0] at h1
    exact h1
  obtain ⟨x, hx⟩ := hbij.2
    ((Polynomial.aeval (0 : ℂ)).comp (AlgEquiv.ofInjective _ hinj).symm.toAlgHom)
  have h1 := DFunLike.congr_fun hx ((AlgEquiv.ofInjective _ hinj) Polynomial.X)
  simp at h1

/-- Something that is not an affine algebraic set: the affine line with the polynomials in the
square of the coordinate as regular functions.  They do not separate the points `1` and `-1`. -/
theorem not_exists_equiv_sq :
    ¬ ∃ X : AffineAlgebraicSet ℂ, ∃ e : X.Point ≃ ℂ,
      X.regularFunctions = Algebra.adjoin ℂ {fun x => e x ^ 2} := by
  rintro ⟨X, e, hA⟩
  have key : ∀ f ∈ X.regularFunctions, f (e.symm 1) = f (e.symm (-1)) := by
    intro f hf
    rw [hA] at hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rw [Set.mem_singleton_iff.1 hf]
      simp
    | algebraMap c => rfl
    | add f g _ _ hf hg => rw [Pi.add_apply, Pi.add_apply, hf, hg]
    | mul f g _ _ hf hg => rw [Pi.mul_apply, Pi.mul_apply, hf, hg]
  have h1 : e.symm 1 = e.symm (-1) :=
    X.bijective_eval.1 (AlgHom.ext fun f => key f f.2)
  have h2 := congrArg e h1
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
  norm_num at h2

end AffineAlgebraicSet.Sanity
