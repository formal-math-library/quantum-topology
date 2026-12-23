import Canon.AlgebraicGeometry.Perverse.Purity.Hypersurface
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Monoidal.Discrete

universe u

open CategoryTheory MvPolynomial AlgebraicGeometry AlgebraicGeometry.BoundedDegreeHypersurface

namespace AlgebraicGeometry.BoundedDegreeHypersurface.Sanity

/-- There are `C(2 + 2, 2) = 6` monomials of degree `≤ 2` in two variables
(`1, X, Y, X², XY, Y²`).
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
theorem card_boundedDegreeMonomial_two_two : Fintype.card (BoundedDegreeMonomial 2 2) = 6 := by
  decide

/-- Degenerate case: in zero variables there is exactly one monomial of degree `≤ d`, the
constant `1`, for every `d` (including `d = 0`).
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
theorem card_boundedDegreeMonomial_zero (d : ℕ) :
    Fintype.card (BoundedDegreeMonomial 0 d) = 1 :=
  Fintype.card_eq_one_iff.mpr
    ⟨⟨Fin.elim0, by simp⟩, fun m ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩

/-- The `F_p`-points of `S_d` are the coefficient vectors `(c_m)_{|m| ≤ d}`, i.e. the
polynomials of degree `≤ d` over `F_p`.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
theorem nonempty_equiv_points_parameterSpace (p : ℕ) [Fact p.Prime] (n d : ℕ) :
    Nonempty ((Spec (.of (ZMod p)) ⟶ parameterSpace (ZMod p) n d) ≃
      (BoundedDegreeMonomial n d → ZMod p)) :=
  ⟨(Spec.homEquiv (R := .of (MvPolynomial (BoundedDegreeMonomial n d) (ZMod p)))
      (S := .of (ZMod p))).trans
    { toFun := fun φ m ↦ φ.hom (X m)
      invFun := fun c ↦ CommRingCat.ofHom (eval c)
      left_inv := fun φ ↦ by
        ext1
        refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun m ↦ ?_)
        · exact RingHom.congr_fun
            (Subsingleton.elim ((eval fun m ↦ φ.hom (X m)).comp C) (φ.hom.comp C)) r
        · simp
      right_inv := fun c ↦ by funext m; simp }⟩

/-- `S_d` is an integral scheme (an affine space).
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
theorem isIntegral_parameterSpace (k : Type u) [Field k] (n d : ℕ) :
    IsIntegral (parameterSpace k n d) := by
  unfold parameterSpace
  infer_instance

/-- The exponent vector of a monomial of degree `≤ d`. -/
noncomputable def expo {n d : ℕ} (m : BoundedDegreeMonomial n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (m.1 i : ℕ)

/-- The coefficient of `X^m` in the universal polynomial `Q_S` is the coordinate `a_m` of `S_d`.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
theorem coeff_universalPolynomial (k : Type u) [Field k] {n d : ℕ}
    (m : BoundedDegreeMonomial n d) : coeff (expo m) (universalPolynomial k n d) = X m := by
  classical
  rw [universalPolynomial, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial]
    exact if_pos rfl
  · intro m' _ hm'
    rw [coeff_monomial, if_neg]
    intro h
    refine hm' (Subtype.ext (funext fun i ↦ Fin.ext ?_))
    simpa [expo] using congrArg (fun e : Fin n →₀ ℕ ↦ e i) h
  · exact fun h ↦ absurd (Finset.mem_univ m) h

/-- `Q_S` has total degree `≤ d` in `X_1, …, X_n`.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
theorem totalDegree_universalPolynomial_le (k : Type u) [Field k] (n d : ℕ) :
    (universalPolynomial k n d).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun m _ ↦ (totalDegree_monomial_le _ _).trans ?_
  simpa [Finsupp.sum_fintype] using m.2

/-- The point `a = c` of `S_d`, the kernel of evaluation at `c`. -/
noncomputable def ratPt {k : Type u} [Field k] {n d : ℕ} (c : BoundedDegreeMonomial n d → k) :
    Spec (.of (MvPolynomial (BoundedDegreeMonomial n d) k)) :=
  (⟨RingHom.ker (eval c), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (MvPolynomial (BoundedDegreeMonomial n d) k))

/-- The top monomial `X^d` in one variable. -/
def mTop (d : ℕ) : BoundedDegreeMonomial 1 d := ⟨fun _ ↦ Fin.last d, by simp⟩

/-- The degree-`d` part of `Q_S` in one variable is `a_{X^d} X^d`. -/
theorem homogeneousComponent_top (k : Type u) [Field k] (d : ℕ) :
    homogeneousComponent d (universalPolynomial k 1 d) = C (X (mTop d)) * X 0 ^ d := by
  classical
  rw [universalPolynomial, map_sum, Finset.sum_eq_single (mTop d)]
  · rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      (isHomogeneous_monomial (n := d) _ (by simp [mTop, Finsupp.degree_eq_sum]))), if_pos rfl,
      C_mul_X_pow_eq_monomial]
    exact congrArg (fun e ↦ monomial e (X (mTop d)))
      (Finsupp.ext fun i ↦ by fin_cases i; simp [mTop])
  · intro m _ hm
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      (isHomogeneous_monomial (d := Finsupp.equivFunOnFinite.symm fun i ↦ (m.1 i : ℕ)) _ rfl)),
      if_neg]
    intro h
    refine hm (Subtype.ext (funext fun i ↦ Fin.ext ?_))
    fin_cases i
    simpa [Finsupp.degree_eq_sum, mTop] using h.symm
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The coefficients of `X^2`, over `F_2`. -/
def cSq : BoundedDegreeMonomial 1 2 → ZMod 2 := fun m ↦ if m = mTop 2 then 1 else 0

/-- Over `F_2`, `X²` (one variable, `d = 2`) lies in `S_2^0`: `{X² = 0} ⊆ ℙ⁰` is
empty. The derivative `2X` of `X²` vanishes in characteristic `2`, and `a_{X²}` lies in the
ideal only after saturation by `X`.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
theorem ratPt_sq_mem_nonsingularLocus : ratPt cSq ∈ nonsingularLocus (ZMod 2) 1 2 := by
  change ¬ (_ ⊆ (RingHom.ker (eval cSq) : Set (MvPolynomial (BoundedDegreeMonomial 1 2) (ZMod 2))))
  rw [Set.not_subset]
  refine ⟨X (mTop 2), ⟨2, fun i ↦ ?_⟩, ?_⟩
  · rw [Fin.fin_one_eq_zero i, ← homogeneousComponent_top]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [SetLike.mem_coe, RingHom.mem_ker, eval_X]
    simp [cSq]

/-- The coefficients of the constant polynomial `1`, of degree `≤ 1` in one variable. -/
def cOne (k : Type u) [Field k] : BoundedDegreeMonomial 1 1 → k :=
  fun m ↦ if m = mTop 1 then 0 else 1

/-- Non-instance: the constant `1`, as a polynomial of degree `≤ 1` in one variable, is not in
`S_1^0`: its degree-`1` part is `0`.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
theorem ratPt_one_not_mem_nonsingularLocus (k : Type u) [Field k] :
    ratPt (cOne k) ∉ nonsingularLocus k 1 1 := by
  change ¬ ¬ (_ ⊆ (RingHom.ker (eval (cOne k)) : Set (MvPolynomial (BoundedDegreeMonomial 1 1) k)))
  intro h
  apply h
  rintro g ⟨N, hN⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  let φ : MvPolynomial (Fin 1) (MvPolynomial (BoundedDegreeMonomial 1 1) k) →+*
      MvPolynomial (Fin 1) k := MvPolynomial.map (eval (cOne k))
  have hI : Ideal.span (insert (homogeneousComponent 1 (universalPolynomial k 1 1))
      (Set.range fun j ↦ pderiv j (homogeneousComponent 1 (universalPolynomial k 1 1)))) ≤
        RingHom.ker φ := by
    rw [Ideal.span_le, homogeneousComponent_top, pow_one]
    rintro _ (rfl | ⟨j, rfl⟩)
    · simp [φ, cOne]
    · obtain rfl := Fin.fin_one_eq_zero j
      simp [φ, cOne]
  have h0 := hI (hN 0)
  rw [RingHom.mem_ker, map_mul, map_pow] at h0
  simp only [φ, map_C, map_X] at h0
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact C_eq_zero.1 h1
  · exact absurd h1 (pow_ne_zero _ (X_ne_zero 0))

/-- Degenerate case: in zero variables `ℙ^{-1} = ∅`, so every point of `S_d` is in `S_d^0`.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
theorem nonsingularLocus_zero_variables (k : Type u) [Field k] (d : ℕ) :
    nonsingularLocus k 0 d = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  change ¬ (_ ⊆ (PrimeSpectrum.asIdeal x : Set (MvPolynomial (BoundedDegreeMonomial 0 d) k)))
  rw [Set.not_subset]
  exact ⟨1, ⟨0, fun i ↦ i.elim0⟩,
    fun h1 ↦ (PrimeSpectrum.isPrime x).ne_top ((Ideal.eq_top_iff_one _).2 h1)⟩

/-- Precomposition with the underlying map of `f`, as a monoid homomorphism. -/
def precomp (M : Type u) [Monoid M] {X Y : Scheme.{u}} (f : X ⟶ Y) : (Y → M) →* (X → M) where
  toFun g x := g (f.base x)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Morphisms in a discrete category are all equal. -/
theorem discrete_hom_eq {α : Type u} {X Y : Discrete α} (f g : X ⟶ Y) : f = g :=
  Subsingleton.elim f g

/-- The formalism of functions on points, `D(X)` the discrete monoidal category on
`X → M`, `f^*` precomposition with `f`, `⊗` the pointwise product. -/
def pointFunctions (M : Type u) [Monoid M] : PullbackTensorFormalism.{u, u} Scheme.{u} where
  sheaves := LocallyDiscrete.mkPseudofunctor
    (fun X : Scheme.{u}ᵒᵖ ↦ Cat.of (Discrete (X.unop → M)))
    (fun f ↦ (Discrete.monoidalFunctor (precomp M f.unop)).toCatHom)
    (fun _ ↦ Cat.Hom.isoMk (Discrete.natIso fun _ ↦ Iso.refl _))
    (fun _ _ ↦ Cat.Hom.isoMk (Discrete.natIso fun _ ↦ Iso.refl _))
    (by intros; ext; exact discrete_hom_eq _ _)
    (by intros; ext; exact discrete_hom_eq _ _)
    (by intros; ext; exact discrete_hom_eq _ _)
  monoidal := fun a ↦ Discrete.monoidal (a.as.unop → M)
  inverseImageMonoidal := fun φ ↦ Discrete.monoidalFunctorMonoidal (precomp M φ.as.unop)

open Classical in
/-- The indicator of the point `T = 1` of `𝔸¹_ℚ`, an object of `D(𝔸¹_ℚ)`. -/
noncomputable def indOne : (pointFunctions (ZMod 2)).Fiber (Spec (.of (Polynomial ℚ))) :=
  (Discrete.mk fun y : PrimeSpectrum (Polynomial ℚ) ↦
    if (Polynomial.X - 1 : Polynomial ℚ) ∈ y.asIdeal then 1 else 0 :
      Discrete (PrimeSpectrum (Polynomial ℚ) → ZMod 2))

/-- The origin `X = 0` of `𝔸¹_ℚ = Spec ℚ[X]`. -/
noncomputable def origin : Spec (.of (MvPolynomial (Fin 1) ℚ)) :=
  (⟨RingHom.ker (eval (0 : Fin 1 → ℚ)), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (MvPolynomial (Fin 1) ℚ))

/-- With `L` the indicator of `T = 1`, `F_{X+1} = (X+1)^* L` is `1` at the origin,
which `X + 1` sends to `T = 1`.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
theorem polynomialSheaf_X_add_one_origin :
    Discrete.as (PullbackTensorFormalism.polynomialSheaf (pointFunctions (ZMod 2)) indOne
      (X 0 + 1 : MvPolynomial (Fin 1) ℚ)) origin = 1 := by
  have h : (Polynomial.X - 1 : Polynomial ℚ) ∈ Ideal.comap
      (Polynomial.aeval (X 0 + 1 : MvPolynomial (Fin 1) ℚ)).toRingHom
        (RingHom.ker (eval (0 : Fin 1 → ℚ))) := by
    rw [Ideal.mem_comap, RingHom.mem_ker]
    simp
  exact if_pos h

/-- Non-instance: `F_X = X^* L` is `0` at the origin, which `X` sends to `T = 0 ≠ 1`.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
theorem polynomialSheaf_X_origin :
    Discrete.as (PullbackTensorFormalism.polynomialSheaf (pointFunctions (ZMod 2)) indOne
      (X 0 : MvPolynomial (Fin 1) ℚ)) origin = 0 := by
  have h : (Polynomial.X - 1 : Polynomial ℚ) ∉ Ideal.comap
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) ℚ)).toRingHom
        (RingHom.ker (eval (0 : Fin 1 → ℚ))) := by
    rw [Ideal.mem_comap, RingHom.mem_ker]
    simp
  exact if_neg h

end AlgebraicGeometry.BoundedDegreeHypersurface.Sanity
