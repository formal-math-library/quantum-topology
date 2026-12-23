import Canon.Lemmas.DerivedGeometry.DGModule.ValueCoefficients
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Coordinates

/-!
# The monomials in the differences as bases of the thickenings

The exponents of each degree are finitely many, so the monomials of degree at most `n` in the
differences, indexed by the degree and a number, are a basis in degree zero of the thickening of
order `n` over the algebra of the point.  Maps of thickenings lowering the order keep coordinates.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.exponentEquiv`: exponents by degree and number.
* `DerivedGeometry.SmoothCrystals.ClassicalPoint.thickeningBasis`: the basis.
* `DerivedGeometry.SmoothCrystals.ClassicalPoint.thickeningBasis_coeff_map`: the coordinates.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SmoothCrystals

variable (σ : Type u) [Finite σ]

/-- The exponents of one degree are finitely many. -/
theorem finite_exponentsOfDegree (i : ℕ) : Finite {d : σ →₀ ℕ // d.degree = i} :=
  Finite.of_injective (fun d => (⟨d.1, d.2.le⟩ : BoundedExponent σ i)) fun _ _ h =>
    Subtype.ext (congrArg (fun d : BoundedExponent σ i => d.1) h)

/-- The number of exponents of a degree. -/
def exponentCount (i : ℕ) : ℕ :=
  Nat.card {d : σ →₀ ℕ // d.degree = i}

/-- A numbering of the exponents of a degree. -/
def degreeNumbering (i : ℕ) : Fin (exponentCount σ i) ≃ {d : σ →₀ ℕ // d.degree = i} :=
  (@Finite.equivFin _ (finite_exponentsOfDegree σ i)).symm

/-- The exponents by degree and number. -/
def exponentEquiv : (Σ i : ℕ, Fin (exponentCount σ i)) ≃ (σ →₀ ℕ) :=
  (Equiv.sigmaCongrRight (degreeNumbering σ)).trans
    (Equiv.sigmaFiberEquiv fun d : σ →₀ ℕ => d.degree)

/-- The degree of an exponent given by degree and number. -/
theorem degree_exponentEquiv (p : Σ i : ℕ, Fin (exponentCount σ i)) :
    (exponentEquiv σ p).degree = p.1 :=
  (degreeNumbering σ p.1 p.2).2

/-- The degrees up to `n` and numbers of exponents. -/
abbrev ExponentIndex (n : ℕ) : Type :=
  Σ i : Fin (n + 1), Fin (exponentCount σ i)

/-- The exponent at an index. -/
abbrev ExponentIndex.exponent {σ : Type u} [Finite σ] {n : ℕ} (p : ExponentIndex σ n) : σ →₀ ℕ :=
  exponentEquiv σ ⟨p.1, p.2⟩

/-- The exponents of degree at most `n` by degree and number. -/
def boundedExponentEquiv (n : ℕ) : ExponentIndex σ n ≃ BoundedExponent σ n where
  toFun p := ⟨p.exponent, (degree_exponentEquiv σ _).trans_le (Nat.le_of_lt_succ p.1.2)⟩
  invFun d := ⟨⟨d.1.degree, Nat.lt_succ_of_le d.2⟩, (degreeNumbering σ _).symm ⟨d.1, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩, l⟩
    obtain ⟨⟨d, rfl⟩, rfl⟩ := (degreeNumbering σ i).symm.surjective l
    have e : ExponentIndex.exponent
        (⟨⟨d.degree, hi⟩, (degreeNumbering σ d.degree).symm ⟨d, rfl⟩⟩ : ExponentIndex σ n) = d :=
      congrArg Subtype.val ((degreeNumbering σ d.degree).apply_symm_apply ⟨d, rfl⟩)
    dsimp only
    generalize_proofs
    generalize ExponentIndex.exponent
      (⟨⟨d.degree, hi⟩, (degreeNumbering σ d.degree).symm ⟨d, _⟩⟩ : ExponentIndex σ n) = d' at *
    subst e
    rfl
  right_inv d := Subtype.ext (show ExponentIndex.exponent
      (⟨⟨d.1.degree, Nat.lt_succ_of_le d.2⟩, (degreeNumbering σ _).symm ⟨d.1, rfl⟩⟩ :
        ExponentIndex σ n) = d.1 from
    congrArg Subtype.val ((degreeNumbering σ d.1.degree).apply_symm_apply ⟨d.1, rfl⟩))

namespace ClassicalPoint

variable {σ}
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
variable [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R] (z : ClassicalPoint k R)

/-- The inclusion of the point in a thickening, in degree zero. -/
abbrev thickeningInclHom (n : ℕ) :
    CommDGAlgCat.ofAlgebra k z.alg ⟶ CommDGAlgCat.ofAlgebra k (z.thickening n).alg :=
  ObjectProperty.homMk (DGModule.degreeZeroHom (inclusion z n))

variable (σ) in
/-- The monomials, as a basis over the algebra of the point. -/
def monomialBasis (n : ℕ) :
    Module.Basis (ExponentIndex σ n) z.alg (z.alg ⊗[R] PrincipalParts k R n) :=
  ((PrincipalParts.monomialBasis k σ R n).baseChange z.alg).reindex
    (boundedExponentEquiv σ n).symm

theorem monomialBasis_apply (n : ℕ) (p : ExponentIndex σ n) :
    z.monomialBasis σ n p = z.thickeningMonomial σ n p.exponent := by
  rw [monomialBasis, Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.baseChange_apply,
    PrincipalParts.monomialBasis_apply]
  rfl

variable (σ) in
/-- The monomials of degree at most `n`, as a basis of the thickening in degree zero. -/
def thickeningBasis (n : ℕ) :
    DegreeZeroBasis (z.thickeningInclHom n).hom (ExponentIndex σ n) :=
  DegreeZeroBasis.ofBasis (k := k) (z.monomialBasis σ n)

omit [Finite σ] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R] in
/-- A map of thickenings under both points carries monomials to monomials. -/
theorem map_thickeningMonomial {m n : ℕ} (g : z.towerObj m ⟶ z.towerObj n) (d : σ →₀ ℕ) :
    g.right.right.toAlgHom (z.thickeningMonomial σ m d) = z.thickeningMonomial σ n d := by
  let χ : z.alg ⊗[R] PrincipalParts k R m →ₐ[k] z.alg ⊗[R] PrincipalParts k R n :=
    g.right.right.toAlgHom
  have h₁ : ∀ a, χ (inclusion z m a) = inclusion z n a := fun a =>
    AlgHom.congr_fun (congrArg Hom.toAlgHom (StructuredArrow.w g)) a
  have h₂ : ∀ r, χ (PrincipalParts.secondPoint z.alg m r) =
      PrincipalParts.secondPoint z.alg n r := fun r =>
    AlgHom.congr_fun (congrArg Hom.toAlgHom (Under.w g.right)) r
  have e : ∀ (l : ℕ) (i : σ), (1 : z.alg) ⊗ₜ[R] PrincipalParts.difference k σ R l i =
      PrincipalParts.secondPoint z.alg l (algebraMap (MvPolynomial σ k) R (MvPolynomial.X i)) -
        inclusion z l (z.pt (algebraMap (MvPolynomial σ k) R (MvPolynomial.X i))) := fun l i => by
    rw [PrincipalParts.difference, TensorProduct.tmul_sub]
    refine congrArg₂ (· - ·) rfl ?_
    exact (Algebra.TensorProduct.includeRight :
      PrincipalParts k R l →ₐ[R] z.alg ⊗[R] PrincipalParts k R l).commutes _
  have e' : ∀ l, z.thickeningMonomial σ l d =
      d.prod fun i s => ((1 : z.alg) ⊗ₜ[R] PrincipalParts.difference k σ R l i) ^ s := fun l => by
    change (Algebra.TensorProduct.includeRight :
      PrincipalParts k R l →ₐ[R] z.alg ⊗[R] PrincipalParts k R l)
        (PrincipalParts.differenceMonomial k σ R l d) = _
    rw [PrincipalParts.differenceMonomial, map_finsuppProd]
    simp only [map_pow]
    rfl
  change χ (z.thickeningMonomial σ m d) = _
  rw [e' m, e' n, map_finsuppProd]
  simp only [map_pow, e, map_sub, h₁, h₂]

/-- **Lowering the order keeps the coordinates.** -/
theorem thickeningBasis_coeff_map {m n : ℕ} (h : n ≤ m) (g : z.towerObj m ⟶ z.towerObj n)
    (p : ExponentIndex σ n) (y : (z.thickening m).alg) :
    (z.thickeningBasis σ n).coeff p (g.right.right.toAlgHom y) =
      (z.thickeningBasis σ m).coeff ⟨Fin.castLE (Nat.succ_le_succ h) p.1, p.2⟩ y := by
  classical
  let f : z.alg ⊗[R] PrincipalParts k R m →ₐ[k] z.alg ⊗[R] PrincipalParts k R n :=
    g.right.right.toAlgHom
  have hf : ∀ a, f (inclusion z m a) = inclusion z n a := fun a =>
    AlgHom.congr_fun (congrArg Hom.toAlgHom (StructuredArrow.w g)) a
  let χ : z.alg ⊗[R] PrincipalParts k R m →ₗ[z.alg] z.alg ⊗[R] PrincipalParts k R n :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun a x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
        exact congrArg (· * f x) (hf a) }
  suffices e : ((z.monomialBasis σ n).coord p).comp χ =
      (z.monomialBasis σ m).coord ⟨Fin.castLE (Nat.succ_le_succ h) p.1, p.2⟩ from
    LinearMap.congr_fun e y
  refine (z.monomialBasis σ m).ext fun q => ?_
  rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  change (z.monomialBasis σ n).repr (f (z.monomialBasis σ m q)) p = _
  rw [monomialBasis_apply, show f (z.thickeningMonomial σ m q.exponent) =
    z.thickeningMonomial σ n q.exponent from z.map_thickeningMonomial g _]
  by_cases hq : (q.1 : ℕ) < n + 1
  · let q' : ExponentIndex σ n := ⟨⟨q.1, hq⟩, q.2⟩
    have e₀ : q'.exponent = q.exponent := rfl
    rw [← e₀, ← monomialBasis_apply z n q', Module.Basis.repr_self, Finsupp.single_apply]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · subst e
      rfl
    · obtain rfl := e
      rfl
  · rw [thickeningMonomial, PrincipalParts.differenceMonomial_eq_zero
      (by rw [degree_exponentEquiv]; simp only; omega), TensorProduct.tmul_zero]
    refine Eq.trans (by simp) (if_neg fun e => hq ?_).symm
    subst e
    exact p.1.2

end ClassicalPoint

end DerivedGeometry.SmoothCrystals

end
