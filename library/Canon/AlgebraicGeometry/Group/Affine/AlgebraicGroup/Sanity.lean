import Canon.AlgebraicGeometry.Group.Affine.AlgebraicGroup
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Ring.PUnit

namespace AffineAlgebraicGroupSanity

open CategoryTheory

universe u

/-! ### General properties -/

section General

variable (k : Type u) [Field k]

/-- Every algebra that represents an affine algebraic group is finitely generated: the choice of
the representing algebra does not matter. -/
theorem finiteType_of_corepresentableBy {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (hG : IsAffineAlgebraicGroup k G) {B : CommAlgCat.{u} k}
    (e : (G ⋙ forget GrpCat).CorepresentableBy B) : Algebra.FiniteType k B := by
  obtain ⟨A, ⟨e'⟩, hA⟩ := hG
  exact hA.equiv (CommAlgCat.algEquivOfIso (e'.uniqueUpToIso e))

/-- A functor represented by a finitely generated algebra is an affine algebraic group. -/
theorem isAffineAlgebraicGroup_of_corepresentableBy {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    {A : CommAlgCat.{u} k} (e : (G ⋙ forget GrpCat).CorepresentableBy A)
    (hA : Algebra.FiniteType k A) : IsAffineAlgebraicGroup k G :=
  ⟨A, ⟨e⟩, hA⟩

/-- Put concretely: `G` is an affine algebraic group exactly when it is represented by a quotient
`k[x_1, …, x_n] / I` of a polynomial ring in finitely many variables. -/
theorem isAffineAlgebraicGroup_iff_exists_quotient (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    IsAffineAlgebraicGroup k G ↔ ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)),
      Nonempty ((G ⋙ forget GrpCat).CorepresentableBy
        (CommAlgCat.of k (MvPolynomial (Fin n) k ⧸ I))) := by
  constructor
  · rintro ⟨A, ⟨e⟩, hA⟩
    obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hA
    refine ⟨n, RingHom.ker f.toRingHom, ⟨e.ofIsoObj ?_⟩⟩
    exact CommAlgCat.isoMk (Ideal.quotientKerAlgEquivOfSurjective hf)
  · rintro ⟨n, I, ⟨e⟩⟩
    exact ⟨_, ⟨e⟩, Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I)
      (Ideal.Quotient.mkₐ_surjective k I)⟩

/-- A functor isomorphic to an affine algebraic group is one. -/
theorem isAffineAlgebraicGroup_of_iso {G H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (i : G ≅ H)
    (hG : IsAffineAlgebraicGroup k G) : IsAffineAlgebraicGroup k H := by
  obtain ⟨A, ⟨e⟩, hA⟩ := hG
  exact ⟨A, ⟨e.ofIso (Functor.isoWhiskerRight i (forget GrpCat))⟩, hA⟩

end General

/-! ### The additive group and the trivial group -/

section Examples

variable (k : Type u) [Field k]

/-- The additive group `𝔾_a`, with `𝔾_a(R) = (R, +)`, is an affine algebraic group: it is
represented by the polynomial ring `k[X]`, through `f ↦ f(X)`. -/
theorem isAffineAlgebraicGroup_additive :
    IsAffineAlgebraicGroup k
      ({ obj := fun R => GrpCat.of (Multiplicative R)
         map := fun φ => GrpCat.ofHom
           (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{u} k ⥤ GrpCat.{u}) := by
  refine ⟨CommAlgCat.of k (Polynomial k), ⟨?_⟩, inferInstance⟩
  exact
    { homEquiv := fun {R} =>
        { toFun := fun f => Multiplicative.ofAdd (f.hom Polynomial.X)
          invFun := fun r => CommAlgCat.ofHom (Polynomial.aeval (R := k) r.toAdd)
          left_inv := fun f => CommAlgCat.hom_ext (Polynomial.algHom_ext (Polynomial.aeval_X _))
          right_inv := fun r => congrArg Multiplicative.ofAdd
            (Polynomial.aeval_X (A := R) (Multiplicative.toAdd (r : Multiplicative R))) }
      homEquiv_comp := fun _ _ => rfl }

/-- The trivial group, with `G(R) = 1`, is an affine algebraic group: it is represented by `k`. -/
theorem isAffineAlgebraicGroup_trivial :
    IsAffineAlgebraicGroup k
      ((Functor.const (CommAlgCat.{u} k)).obj (GrpCat.of PUnit.{u + 1})) := by
  refine ⟨CommAlgCat.of k k, ⟨?_⟩, inferInstance⟩
  exact
    { homEquiv := fun {R} =>
        { toFun := fun _ => PUnit.unit
          invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k R)
          left_inv := fun f => CommAlgCat.hom_ext (Subsingleton.elim _ _)
          right_inv := fun _ => rfl }
      homEquiv_comp := fun _ _ => rfl }

/-- The additive group over `ℚ`. -/
theorem isAffineAlgebraicGroup_additive_rat :
    IsAffineAlgebraicGroup ℚ
      ({ obj := fun R => GrpCat.of (Multiplicative R)
         map := fun φ => GrpCat.ofHom
           (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) :=
  isAffineAlgebraicGroup_additive ℚ

end Examples

/-! ### Functors that are not affine algebraic groups -/

/-- The polynomial ring in countably many variables is not finitely generated: finitely many
polynomials involve finitely many variables, and the evaluations at `0` and at the point with a
single coordinate `1` in another variable agree on them. -/
theorem not_finiteType_mvPolynomial_nat (k : Type u) [Field k] :
    ¬ Algebra.FiniteType k (MvPolynomial ℕ k) := by
  rintro ⟨S, hS⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (S.biUnion MvPolynomial.vars)
  have h : MvPolynomial.aeval (R := k) (fun _ : ℕ => (0 : k)) =
      MvPolynomial.aeval (R := k) (fun i : ℕ => if i = n then (1 : k) else 0) := by
    refine AlgHom.ext_of_adjoin_eq_top hS fun p hp => ?_
    refine MvPolynomial.hom_congr_vars (f₁ := (MvPolynomial.aeval _).toRingHom)
      (f₂ := (MvPolynomial.aeval _).toRingHom) (by ext; simp) (fun i hi _ => ?_) rfl
    have hin : i ≠ n := fun h => hn (Finset.mem_biUnion.2 ⟨p, hp, h ▸ hi⟩)
    simp [hin]
  have := congrArg (fun φ => φ (MvPolynomial.X n)) h
  simp at this

/-- The product of countably many copies of the additive group, with `G(R) = (R^ℕ, +)`, is an
affine group scheme, represented by the polynomial ring in countably many variables, but it is
not of finite type: it is not an affine algebraic group. -/
theorem not_isAffineAlgebraicGroup_additive_seq_rat :
    ¬ IsAffineAlgebraicGroup ℚ
      ({ obj := fun R => GrpCat.of (Multiplicative (ℕ → R))
         map := fun φ => GrpCat.ofHom
           (AddMonoidHom.toMultiplicative (φ.hom.toRingHom.toAddMonoidHom.compLeft ℕ))
         map_id := fun _ => rfl
         map_comp := fun _ _ => rfl } : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) := by
  intro h
  refine not_finiteType_mvPolynomial_nat ℚ
    (finiteType_of_corepresentableBy ℚ h (B := CommAlgCat.of ℚ (MvPolynomial ℕ ℚ)) ?_)
  exact
    { homEquiv := fun {R} =>
        { toFun := fun f => Multiplicative.ofAdd fun n => f.hom (MvPolynomial.X n)
          invFun := fun r => CommAlgCat.ofHom (MvPolynomial.aeval (R := ℚ) r.toAdd)
          left_inv := fun f => CommAlgCat.hom_ext
            (MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i)
          right_inv := fun r => congrArg Multiplicative.ofAdd
            (funext fun n => MvPolynomial.aeval_X _ n) }
      homEquiv_comp := fun _ _ => rfl }

/-- The constant functor at a group with two elements is not representable, since a
representable functor has exactly one point in the zero algebra: it is not an affine algebraic
group. -/
theorem not_isAffineAlgebraicGroup_const :
    ¬ IsAffineAlgebraicGroup ℚ ((Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of ℤˣ)) := by
  rintro ⟨A, ⟨e⟩, -⟩
  have h : e.homEquiv.symm (1 : ℤˣ) = e.homEquiv.symm (-1 : ℤˣ) :=
    CommAlgCat.hom_ext (AlgHom.ext fun a => Subsingleton.elim (α := PUnit.{1}) _ _)
      (B := CommAlgCat.of ℚ PUnit.{1})
  exact absurd (congrArg Units.val (e.homEquiv.symm.injective h)) (by norm_num)

end AffineAlgebraicGroupSanity
