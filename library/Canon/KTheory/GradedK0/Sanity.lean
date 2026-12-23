import Canon.KTheory.GradedK0
import Canon.GradedModule.Opposite
import Canon.Lemmas.CategoryTheory.KrullSchmidt.LocalEnd
import Canon.Lemmas.FloerLinks.Webster.QuotientGrading
import Canon.Lemmas.GradedModule.Abelian
import Canon.Lemmas.GradedModule.SimpleBasic
import Canon.Lemmas.GradedModule.SimpleQuotient
import Canon.Lemmas.KLR.Spanning
import Canon.Lemmas.KTheory.EulerForm
import Canon.Lemmas.KTheory.GradedK0
import Canon.Lemmas.KTheory.GradedVectorSpace
import Canon.Lemmas.KTheory.IdemOperations
import Canon.Lemmas.KTheory.ProjectiveCovers
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Tests for the Grothendieck group of a graded ring

General properties: isomorphic modules have the same class, the class of a product is the
sum of the classes, a short exact sequence of finitely generated projective graded modules
gives the relation between the classes, `T ^ a` sends the class of `M` to the class of
`M⟦a⟧`, every element is a difference of two classes, and the group has the universal
property for additive invariants.

Examples with a non-trivial grading: for a graded ring with a ring homomorphism to a
commutative ring that vanishes in nonzero degrees there is a graded rank with values in the
Laurent polynomials; for the polynomial ring `K[x]` with `x` in degree `2` the shifts of the
ring have different classes, and over a principal ideal domain `K` the group is a free module
of rank one over the Laurent polynomials with basis the class of the ring; over the Laurent
polynomial ring `K[x, x⁻¹]`, where `x` is a unit of degree `1`, the variable `T` fixes the
class of the ring.  The groups of the cohomology rings of the Grassmannians of subspaces of a space
of dimension `N` are together free of rank `N + 1`.

Right modules: graded right modules are the graded left modules over the opposite grading, so
`GradedK0 (opGrading 𝒜)` is the group built from finitely generated projective right modules.

Duality: for a graded ring `A` with an anti-involution `ψ` the classes of the duals `HOM(P, A)^ψ`
give the bar involution, which is antilinear over the Laurent polynomials and fixes the class of the
ring.  For a graded algebra over a field with finite-dimensional components, the graded dimension of
`HOM(P, M)` is additive in the class of `P`, for every finitely generated graded module `M`; if `M`
is finite-dimensional, the graded dimension of the tensor product `P^ψ ⊗ M` over `A` is linear over
the Laurent polynomials in the class of `P`.

Krull–Schmidt: for a graded algebra over a field with finite-dimensional components, zero in
all degrees far enough below zero, the indecomposable projective modules up to isomorphism
and shift give a basis over the Laurent polynomials; this applies to the
Khovanov–Lauda–Rouquier algebras of a form that is positive on the colours in use.  Over an
algebraically closed field this basis is dual to the graded simple modules.

Example with the trivial grading: over a principal ideal domain (a field; the integers, over
which the integers modulo `2` are finitely generated and not projective) the rank of each
homogeneous component is an additive invariant, and these ranks determine the class; the
group is a free module of rank one over the Laurent polynomials with basis the class of the
ring placed in degree `0`, and `T` moves that class.
-/

namespace KTheory.GradedK0.Sanity

universe u w v

open CategoryTheory GradedModule GradedModuleCatB LaurentPolynomial

section General

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- Isomorphic graded modules have the same class. -/
theorem of_eq_of_nonempty_iso {M N : GradedModuleCatB 𝒜} (e : Nonempty (M ≅ N))
    (hM : isFGProjective 𝒜 M) (hN : isFGProjective 𝒜 N) : of M hM = of N hN :=
  e.elim fun e => of_eq_of_iso e hM hN

/-- The class of a product is the sum of the classes. -/
theorem of_prod_eq_add {M N : GradedModuleCatB 𝒜} (hM : isFGProjective 𝒜 M)
    (hN : isFGProjective 𝒜 N) (hMN : isFGProjective 𝒜 (M.prod N)) :
    of (M.prod N) hMN = of M hM + of N hN :=
  of_prod_eq hM hN

/-- The monomial `T ^ a` sends the class of `M` to the class of `M⟦a⟧`, the module `M` with
the grading shifted up by `a`. -/
theorem T_smul_of_eq_of_shift {M : GradedModuleCatB 𝒜} (a : ℤ) (hM : isFGProjective 𝒜 M)
    (hMa : isFGProjective 𝒜 (M⟦a⟧)) :
    (T a : LaurentPolynomial ℤ) • of M hM = of (M⟦a⟧) hMa :=
  T_smul_of_eq a hM

/-- Every element of the Grothendieck group is a difference of two classes. -/
theorem exists_eq_of_sub_of (x : GradedK0 𝒜) :
    ∃ (M N : GradedModuleCatB 𝒜) (hM : isFGProjective 𝒜 M) (hN : isFGProjective 𝒜 N),
      x = of M hM - of N hN := by
  obtain ⟨P, Q, h⟩ := SplitK0.exists_of_sub_of (C := (isFGProjective 𝒜).FullSubcategory) x
  exact ⟨P.obj, Q.obj, P.property, Q.property, h⟩

/-- The universal property: an invariant of finitely generated projective graded modules that
is the same on isomorphic modules and additive on products extends in exactly one way to a
homomorphism on the Grothendieck group. -/
theorem existsUnique_hom {G : Type*} [AddCommGroup G]
    (d : ∀ M : GradedModuleCatB 𝒜, isFGProjective 𝒜 M → G)
    (hiso : ∀ (M N : GradedModuleCatB 𝒜) (hM : isFGProjective 𝒜 M) (hN : isFGProjective 𝒜 N),
      Nonempty (M ≅ N) → d M hM = d N hN)
    (hprod : ∀ (M N : GradedModuleCatB 𝒜) (hM : isFGProjective 𝒜 M) (hN : isFGProjective 𝒜 N)
      (hMN : isFGProjective 𝒜 (M.prod N)), d (M.prod N) hMN = d M hM + d N hN) :
    ∃! f : GradedK0 𝒜 →+ G, ∀ (M : GradedModuleCatB 𝒜) (hM : isFGProjective 𝒜 M),
      f (of M hM) = d M hM := by
  have h1 : ∀ P Q : (isFGProjective 𝒜).FullSubcategory, Nonempty (P.obj ≅ Q.obj) →
      d P.obj P.property = d Q.obj Q.property := fun P Q e => hiso _ _ _ _ e
  have h2 : ∀ P Q : (isFGProjective 𝒜).FullSubcategory,
      d (fgProd P Q).obj (fgProd P Q).property =
        d P.obj P.property + d Q.obj Q.property := fun P Q => hprod _ _ _ _ _
  refine ⟨lift (fun P => d P.obj P.property) h1 h2,
    fun M hM => lift_of (fun P => d P.obj P.property) h1 h2 ⟨M, hM⟩, fun f hf => ?_⟩
  exact hom_ext fun P => (hf P.obj P.property).trans
    (lift_of (fun P => d P.obj P.property) h1 h2 P).symm

open DirectSum in
/-- A short exact sequence `0 → P' → P → P'' → 0` of finitely generated projective graded
modules and degree-preserving maps gives the relation `[P] = [P'] + [P'']`: the sequence is
split by degree-preserving maps. -/
theorem of_eq_add_of_exact {P' P P'' : GradedModuleCatB 𝒜} (hP' : isFGProjective 𝒜 P')
    (hP : isFGProjective 𝒜 P) (hP'' : isFGProjective 𝒜 P'') (f : P' ⟶ P) (g : P ⟶ P'')
    (hf : Function.Injective f.1) (hg : Function.Surjective g.1)
    (hfg : LinearMap.range f.1 = LinearMap.ker g.1) :
    of P hP = of P' hP' + of P'' hP'' := by
  classical
  obtain ⟨s, hs⟩ := exists_lift_of_isFGProjective hP'' g (𝟙 P'') hg
  have hs' : ∀ y : P'', g.1 (s.1 y) = y := fun y => congrArg (fun h : P'' ⟶ P'' => h.1 y) hs
  have hgf : ∀ x : P', g.1 (f.1 x) = 0 := fun x =>
    LinearMap.mem_ker.1 (hfg ▸ LinearMap.mem_range_self f.1 x)
  have hrefl : ∀ (n : ℤ) (x : P'), f.1 x ∈ P.deg n → x ∈ P'.deg n := by
    intro n x hx
    let _ : Decomposition P'.deg := P'.isInternal.chooseDecomposition
    let _ : Decomposition P.deg := P.isInternal.chooseDecomposition
    have key : ∀ (z : P') (m : ℤ),
        f.1 (decompose P'.deg z m : P') = (decompose P.deg (f.1 z) m : P) := by
      intro z m
      induction z using DirectSum.Decomposition.inductionOn P'.deg with
      | zero => simp
      | @homogeneous l z =>
        by_cases h : m = l
        · subst h
          rw [decompose_of_mem_same P'.deg z.2, decompose_of_mem_same P.deg (hom_mem_deg f z.2)]
        · rw [decompose_of_mem_ne P'.deg z.2 (Ne.symm h),
            decompose_of_mem_ne P.deg (hom_mem_deg f z.2) (Ne.symm h), map_zero]
      | add a b ha hb =>
        rw [decompose_add, DirectSum.add_apply, AddMemClass.coe_add, map_add, ha, hb, map_add,
          decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
    rw [← sum_support_decompose P'.deg x]
    refine sum_mem fun m _ => ?_
    by_cases h : m = n
    · subst h
      exact (decompose P'.deg x m).2
    · have h0 : (decompose P'.deg x m : P') = 0 := by
        apply hf
        rw [key, decompose_of_mem_ne P.deg hx (Ne.symm h), map_zero]
      rw [h0]
      exact zero_mem _
  let φ : (P' × P'') →ₗ[A] P := f.1.coprod s.1
  have hφ : Function.Bijective φ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, y⟩ hxy
      have h1 : f.1 x + s.1 y = 0 := hxy
      have h2 : y = 0 := by
        have := congrArg g.1 h1
        rwa [map_add, hgf, hs', zero_add, map_zero] at this
      rw [h2, map_zero, add_zero] at h1
      rw [h2, hf (h1.trans (map_zero f.1).symm)]
      rfl
    · intro z
      have h1 : z - s.1 (g.1 z) ∈ LinearMap.range f.1 := by
        rw [hfg, LinearMap.mem_ker, map_sub, hs', sub_self]
      obtain ⟨x, hx⟩ := h1
      exact ⟨(x, g.1 z), by
        change f.1 x + s.1 (g.1 z) = z
        rw [hx, sub_add_cancel]⟩
  refine (of_eq_of_iso (isoOfLinearEquiv (M := P'.prod P'') (N := P)
    (LinearEquiv.ofBijective φ hφ) fun n z => ⟨fun hz => ?_, fun hz => ?_⟩)
    (isFGProjective_prod hP' hP'') hP).symm.trans (of_prod_eq hP' hP'')
  · exact add_mem (hom_mem_deg f hz.1) (hom_mem_deg s hz.2)
  · have h1 : f.1 z.1 + s.1 z.2 ∈ P.deg n := hz
    have h2 : z.2 ∈ P''.deg n := by
      have := hom_mem_deg g h1
      rwa [map_add, hgf, hs', zero_add] at this
    refine ⟨hrefl n z.1 ?_, h2⟩
    have := sub_mem h1 (hom_mem_deg s h2)
    rwa [add_sub_cancel_right] at this

end General

section PrincipalIdealDomain

/-- A finitely generated projective module over a ring `K`, placed in one degree, is a
finitely generated projective graded module over `K` with the trivial grading, so it has a
class. -/
theorem isFGProjective_concentrated_of_finite (K : Type u) [Ring K] (V : Type u)
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Module.Projective K V] (d : ℤ) :
    isFGProjective (trivialGrading K) (concentrated (K := K) V d) :=
  isFGProjective_concentrated V d

/-- The integers modulo `2`, placed in degree `0`, are a finitely generated graded module
over the integers that is not projective: they have no class in the Grothendieck group of
the integers. -/
theorem finite_and_not_isFGProjective_zmod :
    Module.Finite ℤ (ZMod 2) ∧
      ¬ isFGProjective (trivialGrading ℤ) (concentrated (K := ℤ) (ZMod 2) 0) :=
  ⟨inferInstance, not_isFGProjective_concentrated_zmod⟩

variable (K : Type u) [CommRing K] [IsDomain K] [IsPrincipalIdealRing K]

/-- Over a principal ideal domain with the trivial grading (a field, the integers), the rank
of the component of degree `n` is given by a homomorphism on the Grothendieck group. -/
theorem exists_hom_of_eq_degFinrank (n : ℤ) :
    ∃ f : GradedK0 (trivialGrading K) →+ ℤ, ∀ (M : GradedModuleCatB (trivialGrading K))
      (hM : isFGProjective (trivialGrading K) M), f (of M hM) = degFinrank M n :=
  ⟨SplitK0.degRank K n, fun M hM => SplitK0.degRank_of K n ⟨M, hM⟩⟩

/-- The homomorphism giving the rank of the component of degree `n`, on the class of a
finitely generated projective module placed in degree `d`. -/
theorem degRank_of_concentrated (n d : ℤ) (V : Type u) [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Module.Projective K V] :
    SplitK0.degRank K n (of (concentrated (K := K) V d) (isFGProjective_concentrated V d)) =
      if n = d then (Module.finrank K V : ℤ) else 0 := by
  refine (SplitK0.degRank_of K n
    ⟨concentrated (K := K) V d, isFGProjective_concentrated V d⟩).trans ?_
  by_cases hn : n = d
  · subst hn
    rw [if_pos rfl]
    exact congrArg Nat.cast (degFinrank_concentrated_self V n)
  · rw [if_neg hn]
    exact congrArg Nat.cast (degFinrank_concentrated_of_ne V hn)

/-- A Laurent polynomial `p` sends the class of a finitely generated projective module `V`
placed in degree `d` to a class whose component of degree `n` has rank
`p.coeff (n - d) * rank V`. -/
theorem degRank_smul_of_concentrated (p : LaurentPolynomial ℤ) (n d : ℤ) (V : Type u)
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Module.Projective K V] :
    SplitK0.degRank K n
        (p • of (concentrated (K := K) V d) (isFGProjective_concentrated V d)) =
      p.coeff (n - d) * (Module.finrank K V : ℤ) :=
  SplitK0.degRank_lift_apply K
    (SplitK0.shiftHom (isFGProjective (trivialGrading K)).FullSubcategory)
    (fun _ P => SplitK0.map_of _ P) p n fun m => degRank_of_concentrated K m d V

/-- The class of `K` placed in degree `0` generates a free module over the Laurent
polynomials: only the zero polynomial sends it to zero. -/
theorem eq_zero_of_smul_of_concentrated_eq_zero (p : LaurentPolynomial ℤ)
    (hp : p • of (concentrated (K := K) K 0) (isFGProjective_concentrated K 0) = 0) :
    p = 0 := by
  refine LaurentPolynomial.ext fun n => ?_
  have h1 := degRank_smul_of_concentrated K p n 0 K
  rw [hp] at h1
  have h2 : p.coeff (n - 0) * (Module.finrank K K : ℤ) = 0 :=
    h1.symm.trans (map_zero (SplitK0.degRank K n))
  rw [sub_zero, Module.finrank_self, Nat.cast_one, mul_one] at h2
  exact h2

/-- The Grothendieck group of a principal ideal domain `K` with the trivial grading is a free
module of rank one over the Laurent polynomials, with basis the class of `K` placed in degree
`0`: every element is `p • [K]` for exactly one Laurent polynomial `p`. -/
theorem existsUnique_smul_of_concentrated_eq (x : GradedK0 (trivialGrading K)) :
    ∃! p : LaurentPolynomial ℤ,
      p • of (concentrated (K := K) K 0) (isFGProjective_concentrated K 0) = x :=
  SplitK0.existsUnique_lift_apply_eq K
    (SplitK0.shiftHom (isFGProjective (trivialGrading K)).FullSubcategory)
    (fun _ P => SplitK0.map_of _ P)
    (fun m => (degRank_of_concentrated K m 0 K).trans (by
      rw [Module.finrank_self, Nat.cast_one])) x

/-- The Grothendieck group of the integers with the trivial grading is free of rank one over
the Laurent polynomials on the class of the integers placed in degree `0`; with all finitely
generated graded modules in place of the projective ones, the class of the integers modulo
`2` would be a further generator. -/
theorem existsUnique_smul_of_int_eq (x : GradedK0 (trivialGrading ℤ)) :
    ∃! p : LaurentPolynomial ℤ,
      p • of (concentrated (K := ℤ) ℤ 0) (isFGProjective_concentrated ℤ 0) = x :=
  existsUnique_smul_of_concentrated_eq ℤ x

/-- Two finitely generated projective graded modules over a principal ideal domain with the
trivial grading have the same class exactly when their homogeneous components have the same
ranks. -/
theorem of_eq_of_iff_degFinrank_eq {M N : GradedModuleCatB (trivialGrading K)}
    (hM : isFGProjective (trivialGrading K) M) (hN : isFGProjective (trivialGrading K) N) :
    of M hM = of N hN ↔ ∀ n, degFinrank M n = degFinrank N n := by
  constructor
  · intro h n
    exact Nat.cast_injective ((SplitK0.degRank_of K n ⟨M, hM⟩).symm.trans
      ((congrArg (SplitK0.degRank K n) h).trans (SplitK0.degRank_of K n ⟨N, hN⟩)))
  · intro h
    exact SplitK0.eq_of_degRank_eq K fun n => (SplitK0.degRank_of K n ⟨M, hM⟩).trans
      ((congrArg Nat.cast (h n)).trans (SplitK0.degRank_of K n ⟨N, hN⟩).symm)

/-- The class of `K` placed in degree `0` is sent to `1` by a homomorphism to the integers,
so it is not zero. -/
theorem exists_hom_of_concentrated_eq_one :
    ∃ f : GradedK0 (trivialGrading K) →+ ℤ,
      f (of (concentrated (K := K) K 0) (isFGProjective_concentrated K 0)) = 1 :=
  ⟨SplitK0.degRank K 0, (degRank_of_concentrated K 0 0 K).trans (by
    rw [if_pos rfl, Module.finrank_self, Nat.cast_one])⟩

/-- The variable `T` moves the class of `K` placed in degree `0`. -/
theorem T_smul_of_concentrated_ne :
    (T 1 : LaurentPolynomial ℤ) • of (concentrated (K := K) K 0)
        (isFGProjective_concentrated K 0) ≠
      of (concentrated (K := K) K 0) (isFGProjective_concentrated K 0) := by
  intro heq
  have h1 := degRank_smul_of_concentrated K (T 1) 1 0 K
  rw [heq, degRank_of_concentrated, if_neg one_ne_zero] at h1
  simp at h1

end PrincipalIdealDomain

section GradedRank

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- A ring homomorphism `χ` from a graded ring to a commutative ring `K` that vanishes on the
elements of nonzero degree gives a graded rank: a homomorphism from the Grothendieck group to
the Laurent polynomials over `K` that turns the shift of the grading by `a` into the
multiplication by `T ^ a` and sends the class of the ring to `1`. -/
theorem exists_hom_T_smul_and_of_regular {K : Type*} [CommRing K] (χ : A →+* K)
    (hχ : ∀ (m : ℤ) (a : A), m ≠ 0 → a ∈ 𝒜 m → χ a = 0) :
    ∃ f : GradedK0 𝒜 →+ LaurentPolynomial K,
      (∀ (a : ℤ) (x : GradedK0 𝒜), f ((T a : LaurentPolynomial ℤ) • x) = T a * f x) ∧
        f (of (regular 𝒜) isFGProjective_regular) = 1 := by
  refine ⟨gradedTrace χ hχ, gradedTrace_T_smul χ hχ, ?_⟩
  rw [of_regular_eq_ofIdem, ofIdem_eq_ofMatrix, gradedTrace_ofMatrix]
  simp [IdemModule.Datum.single]

/-- If a graded ring has a ring homomorphism to a commutative ring of characteristic zero that
vanishes on the elements of nonzero degree, the class of the ring generates a free module over
the Laurent polynomials: only the zero polynomial sends it to zero. -/
theorem eq_zero_of_smul_of_regular_eq_zero {K : Type*} [CommRing K] [CharZero K] (χ : A →+* K)
    (hχ : ∀ (m : ℤ) (a : A), m ≠ 0 → a ∈ 𝒜 m → χ a = 0) (p : LaurentPolynomial ℤ)
    (hp : p • of (regular 𝒜) isFGProjective_regular = 0) : p = 0 := by
  obtain ⟨f, hfT, hf1⟩ := exists_hom_T_smul_and_of_regular χ hχ
  have key : ∀ (q : LaurentPolynomial ℤ) (n : ℤ),
      (f (q • of (regular 𝒜) isFGProjective_regular)).coeff n = (q.coeff n : K) := by
    intro q n
    induction q using LaurentPolynomial.induction_on' with
    | add q r hq hr => rw [add_smul, map_add]; simp [hq, hr]
    | C_mul_T m c =>
      rw [mul_smul, C_smul, map_zsmul, hfT, hf1, mul_one]
      rw [← LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T,
        AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
  refine LaurentPolynomial.ext fun n => ?_
  have h := key p n
  rw [hp, map_zero] at h
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact_mod_cast h.symm

/-- If a graded ring has a ring homomorphism to a nontrivial commutative ring that vanishes on
the elements of nonzero degree, different powers of `T` send the class of the ring to different
classes: the shifts of the ring by different integers have different classes. -/
theorem T_smul_of_regular_eq_iff {K : Type*} [CommRing K] [Nontrivial K] (χ : A →+* K)
    (hχ : ∀ (m : ℤ) (a : A), m ≠ 0 → a ∈ 𝒜 m → χ a = 0) (a b : ℤ) :
    (T a : LaurentPolynomial ℤ) • of (regular 𝒜) isFGProjective_regular =
      (T b : LaurentPolynomial ℤ) • of (regular 𝒜) isFGProjective_regular ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨f, hfT, hf1⟩ := exists_hom_T_smul_and_of_regular χ hχ
  have h1 : (T a : LaurentPolynomial K) = T b := by
    have h2 := congrArg f h
    rwa [hfT, hfT, hf1, mul_one, mul_one] at h2
  have h3 := congrArg (fun q : LaurentPolynomial K => q.coeff a) h1
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    if_true] at h3
  by_contra hab
  rw [if_neg (Ne.symm hab)] at h3
  exact one_ne_zero h3

end GradedRank

section RightModules

open MulOpposite

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- A finitely generated projective graded right `A`-module, given by a module `V` over the
opposite ring with pieces `deg` such that multiplying on the right by an element of degree `i`
raises degrees by `i`, has a class in the Grothendieck group of the opposite grading. -/
theorem exists_of_rightModule (V : Type u) [AddCommGroup V] [Module Aᵐᵒᵖ V]
    [Module.Finite Aᵐᵒᵖ V] [Module.Projective Aᵐᵒᵖ V] (deg : ℤ → AddSubgroup V)
    (hdeg : DirectSum.IsInternal deg)
    (hmul : ∀ (i j : ℤ) (a : A) (v : V), a ∈ 𝒜 i → v ∈ deg j → op a • v ∈ deg (i + j)) :
    ∃ (M : GradedModuleCatB (opGrading 𝒜)) (hM : isFGProjective (opGrading 𝒜) M)
      (x : GradedK0 (opGrading 𝒜)) (e : M ≃ₗ[Aᵐᵒᵖ] V),
        x = of M hM ∧ ∀ (n : ℤ) (v : M), v ∈ M.deg n ↔ e v ∈ deg n :=
  ⟨{ carrier := V, deg := deg, isInternal := hdeg
     smul_mem := fun {i j a m} ha hm => by simpa using hmul i j (unop a) m ha hm },
    ⟨(inferInstance : Module.Finite Aᵐᵒᵖ V), (inferInstance : Module.Projective Aᵐᵒᵖ V)⟩,
    _, LinearEquiv.refl Aᵐᵒᵖ V, rfl, fun _ _ => Iff.rfl⟩

/-- In every graded left module over the opposite grading, `op a` for `a` of degree `i` sends
degree `j` to degree `i + j`, and `op (a * b)` acts as `a` followed by `b`: these are the
graded right modules. -/
theorem rightModule_smul (M : GradedModuleCatB (opGrading 𝒜)) (i j : ℤ) (a b : A) (v : M)
    (ha : a ∈ 𝒜 i) (hv : v ∈ M.deg j) :
    op a • v ∈ M.deg (i + j) ∧ op (a * b) • v = op b • op a • v :=
  ⟨M.smul_mem (a := op a) ha hv, by rw [op_mul, mul_smul]⟩

/-- In the group of right modules the class of the ring, as a right module over itself, is
moved by the shift: if `χ` vanishes in nonzero degrees and goes to a nontrivial commutative
ring, different powers of `T` give different classes. -/
theorem T_smul_of_regular_opGrading_eq_iff {K : Type*} [CommRing K] [Nontrivial K]
    (χ : A →+* K) (hχ : ∀ (m : ℤ) (a : A), m ≠ 0 → a ∈ 𝒜 m → χ a = 0) (a b : ℤ) :
    (T a : LaurentPolynomial ℤ) • of (regular (opGrading 𝒜)) isFGProjective_regular =
      (T b : LaurentPolynomial ℤ) • of (regular (opGrading 𝒜)) isFGProjective_regular ↔
        a = b :=
  T_smul_of_regular_eq_iff (χ.fromOpposite fun _ _ => Commute.all _ _)
    (fun m x hm hx => hχ m (unop x) hm hx) a b

end RightModules

section Bar

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {ψ : A →+ A}

/-- The graded module `Q` is the dual `HOM(P, A)^ψ` of the graded module `P`, by the map `b`: the
elements of `Q` are the linear maps `P → A`, those of degree `m` the ones that raise degrees by `m`,
and `a` acts on them as multiplication by `ψ(a)` on the right. -/
structure IsDual (ψ : A →+ A) (P Q : GradedModuleCatB 𝒜) (b : Q ≃+ (P →ₗ[A] A)) : Prop where
  smul_apply : ∀ (a : A) (y : Q) (x : P), b (a • y) x = b y x * ψ a
  mem_deg_iff : ∀ (m : ℤ) (y : Q),
    y ∈ Q.deg m ↔ ∀ (n : ℤ) (x : P), x ∈ P.deg n → b y x ∈ 𝒜 (m + n)

/-- Two duals of a module are isomorphic. -/
theorem IsDual.nonempty_iso {P Q Q' : GradedModuleCatB 𝒜} {b : Q ≃+ (P →ₗ[A] A)}
    {b' : Q' ≃+ (P →ₗ[A] A)} (h : IsDual ψ P Q b) (h' : IsDual ψ P Q' b') : Nonempty (Q ≅ Q') := by
  have hb : ∀ y, b' ((b.trans b'.symm) y) = b y := fun y => b'.apply_symm_apply _
  refine ⟨isoOfLinearEquiv { b.trans b'.symm with
    map_smul' := fun a y => b'.injective (LinearMap.ext fun x => ?_) } fun m y => ?_⟩
  · exact (DFunLike.congr_fun (hb _) x).trans ((h.smul_apply a y x).trans
      ((congrArg (· * ψ a) (DFunLike.congr_fun (hb y) x)).symm.trans (h'.smul_apply a _ x).symm))
  · refine (h.mem_deg_iff m y).trans (Iff.trans ?_ (h'.mem_deg_iff m _).symm)
    exact forall₃_congr fun n x _ => by rw [← hb]; rfl

/-- A dual of a module is a dual of every isomorphic module. -/
theorem IsDual.of_iso {P P' Q : GradedModuleCatB 𝒜} {b : Q ≃+ (P' →ₗ[A] A)}
    (h : IsDual ψ P' Q b) (e : P ≅ P') : ∃ b', IsDual ψ P Q b' := by
  refine ⟨b.trans ((linearEquivOfIso e).symm.arrowCongrAddEquiv (.refl A A)),
    fun a y x => h.smul_apply a y _, fun m y => (h.mem_deg_iff m y).trans ⟨fun hy n x hx => ?_,
      fun hy n x hx => ?_⟩⟩
  · exact hy n _ ((linearEquivOfIso_mem_deg e n x).1 hx)
  · have hx' : (linearEquivOfIso e).symm x ∈ P.deg n :=
      (linearEquivOfIso_mem_deg e n _).2 (by simpa using hx)
    simpa using hy n _ hx'

variable (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a) (hψψ : ∀ a, ψ (ψ a) = a)
  (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m)

open IdemModule in
include hψψ in
/-- The module cut out by the transpose of `ψ(p)` is the dual of the module cut out by `p`. -/
theorem exists_isDual_module {ι : Type} [Fintype ι] (P : Datum 𝒜 ι) :
    ∃ b, IsDual ψ P.module (P.dual ψ hψ hdeg).module b := by
  classical
  have hp : ∀ v : carrier P.matrix, ∀ j, ∑ i, (v : ι → A) i * P.matrix i j = (v : ι → A) j :=
    fun v j => congrFun (mem_carrier.1 v.2) j
  have hd : ∀ u : carrier (P.dual ψ hψ hdeg).matrix, ∀ i,
      ∑ j, (u : ι → A) j * ψ (P.matrix i j) = (u : ι → A) i :=
    fun u i => congrFun (mem_carrier.1 u.2) i
  -- the rows of the idempotent matrix
  let r : ι → carrier P.matrix := fun i => ⟨P.matrix i, congrFun P.idem i⟩
  have hr : ∀ v : carrier P.matrix, ∑ i, (v : ι → A) i • r i = v := fun v => by
    ext j
    simpa [r, Finset.sum_apply] using hp v j
  have hrdeg : ∀ i, r i ∈ P.module.deg (P.shift i) := fun i j => P.homog i j
  let f : carrier (P.dual ψ hψ hdeg).matrix → carrier P.matrix →ₗ[A] A := fun u =>
    { toFun := fun v => ∑ i, (v : ι → A) i * ψ ((u : ι → A) i)
      map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [Finset.mul_sum, mul_assoc] }
  have hfr : ∀ u i, f u (r i) = ψ ((u : ι → A) i) := fun u i => by
    have h := congrArg ψ (hd u i)
    rw [map_sum] at h
    simpa [f, r, hψ, hψψ] using h
  let b : carrier (P.dual ψ hψ hdeg).matrix ≃+ (carrier P.matrix →ₗ[A] A) :=
    { toFun := f
      invFun := fun φ => ⟨fun i => ψ (φ (r i)), by
        refine mem_carrier.2 (funext fun i => ?_)
        have h := congrArg (fun v => ψ (φ v)) (hr (r i))
        simpa [r, hψ, Datum.dual, IdemModule.dual, Matrix.vecMul, dotProduct] using h⟩
      left_inv := fun u => by
        ext i
        show ψ (f u (r i)) = _
        rw [hfr, hψψ]
      right_inv := fun φ => by
        ext v
        show ∑ i, (v : ι → A) i * ψ (ψ (φ (r i))) = φ v
        rw [← hr v, map_sum]
        simp [hψψ, hr]
      map_add' := fun u v => by
        ext w
        simp [f, mul_add, Finset.sum_add_distrib] }
  refine ⟨b, ⟨fun a (y : carrier (P.dual ψ hψ hdeg).matrix) (x : carrier P.matrix) => ?_,
    fun m (y : carrier (P.dual ψ hψ hdeg).matrix) =>
      ⟨fun hy n (x : carrier P.matrix) hx => ?_, fun hy i => ?_⟩⟩⟩
  · show ∑ i, (x : ι → A) i * ψ (a * (y : ι → A) i) =
      (∑ i, (x : ι → A) i * ψ ((y : ι → A) i)) * ψ a
    simp [hψ, Finset.sum_mul, mul_assoc]
  · show ∑ i, (x : ι → A) i * ψ ((y : ι → A) i) ∈ 𝒜 (m + n)
    refine sum_mem fun i _ => ?_
    have h := SetLike.mul_mem_graded (hx i) (hdeg _ _ (hy i))
    rwa [show n - P.shift i + (m - (P.dual ψ hψ hdeg).shift i) = m + n by
      simp only [Datum.dual, Pi.neg_apply]; ring] at h
  · have h : ψ (f y (r i)) ∈ 𝒜 (m + P.shift i) := hdeg _ _ (hy _ (r i) (hrdeg i))
    rw [hfr, hψψ] at h
    rwa [show m - (P.dual ψ hψ hdeg).shift i = m + P.shift i by
      simp only [Datum.dual, Pi.neg_apply]; ring]

include hψ hψψ hdeg

/-- Every finitely generated projective graded module has a dual of the same kind. -/
theorem exists_isDual {P : GradedModuleCatB 𝒜} (hP : isFGProjective 𝒜 P) :
    ∃ (Q : GradedModuleCatB 𝒜) (b : _), isFGProjective 𝒜 Q ∧ IsDual ψ P Q b := by
  obtain ⟨n, D, ⟨e⟩⟩ := IdemModule.Datum.exists_iso_module ⟨P, hP⟩
  obtain ⟨b, hb⟩ := exists_isDual_module hψ hψψ hdeg D
  obtain ⟨b', hb'⟩ := hb.of_iso e
  exact ⟨_, b', (D.dual ψ hψ hdeg).isFGProjective_module, hb'⟩

/-- The class of the dual does not depend on the choices. -/
theorem dualHom_of {P Q : GradedModuleCatB 𝒜} (hP : isFGProjective 𝒜 P) (hQ : isFGProjective 𝒜 Q)
    {b : Q ≃+ (P →ₗ[A] A)} (h : IsDual ψ P Q b) : dualHom ψ hψ hdeg (of P hP) = of Q hQ := by
  obtain ⟨n, D, ⟨e⟩⟩ := IdemModule.Datum.exists_iso_module ⟨P, hP⟩
  obtain ⟨b₀, h₀⟩ := exists_isDual_module hψ hψψ hdeg D
  obtain ⟨b', h'⟩ := h₀.of_iso e
  obtain ⟨e'⟩ := h'.nonempty_iso h
  rw [of_eq_of_iso e hP D.isFGProjective_module]
  exact (dualHom_ofIdem ψ hψ hdeg D).trans (of_eq_of_iso e' _ hQ)

/-- **The bar involution** of the Grothendieck group: for a graded ring `A` with an anti-involution
`ψ` that preserves degrees, exactly one additive map sends the class of each finitely generated
projective graded module `P` to the class of its dual `HOM(P, A)^ψ`. -/
theorem existsUnique_bar : ∃! β : GradedK0 𝒜 →+ GradedK0 𝒜,
    ∀ (P Q : GradedModuleCatB 𝒜) (hP : isFGProjective 𝒜 P) (hQ : isFGProjective 𝒜 Q)
      (b : Q ≃+ (P →ₗ[A] A)), IsDual ψ P Q b → β (of P hP) = of Q hQ := by
  refine ⟨dualHom ψ hψ hdeg, fun P Q hP hQ b h => dualHom_of hψ hψψ hdeg hP hQ h,
    fun β hβ => hom_ext fun M => ?_⟩
  obtain ⟨Q, b, hQ, h⟩ := exists_isDual hψ hψψ hdeg M.property
  exact (hβ _ Q M.property hQ b h).trans (dualHom_of hψ hψψ hdeg M.property hQ h).symm

include hψ hψψ hdeg in
/-- The ring is its own dual. -/
theorem exists_isDual_regular : ∃ b, IsDual ψ (regular 𝒜) (regular 𝒜) b := by
  let b : A ≃+ (A →ₗ[A] A) :=
    { toFun := fun y => LinearMap.toSpanSingleton A A (ψ y)
      invFun := fun φ => ψ (φ 1)
      left_inv := fun y => by simp [hψψ]
      right_inv := fun φ => by ext; simp [hψψ]
      map_add' := fun y z => by ext; simp }
  refine ⟨b, fun a (y : A) (x : A) => ?_, fun m (y : A) =>
    ⟨fun hy n (x : A) hx => ?_, fun hy => ?_⟩⟩
  · exact (congrArg (x * ·) (hψ a y)).trans (mul_assoc x _ _).symm
  · exact add_comm n m ▸ SetLike.mul_mem_graded (mem_regular_deg.1 hx)
      (hdeg m y (mem_regular_deg.1 hy))
  · have h : (1 : A) * ψ y ∈ 𝒜 (m + 0) := hy 0 (1 : A) (SetLike.one_mem_graded 𝒜)
    rw [add_zero, one_mul] at h
    have h' := hdeg m _ h
    rwa [hψψ] at h'

/-- The bar involution is an involution, it is antilinear over the Laurent polynomials, and it fixes
the class of the ring. -/
theorem bar_bar {β : GradedK0 𝒜 →+ GradedK0 𝒜}
    (hβ : ∀ (P Q : GradedModuleCatB 𝒜) (hP : isFGProjective 𝒜 P) (hQ : isFGProjective 𝒜 Q)
      (b : Q ≃+ (P →ₗ[A] A)), IsDual ψ P Q b → β (of P hP) = of Q hQ) :
    (∀ x, β (β x) = x) ∧
      (∀ (a : ℤ) (x : GradedK0 𝒜),
        β ((T a : ℤ[T;T⁻¹]) • x) = (T (-a) : ℤ[T;T⁻¹]) • β x) ∧
      β (of (regular 𝒜) isFGProjective_regular) =
        of (regular 𝒜) isFGProjective_regular := by
  obtain rfl : β = dualHom ψ hψ hdeg := (existsUnique_bar hψ hψψ hdeg).unique hβ
    fun P Q hP hQ b h => dualHom_of hψ hψψ hdeg hP hQ h
  refine ⟨DFunLike.congr_fun (show (dualHom ψ hψ hdeg).comp (dualHom ψ hψ hdeg) = .id _ from
    hom_ext_ofIdem fun n D => ?_), dualHom_T_smul ψ hψ hdeg, ?_⟩
  · rw [AddMonoidHom.comp_apply, dualHom_ofIdem, dualHom_ofIdem]
    refine congrArg ofIdem (IdemModule.Datum.ext' (neg_neg _) ?_)
    ext i j
    exact hψψ _
  · obtain ⟨b, hb⟩ := exists_isDual_regular hψ hψψ hdeg
    exact dualHom_of hψ hψψ hdeg _ _ hb

end Bar

section Retraction

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- Let `A` be a graded ring with ring homomorphisms `φ : K → A`, with values of degree zero,
and `χ : A → K`, vanishing in nonzero degrees, such that `χ ∘ φ` is the identity and `φ ∘ χ`
fixes the elements of degree at most zero, where `K` is a principal ideal domain (a field):
`A` has nothing in negative degrees and `K` in degree zero. Then the Grothendieck group of `A`
is a free module of rank one over the Laurent polynomials, with basis the class of `A`. -/
theorem existsUnique_smul_of_regular_eq_of_retraction {K : Type v} [CommRing K] [IsDomain K]
    [IsPrincipalIdealRing K] (φ : K →+* A) (χ : A →+* K) (hφ : ∀ c, φ c ∈ 𝒜 0)
    (hχ : ∀ (m : ℤ) (a : A), m ≠ 0 → a ∈ 𝒜 m → χ a = 0) (h : ∀ c, χ (φ c) = c)
    (hfix : ∀ (m : ℤ) (a : A), m ≤ 0 → a ∈ 𝒜 m → φ (χ a) = a) (x : GradedK0 𝒜) :
    ∃! p : LaurentPolynomial ℤ, p • of (regular 𝒜) isFGProjective_regular = x := by
  let φ' : K →+ A := φ
  let χ' : A →+ K := χ
  have hφ' : ∀ a b, φ' (a * b) = φ' a * φ' b := fun a b => map_mul φ a b
  have hχ' : ∀ a b, χ' (a * b) = χ' a * χ' b := fun a b => map_mul χ a b
  have hdegφ : ∀ (m : ℤ) (c : K), c ∈ trivialGrading K m → φ' c ∈ 𝒜 m := by
    intro m c hc
    by_cases hm : m = 0
    · subst hm
      exact hφ c
    · rw [(mem_trivialGrading_of_ne hm).1 hc, map_zero]
      exact zero_mem _
  have hdegχ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → χ' a ∈ trivialGrading K m := by
    intro m a ha
    by_cases hm : m = 0
    · subst hm
      exact mem_trivialGrading_zero _
    · exact (mem_trivialGrading_of_ne hm).2 (hχ m a hm ha)
  have hFG : ∀ y : GradedK0 𝒜, mapHom φ' hφ' hdegφ (mapHom χ' hχ' hdegχ y) = y :=
    mapHom_mapHom_of_retraction φ' hφ' hdegφ χ' hχ' hdegχ h hfix
  have hGF : ∀ y : GradedK0 (trivialGrading K),
      mapHom χ' hχ' hdegχ (mapHom φ' hφ' hdegφ y) = y :=
    mapHom_mapHom_of_leftInverse φ' hφ' hdegφ χ' hχ' hdegχ h
  have hF1 : mapHom φ' hφ' hdegφ
      (of (concentrated (K := K) K 0) (isFGProjective_concentrated K 0)) =
      of (regular 𝒜) isFGProjective_regular :=
    mapHom_of_regular φ' hφ' hdegφ (map_one φ)
  obtain ⟨p, hp, hpu⟩ := existsUnique_smul_of_concentrated_eq K (mapHom χ' hχ' hdegχ x)
  refine ⟨p, ?_, fun q hq => hpu q ?_⟩
  · change p • of (regular 𝒜) isFGProjective_regular = x
    rw [← hF1, ← mapHom_smul, hp, hFG]
  · change q • of (concentrated (K := K) K 0) (isFGProjective_concentrated K 0) =
      mapHom χ' hχ' hdegχ x
    have hq' : q • of (regular 𝒜) isFGProjective_regular = x := hq
    rw [← hq', mapHom_smul, ← hF1, hGF]

end Retraction

section Polynomial

open AddMonoidAlgebra

variable (K : Type u) [CommRing K]

/-- In the polynomial ring `K[x]`, written as the monoid algebra of `ℕ` and graded so that `x`
has degree `2`, the monomial `c x ^ n` has degree `2 n`. -/
theorem single_mem_regular_polynomial_deg (n : ℕ) (c : K) :
    (single n c : AddMonoidAlgebra K ℕ) ∈
      (regular (gradeBy K (multiplesHom ℤ (2 : ℤ)))).deg (2 * n) := by
  have h := single_mem_gradeBy (R := K) (multiplesHom ℤ (2 : ℤ)) n c
  rw [multiplesHom_apply, nsmul_eq_mul, mul_comm] at h
  exact h

/-- The variable `x` of the polynomial ring `K[x]` has degree `2` and no other degree: the
ring is not concentrated in degree `0`. -/
theorem single_one_mem_regular_polynomial_deg_iff [Nontrivial K] (m : ℤ) :
    (single 1 1 : AddMonoidAlgebra K ℕ) ∈
      (regular (gradeBy K (multiplesHom ℤ (2 : ℤ)))).deg m ↔ m = 2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hm
    have h1 := single_mem_regular_polynomial_deg K 1 1
    have h2 : (single 1 1 : AddMonoidAlgebra K ℕ) = 0 :=
      eq_zero_of_mem_deg_of_mem_deg (regular (gradeBy K (multiplesHom ℤ (2 : ℤ)))) (i := m)
        (j := 2 * (1 : ℕ)) (by simpa using hm) h h1
    have h3 : (1 : K) = 0 := by
      simpa using congrArg (fun q : AddMonoidAlgebra K ℕ => q.coeff 1) h2
    exact one_ne_zero h3
  · subst h
    exact single_mem_regular_polynomial_deg K 1 1

/-- The constant term is a ring homomorphism from the polynomial ring `K[x]` to `K` that
vanishes on the elements of nonzero degree. -/
theorem exists_ringHom_polynomial :
    ∃ χ : AddMonoidAlgebra K ℕ →+* K, ∀ (m : ℤ) (a : AddMonoidAlgebra K ℕ), m ≠ 0 →
      a ∈ gradeBy K (multiplesHom ℤ (2 : ℤ)) m → χ a = 0 := by
  refine ⟨(AddMonoidAlgebra.lift K K ℕ (powersHom K (0 : K))).toRingHom, fun m a hm ha => ?_⟩
  change AddMonoidAlgebra.lift K K ℕ (powersHom K (0 : K)) a = 0
  rw [AddMonoidAlgebra.lift_apply]
  refine Finset.sum_eq_zero fun n hn => ?_
  have h1 : multiplesHom ℤ (2 : ℤ) n = m := ha n hn
  have h2 : n ≠ 0 := by
    rintro rfl
    exact hm (by rw [← h1, map_zero])
  simp [h2]

/-- The graded rank on the Grothendieck group of the polynomial ring `K[x]`, with `x` in
degree `2`: a homomorphism to the Laurent polynomials over `K` that turns the shift of the
grading by `a` into the multiplication by `T ^ a` and sends the class of the ring to `1`. -/
theorem exists_hom_of_regular_polynomial :
    ∃ f : GradedK0 (gradeBy K (multiplesHom ℤ (2 : ℤ))) →+ LaurentPolynomial K,
      (∀ (a : ℤ) (x : GradedK0 (gradeBy K (multiplesHom ℤ (2 : ℤ)))),
        f ((T a : LaurentPolynomial ℤ) • x) = T a * f x) ∧
      f (of (regular (gradeBy K (multiplesHom ℤ (2 : ℤ)))) isFGProjective_regular) = 1 := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_polynomial K
  exact exists_hom_T_smul_and_of_regular (𝒜 := gradeBy K (multiplesHom ℤ (2 : ℤ))) χ hχ

/-- Over a commutative ring `K` of characteristic zero, the class of the polynomial ring
`K[x]`, with `x` in degree `2`, generates a free module over the Laurent polynomials: only the
zero polynomial sends it to zero. -/
theorem eq_zero_of_smul_of_regular_polynomial_eq_zero [CharZero K] (p : LaurentPolynomial ℤ)
    (hp : p • of (regular (gradeBy K (multiplesHom ℤ (2 : ℤ)))) isFGProjective_regular = 0) :
    p = 0 := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_polynomial K
  exact eq_zero_of_smul_of_regular_eq_zero (𝒜 := gradeBy K (multiplesHom ℤ (2 : ℤ))) χ hχ p hp

/-- Different powers of `T` send the class of the polynomial ring `K[x]`, with `x` in degree
`2`, to different classes: the shifts of the ring by different integers have different
classes. -/
theorem T_smul_of_regular_polynomial_eq_iff [Nontrivial K] (a b : ℤ) :
    (T a : LaurentPolynomial ℤ) •
        of (regular (gradeBy K (multiplesHom ℤ (2 : ℤ)))) isFGProjective_regular =
      (T b : LaurentPolynomial ℤ) •
        of (regular (gradeBy K (multiplesHom ℤ (2 : ℤ)))) isFGProjective_regular ↔ a = b := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_polynomial K
  exact T_smul_of_regular_eq_iff (𝒜 := gradeBy K (multiplesHom ℤ (2 : ℤ))) χ hχ a b

/-- The Grothendieck group of the polynomial ring `K[x]` over a principal ideal domain `K`
(a field, the integers), with `x` in degree `2`, is a free module of rank one over the Laurent
polynomials, with basis the class of the ring: every element is `p • [K[x]]` for exactly one
Laurent polynomial `p`, so every finitely generated graded projective module has the class of
a sum of shifts of the ring. -/
theorem existsUnique_smul_of_regular_polynomial_eq [IsDomain K] [IsPrincipalIdealRing K]
    (x : GradedK0 (gradeBy K (multiplesHom ℤ (2 : ℤ)))) :
    ∃! p : LaurentPolynomial ℤ,
      p • of (regular (gradeBy K (multiplesHom ℤ (2 : ℤ)))) isFGProjective_regular = x := by
  let χ : AddMonoidAlgebra K ℕ →+* K :=
    (AddMonoidAlgebra.lift K K ℕ (powersHom K (0 : K))).toRingHom
  have hχs : ∀ (n : ℕ) (c : K), χ (single n c) = if n = 0 then c else 0 := by
    intro n c
    change AddMonoidAlgebra.lift K K ℕ (powersHom K (0 : K)) (single n c) = _
    rw [AddMonoidAlgebra.lift_single]
    by_cases hn : n = 0
    · subst hn
      simp
    · simp [hn]
  have hsupp : ∀ (m : ℤ) (a : AddMonoidAlgebra K ℕ), m ≤ 0 →
      a ∈ gradeBy K (multiplesHom ℤ (2 : ℤ)) m → a = single 0 (a.coeff 0) := by
    intro m a hm ha
    have h1 : a.coeff.support ⊆ {0} := by
      intro n hn
      have h2 : multiplesHom ℤ (2 : ℤ) n = m := ha n hn
      rw [multiplesHom_apply, nsmul_eq_mul] at h2
      rw [Finset.mem_singleton]
      omega
    apply AddMonoidAlgebra.coeff_injective
    rw [AddMonoidAlgebra.coeff_single]
    exact Finsupp.support_subset_singleton.1 h1
  refine existsUnique_smul_of_regular_eq_of_retraction
    (𝒜 := gradeBy K (multiplesHom ℤ (2 : ℤ))) singleZeroRingHom χ (fun c => ?_)
    (fun m a hm ha => ?_) (fun c => ?_) (fun m a hm ha => ?_) x
  · have h := single_mem_gradeBy (R := K) (multiplesHom ℤ (2 : ℤ)) 0 c
    rwa [map_zero] at h
  · change AddMonoidAlgebra.lift K K ℕ (powersHom K (0 : K)) a = 0
    rw [AddMonoidAlgebra.lift_apply]
    refine Finset.sum_eq_zero fun n hn => ?_
    have h1 : multiplesHom ℤ (2 : ℤ) n = m := ha n hn
    have h2 : n ≠ 0 := by
      rintro rfl
      exact hm (by rw [← h1, map_zero])
    simp [h2]
  · exact (hχs 0 c).trans (if_pos rfl)
  · have h1 := hsupp m a hm ha
    change single 0 (χ a) = a
    rw [h1, hχs, if_pos rfl]

end Polynomial

section Laurent

open AddMonoidAlgebra

variable (K : Type u) [CommRing K]

/-- Over the Laurent polynomial ring `K[x, x⁻¹]`, graded by the exponent, the multiplication
by the unit `x` of degree `1` is an isomorphism from the ring with the grading shifted up by
`1` to the ring, so `T` fixes the class of the ring; over the polynomial ring it does not. -/
theorem T_smul_of_regular_laurent :
    (T 1 : LaurentPolynomial ℤ) •
        of (regular (grade K : ℤ → Submodule K (AddMonoidAlgebra K ℤ))) isFGProjective_regular =
      of (regular (grade K : ℤ → Submodule K (AddMonoidAlgebra K ℤ))) isFGProjective_regular := by
  have h1 : (single (1 : ℤ) (1 : K) : AddMonoidAlgebra K ℤ) * single (-1 : ℤ) (1 : K) = 1 := by
    rw [single_mul_single, add_neg_cancel, mul_one]
    rfl
  have h2 : (single (-1 : ℤ) (1 : K) : AddMonoidAlgebra K ℤ) * single (1 : ℤ) (1 : K) = 1 := by
    rw [single_mul_single, neg_add_cancel, mul_one]
    rfl
  let e : AddMonoidAlgebra K ℤ ≃ₗ[AddMonoidAlgebra K ℤ] AddMonoidAlgebra K ℤ :=
    { toFun := fun y => y * single (1 : ℤ) (1 : K)
      map_add' := fun y z => add_mul y z _
      map_smul' := fun r y => mul_assoc r y _
      invFun := fun y => y * single (-1 : ℤ) (1 : K)
      left_inv := fun y => (mul_assoc y _ _).trans (by rw [h1, mul_one])
      right_inv := fun y => (mul_assoc y _ _).trans (by rw [h2, mul_one]) }
  refine (T_smul_of_eq 1 isFGProjective_regular).trans (of_eq_of_iso (isoOfLinearEquiv
    (M := (regular (grade K : ℤ → Submodule K (AddMonoidAlgebra K ℤ))).shift 1)
    (N := regular (grade K : ℤ → Submodule K (AddMonoidAlgebra K ℤ))) e
    fun n (y : AddMonoidAlgebra K ℤ) => ⟨fun hy => ?_, fun hy => ?_⟩) _ _)
  · have h := SetLike.mul_mem_graded (A := (grade K : ℤ → Submodule K (AddMonoidAlgebra K ℤ)))
      (show y ∈ grade K (n - 1) from hy) (single_mem_grade (R := K) (1 : ℤ) (1 : K))
    rw [sub_add_cancel] at h
    exact h
  · have h := SetLike.mul_mem_graded (A := (grade K : ℤ → Submodule K (AddMonoidAlgebra K ℤ)))
      (show y * single (1 : ℤ) (1 : K) ∈ grade K n from hy)
      (single_mem_grade (R := K) (-1 : ℤ) (1 : K))
    rw [mul_assoc, h1, mul_one] at h
    exact h

end Laurent

section Grassmannian

open MvPolynomial FloerLinks.Webster

variable (K : Type u) [Field K] (a b : ℕ)

/-- The degrees of the Chern classes `cᵢ` of the tautological bundle, of rank `a`, and `c̄ⱼ` of the
quotient bundle, of rank `b`, of the Grassmannian of `a`-planes in a space of dimension `a + b`. -/
def chernDegree : Fin a ⊕ Fin b → ℤ :=
  Sum.elim (fun i => 2 * (i + 1)) fun j => 2 * (j + 1)

/-- The `r`-th term of `(1 + c₁ + ⋯ + c_a) (1 + c̄₁ + ⋯ + c̄_b)`. -/
noncomputable def chernProduct (r : ℕ) : MvPolynomial (Fin a ⊕ Fin b) K :=
  ∑ p ∈ Finset.antidiagonal r,
    (if p.1 = 0 then 1 else if h : p.1 - 1 < a then X (.inl ⟨p.1 - 1, h⟩) else 0) *
      (if p.2 = 0 then 1 else if h : p.2 - 1 < b then X (.inr ⟨p.2 - 1, h⟩) else 0)

/-- The relations of the Chern classes: the terms of positive degree of their product vanish. -/
noncomputable def chernIdeal : Ideal (MvPolynomial (Fin a ⊕ Fin b) K) :=
  Ideal.span {x | ∃ r, r ≠ 0 ∧ x = chernProduct K a b r}

attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem isWeightedHomogeneous_chernProduct (r : ℕ) :
    IsWeightedHomogeneous (chernDegree a b) (chernProduct K a b r) (2 * r : ℤ) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have h1 : IsWeightedHomogeneous (chernDegree a b)
      (if p.1 = 0 then 1 else if h : p.1 - 1 < a then X (.inl ⟨p.1 - 1, h⟩) else 0 :
        MvPolynomial (Fin a ⊕ Fin b) K) (2 * p.1 : ℤ) := by
    split_ifs with h h'
    · simpa [h] using isWeightedHomogeneous_one K (chernDegree a b)
    · convert isWeightedHomogeneous_X K (chernDegree a b) (.inl ⟨p.1 - 1, h'⟩) using 1
      simp [chernDegree]
      omega
    · exact isWeightedHomogeneous_zero K _ _
  have h2 : IsWeightedHomogeneous (chernDegree a b)
      (if p.2 = 0 then 1 else if h : p.2 - 1 < b then X (.inr ⟨p.2 - 1, h⟩) else 0 :
        MvPolynomial (Fin a ⊕ Fin b) K) (2 * p.2 : ℤ) := by
    split_ifs with h h'
    · simpa [h] using isWeightedHomogeneous_one K (chernDegree a b)
    · convert isWeightedHomogeneous_X K (chernDegree a b) (.inr ⟨p.2 - 1, h'⟩) using 1
      simp [chernDegree]
      omega
    · exact isWeightedHomogeneous_zero K _ _
  convert h1.mul h2 using 1
  rw [← hp]
  push_cast
  ring

/-- The components of a relation are relations. -/
theorem component_mem_chernIdeal (n : ℤ) (x : MvPolynomial (Fin a ⊕ Fin b) K)
    (hx : x ∈ chernIdeal K a b) :
    component (isInternal_toAddSubgroup (weightedHomogeneousSubmodule K (chernDegree a b))) n x ∈
      chernIdeal K a b := by
  have h : (chernIdeal K a b).IsHomogeneous (weightedHomogeneousSubmodule K (chernDegree a b)) :=
    Ideal.homogeneous_span _ _ fun x ⟨r, _, hr⟩ =>
      ⟨2 * r, hr ▸ isWeightedHomogeneous_chernProduct K a b r⟩
  classical
  rw [← DirectSum.sum_support_decompose (weightedHomogeneousSubmodule K (chernDegree a b)) x,
    map_sum]
  refine sum_mem fun i _ => ?_
  have hi : (DirectSum.decompose (weightedHomogeneousSubmodule K (chernDegree a b)) x i :
      MvPolynomial (Fin a ⊕ Fin b) K) ∈
        (weightedHomogeneousSubmodule K (chernDegree a b) i).toAddSubgroup := SetLike.coe_mem _
  by_cases hn : i = n
  · subst hn
    rw [component_of_mem _ hi]
    exact h i hx
  · rw [component_of_mem_ne _ hi hn]
    exact zero_mem _

/-- The cohomology ring of the Grassmannian of `a`-planes in a space of dimension `a + b`. -/
abbrev GrassmannianRing : Type u :=
  MvPolynomial (Fin a ⊕ Fin b) K ⧸ chernIdeal K a b

/-- Its grading, in which `cᵢ` has degree `2 i`. -/
noncomputable abbrev grassmannianGrading (n : ℤ) : Submodule K (GrassmannianRing K a b) :=
  quotientGrading (weightedHomogeneousSubmodule K (chernDegree a b)) (chernIdeal K a b) n

noncomputable instance : GradedAlgebra (grassmannianGrading K a b) :=
  quotientGradedAlgebra _ (component_mem_chernIdeal K a b)

/-- The Grothendieck group of the cohomology ring of a Grassmannian is free of rank one over the
Laurent polynomials, on the class of the ring. -/
theorem existsUnique_smul_of_grassmannian (x : GradedK0 (grassmannianGrading K a b)) :
    ∃! p : LaurentPolynomial ℤ,
      p • of (regular (grassmannianGrading K a b)) isFGProjective_regular = x := by
  have hχ : ∀ x ∈ chernIdeal K a b, constantCoeff x = 0 := fun x hx => by
    refine (Ideal.span_le (I := RingHom.ker constantCoeff)).2 ?_ hx
    rintro _ ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, chernProduct, map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [map_mul]
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · have h2 : p.2 ≠ 0 := by omega
      rw [if_neg h2]
      split_ifs <;> simp
    · rw [if_neg h.ne']
      split_ifs <;> simp
  let χ : GrassmannianRing K a b →+* K := Ideal.Quotient.lift _ constantCoeff hχ
  have hpos : ∀ i, 0 < chernDegree a b i := by
    rintro (i | i) <;> simp [chernDegree]
  have hconst : ∀ (m : ℤ) (p : MvPolynomial (Fin a ⊕ Fin b) K), m ≤ 0 →
      p ∈ weightedHomogeneousSubmodule K (chernDegree a b) m →
        MvPolynomial.C (constantCoeff p) = p := by
    intro m p hm hp
    ext d
    rw [coeff_C]
    split_ifs with h
    · rw [← h]
      rfl
    · by_contra hd
      have h1 := hp (Ne.symm hd)
      rw [Finsupp.weight_apply] at h1
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Ne.symm h)
      have h2 : 0 < d.sum fun i c => c • chernDegree a b i := by
        refine Finset.sum_pos' (fun j _ => nsmul_nonneg (hpos j).le _) ⟨i, ?_, ?_⟩
        · exact Finsupp.mem_support_iff.2 hi
        · exact nsmul_pos (hpos i) hi
      omega
  refine existsUnique_smul_of_regular_eq_of_retraction (𝒜 := grassmannianGrading K a b)
    (algebraMap K (GrassmannianRing K a b)) χ (fun c => ?_) (fun m x hm hx => ?_) (fun c => ?_)
    (fun m x hm hx => ?_) x
  · exact SetLike.algebraMap_mem_graded (grassmannianGrading K a b) c
  · obtain ⟨p, hp, rfl⟩ := hx
    by_contra h
    exact hm ((hp h).symm.trans (map_zero _))
  · exact constantCoeff_C _ c
  · obtain ⟨p, hp, rfl⟩ := hx
    exact congrArg (Ideal.Quotient.mk (chernIdeal K a b)) (hconst m p hm hp)

/-- **The representation of dimension `N + 1`.** The Grothendieck groups of the cohomology rings of
the Grassmannians of `a`-planes in a space of dimension `N`, for `0 ≤ a ≤ N`, are together a free
module of rank `N + 1` over the Laurent polynomials. -/
theorem finrank_grassmannian (N : ℕ) :
    Module.Free (LaurentPolynomial ℤ)
        (∀ a : Fin (N + 1), GradedK0 (grassmannianGrading K a (N - a))) ∧
      Module.finrank (LaurentPolynomial ℤ)
        (∀ a : Fin (N + 1), GradedK0 (grassmannianGrading K a (N - a))) = N + 1 := by
  let e : (Fin (N + 1) → LaurentPolynomial ℤ) ≃ₗ[LaurentPolynomial ℤ]
      ∀ a : Fin (N + 1), GradedK0 (grassmannianGrading K a (N - a)) :=
    LinearEquiv.piCongrRight fun a => LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton (LaurentPolynomial ℤ) _
        (of (regular (grassmannianGrading K a (N - a))) isFGProjective_regular))
      (Function.bijective_iff_existsUnique _ |>.2 (existsUnique_smul_of_grassmannian K a (N - a)))
  exact ⟨.of_equiv e, e.finrank_eq.symm.trans (Module.finrank_fin_fun _)⟩

end Grassmannian

section KrullSchmidt

open CategoryTheory.Limits

/-- For a graded algebra over a field with finite-dimensional components that vanish in low
degrees, the Grothendieck group is free over the Laurent polynomials: a basis is formed by the
classes of finitely generated projective modules with local endomorphism rings, one from each
class up to isomorphism and shift. -/
theorem exists_basis_of_isLocalRing_end {k : Type v} [Field k] {A : Type u} [Ring A]
    [Algebra k A] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
    (hbdd : ∃ m₀ : ℤ, ∀ m < m₀, 𝒜 m = ⊥) (hfin : ∀ m, Module.Finite k (𝒜 m)) :
    ∃ (B : Type (u + 1)) (P : B → GradedModuleCatB 𝒜) (hP : ∀ b, isFGProjective 𝒜 (P b))
      (β : Module.Basis B (LaurentPolynomial ℤ) (GradedK0 𝒜)),
      (∀ b, IsLocalRing (End (P b))) ∧ (∀ b, β b = of (P b) (hP b)) ∧
      (∀ M : GradedModuleCatB 𝒜, isFGProjective 𝒜 M → IsLocalRing (End M) →
        ∃ (b : B) (s : ℤ), Nonempty (M ≅ (P b).shift s)) ∧
      ∀ (b b' : B) (s : ℤ), Nonempty (P b ≅ (P b').shift s) → b = b' ∧ s = 0 := by
  obtain ⟨B, P, hloc, hrep, hdec, hinj⟩ := SplitK0.exists_representatives_of_isLocalRing
    (C := (isFGProjective 𝒜).FullSubcategory)
    (fun X => exists_iso_biproduct_isLocalRing_end hfin X)
    (fun X s hX he => by
      obtain ⟨e⟩ := he
      exact eq_zero_of_iso_shift_of_isFGProjective hbdd X (not_isZero_of_isLocalRing_end hX) e)
  obtain ⟨β, hβ⟩ := SplitK0.exists_basis_laurent_of_isLocalRing P hloc hdec hinj
  refine ⟨B, fun b => (P b).obj, fun b => (P b).property, β, fun b => ?_, hβ,
    fun M hM hMloc => ?_, fun b b' s he => ?_⟩
  · have := hloc b
    exact isLocalRing_end_obj_of_fullyFaithful (isFGProjective 𝒜).ι (P b)
  · have hMloc' : IsLocalRing (End (ObjectProperty.FullSubcategory.mk M hM :
        (isFGProjective 𝒜).FullSubcategory)) :=
      (Functor.isLocalRing_end_obj_iff (isFGProjective 𝒜).ι _).1 hMloc
    obtain ⟨b, s, ⟨e⟩⟩ := hrep _ hMloc'
    exact ⟨b, s, ⟨(isFGProjective 𝒜).ι.mapIso e ≪≫
      ((isFGProjective 𝒜).ι.commShiftIso s).app (P b)⟩⟩
  · obtain ⟨e⟩ := he
    exact hinj b b' s ⟨(isFGProjective 𝒜).isoMk
      (e ≪≫ (((isFGProjective 𝒜).ι.commShiftIso s).app (P b')).symm)⟩

/-- The Grothendieck group of a Khovanov–Lauda–Rouquier algebra over a field, for a form that
is positive on the colours in use, is free over the Laurent polynomials on the classes of
modules with local endomorphism rings, which are indecomposable. -/
theorem exists_basis_klrAlgebra {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
    [DecidableEq I] (ν : Multiset I) (hpos : ∀ i ∈ ν, 0 < c i i) :
    ∃ (B : Type (max u v + 1)) (P : B → GradedModuleCatB (KLRAlgebra.grading c Q ν))
      (hP : ∀ b, isFGProjective (KLRAlgebra.grading c Q ν) (P b))
      (β : Module.Basis B (LaurentPolynomial ℤ) (GradedK0 (KLRAlgebra.grading c Q ν))),
      (∀ b, IsLocalRing (End (P b))) ∧ ∀ b, β b = of (P b) (hP b) := by
  obtain ⟨m₀, hbdd, hfin⟩ := KLRAlgebra.exists_grading_eq_bot_and_finite (c := c) (Q := Q) hpos
  obtain ⟨B, P, hP, β, h1, h2, -, -⟩ := exists_basis_of_isLocalRing_end ⟨m₀, hbdd⟩ hfin
  exact ⟨B, P, hP, β, h1, h2⟩

end KrullSchmidt

section DualBases

variable {k : Type v} {A : Type u} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- **Schur's lemma.**  Over an algebraically closed field the endomorphisms of a graded simple
module are the scalars, if the components of the algebra are finite-dimensional. -/
theorem isSplit_of_isAlgClosed (hfin : ∀ m, Module.Finite k (𝒜 m)) : IsSplit k 𝒜 := by
  intro L hL f
  obtain ⟨n, x, hx, hx0⟩ := hL.exists_mem_deg_ne_zero
  have : Module.Finite A L := ⟨⟨{x}, by simpa using hL.span_singleton_eq_top hx hx0⟩⟩
  have : Module.Finite k (End L) := finite_hom hfin L L
  have : Nontrivial (End L) := ⟨𝟙 L, 0, fun h => hx0 (congrArg (fun g : L ⟶ L => g.1 x) h)⟩
  obtain ⟨c, hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k (show End L from f)
  have h0 : c • 𝟙 L - f = 0 := by
    by_contra h
    refine hc ((isUnit_iff_isIso _).2 ?_)
    have hbij : Function.Bijective (c • 𝟙 L - f).1 :=
      ⟨(injective_iff_map_eq_zero _).2 fun y hy => by
        by_contra hy0
        exact h (hL.eq_zero_of_apply_eq_zero _ hy0 hy), hL.surjective_of_ne_zero _ h⟩
    exact (isoOfBijective _ hbij).isIso_hom
  exact ⟨c, fun y => (congrArg (fun g : L ⟶ L => g.1 y) (sub_eq_zero.1 h0)).symm⟩

/-- **Dual bases.**  Over an algebraically closed field `k`, for a graded algebra with
finite-dimensional components, zero in all degrees far enough below zero: let `L b` be the graded
simple modules up to isomorphism and shift, and `P b` their projective covers.  The classes of the
`P b` are a basis over the Laurent polynomials, dual to the simple modules: the coefficient of
`T ^ s * [P b]` in `[X]` is the dimension of `Hom(X, (L b)⟦s⟧)`. -/
theorem exists_dual_bases (hbdd : ∃ m₀ : ℤ, ∀ m < m₀, 𝒜 m = ⊥)
    (hfin : ∀ m, Module.Finite k (𝒜 m)) :
    ∃ (B : Type (u + 1)) (P L : B → GradedModuleCatB 𝒜) (hP : ∀ b, isFGProjective 𝒜 (P b))
      (β : Module.Basis B (LaurentPolynomial ℤ) (KTheory.GradedK0 𝒜)),
      (∀ b, IsLocalRing (End (P b))) ∧ (∀ b, (L b).IsSimple) ∧
      (∀ b, ∃ π : P b ⟶ L b, Function.Surjective π.1) ∧
      (∀ S : GradedModuleCatB 𝒜, S.IsSimple → ∃ (b : B) (s : ℤ), Nonempty (S ≅ (L b).shift s)) ∧
      (∀ (b b' : B) (s : ℤ), Nonempty (L b ≅ (L b').shift s) → b = b' ∧ s = 0) ∧
      (∀ b, β b = KTheory.GradedK0.of (P b) (hP b)) ∧
      ∀ (X : GradedModuleCatB 𝒜) (hX : isFGProjective 𝒜 X) (b : B) (s : ℤ),
        (β.repr (KTheory.GradedK0.of X hX) b).coeff s =
          (Module.finrank k (X ⟶ (L b).shift s) : ℤ) :=
  exists_basis_projective_covers hbdd hfin (isSplit_of_isAlgClosed hfin)

end DualBases

section Pairing

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜]

/-- **The pairing with a module**: let `A` be a graded algebra over a field `k` with
finite-dimensional components.  For every finitely generated graded module `M` the graded dimension
of `HOM(P, M)` depends only on the class of `P`, and additively. -/
theorem existsUnique_pairing (h𝒜 : ∀ n, Module.Finite k (𝒜 n)) (M : GradedModuleCatB 𝒜)
    [Module.Finite A M] :
    ∃! f : GradedK0 𝒜 →+ ℤ → ℤ, ∀ (P : GradedModuleCatB 𝒜) (hP : isFGProjective 𝒜 P) (n : ℤ),
      f (of P hP) n = Module.finrank k (P ⟶ M⟦n⟧) := by
  have hfin : ∀ (P : GradedModuleCatB 𝒜) (n : ℤ), isFGProjective 𝒜 P →
      Module.Finite k (P ⟶ M⟦n⟧) := fun P n hP =>
    have := hP.1
    have : Module.Finite A (M⟦n⟧ : GradedModuleCatB 𝒜) := ‹Module.Finite A M›
    finite_hom h𝒜 P _
  refine (existsUnique_congr fun f => ?_).1 (existsUnique_hom
    (fun P _ n => (Module.finrank k (P ⟶ M⟦n⟧) : ℤ)) (fun P Q _ _ ⟨e⟩ => ?_) fun P Q hP hQ _ => ?_)
  · exact forall₂_congr fun P hP => funext_iff
  · exact funext fun n => congrArg Nat.cast (Linear.homCongr k e (Iso.refl _)).finrank_eq
  · refine funext fun n => ?_
    have := hfin P n hP
    have := hfin Q n hQ
    rw [Pi.add_apply, ← Nat.cast_add, ← Module.finrank_prod]
    refine congrArg Nat.cast (LinearEquiv.finrank_eq ?_)
    exact
      { toFun := fun f => ((prodBicone P Q).inl ≫ f, (prodBicone P Q).inr ≫ f)
        invFun := fun f => (prodBicone P Q).fst ≫ f.1 + (prodBicone P Q).snd ≫ f.2
        left_inv := fun f => hom_ext_apply fun x => (map_add f.1 _ _).symm.trans
          (congrArg f.1 (Prod.ext (add_zero x.1) (zero_add x.2)))
        right_inv := fun f => by ext1 <;> simp
        map_add' := fun f g => Prod.ext (Preadditive.comp_add _ _ _ _ f g)
          (Preadditive.comp_add _ _ _ _ f g)
        map_smul' := fun a f => Prod.ext (Linear.comp_smul _ _ _ _ a f)
          (Linear.comp_smul _ _ _ _ a f) }

end Pairing

section TensorPairing

open scoped TensorProduct

/-- A finitely generated graded projective module has a dual basis of homogeneous elements and
homogeneous linear forms. -/
theorem exists_dualBasis {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℤ → σ} [GradedRing 𝒜] {P : GradedModuleCatB 𝒜} (hP : isFGProjective 𝒜 P) :
    ∃ (r : ℕ) (d : Fin r → ℤ) (x : Fin r → P) (φ : Fin r → P →ₗ[A] A),
      (∀ i, x i ∈ P.deg (d i)) ∧ (∀ i m p, p ∈ P.deg m → φ i p ∈ 𝒜 (m - d i)) ∧
      ∀ p, ∑ i, φ i p • x i = p := by
  obtain ⟨r, D, ⟨e⟩⟩ := IdemModule.Datum.exists_iso_module ⟨P, hP⟩
  have hv : ∀ v : IdemModule.carrier D.matrix, ∀ j, ∑ i, (v : Fin r → A) i * D.matrix i j =
      (v : Fin r → A) j := fun v j => congrFun (IdemModule.mem_carrier.1 v.2) j
  let y : Fin r → IdemModule.carrier D.matrix := fun i =>
    ⟨D.matrix i, IdemModule.mem_carrier.2 (congrFun D.idem i)⟩
  have hy : ∀ v : IdemModule.carrier D.matrix, ∑ i, (v : Fin r → A) i • y i = v := fun v => by
    ext j
    simpa [y, Finset.sum_apply] using hv v j
  let ℓ : P ≃ₗ[A] IdemModule.carrier D.matrix := linearEquivOfIso e
  have hℓ : ∀ n p, ℓ p ∈ D.module.deg n ↔ p ∈ P.deg n := fun n p =>
    (linearEquivOfIso_mem_deg e n p).symm
  refine ⟨r, D.shift, fun i => ℓ.symm (y i), fun i => ((LinearMap.proj i).comp
    (IdemModule.carrier D.matrix).subtype).comp ℓ.toLinearMap, fun i => ?_, fun i m p hp => ?_,
    fun p => ℓ.injective ?_⟩
  · refine (hℓ _ _).1 ?_
    rw [ℓ.apply_symm_apply]
    exact fun j => D.homog i j
  · exact (hℓ m p).2 hp i
  · rw [map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    exact hy (ℓ p)

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜]

/-- A graded module over an algebra over `k` is a vector space over `k`. -/
@[reducible]
def scalars (M : GradedModuleCatB 𝒜) : Module k M :=
  Module.compHom M (algebraMap k A)

attribute [local instance] scalars

/-- The relations `p a ⊗ m = p ⊗ a m` of the tensor product `P^ψ ⊗_A M`, where `a` acts on `P^ψ` on
the right as `ψ(a)` acts on `P` on the left. -/
def balanced (ψ : A →ₗ[k] A) (P M : GradedModuleCatB 𝒜) : Submodule k (P ⊗[k] M) :=
  Submodule.span k {t | ∃ (a : A) (p : P) (m : M), t = (ψ a • p) ⊗ₜ m - p ⊗ₜ (a • m)}

/-- The component of degree `n` of the tensor product `P^ψ ⊗_A M`. -/
def tensorDeg (ψ : A →ₗ[k] A) (P M : GradedModuleCatB 𝒜) (n : ℤ) :
    Submodule k ((P ⊗[k] M) ⧸ balanced ψ P M) :=
  Submodule.span k {t | ∃ (i j : ℤ) (p : P) (m : M), i + j = n ∧ p ∈ P.deg i ∧ m ∈ M.deg j ∧
    t = (balanced ψ P M).mkQ (p ⊗ₜ m)}

variable {ψ : A →ₗ[k] A} (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a) (hψψ : ∀ a, ψ (ψ a) = a)
  (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m)

include hψ hψψ hdeg in
/-- The tensor product `P^ψ ⊗_A M` is `HOM(P̄, M)`, for the dual `P̄` of `P`. -/
theorem finrank_tensorDeg {P Q : GradedModuleCatB 𝒜} (hP : isFGProjective 𝒜 P)
    {b : Q ≃+ (P →ₗ[A] A)} (h : IsDual ψ.toAddMonoidHom P Q b) (M : GradedModuleCatB 𝒜) (n : ℤ) :
    Module.finrank k (tensorDeg ψ P M n) = Module.finrank k (Q ⟶ M⟦-n⟧) := by
  obtain ⟨r, d, x, φ, hx, hφ, hb⟩ := exists_dualBasis hP
  let y : Fin r → Q := fun i => b.symm (φ i)
  have hby : ∀ i, b (y i) = φ i := fun i => b.apply_symm_apply _
  have hy : ∀ i, y i ∈ Q.deg (-d i) := fun i => (h.mem_deg_iff _ _).2 fun m p hp => by
    rw [hby, neg_add_eq_sub]
    exact hφ i m p hp
  have hψc : ∀ (c : k) (a : A), ψ (algebraMap k A c * a) = algebraMap k A c * ψ a := fun c a => by
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  -- the element of the tensor product given by a homomorphism
  let G : (Q ⟶ M⟦-n⟧) →ₗ[k] (P ⊗[k] M) ⧸ balanced ψ P M :=
    { toFun := fun g => ∑ i, (balanced ψ P M).mkQ (x i ⊗ₜ (show M from g.1 (y i)))
      map_add' := fun g g' => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← map_add, ← TensorProduct.tmul_add]; rfl
      map_smul' := fun c g => by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← map_smul, ← TensorProduct.tmul_smul]; rfl }
  have hG : ∀ g : Q ⟶ M⟦-n⟧, G g =
      ∑ i, (balanced ψ P M).mkQ (x i ⊗ₜ (show M from g.1 (y i))) := fun _ => rfl
  -- the value of a homomorphism at an element of the dual
  have hev : ∀ z : Q, ∃ E : (P ⊗[k] M) ⧸ balanced ψ P M →ₗ[k] M, ∀ p m,
      E ((balanced ψ P M).mkQ (p ⊗ₜ m)) = ψ (b z p) • m := by
    intro z
    let B : P →ₗ[k] M →ₗ[k] M := LinearMap.mk₂ k (fun p m => ψ (b z p) • m)
      (fun p p' m => by rw [map_add, map_add, add_smul])
      (fun c p m => by
        change ψ (b z (algebraMap k A c • p)) • m = algebraMap k A c • ψ (b z p) • m
        rw [map_smul, smul_eq_mul, hψc, mul_smul])
      (fun p m m' => smul_add _ _ _)
      (fun c p m => by
        change ψ (b z p) • algebraMap k A c • m = algebraMap k A c • ψ (b z p) • m
        rw [smul_smul, smul_smul, Algebra.commutes])
    refine ⟨(balanced ψ P M).liftQ (TensorProduct.lift B) ?_, fun p m => ?_⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, p, m, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.mk₂_apply, map_smul, smul_eq_mul,
        hψ, hψψ, mul_smul, sub_self]
    · exact TensorProduct.lift.tmul (f' := B) p m
  have hinj : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).2 fun g hg => hom_ext_apply fun z => ?_
    obtain ⟨E, hE⟩ := hev z
    have h1 : ∑ i, ψ (b z (x i)) • y i = z := b.injective (LinearMap.ext fun p => by
      rw [map_sum, LinearMap.sum_apply]
      conv_rhs => rw [← hb p, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h.smul_apply, hby, map_smul, smul_eq_mul]
      exact congrArg (φ i p * ·) (hψψ _))
    have h2 := congrArg E hg
    rw [map_zero, hG, map_sum] at h2
    rw [← h1, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
    rw [map_smul, hE]
    rfl
  have hbal : ∀ (a : A) (p : P) (m : M), (balanced ψ P M).mkQ (p ⊗ₜ (a • m)) =
      (balanced ψ P M).mkQ ((ψ a • p) ⊗ₜ m) := fun a p m =>
    ((Submodule.Quotient.eq (balanced ψ P M)).2
      (Submodule.subset_span (show _ ∈ _ from ⟨a, p, m, rfl⟩))).symm
  have hrange : LinearMap.range G = tensorDeg ψ P M n := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨g, rfl⟩
      rw [hG]
      refine sum_mem fun i _ => Submodule.subset_span
        ⟨d i, n - d i, x i, g.1 (y i), by ring, hx i, ?_, rfl⟩
      have h1 : g.1 (y i) ∈ M.deg (-d i - -n) := g.2 _ _ (hy i)
      rwa [show -d i - -n = n - d i by ring] at h1
    · rintro _ ⟨i, j, p, m, rfl, hp, hm, rfl⟩
      let v : Q →ₗ[A] M :=
        { toFun := fun z => ψ (b z p) • m
          map_add' := fun z z' => by rw [map_add, LinearMap.add_apply, map_add, add_smul]
          map_smul' := fun a z => by
            rw [h.smul_apply, hψ]
            exact (congrArg (fun x => (x * _) • m) (hψψ a)).trans (mul_smul a _ m) }
      refine ⟨ofLinearMap (N := M⟦-(i + j)⟧) v fun l z hz => ?_, ?_⟩
      · have h1 := M.smul_mem (hdeg _ _ ((h.mem_deg_iff l z).1 hz i p hp)) hm
        rwa [show l + i + j = l - -(i + j) by ring] at h1
      · rw [hG]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans
          (congrArg _ ((TensorProduct.sum_tmul _ _ _).symm.trans (congrArg (· ⊗ₜ m) (hb p)))))
        refine (hbal _ _ _).trans ?_
        rw [hψψ, hby]
  rw [← hrange]
  exact (LinearEquiv.ofInjective G hinj).finrank_eq.symm

/-- Raising the degrees of `P` by `a` raises those of `P^ψ ⊗_A M` by `a`. -/
theorem tensorDeg_shift (ψ : A →ₗ[k] A) (P M : GradedModuleCatB 𝒜) (a n : ℤ) :
    tensorDeg ψ (P⟦a⟧) M n = tensorDeg ψ P M (n - a) := by
  refine congrArg (Submodule.span k) (Set.ext fun t => ⟨?_, ?_⟩)
  · rintro ⟨i, j, p, m, rfl, hp, hm, rfl⟩
    exact ⟨i - a, j, p, m, by ring, hp, hm, rfl⟩
  · rintro ⟨i, j, p, m, h, hp, hm, rfl⟩
    refine ⟨i + a, j, p, m, by linarith, ?_, hm, rfl⟩
    show p ∈ P.deg (i + a - a)
    rwa [add_sub_cancel_right]

theorem isScalarTower_scalars (M : GradedModuleCatB 𝒜) : IsScalarTower k A M :=
  ⟨fun c a m => by rw [Algebra.smul_def, mul_smul]; rfl⟩

/-- The component of degree `n` of a graded module, as a vector space over `k`. -/
def degSpace (M : GradedModuleCatB 𝒜) (n : ℤ) : Submodule k M :=
  { M.deg n with
    smul_mem' := fun c m hm => by
      have h := M.smul_mem (SetLike.algebraMap_mem_graded 𝒜 c) hm
      rwa [zero_add] at h }

/-- A finite-dimensional graded module has finitely many components that are not zero. -/
theorem finite_setOf_deg_ne_bot (M : GradedModuleCatB 𝒜) [Module.Finite k M] :
    {n | M.deg n ≠ ⊥}.Finite := by
  have hV : DirectSum.IsInternal (degSpace (k := k) M) :=
    isInternal_of_coe_eq (fun _ => rfl) M.isInternal
  refine (Submodule.finite_ne_bot_of_iSupIndep hV.submodule_iSupIndep).subset fun n hn h => hn ?_
  exact SetLike.coe_injective ((congrArg (fun W : Submodule k M => (W : Set M)) h :))

include hψ hψψ hdeg in
/-- **The pairing with finite-dimensional modules.**  For a graded algebra `A` over a field `k` with
finite-dimensional components and an anti-involution `ψ`, and a finite-dimensional graded module
`M`, there is exactly one map from the Grothendieck group to the Laurent polynomials that is linear
over the Laurent polynomials and sends the class of each finitely generated projective module `P` to
the graded dimension of `P^ψ ⊗_A M`. -/
theorem existsUnique_tensorPairing (h𝒜 : ∀ n, Module.Finite k (𝒜 n)) (M : GradedModuleCatB 𝒜)
    [Module.Finite k M] :
    ∃! f : GradedK0 𝒜 →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹],
      ∀ (P : GradedModuleCatB 𝒜) (hP : isFGProjective 𝒜 P) (n : ℤ),
        (f (of P hP)).coeff n = Module.finrank k (tensorDeg ψ P M n) := by
  have := isScalarTower_scalars (k := k) M
  have : Module.Finite A M := .of_restrictScalars_finite k A M
  obtain ⟨g, hg, -⟩ := existsUnique_pairing h𝒜 M
  obtain ⟨β, hβ, -⟩ := existsUnique_bar (ψ := ψ.toAddMonoidHom) hψ hψψ hdeg
  have hF : ∀ (P : GradedModuleCatB 𝒜) (hP : isFGProjective 𝒜 P) (n : ℤ),
      g (β (of P hP)) (-n) = Module.finrank k (tensorDeg ψ P M n) := fun P hP n => by
    obtain ⟨Q, b, hQ, h⟩ := exists_isDual (ψ := ψ.toAddMonoidHom) hψ hψψ hdeg hP
    rw [hβ P Q hP hQ b h, hg, finrank_tensorDeg hψ hψψ hdeg hP h]
  have hfin1 : ∀ (P : GradedModuleCatB 𝒜), isFGProjective 𝒜 P →
      (Function.support fun n => Module.finrank k (tensorDeg ψ P M n)).Finite := fun P hP => by
    obtain ⟨Q, b, hQ, h⟩ := exists_isDual (ψ := ψ.toAddMonoidHom) hψ hψψ hdeg hP
    obtain ⟨r, d, x, φ, hx, -, hb⟩ := exists_dualBasis hQ
    refine (Set.finite_iUnion fun i => (finite_setOf_deg_ne_bot (k := k) M).image (· - d i)).subset
      fun n hn => ?_
    by_contra hn'
    have h0 : ∀ i, M.deg (n + d i) = ⊥ := fun i => by
      by_contra hi
      exact hn' (Set.mem_iUnion.2 ⟨i, n + d i, hi, add_sub_cancel_right _ _⟩)
    have : Subsingleton (Q ⟶ M⟦-n⟧) := subsingleton_of_forall_eq 0 fun g => by
      refine hom_ext_apply fun y => ?_
      rw [← hb y, map_sum]
      refine (Finset.sum_eq_zero fun i _ => ?_).trans (map_zero (0 : Q ⟶ M⟦-n⟧).1).symm
      have h1 : g.1 (x i) ∈ M.deg (d i - -n) := g.2 _ _ (hx i)
      rw [show d i - -n = n + d i by ring, h0] at h1
      rw [map_smul, show g.1 (x i) = 0 from h1, smul_zero]
    exact hn ((finrank_tensorDeg hψ hψψ hdeg hP h M n).trans Module.finrank_zero_of_subsingleton)
  have hfin : ∀ x, (Function.support fun n => g (β x) (-n)).Finite := fun x => by
    obtain ⟨P, P', hP, hP', rfl⟩ := exists_eq_of_sub_of x
    refine ((hfin1 P hP).union (hfin1 P' hP')).subset fun n hn => ?_
    by_contra h
    rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at h
    refine hn ?_
    simp only [map_sub, Pi.sub_apply, hF, h.1, h.2, sub_self]
  let f : GradedK0 𝒜 →+ ℤ[T;T⁻¹] :=
    { toFun := fun x => .ofCoeff (Finsupp.ofSupportFinite (fun n => g (β x) (-n)) (hfin x))
      map_zero' := LaurentPolynomial.ext fun n => by
        change g (β 0) (-n) = 0
        rw [map_zero, map_zero, Pi.zero_apply]
      map_add' := fun x y => LaurentPolynomial.ext fun n => by
        change g (β (x + y)) (-n) = g (β x) (-n) + g (β y) (-n)
        rw [map_add, map_add, Pi.add_apply] }
  have hf : ∀ x n, (f x).coeff n = g (β x) (-n) := fun _ _ => rfl
  have hP : ∀ (P : GradedModuleCatB 𝒜) (hP : isFGProjective 𝒜 P) (n : ℤ),
      (f (of P hP)).coeff n = Module.finrank k (tensorDeg ψ P M n) := fun P hP n =>
    (hf _ n).trans (hF P hP n)
  have hT1 : ∀ (a : ℤ) (P : GradedModuleCatB 𝒜) (hP : isFGProjective 𝒜 P),
      f ((T a : ℤ[T;T⁻¹]) • of P hP) = T a * f (of P hP) := fun a P h => by
    refine LaurentPolynomial.ext fun n => ?_
    refine (congrArg (fun y => (f y).coeff n) (T_smul_of_eq a h)).trans ((hP (P⟦a⟧) h n).trans ?_)
    rw [tensorDeg_shift, coeff_T_mul, hP]
    rfl
  have hT : ∀ (a : ℤ) (x : GradedK0 𝒜), f ((T a : ℤ[T;T⁻¹]) • x) = T a * f x := fun a x => by
    obtain ⟨P, P', h, h', rfl⟩ := exists_eq_of_sub_of x
    rw [smul_sub, map_sub, map_sub, mul_sub, hT1, hT1]
  have hlin : ∀ (p : ℤ[T;T⁻¹]) (x : GradedK0 𝒜), f (p • x) = p • f x := fun p x => by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
    | C_mul_T m c =>
      rw [mul_smul, C_smul, map_zsmul, hT, smul_eq_mul, mul_assoc, smul_eq_C_mul]
  refine ⟨{ f with map_smul' := hlin }, hP, fun f' hf' => LinearMap.toAddMonoidHom_injective
    (hom_ext fun P => LaurentPolynomial.ext fun n => ?_)⟩
  exact (hf' P.obj P.property n).trans (hP P.obj P.property n).symm

include hψ hψψ hdeg in
/-- **Value.**  The class of the ring is paired with a module to the graded dimension of the
module. -/
theorem finrank_tensorDeg_regular (M : GradedModuleCatB 𝒜) (n : ℤ) :
    Module.finrank k (tensorDeg ψ (regular 𝒜) M n) = Module.finrank k (degSpace (k := k) M n) := by
  obtain ⟨b, hb⟩ := exists_isDual_regular (ψ := ψ.toAddMonoidHom) hψ hψψ hdeg
  rw [finrank_tensorDeg hψ hψψ hdeg isFGProjective_regular hb]
  let L : (regular 𝒜 ⟶ M⟦-n⟧) →ₗ[k] M :=
    { toFun := fun g => g.1 (1 : A)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := fun g g' h => hom_ext_apply fun (a : A) => by
    have h1 : ∀ g : regular 𝒜 ⟶ M⟦-n⟧, g.1 a = a • g.1 (1 : A) := fun g =>
      (congrArg (fun x : A => g.1 x) (mul_one a).symm).trans (g.1.map_smul a (1 : A))
    exact (h1 g).trans ((congrArg (fun m : (M⟦-n⟧ : GradedModuleCatB 𝒜) => a • m) h).trans
      (h1 g').symm)
  have hr : LinearMap.range L = degSpace M n := by
    ext m
    refine ⟨?_, fun hm => ⟨ofLinearMap (N := M⟦-n⟧) (LinearMap.toSpanSingleton A M m)
      fun i a ha => ?_, one_smul A m⟩⟩
    · rintro ⟨g, rfl⟩
      have h1 : g.1 (1 : A) ∈ M.deg (0 - -n) := g.2 0 (1 : A) (SetLike.one_mem_graded 𝒜)
      rwa [zero_sub, neg_neg] at h1
    · have h1 := M.smul_mem (mem_regular_deg.1 ha) hm
      rwa [← sub_neg_eq_add] at h1
  rw [← hr]
  exact (LinearEquiv.ofInjective L hL).finrank_eq

include hψ hψψ hdeg in
/-- **Linearity in the module.**  The graded dimension of `P^ψ ⊗_A M` is additive on short exact
sequences of modules `M`, and raising the degrees of `M` by `a` multiplies it by `T ^ a`. -/
theorem finrank_tensorDeg_of_shortExact (h𝒜 : ∀ n, Module.Finite k (𝒜 n)) {P : GradedModuleCatB 𝒜}
    (hP : isFGProjective 𝒜 P) {S : ShortComplex (GradedModuleCatB 𝒜)} (hS : S.ShortExact)
    [Module.Finite A S.X₂] (a n : ℤ) :
    Module.finrank k (tensorDeg ψ P S.X₂ n) =
        Module.finrank k (tensorDeg ψ P S.X₁ n) + Module.finrank k (tensorDeg ψ P S.X₃ n) ∧
      tensorDeg ψ P (S.X₂⟦a⟧) n = tensorDeg ψ P S.X₂ (n - a) := by
  constructor
  · obtain ⟨Q, b, hQ, h⟩ := exists_isDual (ψ := ψ.toAddMonoidHom) hψ hψψ hdeg hP
    have hQn : isFGProjective 𝒜 (Q⟦- -n⟧) := (isFGProjective_shift_iff _ Q).2 hQ
    have := hQn.1
    have := finite_hom h𝒜 (Q⟦- -n⟧) S.X₂
    have := hS.mono_f
    have := hS.epi_g
    rw [finrank_tensorDeg hψ hψψ hdeg hP h, finrank_tensorDeg hψ hψψ hdeg hP h,
      finrank_tensorDeg hψ hψψ hdeg hP h, ← (homShiftEquiv Q S.X₁ (-n)).finrank_eq,
      ← (homShiftEquiv Q S.X₂ (-n)).finrank_eq, ← (homShiftEquiv Q S.X₃ (-n)).finrank_eq]
    let F : (Q⟦- -n⟧ ⟶ S.X₁) →ₗ[k] (Q⟦- -n⟧ ⟶ S.X₂) := Linear.rightComp k _ S.f
    let G : (Q⟦- -n⟧ ⟶ S.X₂) →ₗ[k] (Q⟦- -n⟧ ⟶ S.X₃) := Linear.rightComp k _ S.g
    have hF : Function.Injective F := fun u v huv => (cancel_mono S.f).1 huv
    have hG : Function.Surjective G := fun v =>
      exists_lift_of_isFGProjective hQn S.g v (surjective_of_epi_hom S.g)
    have hFG : LinearMap.range F = LinearMap.ker G := by
      refine le_antisymm ?_ fun v hv => hS.exact.lift' v hv
      rintro _ ⟨u, rfl⟩
      show (u ≫ S.f) ≫ S.g = 0
      rw [Category.assoc, S.zero, Limits.comp_zero]
    rw [← G.finrank_range_add_finrank_ker, ← hFG, LinearMap.finrank_range_of_inj hF,
      LinearMap.range_eq_top.2 hG, finrank_top, add_comm]
  · refine congrArg (Submodule.span k) (Set.ext fun t => ⟨?_, ?_⟩)
    · rintro ⟨i, j, p, m, rfl, hp, hm, rfl⟩
      exact ⟨i, j - a, p, m, by ring, hp, hm, rfl⟩
    · rintro ⟨i, j, p, m, h, hp, hm, rfl⟩
      refine ⟨i, j + a, p, m, by linarith, hp, ?_, rfl⟩
      show m ∈ S.X₂.deg (j + a - a)
      rwa [add_sub_cancel_right]

end TensorPairing

end KTheory.GradedK0.Sanity
