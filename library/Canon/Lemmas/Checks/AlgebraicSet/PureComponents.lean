/-
The part of dimension `d` of the Zariski closure of a set, by irreducible components.
-/
import Canon.AlgebraicSet.PurePart
import Canon.Lemmas.AlgebraicSet.Dimension
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Components of the Zariski closure on an open subset and their dimensions

The library takes the part of dimension `d` of a set from the minimal primes of its vanishing ideal
and the Krull dimensions of their coordinate rings. `Checks.PureParts` describes it in affine space
by irreducible components. Here the same is done on an open subset with one equation `g ≠ 0`, such
as the torus, and for the closure of any subset: the part is the union of the components of
dimension `d` in the Zariski topology of the open subset.

* `Checks.PureComponents.IsBasicOpen`: such an open subset with its regular functions.
* `Checks.PureComponents.mem_purePart_iff`: the agreement.
-/

noncomputable section

namespace Checks.PureComponents

open MvPolynomial

variable {K σ U : Type*} [Field K]

/-- The set `U` is the open subset `g ≠ 0` of affine space, included by `ι`, with the quotients of
the polynomials by the powers of `g` as its regular functions `A`. -/
structure IsBasicOpen (ι : U → σ → K) (g : MvPolynomial σ K) (A : Subalgebra K (U → K)) : Prop where
  /-- The inclusion is injective. -/
  injective : Function.Injective ι
  /-- The subset is `g ≠ 0`. -/
  range_eq : Set.range ι = {x | eval x g ≠ 0}
  /-- The regular functions are the quotients. -/
  mem_iff : ∀ F : U → K, F ∈ A ↔
    ∃ (n : ℕ) (f : MvPolynomial σ K), ∀ u, F u * eval (ι u) g ^ n = eval (ι u) f

/-- An affine domain and its localisation at one element have the same dimension. -/
theorem ringKrullDim_eq_of_away {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra K R]
    [Algebra K S] [Algebra.FiniteType K R] [Algebra.FiniteType K S] (f : R →ₐ[K] S)
    (hf : Function.Injective f) {c : R} (hc : IsUnit (f c))
    (h : ∀ s : S, ∃ (n : ℕ) (r : R), s * f c ^ n = f r) : ringKrullDim R = ringKrullDim S := by
  have : IsDomain R := hf.isDomain f.toRingHom
  let _ : Algebra R S := f.toRingHom.toAlgebra
  have : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).2 hf
  have : Algebra.IsAlgebraic R S := ⟨fun s => by
    obtain ⟨n, r, hr⟩ := h s
    have hc0 : c ^ n ≠ 0 := pow_ne_zero n fun e => hc.ne_zero (by rw [e, map_zero])
    rw [← map_pow] at hr
    generalize c ^ n = b at hc0 hr
    refine ⟨.C b * .X - .C r, fun e => hc0 ?_, ?_⟩
    · simpa using congrArg (Polynomial.coeff · 1) e
    · have he (x : R) : algebraMap R S x = f x := rfl
      rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C, he, he,
        ← hr, mul_comm, sub_self]⟩
  obtain ⟨n, hn, hd⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim K (A := R)
  rw [hd]
  refine (Algebra.FiniteType.ringKrullDim_eq_of_trdeg_eq K ?_).symm
  have ht := lift_trdeg_add_eq K R S
  rw [trdeg_eq_zero (R := R) (A := S), hn] at ht
  simpa using ht.symm

/-- The coordinate rings of a prime of a localisation and of its inverse image have the same
dimension. -/
theorem ringKrullDim_quotient_eq_of_away {R S : Type*} [CommRing R] [CommRing S] [Algebra K R]
    [Algebra K S] [Algebra.FiniteType K R] [Algebra.FiniteType K S] (f : R →ₐ[K] S) {c : R}
    (hc : IsUnit (f c)) (h : ∀ s : S, ∃ (n : ℕ) (r : R), s * f c ^ n = f r) (Q : Ideal S)
    [Q.IsPrime] : ringKrullDim (R ⧸ Q.comap f) = ringKrullDim (S ⧸ Q) := by
  let f' : (R ⧸ Q.comap f) →ₐ[K] S ⧸ Q := Ideal.quotientMapₐ Q f le_rfl
  have hf (x : R) : f' (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk Q (f x) := rfl
  refine ringKrullDim_eq_of_away f' ((injective_iff_map_eq_zero f').2 fun x hx => ?_)
    (c := Ideal.Quotient.mk _ c) (hf c ▸ hc.map (Ideal.Quotient.mk Q)) fun s => ?_
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_comap.2
      (Ideal.Quotient.eq_zero_iff_mem.1 ((hf x).symm.trans hx)))
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨n, r, hr⟩ := h s
    exact ⟨n, Ideal.Quotient.mk _ r, by rw [hf, hf, ← hr, map_mul, map_pow]⟩

variable {ι : U → σ → K} {g : MvPolynomial σ K} {A : Subalgebra K (U → K)}

namespace IsBasicOpen

variable (h : IsBasicOpen ι g A)
include h

/-- The polynomial `g` has no zero on `U`. -/
theorem eval_ne_zero (u : U) : eval (ι u) g ≠ 0 := by
  have : ι u ∈ Set.range ι := ⟨u, rfl⟩
  rwa [h.range_eq] at this

/-- The polynomials as regular functions. -/
def polyHom : MvPolynomial σ K →ₐ[K] A :=
  (AlgHom.pi fun u => aeval (ι u)).codRestrict A fun f => (h.mem_iff _).2 ⟨0, f, by simp⟩

/-- The inverse of `g`. -/
theorem isUnit_polyHom : IsUnit (h.polyHom g) := by
  refine IsUnit.of_mul_eq_one ⟨fun u => (eval (ι u) g)⁻¹, (h.mem_iff _).2 ⟨1, 1, fun u => ?_⟩⟩
    (Subtype.ext (funext fun u => ?_))
  · simp [inv_mul_cancel₀ (h.eval_ne_zero u)]
  · exact mul_inv_cancel₀ (h.eval_ne_zero u)

/-- A regular function is a polynomial divided by a power of `g`. -/
theorem exists_mul_eq (F : A) : ∃ (n : ℕ) (f : MvPolynomial σ K),
    F * h.polyHom g ^ n = h.polyHom f := by
  obtain ⟨n, f, hf⟩ := (h.mem_iff _).1 F.2
  exact ⟨n, f, Subtype.ext (funext hf)⟩

/-- The ring of regular functions is the localisation at `g`. -/
theorem isLocalization [Infinite K] :
    @IsLocalization.Away _ _ g A _ h.polyHom.toRingHom.toAlgebra := by
  let _ := h.polyHom.toRingHom.toAlgebra
  have hm : ∀ f, algebraMap (MvPolynomial σ K) A f = h.polyHom f := fun _ => rfl
  refine ⟨?_, fun F => ?_, fun {x y} hxy => ⟨⟨g, 1, pow_one g⟩, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    simpa only [hm, map_pow] using h.isUnit_polyHom.pow n
  · obtain ⟨n, f, hf⟩ := h.exists_mul_eq F
    exact ⟨(f, ⟨g ^ n, n, rfl⟩), by simpa only [hm, map_pow] using hf⟩
  · refine MvPolynomial.funext fun p => ?_
    rw [map_mul, map_mul]
    by_cases hp : eval p g = 0
    · rw [hp, zero_mul, zero_mul]
    · have : p ∈ Set.range ι := h.range_eq ▸ hp
      obtain ⟨u, rfl⟩ := this
      exact congrArg _ (congrArg (fun F : A => (F : U → K) u) hxy)

/-- Every homomorphism to the field is the evaluation at a point. -/
theorem exists_eq_apply (φ : A →ₐ[K] K) : ∃ u : U, ∀ F : A, φ F = (F : U → K) u := by
  have he (f : MvPolynomial σ K) : φ (h.polyHom f) = eval (fun i => φ (h.polyHom (X i))) f :=
    DFunLike.congr_fun (algHom_ext (f := φ.comp h.polyHom)
      (g := aeval fun i => φ (h.polyHom (X i))) fun i => by simp) f
  have hg : eval (fun i => φ (h.polyHom (X i))) g ≠ 0 :=
    he g ▸ (h.isUnit_polyHom.map φ).ne_zero
  have : (fun i => φ (h.polyHom (X i))) ∈ Set.range ι := h.range_eq ▸ hg
  obtain ⟨u, hu⟩ := this
  refine ⟨u, fun F => ?_⟩
  obtain ⟨n, f, hf⟩ := h.exists_mul_eq F
  have h1 := congrArg φ hf
  have h2 := congrArg (fun F : A => (F : U → K) u) hf
  rw [map_mul, map_pow, he, he, ← hu] at h1
  exact mul_right_cancel₀ (pow_ne_zero n (h.eval_ne_zero u)) (h1.trans h2.symm)

/-- The regular functions are finitely generated. -/
theorem finiteType [Finite σ] : Algebra.FiniteType K A := by
  obtain ⟨b, hb⟩ := h.isUnit_polyHom.exists_right_inv
  refine Algebra.FiniteType.of_surjective
    (aeval (Option.elim · b fun i => h.polyHom (X i)) : MvPolynomial (Option σ) K →ₐ[K] A)
    fun F => ?_
  obtain ⟨n, f, hf⟩ := h.exists_mul_eq F
  refine ⟨rename some f * X none ^ n, ?_⟩
  have he : aeval (fun i => h.polyHom (X i)) f = h.polyHom f :=
    DFunLike.congr_fun (algHom_ext (f := aeval fun i => h.polyHom (X i)) (g := h.polyHom)
      fun i => by simp) f
  rw [map_mul, map_pow, aeval_rename, aeval_X]
  refine (congrArg (· * b ^ n) (he.trans hf.symm)).trans ?_
  rw [mul_assoc, ← mul_pow, hb, one_pow, mul_one]

/-- The coordinate ring of a component has the dimension of that of its closure in affine space. -/
theorem ringKrullDim_quotient_comap [Finite σ] (Q : Ideal A) [Q.IsPrime] :
    ringKrullDim (MvPolynomial σ K ⧸ Q.comap h.polyHom) = ringKrullDim (A ⧸ Q) :=
  have := h.finiteType
  ringKrullDim_quotient_eq_of_away h.polyHom h.isUnit_polyHom h.exists_mul_eq Q

end IsBasicOpen

/-- The set `Z` is an irreducible component of the Zariski closure of `V`. -/
def IsClosureComponent (A : Subalgebra K (U → K)) (V Z : Set U) : Prop :=
  let _ := AlgebraicSet.zariskiTopology A
  Maximal (fun W => IsIrreducible W ∧ W ⊆ closure V) Z

/-- The components of the closure of the whole set are its irreducible components. -/
theorem isClosureComponent_univ_iff (A : Subalgebra K (U → K)) (Z : Set U) :
    IsClosureComponent A Set.univ Z ↔ Z ∈ AlgebraicSet.irreducibleComponents A := by
  simp [IsClosureComponent, AlgebraicSet.irreducibleComponents, irreducibleComponents]

/-- The components of the closure are the zero loci of the minimal primes of the vanishing ideal. -/
theorem isClosureComponent_iff [IsAlgClosed K] [Algebra.FiniteType K A]
    (hs : ∀ φ : A →ₐ[K] K, ∃ u : U, ∀ F : A, φ F = (F : U → K) u) (V Z : Set U) :
    IsClosureComponent A V Z ↔ ∃ Q ∈ (AlgebraicSet.vanishingIdeal A V).minimalPrimes,
      AlgebraicSet.zeroLocus A (Q : Set A) = Z := by
  let _ := AlgebraicSet.zariskiTopology A
  have hcl := AlgebraicSet.closure_eq_zeroLocus_vanishingIdeal A V
  have hle {W : Set U} (hW : W ⊆ closure V) :
      AlgebraicSet.vanishingIdeal A V ≤ AlgebraicSet.vanishingIdeal A W :=
    (AlgebraicSet.subset_zeroLocus_iff A).1 (hW.trans hcl.subset)
  have hsub {Q : Ideal A} (hQ : AlgebraicSet.vanishingIdeal A V ≤ Q) :
      AlgebraicSet.zeroLocus A (Q : Set A) ⊆ closure V :=
    (AlgebraicSet.zeroLocus_anti A hQ).trans hcl.superset
  constructor
  · rintro ⟨⟨hZ, hZV⟩, hmax⟩
    have hp := AlgebraicSet.vanishingIdeal_isPrime A Z hZ
    have hZ' : AlgebraicSet.zeroLocus A (AlgebraicSet.vanishingIdeal A Z : Set A) = Z :=
      (hmax ⟨AlgebraicSet.isIrreducible_zeroLocus_of_isPrime A hs _, hsub (hle hZV)⟩
        (AlgebraicSet.subset_zeroLocus_vanishingIdeal A Z)).antisymm
        (AlgebraicSet.subset_zeroLocus_vanishingIdeal A Z)
    refine ⟨_, ⟨⟨hp, hle hZV⟩, fun Q ⟨hQ, hQV⟩ hQZ => ?_⟩, hZ'⟩
    have := hmax ⟨AlgebraicSet.isIrreducible_zeroLocus_of_isPrime A hs Q, hsub hQV⟩
      (hZ'.superset.trans (AlgebraicSet.zeroLocus_anti A hQZ))
    exact (AlgebraicSet.vanishingIdeal_anti A this).trans
      (AlgebraicSet.vanishingIdeal_zeroLocus_of_isRadical A hs hQ.isRadical).le
  · rintro ⟨Q, ⟨⟨hQ, hQV⟩, hmin⟩, rfl⟩
    refine ⟨⟨AlgebraicSet.isIrreducible_zeroLocus_of_isPrime A hs Q, hsub hQV⟩,
      fun W ⟨hW, hWV⟩ hQW => ?_⟩
    have := hmin ⟨AlgebraicSet.vanishingIdeal_isPrime A W hW, hle hWV⟩
      ((AlgebraicSet.vanishingIdeal_anti A hQW).trans
        (AlgebraicSet.vanishingIdeal_zeroLocus_of_isRadical A hs hQ.isRadical).le)
    exact (AlgebraicSet.subset_zeroLocus_vanishingIdeal A W).trans
      (AlgebraicSet.zeroLocus_anti A this)

/-- **The part of dimension `d`** of the closure of a subset of the open set `g ≠ 0` is, on this
open set, the union of the components of dimension `d` of the closure there. -/
theorem mem_purePart_iff [IsAlgClosed K] [Finite σ] (h : IsBasicOpen ι g A) (d : ℕ) (V : Set U)
    (u : U) : ι u ∈ purePart K d (ι '' V) ↔
      ∃ Z, IsClosureComponent A V Z ∧ AlgebraicSet.dim A Z = d ∧ u ∈ Z := by
  have := h.finiteType
  let _ := h.polyHom.toRingHom.toAlgebra
  have := h.isLocalization
  have hV : vanishingIdeal K (ι '' V) = (AlgebraicSet.vanishingIdeal A V).comap
      (algebraMap (MvPolynomial σ K) A) := by
    ext f
    simp only [mem_vanishingIdeal_iff, Set.forall_mem_image, Ideal.mem_comap]
    rfl
  have hz (Q : Ideal A) : ι u ∈ zeroLocus K (Q.comap (algebraMap (MvPolynomial σ K) A)) ↔
      u ∈ AlgebraicSet.zeroLocus A (Q : Set A) := by
    refine ⟨fun hu F hF => ?_, fun hu f hf => hu _ hf⟩
    obtain ⟨n, f, hf⟩ := h.exists_mul_eq F
    have h0 : eval (ι u) f = 0 := hu f (Ideal.mem_comap.2 (hf ▸ Q.mul_mem_right _ hF))
    have h1 := congrArg (fun F : A => (F : U → K) u) hf
    exact (mul_eq_zero.1 (h1.trans h0)).resolve_right (pow_ne_zero n (h.eval_ne_zero u))
  have hd (Q : Ideal A) [hQ : Q.IsPrime] : AlgebraicSet.dim A (AlgebraicSet.zeroLocus A Q) =
      ringKrullDim (MvPolynomial σ K ⧸ Q.comap (algebraMap (MvPolynomial σ K) A)) := by
    rw [AlgebraicSet.dim_eq_ringKrullDim_quotient A h.exists_eq_apply
      (AlgebraicSet.isClosed_zeroLocus A _),
      AlgebraicSet.vanishingIdeal_zeroLocus_of_isRadical A h.exists_eq_apply hQ.isRadical]
    exact (h.ringKrullDim_quotient_comap Q).symm
  simp only [purePart, Set.mem_iUnion, exists_prop, hV,
    IsLocalization.minimalPrimes_comap (Submonoid.powers g) A]
  constructor
  · rintro ⟨_, ⟨⟨Q, hQ, rfl⟩, hd'⟩, hu⟩
    have := hQ.1.1
    exact ⟨_, (isClosureComponent_iff h.exists_eq_apply V _).2 ⟨Q, hQ, rfl⟩, (hd Q).trans hd',
      (hz Q).1 hu⟩
  · rintro ⟨Z, hZ, hd', hu⟩
    obtain ⟨Q, hQ, rfl⟩ := (isClosureComponent_iff h.exists_eq_apply V Z).1 hZ
    have := hQ.1.1
    exact ⟨_, ⟨⟨Q, hQ, rfl⟩, (hd Q).symm.trans hd'⟩, (hz Q).2 hu⟩

end Checks.PureComponents
