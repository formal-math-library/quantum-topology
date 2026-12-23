import Canon.Lemmas.AlgebraicGroup.SLTwoSplit
import Canon.RepresentationTheory.FiniteReductive.Frobenius

/-!
# `SL₂` with its Frobenius

The coordinate ring of `SL₂` over a field `k` of prime characteristic `p` has for every power
`q = p ^ f` the Frobenius endomorphism that raises the matrix entries to the power `q`.

## Main definitions

* `ComplementaryLemmas.SLTwoFrobenius.frobenius`: the Frobenius endomorphism.
* `ComplementaryLemmas.SLTwoFrobenius.withFrobenius`: the reductive group `SL₂` with its Frobenius.
* `ComplementaryLemmas.SLTwoFrobenius.pointsEquiv`: the points are the matrices of determinant one.

## Main results

* `ComplementaryLemmas.SLTwoFrobenius.isFrobeniusEndomorphism_frobenius`
* `ComplementaryLemmas.SLTwoFrobenius.pointsEnd_pointsEquiv`: on points the Frobenius endomorphism raises
  the entries to the power `q`.
-/

noncomputable section

open scoped TensorProduct MatrixGroups
open HopfAlgebra HopfAlgebra.SLTwo Matrix

namespace ComplementaryLemmas.SLTwoFrobenius

variable (k : Type) [Field k]

section Frobenius

variable (p f : ℕ) [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
/-- A `k`-algebra with a point in `k` has the characteristic of `k`. -/
theorem charP_of_point {A : Type*} [CommRing A] [Algebra k A] (g : A →ₐ[k] k) : CharP A p :=
  have : Nontrivial A := g.toRingHom.domain_nontrivial
  charP_of_injective_algebraMap (algebraMap k A).injective p

/-- The map on functions that raises the matrix entries to the power `q = p ^ f`. -/
def frobeniusAlgHom : Coord k →ₐ[k] Coord k :=
  SLTwo.lift (Matrix.of fun i j => gen k i j ^ p ^ f) (by
    have := charP_of_point k p (counitAlg k)
    rw [det_fin_two]
    simp only [of_apply]
    rw [← mul_pow, ← mul_pow, ← sub_pow_char_pow, gen_rel, one_pow])

theorem frobeniusAlgHom_gen (i j : Fin 2) :
    frobeniusAlgHom k p f (gen k i j) = gen k i j ^ p ^ f := by
  rw [frobeniusAlgHom, lift_gen, of_apply]

/-- The Frobenius endomorphism of `SL₂` for `q = p ^ f`, given on functions by raising the matrix
entries to the power `q`. -/
def frobenius : Coord k →ₐc[k] Coord k :=
  BialgHom.ofAlgHom (frobeniusAlgHom k p f)
    (SLTwo.algHom_ext fun i j => by
      rw [AlgHom.comp_apply, frobeniusAlgHom_gen, map_pow, Bialgebra.counitAlgHom_apply,
        counit_gen]
      split_ifs <;> simp [(Fact.out : p.Prime).ne_zero])
    (SLTwo.algHom_ext fun i j => by
      have := charP_of_point k p ((Algebra.TensorProduct.lmul' k).comp
        (Algebra.TensorProduct.map (counitAlg k) (counitAlg k)))
      rw [AlgHom.comp_apply, AlgHom.comp_apply, frobeniusAlgHom_gen, map_pow,
        Bialgebra.comulAlgHom_apply, comul_gen]
      simp only [map_add, Algebra.TensorProduct.map_tmul, frobeniusAlgHom_gen]
      rw [add_pow_char_pow, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow])

@[simp]
theorem frobenius_gen (i j : Fin 2) : frobenius k p f (gen k i j) = gen k i j ^ p ^ f :=
  frobeniusAlgHom_gen k p f i j

/-- The Frobenius of `SL₂` comes from the form of `SL₂` over the field with `q = p ^ f` elements. -/
theorem isFrobeniusEndomorphism_frobenius (hf : 1 ≤ f) :
    IsFrobeniusEndomorphism (p ^ f) (frobenius k p f) := by
  have hp : ringChar k = p := ringChar.eq k p
  refine ⟨hp ▸ Fact.out, ⟨f, hf, by rw [hp]⟩, ?_⟩
  let R : Submonoid (Coord k) :=
    { carrier := {a | frobenius k p f a = a ^ p ^ f}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, ha, hb, mul_pow] }
  have h : Algebra.adjoin k (R : Set (Coord k)) = ⊤ :=
    eq_top_iff.2 ((adjoin_gen k).ge.trans (Algebra.adjoin_mono (by
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact frobenius_gen k p f i j)))
  have h' := Algebra.adjoin_eq_span k (R : Set (Coord k))
  rw [h, Submonoid.closure_eq] at h'
  exact h'.symm

/-- `SL₂` over an algebraically closed field of characteristic `p`, with the Frobenius for
`q = p ^ f`. -/
def withFrobenius [IsAlgClosed k] (hf : 1 ≤ f) :
    ReductiveGroupWithFrobenius k (Coord k) (Fin 2) ℤ ℤ where
  group := SLTwo.G k
  frobenius := frobenius k p f
  q := p ^ f
  isFrobenius := isFrobeniusEndomorphism_frobenius k p f hf

end Frobenius

section Points

variable (R : Type) [CommRing R] [Algebra k R]

/-- The points of `SL₂` over a `k`-algebra are the matrices of determinant one. -/
def pointsEquiv : SL(2, R) ≃* Points k (Coord k) R :=
  MulEquiv.ofBijective (toHom k R) (by
    constructor
    · intro g h hgh
      have := congrArg (ptMat R) hgh
      rw [ptMat_toHom, ptMat_toHom] at this
      exact Subtype.ext this
    · intro g
      have hg : (ptMat R g).det = 1 := by
        have := congrArg g.val.ofConv (gen_rel k)
        rw [map_sub, map_mul, map_mul, map_one] at this
        rw [det_fin_two]
        exact this
      exact ⟨⟨ptMat R g, hg⟩, ptMat_injective R (ptMat_toHom k R _)⟩)

variable {R}

/-- The matrix of the point of a matrix. -/
theorem ptMat_pointsEquiv (g : SL(2, R)) : ptMat R (pointsEquiv k R g) = g.1 :=
  ptMat_toHom k R g

/-- The point of a matrix is natural. -/
theorem pointsMap_pointsEquiv {S : Type} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (g : SL(2, R)) : pointsMap k (Coord k) φ (pointsEquiv k R g) =
      pointsEquiv k S (SpecialLinearGroup.map (φ : R →+* S) g) := by
  apply ptMat_injective S
  rw [ptMat_pointsEquiv, ptMat_pointsMap, ptMat_pointsEquiv]
  rfl

end Points

/-- The Frobenius endomorphism raises the matrix entries of a point to the power `q`. -/
theorem pointsEnd_pointsEquiv (p f : ℕ) [Fact p.Prime] [CharP k p] (g : SL(2, k)) :
    pointsEnd (frobenius k p f) k (pointsEquiv k k g) =
      pointsEquiv k k (SpecialLinearGroup.map (iterateFrobenius k p f) g) := by
  apply ptMat_injective k
  rw [ptMat_pointsEquiv]
  ext i j
  have h : ptMat k (pointsEnd (frobenius k p f) k (pointsEquiv k k g)) i j =
      (pointsEquiv k k g).val.ofConv (frobenius k p f (gen k i j)) := rfl
  rw [h, frobenius_gen, map_pow, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    map_apply, iterateFrobenius_def, ← ptMat_pointsEquiv k g]
  rfl

end ComplementaryLemmas.SLTwoFrobenius
