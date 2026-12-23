import Canon.Lemmas.Braid.Homological.FaithfulAssembly
import Canon.Lemmas.LawrenceKrammer.KrammerBasis
import Mathlib.RingTheory.Localization.BaseChange

/-!
# The homological representation over the field of fractions

The homology `H` of the covering space is a module over the ring `Λ` of Laurent polynomials,
and the braid group of the punctured disc acts on the vector space `F ⊗ H` over a field of
fractions `F` of `Λ` through the extensions of scalars of its automorphisms of `H`
(`Braid.coverHomologyRepBaseChange`).  This file reduces the two theorems on the homological
representation of the disc with its standard punctures to one input: a non-zero Krammer vector
(`LawrenceKrammer.KrammerVector`) of `F ⊗ H` for the half twists.

The classes that serve as Krammer vectors come from relative homology groups, which receive a
map from `H` with torsion kernel and cokernel; the first section shows that such a map becomes
bijective over the field of fractions and that non-torsion elements stay non-zero there.

## Main definitions

* `Braid.coverHomologyRepBaseChange`: the homological representation on `F ⊗ H`.

## Main results

* `Braid.baseChange_injective_of_torsion`, `Braid.baseChange_surjective_of_torsion`: a linear
  map with torsion kernel is injective, and one with torsion cokernel is surjective, after
  extension of scalars to the field of fractions.
* `Braid.coverHomologyRep_injective_of_baseChange_krammerVector`: faithfulness of the
  homological representation from a non-zero Krammer vector of `F ⊗ H`.
* `Braid.exists_basis_toMatrix_halfTwist_eq`: a basis of `F ⊗ H` in which the half twists have
  the Lawrence–Krammer matrices, from a non-zero Krammer vector and the rank of `H`.
-/

open TensorProduct

namespace Braid

section Torsion

variable {R : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A vector `1 ⊗ y` of the extension of scalars of a module to the field of fractions vanishes
exactly when `y` is a torsion element. -/
theorem one_tmul_eq_zero_iff (y : N) :
    (1 : K) ⊗ₜ[R] y = 0 ↔ ∃ a : R, a ≠ 0 ∧ a • y = 0 := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain _
  have h1 : (1 : K) ⊗ₜ[R] y = TensorProduct.mk R K N 1 y := rfl
  rw [h1, IsLocalizedModule.eq_zero_iff (nonZeroDivisors R)]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, nonZeroDivisors.coe_ne_zero c, hc⟩
  · rintro ⟨a, ha, hay⟩
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, hay⟩

/-- If one non-zero scalar kills the kernel of a linear map, then the extension of scalars of
the map to the field of fractions is injective. -/
theorem baseChange_injective_of_torsion (ι : M →ₗ[R] N) {lam : R} (hlam : lam ≠ 0)
    (hker : ∀ m, ι m = 0 → lam • m = 0) : Function.Injective (ι.baseChange K) := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain _
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R K M 1) z
  have hs' : (s : R) • z = (1 : K) ⊗ₜ[R] m := hs
  have h1 : (1 : K) ⊗ₜ[R] ι m = 0 := by
    rw [← LinearMap.baseChange_tmul, ← hs', LinearMap.map_smul_of_tower, hz, smul_zero]
  obtain ⟨a, ha, ham⟩ := (one_tmul_eq_zero_iff K (ι m)).1 h1
  have h2 : (1 : K) ⊗ₜ[R] m = 0 :=
    (one_tmul_eq_zero_iff K m).2 ⟨lam * a, mul_ne_zero hlam ha, by
      rw [mul_smul]
      exact hker _ (by rw [map_smul, ham])⟩
  rw [h2, ← algebraMap_smul K (s : R) z] at hs'
  have hsK : algebraMap R K (s : R) ≠ 0 := fun h =>
    nonZeroDivisors.coe_ne_zero s (IsFractionRing.injective R K (by rw [h, map_zero]))
  exact (smul_eq_zero.1 hs').resolve_left hsK

/-- If the cokernel of a linear map is a torsion module, then the extension of scalars of the
map to the field of fractions is surjective. -/
theorem baseChange_surjective_of_torsion (ι : M →ₗ[R] N)
    (hι : ∀ w : N, ∃ a : R, a ≠ 0 ∧ a • w ∈ LinearMap.range ι) :
    Function.Surjective (ι.baseChange K) := by
  intro v
  induction v using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul c w =>
    obtain ⟨a, ha, z, hz⟩ := hι w
    have ha' : algebraMap R K a ≠ 0 := fun h =>
      ha (IsFractionRing.injective R K (by rw [h, map_zero]))
    refine ⟨(c * (algebraMap R K a)⁻¹) ⊗ₜ[R] z, ?_⟩
    rw [LinearMap.baseChange_tmul, hz, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def]
    congr 1
    field_simp
  | add x x' hx hx' =>
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨z', rfl⟩ := hx'
    exact ⟨z + z', map_add _ _ _⟩

end Torsion

section Representation

variable (P : Finset (Metric.ball (0 : ℂ) 1)) (k : ℕ) (F : Type*) [CommRing F]
  [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]

/-- The homological representation with coefficients in an algebra `F` over the ring `Λ` of
Laurent polynomials, in the applications the field of fractions of `Λ`: a braid acts on
`F ⊗ H`, for the homology `H` of degree `k` of the covering space, by the extension of scalars
of its automorphism of `H`. -/
noncomputable def coverHomologyRepBaseChange : DiscBraidGroup P →*
    (Module.End F (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology P k))ˣ :=
  (Units.map (Module.End.baseChangeHom (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
    (coverHomology P k)).toMonoidHom).comp (coverHomologyRep P k)

/-- A braid that acts trivially on the homology acts trivially on `F ⊗ H`. -/
theorem coverHomologyRepBaseChange_eq_one {g : DiscBraidGroup P}
    (h : coverHomologyRep P k g = 1) : coverHomologyRepBaseChange P k F g = 1 := by
  rw [coverHomologyRepBaseChange, MonoidHom.comp_apply, h, map_one]

end Representation

section Standard

variable {n k : ℕ} {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
  (f : BraidGroup n →* DiscBraidGroup (standardPunctures n))

/-- The automorphisms of `F ⊗ H` given by the images of the Artin generators satisfy the braid
relations. -/
theorem rel_coverHomologyRepBaseChange :
    ArtinFamily.Rel
      (fun i => coverHomologyRepBaseChange (standardPunctures n) k F (f (BraidGroup.σNat n i)))
      (n - 1) :=
  ⟨fun i j hij hj => by
      simp only [← map_mul, (BraidGroup.σNat_rel n).comm i j hij hj],
    fun i hi => by simp only [← map_mul, (BraidGroup.σNat_rel n).braid i hi]⟩

/-- If `f` sends the Artin generators to the classes of the half twists, then the member of
index `i < n - 1` of the family of the automorphisms of `F ⊗ H` given by the images of the Artin
generators is the action of the half twist `σ i`. -/
theorem coverHomologyRepBaseChange_σNat
    (hσ : ∀ i, f (BraidGroup.σ i) = QuotientGroup.mk (halfTwist n i)) {i : ℕ} (hi : i < n - 1) :
    coverHomologyRepBaseChange (standardPunctures n) k F (f (BraidGroup.σNat n i)) =
      coverHomologyRepBaseChange (standardPunctures n) k F
        (QuotientGroup.mk (halfTwist n ⟨i, hi⟩)) := by
  rw [BraidGroup.σNat_of_lt hi, hσ]

variable [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]

/-- **Faithfulness from a Krammer vector of the homology.**  Let `f` be a homomorphism from the
Artin braid group on `n` strands onto the braid group of the disc with its `n` standard
punctures, and let `F` be a field of fractions of the ring of Laurent polynomials.  If the
vector space `F ⊗ H`, for the homology `H` of degree `k` of the covering space, has a non-zero
Krammer vector for the automorphisms given by the images of the Artin generators, with the
group elements `(1, 0)` and `(0, 1)` as parameters `q` and `t`, then the homological
representation on `H` is faithful. -/
theorem coverHomologyRep_injective_of_baseChange_krammerVector (hf : Function.Surjective f)
    {y : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) k}
    (hy : y ≠ 0)
    (h : LawrenceKrammer.KrammerVector
      (A := Module.End F (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
        coverHomology (standardPunctures n) k))
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))))
      (fun i => coverHomologyRepBaseChange (standardPunctures n) k F (f (BraidGroup.σNat n i)))
      y n) :
    Function.Injective (coverHomologyRep (standardPunctures n) k) :=
  coverHomologyRep_injective_of_krammerVector_of_hom f hf
    (coverHomologyRepBaseChange (standardPunctures n) k F)
    (fun _ hg => coverHomologyRepBaseChange_eq_one _ k F hg) hy h

/-- **The matrices of the half twists from a Krammer vector.**  Let `f` send the Artin
generators to the classes of the half twists of the disc with its `n` standard punctures, and
let the homology `H` of degree `k` of the covering space be a free module of rank `n (n - 1) / 2`
over the ring of Laurent polynomials, with field of fractions `F`.  If `F ⊗ H` has a non-zero
Krammer vector for the automorphisms given by the images of the Artin generators, then it has a
basis, indexed by the pairs `(j, k)` with `j < k < n`, in which the extension of scalars of the
action of every half twist `σ i` has the matrix `LawrenceKrammer.genMatrix q t n i`. -/
theorem exists_basis_toMatrix_halfTwist_eq
    [Module.Free (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
      (coverHomology (standardPunctures n) k)]
    (hrank : Module.rank (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
      (coverHomology (standardPunctures n) k) = (n.choose 2 : Cardinal))
    (hσ : ∀ i, f (BraidGroup.σ i) = QuotientGroup.mk (halfTwist n i))
    {y : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) k}
    (hy : y ≠ 0)
    (h : LawrenceKrammer.KrammerVector
      (A := Module.End F (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
        coverHomology (standardPunctures n) k))
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))))
      (fun i => coverHomologyRepBaseChange (standardPunctures n) k F (f (BraidGroup.σNat n i)))
      y n) :
    ∃ v : Module.Basis {p : Fin n × Fin n // p.1 < p.2} F
        (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) k),
      ∀ i : Fin (n - 1),
        LinearMap.toMatrix v v
            ((coverHomologyRep (standardPunctures n) k
              (QuotientGroup.mk (halfTwist n i))).val.baseChange F) =
          LawrenceKrammer.genMatrix
            (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
              (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
            (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
              (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) n i :=
  h.exists_basis_baseChange_toMatrix_eq hrank
    (fun i => (coverHomologyRep (standardPunctures n) k (QuotientGroup.mk (halfTwist n i))).val)
    (fun i => by rw [coverHomologyRepBaseChange_σNat f hσ i.isLt]; rfl) hy

end Standard

/-- With at most one puncture there is no pair `(j, k)` with `j < k < n` and no half twist: if
the homology `H` of degree `k` of the covering space is a free module of rank `n (n - 1) / 2`,
here zero, then the empty family is a basis of `F ⊗ H`, and the statement on the matrices of
the half twists holds for want of half twists. -/
theorem exists_basis_toMatrix_halfTwist_eq_of_le_one {n : ℕ} (k : ℕ) (F : Type*) [Field F]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] (hn : n ≤ 1)
    [Module.Free (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
      (coverHomology (standardPunctures n) k)]
    (hrank : Module.rank (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
      (coverHomology (standardPunctures n) k) = (n.choose 2 : Cardinal)) :
    ∃ v : Module.Basis {p : Fin n × Fin n // p.1 < p.2} F
        (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) k),
      ∀ i : Fin (n - 1),
        LinearMap.toMatrix v v
            ((coverHomologyRep (standardPunctures n) k
              (QuotientGroup.mk (halfTwist n i))).val.baseChange F) =
          LawrenceKrammer.genMatrix
            (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
              (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
            (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
              (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) n i := by
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero] at hrank
  have hsub : Subsingleton (coverHomology (standardPunctures n) k) :=
    Module.subsingleton_of_rank_zero hrank
  have hempty : IsEmpty {p : Fin n × Fin n // p.1 < p.2} :=
    ⟨fun p => by
      have h1 := p.1.2.isLt
      have h2 : p.1.1.val < p.1.2.val := p.2
      omega⟩
  exact ⟨Module.Basis.empty _, fun i => absurd i.isLt (by omega)⟩

end Braid
