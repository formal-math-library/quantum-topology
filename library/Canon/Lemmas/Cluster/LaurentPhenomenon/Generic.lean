import Canon.Lemmas.Cluster.LaurentPhenomenon.Main
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The generic seed

Every data of a seed belong to a seed in the field of fractions of the ring of Laurent polynomials,
whose variables are the variables of that ring.

* `FurtherTheorems.LaurentPhenomenon.genericSeed`: this seed.
* `FurtherTheorems.LaurentPhenomenon.genericSeed_ev`: it evaluates a Laurent polynomial to itself.
* `FurtherTheorems.LaurentPhenomenon.ev_mem`: the values of Laurent polynomials at a seed.
* `FurtherTheorems.LaurentPhenomenon.map_mul_map`: the images of an exchange relation.
-/

namespace FurtherTheorems.LaurentPhenomenon

open AddMonoidAlgebra Cluster.LaurentPhenomenon

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {P : Type*} [CommGroup P] {A : Type*} [CommRing A]

omit [DecidableEq n] [DecidableEq m] [CommGroup P] in
/-- The values of Laurent polynomials lie in every subalgebra that contains the variables and their
inverses. -/
theorem ev_mem {F : Type*} [Field F] [Algebra A F] (S : Seed n m P F) {T : Subalgebra A F}
    (hT : ∀ l, (S.X l : F) ∈ T ∧ (S.X l : F)⁻¹ ∈ T) (r : AddMonoidAlgebra A (n ⊕ m → ℤ)) :
    S.ev (algebraMap A F) r ∈ T := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp [zero_mem]
  | add r s hr hs => rw [map_add]; exact add_mem hr hs
  | single g a =>
    rw [S.ev_single, Units.coe_prod]
    refine mul_mem (T.algebraMap_mem a) (prod_mem fun l _ => ?_)
    obtain ⟨k, hk | hk⟩ := (g l).eq_nat_or_neg
    · rw [hk, zpow_natCast, Units.val_pow_eq_pow_val]
      exact pow_mem (hT l).1 k
    · rw [hk, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← inv_pow]
      exact pow_mem (hT l).2 k

variable [IsDomain A]

variable (A) in
/-- The seed with given data in the field of fractions of the ring of Laurent polynomials. -/
noncomputable def genericSeed (D : Data n m P) :
    Seed n m P (FractionRing (AddMonoidAlgebra A (n ⊕ m → ℤ))) where
  D := D
  X l := Units.mk0 (algebraMap (AddMonoidAlgebra A (n ⊕ m → ℤ)) _ (single (Pi.single l 1) 1))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => one_ne_zero (α := A) (by
      simpa using congrArg (fun q : AddMonoidAlgebra A (n ⊕ m → ℤ) => q.coeff (Pi.single l 1)) h0))

variable (n m A) in
/-- The scalars in the field of fractions of the ring of Laurent polynomials. -/
noncomputable def scalars : A →+* FractionRing (AddMonoidAlgebra A (n ⊕ m → ℤ)) :=
  (algebraMap (AddMonoidAlgebra A (n ⊕ m → ℤ)) _).comp singleZeroRingHom

omit [CommGroup P] in
/-- The generic seed evaluates a Laurent polynomial to itself. -/
theorem genericSeed_ev (D : Data n m P) :
    (genericSeed A D).ev (scalars n m A) = algebraMap _ _ := by
  set L := AddMonoidAlgebra A (n ⊕ m → ℤ)
  set K := FractionRing L
  set S := genericSeed A D with hS
  have hmono : ∀ g : n ⊕ m → ℤ, ((∏ l, S.X l ^ g l : Kˣ) : K) = algebraMap L K (single g 1) := by
    intro g
    let χ : Multiplicative (n ⊕ m → ℤ) →* Kˣ :=
      MonoidHom.toHomUnits ((algebraMap L K).toMonoidHom.comp (AddMonoidAlgebra.of A _))
    have hχ : ∀ l, χ (Multiplicative.ofAdd (Pi.single l 1)) = S.X l := fun l =>
      Units.ext rfl
    have hg : Multiplicative.ofAdd g =
        ∏ l, Multiplicative.ofAdd (Pi.single l (1 : ℤ) : n ⊕ m → ℤ) ^ g l := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_prod, toAdd_zpow, toAdd_ofAdd]
      funext l
      simp [Finset.sum_apply, Pi.single_apply]
    have := congrArg (fun z => ((χ z : Kˣ) : K)) hg
    simp only [map_prod, map_zpow, hχ] at this
    exact this.symm
  refine AddMonoidAlgebra.ringHom_ext (fun a => ?_) (fun g => ?_)
  · rw [S.ev_single]
    simp [scalars]
  · rw [S.ev_single, map_one, one_mul, hmono]

omit [CommGroup P] in
/-- The generic seed satisfies the hypotheses of the Laurent phenomenon if its data do. -/
theorem isGood_genericSeed {D : Data n m P} (hD : D.Valid) (hi : D.Indep) :
    (genericSeed A D).IsGood (scalars n m A) :=
  ⟨hD, hi, by rw [genericSeed_ev]; exact IsFractionRing.injective _ _⟩

/-- The exchange relation between variables that are Laurent polynomials, in the image of the ring of
Laurent polynomials under a homomorphism. -/
theorem map_mul_map {R : CoeffRule P A} {k : n}
    {U U' : Seed n m P (FractionRing (AddMonoidAlgebra A (n ⊕ m → ℤ)))}
    (h : U.IsStep R (scalars n m A) k U') {F : Type*} [CommRing F]
    (π : AddMonoidAlgebra A (n ⊕ m → ℤ) →+* F) {q : n ⊕ m → AddMonoidAlgebra A (n ⊕ m → ℤ)}
    (hq : ∀ a, algebraMap _ (FractionRing (AddMonoidAlgebra A (n ⊕ m → ℤ))) (q a) = U.X a)
    {r : AddMonoidAlgebra A (n ⊕ m → ℤ)} (hr : algebraMap _ _ r = (U'.X (Sum.inl k)).val) :
    π (q (Sum.inl k)) * π r =
      π (single 0 (R.ψ (U.D.y k * (R.h (U.D.y k))⁻¹) : A)) *
          ∏ a, π (q a) ^ (U.D.col k a).toNat +
        π (single 0 (R.ψ (R.h (U.D.y k))⁻¹ : A)) * ∏ a, π (q a) ^ (-U.D.col k a).toNat := by
  have hΦ : ∀ (g : n ⊕ m → ℤ) (a : A), U.ev (scalars n m A) (single (posPart' g) a) =
      algebraMap _ _ (single 0 a * ∏ b, q b ^ (g b).toNat) := by
    intro g a
    rw [U.ev_single, map_mul, map_prod, Units.coe_prod]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [map_pow, hq, ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_eq_max]
    rfl
  have hrel := h.mul_eq
  rw [binom, map_add, hΦ, hΦ, ← map_add, ← hq (Sum.inl k), ← hr, ← map_mul] at hrel
  have h2 := congrArg π (IsFractionRing.injective _ _ hrel)
  simpa only [map_mul, map_add, map_prod, map_pow, Pi.neg_apply] using h2

end FurtherTheorems.LaurentPhenomenon
