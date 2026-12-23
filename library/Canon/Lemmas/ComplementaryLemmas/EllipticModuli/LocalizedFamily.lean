import Canon.Lemmas.FurtherNotions.EllipticCurve.EtaleFamily
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Elliptic curves over `ℤ_(p)`-algebras classified by étale maps

If an elliptic curve over `R` is classified by an étale map to the moduli stack, then its pullback
to a formally étale `R`-algebra still extends uniquely to square-zero extensions.  We apply this to
the localization at a prime `p`.

## Main results

* `ComplementaryLemmas.EllipticModuli.existsUnique_lift_of_formallyEtale`: the criterion.
* `ComplementaryLemmas.EllipticModuli.exists_tensor`, `ComplementaryLemmas.EllipticModuli.exists_atPrime`: change
  of the base ring, in general and to `ℤ_(p)`.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.EllipticCurve
open scoped TensorProduct

universe u

namespace ComplementaryLemmas.EllipticModuli

open Total in
/-- If a curve is classified by an étale map, then its pullback to a formally étale algebra extends
uniquely to square-zero extensions. -/
theorem existsUnique_lift_of_formallyEtale {X Y : Total.{u}} (hX : IsEtaleClassified X) (f : Y ⟶ X)
    (hf : f.ring.hom.FormallyEtale) {A B : Total.{u}} (q : B ⟶ A)
    (hq : Function.Surjective q.ring.hom) (hk : RingHom.ker q.ring.hom ^ 2 = ⊥) (g : B ⟶ Y) :
    ∃! h : A ⟶ Y, q ≫ h = g := by
  let := f.ring.hom.toAlgebra
  have : Algebra.FormallyEtale X.R Y.R := hf
  obtain ⟨h, hh, hu⟩ := hX.2 q hq hk (g ≫ f)
  have hr : h.ring ≫ q.ring = f.ring ≫ g.ring := congrArg Hom.ring hh
  let := h.ring.hom.toAlgebra
  let := (f.ring ≫ g.ring).hom.toAlgebra
  let g' : Y.R →ₐ[X.R] B.R := ⟨g.ring.hom, fun _ => rfl⟩
  let q' : A.R →ₐ[X.R] B.R := ⟨q.ring.hom, fun x => congrArg (fun φ => φ.hom x) hr⟩
  have hk' : IsNilpotent (RingHom.ker q') := ⟨2, hk⟩
  let σ := Algebra.FormallySmooth.liftOfSurjective g' q' hq hk'
  obtain ⟨k, ⟨hkr, hkf⟩, hku⟩ := existsUnique_hom f h (CommRingCat.ofHom σ.toRingHom)
    (CommRingCat.hom_ext σ.comp_algebraMap)
  refine ⟨k, (existsUnique_hom f (g ≫ f) g.ring rfl).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩, fun l hl => ?_⟩
  · change k.ring ≫ q.ring = g.ring
    rw [hkr]
    exact CommRingCat.hom_ext (RingHom.ext
      (Algebra.FormallySmooth.liftOfSurjective_apply g' q' hq hk'))
  · rw [Category.assoc, hkf, hh]
  · have hlf : l ≫ f = h := hu _ (by rw [← hl, Category.assoc])
    let l' : Y.R →ₐ[X.R] A.R :=
      ⟨l.ring.hom, fun x => congrArg (fun φ : A ⟶ X => φ.ring.hom x) hlf⟩
    refine hku l ⟨CommRingCat.hom_ext (congrArg (fun φ : Y.R →ₐ[X.R] A.R => φ.toRingHom)
      (Algebra.FormallyUnramified.lift_unique' q' hk' l' σ (AlgHom.ext fun x => ?_))), hlf⟩
    exact (congrArg (fun φ : B ⟶ Y => φ.ring.hom x) hl).trans
      (Algebra.FormallySmooth.liftOfSurjective_apply g' q' hq hk' x).symm

/-- **Change of the base ring.**  Let `A` be a formally étale algebra over the integers, for example
a localization.  If an elliptic curve over `R` is classified by an étale map to the moduli stack,
then its pullback to `A ⊗ R` is finitely presented over `A` and extends uniquely to square-zero
extensions. -/
theorem exists_tensor {X : Total.{u}} (hX : IsEtaleClassified X) (A : Type u) [CommRing A]
    [Algebra.FormallyEtale ℤ A] :
    ∃ (Y : Total.{u}) (_ : Y ⟶ X) (_ : Algebra A Y.R), Algebra.FinitePresentation A Y.R ∧
      (∀ (K : Type u) [CommRing K] [Algebra A K], Nonempty (X.R →+* K) → Nonempty (Y.R →ₐ[A] K)) ∧
      ∀ ⦃C B : Total.{u}⦄ (q : B ⟶ C), Function.Surjective q.ring.hom →
        RingHom.ker q.ring.hom ^ 2 = ⊥ → ∀ g : B ⟶ Y, ∃! h : C ⟶ Y, q ≫ h = g := by
  have := hX.1
  let i : X.R →+* A ⊗[ℤ] X.R := (Algebra.TensorProduct.includeRight : X.R →ₐ[ℤ] A ⊗[ℤ] X.R)
  obtain ⟨E, f, hf⟩ := Total.exists_baseChange X (CommRingCat.ofHom i)
  refine ⟨⟨.of (A ⊗[ℤ] X.R), E⟩, f, inferInstanceAs (Algebra A (A ⊗[ℤ] X.R)),
    inferInstanceAs (Algebra.FinitePresentation A (A ⊗[ℤ] X.R)), ?_, ?_⟩
  · rintro K _ _ ⟨φ⟩
    exact ⟨Algebra.TensorProduct.lift (Algebra.ofId A K) φ.toIntAlgHom fun _ _ => Commute.all _ _⟩
  · intro C B q hq hk g
    refine existsUnique_lift_of_formallyEtale hX f ?_ q hq hk g
    rw [hf]
    let := i.toAlgebra
    exact Algebra.FormallyEtale.of_equiv (Algebra.TensorProduct.commRight ℤ X.R A)

/-- **Elliptic curves over `ℤ_(p)`-algebras.**  Let `p` be a prime and `A = ℤ_(p)` the localization
of the integers at `p`.  If an elliptic curve over `R` is classified by an étale map to the moduli
stack, then its pullback to `A ⊗ R` is finitely presented over `A` and extends uniquely to
square-zero extensions.  Its members over rings of characteristic zero or `p` are those of the given
curve. -/
theorem exists_atPrime {X : Total.{0}} (hX : IsEtaleClassified X) {p : ℕ} [Fact p.Prime] (A : Type)
    [CommRing A] [(Ideal.span {(p : ℤ)}).IsPrime]
    [IsLocalization.AtPrime A (Ideal.span {(p : ℤ)})] :
    ∃ (Y : Total.{0}) (_ : Y ⟶ X) (_ : Algebra A Y.R), Algebra.FinitePresentation A Y.R ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → IsUnit (ℓ : Y.R)) ∧
      (Nonempty (X.R →+* ℚ) → Nonempty (Y.R →+* ℚ)) ∧
      (∀ (K : Type) [CommRing K] [CharP K p], Nonempty (X.R →+* K) → Nonempty (Y.R →+* K)) ∧
      ∀ ⦃C B : Total.{0}⦄ (q : B ⟶ C), Function.Surjective q.ring.hom →
        RingHom.ker q.ring.hom ^ 2 = ⊥ → ∀ g : B ⟶ Y, ∃! h : C ⟶ Y, q ≫ h = g := by
  have hp : p.Prime := Fact.out
  have : Algebra.FormallyEtale ℤ A := .of_isLocalization (Ideal.span {(p : ℤ)}).primeCompl
  have hM (n : (Ideal.span {(p : ℤ)}).primeCompl) : ¬ (p : ℤ) ∣ n := fun h =>
    n.2 (Ideal.mem_span_singleton.2 h)
  obtain ⟨Y, f, _, h1, h2, h3⟩ := exists_tensor hX A
  have key (B : Type) [CommRing B] (hB : ∀ n : ℤ, ¬ (p : ℤ) ∣ n → IsUnit (n : B))
      (h : Nonempty (X.R →+* B)) : Nonempty (Y.R →+* B) := by
    let := (IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (S := A)
      (g := Int.castRingHom B) fun n => hB n (hM n)).toAlgebra
    exact (h2 B h).map AlgHom.toRingHom
  refine ⟨Y, f, ‹_›, h1, fun ℓ hℓ hne => ?_, key ℚ fun n hn => ?_,
    fun K _ _ => key K fun n hn => ?_, h3⟩
  · have hu := IsLocalization.map_units A (⟨ℓ, fun h => hne ?_⟩ : (Ideal.span {(p : ℤ)}).primeCompl)
    · simpa using hu.map (algebraMap A Y.R)
    · exact ((Nat.prime_dvd_prime_iff_eq hp hℓ).1
        (by exact_mod_cast Ideal.mem_span_singleton.1 h)).symm
  · exact (Int.cast_ne_zero.2 fun h => hn (by simp [h])).isUnit
  · obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hn
    refine IsUnit.of_mul_eq_one_right (b : K) ?_
    simpa using congrArg (Int.cast : ℤ → K) hab

/-- A prime `p` is neither nilpotent nor invertible in a ring that has homomorphisms to rings of
characteristic zero and `p`. -/
theorem not_isNilpotent_and_not_isUnit {S K : Type*} [CommRing S] [CommRing K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (φ : S →+* ℚ) (ψ : S →+* K) :
    ¬ IsNilpotent (p : S) ∧ ¬ IsUnit (p : S) := by
  have hp : p.Prime := Fact.out
  have : Nontrivial K := CharP.nontrivial_of_char_ne_one hp.ne_one
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [hp.ne_zero] using (h.map φ).eq_zero
  · simpa using h.map ψ

end ComplementaryLemmas.EllipticModuli
