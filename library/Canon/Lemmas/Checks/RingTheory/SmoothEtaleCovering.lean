/-
Smooth surjective maps have sections after an étale covering, over every ring.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Étale local sections of smooth algebras over any ring

A smooth algebra `A` over `R` whose spectrum covers that of `R` has a point in an étale covering
of `R`.  Near a prime of `A` the algebra is étale over a polynomial ring, whose spectrum it meets
in an open set.  Over a prime of `R` with infinite residue ring that open set contains a section
over `R`; where the residue ring is finite it contains a point of an algebraic closure, which lifts
to an étale algebra.  The fibre over the section is the covering.

## Main results

* `Checks.SmoothEtale.mem_range_comap_tensorProduct`: images of spectra and base change.
* `Checks.SmoothEtale.exists_etale_aeval_notMem`: points off a hypersurface, over an étale algebra.
* `Checks.SmoothEtale.exists_etale_algHom_over`: a section over an étale neighbourhood of a prime.
* `Checks.SmoothEtale.exists_etale_section`: a section over an étale covering.
-/

open TensorProduct

universe u

namespace Checks.SmoothEtale

/-- A prime lies under a prime of a base change when its image lies under one of the algebra. -/
theorem mem_range_comap_tensorProduct {P R B : Type*} [CommRing P] [CommRing R]
    [CommRing B] [Algebra P R] [Algebra P B] {p : PrimeSpectrum R}
    (h : PrimeSpectrum.comap (algebraMap P R) p ∈
      Set.range (PrimeSpectrum.comap (algebraMap P B))) :
    p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (R ⊗[P] B))) := by
  rw [← PrimeSpectrum.nontrivial_iff_mem_rangeComap] at h ⊢
  let p₀ := (PrimeSpectrum.comap (algebraMap P R) p).asIdeal
  let f : p₀.ResidueField →ₐ[P] p.asIdeal.ResidueField :=
    Ideal.ResidueField.mapₐ p₀ p.asIdeal (Algebra.ofId P R) rfl
  let _ : Algebra p₀.ResidueField p.asIdeal.ResidueField := f.toRingHom.toAlgebra
  have : IsScalarTower P p₀.ResidueField p.asIdeal.ResidueField :=
    .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have h' : Nontrivial (p.asIdeal.ResidueField ⊗[p₀.ResidueField] (p₀.ResidueField ⊗[P] B)) :=
    Module.FaithfullyFlat.lTensor_nontrivial ..
  exact (((Algebra.TensorProduct.cancelBaseChange P R R p.asIdeal.ResidueField B).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange P p₀.ResidueField p₀.ResidueField
      p.asIdeal.ResidueField B).symm.toRingEquiv).toEquiv.nontrivial_congr).2 h'

/-- Finitely many algebraic elements over a finite residue field lift to an étale algebra. -/
theorem exists_lift_of_finite {R : Type u} [CommRing R] (F : Type*) {Ω : Type*}
    [Field F] [Finite F] [Field Ω] [Algebra R F] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω]
    [Algebra.IsAlgebraic F Ω] {ι : Type*} [Finite ι] (c : ι → Ω) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (ψ : S →ₐ[R] Ω) (a : ι → S),
      Algebra.Etale R S ∧ ∀ i, ψ (a i) = c i := by
  let K := IntermediateField.adjoin F (Set.range c)
  have : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : Finite K := Module.finite_of_finite F
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  let Q : StandardEtalePair R :=
    { f := Polynomial.X ^ Fintype.card K - Polynomial.X
      monic_f := Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt (by exact_mod_cast h1))
      g := Polynomial.derivative (Polynomial.X ^ Fintype.card K - Polynomial.X)
      cond := ⟨1, 0, 1, by rw [mul_one, mul_zero, add_zero, pow_one]⟩ }
  have hcard : (Fintype.card K : Ω) = 0 := by
    have := congrArg (algebraMap K Ω) (FiniteField.cast_card_eq_zero K)
    rwa [map_natCast, map_zero] at this
  have hmap : Q.HasMap (algebraMap K Ω ζ) := by
    refine ⟨?_, ?_⟩
    · simp only [Q, map_sub, map_pow, Polynomial.aeval_X]
      rw [← map_pow, FiniteField.pow_card, sub_self]
    · simp [Q, Polynomial.derivative_X_pow, hcard]
  have key : ∀ i, ∃ a : Q.Ring, Q.lift _ hmap a = c i := by
    intro i
    let x : K := ⟨c i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
    by_cases hx : x = 0
    · exact ⟨0, by rw [map_zero]; exact (congrArg (algebraMap K Ω) hx).symm⟩
    · obtain ⟨e, he⟩ := mem_powers_iff_mem_zpowers.2 (hζ (Units.mk0 x hx))
      refine ⟨Q.X ^ e, ?_⟩
      rw [map_pow, StandardEtalePair.lift_X, ← map_pow]
      exact congrArg (algebraMap K Ω) (congrArg Units.val he)
  choose a ha using key
  exact ⟨Q.Ring, inferInstance, inferInstance, Q.lift _ hmap, a, inferInstance, ha⟩

/-- A hypersurface that does not contain the fibre over a prime misses a point over some étale
algebra, at a prime over that prime. -/
theorem exists_etale_aeval_notMem {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    {n : ℕ} {h : MvPolynomial (Fin n) R}
    (hh : MvPolynomial.map (Ideal.Quotient.mk p.asIdeal) h ≠ 0) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (q : PrimeSpectrum S) (a : Fin n → S),
      Algebra.Etale R S ∧ PrimeSpectrum.comap (algebraMap R S) q = p ∧
        MvPolynomial.aeval a h ∉ q.asIdeal := by
  rcases finite_or_infinite (R ⧸ p.asIdeal) with hfin | hinf
  · let F := p.asIdeal.ResidueField
    let Ω := AlgebraicClosure F
    have hinj : Function.Injective (algebraMap (R ⧸ p.asIdeal) Ω) := by
      rw [IsScalarTower.algebraMap_eq (R ⧸ p.asIdeal) F Ω]
      exact (algebraMap F Ω).injective.comp p.asIdeal.injective_algebraMap_quotient_residueField
    obtain ⟨c, hc⟩ : ∃ c : Fin n → Ω, MvPolynomial.aeval c h ≠ 0 := by
      by_contra! hall
      refine hh (MvPolynomial.map_injective _ hinj ?_)
      rw [map_zero]
      refine MvPolynomial.funext fun x ↦ ?_
      rw [MvPolynomial.map_map, map_zero, MvPolynomial.eval_map, ← hall x,
        MvPolynomial.aeval_eq_eval₂Hom]
      rfl
    obtain ⟨S, _, _, ψ, a, hE, ha⟩ := exists_lift_of_finite (R := R) F c
    refine ⟨S, inferInstance, inferInstance,
      PrimeSpectrum.comap ψ.toRingHom (⊥ : PrimeSpectrum Ω), a, hE, ?_, fun hm ↦ hc ?_⟩
    · refine PrimeSpectrum.ext (Ideal.ext fun r ↦ ?_)
      show ψ (algebraMap R S r) ∈ (⊥ : Ideal Ω) ↔ r ∈ p.asIdeal
      rw [ψ.commutes, Ideal.mem_bot, IsScalarTower.algebraMap_apply R F Ω,
        map_eq_zero_iff _ (algebraMap F Ω).injective, Ideal.algebraMap_residueField_eq_zero]
    · have h0 : ψ (MvPolynomial.aeval a h) = 0 := hm
      rw [← h0, MvPolynomial.comp_aeval_apply, funext ha]
  · obtain ⟨c, hc⟩ : ∃ c : Fin n → R ⧸ p.asIdeal,
        MvPolynomial.eval c (MvPolynomial.map (Ideal.Quotient.mk p.asIdeal) h) ≠ 0 := by
      by_contra! hall
      exact hh (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
    choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (c i)
    refine ⟨R, inferInstance, inferInstance, p, a, inferInstance, rfl, fun hm ↦ hc ?_⟩
    have h0 : Ideal.Quotient.mk p.asIdeal (MvPolynomial.eval a h) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 hm
    rw [MvPolynomial.map_eval] at h0
    rw [← funext ha]
    exact h0

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]

/-- A prime of `R` under one of a smooth algebra lies under one of an étale algebra over which the
smooth algebra has a point. -/
theorem exists_etale_algHom_over (q : PrimeSpectrum A) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Algebra.Etale R S ∧
      PrimeSpectrum.comap (algebraMap R A) q ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
        Nonempty (A →ₐ[R] S) := by
  set p := PrimeSpectrum.comap (algebraMap R A) q
  obtain ⟨s, hs, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth R A
  obtain ⟨f, hf, hfq⟩ : ∃ f ∈ s, f ∉ q.asIdeal := by
    by_contra! h
    exact q.isPrime.ne_top (top_unique (hs.ge.trans (Ideal.span_le.2 h)))
  let Af := Localization.Away f
  have := hstd f hf
  obtain ⟨n, g, hgC, hg⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (RingHom.isStandardSmooth_algebraMap.2 ‹Algebra.IsStandardSmooth R Af›)
  let P := MvPolynomial (Fin n) R
  let _ : Algebra P Af := g.toAlgebra
  have : Algebra.Etale P Af := hg
  have : IsScalarTower R P Af := .of_algebraMap_eq fun r ↦ (DFunLike.congr_fun hgC r).symm
  -- the open image of the chart, and a section through it at a prime over `p`
  obtain ⟨qf, hqf⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap A Af)) := by
    rw [PrimeSpectrum.localization_away_comap_range Af f]
    exact hfq
  have hU : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap P Af))) :=
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := P)
      (S := Af)).isOpen_range
  obtain ⟨_, ⟨h, rfl⟩, hQh, hhU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
    |>.exists_subset_of_mem_open (Set.mem_range_self qf) hU
  have hqR : PrimeSpectrum.comap (algebraMap R P) (PrimeSpectrum.comap (algebraMap P Af) qf) =
      p := by
    rw [← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq R P Af,
      IsScalarTower.algebraMap_eq R A Af, PrimeSpectrum.comap_comp_apply, hqf]
  have hne : MvPolynomial.map (Ideal.Quotient.mk p.asIdeal) h ≠ 0 := fun h0 ↦ by
    refine hQh (?_ : h ∈ (PrimeSpectrum.comap (algebraMap P Af) qf).asIdeal)
    have hmem : h ∈ p.asIdeal.map (MvPolynomial.C : R →+* P) :=
      MvPolynomial.mem_map_C_iff.2 fun m ↦ Ideal.Quotient.eq_zero_iff_mem.1
        (by rw [← MvPolynomial.coeff_map, h0, MvPolynomial.coeff_zero])
    refine Ideal.map_le_iff_le_comap.2 (le_of_eq ?_) hmem
    rw [← hqR]
    rfl
  obtain ⟨R', _, _, p', a, hE, hp', ha⟩ := exists_etale_aeval_notMem p hne
  -- the fibre over the section
  let ev : P →ₐ[R] R' := MvPolynomial.aeval a
  let _ : Algebra P R' := ev.toRingHom.toAlgebra
  have : IsScalarTower R P R' := .of_algebraMap_eq fun r ↦ (ev.commutes r).symm
  have hmem : p' ∈ Set.range (PrimeSpectrum.comap (algebraMap R' (R' ⊗[P] Af))) :=
    mem_range_comap_tensorProduct (hhU ha)
  obtain ⟨q', hq'⟩ := hmem
  refine ⟨R' ⊗[P] Af, inferInstance, inferInstance, .comp R R' _, ⟨q', ?_⟩, ⟨?_⟩⟩
  · rw [IsScalarTower.algebraMap_eq R R' (R' ⊗[P] Af), PrimeSpectrum.comap_comp_apply, hq', hp']
  · exact ((Algebra.TensorProduct.includeRight : Af →ₐ[P] R' ⊗[P] Af).restrictScalars R).comp
      (IsScalarTower.toAlgHom R A Af)

/-- **Smooth surjective maps have sections after an étale covering.** -/
theorem exists_etale_section
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R A))) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Algebra.Etale R S ∧
      Module.FaithfullyFlat R S ∧ Nonempty (A →ₐ[R] S) := by
  choose q hq using hsurj
  choose S iS iA hEt hp φ using fun p ↦ exists_etale_algHom_over (R := R) (q p)
  have hopen : ∀ p, IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R (S p)))) := fun p ↦
    have := hEt p
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := R)
      (S := S p)).isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen
    fun p _ ↦ Set.mem_iUnion.2 ⟨p, by
      have h := hp p
      rwa [hq] at h⟩
  have : ∀ p : t, Algebra.Etale R (S p) := fun p ↦ hEt p
  refine ⟨Π p : t, S p, inferInstance, inferInstance, inferInstance, ?_,
    ⟨AlgHom.pi fun p : t ↦ (φ p).some⟩⟩
  refine Module.FaithfullyFlat.of_comap_surjective fun x ↦ ?_
  obtain ⟨p, hpt, y, rfl⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun p : t ↦ S p) ⟨p, hpt⟩) y, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  rfl

end Checks.SmoothEtale
