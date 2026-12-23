import Canon.Lemmas.ClassicalLanglands.Mukai.CartierComplement
import Canon.Lemmas.RingTheory.PrincipalPolynomialIdeal
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The translates of a chart that meet it

Let the multiplicative group act on a separated scheme. The pairs of a number and a point of an
affine chart such that the number moves the point within the chart form an affine open of the
product of the affine line with the chart. If the chart is smooth, this open is the locus where a
polynomial is not zero.

## Main definitions and results

* `AlgebraicGeometry.IsAffineOpen.exists_polynomial`: affine opens of the product.
* `AlgebraicGeometry.laurentEval`: the value of a Laurent polynomial.
* `AlgebraicGeometry.hom_ext_laurentEval`: morphisms from the product with the multiplicative group.
* `AlgebraicGeometry.exists_polynomial_mem_opensRange_iff`: the polynomial of a chart.
-/

universe u

open CategoryTheory Limits TopologicalSpace LaurentPolynomial

noncomputable section

namespace AlgebraicGeometry

/-- The ideal of the complement of an affine open of the spectrum of a smooth domain is locally
principal. -/
theorem IsAffineOpen.exists_dvd_of_mem_vanishingIdeal_compl (k : Type u) [Field k] {R : Type u}
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.Smooth k R] {W : Opens (PrimeSpectrum R)}
    (hW : IsAffineOpen (X := Spec (.of R)) W) (hne : (W : Set (PrimeSpectrum R)).Nonempty)
    (q : Ideal R) [q.IsPrime] :
    ∃ s ∉ q, ∃ f ∈ PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum R))ᶜ,
      ∀ x ∈ PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum R))ᶜ, f ∣ s * x := by
  let e := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  let T : (Spec (.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let _ : Algebra k Γ(Spec (.of R), T) := (e.toRingHom.comp (algebraMap k R)).toAlgebra
  let e' : R ≃ₐ[k] Γ(Spec (.of R), T) := { e with commutes' := fun _ => rfl }
  have : Algebra.Smooth k Γ(Spec (.of R), T) := Algebra.Smooth.of_equiv e'
  obtain ⟨w, hw⟩ := hne
  have : Nonempty T.1 := ⟨⟨w, trivial⟩⟩
  have : Nonempty (Scheme.Opens.toScheme (X := Spec (.of R)) W) := ⟨⟨w, hw⟩⟩
  have h0 : T.2.fromSpec = Spec.map (Scheme.ΓSpecIso (.of R)).inv :=
    IsAffineOpen.fromSpec_top.trans (Scheme.isoSpec_Spec_inv _)
  have h3 (r : Spec (.of R)) : T.2.fromSpec (Spec.map (Scheme.ΓSpecIso (.of R)).hom r) = r := by
    rw [h0, ← Scheme.Hom.comp_apply, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    rfl
  let Z : Closeds (Spec (.of R)) := ⟨(W : Set (PrimeSpectrum R))ᶜ, W.isOpen.isClosed_compl⟩
  have h1 (x : Γ(Spec (.of R), T)) : x ∈ (Scheme.IdealSheafData.vanishingIdeal Z).ideal T ↔
      e.symm x ∈ PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum R))ᶜ := by
    refine (PrimeSpectrum.mem_vanishingIdeal _ _).trans (Iff.trans ⟨fun h r hr => ?_,
      fun h p hp => ?_⟩ (PrimeSpectrum.mem_vanishingIdeal _ _).symm)
    · exact h (Spec.map (Scheme.ΓSpecIso (.of R)).hom r) ((h3 r).symm ▸ hr : _ ∈ Z)
    · have h2 := h (T.2.fromSpec p) hp
      rw [h0] at h2
      have h4 : e (e.symm x) ∈ p.asIdeal := h2
      rwa [e.apply_symm_apply] at h4
  obtain ⟨g, hg, f, hf, -, h⟩ :=
    hW.exists_locally_generator_vanishingIdeal_compl_of_smooth T k (q.comap e.symm.toRingHom)
  refine ⟨e.symm g, hg, e.symm f, (h1 f).1 hf, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := h (e x) ((h1 _).2 ((e.symm_apply_apply x).symm ▸ hx))
  refine ⟨e.symm c, ?_⟩
  have h2 := congrArg e.symm hc
  rw [map_mul, map_mul, e.symm_apply_apply] at h2
  rw [h2, mul_comm]

open Polynomial in
/-- An affine open of `𝔸¹ × Spec A`, for a smooth domain `A`, that contains `{1} × Spec A` is the
locus where one polynomial is not zero. -/
theorem IsAffineOpen.exists_polynomial (k : Type u) [Field k] {A : Type u} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.Smooth k A] {W : Opens (PrimeSpectrum A[X])}
    (hW : IsAffineOpen (X := Spec (.of A[X])) W)
    (h1 : ∀ y : PrimeSpectrum A, PrimeSpectrum.comap (evalRingHom 1) y ∈ W) :
    ∃ P : A[X], P.eval 1 = 1 ∧ (∀ y, y ∈ W ↔ P ∉ y.asIdeal) ∧ (Ideal.span {P}).IsRadical := by
  have : Algebra.Smooth A A[X] := {}
  have : Algebra.Smooth k A[X] := Algebra.Smooth.comp k A A[X]
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let J := PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum A[X]))ᶜ
  have hJ : PrimeSpectrum.zeroLocus (J : Set A[X]) = (W : Set (PrimeSpectrum A[X]))ᶜ := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact W.isOpen.isClosed_compl.closure_eq
  have hmem (y : PrimeSpectrum A[X]) (hy : y ∈ W) : ∃ j ∈ J, j ∉ y.asIdeal := by
    have h2 : y ∉ PrimeSpectrum.zeroLocus (J : Set A[X]) := fun h3 => (hJ.le h3 :) hy
    rw [PrimeSpectrum.mem_zeroLocus, Set.not_subset] at h2
    exact h2
  have h2 : J.map (evalRingHom 1) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨j, hj, hjm⟩ := hmem _ (h1 ⟨m, hm.isPrime⟩)
    exact hjm (hle (Ideal.mem_map_of_mem _ hj))
  obtain ⟨j, hj, hj1⟩ := (Ideal.mem_map_iff_of_surjective (evalRingHom (1 : A))
    fun a => ⟨Polynomial.C a, eval_C⟩).1 (h2 ▸ trivial : (1 : A) ∈ J.map (evalRingHom 1))
  obtain ⟨P, hP1, hP⟩ := Ideal.exists_span_eq_of_eval (J := J) (a := 1) (φ := 1)
    J.fg_of_isNoetherianRing (fun q hq =>
      hW.exists_dvd_of_mem_vanishingIdeal_compl k ⟨_, h1 ⊥⟩ q)
    ⟨j, hj, hj1⟩ (fun _ _ => one_dvd _) one_ne_zero fun m hm => by
      have : IsDomain (Localization.AtPrime m) :=
        IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
      exact Algebra.Smooth.uniqueFactorizationMonoid_atPrime k A m
  refine ⟨P, hP1, fun y => ?_, hP ▸ PrimeSpectrum.isRadical_vanishingIdeal _⟩
  rw [← not_iff_not, not_not]
  refine (Set.ext_iff.1 hJ y).symm.trans ?_
  rw [hP, PrimeSpectrum.zeroLocus_span, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  rfl

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {Z : Scheme.{u}}

variable (A) in
/-- The value of a Laurent polynomial at a non-zero number. -/
def laurentEval (t : kˣ) : A[T;T⁻¹] →+* A :=
  eval₂ (RingHom.id A) (Units.map (algebraMap k A).toMonoidHom t)

/-- The value of a polynomial. -/
theorem laurentEval_toLaurent (t : kˣ) (p : Polynomial A) :
    laurentEval A t (Polynomial.toLaurent p) = p.eval (algebraMap k A t) :=
  eval₂_toLaurent _ _ _

/-- Morphisms to a separated scheme from the product of the multiplicative group with the spectrum
of a domain agree if they agree at all non-zero numbers. -/
theorem hom_ext_laurentEval [Infinite k] [IsDomain A] [Z.IsSeparated]
    {f g : Spec (.of A[T;T⁻¹]) ⟶ Z}
    (h : ∀ t : kˣ, Spec.map (CommRingCat.ofHom (laurentEval A t)) ≫ f =
      Spec.map (CommRingCat.ofHom (laurentEval A t)) ≫ g) : f = g := by
  let q : (∐ fun _ : kˣ => Spec (.of A)) ⟶ Spec (.of A[T;T⁻¹]) :=
    Sigma.desc fun t => Spec.map (CommRingCat.ofHom (laurentEval A t))
  have hinj : Function.Injective (algebraMap k A) := (algebraMap k A).injective
  have hq : IsDominant q := ⟨PrimeSpectrum.isTopologicalBasis_basic_opens.dense_iff.2 (by
    rintro _ ⟨a, rfl⟩ ⟨y, hy⟩
    have ha : a ≠ 0 := fun h0 => hy (h0 ▸ zero_mem _)
    obtain ⟨n, p, hp⟩ := exists_T_pow a
    have hp0 : p * Polynomial.X ≠ 0 := by
      refine mul_ne_zero (fun h0 => ha ?_) Polynomial.X_ne_zero
      rw [h0, map_zero] at hp
      exact (isUnit_T n).mul_left_eq_zero.1 hp.symm
    obtain ⟨t, ht⟩ : ∃ t : k, (p * Polynomial.X).eval (algebraMap k A t) ≠ 0 := by
      by_contra! h0
      exact hp0 (Polynomial.eq_zero_of_infinite_isRoot _
        ((Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.2 h0)))
    rw [Polynomial.eval_mul, Polynomial.eval_X] at ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact right_ne_zero_of_mul ht (map_zero _)
    let z : Spec (.of A) := (⊥ : PrimeSpectrum A)
    refine ⟨_, ?_, Sigma.ι (fun _ : kˣ => Spec (.of A)) (Units.mk0 t ht0) z, rfl⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
    intro h1
    have h2 : laurentEval A (Units.mk0 t ht0) a = 0 := h1
    refine left_ne_zero_of_mul ht ?_
    refine (laurentEval_toLaurent (Units.mk0 t ht0) p).symm.trans ?_
    rw [hp, map_mul, h2, zero_mul])⟩
  exact ext_of_isDominant q (Sigma.hom_ext _ _ fun t => by
    rw [← Category.assoc, ← Category.assoc, Sigma.ι_desc]
    exact h t)

variable [IsDomain A] [Algebra.Smooth k A] [Z.IsSeparated] {u : Spec (.of A) ⟶ Z}
  [IsOpenImmersion u] {α : Spec (.of A[T;T⁻¹]) ⟶ Z} {ρ : kˣ → (Z ⟶ Z)}

/-- **The translates of a smooth affine chart that meet it**: the number `t` moves a point of the
chart within it if and only if the value of `P` at `t` is not zero at the point. -/
theorem exists_polynomial_mem_opensRange_iff (h1 : ρ 1 = 𝟙 Z)
    (hα : ∀ t, Spec.map (CommRingCat.ofHom (laurentEval A t)) ≫ α = u ≫ ρ t) :
    ∃ P : Polynomial A, P.eval 1 = 1 ∧ (Ideal.span {P}).IsRadical ∧ (Polynomial.X ∣ P) ∧
      ∀ y : Spec (.of A[T;T⁻¹]), α y ∈ u.opensRange ↔ Polynomial.toLaurent P ∉ y.asIdeal := by
  have hα' : IsAffineHom α := by
    have : IsAffineHom (α ≫ terminal.from Z) := inferInstance
    exact IsAffineHom.of_comp α (terminal.from Z)
  let j : Spec (.of A[T;T⁻¹]) ⟶ Spec (.of (Polynomial A)) :=
    Spec.map (CommRingCat.ofHom Polynomial.toLaurent)
  have hj : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial A)
  have hW := ((isAffineOpen_opensRange u).preimage α).image_of_isOpenImmersion j
  have hu (y : Spec (.of A)) :
      α (Spec.map (CommRingCat.ofHom (laurentEval A (1 : kˣ))) y) ∈ u.opensRange := by
    rw [← Scheme.Hom.comp_apply, hα, h1, Category.comp_id]
    exact ⟨y, rfl⟩
  obtain ⟨P, hP1, hP, hrad⟩ := hW.exists_polynomial k fun y => by
    refine ⟨Spec.map (CommRingCat.ofHom (laurentEval A (1 : kˣ))) y, hu y, ?_⟩
    · refine PrimeSpectrum.ext (Ideal.ext fun p => ?_)
      show laurentEval A (1 : kˣ) (Polynomial.toLaurent p) ∈ y.asIdeal ↔ p.eval 1 ∈ y.asIdeal
      rw [laurentEval_toLaurent, Units.val_one, map_one]
  refine ⟨P, hP1, hrad, ?_, fun y => ?_⟩
  · rw [← Ideal.mem_span_singleton, ← (Ideal.span_singleton_prime Polynomial.X_ne_zero).2
      Polynomial.prime_X |>.isRadical.radical, ← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
      PrimeSpectrum.mem_vanishingIdeal]
    intro y hy
    by_contra h
    obtain ⟨z, -, rfl⟩ := (hP y).2 h
    have h2 : Polynomial.toLaurent (Polynomial.X : Polynomial A) ∈ z.asIdeal :=
      hy (Ideal.subset_span rfl)
    rw [Polynomial.toLaurent_X] at h2
    exact z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 (isUnit_T 1))
  · refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (hP (j y))
    · exact ⟨y, h, rfl⟩
    · obtain ⟨z, hz, hzy⟩ := h
      rwa [j.isOpenEmbedding.injective hzy] at hz

end AlgebraicGeometry
