import Canon.Lemmas.AlgebraicGeometry.Sumihiro.ChartPolynomial

/-!
# The coefficients of the polynomial of a chart

Let the multiplicative group act on a separated scheme. The coefficients of the polynomial of a
smooth affine chart are functions on the chart. A number that moves a point within the chart
multiplies their values by its powers, up to a common factor.

## Main result

* `AlgebraicGeometry.mul_map_coeff`
-/

universe u

open CategoryTheory Limits TopologicalSpace LaurentPolynomial

noncomputable section

namespace Polynomial

attribute [local instance] Polynomial.algebra Polynomial.isLocalization

/-- Scaling the variable and localising keeps principal ideals radical. -/
theorem isRadical_span_map_comp {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (M : Submonoid A) [IsLocalization M R] {P : A[X]} (hP : (Ideal.span {P}).IsRadical) {t : A}
    (ht : IsUnit t) : (Ideal.span {(P.comp (C t * X)).map (algebraMap A R)}).IsRadical := by
  let _ := ht.invertible
  let e := algEquivCMulXAddC t 0
  have he : e P = P.comp (C t * X) := by
    rw [algEquivCMulXAddC_apply, C_0, add_zero]
    rfl
  have h1 : (Ideal.span {e P}).IsRadical := by
    have h2 : Ideal.span {e P} = (Ideal.span {P}).comap e.toRingEquiv.symm := by
      rw [Ideal.comap_symm, Ideal.map_span, Set.image_singleton]
      rfl
    exact h2 ▸ hP.comap _
  have h3 : Ideal.span {(P.comp (C t * X)).map (algebraMap A R)} =
      (Ideal.span {e P}).map (algebraMap A[X] R[X]) := by
    rw [Ideal.map_span, Set.image_singleton, he]
    rfl
  rw [h3, ← h1.radical, IsLocalization.map_radical (M.map (C : A →+* A[X]))]
  exact Ideal.radical_isRadical _

/-- Two polynomials of the same degree with the same zeros agree up to a constant, if the first
generates a radical ideal. -/
theorem C_mul_eq_of_forall_mem {R : Type*} [CommRing R] [IsDomain R] {Φ Ψ : R[X]}
    (hΦ : (Ideal.span {Φ}).IsRadical) (h : ∀ y : PrimeSpectrum R[X], Φ ∈ y.asIdeal → Ψ ∈ y.asIdeal)
    (hd : Φ.natDegree = Ψ.natDegree) (h1 : Ψ.eval 1 = 1) : C (Φ.eval 1) * Ψ = Φ := by
  have h2 : Ψ ∈ (Ideal.span {Φ}).radical := by
    rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.mem_vanishingIdeal]
    exact fun y hy => h y (hy (Ideal.subset_span rfl))
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 (hΦ.radical.le h2)
  have h0 : Φ * c ≠ 0 := fun h0 => by
    rw [h0, eval_zero] at h1
    exact zero_ne_one h1
  rw [natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), left_eq_add] at hd
  obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hd
  rw [eval_mul, eval_C] at h1
  rw [mul_left_comm, ← C_mul, h1, C_1, mul_one]

end Polynomial

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {Z : Scheme.{u}}

variable [IsDomain A] [Z.IsSeparated] {u : Spec (.of A) ⟶ Z}
  [IsOpenImmersion u] {α : Spec (.of A[T;T⁻¹]) ⟶ Z} {ρ : kˣ → (Z ⟶ Z)} {P : Polynomial A}

/-- A ring map whose map of spectra is an open immersion, from a domain to a nontrivial ring, is
injective. -/
theorem injective_of_isOpenImmersion {R : Type u} [CommRing R] [Nontrivial R] (b : A →+* R)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom b))] : Function.Injective b := by
  refine (injective_iff_map_eq_zero b).2 fun x hx => ?_
  by_contra h0
  obtain ⟨y⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  have h1 := (Spec.map (CommRingCat.ofHom b)).isOpenEmbedding.isOpen_range
  have h2 : (⊥ : PrimeSpectrum A) ∈ Set.range (Spec.map (CommRingCat.ofHom b)) :=
    ((PrimeSpectrum.le_iff_specializes ⊥ _).1 bot_le).mem_open h1
      ⟨(y : Spec (.of R)), rfl⟩
  obtain ⟨z, hz⟩ := h2
  have h3 : x ∈ (⊥ : PrimeSpectrum A).asIdeal := by
    rw [← hz]
    exact (hx ▸ zero_mem _ : b x ∈ (z : PrimeSpectrum R).asIdeal)
  exact h0 h3

/-- Ring maps from Laurent polynomials agree if they agree on the constants and the variable. -/
theorem _root_.LaurentPolynomial.ringHom_ext' {A R : Type*} [CommRing A] [CommRing R]
    {f g : A[T;T⁻¹] →+* R} (h1 : ∀ a, f (C a) = g (C a)) (h2 : f (T 1) = g (T 1)) : f = g := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial A))
    (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · simpa [algebraMap_eq_toLaurent] using h1 a
  · simpa [algebraMap_eq_toLaurent] using h2

include k in
/-- The coefficients are semi-invariant on each localisation of the chart that a number moves within
the chart. -/
theorem mul_map_coeff_of_isLocalization [Infinite k] (hmul : ∀ s t, ρ s ≫ ρ t = ρ (s * t))
    (hα : ∀ t, Spec.map (CommRingCat.ofHom (laurentEval A t)) ≫ α = u ≫ ρ t)
    (hP1 : P.eval 1 = 1) (hrad : (Ideal.span {P}).IsRadical) (hX : Polynomial.X ∣ P)
    (hP : ∀ y : Spec (.of A[T;T⁻¹]), α y ∈ u.opensRange ↔ Polynomial.toLaurent P ∉ y.asIdeal)
    (t : kˣ) {R : Type u} [CommRing R] [IsDomain R] [Algebra A R] (M : Submonoid A)
    [IsLocalization M R] (b : A →+* R) (hinj : Function.Injective (algebraMap A R))
    (hinj' : Function.Injective b)
    (hbk : ∀ c : k, b (algebraMap k A c) = algebraMap A R (algebraMap k A c))
    (hb : Spec.map (CommRingCat.ofHom b) ≫ u =
      Spec.map (CommRingCat.ofHom (algebraMap A R)) ≫ u ≫ ρ t) (i : ℕ) :
    algebraMap A R (P.eval (algebraMap k A t)) * b (P.coeff i) =
      algebraMap A R (P.coeff i * algebraMap k A t ^ i) := by
  let t' : Aˣ := Units.map (algebraMap k A).toMonoidHom t
  let _ : Algebra k R := ((algebraMap A R).comp (algebraMap k A)).toAlgebra
  let Φ := (P.comp (Polynomial.C (t' : A) * Polynomial.X)).map (algebraMap A R)
  let Ψ := P.map b
  have hΦ1 : Φ.eval 1 = algebraMap A R (P.eval (algebraMap k A t)) := by
    rw [← map_one (algebraMap A R), Polynomial.eval_map_apply, Polynomial.eval_comp]
    simp [t']
  let φ₁ : A[T;T⁻¹] →+* R[T;T⁻¹] := eval₂ (C.comp (algebraMap A R))
    (Units.map C.toMonoidHom (Units.map (algebraMap A R).toMonoidHom t') * (isUnit_T 1).unit)
  let φ₂ : A[T;T⁻¹] →+* R[T;T⁻¹] := eval₂ (C.comp b) (isUnit_T 1).unit
  have h12 : Spec.map (CommRingCat.ofHom φ₁) ≫ α = Spec.map (CommRingCat.ofHom φ₂) ≫ α := by
    refine hom_ext_laurentEval (k := k) fun s => ?_
    have h3 : (laurentEval R s).comp φ₁ = (algebraMap A R).comp (laurentEval A (t * s)) := by
      refine LaurentPolynomial.ringHom_ext' (fun a => ?_) ?_
      · simp [φ₁, laurentEval]
      · simp [φ₁, laurentEval, t']
        exact Or.inl rfl
    have h4 : (laurentEval R s).comp φ₂ = b.comp (laurentEval A s) := by
      refine LaurentPolynomial.ringHom_ext' (fun a => ?_) ?_
      · simp [φ₂, laurentEval]
      · simp [φ₂, laurentEval]
        exact (hbk s).symm
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, h3, h4, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp,
      Spec.map_comp_assoc, Spec.map_comp_assoc, hα, hα, ← Category.assoc, ← Category.assoc, hb]
    rw [← hmul]
    simp only [Category.assoc]
  have hφ₁ : φ₁ (Polynomial.toLaurent P) = Polynomial.toLaurent Φ := by
    have h3 : φ₁.comp Polynomial.toLaurent = Polynomial.toLaurent.comp
        ((Polynomial.mapRingHom (algebraMap A R)).comp
          (Polynomial.compRingHom (Polynomial.C (t' : A) * Polynomial.X))) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp [φ₁]
      · simp [φ₁]
    exact RingHom.congr_fun h3 P
  have hφ₂ : φ₂ (Polynomial.toLaurent P) = Polynomial.toLaurent Ψ := by
    have h3 : φ₂.comp Polynomial.toLaurent =
        Polynomial.toLaurent.comp (Polynomial.mapRingHom b) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp [φ₂]
      · simp [φ₂]
    exact RingHom.congr_fun h3 P
  have hz (z : Spec (.of R[T;T⁻¹])) (h : φ₁ (Polynomial.toLaurent P) ∈ z.asIdeal) :
      φ₂ (Polynomial.toLaurent P) ∈ z.asIdeal := by
    have h3 := (hP (Spec.map (CommRingCat.ofHom φ₁) z)).not_left
    have h4 := (hP (Spec.map (CommRingCat.ofHom φ₂) z)).not_left
    rw [← Scheme.Hom.comp_apply] at h3 h4
    rw [h12] at h3
    exact (h3.symm.trans h4).1 h
  have key : Polynomial.C (Φ.eval 1) * Ψ = Φ := by
    refine Polynomial.C_mul_eq_of_forall_mem
      (Polynomial.isRadical_span_map_comp M hrad t'.isUnit) (fun y hy => ?_) ?_ ?_
    · by_cases hXy : Polynomial.X ∈ y.asIdeal
      · refine Ideal.mem_of_dvd _ ?_ hXy
        simpa using Polynomial.map_dvd b hX
      · obtain ⟨z, rfl⟩ := (PrimeSpectrum.localization_away_comap_range R[T;T⁻¹]
          (Polynomial.X : Polynomial R)).ge hXy
        exact (hφ₂ ▸ hz z (hφ₁ ▸ hy) : Polynomial.toLaurent Ψ ∈ _)
    · rw [Polynomial.natDegree_map_eq_of_injective hinj,
        Polynomial.natDegree_map_eq_of_injective hinj', Polynomial.natDegree_comp,
        Polynomial.natDegree_C_mul_X _ t'.ne_zero, mul_one]
    · rw [← map_one b, Polynomial.eval_map_apply, hP1]
  have h1 := congrArg (fun p => p.coeff i) key
  simp only [Polynomial.coeff_C_mul, Φ, Ψ, Polynomial.coeff_map,
    Polynomial.comp_C_mul_X_coeff] at h1
  rwa [hΦ1] at h1

omit [Z.IsSeparated] in
/-- Numbers act by isomorphisms. -/
theorem isIso_of_comp_eq (h1 : ρ 1 = 𝟙 Z) (hmul : ∀ s t, ρ s ≫ ρ t = ρ (s * t)) (t : kˣ) :
    IsIso (ρ t) :=
  ⟨ρ t⁻¹, by rw [hmul, mul_inv_cancel, h1], by rw [hmul, inv_mul_cancel, h1]⟩

omit [IsDomain A] [Z.IsSeparated] in
/-- A number moves a point of the chart within it if the value of the polynomial is not zero. -/
theorem apply_mem_opensRange_iff
    (hα : ∀ t, Spec.map (CommRingCat.ofHom (laurentEval A t)) ≫ α = u ≫ ρ t)
    (hP : ∀ y : Spec (.of A[T;T⁻¹]), α y ∈ u.opensRange ↔ Polynomial.toLaurent P ∉ y.asIdeal)
    (t : kˣ) (y : Spec (.of A)) :
    ρ t (u y) ∈ u.opensRange ↔ P.eval (algebraMap k A t) ∉ y.asIdeal := by
  have h1 := hP (Spec.map (CommRingCat.ofHom (laurentEval A t)) y)
  rw [← Scheme.Hom.comp_apply, hα] at h1
  refine h1.trans (not_congr ?_)
  show laurentEval A t (Polynomial.toLaurent P) ∈ y.asIdeal ↔ _
  rw [laurentEval_toLaurent]

/-- **The coefficients are semi-invariant**: a number `t` that moves the point `φ` of the chart to
the point `ψ` multiplies their values by its powers, up to the value of the polynomial at `t`. -/
theorem mul_map_coeff [Infinite k] {p : Z ⟶ Spec (.of k)}
    (h1 : ρ 1 = 𝟙 Z) (hmul : ∀ s t, ρ s ≫ ρ t = ρ (s * t))
    (hu : u ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A))) (hρ : ∀ t, ρ t ≫ p = p)
    (hα : ∀ t, Spec.map (CommRingCat.ofHom (laurentEval A t)) ≫ α = u ≫ ρ t)
    (hP1 : P.eval 1 = 1) (hrad : (Ideal.span {P}).IsRadical) (hX : Polynomial.X ∣ P)
    (hP : ∀ y : Spec (.of A[T;T⁻¹]), α y ∈ u.opensRange ↔ Polynomial.toLaurent P ∉ y.asIdeal)
    (t : kˣ) {R : Type u} [CommRing R] {φ ψ : A →+* R}
    (h : Spec.map (CommRingCat.ofHom ψ) ≫ u = Spec.map (CommRingCat.ofHom φ) ≫ u ≫ ρ t) (i : ℕ) :
    φ (P.eval (algebraMap k A t)) * ψ (P.coeff i) = φ (P.coeff i * algebraMap k A t ^ i) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let a := P.eval (algebraMap k A t)
  have hmem (y : Spec (.of A)) : ρ t (u y) ∈ u.opensRange ↔ a ∉ y.asIdeal :=
    apply_mem_opensRange_iff hα hP t y
  have hunit : IsUnit (φ a) := by
    by_contra hnot
    obtain ⟨m, hm, ham⟩ := exists_max_ideal_of_mem_nonunits hnot
    let w : Spec (.of R) := (⟨m, hm.isPrime⟩ : PrimeSpectrum R)
    refine (hmem (Spec.map (CommRingCat.ofHom φ) w)).1 ?_ ham
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← h]
    exact ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by
    rintro h0
    rw [h0, map_zero] at hunit
    exact not_isUnit_zero hunit
  let Q := Localization.Away a
  have ha := powers_le_nonZeroDivisors_of_noZeroDivisors ha0
  have : IsDomain Q := IsLocalization.isDomain_localization ha
  let f : Spec (.of Q) ⟶ Z := Spec.map (CommRingCat.ofHom (algebraMap A Q)) ≫ u ≫ ρ t
  have hf : Set.range f ⊆ Set.range u := by
    rintro _ ⟨w, rfl⟩
    exact (hmem (Spec.map (CommRingCat.ofHom (algebraMap A Q)) w)).2 fun h2 =>
      w.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 (IsLocalization.Away.algebraMap_isUnit a))
  obtain ⟨b, hb⟩ := Spec.map_surjective (IsOpenImmersion.lift u f hf)
  have hbu : Spec.map b ≫ u = f := by rw [hb, IsOpenImmersion.lift_fac]
  have : IsIso (ρ t) := isIso_of_comp_eq h1 hmul t
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A Q))) :=
    IsOpenImmersion.of_isLocalization a
  have : IsOpenImmersion (Spec.map b ≫ u) := hbu ▸ inferInstance
  have : IsOpenImmersion (Spec.map b) := IsOpenImmersion.of_comp _ u
  have hb2 := mul_map_coeff_of_isLocalization hmul hα hP1 hrad hX hP t (Submonoid.powers a) b.hom
    (IsLocalization.injective Q ha)
    (injective_of_isOpenImmersion b.hom) (fun c => by
      have h2 : Spec.map b ≫ u ≫ p = f ≫ p := by rw [← Category.assoc, hbu]
      rw [Category.assoc, Category.assoc, hρ, hu, ← Spec.map_comp, ← Spec.map_comp] at h2
      exact ConcreteCategory.congr_hom (Spec.map_injective h2) c) hbu i
  have hφ : (IsLocalization.Away.lift a hunit : Q →+* R).comp (algebraMap A Q) = φ :=
    IsLocalization.Away.lift_comp a hunit
  have hψ : (IsLocalization.Away.lift a hunit : Q →+* R).comp b.hom = ψ := by
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono u).1 ?_) :
      b ≫ CommRingCat.ofHom (IsLocalization.Away.lift a hunit : Q →+* R) = CommRingCat.ofHom ψ)
    rw [Spec.map_comp, Category.assoc, hbu, h, ← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun x => Spec.map (CommRingCat.ofHom x) ≫ u ≫ ρ t) hφ
  have h1 := congrArg (IsLocalization.Away.lift a hunit : Q →+* R) hb2
  rw [map_mul] at h1
  rw [← hφ, ← hψ]
  exact h1

end AlgebraicGeometry
