import Canon.AlgebraicGeometry.Prestack.Conventions
import Canon.AlgebraicGeometry.Prestack.Conventions.IdealSheafDilatation
import Canon.Lemmas.ComplementaryLemmas.QuadraticIdeal

namespace ComplementaryLemmas

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

section Cartier

variable {A : Type u} [CommRing A]

/-- The equation of a principal Cartier divisor is no zero divisor, whichever equation is taken. -/
theorem PrincipalCartierDivisor.mem_nonZeroDivisors (D : PrincipalCartierDivisor A) {f : A}
    (h : D.ideal = Ideal.span {f}) : f ∈ nonZeroDivisors A := by
  obtain ⟨g, hg, e⟩ := D.exists_eq_span
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (h ▸ e ▸ Ideal.mem_span_singleton_self g)
  exact (mul_mem_nonZeroDivisors.1 hg).2

/-- **A function that vanishes off a Cartier divisor vanishes**: the localisation `A → A_f` at its
equation is injective. -/
theorem PrincipalCartierDivisor.injective_algebraMap_away (D : PrincipalCartierDivisor A) {f : A}
    (h : D.ideal = Ideal.span {f}) : Function.Injective (algebraMap A (Localization.Away f)) :=
  IsLocalization.injective _ (Submonoid.powers_le.2 (D.mem_nonZeroDivisors h))

/-- The divisor is a closed subscheme, with the zeros of its equation as its points. -/
theorem PrincipalCartierDivisor.range_ι (D : PrincipalCartierDivisor A) {f : A}
    (h : D.ideal = Ideal.span {f}) :
    IsClosedImmersion D.ι ∧ Set.range D.ι = PrimeSpectrum.zeroLocus {f} := by
  refine ⟨IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective,
    (range_comap_of_surjective _ (Ideal.Quotient.mk D.ideal) Ideal.Quotient.mk_surjective).trans ?_⟩
  rw [Ideal.mk_ker, h, PrimeSpectrum.zeroLocus_span]

/-- The condition at one localisation may be read in any ring that is that localisation. -/
theorem exists_map_eq_span_iff (I : Ideal A) (s : A) (S : Type u) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] :
    (∃ f ∈ nonZeroDivisors S, I.map (algebraMap A S) = Ideal.span {f}) ↔
      ∃ f ∈ nonZeroDivisors (Localization.Away s),
        I.map (algebraMap A (Localization.Away s)) = Ideal.span {f} := by
  have key : ∀ (S T : Type u) [CommRing S] [CommRing T] [Algebra A S] [Algebra A T]
      (_ : S ≃ₐ[A] T), (∃ f ∈ nonZeroDivisors S, I.map (algebraMap A S) = Ideal.span {f}) →
        ∃ f ∈ nonZeroDivisors T, I.map (algebraMap A T) = Ideal.span {f} := by
    rintro S T _ _ _ _ e ⟨f, hf, h⟩
    refine ⟨e f, ?_, ?_⟩
    · exact (MulEquivClass.map_nonZeroDivisors e.toRingEquiv) ▸ Submonoid.mem_map_of_mem _ hf
    · rw [← e.toAlgHom.comp_algebraMap, ← Ideal.map_map, h, Ideal.map_span, Set.image_singleton]
      rfl
  exact ⟨key _ _ (IsLocalization.algEquiv (Submonoid.powers s) S _),
    key _ _ (IsLocalization.algEquiv (Submonoid.powers s) _ S)⟩

/-- The sheaf of an ideal on `Spec A` is an effective Cartier divisor if near every point one
equation, no zero divisor, generates the ideal. -/
theorem isEffectiveCartier_idealSheafOfIdeal_iff (I : Ideal A) :
    (idealSheafOfIdeal I).IsEffectiveCartier ↔ ∀ p : PrimeSpectrum A, ∃ s ∉ p.asIdeal,
      ∃ f ∈ nonZeroDivisors (Localization.Away s),
        I.map (algebraMap A (Localization.Away s)) = Ideal.span {f} := by
  let X := Spec (CommRingCat.of A)
  let e : A ≃+* Γ(X, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv
  have hmem (s : A) (x : X) : x ∈ X.basicOpen (e s) ↔ s ∉ x.asIdeal := by
    change x ∈ X.basicOpen ((Scheme.ΓSpecIso (CommRingCat.of A)).inv s) ↔ _
    rw [basicOpen_eq_of_affine]
    rfl
  have hloc (s : A) (V : X.affineOpens) (hV : (V : X.Opens) = X.basicOpen (e s)) :
      (∃ f ∈ nonZeroDivisors Γ(X, V), (idealSheafOfIdeal I).ideal V = Ideal.span {f}) ↔
        ∃ f ∈ nonZeroDivisors (Localization.Away s),
          I.map (algebraMap A (Localization.Away s)) = Ideal.span {f} := by
    let : Algebra Γ(X, ⊤) Γ(X, V) := (X.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    let : Algebra A Γ(X, V) := ((algebraMap Γ(X, ⊤) Γ(X, V)).comp (e : A →+* Γ(X, ⊤))).toAlgebra
    have : IsLocalization.Away (e s) Γ(X, V) :=
      (isAffineOpen_top X).isLocalization_of_eq_basicOpen (e s) (homOfLE le_top) hV
    have : IsLocalization.Away s Γ(X, V) := by
      have h := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers (e s)) Γ(X, V)
        e.symm
      have hs : (Submonoid.powers (e s)).map e.symm = Submonoid.powers s := by
        rw [Submonoid.map_powers, e.symm_apply_apply]
      change IsLocalization (Submonoid.powers s) _
      rwa [← hs]
    rw [← exists_map_eq_span_iff I s Γ(X, V)]
    have : (idealSheafOfIdeal I).ideal V = I.map (algebraMap A Γ(X, V)) := by
      change Ideal.map _ (Ideal.map _ I) = _
      rw [Ideal.map_map]
      rfl
    rw [this]
  refine ⟨fun h p => ?_, fun h x => ?_⟩
  · obtain ⟨U, f, hx, hf, h⟩ := h p
    obtain ⟨r, g, hr, hpr⟩ := exists_basicOpen_le_affine_inter (isAffineOpen_top X) U.2 p
      ⟨trivial, hx⟩
    obtain ⟨s, rfl⟩ := e.surjective r
    refine ⟨s, (hmem s p).1 hpr,
      (hloc s ⟨X.basicOpen (e s), (isAffineOpen_top X).basicOpen _⟩ rfl).1 ?_⟩
    have hVU : (⟨X.basicOpen (e s), (isAffineOpen_top X).basicOpen _⟩ : X.affineOpens) ≤ U :=
      hr.le.trans (X.basicOpen_le g)
    refine ⟨_, ?_, Scheme.IdealSheafData.ideal_eq_span_res hVU h⟩
    let := (X.presheaf.map (@homOfLE X.Opens _ (X.basicOpen (e s)) U hVU).op).hom.toAlgebra
    have := U.2.isLocalization_of_eq_basicOpen g (homOfLE hVU) hr
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers g) Γ(X, X.basicOpen (e s)) hf
  · obtain ⟨s, hs, h⟩ := h x
    obtain ⟨f, hf, h⟩ := (hloc s ⟨X.basicOpen (e s), (isAffineOpen_top X).basicOpen _⟩ rfl).2 h
    exact ⟨_, f, (hmem s x).2 hs, hf, h⟩

/-- **A principal Cartier divisor is an effective Cartier divisor**, the notion used for blow-ups.
-/
theorem PrincipalCartierDivisor.isEffectiveCartier (D : PrincipalCartierDivisor A) :
    (idealSheafOfIdeal D.ideal).IsEffectiveCartier := by
  obtain ⟨f, hf, h⟩ := D.exists_eq_span
  refine (isEffectiveCartier_idealSheafOfIdeal_iff _).2 fun p =>
    ⟨1, p.isPrime.one_notMem, algebraMap A _ f, IsLocalization.nonZeroDivisors_le_comap
      (Submonoid.powers (1 : A)) (Localization.Away (1 : A)) hf, ?_⟩
  rw [h, Ideal.map_span, Set.image_singleton]

/-- **Invertible ideals are effective Cartier divisors**: it is enough that `I · J = (a)` for some
`a` that is no zero divisor. -/
theorem isEffectiveCartier_of_mul_eq {I J : Ideal A} {a : A} (ha : a ∈ nonZeroDivisors A)
    (h : I * J = Ideal.span {a}) : (idealSheafOfIdeal I).IsEffectiveCartier := by
  refine (isEffectiveCartier_idealSheafOfIdeal_iff I).2 fun p => ?_
  have hmem : ∀ i ∈ I, ∀ j ∈ J, ∃ c, i * j = a * c := fun i hi j hj => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h ▸ Ideal.mul_mem_mul hi hj)
    exact ⟨c, by rw [← hc, mul_comm]⟩
  have hcancel : ∀ x y : A, a * x = a * y → x = y := fun x y e =>
    sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 ha).1 _ (by rw [mul_sub, e, sub_self]))
  have key : ∃ i ∈ I, ∃ j ∈ J, ∃ s ∉ p.asIdeal, i * j = a * s := by
    by_contra hcon
    push Not at hcon
    have hle : I * J ≤ Ideal.span {a} * p.asIdeal := by
      refine Ideal.mul_le.2 fun i hi j hj => ?_
      obtain ⟨s, hs⟩ := hmem i hi j hj
      rw [hs]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a)
        (by_contra fun hsp => hcon i hi j hj s hsp hs)
    obtain ⟨t, ht, hat⟩ :=
      Ideal.mem_span_singleton_mul.1 (hle (h ▸ Ideal.mem_span_singleton_self a))
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (hcancel t 1 (by rw [hat, mul_one]) ▸ ht))
  obtain ⟨i, hi, j, hj, s, hs, e⟩ := key
  have hle := IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) (Localization.Away s)
  have hsu : IsUnit (algebraMap A (Localization.Away s) s) :=
    IsLocalization.Away.algebraMap_isUnit s
  refine ⟨s, hs, algebraMap A _ i, ?_, le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) ?_⟩
  · have : algebraMap A (Localization.Away s) i * algebraMap A _ j ∈ nonZeroDivisors _ := by
      rw [← map_mul, e, map_mul]
      exact mul_mem (hle ha) hsu.mem_nonZeroDivisors
    exact (mul_mem_nonZeroDivisors.1 this).1
  · obtain ⟨c, hc⟩ := hmem x hx j hj
    have hxs : x * s = i * c := hcancel _ _ (by linear_combination i * hc - x * e)
    obtain ⟨v, hv⟩ := hsu.exists_left_inv
    refine Ideal.mem_span_singleton'.2 ⟨v * algebraMap A _ c, ?_⟩
    have : algebraMap A (Localization.Away s) (x * s) = algebraMap A _ (i * c) := by rw [hxs]
    rw [map_mul, map_mul] at this
    linear_combination (-v) * this + algebraMap A _ x * hv
  · exact (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ hi)

end Cartier

section Examples

/-- On the affine line, as over any principal ideal domain, every ideal but zero is that of a
principal Cartier divisor. -/
theorem PrincipalCartierDivisor.exists_ideal_eq_iff {A : Type u} [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] (I : Ideal A) :
    (∃ D : PrincipalCartierDivisor A, D.ideal = I) ↔ I ≠ ⊥ := by
  constructor
  · rintro ⟨⟨J, f, hf, rfl⟩, rfl⟩ h
    exact nonZeroDivisors.ne_zero hf (Ideal.span_singleton_eq_bot.1 h)
  · intro h
    obtain ⟨f, rfl⟩ := IsPrincipalIdealRing.principal I
    exact ⟨⟨_, f, mem_nonZeroDivisors_of_ne_zero fun h0 => h (Ideal.span_singleton_eq_bot.2 h0),
      rfl⟩, rfl⟩

/-- The point `(2, 1 + √-5)` of `Spec ℤ[√-5]` is an effective Cartier divisor, but not a principal
one. -/
theorem PrincipalCartierDivisor.isEffectiveCartier_sqrtIdeal_and_ne :
    (idealSheafOfIdeal sqrtIdeal).IsEffectiveCartier ∧
      ∀ D : PrincipalCartierDivisor (ℤ√(-5)), D.ideal ≠ sqrtIdeal := by
  refine ⟨isEffectiveCartier_of_mul_eq (mem_nonZeroDivisors_iff_right.2 fun x hx => ?_)
    sqrtIdeal_mul_self, fun D hD => ?_⟩
  · have hre := congrArg Zsqrtd.re hx
    have him := congrArg Zsqrtd.im hx
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Zsqrtd.re_zero,
      Zsqrtd.im_zero] at hre him
    ext
    · rw [Zsqrtd.re_zero]
      omega
    · rw [Zsqrtd.im_zero]
      omega
  · obtain ⟨f, -, hf⟩ := D.exists_eq_span
    exact sqrtIdeal_ne_span_singleton f (hD ▸ hf)

/-- The equation `2 = 0` on `Spec ℤ/4`, whose left side is a zero divisor, is that of no Cartier
divisor. -/
theorem PrincipalCartierDivisor.ideal_ne_span_two (D : PrincipalCartierDivisor (ZMod 4)) :
    D.ideal ≠ Ideal.span {2} := fun h =>
  absurd ((mem_nonZeroDivisors_iff.1 (D.mem_nonZeroDivisors h)).1 2 (by decide)) (by decide)

/-- **Two equations are too many**: the point `2 = X = 0` of `Spec ℤ[X]` is no Cartier divisor. -/
theorem PrincipalCartierDivisor.ideal_ne_span_two_X (D : PrincipalCartierDivisor ℤ[X]) :
    D.ideal ≠ Ideal.span {2, X} := by
  intro h
  obtain ⟨f, -, hf⟩ := D.exists_eq_span
  have hdvd (g : ℤ[X]) (hg : g ∈ ({2, X} : Set ℤ[X])) : f ∣ g :=
    Ideal.mem_span_singleton.1 (hf ▸ h ▸ Ideal.subset_span hg)
  -- `f` is a constant that divides `X`, so a unit; but the ideal is not the whole ring
  obtain ⟨c, rfl⟩ : ∃ c, C c = f := ⟨f.coeff 0, (eq_C_of_natDegree_eq_zero (Nat.le_zero.1
    ((natDegree_le_of_dvd (hdvd 2 (by simp)) two_ne_zero).trans_eq (natDegree_ofNat 2)))).symm⟩
  obtain ⟨q, hq⟩ := hdvd X (by simp)
  have hc : IsUnit (C c) := isUnit_C.2 (IsUnit.of_mul_eq_one (q.coeff 1) (by
    rw [← coeff_C_mul, ← hq, coeff_X_one]))
  have h1 : (1 : ℤ[X]) ∈ Ideal.span {2, X} := by
    rw [← h, hf, Ideal.span_singleton_eq_top.2 hc]
    trivial
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h1
  have := congrArg (fun g : ℤ[X] => g.coeff 0) hab
  simp only [coeff_add, mul_coeff_zero, coeff_X_zero, mul_zero, add_zero, coeff_ofNat_zero,
    coeff_one_zero] at this
  omega

end Examples

end ComplementaryLemmas
