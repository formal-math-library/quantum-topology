import Canon.AlgebraicGeometry.Conic.Basic
import Canon.Lemmas.ComplementaryLemmas.Hypersurface.Basic
import Canon.Lemmas.ComplementaryLemmas.Hypersurface.TwoCharts
import Mathlib.RingTheory.MvPolynomial.Ideal

universe u

open CategoryTheory Limits MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `ℙⁿ_R = Proj R[x₀, …, xₙ]`. -/
local notation "ℙ[" n "; " R "]" => AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (n + 1)) R)

/-- The variable of `ℚ[x]`. -/
local notation "𝕩" => (Polynomial.X : Polynomial ℚ)

namespace AlgebraicGeometry

/-- `s / xⱼᵈ = 0` in `R[x/xⱼ]` forces `s = 0` when `R` is a domain. -/
theorem away_mk_eq_zero {R : Type u} [CommRing R] [IsDomain R] {n : ℕ} {j : Fin (n + 1)}
    {d : ℕ} {s : MvPolynomial (Fin (n + 1)) R}
    (hX : MvPolynomial.X j ∈ homogeneousSubmodule (Fin (n + 1)) R 1)
    (hs : s ∈ homogeneousSubmodule (Fin (n + 1)) R (d • 1))
    (h : Away.mk (homogeneousSubmodule (Fin (n + 1)) R) hX d s hs = 0) : s = 0 := by
  have h' := congrArg HomogeneousLocalization.val h
  rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk'_apply,
    IsLocalization.mk'_eq_zero_iff] at h'
  obtain ⟨⟨_, l, rfl⟩, hm⟩ := h'
  exact (mul_eq_zero.1 hm).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero j))

/-- If `Spec (A/(t)) ⟶ Spec A` composed with an isomorphism is an isomorphism, `t = 0`. -/
theorem eq_zero_of_spec_quotient_eq {A : Type u} [CommRing A] {P : Scheme.{u}} {t : A}
    (e : P ≅ Spec (.of (A ⧸ Ideal.span {t}))) (p : P ⟶ Spec (.of A)) [IsIso p]
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))) = p) :
    t = 0 := by
  have h1 : IsIso (e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))) := by
    rw [he]; infer_instance
  have h2 := IsIso.of_isIso_comp_left e.hom
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))))
  have h3 : IsIso (Scheme.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))).op) :=
    h2
  have h4 := Spec.fullyFaithful.isIso_of_isIso_map
    (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))).op
  have h5 := isIso_of_op (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))
  have h6 := congrArg (fun φ => φ.hom t)
    (IsIso.hom_inv_id (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))))
  have h7 : Ideal.Quotient.mk (Ideal.span {t}) t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply,
    CommRingCat.hom_ofHom, h7, map_zero] at h6
  exact h6.symm

/-- An isomorphism onto `Spec A` factors through `Spec (A/(0)) ⟶ Spec A`. -/
theorem exists_spec_quotient_of_eq_zero {A : Type u} [CommRing A] {P : Scheme.{u}} {t : A}
    (ht : t = 0) (p : P ⟶ Spec (.of A)) [IsIso p] :
    ∃ e : P ≅ Spec (.of (A ⧸ Ideal.span {t})),
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))) = p := by
  subst ht
  have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(0 : A)}))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y hxy => sub_eq_zero.1
      (zero_dvd_iff.1 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hxy))),
      Ideal.Quotient.mk_surjective⟩
  exact ⟨asIso p ≪≫ (asIso (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)))).symm, by simp⟩

/-- The coefficient of `xⱼ²` in `Σ cₗ xₗ²` is `cⱼ`. -/
theorem coeff_diagonal {R : Type u} [CommRing R] {n : ℕ} (c : Fin (n + 1) → R) (j : Fin (n + 1)) :
    MvPolynomial.coeff (Finsupp.single j 2)
      (∑ l, MvPolynomial.C (c l) * MvPolynomial.X l ^ 2 : MvPolynomial (Fin (n + 1)) R) = c j := by
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow,
    Finsupp.single_eq_single_iff, and_true, OfNat.ofNat_ne_zero, and_self, or_false, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `(3 − x²)(x² − 2)` is separable over `ℚ`:
`(2 − 20x²) f + (5x³ − 13x) f' = −12`. -/
theorem separable_three_sub_sq_mul : ((3 - 𝕩 ^ 2) * (𝕩 ^ 2 - 2)).Separable := by
  refine ⟨Polynomial.C (-1 / 12) * (2 - 20 * 𝕩 ^ 2),
    Polynomial.C (-1 / 12) * (5 * 𝕩 ^ 3 - 13 * 𝕩), ?_⟩
  have hd : Polynomial.derivative ((3 - 𝕩 ^ 2) * (𝕩 ^ 2 - 2)) = -4 * 𝕩 ^ 3 + 10 * 𝕩 := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_ofNat,
      Polynomial.derivative_X_pow_succ, Nat.cast_one, map_add, map_one, pow_one, zero_sub, neg_mul,
      sub_zero]
    ring
  have h12 : Polynomial.C (12 : ℚ) = 12 := Polynomial.C_ofNat 12
  have hC : (Polynomial.C (-1 / 12 : ℚ)) * 12 = -1 := by
    rw [← h12, ← Polynomial.C_mul]; norm_num
  have key : (2 - 20 * 𝕩 ^ 2) * ((3 - 𝕩 ^ 2) * (𝕩 ^ 2 - 2)) +
      (5 * 𝕩 ^ 3 - 13 * 𝕩) * (-4 * 𝕩 ^ 3 + 10 * 𝕩) = -12 := by ring
  rw [hd]
  linear_combination (Polynomial.C (-1 / 12 : ℚ)) * key - hC

/-- The irrelevant ideal of `R[x]` lies in the ideal of the variables. -/
theorem irrelevant_le_span_X {σ R : Type*} [CommRing R] :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ R)).toIdeal ≤
      Ideal.span (Set.range X) := by
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  simp only [Set.iUnion_subset_iff]
  intro i hi x hx
  rw [SetLike.mem_coe, ← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  by_contra! H
  have hm0 : m = 0 := Finsupp.ext fun j => H j trivial
  have := (mem_homogeneousSubmodule i x).1 hx (mem_support_iff.1 hm)
  rw [hm0, map_zero] at this
  exact hi.ne this

/-- `x₀² − A x₁² − B x₂²` is the diagonal form with coefficients `(1, −A, −B)`. -/
theorem sum_C_mul_X_sq_three {S : Type*} [CommRing S] (A B : S) :
    ∑ l, C (![1, -A, -B] l) * (X l : MvPolynomial (Fin 3) S) ^ 2 =
      X 0 ^ 2 - C A * X 1 ^ 2 - C B * X 2 ^ 2 := by
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, C_1, one_mul, C_neg, neg_mul, ← sub_eq_add_neg]

/-- If `Spec (A/(t))` is empty then `t` is a unit. -/
theorem isUnit_of_isEmpty_spec_quotient {A : Type u} [CommRing A] {t : A}
    (h : IsEmpty (Spec (.of (A ⧸ Ideal.span {t})))) : IsUnit t := by
  by_contra ht
  have : Nontrivial (A ⧸ Ideal.span {t}) :=
    Ideal.Quotient.nontrivial_iff.2 (fun h' => ht (Ideal.span_singleton_eq_top.1 h'))
  exact h.false (Classical.arbitrary (PrimeSpectrum (A ⧸ Ideal.span {t})))

/-- If `s/fᵈ` is a unit of `A_(f)` then `s` divides a power of `f`. -/
theorem exists_dvd_pow_of_isUnit_away_mk {R : Type u} [CommRing R] {n : ℕ}
    {f s : MvPolynomial (Fin (n + 1)) R} {e d : ℕ} (hf : f ∈ homogeneousSubmodule (Fin (n + 1)) R e)
    (hs : s ∈ homogeneousSubmodule (Fin (n + 1)) R (d • e))
    (h : IsUnit (Away.mk (homogeneousSubmodule (Fin (n + 1)) R) hf d s hs)) :
    ∃ m : ℕ, s ∣ f ^ m := by
  replace h := h.map (algebraMap (Away (homogeneousSubmodule (Fin (n + 1)) R) f)
    (Localization.Away f))
  rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk] at h
  have hu : IsUnit (algebraMap _ (Localization.Away f) s) := by
    have := h.mul (IsLocalization.map_units (Localization.Away f)
      (⟨f ^ d, d, rfl⟩ : Submonoid.powers f))
    rwa [Localization.mk_eq_mk', IsLocalization.mk'_spec] at this
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (IsLocalization.algebraMap_isUnit_iff (Submonoid.powers f)).1 hu
  exact ⟨m, hm⟩

/-- A nonzero form of positive degree in at least two variables divides no power of
each variable. -/
theorem not_forall_dvd_X_pow {k : Type u} [Field k] {n d : ℕ} (hn : 1 ≤ n)
    {s : MvPolynomial (Fin (n + 1)) k} (hs : s ≠ 0) (hd : 0 < d) (hhom : s.IsHomogeneous d) :
    ¬ ∀ j, ∃ m : ℕ, s ∣ X j ^ m := by
  intro H
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hs
  obtain ⟨l, hl⟩ : ∃ l, m l ≠ 0 := by
    by_contra! H'
    have h0 := hhom hm
    rw [show m = 0 from Finsupp.ext H', map_zero] at h0
    exact hd.ne h0
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj⟩ := exists_ne l
  obtain ⟨M, q, hq⟩ := H j
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact pow_ne_zero M (X_ne_zero j) (by rw [hq, mul_zero])
  have := congrArg (degreeOf l) hq
  rw [degreeOf_X_pow_of_ne M (Ne.symm hj), degreeOf_mul_eq hs hq0] at this
  exact hl (Nat.le_zero.1 ((monomial_le_degreeOf l (mem_support_iff.2 hm)).trans (by omega)))

/-- A ring map whose `Spec` is an isomorphism is surjective. -/
theorem surjective_of_isIso_spec_map {R S : CommRingCat.{u}} (f : R ⟶ S) [IsIso (Spec.map f)] :
    Function.Surjective f.hom := by
  have : IsIso (Scheme.Spec.map f.op) := ‹IsIso (Spec.map f)›
  have := Spec.fullyFaithful.isIso_of_isIso_map f.op
  have := isIso_of_op f
  exact (ConcreteCategory.bijective_of_isIso f).2

/-- A nonzero divisor of `xⱼᵃ (xₗ − λ xⱼ)`, `l ≠ j`, does not involve `xᵣ`, `r ∉ {j, l}`. -/
theorem degreeOf_eq_zero_of_dvd_X_pow_mul {k : Type u} [Field k] {n : ℕ}
    {s : MvPolynomial (Fin (n + 1)) k} {j l r : Fin (n + 1)} (hlj : l ≠ j) (hrj : r ≠ j)
    (hrl : r ≠ l) {a : ℕ} {c : k} (h : s ∣ X j ^ a * (X l - C c * X j)) : degreeOf r s = 0 := by
  obtain ⟨q, hq⟩ := h
  have hP : (X j ^ a * (X l - C c * X j) : MvPolynomial (Fin (n + 1)) k) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (X_ne_zero j)) fun h0 => ?_
    have := congrArg (coeff (Finsupp.single l 1)) h0
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X, if_pos rfl,
      if_neg (fun h => hlj (Finsupp.single_left_injective one_ne_zero h).symm), mul_zero,
      sub_zero, coeff_zero] at this
    exact one_ne_zero this
  have hs : s ≠ 0 := by rintro rfl; exact hP (by rw [hq, zero_mul])
  have hq0 : q ≠ 0 := by rintro rfl; exact hP (by rw [hq, mul_zero])
  have hle : degreeOf r (X j ^ a * (X l - C c * X j) : MvPolynomial (Fin (n + 1)) k) = 0 := by
    refine Nat.le_zero.1 ((degreeOf_mul_le _ _ _).trans ?_)
    rw [degreeOf_X_pow_of_ne a hrj, zero_add]
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ((degreeOf_C_mul_le _ _ _).trans ?_)) <;>
      simp only [degreeOf_X, if_neg hrl, if_neg hrj, le_refl]
  rw [hq, degreeOf_mul_eq hs hq0] at hle
  omega

/-- A form of degree 2 in `xⱼ` alone divides `xⱼ²`. -/
theorem dvd_X_sq_of_degreeOf_eq_zero {k : Type u} [Field k] {n : ℕ}
    {s : MvPolynomial (Fin (n + 1)) k} (hs : s ≠ 0) (hhom : s.IsHomogeneous 2) (j : Fin (n + 1))
    (h : ∀ r, r ≠ j → degreeOf r s = 0) : s ∣ X j ^ 2 := by
  have hsupp : ∀ m ∈ s.support, m = Finsupp.single j 2 := by
    intro m hm
    have hr : ∀ r, r ≠ j → m r = 0 := fun r hr =>
      Nat.le_zero.1 ((monomial_le_degreeOf r hm).trans (h r hr).le)
    have hdeg := hhom (mem_support_iff.1 hm)
    have hm' : m = Finsupp.single j (m j) := by
      ext r
      by_cases hr' : r = j
      · subst hr'; rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_apply, if_neg (Ne.symm hr'), hr r hr']
    rw [hm', Finsupp.weight_apply, Finsupp.sum_single_index (by simp), Pi.one_apply,
      smul_eq_mul, mul_one] at hdeg
    rw [hm', hdeg]
  obtain ⟨c, heq⟩ : ∃ c, s = C c * X j ^ 2 := by
    refine ⟨coeff (Finsupp.single j 2) s, ?_⟩
    ext m
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hm : m ∈ s.support
    · rw [hsupp m hm, if_pos rfl, mul_one]
    · rw [notMem_support_iff.1 hm]
      split_ifs with h'
      · subst h'
        rw [notMem_support_iff.1 hm, zero_mul]
      · rw [mul_zero]
  have hc : c ≠ 0 := fun h0 => hs (by rw [heq, h0, C_0, zero_mul])
  exact ⟨C c⁻¹, by rw [heq, mul_comm, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]⟩

/-- If `K → K[x/xⱼ]/(s/xⱼ²)` is surjective, `n ≥ 2`, then `s` involves `xⱼ` alone. -/
theorem degreeOf_eq_zero_of_surjective {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {s : MvPolynomial (Fin (n + 1)) K} {j : Fin (n + 1)}
    (hX : X j ∈ homogeneousSubmodule (Fin (n + 1)) K 1)
    (hs : s ∈ homogeneousSubmodule (Fin (n + 1)) K (2 • 1))
    (hsurj : Function.Surjective ((Ideal.Quotient.mk (Ideal.span
      {Away.mk (homogeneousSubmodule (Fin (n + 1)) K) hX 2 s hs})).comp
        ((fromZeroRingHom _ _).comp (algebraMap K _))))
    {r : Fin (n + 1)} (hrj : r ≠ j) : degreeOf r s = 0 := by
  obtain ⟨l, hlj, hlr⟩ := Fin.exists_ne_and_ne_of_two_lt j r (by omega)
  obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk _ (Away.mk _ hX 1 (X l)
    ((mem_homogeneousSubmodule _ _).2 (by simpa only [one_smul] using isHomogeneous_X _ l))))
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hc)
  have hv := congrArg HomogeneousLocalization.val hg
  rw [val_mul, val_sub, Away.val_mk, Away.val_mk] at hv
  have e3 : ∀ a : homogeneousSubmodule (Fin (n + 1)) K 0,
      (fromZeroRingHom _ (Submonoid.powers (X j)) a).val =
        Localization.mk (a : MvPolynomial (Fin (n + 1)) K) 1 :=
    fun _ => rfl
  have e4 : ((algebraMap K (homogeneousSubmodule (Fin (n + 1)) K 0) c :
      MvPolynomial (Fin (n + 1)) K)) = C c := rfl
  rw [RingHom.comp_apply, e3, e4, Localization.mk_one_eq_algebraMap] at hv
  set φ := algebraMap (MvPolynomial (Fin (n + 1)) K)
    (Localization.Away (X j : MvPolynomial (Fin (n + 1)) K))
  have e1 : Localization.mk s (⟨X j ^ 2, 2, rfl⟩ :
      Submonoid.powers (X j : MvPolynomial (Fin (n + 1)) K)) * φ (X j ^ 2) = φ s := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_spec]
  have e2 : Localization.mk (X l) (⟨X j ^ 1, 1, rfl⟩ :
      Submonoid.powers (X j : MvPolynomial (Fin (n + 1)) K)) * φ (X j ^ 1) = φ (X l) := by
    rw [Localization.mk_eq_mk', IsLocalization.mk'_spec]
  have hmem : φ (X j * (X l - C c * X j)) ∈ (Ideal.span {s}).map φ := by
    have key : φ (X j * (X l - C c * X j)) = -g.val * φ s := by
      simp only [map_mul, map_sub, map_pow] at e1 e2 ⊢
      linear_combination (-φ (X j)) * e2 + (-g.val) * e1 + φ (X j) ^ 2 * hv
    rw [key, Ideal.map_span, Set.image_singleton]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (X j : MvPolynomial (Fin (n + 1)) K)) _ _ _).1 hmem
  refine degreeOf_eq_zero_of_dvd_X_pow_mul hlj hrj hlr.symm (a := a + 1) (c := c) ?_
  rw [Ideal.mem_span_singleton] at ha
  rwa [pow_succ, mul_assoc]

namespace Scheme.Hom

/-- `Z(0) = ℙⁿ_R`: the identity of `ℙⁿ_R` is the zero locus of the zero form, in every degree. -/
theorem isZeroLocus_id_zero {R : Type u} [CommRing R] {n d : ℕ} :
    (𝟙 ℙ[n; R]).IsZeroLocus d 0 :=
  ⟨isHomogeneous_zero .., fun _ => exists_spec_quotient_of_eq_zero (by
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_zero]) _⟩

/-- Over a domain `R`, all of `ℙⁿ_R` is the zero locus of no nonzero form. -/
theorem not_isZeroLocus_id {R : Type u} [CommRing R] [IsDomain R] {n d : ℕ}
    {s : MvPolynomial (Fin (n + 1)) R} (hs : s ≠ 0) : ¬ (𝟙 ℙ[n; R]).IsZeroLocus d s := by
  rintro ⟨_, H⟩
  obtain ⟨e, he⟩ := H 0
  exact hs (away_mk_eq_zero _ _ (eq_zero_of_spec_quotient_eq e _ he))

variable {k : Type u} [Field k] {Y : Scheme.{u}}

/-- `ℙⁿ_k` itself is not a quadric. -/
theorem not_isQuadric_id {n : ℕ} : ¬ (𝟙 ℙ[n; k]).IsQuadric :=
  fun ⟨_, _, hs, h⟩ => not_isZeroLocus_id hs h

/-- No scheme over the projective line is a quadric there: quadrics live in `ℙⁿ`, `n ≥ 2`. -/
theorem not_isQuadric_projectiveLine (i : Y ⟶ ℙ[1; k]) : ¬ i.IsQuadric :=
  fun h => absurd h.1 (by norm_num)

/-- A quadric is nonempty: were it empty, `s/xⱼ²` would be a unit on every chart, so `s` would
divide a power of every variable, impossible for a nonzero form of degree 2. -/
theorem IsQuadric.nonempty {n : ℕ} {i : Y ⟶ ℙ[n; k]} (h : i.IsQuadric) :
    Nonempty Y := by
  obtain ⟨hn, s, hs, hhom, H⟩ := h
  by_contra hY
  rw [not_nonempty_iff] at hY
  refine not_forall_dvd_X_pow (by omega) hs two_pos hhom fun j => ?_
  obtain ⟨e, -⟩ := H j
  let g := e.inv ≫ pullback.fst _ _
  exact exists_dvd_pow_of_isUnit_away_mk _ _ (isUnit_of_isEmpty_spec_quotient
    ⟨fun p => hY.false (g.base p)⟩)

/-- The whole plane `ℙ²_k` is not a conic. -/
theorem not_isConic_id : ¬ (𝟙 ℙ[2; k]).IsConic :=
  fun ⟨_, hs, h⟩ => not_isZeroLocus_id hs h

/-- Conics are exactly the quadrics of the plane. -/
theorem isConic_iff_isQuadric (i : Y ⟶ ℙ[2; k]) : i.IsConic ↔ i.IsQuadric :=
  ⟨fun ⟨s, hs, h⟩ => ⟨le_rfl, s, hs, h⟩, fun ⟨_, s, hs, h⟩ => ⟨s, hs, h⟩⟩

/-- A diagonal conic is a conic: `a ≠ 0` makes `Σ aⱼ xⱼ²` nonzero. -/
theorem IsDiagonalConic.isConic {i : Y ⟶ ℙ[2; k]} (h : i.IsDiagonalConic) : i.IsConic := by
  obtain ⟨a, ha, hz⟩ := h
  refine ⟨_, fun h0 => ha (funext fun j => ?_), hz⟩
  have := coeff_diagonal a j
  rw [h0, MvPolynomial.coeff_zero] at this
  exact this.symm

/-- The whole plane `ℙ²_k` is not a diagonal conic. -/
theorem not_isDiagonalConic_id : ¬ (𝟙 ℙ[2; k]).IsDiagonalConic :=
  fun h => not_isConic_id h.isConic

/-- Around every point `b` of the base, a conic bundle has a local form `q` over an affine chart
`Spec R ≅ U ∋ b`, compatible with `π`, that does not vanish at `b`: some coefficient of `q` lies
outside the prime of `Spec R` at `b`. -/
theorem IsConicBundle.exists_coeff_notMem {B : Scheme.{u}} {π : Y ⟶ B}
    (h : π.IsConicBundle) (b : B) :
    ∃ (R : CommRingCat.{u}) (U : B.Opens) (e : Spec R ≅ U) (q : MvPolynomial (Fin 3) R)
      (i : (π ⁻¹ᵁ U).toScheme ⟶ ℙ[2; R]) (hb : b ∈ U), i.IsZeroLocus 2 q ∧
      i ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) ≫ e.hom = π ∣_ U ∧
      ∃ m, q.coeff m ∉ (show PrimeSpectrum R from e.inv.base ⟨b, hb⟩).asIdeal := by
  obtain ⟨R, U, e, q, i, hb, hq, hz, hπ⟩ := h b
  refine ⟨R, U, e, q, i, hb, hz, hπ, ?_⟩
  by_contra! H
  have h1 : Ideal.span (Set.range q.coeff) ≤
      (show PrimeSpectrum R from e.inv.base ⟨b, hb⟩).asIdeal :=
    Ideal.span_le.2 (by rintro _ ⟨m, rfl⟩; exact H m)
  rw [hq] at h1
  exact (show PrimeSpectrum R from e.inv.base ⟨b, hb⟩).isPrime.ne_top (eq_top_iff.2 h1)

/-- Over the empty base every morphism is a conic bundle (the local condition is vacuous). -/
theorem isConicBundle_of_isEmpty {B : Scheme.{u}} [IsEmpty B] (π : Y ⟶ B) : π.IsConicBundle :=
  fun b => isEmptyElim b

/-- A diagonal conic bundle is a conic bundle: `(c₀, c₁, c₂) = R` makes `Σ cⱼ yⱼ²` vanish
nowhere. -/
theorem IsDiagonalConicBundle.isConicBundle {B : Scheme.{u}} {π : Y ⟶ B}
    (h : π.IsDiagonalConicBundle) : π.IsConicBundle := fun b => by
  obtain ⟨s, i, hi, -⟩ := h
  obtain ⟨a, ha⟩ := s.covers b
  obtain ⟨hz, hπ⟩ := hi a
  refine ⟨_, _, (s.chart a).2.isoSpec.symm, _, i a, ha, ?_, hz, ?_⟩
  · rw [eq_top_iff, ← s.span_coeff a]
    exact Ideal.span_mono
      (by rintro _ ⟨j, rfl⟩; exact ⟨Finsupp.single j 2, coeff_diagonal _ j⟩)
  · have := congrArg (· ≫ (s.chart a).2.isoSpec.inv) hπ
    simpa only [ComplementaryLemmas.planeToSpec, Category.assoc, ← (s.chart a).2.isoSpec_hom,
      Iso.hom_inv_id, Category.comp_id, Iso.symm_hom] using this

/-- Over the empty base every morphism is a diagonal conic bundle. -/
theorem isDiagonalConicBundle_of_isEmpty {B : Scheme.{u}} [IsEmpty B] (π : Y ⟶ B) :
    π.IsDiagonalConicBundle :=
  ⟨⟨PEmpty, isEmptyElim, isEmptyElim, fun {a} => isEmptyElim a, fun {a} => isEmptyElim a,
    isEmptyElim, fun {a} => isEmptyElim a, isEmptyElim⟩, isEmptyElim, isEmptyElim,
    fun {a} => isEmptyElim a⟩

end Scheme.Hom

/-- Zero loci do not change under isomorphisms of the source. -/
theorem Scheme.Hom.IsZeroLocus.iso_comp {R : Type u} [CommRing R] {n d : ℕ}
    {s : MvPolynomial (Fin (n + 1)) R}
    {Y Y' : Scheme.{u}} {i : Y ⟶ ℙ[n; R]} (h : i.IsZeroLocus d s) (e : Y' ⟶ Y) [IsIso e] :
    (e ≫ i).IsZeroLocus d s := by
  obtain ⟨hs, H⟩ := h
  refine ⟨hs, fun j => ?_⟩
  obtain ⟨f, hf⟩ := H j
  exact ⟨asIso (pullback.map (e ≫ i) _ i _ e (𝟙 _) (𝟙 _) (by simp) (by simp)) ≪≫ f, by
    rw [Iso.trans_hom, Category.assoc, hf, asIso_hom, pullback.lift_snd, Category.comp_id]⟩

/-- A conic `Σ cⱼ yⱼ² = 0` in `ℙ²_B` over an affine base `B`, with coefficients that generate the
unit ideal, is a diagonal conic bundle: here `L₀ = L₁ = L₂ = 𝒪`. -/
theorem isDiagonalConicBundle_of_isAffine {B Y : Scheme.{u}} [IsAffine B] {c : Fin 3 → Γ(B, ⊤)}
    (hc : Ideal.span (Set.range c) = ⊤) {i : Y ⟶ ℙ[2; Γ(B, ⊤)]}
    (hi : i.IsZeroLocus 2 (∑ l, C (c l) * X l ^ 2)) :
    (i ≫ ComplementaryLemmas.planeToSpec _ ≫ B.isoSpec.inv).IsDiagonalConicBundle := by
  obtain ⟨π, hπ⟩ : ∃ π : Y ⟶ B, π = i ≫ ComplementaryLemmas.planeToSpec _ ≫ B.isoSpec.inv := ⟨_, rfl⟩
  have h : π ≫ B.toSpecΓ = i ≫ ComplementaryLemmas.planeToSpec _ := by
    have e : B.isoSpec.inv ≫ B.toSpecΓ = 𝟙 _ := B.isoSpec.inv_hom_id
    rw [hπ, Category.assoc, Category.assoc, e]
    exact congrArg (i ≫ ·) (Category.comp_id _)
  rw [← hπ]
  refine ⟨⟨PUnit, fun _ => ⟨⊤, isAffineOpen_top B⟩, fun b => ⟨⟨⟩, trivial⟩,
    fun h => (lt_irrefl _ h).elim, fun h => (lt_irrefl _ h).elim, fun _ => c,
    fun h => (lt_irrefl _ h).elim, fun _ => hc⟩,
    fun _ => (π ⁻¹ᵁ ⊤).ι ≫ i, fun _ => ⟨?_, ?_⟩, fun h => (lt_irrefl _ h).elim⟩
  · have : IsIso (π ⁻¹ᵁ ⊤).ι := (Scheme.topIso Y).isIso_hom
    exact hi.iso_comp (π ⁻¹ᵁ ⊤).ι
  · rw [Scheme.Opens.toSpecΓ_top, morphismRestrict_ι_assoc, Category.assoc, h]

/-- The hypersurface `Σ cⱼ yⱼ² = 0` of `ℙ²_B` is a diagonal conic bundle over the affine base `B`,
for every choice of coefficients `c₀, c₁, c₂` that generate the unit ideal. -/
theorem isDiagonalConicBundle_hypersurface {B : Scheme.{u}} [IsAffine B] {c : Fin 3 → Γ(B, ⊤)}
    (hc : Ideal.span (Set.range c) = ⊤) :
    (ComplementaryLemmas.Hypersurface.inclusion (ComplementaryLemmas.isHomogeneous_diagonal c) ≫
      ComplementaryLemmas.planeToSpec _ ≫ B.isoSpec.inv).IsDiagonalConicBundle :=
  isDiagonalConicBundle_of_isAffine hc (ComplementaryLemmas.Hypersurface.isZeroLocus_inclusion _)

/-- The conic `x₀² + x₁² + x₂² = 0` over `ℚ` is a diagonal conic. -/
theorem isDiagonalConic_sum_sq : (ComplementaryLemmas.Hypersurface.inclusion
    (ComplementaryLemmas.isHomogeneous_diagonal (1 : Fin 3 → ℚ))).IsDiagonalConic :=
  ⟨1, one_ne_zero, ComplementaryLemmas.Hypersurface.isZeroLocus_inclusion _⟩

/-- The equation of a diagonal conic bundle is determined up to squares: the coefficients of `sⱼ` on
two charts have a square as their product. -/
theorem _root_.ComplementaryLemmas.DiagonalForm.isSquare_mul {B : Scheme.{u}}
    (s : ComplementaryLemmas.DiagonalForm B) {a b : s.ι} (hab : a < b) (j : Fin 3) :
    IsSquare (ComplementaryLemmas.restrictOpen (inf_le_left (b := (s.chart b).1)) (s.coeff a j) *
      ComplementaryLemmas.restrictOpen inf_le_right (s.coeff b j)) :=
  ⟨(s.trans hab j : Γ(B, _)) * ComplementaryLemmas.restrictOpen inf_le_right (s.coeff b j), by
    rw [s.coeff_eq hab]; ring⟩

/-- `planeScaling φ c` sends the variable `yₗ` to `cₗ yₗ`. -/
theorem planeScaling_apply_X {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : Fin 3 → S) (l : Fin 3) : planeScaling φ c (X l) = C (c l) * X l := by
  show eval₂Hom _ _ _ = _
  rw [eval₂Hom_X']

/-- `planeScaling φ c` applies `φ` to the constants. -/
theorem planeScaling_apply_C {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : Fin 3 → S) (r : R) : planeScaling φ c (C r) = C (φ r) := by
  show eval₂Hom _ _ _ = _
  rw [eval₂Hom_C, RingHom.comp_apply]

/-- Over `ℤ → ℚ`, `y₂ ↦ 2 y₂` sends `y₀² + 3 y₂²` to `y₀² + 12 y₂²`. -/
theorem planeScaling_intCast_example :
    planeScaling (Int.castRingHom ℚ) ![1, 1, 2] (X 0 ^ 2 + C 3 * X 2 ^ 2) =
    X 0 ^ 2 + C 12 * X 2 ^ 2 := by
  rw [map_add, map_mul, map_pow, map_pow, planeScaling_apply_X, planeScaling_apply_X,
    planeScaling_apply_C]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, C_1,
    one_mul, eq_intCast, Int.cast_ofNat]
  rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul]; norm_num

/-- For unit scalars `cₗ`, `planeScaling φ c` satisfies the hypothesis of `Proj.map`, so the
gluing conditions `h₀`, `h₁` of `IsChateletSurface` hold. -/
theorem irrelevant_le_map_planeScaling {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {c : Fin 3 → S} (hc : ∀ l, IsUnit (c l)) :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 3) S) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 3) R)).map (planeScaling φ c) :=
  ComplementaryLemmas.irrelevant_le_map φ fun l => (hc l).unit

variable {k : Type u} [Field k] {Y : Scheme.{u}}

/-- The gluing of `IsChateletSurface` is compatible with its charts: over `D₊(wx)`, `y₂ ↦ (x/w)² y₂`
carries the `D₊(x)` form `y₀² − a y₁² − (F/x⁴) y₂²` to the `D₊(w)` form `y₀² − a y₁² − (F/w⁴) y₂²`
(since `(F/x⁴)(x/w)⁴ = F/w⁴`). With `(x/w)` or no rescaling the two forms would differ. -/
theorem planeScaling_chateletForm (a : k) (F : MvPolynomial (Fin 2) k) (hF : F.IsHomogeneous 4) :
    planeScaling (awayMap _ ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X k 0))
        (mul_comm (X 0) (X 1))) ![1, 1, Away.mk _ ((mem_homogeneousSubmodule 2 _).2
          ((isHomogeneous_X k 0).mul (isHomogeneous_X k 1))) 1 (X 1 ^ 2)
            ((mem_homogeneousSubmodule _ _).2
              (by simpa only [one_smul] using isHomogeneous_X_pow 1 2)) ^ 2]
      (X 0 ^ 2 - C (Away.mk _ ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X k 1)) 0 (C a)
          ((mem_homogeneousSubmodule _ _).2
            (by simpa only [zero_smul] using isHomogeneous_C (Fin 2) a))) * X 1 ^ 2 -
        C (Away.mk _ ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X k 1)) 4 F
          ((mem_homogeneousSubmodule _ _).2
            (by simpa only [smul_eq_mul, mul_one] using hF))) * X 2 ^ 2) =
    planeScaling (awayMap _ ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X k 1))
        (rfl : (X 0 * X 1 : MvPolynomial (Fin 2) k) = X 0 * X 1)) 1
      (X 0 ^ 2 - C (Away.mk _ ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X k 0)) 0 (C a)
          ((mem_homogeneousSubmodule _ _).2
            (by simpa only [zero_smul] using isHomogeneous_C (Fin 2) a))) * X 1 ^ 2 -
        C (Away.mk _ ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X k 0)) 4 F
          ((mem_homogeneousSubmodule _ _).2
            (by simpa only [smul_eq_mul, mul_one] using hF))) * X 2 ^ 2) := by
  rw [map_sub, map_sub, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
    map_pow, map_pow, map_pow, map_pow, planeScaling_apply_X, planeScaling_apply_X,
    planeScaling_apply_X, planeScaling_apply_X, planeScaling_apply_X, planeScaling_apply_X,
    planeScaling_apply_C, planeScaling_apply_C, planeScaling_apply_C, planeScaling_apply_C]
  rw [awayMap_mk, awayMap_mk, awayMap_mk, awayMap_mk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.one_apply, C_1, one_mul]
  rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← pow_mul]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl (congrArg (C · * X 1 ^ 2) ?_))
    (congrArg (C · * X 2 ^ 2) ?_)
  · ext
    simp only [Away.val_mk, pow_zero, mul_one]
  ext
  rw [val_mul, val_pow, Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_pow,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
  ring

/-- Iskovskikh's quartic dehomogenises to `F(1, x) = (3 − x²)(x² − 2)`. -/
theorem iskovskikhQuartic_dehomogenize :
    aeval ![1, 𝕩] iskovskikhQuartic = (3 - 𝕩 ^ 2) * (𝕩 ^ 2 - 2) := by
  have h3 : Polynomial.C (3 : ℚ) = 3 := Polynomial.C_ofNat 3
  have h2 : Polynomial.C (2 : ℚ) = 2 := Polynomial.C_ofNat 2
  simp only [iskovskikhQuartic, map_mul, map_sub, algHom_C, Polynomial.algebraMap_eq, h3, map_pow,
    aeval_X, Matrix.cons_val_zero, one_pow, mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    h2]

/-- Iskovskikh's data `a = −1`, `F = (3w² − x²)(x² − 2w²)` are Châtelet data over `ℚ`. -/
theorem isChateletDatum_iskovskikhQuartic : IsChateletDatum (-1 : ℚ) iskovskikhQuartic := by
  refine ⟨by rw [ringChar.eq_zero]; norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact ((isHomogeneous_C_mul_X_pow (3 : ℚ) (0 : Fin 2) 2).sub (isHomogeneous_X_pow 1 2)).mul
      ((isHomogeneous_X_pow 1 2).sub (isHomogeneous_C_mul_X_pow (2 : ℚ) (0 : Fin 2) 2))
  · rw [iskovskikhQuartic_dehomogenize]; exact separable_three_sub_sq_mul
  · rw [iskovskikhQuartic_dehomogenize]
    have : ((3 - 𝕩 ^ 2) * (𝕩 ^ 2 - 2)).natDegree = 4 := by compute_degree!
    omega

/-- `F = x⁴` (a fourfold root) is not Châtelet data: `F(1, x) = x⁴` is not separable. -/
theorem not_isChateletDatum_X_pow (a : k) :
    ¬ IsChateletDatum a (MvPolynomial.X 1 ^ 4 : MvPolynomial (Fin 2) k) := by
  rintro ⟨-, -, -, hs, -⟩
  have h : aeval ![1, (Polynomial.X : Polynomial k)] (X 1 ^ 4 : MvPolynomial (Fin 2) k) =
      Polynomial.X ^ 4 := by
    simp only [map_pow, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [h] at hs
  exact Polynomial.not_isUnit_X (hs.squarefree Polynomial.X ⟨Polynomial.X ^ 2, by ring⟩)

/-- No surface is the Châtelet surface of `F = x⁴`. -/
theorem Scheme.Hom.not_isChateletSurface_X_pow (a : k) (π : Y ⟶ ℙ[1; k]) :
    ¬ π.IsChateletSurface a (MvPolynomial.X 1 ^ 4) :=
  fun ⟨h, _⟩ => not_isChateletDatum_X_pow a h

/-- `x₁/x₀ = x₁²/(x₀x₁)` is a unit on `D₊(x₀x₁)`. -/
theorem isUnit_away_mk {h2 : X 0 * X 1 ∈ homogeneousSubmodule (Fin 2) k 2}
    {h : X 1 ^ 2 ∈ homogeneousSubmodule (Fin 2) k (1 • 2)} :
    IsUnit (Away.mk (homogeneousSubmodule (Fin 2) k) h2 1 (X 1 ^ 2) h) := by
  refine IsUnit.of_mul_eq_one (Away.mk _ h2 1 (X 0 ^ 2) ((mem_homogeneousSubmodule _ _).2
    (by simpa only [one_smul] using isHomogeneous_X_pow 0 2))) ?_
  ext
  rw [HomogeneousLocalization.val_mul, Away.val_mk, Away.val_mk, HomogeneousLocalization.val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one, mul_one]
  ring

/-- A relation between the values of two ring maps persists under change of sign. -/
theorem map_neg_eq_mul {A B T : Type u} [CommRing A] [CommRing B] [CommRing T] (f : A →+* T)
    (f' : B →+* T) {x : A} {y : B} {t : T} (h : f x = t * f' y) : f (-x) = t * f' (-y) := by
  rw [map_neg, map_neg, h, mul_neg]

/-- The constants `a` of the two charts agree on `D₊(x₀x₁)`. -/
theorem awayMap_const {a : k} (h₀ : X 0 ∈ homogeneousSubmodule (Fin 2) k 1)
    (h₁ : X 1 ∈ homogeneousSubmodule (Fin 2) k 1)
    (ha : C a ∈ homogeneousSubmodule (Fin 2) k (0 • 1)) :
    awayMap _ h₁ (rfl : (X 0 * X 1 : MvPolynomial (Fin 2) k) = X 0 * X 1)
        (Away.mk _ h₀ 0 (C a) ha) =
      awayMap _ h₀ (mul_comm (X 0) (X 1) : (X 0 * X 1 : MvPolynomial (Fin 2) k) = X 1 * X 0)
        (Away.mk _ h₁ 0 (C a) ha) := by
  rw [awayMap_mk, awayMap_mk]
  ext
  simp only [Away.val_mk, pow_zero, mul_one]

/-- `F/x₀⁴ = (x₁/x₀)⁴ (F/x₁⁴)` on `D₊(x₀x₁)`. -/
theorem awayMap_quartic {F : MvPolynomial (Fin 2) k} (h₀ : X 0 ∈ homogeneousSubmodule (Fin 2) k 1)
    (h₁ : X 1 ∈ homogeneousSubmodule (Fin 2) k 1) (hF : F ∈ homogeneousSubmodule (Fin 2) k (4 • 1))
    (h2 : X 0 * X 1 ∈ homogeneousSubmodule (Fin 2) k 2)
    (h : X 1 ^ 2 ∈ homogeneousSubmodule (Fin 2) k (1 • 2)) :
    awayMap _ h₁ (rfl : (X 0 * X 1 : MvPolynomial (Fin 2) k) = X 0 * X 1) (Away.mk _ h₀ 4 F hF) =
      ((Away.mk _ h2 1 (X 1 ^ 2) h) ^ 2) ^ 2 *
        awayMap _ h₀ (mul_comm (X 0) (X 1) : (X 0 * X 1 : MvPolynomial (Fin 2) k) = X 1 * X 0)
          (Away.mk _ h₁ 4 F hF) := by
  rw [awayMap_mk, awayMap_mk]
  ext
  rw [val_mul, val_pow, val_pow, Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_pow,
    Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
  ring

/-- A morphism to the plane over `D₊(ff')` that restricts a morphism over `D₊(f)` lies over
the base. -/
theorem glue_planeToSpec {f f' : MvPolynomial (Fin 2) k}
    {d d' : ℕ} (hd : 0 < d) (hf : f ∈ homogeneousSubmodule (Fin 2) k d)
    (hf' : f' ∈ homogeneousSubmodule (Fin 2) k d')
    {π : Y ⟶ ℙ[1; k]}
    {i : (π ⁻¹ᵁ Proj.basicOpen _ f).toScheme ⟶ ℙ[2; Away (homogeneousSubmodule (Fin 2) k) f]}
    (hi : i ≫ ComplementaryLemmas.planeToSpec _ = π ∣_ Proj.basicOpen _ f ≫ Proj.basicOpenToSpec _ f)
    {g : (π ⁻¹ᵁ Proj.basicOpen _ (f * f')).toScheme ⟶
      ℙ[2; Away (homogeneousSubmodule (Fin 2) k) (f * f')]}
    (hg : g ≫ ComplementaryLemmas.planeChange (awayMap _ hf' rfl) 1 =
      Y.homOfLE (π.preimage_mono (Proj.basicOpen_mono _ _ _ ⟨f', rfl⟩)) ≫ i) :
    g ≫ ComplementaryLemmas.planeToSpec _ =
      π ∣_ Proj.basicOpen _ (f * f') ≫ Proj.basicOpenToSpec _ (f * f') := by
  let m := Spec.map (CommRingCat.ofHom (awayMap (homogeneousSubmodule (Fin 2) k) hf'
    (rfl : f * f' = f * f')))
  have hm : Mono m := mono_of_mono_fac (Proj.SpecMap_awayMap_awayι _ hf hd hf' rfl)
  refine (cancel_mono m).1 ?_
  calc (g ≫ ComplementaryLemmas.planeToSpec _) ≫ m
      = g ≫ ComplementaryLemmas.planeToSpec _ ≫ m := Category.assoc _ _ _
    _ = g ≫ ComplementaryLemmas.planeChange (awayMap _ hf' rfl) 1 ≫ ComplementaryLemmas.planeToSpec _ :=
        congrArg (g ≫ ·) (ComplementaryLemmas.planeChange_planeToSpec _ _).symm
    _ = (g ≫ ComplementaryLemmas.planeChange (awayMap _ hf' rfl) 1) ≫ ComplementaryLemmas.planeToSpec _ :=
        (Category.assoc _ _ _).symm
    _ = (Y.homOfLE _ ≫ i) ≫ ComplementaryLemmas.planeToSpec _ := congrArg (· ≫ _) hg
    _ = Y.homOfLE _ ≫ i ≫ ComplementaryLemmas.planeToSpec _ := Category.assoc _ _ _
    _ = Y.homOfLE _ ≫ π ∣_ Proj.basicOpen _ f ≫ Proj.basicOpenToSpec _ f :=
        congrArg (Y.homOfLE _ ≫ ·) hi
    _ = π ∣_ Proj.basicOpen _ (f * f') ≫ Scheme.homOfLE _ (Proj.basicOpen_mono _ _ _ ⟨f', rfl⟩) ≫
          Proj.basicOpenToSpec _ f := (morphismRestrict_homOfLE_assoc _ _ _ _ _).symm
    _ = π ∣_ Proj.basicOpen _ (f * f') ≫ Proj.basicOpenToSpec _ (f * f') ≫ m :=
        congrArg (π ∣_ _ ≫ ·) (Proj.basicOpenToSpec_SpecMap_awayMap _ hf' rfl).symm
    _ = (π ∣_ Proj.basicOpen _ (f * f') ≫ Proj.basicOpenToSpec _ (f * f')) ≫ m :=
        (Category.assoc _ _ _).symm

/-- A Châtelet surface is a diagonal conic bundle over `ℙ¹_k`, for the line bundles `𝒪`, `𝒪`, `𝒪(2)`
and the sections `1`, `−a`, `−F`: over `D₊(xⱼ)` the coefficients are `(1, −a, −F/xⱼ⁴)`, and on the
overlap `y₂` changes by `(x₁/x₀)²`. -/
theorem Scheme.Hom.IsChateletSurface.isDiagonalConicBundle {a : k} {F : MvPolynomial (Fin 2) k}
    {π : Y ⟶ ℙ[1; k]} (h : π.IsChateletSurface a F) : π.IsDiagonalConicBundle := by
  obtain ⟨hF, i, hi, g, h₀, h₁, hg₀, hg₁⟩ := h
  have hX (j : Fin 2) : X j ∈ homogeneousSubmodule (Fin 2) k 1 :=
    (mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X k j)
  have h2 : X 0 * X 1 ∈ homogeneousSubmodule (Fin 2) k 2 :=
    (mem_homogeneousSubmodule 2 _).2 ((isHomogeneous_X k 0).mul (isHomogeneous_X k 1))
  have h11 : X 1 ^ 2 ∈ homogeneousSubmodule (Fin 2) k (1 • 2) := (mem_homogeneousSubmodule _ _).2
    (by simpa only [one_smul] using isHomogeneous_X_pow 1 2)
  have ha : C a ∈ homogeneousSubmodule (Fin 2) k (0 • 1) := (mem_homogeneousSubmodule _ _).2
    (by simpa only [zero_smul] using isHomogeneous_C (Fin 2) a)
  have hF4 : F ∈ homogeneousSubmodule (Fin 2) k (4 • 1) := (mem_homogeneousSubmodule _ _).2
    (by simpa only [smul_eq_mul, mul_one] using hF.2.2.1)
  let c (j : Fin 2) : Fin 3 → Away (homogeneousSubmodule (Fin 2) k) (X j) :=
    ![1, -Away.mk _ (hX j) 0 (C a) ha, -Away.mk _ (hX j) 4 F hF4]
  let v : Fin 3 → (Away (homogeneousSubmodule (Fin 2) k) (X 0 * X 1))ˣ :=
    ![1, 1, ((isUnit_away_mk (h2 := h2) (h := h11)).pow 2).unit]
  have hu (l : Fin 3) : awayMap _ (hX 1) (rfl : (X 0 * X 1 : MvPolynomial (Fin 2) k) = X 0 * X 1)
      (c 0 l) = (v l : Away (homogeneousSubmodule (Fin 2) k) (X 0 * X 1)) ^ 2 *
        awayMap _ (hX 0) (mul_comm (X 0) (X 1) : (X 0 * X 1 : MvPolynomial (Fin 2) k) = X 1 * X 0)
          (c 1 l) := by
    fin_cases l
    · exact (map_one _).trans (((congrArg _ (map_one _)).trans (mul_one _)).trans (one_pow 2)).symm
    · exact map_neg_eq_mul _ _ ((awayMap_const (hX 0) (hX 1) ha).trans
        ((congrArg (· * _) (one_pow 2)).trans (one_mul _)).symm)
    · exact map_neg_eq_mul _ _ (awayMap_quartic (hX 0) (hX 1) hF4 h2 h11)
  have hi' (j : Fin 2) : i j ≫ ComplementaryLemmas.planeToSpec _ =
      π ∣_ Proj.basicOpen _ (X j) ≫ Proj.basicOpenToSpec _ (X j) :=
    (hi j).2.trans (congrArg (π ∣_ _ ≫ ·) (Proj.basicOpenIsoSpec_hom _ _ _ _))
  have e₀ : g ≫ ComplementaryLemmas.planeChange (awayMap _ (hX 1) rfl) 1 = _ :=
    (congrArg (g ≫ ·) (ComplementaryLemmas.projMap_congr rfl _ h₀)).trans hg₀
  refine ComplementaryLemmas.isDiagonalConicBundle_of_two
    (fun j => ⟨Proj.basicOpen _ (X j), Proj.isAffineOpen_basicOpen _ _ (hX j) one_pos⟩)
    (fun b => TopologicalSpace.Opens.mem_iSup.1 ?_)
    (Proj.basicOpen_mul _ _ _) ((Proj.basicOpen_mul _ _ _).trans_le inf_le_left)
    ((Proj.basicOpen_mul _ _ _).trans_le inf_le_right)
    (fun j => Proj.basicOpenIsoAway _ (X j) (hX j) one_pos)
    (Proj.basicOpenIsoAway _ (X 0 * X 1) h2 two_pos)
    (CommRingCat.ofHom (awayMap _ (hX 1) rfl)) (CommRingCat.ofHom (awayMap _ (hX 0) (mul_comm _ _)))
    (Proj.awayMap_awayToSection _ _ _) (Proj.awayMap_awayToSection _ _ _)
    c (fun j => Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) isUnit_one) v ?_ i ?_ ?_ g
    ?_ ?_ ?_
  · rw [Proj.iSup_basicOpen_eq_top _ _ irrelevant_le_span_X]; trivial
  · exact hu
  · intro j
    rw [sum_C_mul_X_sq_three]
    exact (hi j).1
  · exact hi'
  · exact glue_planeToSpec one_pos (hX 0) (hX 1) (hi' 0) e₀
  · exact e₀
  · exact (congrArg (g ≫ ·) (ComplementaryLemmas.projMap_congr (by
      congr 1
      funext l
      fin_cases l <;> rfl) _ h₁)).trans hg₁

/-- Iskovskikh's surface is a diagonal conic bundle over `ℙ¹_ℚ`. -/
theorem Scheme.Hom.IsIskovskikhSurface.isDiagonalConicBundle {Y : Scheme.{0}} {π : Y ⟶ ℙ[1; ℚ]}
    (h : π.IsIskovskikhSurface) : π.IsDiagonalConicBundle :=
  Scheme.Hom.IsChateletSurface.isDiagonalConicBundle h

/-- Over `D₊(w)` Iskovskikh's surface is the conic `y₀² + y₁² = (3 − t²)(t² − 2) y₂²` in `ℙ²` over
`ℚ[t]`, `t = x/w`: the sign `−a = 1` and `F/w⁴ = (3 − t²)(t² − 2)`. -/
theorem Scheme.Hom.IsIskovskikhSurface.exists_chart_sum_two_squares {Y : Scheme.{0}}
    {π : Y ⟶ ℙ[1; ℚ]} (h : π.IsIskovskikhSurface) :
    ∃ i : (π ⁻¹ᵁ Proj.basicOpen _ (X 0)).toScheme ⟶
        ℙ[2; Away (homogeneousSubmodule (Fin 2) ℚ) (X 0)],
      i.IsZeroLocus 2 (X 0 ^ 2 + X 1 ^ 2 - C ((3 - Away.mk _ ((mem_homogeneousSubmodule 1 _).2
          (isHomogeneous_X ℚ 0)) 1 (X 1) ((mem_homogeneousSubmodule _ _).2
            (by simpa only [one_smul] using isHomogeneous_X ℚ 1)) ^ 2) *
          (Away.mk _ ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X ℚ 0)) 1 (X 1)
            ((mem_homogeneousSubmodule _ _).2
              (by simpa only [one_smul] using isHomogeneous_X ℚ 1)) ^ 2 - 2)) * X 2 ^ 2) ∧
      i ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom
          (algebraMap (Away (homogeneousSubmodule (Fin 2) ℚ) (X 0)) _)) =
        π ∣_ _ ≫ (Proj.basicOpenIsoSpec _ (X 0)
          ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X ℚ 0)) one_pos).hom := by
  obtain ⟨_, i, hi, -⟩ := h
  obtain ⟨hz, hc⟩ := hi 0
  have h1 : ∀ {d : ℕ} (hf : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ homogeneousSubmodule (Fin 2) ℚ d) hm,
      Away.mk _ hf 0 (C (-1)) hm = -1 := by
    intro d hf hm
    ext
    rw [Away.val_mk, val_neg, val_one, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
    simp only [pow_zero, map_one, mul_one, map_neg]
  have h2 : ∀ {d : ℕ} (hf : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ homogeneousSubmodule (Fin 2) ℚ d)
      hm hm', Away.mk _ hf 4 iskovskikhQuartic hm =
        (3 - Away.mk _ hf 1 (X 1) hm' ^ 2) * (Away.mk _ hf 1 (X 1) hm' ^ 2 - 2) := by
    intro d hf hm hm'
    ext
    have h3 : (3 : Away (homogeneousSubmodule (Fin 2) ℚ) (X 0)).val = 3 := val_natCast 3
    have h2' : (2 : Away (homogeneousSubmodule (Fin 2) ℚ) (X 0)).val = 2 := val_natCast 2
    have hu := IsLocalization.mk'_spec (Localization.Away (X 0 : MvPolynomial (Fin 2) ℚ)) (X 1)
      (⟨X 0 ^ 1, 1, rfl⟩ : Submonoid.powers (X 0 : MvPolynomial (Fin 2) ℚ))
    rw [val_mul, val_sub, val_sub, val_pow, h3, h2', Away.val_mk, Away.val_mk,
      Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
    have hC3 : (C 3 : MvPolynomial (Fin 2) ℚ) = 3 := map_ofNat C 3
    have hC2 : (C 2 : MvPolynomial (Fin 2) ℚ) = 2 := map_ofNat C 2
    simp only [iskovskikhQuartic, hC3, hC2, map_mul, map_sub, map_pow, map_ofNat, ← hu, pow_one]
    ring
  rw [h1, h2 _ _ ((mem_homogeneousSubmodule _ _).2
    (by simpa only [one_smul] using isHomogeneous_X ℚ 1)), C_neg, C_1, neg_one_mul,
    sub_neg_eq_add] at hz
  exact ⟨i 0, hz, hc⟩

/-- There is no quadric bundle over the empty base: the base is integral, hence nonempty. -/
theorem Scheme.Hom.not_isQuadricBundle_of_isEmpty {B : Scheme.{u}} [IsEmpty B]
    (f : B ⟶ Spec (.of k)) (π : Y ⟶ B) : ¬ π.IsQuadricBundle f := by
  rintro ⟨-, -, -, -, -, -, hB, -⟩
  exact isEmptyElim (genericPoint B)

/-- A quadric bundle has nonempty total space: its generic fibre is a quadric, hence nonempty. -/
theorem Scheme.Hom.IsQuadricBundle.nonempty {B : Scheme.{u}} {f : B ⟶ Spec (.of k)}
    {π : Y ⟶ B} (h : π.IsQuadricBundle f) : Nonempty Y := by
  obtain ⟨-, -, -, -, -, -, _, n, i, hq, -⟩ := h
  obtain ⟨p⟩ := hq.nonempty
  exact ⟨(π.fiberι (genericPoint B)).base p⟩

/-- A quadric is not a rational point: were `Y ⟶ Spec K` an isomorphism, then on a chart `D₊(xⱼ)`
meeting `Y` the map `K → K[x/xⱼ]/(s/xⱼ²)` would be an isomorphism, so every `xₗ/xⱼ` would be a
constant modulo `s/xⱼ²`; then `s` involves `xⱼ` alone and divides `xⱼ²`. On the other charts `s`
divides a power of `xⱼ`, which no nonzero quadratic form in `n + 1 ≥ 3` variables does for every
`j`. -/
theorem Scheme.Hom.IsQuadric.not_isIso {n : ℕ} {i : Y ⟶ ℙ[n; k]} (h : i.IsQuadric) :
    ¬ IsIso (i ≫ Proj.toSpecZero _ ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (homogeneousSubmodule (Fin (n + 1)) k 0)))) := by
  intro hF
  obtain ⟨p, hc⟩ : ∃ p : Y ⟶ Spec (.of k), i ≫ Proj.toSpecZero _ ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (homogeneousSubmodule (Fin (n + 1)) k 0))) = p :=
    ⟨_, rfl⟩
  rw [hc] at hF
  obtain ⟨hn, s, hs, hhom, H⟩ := h
  refine not_forall_dvd_X_pow (by omega) hs two_pos hhom fun j => ?_
  obtain ⟨e, he⟩ := H j
  by_cases hP : IsEmpty (pullback (C := Scheme.{u}) i (Proj.awayι
      (homogeneousSubmodule (Fin (n + 1)) _) (X j)
      ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X _ j)) one_pos))
  · exact exists_dvd_pow_of_isUnit_away_mk _ _ (isUnit_of_isEmpty_spec_quotient
      ⟨fun p => hP.false (e.inv.base p)⟩)
  rw [not_isEmpty_iff] at hP
  refine ⟨2, dvd_X_sq_of_degreeOf_eq_zero hs hhom j fun r hrj => ?_⟩
  have hsnd : e.inv ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) := by
    rw [← he, Iso.inv_hom_id_assoc]
  have hcomp := e.inv ≫= pullback.fst _ _ ≫= hc
  rw [pullback.condition_assoc, reassoc_of% hsnd, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp] at hcomp
  have hiso : IsIso (e.inv ≫ pullback.fst _ _ ≫ p) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨fun y => ?_⟩⟩
    obtain ⟨x⟩ := hP
    exact ⟨e.hom.base x, Subsingleton.elim _ _⟩
  rw [← hcomp] at hiso
  have hsurj := @surjective_of_isIso_spec_map _ _ _ hiso
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hsurj
  exact degreeOf_eq_zero_of_surjective hn _ _ hsurj hrj

/-- The identity of `Spec k` is not a quadric bundle: its generic fibre is a `κ(η)`-point, and a
point is no quadric `Z(s) ⊆ ℙⁿ`, `n ≥ 2`. -/
theorem Scheme.Hom.not_isQuadricBundle_id :
    ¬ Scheme.Hom.IsQuadricBundle (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k))) := by
  rintro ⟨-, -, -, -, -, -, _, n, i, h, -, hc⟩
  refine h.not_isIso ?_
  rw [hc]
  exact pullback_snd_iso_of_left_iso _ _

/-- The functions on a nonempty open set of `Spec k` are the constants. -/
theorem exists_isIso_of_mem {U : (Spec (.of k)).Opens} {x : Spec (.of k)} (hx : x ∈ U) :
    ∃ φ : CommRingCat.of k ⟶ Γ(Spec (.of k), U), IsIso φ := by
  obtain rfl : U = ⊤ := top_unique fun y _ => (Subsingleton.elim x y) ▸ hx
  exact ⟨(Scheme.ΓSpecIso (.of k)).inv, inferInstance⟩

/-- The identity of `Spec k` is not a diagonal conic bundle: its fibre is a rational point, and a
point is no conic. -/
theorem Scheme.Hom.not_isDiagonalConicBundle_id :
    ¬ Scheme.Hom.IsDiagonalConicBundle (𝟙 (Spec (.of k))) := by
  rintro ⟨s, i, hi, -⟩
  obtain ⟨a, ha⟩ := s.covers (Classical.arbitrary (Spec (.of k)))
  obtain ⟨φ, _⟩ := exists_isIso_of_mem ha
  have hφ : Function.Bijective φ.hom := ConcreteCategory.bijective_of_isIso φ
  obtain ⟨hz, hc⟩ := hi a
  choose c hcc using fun l => hφ.2 (s.coeff a l)
  have hz' : (i a).IsZeroLocus 2 (MvPolynomial.map φ.hom (∑ l, C (c l) * X l ^ 2)) := by
    rw [ComplementaryLemmas.map_diagonal]
    simpa only [hcc] using hz
  have hq : (i a ≫ ComplementaryLemmas.planeChange φ.hom 1).IsQuadric := by
    refine ⟨le_rfl, _, fun h0 => ?_, ComplementaryLemmas.IsZeroLocus.comp_planeChange hφ
      (ComplementaryLemmas.isHomogeneous_diagonal c) hz'⟩
    have h1 : Ideal.span (Set.range (s.coeff a)) = ⊥ := Ideal.span_eq_bot.2 (by
      rintro _ ⟨l, rfl⟩
      rw [← hcc, ← coeff_diagonal c l, h0, coeff_zero, map_zero])
    rw [s.span_coeff a] at h1
    have h2 : (1 : Γ(Spec (.of k), (s.chart a).1)) = 0 :=
      (Submodule.mem_bot _).1 (h1 ▸ Submodule.mem_top)
    exact one_ne_zero (hφ.1 (((map_one φ.hom).trans h2).trans (map_zero φ.hom).symm))
  refine hq.not_isIso ?_
  have e : (i a ≫ ComplementaryLemmas.planeChange φ.hom 1) ≫ ComplementaryLemmas.planeToSpec k =
      𝟙 (Spec (.of k)) ∣_ (s.chart a).1 ≫ (s.chart a).2.isoSpec.hom ≫ Spec.map φ := by
    rw [Category.assoc, ComplementaryLemmas.planeChange_planeToSpec, reassoc_of% hc]
    rfl
  exact e ▸ inferInstance

end AlgebraicGeometry

