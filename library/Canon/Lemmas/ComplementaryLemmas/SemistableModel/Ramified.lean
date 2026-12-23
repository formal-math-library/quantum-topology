import Canon.AlgebraicGeometry.Group.PDivisible.AbelianScheme
import Canon.Lemmas.ComplementaryLemmas.SemistableModel.Hypersurface
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Ramified extensions have no semistable reduction

If the generic fibre of a semistable scheme over a discrete valuation ring is unramified, then the
scheme is étale near its special fibre. So the square root of a uniformizer does not live on it.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits MvPolynomial TensorProduct

namespace ComplementaryLemmas

/-- Let `P → D` be formally smooth and `R → D` formally unramified. Two `R`-algebra homomorphisms
from `P` to a nilpotent thickening `B` of `D` which lift the structure map `P → D` are equal. -/
theorem algHom_ext_of_formallySmooth {R P D B : Type*} [CommRing R] [CommRing P] [CommRing D]
    [CommRing B] [Algebra R P] [Algebra R D] [Algebra R B] [Algebra P D] [IsScalarTower R P D]
    [Algebra.FormallySmooth P D] [Algebra.FormallyUnramified R D] (f : B →ₐ[R] D)
    (hf : Function.Surjective f) (hf' : IsNilpotent (RingHom.ker (f : B →+* D)))
    {g₁ g₂ : P →ₐ[R] B} (h₁ : ∀ x, f (g₁ x) = algebraMap P D x)
    (h₂ : ∀ x, f (g₂ x) = algebraMap P D x) : g₁ = g₂ := by
  have key (g : P →ₐ[R] B) (h : ∀ x, f (g x) = algebraMap P D x) :
      ∃ σ : D →ₐ[R] B, (∀ x, f (σ x) = x) ∧ ∀ x, σ (algebraMap P D x) = g x := by
    let _ := g.toRingHom.toAlgebra
    have : IsScalarTower R P B := .of_algebraMap_eq fun r ↦ (g.commutes r).symm
    let f' : B →ₐ[P] D := { f with commutes' := h }
    let σ : D →ₐ[P] B := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id P D) f' hf hf'
    exact ⟨σ.restrictScalars R,
      Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id P D) f' hf hf', σ.commutes⟩
  obtain ⟨σ₁, h1, h1'⟩ := key g₁ h₁
  obtain ⟨σ₂, h2, h2'⟩ := key g₂ h₂
  have : σ₁ = σ₂ := Algebra.FormallyUnramified.ext' (f : B →+* D) hf' σ₁ σ₂
    fun x ↦ (h1 x).trans (h2 x).symm
  ext x
  rw [← h1', ← h2', this]

/-- If a nonzero étale algebra over a local model `R[t₀, …, t_{n-1}]/(∏_{i ∈ s} t_i - π)` in which
`π` is invertible is unramified over `R`, then there is one variable at most and it occurs in the
equation. -/
theorem eq_univ_and_subsingleton_of_formallyUnramified {R D : Type*} [CommRing R] [CommRing D]
    [Nontrivial D] [Algebra R D] {π : R} (hπ : IsUnit (algebraMap R D π)) {n : ℕ}
    {s : Finset (Fin n)} [Algebra (SemistableModel π n s) D]
    [IsScalarTower R (SemistableModel π n s) D] [Algebra.FormallySmooth (SemistableModel π n s) D]
    [Algebra.FormallyUnramified R D] : s = Finset.univ ∧ Subsingleton (Fin n) := by
  let t (i : Fin n) : D := algebraMap (SemistableModel π n s) D (Ideal.Quotient.mk _ (X i))
  have ht : ∏ i ∈ s, t i = algebraMap R D π := by
    rw [IsScalarTower.algebraMap_apply R (SemistableModel π n s) D, ← map_prod, ← map_prod]
    exact congrArg _ (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _))
  have key (v : Fin n → DualNumber D) (h1 : ∀ i, (v i).fst = t i)
      (h2 : ∏ i ∈ s, v i = algebraMap R _ π) (i : Fin n) : (v i).snd = 0 := by
    let g : SemistableModel π n s →ₐ[R] DualNumber D := Ideal.Quotient.liftₐ _ (aeval v)
      fun a ha ↦ by
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
        rw [map_mul, map_sub, map_prod, aeval_C, ← h2]
        simp
    have hg (i : Fin n) : g (Ideal.Quotient.mk _ (X i)) = v i := aeval_X v i
    have hg' : (TrivSqZeroExt.fstHom R D D).comp g =
        IsScalarTower.toAlgHom R (SemistableModel π n s) D :=
      Ideal.Quotient.algHom_ext _ (algHom_ext fun i ↦ (congrArg _ (hg i)).trans (h1 i))
    have := algHom_ext_of_formallySmooth (TrivSqZeroExt.fstHom R D D)
      TrivSqZeroExt.fst_surjective ⟨2, TrivSqZeroExt.kerIdeal_sq D D⟩ (g₁ := g)
      (g₂ := (TrivSqZeroExt.inlAlgHom R D D).comp
        (IsScalarTower.toAlgHom R (SemistableModel π n s) D)) (AlgHom.congr_fun hg') fun _ ↦ rfl
    rw [← hg, this]
    rfl
  have hs : s = Finset.univ := by
    refine Finset.eq_univ_iff_forall.2 fun k ↦ by_contra fun hk ↦ ?_
    have := key (fun i ↦ TrivSqZeroExt.inl (t i) + if i = k then DualNumber.eps else 0)
      (fun i ↦ by split_ifs <;> simp) ?_ k
    · simp at this
    · have h (i : Fin n) (hi : i ∈ s) : i ≠ k := fun h ↦ hk (h ▸ hi)
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [if_neg (h i hi), add_zero]]
      exact (map_prod (TrivSqZeroExt.inlHom D D) t s).symm.trans (congrArg _ ht)
  subst hs
  refine ⟨rfl, ⟨fun i j ↦ by_contra fun hij ↦ ?_⟩⟩
  let w (k : Fin n) : DualNumber D :=
    if k = i then 1 + DualNumber.eps else if k = j then 1 - DualNumber.eps else 1
  have hw : ∏ k, w k = 1 := by
    rw [Finset.prod_eq_mul i j hij (fun k _ hk ↦ by simp [w, hk.1, hk.2]) (by simp) (by simp)]
    simp only [w, if_true, if_neg (Ne.symm hij)]
    linear_combination -(DualNumber.eps_mul_eps (R := D))
  have := key (fun k ↦ TrivSqZeroExt.inl (t k) * w k)
    (fun k ↦ by simp only [w]; split_ifs <;> simp) ?_ i
  · rw [← ht, Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [w] using this)] at hπ
    exact not_isUnit_zero hπ
  · rw [Finset.prod_mul_distrib, hw, mul_one]
    exact (map_prod (TrivSqZeroExt.inlHom D D) t _).symm.trans (congrArg _ ht)

/-- In a flat unramified algebra over a discrete valuation ring with uniformizer `π`, no odd power
of `π` is a square, unless `π` is invertible. -/
theorem isUnit_of_sq_eq_pow {R C : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing C] [Algebra R C] [Algebra.EssFiniteType R C] [Algebra.FormallyUnramified R C]
    [Module.Flat R C] {π : R} (hπ : Irreducible π) (m : ℕ) {c : C}
    (hc : c ^ 2 = algebraMap R C π ^ (2 * m + 1)) : IsUnit (algebraMap R C π) := by
  have hreg : Function.Injective (algebraMap R C π * ·) := by
    simp_rw [← Algebra.smul_def]
    exact Module.Flat.isSMulRegular_of_isRegular (.of_ne_zero hπ.ne_zero)
  have hdvd (m : ℕ) (c : C) (hc : c ^ 2 = algebraMap R C π ^ (2 * m + 1)) :
      algebraMap R C π ∣ c := by
    have := Algebra.FormallyUnramified.isRadical_map_isMaximal (A := R) C
      (IsLocalRing.maximalIdeal R)
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at this
    rw [← Ideal.mem_span_singleton]
    refine this ⟨2, ?_⟩
    rw [hc, Ideal.mem_span_singleton]
    exact dvd_pow_self _ (by lia)
  induction m generalizing c with
  | zero =>
    obtain ⟨c, rfl⟩ := hdvd 0 c hc
    refine .of_mul_eq_one (c ^ 2) (hreg ?_)
    linear_combination hc
  | succ m ih =>
    obtain ⟨c, rfl⟩ := hdvd _ c hc
    refine ih (c := c) (hreg (hreg ?_))
    linear_combination hc

/-- A flat algebra over a ring `R` injects into its localization at the regular elements of `R`. -/
theorem algebraMap_injective_of_flat (R : Type*) {C D : Type*} [CommRing R] [CommRing C]
    [Algebra R C] [Module.Flat R C] [CommRing D] [Algebra C D]
    [IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors R)) D] :
    Function.Injective (algebraMap C D) := by
  intro x y h
  obtain ⟨⟨_, r, hr, rfl⟩, h⟩ := (IsLocalization.eq_iff_exists
    (Algebra.algebraMapSubmonoid C (nonZeroDivisors R)) D).1 h
  simp only [← Algebra.smul_def] at h
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors hr h

/-- If a root of the uniformizer `π` exists in a flat unramified algebra over a discrete valuation
ring with `π` inverted, then `π` is invertible in the algebra itself. -/
theorem isUnit_of_sq_eq {R C D : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing C] [Algebra R C] [Algebra.EssFiniteType R C] [Algebra.FormallyUnramified R C]
    [Module.Flat R C] [CommRing D] [Algebra C D]
    [IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors R)) D] {π : R}
    (hπ : Irreducible π) {b : D} (hb : b ^ 2 = algebraMap C D (algebraMap R C π)) :
    IsUnit (algebraMap R C π) := by
  obtain ⟨⟨c, _, r, hr, rfl⟩, hc⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid C (nonZeroDivisors R)) b
  replace hc : b * algebraMap C D (algebraMap R C r) = algebraMap C D c := hc
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hr) hπ
  have h : c ^ 2 = algebraMap R C π * algebraMap R C (u * π ^ m) ^ 2 := by
    apply algebraMap_injective_of_flat R (D := D)
    rw [map_pow, ← hc, mul_pow, hb, map_mul (algebraMap C D), map_pow (algebraMap C D)]
  refine isUnit_of_sq_eq_pow hπ m (c := algebraMap R C ↑u⁻¹ * c) ?_
  have hu : algebraMap R C ↑u⁻¹ * algebraMap R C u = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [mul_pow, h, map_mul, map_pow]
  linear_combination (algebraMap R C π ^ (2 * m + 1)) *
    (algebraMap R C ↑u⁻¹ * algebraMap R C u + 1) * hu

/-- Let `C` be étale over a local model `P = R[t₀, …, t_{n-1}]/(∏_{i ∈ s} t_i - ϖ)` of semistable
schemes over a discrete valuation ring, and let the generic fibre of `C` be unramified. If it
contains a root of a uniformizer `π`, then the special fibre of `C` is empty. -/
theorem isUnit_of_etale_semistableModel {R C D : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing C] [Algebra R C] [CommRing D] [Algebra C D] [Algebra R D]
    [IsScalarTower R C D] [IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors R)) D]
    [Algebra.FormallyUnramified R D] {ϖ : R} (hϖ : Irreducible ϖ) {n : ℕ} {s : Finset (Fin n)}
    [Algebra (SemistableModel ϖ n s) C] [IsScalarTower R (SemistableModel ϖ n s) C]
    [Algebra.Etale (SemistableModel ϖ n s) C] {π : R} (hπ : Irreducible π) {b : D}
    (hb : b ^ 2 = algebraMap R D π) : IsUnit (algebraMap R C π) := by
  have : Module.Flat R (SemistableModel ϖ n s) := by
    refine flat_quotient_mvPolynomial _ ?_
    rw [map_residue_prod_sub ((IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit)]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ X_ne_zero i
  have : Module.Flat R C := .trans R (SemistableModel ϖ n s) C
  nontriviality C
  have : Nontrivial D := (algebraMap_injective_of_flat R (C := C) (D := D)).nontrivial
  let _ : Algebra (SemistableModel ϖ n s) D :=
    ((algebraMap C D).comp (algebraMap (SemistableModel ϖ n s) C)).toAlgebra
  have : IsScalarTower (SemistableModel ϖ n s) C D := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R (SemistableModel ϖ n s) D := by
    refine .of_algebraMap_eq (R := R) (S := SemistableModel ϖ n s) fun r ↦ ?_
    rw [IsScalarTower.algebraMap_apply R C D,
      IsScalarTower.algebraMap_apply R (SemistableModel ϖ n s) C]
    rfl
  have : Algebra.FormallySmooth C D :=
    .of_isLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors R))
  have : Algebra.FormallySmooth (SemistableModel ϖ n s) D := .comp _ C D
  have h1 : IsUnit (algebraMap R D ϖ) := by
    rw [IsScalarTower.algebraMap_apply R C D]
    exact IsLocalization.map_units D (M := Algebra.algebraMapSubmonoid C (nonZeroDivisors R))
      ⟨_, ϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero, rfl⟩
  obtain ⟨rfl, h⟩ := eq_univ_and_subsingleton_of_formallyUnramified h1 (s := s)
  have h2 : Function.Surjective (Algebra.ofId R (SemistableModel ϖ n Finset.univ)) := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction x using MvPolynomial.induction_on with
    | C a => exact ⟨a, rfl⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | mul_X p i hp =>
      obtain ⟨a, ha⟩ := hp
      refine ⟨a * ϖ, ?_⟩
      rw [map_mul, map_mul, ha]
      congr 1
      refine (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)).symm
      rw [Fintype.prod_subsingleton _ i]
      rfl
  have : Algebra.FormallyUnramified R (SemistableModel ϖ n Finset.univ) := .of_surjective _ h2
  have : Algebra.FiniteType R (SemistableModel ϖ n Finset.univ) := .of_surjective _ h2
  have : Algebra.FormallyUnramified R C := .comp R (SemistableModel ϖ n Finset.univ) C
  have : Algebra.FiniteType R C :=
    .trans (S := SemistableModel ϖ n Finset.univ) inferInstance inferInstance
  refine isUnit_of_sq_eq hπ (b := b) (hb.trans ?_)
  rw [IsScalarTower.algebraMap_apply R C D]

/-- A proper scheme over a local ring with a nonempty fibre has a nonempty special fibre. -/
theorem exists_eq_closedPoint {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of R)) [IsProper g] [Nonempty X] : ∃ x, g x = IsLocalRing.closedPoint R :=
  g.isClosedMap.specializingMap.stableUnderSpecialization_range
    (IsLocalRing.specializes_closedPoint _) ⟨Classical.arbitrary X, rfl⟩

/-- Let `L / K` be a separable extension of the fraction field of a discrete valuation ring `R`
which contains a square root of a uniformizer of `R`. Then `L`, as a `K`-scheme, has no semistable
reduction. -/
theorem not_hasSemistableReduction_of_sq_eq (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K L : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra.IsSeparable K L] {π : R} (hπ : Irreducible π) {b : L}
    (hb : b ^ 2 = algebraMap K L (algebraMap R K π)) :
    ¬ HasSemistableReduction R (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  rintro ⟨-, 𝒳, h𝒳⟩
  have := 𝒳.isProper
  let t := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have : Nonempty 𝒳.model :=
    ⟨pullback.fst 𝒳.hom t (𝒳.genericFiberIso.inv (IsLocalRing.closedPoint L))⟩
  obtain ⟨x, hx⟩ := exists_eq_closedPoint 𝒳.hom
  obtain ⟨U, φ, ϖ, n, s, ψ, hϖ, _, _, ⟨u, rfl⟩, hw⟩ := h𝒳 x
  obtain ⟨V, hV, hu, -⟩ := exists_isAffineOpen_mem_and_subset (X := U) (U := ⊤) (x := u) trivial
  let ρ : CommRingCat.of (SemistableModel ϖ n s) ⟶ Γ(U, V) := Spec.preimage (hV.fromSpec ≫ ψ)
  have hρ : Spec.map ρ = hV.fromSpec ≫ ψ := Spec.map_preimage _
  have hρ' : ρ.hom.Etale := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hρ]
    infer_instance
  algebraize [ρ.hom, ρ.hom.comp (algebraMap R (SemistableModel ϖ n s))]
  have hC : Spec.map (CommRingCat.ofHom (algebraMap R Γ(U, V))) = (hV.fromSpec ≫ φ) ≫ 𝒳.hom := by
    rw [Category.assoc, ← hw, ← Category.assoc, ← hρ, ← Spec.map_comp]
    rfl
  have hD := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R Γ(U, V) K)
  rw [hC] at hD
  let k := pullback.lift (f := 𝒳.hom) (g := t) _ _ (by rw [← hD.w, Category.assoc])
  have hk2 : k ≫ pullback.snd 𝒳.hom t = _ := pullback.lift_snd _ _ _
  have hk : Etale k := MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_bot
    (by rwa [hk2]) (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)) inferInstance
  let σ : CommRingCat.of L ⟶ .of (Γ(U, V) ⊗[R] K) := Spec.preimage (k ≫ 𝒳.genericFiberIso.hom)
  have hσ : Spec.map σ = k ≫ 𝒳.genericFiberIso.hom := Spec.map_preimage _
  have hσ' : σ.hom.Etale := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hσ]
    infer_instance
  have hσK : CommRingCat.ofHom (algebraMap K L) ≫ σ =
      CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, hσ, Category.assoc, 𝒳.genericFiberIso_hom_comp, hk2]
  have hσR : σ.hom.comp ((algebraMap K L).comp (algebraMap R K)) =
      algebraMap R (Γ(U, V) ⊗[R] K) := by
    ext r
    exact (congrArg (fun g ↦ g.hom (algebraMap R K r)) hσK).trans
      (Algebra.TensorProduct.includeRight.commutes r)
  have : Algebra.FormallyUnramified R K := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyUnramified K L := .of_isSeparable K L
  have : Algebra.FormallyUnramified R (Γ(U, V) ⊗[R] K) := by
    rw [← RingHom.formallyUnramified_algebraMap, ← hσR]
    refine .comp (.comp ?_ ?_) ?_
    · rwa [RingHom.formallyUnramified_algebraMap]
    · rwa [RingHom.formallyUnramified_algebraMap]
    · exact hσ'.formallyUnramified
  have hunit := isUnit_of_etale_semistableModel (C := Γ(U, V)) (D := Γ(U, V) ⊗[R] K) hϖ (s := s) hπ
    (b := σ.hom b) (by rw [← map_pow, hb, ← hσR]; rfl)
  obtain ⟨v, rfl⟩ : u ∈ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
  have hv : Spec.map (CommRingCat.ofHom (algebraMap R Γ(U, V))) v = IsLocalRing.closedPoint R := by
    rw [hC, ← hx]
    rfl
  have hmem : π ∈ (IsLocalRing.closedPoint R).asIdeal := hπ.not_isUnit
  rw [← hv] at hmem
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)

end ComplementaryLemmas
