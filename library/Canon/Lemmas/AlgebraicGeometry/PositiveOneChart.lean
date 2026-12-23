import Canon.Lemmas.AlgebraicGeometry.FieldPoint
import Canon.Lemmas.AlgebraicGeometry.LaurentRealPoint
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.AlgebraicGeometry.Birational.Birational

/-!
# Positive fractions of the coordinates of a rational map to a torus

Let `g` and `h` be partial maps from an irreducible scheme `X` to the torus
`Spec ℚ[x₁^±¹, …, xₙ^±¹]`, and suppose that in the field of rational functions of `X` the
coordinates of `h` are quotients `aⱼ / bⱼ` of non-zero Laurent polynomials with non-negative
coefficients in the coordinates of `g`. A real point in the domain of `g` with positive
coordinates then lies in the domain of a partial map that represents the same rational map as `h`,
and its coordinates there are positive: non-zero Laurent polynomials with non-negative
coefficients are positive at a point with positive coordinates, so the quotients are defined near
the point and positive at it, and the morphism they define near the point agrees with `h` at the
generic point. This is why positivity of a real point in one chart of a positive atlas gives
positivity in every chart.

* `ringHom_ext_coordinate`: a ring homomorphism from the Laurent polynomials is determined by its
  values on the coordinates.
* `pos_of_coeff_nonneg`: a non-zero Laurent polynomial with non-negative coefficients is positive
  at a real point with positive coordinates.
* `isGermInjectiveAt_genericPoint`: a scheme with a chart from the torus is integral near its
  generic point.
* `toRationalMap_eq_of_coordinate_eq`: partial maps to the torus with the same coordinates in the
  field of rational functions represent the same rational map.
* `exists_partialMap_pos`: the statement above.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.PositiveOneChart

variable {n : ℕ}

/-- Two ring homomorphisms from the Laurent polynomials to a commutative ring that agree on the
coordinates `xⱼ` are equal. -/
theorem ringHom_ext_coordinate {K : Type*} [CommRing K]
    {φ φ' : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* K}
    (h : ∀ j, φ (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) =
      φ' (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ))) : φ = φ' := by
  have hmul : ∀ (ψ : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* K) (a b : Fin n →₀ ℤ),
      ψ (AddMonoidAlgebra.single (a + b) (1 : ℚ)) =
        ψ (AddMonoidAlgebra.single a (1 : ℚ)) * ψ (AddMonoidAlgebra.single b (1 : ℚ)) := by
    intro ψ a b
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hone : ∀ ψ : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* K,
      ψ (AddMonoidAlgebra.single (0 : Fin n →₀ ℤ) (1 : ℚ)) = 1 := by
    intro ψ
    rw [← AddMonoidAlgebra.one_def, map_one]
  have hnat : ∀ (j : Fin n) (k : ℕ),
      φ (AddMonoidAlgebra.single (Finsupp.single j (k : ℤ)) (1 : ℚ)) =
        φ' (AddMonoidAlgebra.single (Finsupp.single j (k : ℤ)) (1 : ℚ)) := by
    intro j k
    induction k with
    | zero => simp only [Nat.cast_zero, Finsupp.single_zero, hone]
    | succ k ih =>
      rw [Nat.cast_succ, Finsupp.single_add, hmul, hmul, ih, h j]
  have hm : ∀ m : Fin n →₀ ℤ, φ (AddMonoidAlgebra.single m (1 : ℚ)) =
      φ' (AddMonoidAlgebra.single m (1 : ℚ)) := by
    intro m
    induction m using Finsupp.induction_linear with
    | zero => rw [hone, hone]
    | add f g hf hg => rw [hmul, hmul, hf, hg]
    | single j k =>
      obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
      · exact hnat j k
      · have e : ∀ ψ : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* K,
            ψ (AddMonoidAlgebra.single (Finsupp.single j (-(k : ℤ))) (1 : ℚ)) *
              ψ (AddMonoidAlgebra.single (Finsupp.single j (k : ℤ)) (1 : ℚ)) = 1 := by
          intro ψ
          rw [← hmul, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, hone]
        have e1 := e φ
        have e2 := e φ'
        rw [hnat j k] at e1
        linear_combination
          φ' (AddMonoidAlgebra.single (Finsupp.single j (-(k : ℤ))) (1 : ℚ)) * e1 -
            φ (AddMonoidAlgebra.single (Finsupp.single j (-(k : ℤ))) (1 : ℚ)) * e2
  refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun m => hm m)
  have hc : (φ.comp (AddMonoidAlgebra.singleZeroRingHom)) =
      (φ'.comp (AddMonoidAlgebra.singleZeroRingHom)) := RingHom.ext_rat _ _
  exact RingHom.congr_fun hc r

/-- A ring homomorphism from the Laurent polynomials to the real numbers that is positive on the
coordinates `xⱼ` is positive on every non-zero Laurent polynomial with non-negative
coefficients. -/
theorem pos_of_coeff_nonneg {e : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* ℝ}
    (he : ∀ j, 0 < e (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)))
    {a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} (ha : a ≠ 0) (hc : ∀ m, 0 ≤ a.coeff m) : 0 < e a := by
  classical
  let u : Fin n → ℝˣ := fun j => Units.mk0 _ (he j).ne'
  have hu : e = LaurentRealPoint.evalAt u :=
    ringHom_ext_coordinate fun j => by rw [LaurentRealPoint.evalAt_x]; rfl
  have hchar : ∀ m : Fin n →₀ ℤ, 0 < LaurentRealPoint.unitChar u (Multiplicative.ofAdd m) := by
    intro m
    change 0 < ((∏ j, u j ^ (m j) : ℝˣ) : ℝ)
    rw [Units.coe_prod]
    refine Finset.prod_pos fun j _ => ?_
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_pos (he j) _
  rw [hu]
  change 0 < (AddMonoidAlgebra.lift ℚ ℝ (Fin n →₀ ℤ) (LaurentRealPoint.unitChar u)) a
  rw [AddMonoidAlgebra.lift_apply, Finsupp.sum]
  have hne : a.coeff ≠ 0 := fun h0 => ha (AddMonoidAlgebra.coeff_injective (by rw [h0]; rfl))
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr hne
  refine Finset.sum_pos' (fun m _ => ?_) ⟨m, hm, ?_⟩
  · rw [Rat.smul_def]
    exact mul_nonneg (by exact_mod_cast hc m) (hchar m).le
  · rw [Rat.smul_def]
    have : 0 < a.coeff m := lt_of_le_of_ne (hc m) (Ne.symm (Finsupp.mem_support_iff.mp hm))
    exact mul_pos (by exact_mod_cast this) (hchar m)

/-- A ring homomorphism from the Laurent polynomials to a commutative `ℚ`-algebra with given
invertible values on the coordinates `xⱼ`. -/
theorem exists_ringHom_coordinate_eq {K : Type*} [CommRing K] [Algebra ℚ K] (u : Fin n → Kˣ) :
    ∃ μ : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* K,
      ∀ j, μ (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) = u j := by
  classical
  let F : Multiplicative (Fin n →₀ ℤ) →* K :=
    (Units.coeHom K).comp (MonoidHom.mk' (fun m => ∏ j, u j ^ (m.toAdd j)) (by
      intro a b
      simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]))
  refine ⟨(AddMonoidAlgebra.lift ℚ K (Fin n →₀ ℤ) F).toRingHom, fun j => ?_⟩
  change (AddMonoidAlgebra.lift ℚ K (Fin n →₀ ℤ) F)
    (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) = u j
  rw [AddMonoidAlgebra.lift_single, one_smul]
  change ((∏ i, u i ^ (Finsupp.single j (1 : ℤ) i) : Kˣ) : K) = u j
  rw [Finset.prod_eq_single j (fun i _ hij => by rw [Finsupp.single_eq_of_ne hij, zpow_zero])
    (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same, zpow_one]

/-- A morphism of affine schemes is the morphism of its ring homomorphism on global
functions. -/
theorem specMap_appTop {R S : CommRingCat.{0}} (φ : Spec S ⟶ Spec R) :
    Spec.map ((Scheme.ΓSpecIso R).inv ≫ φ.appTop ≫ (Scheme.ΓSpecIso S).hom) = φ := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective φ
  rw [ΓSpecIso_inv_appTop_hom]

/-- An irreducible scheme with a chart from the torus is reduced near its generic point: the
germs at the generic point of the functions on some affine open neighbourhood are injective. -/
theorem isGermInjectiveAt_genericPoint {X : Scheme.{0}} [IrreducibleSpace X]
    (ψ : (Spec (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))).PartialIso X) :
    X.IsGermInjectiveAt (genericPoint X) := by
  have hmem : genericPoint X ∈ ψ.target :=
    ((genericPoint_spec X).mem_open_set_iff ψ.target.isOpen).2
      (by simpa using ψ.dense_target.nonempty)
  have hne : Nonempty ψ.target := ⟨⟨_, hmem⟩⟩
  have htorus : IsIntegral (Spec (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))) := inferInstance
  have hint : IsIntegral ψ.target.toScheme :=
    isIntegral_of_isOpenImmersion (ψ.iso.inv ≫ ψ.source.ι)
  have hgi : ψ.target.toScheme.IsGermInjective := inferInstance
  exact (isGermInjectiveAt_iff_of_isOpenImmersion (f := ψ.target.ι)
    (x := ⟨genericPoint X, hmem⟩)).mpr (hgi _)

/-- Two partial maps to the torus whose pullbacks of the coordinates `xⱼ` to the field of
rational functions agree give the same rational map. -/
theorem toRationalMap_eq_of_coordinate_eq {X : Scheme.{0}} [IrreducibleSpace X]
    [X.IsGermInjectiveAt (genericPoint X)]
    (f g : X.PartialMap (Spec (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))))
    (h : ∀ j, ((Scheme.ΓSpecIso _).inv ≫ f.fromFunctionField.appTop ≫
        (Scheme.ΓSpecIso X.functionField).hom).hom
          (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) =
      ((Scheme.ΓSpecIso _).inv ≫ g.fromFunctionField.appTop ≫
        (Scheme.ΓSpecIso X.functionField).hom).hom
          (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ))) :
    f.toRationalMap = g.toRationalMap := by
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  refine Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq (x := genericPoint X) f g
    ((genericPoint_specializes _).mem_open f.domain.2 f.dense_domain.nonempty.choose_spec)
    ((genericPoint_specializes _).mem_open g.domain.2 g.dense_domain.nonempty.choose_spec) ?_
  change f.fromFunctionField = g.fromFunctionField
  apply ext_of_isAffine
  have h2 := CommRingCat.hom_ext (ringHom_ext_coordinate h)
  rwa [Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_right] at h2

/-- The ring homomorphism on global functions of the morphism of affine schemes of a ring
homomorphism `φ` is `φ`. -/
theorem hom_ΓSpecIso_inv_appTop {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop ≫
      (Scheme.ΓSpecIso (.of S)).hom).hom = φ := by
  rw [ΓSpecIso_inv_appTop_hom]
  rfl

/-- **Positive fractions of positive coordinates.**  Let `g` and `h` be partial maps from an
irreducible scheme `X`, integral near its generic point, to the torus `Spec ℚ[x₁^±¹, …, xₙ^±¹]`.
Suppose that in the field of rational functions of `X` every coordinate `xⱼ ∘ h` is a quotient
`(aⱼ ∘ g) / (bⱼ ∘ g)` with `aⱼ` and `bⱼ` non-zero Laurent polynomials with non-negative
coefficients. Then a real point of `X` in the domain of `g` at which the coordinates `xⱼ ∘ g` are
positive lies in the domain of a partial map `g'` that represents the same rational map as `h`,
and the coordinates `xⱼ ∘ g'` are positive at it: the quotients `aⱼ / bⱼ` are defined and positive
at the point, and the morphism that they define near the point agrees with `h` at the generic
point of `X`. -/
theorem exists_partialMap_pos {X : Scheme.{0}} [IrreducibleSpace X]
    [X.IsGermInjectiveAt (genericPoint X)]
    (g h : X.PartialMap (Spec (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))))
    (q : Spec (.of ℝ) ⟶ g.domain) (a b : Fin n → AddMonoidAlgebra ℚ (Fin n →₀ ℤ))
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) (hac : ∀ j m, 0 ≤ (a j).coeff m)
    (hbc : ∀ j m, 0 ≤ (b j).coeff m)
    (hab : ∀ j, ((Scheme.ΓSpecIso _).inv ≫ h.fromFunctionField.appTop ≫
          (Scheme.ΓSpecIso X.functionField).hom).hom
            (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) *
        ((Scheme.ΓSpecIso _).inv ≫ g.fromFunctionField.appTop ≫
          (Scheme.ΓSpecIso X.functionField).hom).hom (b j) =
      ((Scheme.ΓSpecIso _).inv ≫ g.fromFunctionField.appTop ≫
        (Scheme.ΓSpecIso X.functionField).hom).hom (a j))
    (hpos : ∀ j, 0 < ((Scheme.ΓSpecIso _).inv ≫ (q ≫ g.hom).appTop ≫
      (Scheme.ΓSpecIso (.of ℝ)).hom).hom
        (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ))) :
    ∃ (g' : X.PartialMap (Spec (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))))
      (q' : Spec (.of ℝ) ⟶ g'.domain),
      g'.toRationalMap = h.toRationalMap ∧ q' ≫ g'.domain.ι = q ≫ g.domain.ι ∧
        ∀ j, 0 < ((Scheme.ΓSpecIso _).inv ≫ (q' ≫ g'.hom).appTop ≫
          (Scheme.ΓSpecIso (.of ℝ)).hom).hom
            (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) := by
  classical
  -- the evaluation of Laurent polynomials at the real point
  let e : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* ℝ :=
    ((Scheme.ΓSpecIso _).inv ≫ (q ≫ g.hom).appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom).hom
  have hea : ∀ j, 0 < e (a j) := fun j => pos_of_coeff_nonneg hpos (ha j) (hac j)
  have heb : ∀ j, 0 < e (b j) := fun j => pos_of_coeff_nonneg hpos (hb j) (hbc j)
  -- the localization away from the product of the numerators and denominators
  let c : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) := ∏ j, (a j * b j)
  have hdvd : ∀ j, a j * b j ∣ c := fun j =>
    Finset.dvd_prod_of_mem (fun j => a j * b j) (Finset.mem_univ j)
  have hec : IsUnit (e c) := by
    rw [map_prod]
    exact (Finset.prod_pos fun j _ => by rw [map_mul]; exact mul_pos (hea j) (heb j)).ne'.isUnit
  let loc : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* Localization.Away c := algebraMap _ _
  have hlc : IsUnit (loc c) := IsLocalization.Away.algebraMap_isUnit c
  have hla : ∀ j, IsUnit (loc (a j)) := fun j =>
    isUnit_of_dvd_unit (map_dvd loc ((Dvd.intro (b j) rfl).trans (hdvd j))) hlc
  have hlb : ∀ j, IsUnit (loc (b j)) := fun j =>
    isUnit_of_dvd_unit (map_dvd loc ((Dvd.intro_left (a j) rfl).trans (hdvd j))) hlc
  obtain ⟨μ, hμ⟩ := exists_ringHom_coordinate_eq (K := Localization.Away c)
    fun j => (hla j).unit * (hlb j).unit⁻¹
  have hμb : ∀ j, μ (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) * loc (b j) =
      loc (a j) := by
    intro j
    rw [hμ, Units.val_mul, mul_assoc, IsUnit.val_inv_mul, mul_one, IsUnit.unit_spec]
  let s : Localization.Away c →+* ℝ := IsLocalization.Away.lift c hec
  have hs : s.comp loc = e := IsLocalization.Away.lift_comp c hec
  -- the real point of the torus lies in the open subscheme where the fractions are defined
  let jm : Spec (.of (Localization.Away c)) ⟶ Spec (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ))) :=
    Spec.map (CommRingCat.ofHom loc)
  have hqg : q ≫ g.hom = Spec.map (CommRingCat.ofHom s) ≫ jm := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hs]
    exact (specMap_appTop (q ≫ g.hom)).symm
  -- the open subscheme of `X` on which the fractions are defined
  let V : g.domain.toScheme.Opens := g.hom ⁻¹ᵁ jm.opensRange
  let V' : X.Opens := g.domain.ι ''ᵁ V
  have hle : V' ≤ g.domain := by
    rintro _ ⟨v, -, rfl⟩
    exact v.2
  have hqV : ∀ t, q t ∈ V := fun t => by
    show g.hom (q t) ∈ Set.range jm
    rw [← Scheme.Hom.comp_apply, hqg, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  have hpV : Set.range (q ≫ g.domain.ι) ⊆ Set.range V'.ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨q t, hqV t, rfl⟩
  obtain ⟨t⟩ : Nonempty ↥(Spec (.of ℝ)) := inferInstance
  have hdense : Dense (V' : Set X) :=
    V'.2.dense ⟨(q ≫ g.domain.ι) t, by have h := hpV ⟨t, rfl⟩; rwa [Scheme.Opens.range_ι] at h⟩
  have hrange : Set.range (g.restrict V' hdense hle).hom ⊆ Set.range jm := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨v, hv, hvy⟩ := y.2
    have hyv : X.homOfLE hle y = v :=
      Subtype.ext ((Scheme.homOfLE_apply hle y).trans hvy.symm)
    show g.hom (X.homOfLE hle y) ∈ Set.range jm
    rw [hyv]
    exact hv
  let ℓ : V'.toScheme ⟶ Spec (.of (Localization.Away c)) :=
    IsOpenImmersion.lift jm (g.restrict V' hdense hle).hom hrange
  have hℓ : ℓ ≫ jm = (g.restrict V' hdense hle).hom := IsOpenImmersion.lift_fac _ _ _
  let q' : Spec (.of ℝ) ⟶ V'.toScheme := IsOpenImmersion.lift V'.ι (q ≫ g.domain.ι) hpV
  have hq' : q' ≫ V'.ι = q ≫ g.domain.ι := IsOpenImmersion.lift_fac _ _ _
  have hq'q : q' ≫ X.homOfLE hle = q := by
    rw [← cancel_mono g.domain.ι, Category.assoc, Scheme.homOfLE_ι, hq']
  have hq'ℓ : q' ≫ ℓ = Spec.map (CommRingCat.ofHom s) := by
    rw [← cancel_mono jm, Category.assoc, hℓ, Scheme.PartialMap.restrict_hom, ← Category.assoc,
      hq'q, hqg]
  refine ⟨⟨V', hdense, ℓ ≫ Spec.map (CommRingCat.ofHom μ)⟩, q', ?_, hq', fun j => ?_⟩
  · -- the partial map represents the same rational map as `h`
    have hη : genericPoint X ∈ V' :=
      (genericPoint_specializes _).mem_open V'.2 hdense.nonempty.choose_spec
    let ρ : Spec X.functionField ⟶ Spec (.of (Localization.Away c)) :=
      V'.fromSpecStalkOfMem (genericPoint X) hη ≫ ℓ
    let r : Localization.Away c →+* X.functionField :=
      ((Scheme.ΓSpecIso _).inv ≫ ρ.appTop ≫ (Scheme.ΓSpecIso _).hom).hom
    have hρ : ρ = Spec.map (CommRingCat.ofHom r) := (specMap_appTop ρ).symm
    have c1 : ((Scheme.ΓSpecIso _).inv ≫ (Scheme.PartialMap.fromFunctionField
          ⟨V', hdense, ℓ ≫ Spec.map (CommRingCat.ofHom μ)⟩).appTop ≫
        (Scheme.ΓSpecIso X.functionField).hom).hom = r.comp μ := by
      have h1 : Scheme.PartialMap.fromFunctionField
          (⟨V', hdense, ℓ ≫ Spec.map (CommRingCat.ofHom μ)⟩ :
            X.PartialMap (Spec (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ))))) =
          Spec.map (CommRingCat.ofHom (r.comp μ)) := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hρ]
        exact (Category.assoc _ _ _).symm
      rw [h1]
      exact hom_ΓSpecIso_inv_appTop _
    have c2 : ((Scheme.ΓSpecIso _).inv ≫ g.fromFunctionField.appTop ≫
        (Scheme.ΓSpecIso X.functionField).hom).hom = r.comp loc := by
      have h1 : g.fromFunctionField = Spec.map (CommRingCat.ofHom (r.comp loc)) := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hρ, ← g.fromFunctionField_restrict hdense hle]
        show V'.fromSpecStalkOfMem (genericPoint X) hη ≫ (g.restrict V' hdense hle).hom = _
        rw [← hℓ, Category.assoc]
      rw [h1]
      exact hom_ΓSpecIso_inv_appTop _
    refine toRationalMap_eq_of_coordinate_eq _ h fun j => ?_
    rw [c1]
    have h1 := hab j
    rw [c2] at h1
    have h2 : r (μ (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ))) *
        r (loc (b j)) = r (loc (a j)) := by rw [← map_mul, hμb]
    exact ((hlb j).map r).mul_right_cancel (h2.trans h1.symm)
  · -- the coordinates of the point are the values of the fractions
    have hcomp : q' ≫ ℓ ≫ Spec.map (CommRingCat.ofHom μ) =
        Spec.map (CommRingCat.ofHom (s.comp μ)) := by
      rw [← Category.assoc, hq'ℓ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hval : ((Scheme.ΓSpecIso _).inv ≫
          (q' ≫ ℓ ≫ Spec.map (CommRingCat.ofHom μ)).appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom).hom =
        s.comp μ := by
      rw [hcomp]
      exact hom_ΓSpecIso_inv_appTop (s.comp μ)
    show 0 < ((Scheme.ΓSpecIso _).inv ≫
      (q' ≫ ℓ ≫ Spec.map (CommRingCat.ofHom μ)).appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom).hom
        (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ))
    rw [hval]
    have h1 : s (μ (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ))) * e (b j) =
        e (a j) := by
      rw [← hs, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, hμb]
    exact pos_of_mul_pos_left (h1 ▸ hea j) (heb j).le

end AlgebraicGeometry.PositiveOneChart
