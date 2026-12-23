import Canon.AlgebraicGeometry.Surface.Basic
import Canon.AlgebraicGeometry.Variety.BaseChange
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.KrullDimension.Polynomial

universe u

open CategoryTheory Limits Order IsLocalRing MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

namespace Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem subsingleton_spec : Subsingleton (Spec (.of k)) :=
  ⟨fun x y ↦ PrimeSpectrum.ext <| by
    have hx : x.asIdeal = ⊥ := by have := x.isPrime; exact Ideal.eq_bot_of_prime _
    have hy : y.asIdeal = ⊥ := by have := y.isPrime; exact Ideal.eq_bot_of_prime _
    rw [hx, hy]⟩

private theorem topologicalKrullDim_spec (R : CommRingCat.{u}) :
    topologicalKrullDim (Spec R) = ringKrullDim R :=
  PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R

private theorem ord_one' [IsIntegral X] [IsLocallyNoetherian X] (x : X) :
    ord (1 : X.functionField) x = 0 := by
  have h := ord_mul (x := x) (one_ne_zero (α := X.functionField)) one_ne_zero
  rw [one_mul] at h
  omega

/-- `ℙ¹_L = Proj L[x₀, x₁]` has two distinct points, the homogeneous primes `(x₀)` and `(x₁)`. -/
theorem nontrivial_projectiveLine (L : Type u) [Field L] :
    Nontrivial (Proj (homogeneousSubmodule (Fin 2) L)) := by
  have hX (i : Fin 2) : MvPolynomial.X i ∈ homogeneousSubmodule (Fin 2) L 1 :=
    (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X L i)
  let pt (i j : Fin 2) (hij : i ≠ j) : ProjectiveSpectrum (homogeneousSubmodule (Fin 2) L) :=
    { asHomogeneousIdeal := ⟨Ideal.span {MvPolynomial.X i},
        Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1, hX i⟩)⟩
      isPrime := (Ideal.span_singleton_prime MvPolynomial.X_prime.ne_zero).mpr MvPolynomial.X_prime
      not_irrelevant_le := fun h ↦ hij (MvPolynomial.X_dvd_X.mp (Ideal.mem_span_singleton.mp
        (h ((HomogeneousIdeal.mem_irrelevant_iff _ _).mpr
          (DirectSum.decompose_of_mem_ne _ (hX j) one_ne_zero))))) }
  refine ⟨pt 0 1 (by decide), pt 1 0 (by decide), fun h ↦ ?_⟩
  have h0 : MvPolynomial.X (0 : Fin 2) ∈ (pt 1 0 (by decide)).asHomogeneousIdeal := by
    rw [← h]; exact Ideal.subset_span rfl
  exact absurd (MvPolynomial.X_dvd_X.mp (Ideal.mem_span_singleton.mp h0)) (by decide)

/-- Krull's principal ideal theorem at a stalk: at a point of `Spec R` (`R` Noetherian) whose prime
has height `2`, the maximal ideal of the stalk is not principal. -/
theorem not_isPrincipal_maximalIdeal_stalk {R : CommRingCat.{u}} [IsNoetherianRing R] (x : Spec R)
    (hx : (PrimeSpectrum.asIdeal x).height = 2) :
    ¬ (maximalIdeal ((Spec R).presheaf.stalk x)).IsPrincipal := by
  intro h
  let _ : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
  have := PrimeSpectrum.isPrime x
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) (PrimeSpectrum.asIdeal x) :=
    StructureSheaf.IsLocalization.to_stalk R x
  have : IsNoetherianRing ((Spec R).presheaf.stalk x) :=
    IsLocalization.isNoetherianRing (PrimeSpectrum.asIdeal x).primeCompl _ inferInstance
  have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
    (maximalIdeal ((Spec R).presheaf.stalk x)) (maximalIdeal ((Spec R).presheaf.stalk x))
    (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl)
  have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height (PrimeSpectrum.asIdeal x)
    ((Spec R).presheaf.stalk x)
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hx] at h2
  have h3 : (maximalIdeal ((Spec R).presheaf.stalk x)).height = 2 := by exact_mod_cast h2
  rw [h3] at h1
  exact absurd h1 (by decide)

/-- Degenerate: the point `Spec k` (dimension `0`) is not a regular surface. -/
theorem not_isRegularSurface_spec_field : ¬ (Spec (.of k)).IsRegularSurface := by
  intro h
  have h2 := h.topologicalKrullDim_eq_two
  rw [topologicalKrullDim_spec] at h2
  have h0 : (0 : WithBot ℕ∞) = 2 := (ringKrullDim_eq_zero_of_field k).symm.trans h2
  exact absurd h0 (by norm_num)

/-- Non-instance: `Spec ℤ` (regular, integral, Noetherian, separated, dimension `1`) is not a
regular surface. -/
theorem not_isRegularSurface_spec_int : ¬ (Spec (.of ℤ)).IsRegularSurface := by
  intro h
  have h2 := h.topologicalKrullDim_eq_two
  rw [topologicalKrullDim_spec] at h2
  have h1 : (1 : WithBot ℕ∞) = 2 :=
    (IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField).symm.trans h2
  exact absurd h1 (by norm_num)

/-- Degenerate: `Spec k` has no point of codimension one, hence no curve. -/
theorem isEmpty_curveOn_spec_field : IsEmpty (Spec (.of k)).CurveOn := by
  refine ⟨fun C ↦ ?_⟩
  have h := C.coheight_eq_one
  have : Subsingleton (Spec (.of k)) := subsingleton_spec
  rw [coheight_eq_zero.mpr fun y _ ↦ (Subsingleton.elim y _).le] at h
  exact zero_ne_one h

/-- Non-instance: a curve in an integral scheme is not all of `X`: its generic point is not the
generic point of `X` (codimension one, not zero). -/
theorem CurveOn.genericPoint_ne [IsIntegral X] (C : X.CurveOn) :
    C.ideal.subschemeι (genericPoint C.ideal.subscheme) ≠ genericPoint X := by
  intro h
  have h1 := C.coheight_eq_one
  rw [h, coheight_eq_zero.mpr fun y _ ↦ genericPoint_specializes y] at h1
  exact zero_ne_one h1

private theorem CurveOn.mem_support (C : X.CurveOn) :
    C.ideal.subschemeι (genericPoint C.ideal.subscheme) ∈ (C.ideal.support : Set X) := by
  rw [← IdealSheafData.range_subschemeι]
  exact ⟨_, rfl⟩

section Intersection

variable [IsIntegral X] [IsLocallyNoetherian X] (I : X.IdealSheafData) [IsIntegral I.subscheme]
  [IsLocallyNoetherian I.subscheme] (f : I.subscheme ⟶ Spec (.of k))

/-- Degenerate: the zero divisor meets every curve with intersection number `0`. -/
theorem IdealSheafData.isIntersectionNumber_zero : I.IsIntersectionNumber f 0 0 := by
  refine ⟨1, fun _ ↦ 1, one_ne_zero, fun c ↦ ⟨isUnit_one, fun x _ ↦ ?_⟩, ?_⟩
  · simp [ord_one']
  · simp [ord_one']

variable {I f}

/-- Characterisation: the intersection number `C.D` is unchanged by adding a principal divisor
to `D`: `C.(D + div φ) = C.D`. -/
theorem IdealSheafData.IsIntersectionNumber.add_principal {D D' : AlgebraicCycle X ℤ} {n : ℤ}
    (h : I.IsIntersectionNumber f D n) {φ : X.functionField} (hφ : φ ≠ 0)
    (hD' : ∀ x, D' x = D x + ord φ x) : I.IsIntersectionNumber f D' n := by
  obtain ⟨ψ, a, hψ, ha, rfl⟩ := h
  refine ⟨ψ * φ, a, mul_ne_zero hψ hφ, fun c ↦ ⟨(ha c).1, fun x hx ↦ ?_⟩, rfl⟩
  have hac : algebraMap _ X.functionField (a c) ≠ 0 := ((ha c).1.map _).ne_zero
  rw [hD', (ha c).2 x hx, ← mul_assoc, ord_mul (mul_ne_zero hac hψ) hφ]

variable (f) in
/-- Characterisation: a principal divisor `div φ` meets every curve with intersection number `0`. -/
theorem IdealSheafData.isIntersectionNumber_of_principal {D : AlgebraicCycle X ℤ}
    {φ : X.functionField} (hφ : φ ≠ 0) (hD : ∀ x, D x = ord φ x) :
    I.IsIntersectionNumber f D 0 :=
  (I.isIntersectionNumber_zero f).add_principal hφ fun x ↦ by simp [hD]

end Intersection

/-- Non-instance: no curve is skew to itself. -/
theorem CurveOn.not_isSkew_self (C : X.CurveOn) : ¬ C.IsSkew C := fun h ↦
  Set.disjoint_left.mp h C.mem_support C.mem_support

/-- Skewness is symmetric. -/
theorem CurveOn.IsSkew.symm {C C' : X.CurveOn} (h : C.IsSkew C') : C'.IsSkew C :=
  Disjoint.symm h

section Numerical

variable [IsIntegral X] [IsLocallyNoetherian X] (g : X ⟶ Spec (.of k))

/-- Degenerate: the zero divisor is numerically trivial. -/
theorem isNumericallyTrivial_zero : IsNumericallyTrivial g 0 :=
  fun Z _ _ _ _ ↦ Z.isIntersectionNumber_zero _

/-- Characterisation: principal divisors are numerically trivial. -/
theorem isNumericallyTrivial_of_principal {D : AlgebraicCycle X ℤ} {φ : X.functionField}
    (hφ : φ ≠ 0) (hD : ∀ x, D x = ord φ x) : IsNumericallyTrivial g D :=
  fun Z _ _ _ _ ↦ Z.isIntersectionNumber_of_principal _ hφ hD

variable {g}

/-- Numerically trivial divisors are nef. -/
theorem IsNumericallyTrivial.isNef {D : AlgebraicCycle X ℤ} (h : IsNumericallyTrivial g D) :
    IsNef g D :=
  fun Z _ _ h1 h2 ↦ ⟨0, le_rfl, h Z h1 h2⟩

variable (g) in
/-- Non-instance of ⸢nef = effective⸣: principal divisors (not effective in general) are nef. -/
theorem isNef_of_principal {D : AlgebraicCycle X ℤ} {φ : X.functionField} (hφ : φ ≠ 0)
    (hD : ∀ x, D x = ord φ x) : IsNef g D :=
  (isNumericallyTrivial_of_principal g hφ hD).isNef

end Numerical

private theorem algebraMap_gradeZero_bijective (L : Type u) [Field L] :
    Function.Bijective (algebraMap L (homogeneousSubmodule (Fin 2) L 0)) := by
  refine ⟨fun x y hxy ↦ ?_, fun p ↦ ?_⟩
  · have := congrArg Subtype.val hxy
    simp only [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq] at this
    exact MvPolynomial.C_injective _ _ this
  · have hp : p.1.IsHomogeneous 0 := (mem_homogeneousSubmodule 0 p.1).mp p.2
    refine ⟨coeff 0 p.1, Subtype.ext ?_⟩
    simp only [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
    by_cases h0 : p.1 = 0
    · rw [h0]; simp
    · exact (totalDegree_eq_zero_iff_eq_C.mp (hp.totalDegree h0)).symm

private theorem isProper_projectiveLine (L : Type u) [Field L] :
    IsProper (Proj.toSpecZero (homogeneousSubmodule (Fin 2) L) ≫
      Spec.map (CommRingCat.ofHom (algebraMap L (homogeneousSubmodule (Fin 2) L 0)))) := by
  have : IsScalarTower L (homogeneousSubmodule (Fin 2) L 0) (MvPolynomial (Fin 2) L) :=
    IsScalarTower.of_algebraMap_eq (R := L) (S := homogeneousSubmodule (Fin 2) L 0)
      (A := MvPolynomial (Fin 2) L) fun _ ↦ rfl
  have : Algebra.FiniteType (homogeneousSubmodule (Fin 2) L 0) (MvPolynomial (Fin 2) L) :=
    Algebra.FiniteType.of_restrictScalars_finiteType L _ _
  have : IsIso (CommRingCat.ofHom (algebraMap L (homogeneousSubmodule (Fin 2) L 0))) :=
    (RingEquiv.ofBijective _ (algebraMap_gradeZero_bijective L)).toCommRingCatIso.isIso_hom
  infer_instance

open Classical in
/-- Test (`ℙ¹` is proper, `𝔸¹` is not): a (−1)-curve is proper over its field `L`, with
`(C.C)_L = -1`. -/
theorem CurveOn.IsMinusOneCurve.exists_isProper [IsIntegral X] [IsLocallyNoetherian X]
    {C : X.CurveOn} (h : C.IsMinusOneCurve) :
    ∃ (L : Type u) (_ : Field L) (f : C.ideal.subscheme ⟶ Spec (.of L)), IsProper f ∧
      C.ideal.IsIntersectionNumber f
        (Function.locallyFinsuppWithin.single (C.ideal.subschemeι (genericPoint _)) 1) (-1) := by
  obtain ⟨L, _, e, he⟩ := h
  have := isProper_projectiveLine L
  exact ⟨L, inferInstance, _, inferInstance, he⟩

/-- Characterisation: the fibre of the contraction `f` over the point `P` is exactly `C`. -/
theorem CurveOn.IsContractible.exists_fiber {C : X.CurveOn} (h : C.IsContractible) :
    ∃ (Y : Scheme.{u}) (f : X ⟶ Y) (P : Y), IsProper f ∧ IsClosed ({P} : Set Y) ∧
      ∀ x : X, f x = P ↔ x ∈ (C.ideal.support : Set X) := by
  obtain ⟨Y, _, f, P, hP, hf, hpre, -⟩ := h
  refine ⟨Y, f, P, hf, hP, fun x ↦ ?_⟩
  have hx : x ∈ f ⁻¹ᵁ (⟨{P}, hP⟩ : TopologicalSpace.Closeds Y).compl ↔
      x ∈ C.ideal.support.compl := by rw [hpre]
  change f x ∈ ({P} : Set Y)ᶜ ↔ x ∈ (C.ideal.support : Set X)ᶜ at hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  tauto

/-- Characterisation: a contractible curve is mapped onto the closed point `P`. -/
theorem CurveOn.IsContractible.exists_image_eq {C : X.CurveOn} (h : C.IsContractible) :
    ∃ (Y : Scheme.{u}) (f : X ⟶ Y) (P : Y), IsClosed ({P} : Set Y) ∧
      (fun x ↦ f x) '' (C.ideal.support : Set X) = {P} := by
  obtain ⟨Y, f, P, -, hP, hfib⟩ := h.exists_fiber
  refine ⟨Y, f, P, hP, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · exact ⟨_, C.mem_support, (hfib _).mpr C.mem_support⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hfib x).mpr hx

/-- Universality: the only endomorphism of `Bl_P Y` over `Y` is the identity. -/
theorem BlowUp.hom_eq_id {Y : Scheme.{u}} [Y.IsRegularSurface] {P : Y}
    (B : Y.BlowUp P) (h : B.Y ⟶ B.Y) (hh : h ≫ B.π = B.π) : h = 𝟙 B.Y :=
  (B.universal B.π B.isEffectiveCartierPreimage).unique hh (Category.id_comp _)

/-- Universality: two blowups of `Y` at `P` are isomorphic over `Y`. -/
theorem BlowUp.exists_iso {Y : Scheme.{u}} [Y.IsRegularSurface] {P : Y}
    (B B' : Y.BlowUp P) : ∃ e : B.Y ≅ B'.Y, e.hom ≫ B'.π = B.π := by
  obtain ⟨h, hh, -⟩ := B'.universal B.π B.isEffectiveCartierPreimage
  obtain ⟨h', hh', -⟩ := B.universal B'.π B'.isEffectiveCartierPreimage
  exact ⟨⟨h, h', B.hom_eq_id _ (by rw [Category.assoc, hh', hh]),
    B'.hom_eq_id _ (by rw [Category.assoc, hh, hh'])⟩, hh⟩

end Scheme

namespace Scheme

section Witness

open Polynomial

private theorem isRegular_spec (R : CommRingCat.{u}) [IsRegularRing R] : (Spec R).IsRegular where
  isRegularLocalRing_stalk := by
    intro (x : PrimeSpectrum R)
    let _ : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
    have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk R x
    let e := IsLocalization.algEquiv x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal)
      ((Spec R).presheaf.stalk x)
    exact .of_ringEquiv e.toRingEquiv

private theorem isRegularSurface_spec (R : Type u) [CommRing R] [IsDomain R] [IsRegularRing R]
    (h : ringKrullDim R = 2) : (Spec (.of R)).IsRegularSurface where
  toIsRegular := isRegular_spec (.of R)
  topologicalKrullDim_eq_two := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans h

/-- Example: the affine plane `𝔸²_ℚ = Spec ℚ[x, y]` is a regular surface (regular of dimension
`0 + 2 = 2`). -/
theorem isRegularSurface_affinePlane : (Spec (.of (MvPolynomial (Fin 2) ℚ))).IsRegularSurface :=
  isRegularSurface_spec _ <| by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp

/-- The arithmetic surface `𝔸¹_{ℤ₂} = Spec ℤ₂[T]` is a regular surface. -/
instance isRegularSurface_padicLine : (Spec (.of (ℤ_[2])[X])).IsRegularSurface :=
  isRegularSurface_spec _ <| by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing,
      IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _)]
    rfl

/-- Localising a discrete valuation ring at a uniformiser gives a field. -/
private theorem isField_away {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [Algebra R S] {ϖ : R} (hϖ : Irreducible ϖ) [IsLocalization.Away ϖ S] :
    IsField S := by
  have hle : Submonoid.powers ϖ ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hϖ.ne_zero
  have hinj := IsLocalization.injective S hle
  refine ⟨⟨0, 1, fun h ↦ zero_ne_one (hinj (by simpa using h))⟩, mul_comm, fun {x} hx ↦ ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers ϖ) x
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hu : IsUnit (algebraMap R S (v * ϖ ^ n)) := by
    rw [map_mul, map_pow]
    exact (v.isUnit.map _).mul ((IsLocalization.Away.algebraMap_isUnit ϖ).pow n)
  have h1 : IsUnit (IsLocalization.mk' S (v * ϖ ^ n) s) :=
    isUnit_of_mul_isUnit_left (y := algebraMap R S s) (by rw [IsLocalization.mk'_spec]; exact hu)
  obtain ⟨y, hy⟩ := h1.exists_right_inv
  exact ⟨y, hy⟩

/-- The ideal `(2T - 1)` of `ℤ₂[T]`. -/
noncomputable abbrev padicLineIdeal : Ideal (ℤ_[2])[X] :=
  Ideal.span {Polynomial.C 2 * Polynomial.X - 1}

instance padicLineIdeal_isMaximal : padicLineIdeal.IsMaximal := by
  have := IsLocalization.adjoin_inv (2 : ℤ_[2])
  have h2 : Irreducible (2 : ℤ_[2]) := by exact_mod_cast PadicInt.irreducible_p (p := 2)
  exact Ideal.Quotient.maximal_of_isField _ (isField_away h2
    (S := AdjoinRoot (Polynomial.C (2 : ℤ_[2]) * Polynomial.X - 1)))

/-- The closed point `V(2T - 1)` of `Spec ℤ₂[T]`; its residue field is `ℚ₂`. -/
noncomputable abbrev padicLinePoint : Spec (.of (ℤ_[2])[X]) :=
  (⟨padicLineIdeal, padicLineIdeal_isMaximal.isPrime⟩ : PrimeSpectrum (ℤ_[2])[X])

private theorem isClosed_padicLinePoint :
    IsClosed ({padicLinePoint} : Set (Spec (.of (ℤ_[2])[X]))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr padicLineIdeal_isMaximal

/-- At a point `x` of `Spec R` (`R` a domain) whose prime is `(a)`, `a ≠ 0`, the maximal ideal of
the stalk is generated by the non-zero-divisor `a`. -/
private theorem maximalIdeal_stalk_eq_span {R : CommRingCat.{u}} [IsDomain R] (x : Spec R)
    {a : R} (ha : a ≠ 0) (hx : PrimeSpectrum.asIdeal x = Ideal.span {a}) :
    ∃ t ∈ nonZeroDivisors ((Spec R).presheaf.stalk x),
      maximalIdeal ((Spec R).presheaf.stalk x) = Ideal.span {t} := by
  let _ : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
  have := PrimeSpectrum.isPrime x
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) (PrimeSpectrum.asIdeal x) :=
    StructureSheaf.IsLocalization.to_stalk R x
  have hle := (PrimeSpectrum.asIdeal x).primeCompl_le_nonZeroDivisors
  have : IsDomain ((Spec R).presheaf.stalk x) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  refine ⟨algebraMap R _ a, mem_nonZeroDivisors_of_ne_zero fun h ↦ ha ?_, ?_⟩
  · exact IsLocalization.injective _ hle (h.trans (map_zero _).symm)
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (PrimeSpectrum.asIdeal x), hx, Ideal.map_span,
      Set.image_singleton]

/-- Degenerate: the identity of `Spec ℤ₂[T]` is the blowup at the closed point `V(2T - 1)`, which
has codimension one (its local ring is a discrete valuation ring, so the point is already an
effective Cartier divisor). -/
noncomputable def blowUp_padicLine_id : (Spec (.of (ℤ_[2])[X])).BlowUp padicLinePoint where
  Y := Spec (.of (ℤ_[2])[X])
  π := 𝟙 _
  isClosed_point := isClosed_padicLinePoint
  isEffectiveCartierPreimage x hx := by
    subst hx
    obtain ⟨t, ht, h⟩ := maximalIdeal_stalk_eq_span (R := .of (ℤ_[2])[X]) padicLinePoint
      (a := Polynomial.C 2 * Polynomial.X - 1) (by
        intro h0
        have := congrArg (Polynomial.coeff · 0) h0
        simp at this) rfl
    refine ⟨t, ht, ?_⟩
    simp only [Hom.stalkMap_id]
    exact (Ideal.map_id _).trans h
  universal g _ := ⟨g, Category.comp_id g, fun h hh ↦ by simpa using hh⟩

/-- The coheight of a point of `Spec R` is the height of its prime. -/
private theorem coheight_spec {R : CommRingCat.{u}} (x : Spec R) :
    coheight x = (PrimeSpectrum.asIdeal x).height := by
  let e : (Spec R)ᵒᵈ ≃o PrimeSpectrum R :=
    { toEquiv := OrderDual.ofDual
      map_rel_iff' := fun {a b} ↦ (PrimeSpectrum.le_iff_specializes _ _).trans Iff.rfl }
  exact (height_orderIso e x).symm.trans (PrimeSpectrum.height_eq_orderHeight _).symm

private theorem padicLineIdeal_height : padicLineIdeal.height = 1 := by
  refine le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes padicLineIdeal padicLineIdeal ?_) ?_
  · rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl
  · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot, Ideal.span_singleton_eq_bot]
    intro h0
    have := congrArg (Polynomial.coeff · 0) h0
    simp at this

/-- The closed immersion `Spec ℚ₂ = Spec ℤ₂[T]/(2T - 1) ⟶ Spec ℤ₂[T]`. -/
noncomputable abbrev padicLinePointι :
    Spec (.of ((ℤ_[2])[X] ⧸ padicLineIdeal)) ⟶ Spec (.of (ℤ_[2])[X]) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk padicLineIdeal))

instance : IsClosedImmersion padicLinePointι :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

private theorem padicLinePointι_apply (q : Spec (.of ((ℤ_[2])[X] ⧸ padicLineIdeal))) :
    padicLinePointι q = padicLinePoint := by
  obtain ⟨I, hI⟩ := q
  apply PrimeSpectrum.ext
  change Ideal.comap _ I = padicLineIdeal
  let := Ideal.Quotient.field padicLineIdeal
  rw [Ideal.eq_bot_of_prime (I := I)]
  exact Ideal.mk_ker

private noncomputable abbrev padicLinePointIso :
    Spec (.of ((ℤ_[2])[X] ⧸ padicLineIdeal)) ≅ padicLinePointι.image :=
  asIso padicLinePointι.toImage

instance : IsIntegral padicLinePointι.image := IsIntegral.of_isIso padicLinePointIso.hom

instance : IsLocallyNoetherian padicLinePointι.image :=
  isLocallyNoetherian_of_isOpenImmersion padicLinePointIso.inv

/-- Degenerate: the closed point `V(2T - 1) ≅ Spec ℚ₂` of the regular surface `Spec ℤ₂[T]` is a
curve (integral, codimension one, proper over `ℚ₂`) of dimension `0`, not `1`. -/
noncomputable def curveOn_padicLinePoint : (Spec (.of (ℤ_[2])[X])).CurveOn where
  ideal := padicLinePointι.ker
  isIntegral := inferInstanceAs (IsIntegral padicLinePointι.image)
  isLocallyNoetherian := inferInstanceAs (IsLocallyNoetherian padicLinePointι.image)
  coheight_eq_one := by
    have h : padicLinePointι.ker.subschemeι (genericPoint padicLinePointι.image) =
        padicLinePoint := by
      obtain ⟨q, hq⟩ : ∃ q, padicLinePointIso.hom q = genericPoint padicLinePointι.image :=
        ⟨padicLinePointIso.inv _, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩
      rw [← hq, ← Scheme.Hom.comp_apply, asIso_hom, Scheme.Hom.toImage_imageι]
      exact padicLinePointι_apply q
    rw [h, coheight_spec]
    exact padicLineIdeal_height
  exists_isProper :=
    ⟨(ℤ_[2])[X] ⧸ padicLineIdeal, Ideal.Quotient.field _, padicLinePointIso.inv, inferInstance⟩

/-- Non-example: the closed subscheme `V(2T - 1)` on the regular surface `Spec ℤ₂[T]` has
dimension `0`. -/
theorem topologicalKrullDim_curveOn_padicLinePoint :
    topologicalKrullDim curveOn_padicLinePoint.ideal.subscheme = 0 := by
  change topologicalKrullDim padicLinePointι.image = 0
  rw [← IsHomeomorph.topologicalKrullDim_eq _
    (Scheme.homeoOfIso padicLinePointIso).isHomeomorph]
  let := Ideal.Quotient.field padicLineIdeal
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (ringKrullDim_eq_zero_of_field _)

/-- Every point of the curve `V(2T - 1)` lies over the closed point `V(2T - 1)`. -/
private theorem subschemeι_curveOn_padicLinePoint (q : padicLinePointι.image) :
    padicLinePointι.ker.subschemeι q = padicLinePoint := by
  obtain ⟨q', rfl⟩ : ∃ q', padicLinePointIso.hom q' = q :=
    ⟨padicLinePointIso.inv q, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩
  rw [← Scheme.Hom.comp_apply, asIso_hom, Scheme.Hom.toImage_imageι]
  exact padicLinePointι_apply q'

/-- The curve `V(2T - 1) ≅ Spec ℚ₂` is a single point. -/
private theorem subsingleton_curveOn_padicLinePoint :
    Subsingleton curveOn_padicLinePoint.ideal.subscheme := by
  let := Ideal.Quotient.field padicLineIdeal
  have : Subsingleton (Spec (.of ((ℤ_[2])[X] ⧸ padicLineIdeal))) := subsingleton_spec
  exact (Scheme.homeoOfIso padicLinePointIso).symm.injective.subsingleton

/-- The support of the curve `V(2T - 1)` is the closed point `V(2T - 1)`. -/
private theorem support_curveOn_padicLinePoint :
    curveOn_padicLinePoint.ideal.support = ⟨{padicLinePoint}, isClosed_padicLinePoint⟩ := by
  refine TopologicalSpace.Closeds.ext (Set.ext fun x ↦ ?_)
  rw [← IdealSheafData.range_subschemeι]
  refine ⟨?_, fun hx ↦ ⟨genericPoint _, ?_⟩⟩
  · rintro ⟨q, rfl⟩
    exact subschemeι_curveOn_padicLinePoint q
  · exact (subschemeι_curveOn_padicLinePoint _).trans hx.symm

/-- Non-instance: the curve `V(2T - 1) ≅ Spec ℚ₂` on `Spec ℤ₂[T]` is not a (−1)-curve: it is a
single point, while `ℙ¹_L` has the two points `(x₀)` and `(x₁)`. -/
theorem not_isMinusOneCurve_curveOn_padicLinePoint :
    ¬ curveOn_padicLinePoint.IsMinusOneCurve := by
  rintro ⟨L, _, e, -⟩
  have := subsingleton_curveOn_padicLinePoint
  have := (Scheme.homeoOfIso e).symm.injective.subsingleton
  exact not_nontrivial _ (nontrivial_projectiveLine L)

/-- Degenerate: the identity of `Spec ℤ₂[T]` contracts the zero-dimensional curve `V(2T - 1)` to
the point `V(2T - 1)` (a point of codimension one: `f⁻¹(Y ∖ {P}) = X ∖ C` and `f` is an
isomorphism). -/
theorem isContractible_curveOn_padicLinePoint : curveOn_padicLinePoint.IsContractible := by
  refine ⟨_, inferInstance, 𝟙 _, padicLinePoint, isClosed_padicLinePoint, inferInstance, ?_,
    inferInstance⟩
  rw [support_curveOn_padicLinePoint]
  rfl

/-- Non-instance: at a point `P` of coheight `2` of `𝔸²_ℚ = Spec ℚ[x, y]`, the identity does not
pull `P` back to an effective Cartier divisor (the maximal ideal of the two-dimensional local ring
at `P` is not principal), so the identity of `𝔸²_ℚ` is not the blowup at `P`. -/
theorem not_isEffectiveCartierPreimage_id_affinePlane (P : Spec (.of (MvPolynomial (Fin 2) ℚ)))
    (hP : coheight P = 2) :
    ¬ Hom.IsEffectiveCartierPreimage (𝟙 (Spec (.of (MvPolynomial (Fin 2) ℚ)))) P := by
  rintro h
  obtain ⟨t, -, ht⟩ := h P rfl
  simp only [Hom.stalkMap_id] at ht
  exact not_isPrincipal_maximalIdeal_stalk P (by rw [← coheight_spec, hP])
    ⟨⟨t, (Ideal.map_id _).symm.trans ht⟩⟩

/-- Non-instance: a blowup of `𝔸²_ℚ` at a point of coheight `2` is never an isomorphism (the
pulled-back maximal ideal would make the maximal ideal at `P` principal). -/
theorem BlowUp.not_isIso_π_affinePlane {P : Spec (.of (MvPolynomial (Fin 2) ℚ))}
    (hP : coheight P = 2) (B : (Spec (.of (MvPolynomial (Fin 2) ℚ))).BlowUp P) : ¬ IsIso B.π := by
  intro _
  have hw : B.π (inv B.π P) = P := by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
  obtain ⟨t, -, ht⟩ := B.isEffectiveCartierPreimage _ hw
  have hy : coheight (B.π (inv B.π P)) = 2 := by rw [hw]; exact hP
  let e := (asIso (B.π.stalkMap (inv B.π P))).commRingCatIsoToRingEquiv
  have he : Function.Bijective (B.π.stalkMap (inv B.π P)).hom := e.bijective
  refine not_isPrincipal_maximalIdeal_stalk _ (by rw [← coheight_spec, hy]) ⟨⟨e.symm t, ?_⟩⟩
  have ht' : t = (B.π.stalkMap (inv B.π P)).hom (e.symm t) := (e.apply_symm_apply t).symm
  have hspan : Ideal.span {t} =
      Ideal.map (B.π.stalkMap (inv B.π P)).hom (Ideal.span {e.symm t}) := by
    rw [Ideal.map_span, Set.image_singleton, ← ht']
  refine (Ideal.comap_map_of_bijective _ he).symm.trans ?_
  rw [ht, hspan, Ideal.comap_map_of_bijective _ he]

end Witness

end Scheme

end AlgebraicGeometry
