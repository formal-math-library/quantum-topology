import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.LocalCohomology
import Canon.Lemmas.ComplementaryLemmas.LocalCohomology.AffineSpace
import Canon.Lemmas.ComplementaryLemmas.LocalCohomology.StageValues
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Tests for quasi-coherent sheaves with support in a formal affine scheme

* A sheaf has support in the common zeros of `f₁, …, fₘ` exactly if each class in its homology is
  killed by powers of the `fᵢ`.
* Sections with support are right adjoint to the inclusion, and `i^!` is right adjoint to the direct
  image along a map `i` from an affine scheme to `Y`; both are unique with this property. Direct
  images from the complement have no sections with support.
* The source takes for `i` the map from the zero locus `Yₙ` of the powers `fᵢⁿ`. The functions on
  `Yₙ` are the tensor product of `R` with `k` over the polynomials, and in degree zero the quotient
  of the functions on `Spec R` by the ideal of the `fᵢⁿ`.
* On affine space of dimension `m`, with the coordinates as functions, the sections with support of
  the structure sheaf are in cohomological degree `m` alone.
* For the map `i` from the origin, `i^!` makes of the skyscraper at the origin a complex with
  homology in degree zero and none in positive degrees.
-/

namespace ComplementaryLemmas.FormalSupportSanity

universe u

open CategoryTheory Opposite Simplicial CommDGAlgCat DerivedGeometry
open AlgebraicGeometry.FormalAffineScheme LocalCohomology

variable {k : Type u} [Field k] [CharZero k]

section

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {m : ℕ} (f : Fin m → zeroCycles R.1)

/-- **Support.** A sheaf has support in the common zeros of `f₁, …, fₘ` exactly if every class in
its homology is killed by a power of each `fᵢ`. -/
theorem moduleObject_mem_supportedOn_iff (M : SemifreeModule R.1.obj) :
    moduleObject R M ∈ (supportedOn f).obj (op ⦋0⦌) ↔
      ∀ i n, ∀ x ∈ M.toDGModule.cycles n, ∃ j : ℕ, (f i).1 ^ j • x ∈ M.toDGModule.boundaries n :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff _).trans (moduleObject_mem_image_iff f M)

/-- Sections with support are right adjoint to the inclusion of the sheaves with support. -/
theorem isLeftAdjoint_sectionsSupported :
    InfinityCat.IsLeftAdjoint (supportedOn f).ι (sectionsSupported f) :=
  (exists_isLeftAdjoint_supported f (moduleObject_mem_image_iff f)).choose_spec

/-- Sections with support are the only right adjoint of the inclusion, up to equivalence. -/
theorem areNaturallyEquivalent_sectionsSupported {G : moduleCategory R ⟶ supportedOn f}
    (hG : InfinityCat.IsLeftAdjoint (supportedOn f).ι G) :
    InfinityCat.AreNaturallyEquivalent G (sectionsSupported f) := by
  have := quasicategory_moduleCategory R
  have : SSet.Quasicategory (supportedOn f) := InfinityCat.quasicategory_fullSubcomplex _
  let D : SSet.QCat.{u + 1} := ⟨moduleCategory R, inferInstance⟩
  let C : SSet.QCat.{u + 1} := ⟨supportedOn f, inferInstance⟩
  obtain ⟨a⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction (C := C) (D := D)
    (F := ObjectProperty.homMk (supportedOn f).ι) (G := ObjectProperty.homMk G) hG
  obtain ⟨b⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction (C := C) (D := D)
    (F := ObjectProperty.homMk (supportedOn f).ι)
    (G := ObjectProperty.homMk (sectionsSupported f)) (isLeftAdjoint_sectionsSupported f)
  exact a.areNaturallyEquivalent_right b (InfinityCat.areNaturallyEquivalent_refl _)

variable {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1}

/-- **Sheaves from the complement have no sections with support.** Let the functions generate the
unit ideal over `S`. Then the direct images of the sheaves on `Spec S` have none. -/
theorem isZeroVertex_sectionsSupported
    (hφ : Ideal.span (Set.range fun i => toZeroHomology S.1 (zeroCyclesMap φ (f i))) = ⊤)
    {H : moduleCategory S ⟶ moduleCategory R} (hH : IsRestrictionOfScalars φ H)
    (x : (moduleCategory S) _⦋0⦌) :
    SSet.IsZeroVertex (moduleCategory R) ((sectionsSupported f).app _ (H.app _ x)).1 :=
  isZeroVertex_sections_restriction f (moduleObject_mem_image_iff f)
    (isLeftAdjoint_sectionsSupported f) hφ hH x

variable (h : ∀ i, IsNilpotent (toZeroHomology S.1 (zeroCyclesMap φ (f i))))

/-- The direct image along `Spec S → Y` is restriction of scalars from `S` to `R`. -/
theorem isRestrictionOfScalars_pushforward :
    IsRestrictionOfScalars φ (pushforward f h ≫ (supportedOn f).ι) :=
  (exists_restriction_supported f h (moduleObject_mem_image_iff f)).choose_spec

/-- The functor `i^!` is right adjoint to the direct image. -/
theorem isLeftAdjoint_upperShriek : InfinityCat.IsLeftAdjoint (pushforward f h) (upperShriek f h) :=
  (exists_isLeftAdjoint_restriction (pushforward f h)
    (isRestrictionOfScalars_pushforward f h)).choose_spec

/-- It is the only one, up to equivalence, for every choice of the direct image. -/
theorem areNaturallyEquivalent_upperShriek {G : moduleCategory S ⟶ supportedOn f}
    (hG : IsRestrictionOfScalars φ (G ≫ (supportedOn f).ι))
    {U : (supportedOn f : SSet.{u + 1}) ⟶ moduleCategory S} (hU : InfinityCat.IsLeftAdjoint G U) :
    InfinityCat.AreNaturallyEquivalent U (upperShriek f h) := by
  have := quasicategory_moduleCategory R
  have := quasicategory_moduleCategory S
  have : SSet.Quasicategory (supportedOn f) := InfinityCat.quasicategory_fullSubcomplex _
  let C : SSet.QCat.{u + 1} := ⟨moduleCategory S, inferInstance⟩
  let D : SSet.QCat.{u + 1} := ⟨supportedOn f, inferInstance⟩
  obtain ⟨a⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction (C := C) (D := D)
    (F := ObjectProperty.homMk G) (G := ObjectProperty.homMk U) hU
  obtain ⟨b⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction (C := C) (D := D)
    (F := ObjectProperty.homMk (pushforward f h)) (G := ObjectProperty.homMk (upperShriek f h))
    (isLeftAdjoint_upperShriek f h)
  exact a.areNaturallyEquivalent_right b (InfinityCat.areNaturallyEquivalent_of_comp_ι
    (hG.areNaturallyEquivalent (isRestrictionOfScalars_pushforward f h)))

/-- **The functor `i^!` makes no homology in positive degrees.** -/
theorem homologyVanishes_upperShriek {x : (supportedOn f : SSet.{u + 1}) _⦋0⦌}
    {M : SemifreeModule R.1.obj} (hM : x.1 = moduleObject R M) {N : SemifreeModule S.1.obj}
    (hN : (upperShriek f h).app _ x = moduleObject S N)
    (hq : ∀ q, 0 < q → M.toDGModule.HomologyVanishes q) {q : ℤ} (hq' : 0 < q) :
    N.toDGModule.HomologyVanishes q :=
  homologyVanishes_rightAdjoint (isRestrictionOfScalars_pushforward f h)
    (isLeftAdjoint_upperShriek f h) hM hN hq hq'

/-- A sheaf `B` on `Spec S` is a direct summand of `i^!` of its direct image, so the homology of the
latter vanishes only where that of `B` does. -/
theorem homologyVanishes_of_upperShriek_pushforward {B N : SemifreeModule S.1.obj}
    (hN : (upperShriek f h).app _ ((pushforward f h).app _ (moduleObject S B)) = moduleObject S N)
    {q : ℤ} (hq : N.toDGModule.HomologyVanishes q) : B.toDGModule.HomologyVanishes q :=
  homologyVanishes_of_rightAdjoint_restriction (isRestrictionOfScalars_pushforward f h)
    (isLeftAdjoint_upperShriek f h) hN hq

end

section Thickening

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {m : ℕ} (f : Fin m → zeroCycles R.1) (n : ℕ)

/-- **The zero locus `Yₙ` of the powers `fᵢⁿ`.** Its algebra of functions `Rₙ` is `R` with variables
of degree one whose differentials are the powers. It is the tensor product of `R` with `k` over the
polynomials in `t₁, …, tₘ`, for `tᵢ = fᵢⁿ` on `R` and `tᵢ = 0` on `k`: for each commutative dg
algebra `S` the maps from `Rₙ` to `S` are the pairs of a map from `R` and a map from a resolution of
`k` that agree on the polynomials. -/
theorem exists_isPullback_thickening : ∃ (ψ : (polynomialDGAlgebra k m).1 ⟶ R.1)
    (χ : koszulAlgebra (coordinates k m) ⟶ koszulAlgebra fun i => f i ^ n),
    (∀ i, zeroCyclesMap ψ (coordinates k m i) = f i ^ n) ∧ ∀ S : CommDGAlgCat.{u} k,
      IsPullback (mapsPrecomp S χ) (mapsPrecomp S (koszulIncl fun i => f i ^ n))
        (mapsPrecomp S (koszulIncl (coordinates k m))) (mapsPrecomp S ψ) := by
  have h (i : Fin m) : zeroCyclesMap (ofZeroCyclesHom (MvPolynomial.aeval fun i => f i ^ n))
      (coordinates k m i) = f i ^ n :=
    Subtype.ext (congrArg Subtype.val (MvPolynomial.aeval_X (fun i => f i ^ n) i))
  exact ⟨_, koszulMap _ h, h, fun S => isPullback_mapsPrecomp_koszulMap _ S h⟩

/-- In homology of degree zero the functions on `Yₙ` are the quotient of those on `Spec R` by the
ideal of the `fᵢⁿ`. -/
theorem surjective_and_ker_thickening :
    Function.Surjective (zeroHomologyMap (koszulIncl fun i => f i ^ n)) ∧
      RingHom.ker (zeroHomologyMap (koszulIncl fun i => f i ^ n)) =
        Ideal.span (Set.range fun i => toZeroHomology R.1 (f i) ^ n) := by
  simpa using surjective_and_ker_zeroHomologyMap_koszulIncl R.2 fun i => f i ^ n

/-- **The functor `(i_{n,∞})^!`** from sheaves on `Y` to sheaves on `Yₙ` is right adjoint to the
direct image. -/
theorem isLeftAdjoint_upperShriek_thickening :
    InfinityCat.IsLeftAdjoint (pushforward (S := koszulSemifree fun i => f i ^ n) f
      (isNilpotent_koszulIncl f n)) (upperShriek f (isNilpotent_koszulIncl f n)) :=
  isLeftAdjoint_upperShriek _ _

end Thickening

section AffineSpace

variable {m : ℕ}

/-- **Local cohomology of affine space.** The functions on `m`-space have sections with support at
the origin in cohomological degree `m` alone. -/
theorem homologyVanishes_sectionsSupported_affineSpace_iff
    {N : SemifreeModule (polynomialDGAlgebra k m).1.obj}
    (hN : ((sectionsSupported (coordinates k m)).app _ (moduleObject (polynomialDGAlgebra k m)
      (SemifreeModule.unit _))).1 = moduleObject (polynomialDGAlgebra k m) N) (q : ℤ) :
    N.toDGModule.HomologyVanishes q ↔ q ≠ -m :=
  homologyVanishes_sections_iff (coordinates k m) (moduleObject_mem_image_iff _)
    (isLeftAdjoint_sectionsSupported _) (fun _ hq => subsingleton_homologyModule_ofAlgebra k _ hq)
    mem_span_coordinates span_coordinates_ne_top hN q

/-- **The skyscraper at the origin** of affine space. For the map `i` from the origin, `i^!` makes
of it a complex with homology in degree zero and none in positive degrees. -/
theorem homologyVanishes_upperShriek_skyscraper
    {N : SemifreeModule (koszulSemifree (coordinates k m)).1.obj}
    (hN : (upperShriek (S := koszulSemifree (coordinates k m)) (coordinates k m)
      isNilpotent_coordinates).app _ ((pushforward (S := koszulSemifree (coordinates k m))
        (coordinates k m) isNilpotent_coordinates).app _
          (moduleObject (koszulSemifree (coordinates k m)) (SemifreeModule.unit _))) =
            moduleObject (koszulSemifree (coordinates k m)) N) :
    ¬ N.toDGModule.HomologyVanishes 0 ∧ ∀ q, 0 < q → N.toDGModule.HomologyVanishes q := by
  have hK := isHomologyQuotient_coordinates (k := k) (m := m)
  have : Nontrivial (koszulSemifree (coordinates k m)).1.zeroHomology :=
    hK.nontrivial_zeroHomology (by
      rw [← Set.range_comp]
      exact span_coordinates_ne_top)
  refine ⟨fun h => not_unit_homologyVanishes (koszulSemifree (coordinates k m)).1
    (homologyVanishes_of_upperShriek_pushforward (coordinates k m) _ hN h), fun q hq => ?_⟩
  obtain ⟨M, hM⟩ := exists_eq_moduleObject ((pushforward (S := koszulSemifree (coordinates k m))
    (coordinates k m) isNilpotent_coordinates).app _
      (moduleObject (koszulSemifree (coordinates k m)) (SemifreeModule.unit _))).1
  refine homologyVanishes_upperShriek (coordinates k m) _ hM hN (fun q hq => ?_) hq
  have := subsingleton_homologyModule_ofAlgebra k (MvPolynomial (Fin m) k) hq.ne'
  have := hK.subsingleton_homologyModule q
  exact (homologyVanishes_restriction_iff (isRestrictionOfScalars_pushforward (coordinates k m) _)
    hM q).2 (unit_homologyVanishes _)

end AffineSpace

end ComplementaryLemmas.FormalSupportSanity
