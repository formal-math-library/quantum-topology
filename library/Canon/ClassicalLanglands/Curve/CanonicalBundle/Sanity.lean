import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.Curve.RiemannRoch
import Canon.Lemmas.AlgebraicGeometry.DifferentialsSpec
import Canon.Lemmas.ClassicalLanglands.Curve.AffineLine
import Canon.Lemmas.ClassicalLanglands.Curve.DifferentialsComparison
import Canon.Lemmas.FurtherNotions.CanonicalBundle.ProjectiveLine
import Canon.Lemmas.SatakeTheory.CanonicalDegree
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Tests for the canonical bundle of a smooth curve

On an affine curve it is the sheaf of the module of Kähler differentials, hence free of rank one
for a standard smooth algebra, and the differential is the universal derivation. For the affine
line the sections are the multiples of `dt`, uniquely. On every smooth curve over a field it is
locally free of rank one, so it is a line bundle.

On a smooth projective curve of genus `g` it has `g` independent global sections and degree
`2g - 2`. On the projective line it is `𝒪(-2)`: the differentials of the two coordinates `x` and
`y = x⁻¹` are related by `dy = -y² dx`, the degree is `-2` and no section but zero is global.
-/

noncomputable section

universe w w' u

open CategoryTheory Opposite MvPolynomial

namespace AlgebraicGeometry.Scheme.CanonicalBundleSanity

section Affine

variable {R A : CommRingCat.{u}} (φ : R ⟶ A) [SmoothOfRelativeDimension 1 (Spec.map φ)]

/-- On `Spec A` the canonical bundle is the sheaf of the module `Ω[A⁄R]`. -/
theorem nonempty_canonicalBundle_iso_tilde :
    Nonempty (canonicalBundle (Spec.map φ) ≅ tilde (CommRingCat.KaehlerDifferential φ)) :=
  let ⟨e, _⟩ := DifferentialsComparison.exists_iso (Spec.map φ)
  let ⟨e'⟩ := (nonempty_relativeDifferentials_iso_tilde φ).1
  ⟨e.symm ≪≫ e'⟩

/-- The differential of a function on `Spec A` is its image under `A → Ω[A⁄R] → Γ(ω)`. -/
theorem exists_canonicalDifferential_specToSections :
    ∃ e : relativeDifferentials (Spec.map φ) ≅ canonicalBundle (Spec.map φ),
      ∀ (U : (Spec A).Opens) (a : A),
        canonicalDifferential (Spec.map φ) U (specToSections U a) =
          e.hom.app U (kaehlerToSections φ U (CommRingCat.KaehlerDifferential.d a)) := by
  obtain ⟨e, he⟩ := DifferentialsComparison.exists_iso (Spec.map φ)
  refine ⟨e, fun U a => (he (op U) (specToSections U a)).symm.trans (congrArg (e.hom.app U) ?_)⟩
  exact congrArg (fun x => (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (Spec A).ringCatSheaf.obj)).unit.app (specDifferentialsPresheaf φ)).app (op U)) x)
    (CommRingCat.KaehlerDifferential.map_d (constToPresheaf_specMap_app φ U) a).symm

end Affine

/-- The Kähler differentials of a ring map, read over the algebra that it gives. -/
theorem exists_kaehlerEquiv_of_eq (R A : Type u) [CommRing R] [CommRing A] [inst : Algebra R A]
    (f : R →+* A) (hf : inst = f.toAlgebra) :
    ∃ e : CommRingCat.KaehlerDifferential (CommRingCat.ofHom f) ≃ₗ[A] Ω[A⁄R],
      ∀ a, e (CommRingCat.KaehlerDifferential.d a) = KaehlerDifferential.D R A a := by
  subst hf
  exact ⟨LinearEquiv.refl _ _, fun _ => rfl⟩

/-- The Kähler differentials of a structure map, read over the given algebra. -/
theorem exists_kaehlerEquiv (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    ∃ e : CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap R A)) ≃ₗ[A] Ω[A⁄R],
      ∀ a, e (CommRingCat.KaehlerDifferential.d a) = KaehlerDifferential.D R A a :=
  exists_kaehlerEquiv_of_eq R A (algebraMap R A) (Algebra.algebra_ext _ _ fun _ => rfl)

/-- The canonical bundle of a standard smooth affine curve is trivial. -/
theorem nonempty_canonicalBundle_iso_structureSheaf (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Nontrivial A] [Algebra.IsStandardSmoothOfRelativeDimension 1 R A]
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R A)))] :
    Nonempty (canonicalBundle (Spec.map (CommRingCat.ofHom (algebraMap R A))) ≅
      SheafOfModules.unit (Spec (CommRingCat.of A)).ringCatSheaf) := by
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := R) (S := A)
  obtain ⟨e⟩ := nonempty_canonicalBundle_iso_tilde (CommRingCat.ofHom (algebraMap R A))
  have h := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := R) (S := A) 1
  let b : Module.Basis Unit A Ω[A⁄R] :=
    Module.basisUnique Unit (Module.finrank_eq_of_rank_eq (n := 1) h)
  obtain ⟨e₀, -⟩ := exists_kaehlerEquiv R A
  let e' : CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap R A)) ≅
      ModuleCat.of A A :=
    (e₀.trans (b.repr.trans (Finsupp.uniqueLinearEquiv A A ()))).toModuleIso
  exact ⟨e ≪≫ (tilde.functor _).mapIso e' ≪≫ tildeSelf⟩

section AffineLine

variable (k : Type u) [CommRing k]

/-- The coordinate function of the affine line. -/
abbrev coordinate : Γ(Spec (CommRingCat.of (MvPolynomial Unit k)), ⊤) :=
  specToSections ⊤ (X ())

/-- Every section of the canonical bundle of the affine line is a unique multiple of `dt`. -/
theorem bijective_smul_canonicalDifferential_coordinate :
    Function.Bijective fun a : Γ(Spec (CommRingCat.of (MvPolynomial Unit k)), ⊤) =>
      a • canonicalDifferential (AffineLine.toBase k) ⊤ (coordinate k) := by
  let φ := CommRingCat.ofHom (algebraMap k (MvPolynomial Unit k))
  obtain ⟨e₀, he₀⟩ := exists_kaehlerEquiv k (MvPolynomial Unit k)
  let e : CommRingCat.KaehlerDifferential φ ≃ₗ[MvPolynomial Unit k] MvPolynomial Unit k :=
    e₀.trans ((KaehlerDifferential.mvPolynomialEquiv k Unit).trans
      (Finsupp.uniqueLinearEquiv _ _ ()))
  have hX : e (CommRingCat.KaehlerDifferential.d (X ())) = 1 := by
    refine (congrArg ((KaehlerDifferential.mvPolynomialEquiv k Unit).trans
      (Finsupp.uniqueLinearEquiv _ _ ())) (he₀ _)).trans ?_
    simp [KaehlerDifferential.mvPolynomialEquiv]
  have he : ∀ p, e.symm p = p • CommRingCat.KaehlerDifferential.d (X ()) := fun p => by
    apply e.injective
    rw [e.apply_symm_apply, map_smul, hX, smul_eq_mul, mul_one]
  have := isIso_kaehlerToSections_top φ
  obtain ⟨eω, heω⟩ := exists_canonicalDifferential_specToSections φ
  have hbij : Function.Bijective (fun p : MvPolynomial Unit k =>
      specToSections (⊤ : (Spec (CommRingCat.of (MvPolynomial Unit k))).Opens) p •
        canonicalDifferential (AffineLine.toBase k) ⊤ (coordinate k)) := by
    have : (fun p : MvPolynomial Unit k =>
        specToSections (⊤ : (Spec (CommRingCat.of (MvPolynomial Unit k))).Opens) p •
          canonicalDifferential (AffineLine.toBase k) ⊤ (coordinate k)) =
        fun p => eω.hom.app ⊤ (kaehlerToSections φ ⊤ (e.symm p)) := funext fun p => by
      rw [he, heω ⊤ (X ())]
      exact ((congrArg (eω.hom.app ⊤) ((kaehlerToSections φ ⊤).hom.map_smul p _)).trans
        (Modules.Hom.app_smul eω.hom (specToSections ⊤ p) _)).symm
    rw [this]
    exact ((ConcreteCategory.bijective_of_isIso (eω.hom.app ⊤)).comp
      (ConcreteCategory.bijective_of_isIso (kaehlerToSections φ ⊤))).comp e.symm.bijective
  have hsur : Function.Surjective
      (specToSections (⊤ : (Spec (CommRingCat.of (MvPolynomial Unit k))).Opens)) := fun a =>
    ⟨(ΓSpecIso _).hom a, by simp [specToSections]⟩
  refine ⟨fun a b hab => ?_, fun s => ?_⟩
  · obtain ⟨a, rfl⟩ := hsur a
    obtain ⟨b, rfl⟩ := hsur b
    exact congrArg _ (hbij.1 hab)
  · obtain ⟨p, hp⟩ := hbij.2 s
    exact ⟨_, hp⟩

/-- The differential of the coordinate is not zero. -/
theorem canonicalDifferential_coordinate_ne_zero [Nontrivial k] :
    canonicalDifferential (AffineLine.toBase k) ⊤ (coordinate k) ≠ 0 := fun h => by
  have hinj := (bijective_smul_canonicalDifferential_coordinate k).1
  have : (0 : Γ(Spec (CommRingCat.of (MvPolynomial Unit k)), ⊤)) = 1 := hinj (by
    change (0 : Γ(Spec (CommRingCat.of (MvPolynomial Unit k)), ⊤)) •
      canonicalDifferential (AffineLine.toBase k) ⊤ (coordinate k) =
        (1 : Γ(Spec (CommRingCat.of (MvPolynomial Unit k)), ⊤)) •
          canonicalDifferential (AffineLine.toBase k) ⊤ (coordinate k)
    rw [h, smul_zero, smul_zero])
  have h' := congrArg (ΓSpecIso (CommRingCat.of (MvPolynomial Unit k))).hom this
  simp at h'

/-- Constants have differential zero. -/
theorem canonicalDifferential_constant (c : k) :
    canonicalDifferential (AffineLine.toBase k) ⊤
      (specToSections ⊤ (algebraMap k (MvPolynomial Unit k) c)) = 0 := by
  obtain ⟨eω, heω⟩ := exists_canonicalDifferential_specToSections
    (CommRingCat.ofHom (algebraMap k (MvPolynomial Unit k)))
  rw [heω ⊤]
  exact (congrArg (eω.hom.app ⊤) ((congrArg _ ((CommRingCat.KaehlerDifferential.D
    (CommRingCat.ofHom (algebraMap k (MvPolynomial Unit k)))).d_map c)).trans
      (map_zero _))).trans (map_zero _)

end AffineLine

/-- The Leibniz rule. -/
theorem canonicalDifferential_mul {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)
    [SmoothOfRelativeDimension 1 f] (U : X.Opens) (a b : Γ(X, U)) :
    canonicalDifferential f U (a * b) =
      a • canonicalDifferential f U b + b • canonicalDifferential f U a :=
  f.relativeDifferentialsSheafDerivation.d_mul a b

/-- Where `b` is the inverse of `a` one has `db = -b² da`. -/
theorem canonicalDifferential_of_mul_eq_one {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] {U : X.Opens} {a b : Γ(X, U)}
    (h : a * b = 1) : canonicalDifferential f U b = -(b ^ 2 • canonicalDifferential f U a) :=
  FurtherNotions.canonicalDifferential_eq_neg_sq_smul f h

/-- The differential commutes with restriction. -/
theorem canonicalDifferential_restrict {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)
    [SmoothOfRelativeDimension 1 f] {U V : X.Opens} (i : V ⟶ U) (a : Γ(X, U)) :
    canonicalDifferential f V (X.presheaf.map i.op a) =
      (canonicalBundle f).presheaf.map i.op (canonicalDifferential f U a) :=
  f.relativeDifferentialsSheafDerivation.d_map i.op a

/-- On a smooth curve over a field the canonical bundle is a line bundle. -/
theorem isLocallyFreeOfRank_one_canonicalBundle {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] :
    Modules.IsLocallyFreeOfRank 1 (canonicalBundle f) :=
  ClassicalLanglands.CurveBridge.isLocallyFreeOfRank_one_canonicalBundle f

section Complete

open Module Modules ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]

/-- A smooth projective curve of genus `g` has `g` independent global differentials. -/
theorem finrank_cohomology_zero :
    finrank k (cohomologyModule f (canonicalBundle f) 0) =
      finrank k (cohomologyModule f (structureModule X) 1) := by
  have := StatementNotions.isIntegral_of_curve f
  have := StatementNotions.isLocallyNoetherian_of_curve f
  obtain ⟨e⟩ := CurveBridge.nonempty_cohomology_zero_canonicalBundle_equiv f
  rw [e.finrank_eq, Subspace.dual_finrank_eq]

/-- The first cohomology of the canonical bundle of a smooth projective curve is a line. -/
theorem finrank_cohomology_one : finrank k (cohomologyModule f (canonicalBundle f) 1) = 1 := by
  have := StatementNotions.isIntegral_of_curve f
  have := StatementNotions.isLocallyNoetherian_of_curve f
  obtain ⟨t, -⟩ := CurveBridge.exists_trace_isPerfPair_cup f
  rw [t.finrank_eq, finrank_self]

/-- The canonical bundle of a smooth projective curve of genus `g` has degree `2g - 2`. -/
theorem hasLineDegree : (canonicalBundle f).HasLineDegree f
    (2 * finrank k (cohomologyModule f (structureModule X) 1) - 2) :=
  have := StatementNotions.isIntegral_of_curve f
  have := StatementNotions.isLocallyNoetherian_of_curve f
  CurveBridge.hasLineDegree_canonicalBundle f

end Complete

section ProjectiveLine

variable (k : Type u) [Field k]

/-- The canonical bundle of the projective line is `𝒪(-2)`. -/
theorem nonempty_projectiveLine_iso : Nonempty (canonicalBundle (projectiveLine k).hom ≅
    Modules.dual ((projectiveSpaceChartData 1 k).twist 2)) :=
  FurtherNotions.nonempty_canonicalBundle_projectiveLine_iso k

variable [IsAlgClosed k] [CharZero k]

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom

/-- The canonical bundle of the projective line has degree `-2`. -/
theorem hasLineDegree_projectiveLine :
    (canonicalBundle (projectiveLine k).hom).HasLineDegree (projectiveLine k).hom (-2) :=
  projectiveLine.hasLineDegree_canonicalBundle k

/-- The projective line has no global differential but zero. -/
theorem subsingleton_projectiveLine_sections :
    Subsingleton Γ(canonicalBundle (projectiveLine k).hom, ⊤) :=
  projectiveLine.subsingleton_canonicalBundle_sections k

/-- The canonical bundle of the projective line is not the structure sheaf. -/
theorem isEmpty_projectiveLine_iso : IsEmpty (canonicalBundle (projectiveLine k).hom ≅
    Modules.structureModule (projectiveLine k).left) :=
  projectiveLine.isEmpty_canonicalBundle_iso k

end ProjectiveLine

end AlgebraicGeometry.Scheme.CanonicalBundleSanity

end
