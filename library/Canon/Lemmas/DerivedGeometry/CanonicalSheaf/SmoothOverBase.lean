import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.DerivedGeometry.SmoothStack
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.SmoothScheme
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.Charts
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Localisation

/-!
# Smooth derived schemes are the classical smooth schemes

An animated algebra is smooth over the ground ring, that is flat over it with smooth `π₀`, exactly
when it is discrete with smooth `π₀`.  So a derived scheme whose affine opens are smooth of
relative dimension `d` over the ground field is the same as a classical one whose underlying scheme
is smooth of relative dimension `d`.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, chapter 2, 2.1 and 3.3.

## Main results

* `DerivedGeometry.animatedAlgebras.isSmoothOverBase_iff`
* `DerivedGeometry.Prestack.isSmoothOfDimension_iff_isSmoothOverBase`
* `DerivedGeometry.Prestack.isSmoothOfDimension_iff_isClassical`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

/-- An animated algebra is smooth over the ground ring exactly when it is discrete with smooth
`π₀`. -/
theorem animatedAlgebras.isSmoothOverBase_iff {k : Type u} [CommRing k]
    (A : (animatedAlgebras k) _⦋0⦌) :
    IsSmoothOverBase A ↔ IsTruncated 0 A ∧ Algebra.Smooth k (pointRing (piZero k) (𝟙 _) A) := by
  have := animatedAlgebras.quasicategory k
  have hiso (R : CommAlgCat.{u} k) (e : Edge (discreteVertex R) A) (he : IsInvertibleEdge e) :
      Nonempty (R ≃ₐ[k] pointRing (piZero k) (𝟙 _) A) := by
    have : IsIso (pointMap (piZero k) (𝟙 _) e) := isIso_homEquiv_of_isInvertibleEdge (he.map _)
    exact ⟨CommAlgCat.algEquivOfIso
      ((discreteRingIso R).symm ≪≫ asIso (pointMap (piZero k) (𝟙 _) e))⟩
  constructor
  · intro h
    obtain ⟨R, e, he, hR⟩ := exists_edge_ofAlgebraFunctor_of_isSmoothOverBase h
    obtain ⟨i⟩ := hiso R e he
    exact ⟨(isTruncated_iff_of_isInvertibleEdge e he).1 (isTruncated_discreteVertex R),
      Algebra.Smooth.of_equiv i⟩
  · rintro ⟨ht, hs⟩
    obtain ⟨R, e, he⟩ := exists_edge_ofAlgebraFunctor_of_isTruncated ht
    obtain ⟨i⟩ := hiso R e he
    have hR : Algebra.Smooth k R := Algebra.Smooth.of_equiv i.symm
    let φ : CommAlgCat.of k k ⟶ R := CommAlgCat.ofHom (Algebra.ofId k R)
    have hφ : IsSmooth (discreteEdge φ).edge :=
      isSmooth_discreteEdge (φ := φ) (RingHom.smooth_algebraMap.2 hR)
    obtain ⟨e₁, he₁⟩ := TwoCells.exists_homMk_eq
      (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
        (discreteEdge φ).toTruncated ≫ Truncated.HomotopyCategory.homMk e.toTruncated)
    obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (discreteEdge φ) e e₁).2 he₁.symm
    exact ⟨e₁, IsSmooth.comp t hφ (isSmooth_of_isInvertibleEdge _ he)⟩

namespace Prestack

/-- A smooth scheme of pure dimension `d` is a derived stack covered by affine opens that are
smooth over the ground ring, with `π₀` of relative dimension `d`. -/
theorem isSmoothOfDimension_iff_isSmoothOverBase {k : Type u} [CommRing k] {Z : Prestack k}
    {d : ℕ} :
    IsSmoothOfDimension Z d ↔ IsDerivedStack Z.obj ∧ HasAffineOpenCover Z ∧
      ∀ y, IsAffineOpenPoint Z y →
      animatedAlgebras.IsSmoothOverBase (Z.proj.app _ y) ∧
        SmoothOfRelativeDimension d (AlgebraicGeometry.Spec.map (CommRingCat.ofHom
          (algebraMap k (pointRing (animatedAlgebras.piZero k) Z.proj y)))) := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun y _ =>
    and_congr_left fun hd => ?_
  refine ⟨fun h => (animatedAlgebras.isSmoothOverBase_iff _).2 ⟨h, ?_⟩,
    fun h => ((animatedAlgebras.isSmoothOverBase_iff _).1 h).1⟩
  have : Smooth (AlgebraicGeometry.Spec.map (CommRingCat.ofHom
    (algebraMap k (pointRing (animatedAlgebras.piZero k) Z.proj y)))) := hd.smooth
  exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 this)

/-- **A derived scheme almost of finite type is smooth of pure dimension `d` exactly when it is
classical with an underlying scheme that is so.** -/
theorem isSmoothOfDimension_iff_isClassical {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
    (hZ : IsSchemeAlmostFiniteType Z) {d : ℕ} :
    IsSmoothOfDimension Z d ↔ IsClassical Z ∧
      ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
        (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀),
          IsUnderlyingScheme Z.obj X₀ e ∧ SmoothOfRelativeDimension d X₀.hom := by
  refine ⟨fun ⟨_, hcov, h⟩ => ⟨?_, ?_⟩, fun ⟨hc, X₀, e, he, hd⟩ =>
    isSmoothOfDimension_of_isUnderlyingScheme hZ.1.1 (.of_finite hZ.1.2) hc.isTruncated he hd⟩
  · exact isUniversalMapTo_classicalPointsInclusion_of_cover
      (ι := {y // IsAffineOpenPoint Z y}) hZ.1.1 (fun y => y.2)
      (fun x hx => (hcov x hx).elim fun y hy => ⟨⟨y, hy.1⟩, hy.2⟩) fun y => (h _ y.2).1
  · obtain ⟨X₀, e, he, -⟩ := hZ.2.2
    refine ⟨X₀, e, he, of_affineOpenPoints (Q := @SmoothOfRelativeDimension d) he
      (c := fun y : {y // IsAffineOpenPoint Z y} => y.1) (fun y => y.2)
      (fun x hx => (hcov x hx).elim fun y hy => ⟨⟨y, hy.1⟩, hy.2⟩) fun y => ?_⟩
    exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).1 (h _ y.2).2

end Prestack

end DerivedGeometry

end
