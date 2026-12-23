import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineOpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Smoothness of an underlying scheme, read at the affine opens

When a scheme underlies a prestack with a cover by affine opens, the affine opens of the prestack
give affine opens that cover the scheme.  So the scheme is smooth exactly when `π₀` of the algebra
of every affine open is a smooth algebra.

## Main results

* `DerivedGeometry.Prestack.exists_openImmersion_mem_range_of_points`
* `DerivedGeometry.Prestack.smooth_iff_forall_isAffineOpenPoint`
* `DerivedGeometry.Prestack.of_affineOpenPoints`, with
  `DerivedGeometry.Prestack.smooth_of_affineOpenPoints`: local properties are read on a cover
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Z : Prestack k}
  {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀}

/-- Affine opens of a prestack give affine opens of an underlying scheme. -/
theorem exists_openImmersion_of_isAffineOpenPoint (he : IsUnderlyingScheme Z.obj X₀ e)
    (y : Z.points _⦋0⦌) (hy : IsAffineOpenPoint Z y) :
    ∃ F : (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) Z.proj y)) ⟶ X₀, IsOpenImmersion F.left := by
  obtain ⟨q, -, hopen⟩ := exists_openImmersion_of_isUnderlyingScheme he
  obtain ⟨P, hP, hyP, hinit⟩ := hy
  obtain ⟨F, hF, -⟩ := hopen P y ((vertex_mem_fullSubcomplex_iff y).1 hyP) hP hinit
  exact ⟨F, hF⟩

/-- An affine scheme over the ground ring is smooth exactly when its algebra is. -/
theorem smooth_left_comp_hom_iff {A : CommAlgCat.{u} k}
    (F : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X₀) :
    Smooth (F.left ≫ X₀.hom) ↔ Algebra.Smooth k A := by
  rw [Over.w F]
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k A))) ↔ _
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).trans RingHom.smooth_algebraMap

/-- Affine open points with an edge to every point with values in a field cover an underlying
scheme. -/
theorem exists_openImmersion_mem_range_of_points (he : IsUnderlyingScheme Z.obj X₀ e) {ι : Sort*}
    {c : ι → Z.points _⦋0⦌} (hc : ∀ i, IsAffineOpenPoint Z (c i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (SSet.Edge (c i) x)) (x : X₀.left) :
    ∃ i, ∃ F : (algSpec (CommRingCat.of k)).obj
        (op (pointRing (animatedAlgebras.piZero k) Z.proj (c i))) ⟶ X₀,
      IsOpenImmersion F.left ∧ x ∈ Set.range F.left := by
  obtain ⟨q, hsurj, hopen⟩ := exists_openImmersion_of_isUnderlyingScheme he
  obtain ⟨alg, s, hs⟩ := Scheme.exists_point_left_eq (Z := X₀) (X₀.left.fromSpecResidueField x)
  obtain ⟨v, j, hj⟩ := hsurj _ s
  have hfield : IsField (pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v)) :=
    MulEquiv.isField (Field.toIsField (X₀.left.residueField x))
      (CommAlgCat.algEquivOfIso j).toRingEquiv.toMulEquiv
  obtain ⟨i, ⟨a⟩⟩ := hcov _ hfield
  obtain ⟨P, hP, hyP, hinit⟩ := hc i
  obtain ⟨F, hF, hmem⟩ := hopen P (c i) ((vertex_mem_fullSubcomplex_iff _).1 hyP) hP hinit
  obtain ⟨g, hg⟩ := (hmem v).1
    (hP.mem_of_edge a ((vertex_mem_fullSubcomplex_iff _).1 hyP))
  refine ⟨i, F, hF, ?_⟩
  obtain ⟨z⟩ : Nonempty (AlgebraicGeometry.Spec (X₀.left.residueField x)) := inferInstance
  refine ⟨((algSpec (CommRingCat.of k)).map (g ≫ j.hom).op).left z, ?_⟩
  have hsF : (algSpec (CommRingCat.of k)).map (g ≫ j.hom).op ≫ F = s := by
    rw [op_comp, Functor.map_comp, Category.assoc, hg, hj]
  refine ((congrArg (fun m => m.left z) hsF).trans (congrArg (fun m => m z) hs)).trans ?_
  exact Scheme.fromSpecResidueField_apply x z

/-- **A local property of an underlying scheme is read at affine opens that cover.** -/
theorem of_affineOpenPoints {Q : MorphismProperty Scheme.{u}}
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} [HasRingHomProperty Q P]
    (he : IsUnderlyingScheme Z.obj X₀ e) {ι : Sort*} {c : ι → Z.points _⦋0⦌}
    (hc : ∀ i, IsAffineOpenPoint Z (c i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (SSet.Edge (c i) x))
    (h : ∀ i, P (algebraMap k (pointRing (animatedAlgebras.piZero k) Z.proj (c i)))) :
    Q X₀.hom := by
  choose i F hFo hx using exists_openImmersion_mem_range_of_points he hc hcov
  let 𝒰 : X₀.left.OpenCover :=
    { I₀ := X₀.left
      X := fun x => AlgebraicGeometry.Spec
        (CommRingCat.of (pointRing (animatedAlgebras.piZero k) Z.proj (c (i x))))
      f := fun x => (F x).left
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun x => ⟨x, hx x⟩, hFo⟩ }
  have : IsZariskiLocalAtSource Q := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (P := Q) 𝒰 fun x => ?_
  change Q ((F x).left ≫ X₀.hom)
  rw [Over.w (F x)]
  exact (HasRingHomProperty.Spec_iff (P := Q)).2 (h (i x))

/-- **An underlying scheme is smooth when `π₀` is smooth at affine opens that cover.** -/
theorem smooth_of_affineOpenPoints (he : IsUnderlyingScheme Z.obj X₀ e) {ι : Sort*}
    {c : ι → Z.points _⦋0⦌} (hc : ∀ i, IsAffineOpenPoint Z (c i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (SSet.Edge (c i) x))
    (h : ∀ i, Algebra.Smooth k (pointRing (animatedAlgebras.piZero k) Z.proj (c i))) :
    Smooth X₀.hom :=
  of_affineOpenPoints (Q := @Smooth) he hc hcov fun i => RingHom.smooth_algebraMap.2 (h i)

/-- **An underlying scheme is smooth exactly when `π₀` of every affine open is smooth.** -/
theorem smooth_iff_forall_isAffineOpenPoint (he : IsUnderlyingScheme Z.obj X₀ e)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Z.proj) :
    Smooth X₀.hom ↔ ∀ y, IsAffineOpenPoint Z y →
      Algebra.Smooth k (pointRing (animatedAlgebras.piZero k) Z.proj y) := by
  refine ⟨fun hX y hy => ?_, fun h => smooth_of_affineOpenPoints he (c := fun y : { y //
    IsAffineOpenPoint Z y } => y.1) (fun y => y.2) (fun x hx => ?_) fun y => h _ y.2⟩
  · obtain ⟨F, hFo⟩ := exists_openImmersion_of_isAffineOpenPoint he y hy
    exact (smooth_left_comp_hom_iff F).1 inferInstance
  · obtain ⟨n, P, hP, hPcov⟩ := hcov
    obtain ⟨i, hi⟩ := hPcov x hx
    obtain ⟨⟨y, hy⟩, hinit⟩ := (hP i).2
    obtain ⟨a⟩ := hinit.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hi⟩
    exact ⟨⟨y, P i, (hP i).1, hy, hinit⟩, ⟨a.map (InfinityCat.fullSubcomplex Z.points (P i)).ι⟩⟩

end DerivedGeometry.Prestack

end
