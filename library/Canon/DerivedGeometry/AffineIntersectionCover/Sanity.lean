import Canon.DerivedGeometry.AffineIntersectionCover
import Canon.DerivedGeometry.AffineIntersectionCover.Sanity.Witnesses
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineIntersections
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPlane
import Canon.Lemmas.FurtherNotions.DerivedSchemes.FormalLine

/-!
# Tests for covers with affine intersections

An affine prestack covers itself.  The punctured plane is not affine and is covered by the loci
where a coordinate is invertible, which meet in the locus where both are.  The bare union of two
affines, with no common point, has a finite affine open cover and none with affine intersections.

A derived stack with such a cover is a quasi-compact derived scheme, and quasi-compact derived
schemes with affine diagonal have such covers.  The plane with doubled origin is a quasi-compact
derived scheme without such a cover.  The formal line has none either: an affine part contains all
of its points over fields, but is not open.
-/

namespace DerivedGeometry.AffineIntersectionCoverTests

universe u

open CategoryTheory Simplicial DerivedGeometry.ZariskiOpenTests

variable {k : Type u} [CommRing k] (R : CommAlgCat.{u} k)

/-- An initial object of a category gives an initial point of the full subcomplex of all points. -/
theorem isAffineSubprestack_univ :
    IsAffineSubprestack (Set.univ : Set ((nerve (Under R)) _⦋0⦌)) := by
  refine ⟨⟨nerveEquiv.symm (Under.mk (𝟙 R)), fun _ => trivial⟩, fun n σ hσ => ?_⟩
  have h := (InfinityCat.StronglyInitialSanity.isStronglyInitial_nerve_iff
    (Under.mk (𝟙 R))).2 ⟨Under.mkIdInitial⟩
  obtain ⟨τ, hτ⟩ := h n (σ ≫ (InfinityCat.fullSubcomplex _ Set.univ).ι)
    (congrArg Subtype.val hσ)
  refine ⟨SSet.Subcomplex.lift τ (fun _ x _ _ => trivial), ?_⟩
  rw [← cancel_mono (InfinityCat.fullSubcomplex (nerve (Under R)) Set.univ).ι, Category.assoc]
  exact hτ

/-- Example: an affine prestack covers itself with affine intersections. -/
theorem hasAffineIntersectionCover_spec : HasAffineIntersectionCover (𝟙 _) (spec R) := by
  refine ⟨1, fun _ => Set.univ, fun _ => ⟨isZariskiOpen_univ R, isAffineSubprestack_univ R⟩,
    fun _ _ => ?_, fun x _ => ⟨0, trivial⟩⟩
  rw [Set.inter_self]
  exact isAffineSubprestack_univ R

/-- Such a cover is in particular a finite affine open cover. -/
theorem hasFiniteAffineOpenCover_of_cover {B X : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
    {p : X ⟶ B} (hp : SSet.leftFibrations p) (h : HasAffineIntersectionCover π p) :
    HasFiniteAffineOpenCover π p := by
  obtain ⟨n, P, hP, -, hcov⟩ := h
  exact ⟨n, P, hP, hcov⟩

/-- The category of the algebra `ℚ` alone. -/
abbrev Single : Type 1 :=
  ObjectProperty.FullSubcategory fun A : CommAlgCat.{0} ℚ => A = CommAlgCat.of ℚ ℚ

/-- The algebra `ℚ`, as an object. -/
abbrev single : Single := ⟨CommAlgCat.of ℚ ℚ, rfl⟩

/-- Two points over `ℚ`, with nothing in common. -/
def twoPoints : nerve (Discrete (Fin 2) × Single) ⟶ nerve (CommAlgCat.{0} ℚ) :=
  nerveMap (CategoryTheory.Prod.snd _ _ ⋙ ObjectProperty.ι _)

/-- Non-example: of two points with nothing in common the intersection is empty, so it is not
corepresented. -/
theorem not_hasAffineIntersectionCover_twoPoints :
    ¬ HasAffineIntersectionCover (𝟙 (nerve (CommAlgCat.{0} ℚ))) twoPoints := by
  rintro ⟨n, P, hP, hint, hcov⟩
  obtain ⟨i, hi⟩ := hcov (nerveEquiv.symm (⟨0⟩, single)) (Field.toIsField ℚ)
  obtain ⟨j, hj⟩ := hcov (nerveEquiv.symm (⟨1⟩, single)) (Field.toIsField ℚ)
  have stay : ∀ {Q : Set ((nerve (Discrete (Fin 2) × Single)) _⦋0⦌)}
      (v : (InfinityCat.fullSubcomplex _ Q : SSet.{1}) _⦋0⦌), InfinityCat.IsStronglyInitial v →
      ∀ x ∈ Q, (nerveEquiv v.1).1.as = (nerveEquiv x).1.as := fun v hv x hx => by
    obtain ⟨e⟩ := InfinityCat.StronglyInitialSanity.nonempty_edge_of_isStronglyInitial hv
      ⟨x, fun w => by rw [Subsingleton.elim w (𝟙 _), op_id, Functor.map_id_apply]; exact hx⟩
    exact Discrete.eq_of_hom (nerve.homEquiv (e.map (InfinityCat.fullSubcomplex _ _).ι)).1
  obtain ⟨v, hv⟩ := (hP i).2
  obtain ⟨w, hw⟩ := (hP j).2
  obtain ⟨c, -⟩ := hint i j
  have hc := c.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at hc
  exact absurd (((stay v hv _ hi).symm.trans (stay v hv c.1 hc.1)).trans
    ((stay w hw c.1 hc.2).symm.trans (stay w hw _ hj)))
    (show (0 : Fin 2) ≠ 1 by decide)

/-! ### The punctured plane -/

section Plane

open MvPolynomial InfinityCat

/-- Example: the punctured plane is covered by the two loci where a coordinate is invertible,
which meet in the locus where both are. -/
theorem hasAffineIntersectionCover_puncturedPlane :
    HasAffineIntersectionCover (𝟙 _) puncturedPlane := by
  have h0 : IsAffineSubprestack (nerveVertices (inverts (X 0))) :=
    isAffineSubprestack_nerveVertices _ _ (isInitialChart _ awayFromOrigin_of_zero)
  have h1 : IsAffineSubprestack (nerveVertices (inverts (X 1))) :=
    isAffineSubprestack_nerveVertices _ _ (isInitialChart _ awayFromOrigin_of_one)
  have h01 : IsAffineSubprestack
      (nerveVertices (inverts (X 0)) ∩ nerveVertices (inverts (X 1))) := by
    rw [inverts_inter]
    exact isAffineSubprestack_nerveVertices _ _ (isInitialChart _ awayFromOrigin_of_mul)
  refine ⟨2, ![nerveVertices (inverts (X 0)), nerveVertices (inverts (X 1))],
    fun i => ?_, fun i j => ?_, fun x hx => ?_⟩
  · fin_cases i
    exacts [⟨isZariskiOpen_inverts _, h0⟩, ⟨isZariskiOpen_inverts _, h1⟩]
  · fin_cases i <;> fin_cases j
    · exact (Set.inter_self _).symm ▸ h0
    · exact h01
    · exact (Set.inter_comm _ _) ▸ h01
    · exact (Set.inter_self _).symm ▸ h1
  · obtain ⟨a, b, hab⟩ := (nerveEquiv x).property
    by_cases h : (nerveEquiv x).obj.hom.hom (X 0) = 0
    · rw [h, mul_zero, zero_add] at hab
      exact ⟨1, IsUnit.of_mul_eq_one_right _ hab⟩
    · obtain ⟨c, hc⟩ := hx.mul_inv_cancel h
      exact ⟨0, IsUnit.of_mul_eq_one _ hc⟩

/-- So the notion is wider than being affine. -/
theorem hasAffineIntersectionCover_and_not_affine :
    HasAffineIntersectionCover (𝟙 _) puncturedPlane ∧
      ¬ IsAffineSubprestack (Set.univ : Set ((nerve PlanePoint) _⦋0⦌)) :=
  ⟨hasAffineIntersectionCover_puncturedPlane, not_isAffineSubprestack_puncturedPlane⟩

end Plane

/-! ### Quasi-compact derived schemes -/

/-- A derived stack with such a cover is a quasi-compact derived scheme. -/
theorem isQuasiCompactScheme_of_cover {X : Prestack k} (hX : IsDerivedStack X.obj)
    (h : HasAffineIntersectionCover (animatedAlgebras.piZero k) X.proj) :
    X.IsQuasiCompactScheme :=
  ⟨hX, hasFiniteAffineOpenCover_of_cover X.property h⟩

/-- A quasi-compact derived scheme with affine diagonal has such a cover. -/
theorem hasAffineIntersectionCover_of_isDiagonalAffine {X : Prestack k}
    (hX : X.IsQuasiCompactScheme) (hd : X.IsDiagonalAffine) :
    HasAffineIntersectionCover (animatedAlgebras.piZero k) X.proj := by
  obtain ⟨-, n, P, hP, hcov⟩ := hX
  exact ⟨n, P, hP, fun i j => FurtherNotions.isAffineSubprestack_inter hd
    (fun _ _ e => (hP i).1.mem_of_edge e) (fun _ _ e => (hP j).1.mem_of_edge e) (hP i).2 (hP j).2,
    hcov⟩

/-- Non-example: the plane with doubled origin is a quasi-compact derived scheme, but in every cover
two of the affine opens meet in an open that is not affine. -/
theorem exists_isQuasiCompactScheme_not_hasAffineIntersectionCover :
    ∃ X : Prestack (MvPolynomial (Fin 2) ℚ), X.IsQuasiCompactScheme ∧
      ¬ HasAffineIntersectionCover (animatedAlgebras.piZero _) X.proj := by
  refine ⟨FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin,
    ⟨isDerivedStack_nerveElements_schemePoints _ (InfinityCat.areNaturallyEquivalent_refl _),
      FurtherNotions.hasFiniteAffineOpenCover_doubledPrestack _⟩, fun ⟨n, P, hP, hint, hcov⟩ => ?_⟩
  obtain ⟨i, j, h⟩ := FurtherNotions.exists_not_isAffineSubprestack_inter_doubledPlane hP hcov
  exact h (hint i j)

/-- Non-example: the origin of the formal line is an affine part that contains all points over
fields, but it is not open, and there is no such cover. -/
theorem exists_isAffineSubprestack_not_hasAffineIntersectionCover (k : Type u) [Field k] :
    ∃ X : Prestack k, IsDerivedStack X.obj ∧
      (∃ P : Set (X.points _⦋0⦌), IsAffineSubprestack P ∧
        ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → x ∈ P) ∧
      ¬ HasAffineIntersectionCover (animatedAlgebras.piZero k) X.proj :=
  ⟨FurtherNotions.formalLine k, FurtherNotions.isDerivedStack_formalLine,
    ⟨_, FurtherNotions.isAffineSubprestack_origin, FurtherNotions.mem_origin⟩,
    fun h => FurtherNotions.not_hasFiniteAffineOpenCover_formalLine
      (hasFiniteAffineOpenCover_of_cover (FurtherNotions.formalLine k).property h)⟩

end DerivedGeometry.AffineIntersectionCoverTests
