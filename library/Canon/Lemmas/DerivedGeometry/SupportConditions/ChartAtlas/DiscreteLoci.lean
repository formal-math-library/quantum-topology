import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints

/-!
# Loci of invertibility at points over discrete algebras

Points without higher homotopy are equivalent to points over discrete algebras.  When a point
over a discrete algebra corepresents a left fibration, its push along a universal inversion of an
element corepresents the part where that element becomes invertible.

## Main results

* `DerivedGeometry.exists_discretePoint_of_isTruncated`: truncated points.
* `DerivedGeometry.InvertsUniversally.of_isLocalization`: localisations invert universally.
* `DerivedGeometry.DiscretePoint.exists_isStronglyInitial_unitLocus`: the locus of an element.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A localisation at one element inverts it universally. -/
theorem InvertsUniversally.of_isLocalization {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (r : R)
    (h : letI := φ.hom.toRingHom.toAlgebra; IsLocalization.Away r S) :
    InvertsUniversally φ r :=
  existsUnique_of_isLocalization_away φ.hom h (𝟙 R) (𝟙 S) φ
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- An isomorphism of algebras detects units. -/
theorem isUnit_hom_iff {R S : CommAlgCat.{u} k} (κ : R ≅ S) (v : R) :
    IsUnit (κ.hom.hom v) ↔ IsUnit v :=
  ⟨fun h ↦ by
    have h' := h.map κ.inv.hom
    rwa [← AlgHom.comp_apply, ← CommAlgCat.hom_comp, κ.hom_inv_id] at h',
    fun h ↦ h.map κ.hom.hom⟩

/-- An isomorphism of algebras followed by its inverse, read on elements. -/
private theorem inv_hom_apply {R S : CommAlgCat.{u} k} (κ : R ≅ S) (v : R) :
    κ.inv.hom (κ.hom.hom v) = v :=
  congrArg (fun F : R ⟶ R ↦ F.hom v) κ.hom_inv_id

/-- A composite of three maps of algebras, read on elements. -/
private theorem comp_apply₃ {R A B S : CommAlgCat.{u} k} (a : R ⟶ A) (m : A ⟶ B) (b : B ⟶ S)
    (r : R) : b.hom (m.hom (a.hom r)) = (a ≫ m ≫ b).hom r :=
  rfl

variable {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- A point without homotopy in positive degrees has an invertible edge to a point over a discrete
algebra. -/
theorem exists_discretePoint_of_isTruncated (hp : leftFibrations p) (y : P _⦋0⦌)
    (hy : animatedAlgebras.IsTruncated 0 (p.app _ y)) :
    ∃ (z : DiscretePoint p) (e : Edge y z.pt), IsInvertibleEdge e := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨R, d, hd⟩ := exists_edge_ofAlgebraFunctor_of_isTruncated hy
  obtain ⟨d', hd', -⟩ := exists_inverse_edge hd
  obtain ⟨z, e, hz, he⟩ := hp.exists_edge_lift y d'
  refine ⟨⟨z, R, hz⟩, e, ?_⟩
  have := hp.innerFibration
  have := quasicategory_of_innerFibration p
  have h : InfinityCat.IsInvertibleEdge (e.map p) :=
    isInvertibleEdge_of_edge_eq (f := d') he.symm hd'
  exact (isInvertibleEdge_iff_edge e).2
    (hp.isInvertibleEdge_of_map ((isInvertibleEdge_iff_edge _).1 h))

namespace DiscretePoint

/-- The map of an edge, unfolded. -/
private theorem hom_def {x y : DiscretePoint p} (e : Edge x.pt y.pt) :
    hom e = x.ringIso.inv ≫ pointMap (animatedAlgebras.piZero k) p e ≫ y.ringIso.hom := by
  rw [hom]

/-- The map on `π₀` of an edge takes an element to its image under the map of algebras. -/
theorem ringIso_hom_pointMap {x y : DiscretePoint p} (e : Edge x.pt y.pt) (r : x.R) :
    y.ringIso.hom.hom ((pointMap (animatedAlgebras.piZero k) p e).hom (x.ringIso.inv.hom r)) =
      (hom e).hom r := by
  rw [hom_def]
  with_reducible
    exact @comp_apply₃ k _ x.R (pointRing (animatedAlgebras.piZero k) p x.pt)
      (pointRing (animatedAlgebras.piZero k) p y.pt) y.R x.ringIso.inv
      (pointMap (animatedAlgebras.piZero k) p e) y.ringIso.hom r

/-- The map of an edge at the image of an element of `π₀`. -/
theorem hom_apply_ringIso {x y : DiscretePoint p} (e : Edge x.pt y.pt)
    (v : pointRing (animatedAlgebras.piZero k) p x.pt) :
    (hom e).hom (x.ringIso.hom.hom v) =
      y.ringIso.hom.hom ((pointMap (animatedAlgebras.piZero k) p e).hom v) := by
  rw [← ringIso_hom_pointMap e]
  with_reducible
    rw [@inv_hom_apply k _ (pointRing (animatedAlgebras.piZero k) p x.pt) x.R x.ringIso v]

/-- An element becomes a unit along an edge when its image is one. -/
theorem isUnit_pointMap_iff {x y : DiscretePoint p} (e : Edge x.pt y.pt) (r : x.R) :
    IsUnit ((pointMap (animatedAlgebras.piZero k) p e).hom (x.ringIso.inv.hom r)) ↔
      IsUnit ((hom e).hom r) := by
  rw [← ringIso_hom_pointMap e r]
  exact (isUnit_hom_iff y.ringIso _).symm

/-- An edge with universally inverting map inverts universally on `π₀`. -/
theorem invertsUniversally_pointMap {x y : DiscretePoint p} (e : Edge x.pt y.pt) {r : x.R}
    (h : InvertsUniversally (hom e) r) :
    InvertsUniversally (pointMap (animatedAlgebras.piZero k) p e) (x.ringIso.inv.hom r) :=
  InvertsUniversally.of_square (κ := x.ringIso.inv) (κ' := y.ringIso.inv)
    (by rw [hom_def, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]) h

variable [Algebra ℚ k]

/-- An edge over a universally inverting map is coCartesian over `π₀`. -/
theorem isCoCartesianEdge_piZero (hT : InfinityCat.IsEquivalence (toAnimated k))
    {x y : DiscretePoint p} {e : Edge x.pt y.pt} {φ : x.R ⟶ y.R}
    (he : p.app _ e.edge = (discreteEdge φ).edge) {r : x.R} (h : InvertsUniversally φ r) :
    IsCoCartesianEdge (animatedAlgebras.piZero k) (p.app _ e.edge) :=
  he.symm ▸ isCoCartesianEdge_discreteEdge_localisation hT h

/-- **The locus where an element is invertible** is corepresented by the push of an initial point
along a universal inversion. -/
theorem exists_isStronglyInitial_unitLocus (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hp : leftFibrations p) {x y : DiscretePoint p} (hx : IsStronglyInitial x.pt)
    (e : Edge x.pt y.pt) {φ : x.R ⟶ y.R} (he : p.app _ e.edge = (discreteEdge φ).edge) {r : x.R}
    (h : InvertsUniversally φ r) :
    ∃ hy : y.pt ∈ (InfinityCat.fullSubcomplex P
        (unitPoints (animatedAlgebras.piZero k) p x.pt (x.ringIso.inv.hom r))).obj (op ⦋0⦌),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex P
        (unitPoints (animatedAlgebras.piZero k) p x.pt (x.ringIso.inv.hom r)) : SSet.{u + 1}))
          ⟨y.pt, hy⟩ := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration (animatedAlgebras.piZero k) := innerFibration_of_quasicategory_nerve _
  obtain ⟨hu, huniv⟩ := invertsUniversally_pointMap e ((hom_eq_of_edge he).symm ▸ h)
  exact DerivedGeometry.exists_isStronglyInitial_unitLocus _ hp hx e
    (isCoCartesianEdge_piZero hT he h) hu huniv

omit [Algebra ℚ k] in
/-- Membership in the locus of an element, read on one edge out of the initial point. -/
theorem mem_unitLocus_iff [Quasicategory P] {x z : DiscretePoint p} (hx : IsStronglyInitial x.pt)
    (e : Edge x.pt z.pt) (r : x.R) :
    z.pt ∈ unitPoints (animatedAlgebras.piZero k) p x.pt (x.ringIso.inv.hom r) ↔ IsUnit ((hom e).hom r) :=
  ⟨fun h ↦ (isUnit_pointMap_iff e r).1 (h e), fun h e' ↦ (isUnit_pointMap_iff e' r).2
    (hom_eq_of_isStronglyInitial hx e e' ▸ h)⟩

end DiscretePoint

end DerivedGeometry
