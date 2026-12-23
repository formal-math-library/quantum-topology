import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ClassicalChartEdges
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSystem
import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Basic

/-!
# Affine loci among the classical points, read on the chart system

An affine set of classical points has the functions at its initial point, restricting to each of
its points compatibly with the maps between them, and a chart meets it in an open of the spectrum
of these functions.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.exists_open_schemePoints`: a chart read from any point.
* `DerivedGeometry.PerfectStacks.exists_origin_of_isAffineSubprestack`: the functions on a locus.
* `DerivedGeometry.PerfectStacks.exists_classicalLocus_origin`: the same on the chart system.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace DerivedGeometry.PerfectStacks

open Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Prestack k}

/-- The points of a chart among those with a map from a dg point are cut out by an open of the
spectrum of the functions at that point. -/
theorem exists_open_schemePoints (x : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (b : AffineChart X) :
    ∃ W : TopologicalSpace.Opens (PrimeSpectrum (schemeRing x)),
      ∀ (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge x.1.1 y.1.1),
        y ∈ schemePoints b ↔ Set.range (PrimeSpectrum.comap (edgeRes e)) ⊆ W := by
  obtain ⟨hQ, -, -⟩ := exists_open_of_chart b
  obtain ⟨W, hW⟩ := hQ x.1.1
  let i : schemeRing x ≃+* pointRing (animatedAlgebras.piZero k) X.proj x.1.1 :=
    (dgPoints.piZeroEquiv x).toRingEquiv
  refine ⟨⟨PrimeSpectrum.comap i.symm.toRingHom ⁻¹' W,
    W.2.preimage (PrimeSpectrum.continuous_comap _)⟩, fun y e => ?_⟩
  let j : schemeRing y ≃+* pointRing (animatedAlgebras.piZero k) X.proj y.1.1 :=
    (dgPoints.piZeroEquiv y).toRingEquiv
  let m := (pointMap (animatedAlgebras.piZero k) X.proj e).hom.toRingHom
  have h : ∀ t, j (edgeRes e t) = m (i t) := fun t => by
    rw [edgeRes_apply]
    exact (dgPoints.piZeroEquiv y).apply_symm_apply _
  exact (hW _ e).trans (range_comap_subset_iff i j m _ h W)

/-- Restriction along the sides of a triangle of points composes. -/
theorem edgeRes_compStruct {x y z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    {e : SSet.Edge x.1.1 y.1.1} {g : SSet.Edge y.1.1 z.1.1} {e' : SSet.Edge x.1.1 z.1.1}
    (σ : SSet.Edge.CompStruct e g e') : (edgeRes g).comp (edgeRes e) = edgeRes e' := by
  ext t
  rw [RingHom.comp_apply, edgeRes_apply, edgeRes_apply, edgeRes_apply,
    ← pointMap_compStruct (animatedAlgebras.piZero k) X.proj σ, AlgEquiv.apply_symm_apply]
  rfl

/-- The map to the points from the classical dg points. -/
abbrev classicalToPoints : (classicalDGPoints X : SSet.{u + 1}) ⟶ X.points :=
  (classicalDGPoints X).ι ≫ (dgPoints X).ι ≫ fst _ _

/-- **The functions on an affine locus of classical points**: a ring restricting to the points of
the locus, compatibly along the edges of classical points, in whose spectrum each chart cuts out
an open. -/
theorem exists_origin_of_isAffineSubprestack
    {P : Set ((classicalDGPoints X : SSet.{u + 1}) _⦋0⦌)} (hP : IsAffineSubprestack P) :
    ∃ (o : CommRingCat.{u}) (res : ∀ y, y ∈ P → (o →+* schemeRing y.1)),
      (∀ z y (hz : z ∈ P) (hy : y ∈ P) (E : SSet.Edge z y),
        (edgeRes (E.map classicalToPoints)).comp (res z hz) = res y hy) ∧
      ∀ a : AffineChart X, ∃ W : TopologicalSpace.Opens (PrimeSpectrum o), ∀ y (hy : y ∈ P),
        y.1 ∈ schemePoints a ↔ Set.range (PrimeSpectrum.comap (res y hy)) ⊆ W := by
  obtain ⟨x, hx⟩ := hP
  let ι := (InfinityCat.fullSubcomplex (classicalDGPoints X : SSet.{u + 1}) P).ι
  have he : ∀ y (hy : y ∈ P),
      Nonempty (SSet.Edge x ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩) :=
    fun y hy => hx.nonempty_edge _
  let e := fun y hy => (he y hy).some
  refine ⟨schemeRing x.1.1, fun y hy => edgeRes ((e y hy).map (ι ≫ classicalToPoints)),
    fun z y hz hy E => ?_, fun a => ?_⟩
  · let E' : SSet.Edge
        (X := (InfinityCat.fullSubcomplex (classicalDGPoints X : SSet.{u + 1}) P : SSet.{u + 1}))
        ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩ ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩ :=
      SSet.Edge.mk ⟨E.edge, mem_fullSubcomplex_of_edge E hz hy⟩ (Subtype.ext E.src_eq)
        (Subtype.ext E.tgt_eq)
    obtain ⟨σ⟩ := hx.nonempty_compStruct (e z hz) E' (e y hy)
    exact edgeRes_compStruct (σ.map (ι ≫ classicalToPoints))
  · obtain ⟨W, hW⟩ := exists_open_schemePoints x.1.1 a
    exact ⟨W, fun y hy => hW y.1 _⟩

/-- A classical dg point as a vertex of the classical dg points. -/
abbrev classicalVertex (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (hy : y ∈ classicalPoints X) :
    (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌ :=
  ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩

/-- A set of classical dg points among the points of the chart system. -/
def classicalLocus (P : Set ((classicalDGPoints X : SSet.{u + 1}) _⦋0⦌)) :
    Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌) :=
  {y | ∃ hy : y ∈ classicalPoints X, classicalVertex y hy ∈ P}

variable (hT : InfinityCat.IsEquivalence (toAnimated k)) (hdiag : HasAffineDiagonal X.proj)

/-- Sets holding the classical dg points with values in fields hold those of the chart system. -/
theorem exists_mem_classicalLocus {ι : Sort*}
    {P : ι → Set ((classicalDGPoints X : SSet.{u + 1}) _⦋0⦌)}
    (h : ∀ y, IsField (algebraOf ((classicalDGPoints.algebra X).app _ y)).1.zeroHomology →
      ∃ j, y ∈ P j) :
    ∀ y ∈ (schemeChartSystem hT hdiag).fieldPoints, ∃ j, y ∈ classicalLocus (P j) :=
  fun y hy => (h (classicalVertex y hy.1) hy.2).imp fun _ hj => ⟨hy.1, hj⟩

/-- **An affine locus on the chart system**: its functions restrict to its points compatibly with
the maps over a chart, and each chart cuts out an open of their spectrum. -/
theorem exists_classicalLocus_origin
    {P : Set ((classicalDGPoints X : SSet.{u + 1}) _⦋0⦌)} (hP : IsAffineSubprestack P) :
    ∃ (o : CommRingCat.{u})
      (res : ∀ y : (schemeChartSystem hT hdiag).Point, y ∈ classicalLocus P →
        (o →+* (schemeChartSystem hT hdiag).ring y)),
      (∀ a z y (hz : z ∈ (schemeChartSystem hT hdiag).points a)
        (hy : y ∈ (schemeChartSystem hT hdiag).points a) (hzj : z ∈ classicalLocus P)
        (hyj : y ∈ classicalLocus P)
        (φ : (schemeChartSystem hT hdiag).ring z →+* (schemeChartSystem hT hdiag).ring y),
        φ.comp ((schemeChartSystem hT hdiag).res a z hz) =
            (schemeChartSystem hT hdiag).res a y hy →
          φ.comp (res z hzj) = res y hyj) ∧
      ∀ a, ∃ W : TopologicalSpace.Opens (PrimeSpectrum o), ∀ y (hy : y ∈ classicalLocus P),
        y ∈ (schemeChartSystem hT hdiag).points a ↔
          Set.range (PrimeSpectrum.comap (res y hy)) ⊆ W := by
  obtain ⟨o, res, hres, hW⟩ := exists_origin_of_isAffineSubprestack hP
  refine ⟨o, fun y hy => res (classicalVertex y hy.1) hy.2,
    fun a z y hz hy hzj hyj φ hφ => ?_, fun a => ?_⟩
  · dsimp only [schemeChartSystem] at hz hy φ hφ
    obtain ⟨E, rfl⟩ := exists_classical_edge_edgeRes_eq hT a (z := classicalVertex z hzj.1)
      (y := classicalVertex y hyj.1) hz hy φ hφ
    rw [show (E.map (classicalDGPoints X).ι).map ((dgPoints X).ι ≫ fst _ _) =
      E.map classicalToPoints from SSet.Edge.ext rfl]
    exact hres _ _ hzj.2 hyj.2 E
  · obtain ⟨W, hW⟩ := hW a
    exact ⟨W, fun y hy => hW _ hy.2⟩

end DerivedGeometry.PerfectStacks

end
