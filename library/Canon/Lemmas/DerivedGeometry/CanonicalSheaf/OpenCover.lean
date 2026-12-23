import Canon.DerivedGeometry.AffineOpenCover
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LocusCharts
import Canon.Lemmas.DerivedGeometry.OpensOfOpens
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen

/-!
# Affine covers of open subprestacks

## Main results

* `DerivedGeometry.Prestack.HasAffineOpenCover.subprestack`: open subprestacks of a prestack with a
  cover by affine opens have one too.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {P : Set (Y.points _⦋0⦌)}

/-- **Open subprestacks have affine covers**, by the basic opens that they contain. -/
theorem HasAffineOpenCover.subprestack (hY : HasAffineOpenCover Y)
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P) :
    HasAffineOpenCover (Y.subprestack fun _ _ e => hP.mem_of_edge e) := by
  intro x hx
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have : Quasicategory Y.points := (isEquivalence_dgPoints_fst hT Y).2.1
  have hxP : x.1 ∈ P := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2
  obtain ⟨y, hy, ⟨e⟩⟩ := hY x.1 hx
  obtain ⟨c, i, hi⟩ := exists_chart_of_isAffineOpenPoint hT hy
  obtain ⟨I⟩ := hi.nonempty_invStruct
  obtain ⟨g⟩ : Nonempty (Edge c.1.1.1 x.1) :=
    (exists_comp_edge (animatedAlgebras.piZero k) Y.proj I.inv e).nonempty
  -- a function on the chart that is invertible at the point and only in the open set
  obtain ⟨W, hW⟩ := hP c.1.1.1
  have hx' : IsField (pointRing (animatedAlgebras.piZero k) Y.proj x.1) := hx
  have := hx'.nontrivial
  obtain ⟨t⟩ : Nonempty (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj x.1)) :=
    inferInstance
  obtain ⟨_, ⟨r, rfl⟩, hr, hrW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      ((hW x.1 g).1 hxP ⟨t, rfl⟩) W.isOpen
  obtain ⟨a, rfl⟩ := c.piZeroEquiv.surjective r
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨z, -, -, hz⟩ := exists_basicOpen_chart hT c a
  have hzP : z.1.1.1 ∈ P := by
    obtain ⟨d, hd⟩ := (hz _).1 ⟨Edge.id _⟩
    exact (hW _ d).2 (((range_comap_subset_basicOpen_iff _ _).2 hd).trans hrW)
  let f := (pointMap (animatedAlgebras.piZero k) Y.proj g).hom.toRingHom
  have ht : Set.range (PrimeSpectrum.comap f) ⊆ {PrimeSpectrum.comap f t} := by
    let := hx'.toField
    rintro _ ⟨s, rfl⟩
    exact congrArg (PrimeSpectrum.comap f) (Subsingleton.elim s t)
  obtain ⟨d⟩ := (hz x.1).2 ⟨g, (isUnit_iff_notMem_of_isField hx' f ht _).2 hr⟩
  let w : (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}) _⦋0⦌ :=
    ⟨z.1.1.1, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hzP⟩
  obtain ⟨d', -⟩ := exists_edge_fullSubcomplex (x := w) (y := x) d
  have : Mono (Hom.points (Y.subprestackMap fun _ _ e => hP.mem_of_edge e)) :=
    inferInstanceAs (Mono (InfinityCat.fullSubcomplex Y.points P).ι)
  exact ⟨w, IsAffineOpenPoint.of_full (Y.subprestackMap fun _ _ e => hP.mem_of_edge e)
    (fun n v hv => ⟨⟨v, fun i => (hv i).elim fun u hu => hu ▸
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 u.2⟩, rfl⟩) z.2, ⟨d'⟩⟩

end DerivedGeometry.Prestack

end
