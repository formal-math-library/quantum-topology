import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AtlasFields
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges

/-!
# The open of the spectrum cut out by a Zariski open at a point

For a Zariski open `P` of a left fibration over animated algebras the open subset of the spectrum
of `π₀` at a point is determined by `P`, as every prime is seen by a point with values in a field;
so it pulls back along edges, and opens covering the points with values in fields cover the
spectrum at every point.

## Main definitions and results

* `DerivedGeometry.openAt`: the open.
* `DerivedGeometry.mem_openAt_of_edge`: pullback along an edge.
* `DerivedGeometry.exists_mem_openAt`: covers.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {W : Over (animatedAlgebras k : SSet.{u + 1})}
  {P : Set (W.left _⦋0⦌)}

/-- The open of the spectrum at `x` of the pushforwards of `x` that lie in `P`. -/
def openAt (hP : IsZariskiOpen (animatedAlgebras.piZero k) W.hom P) (x : W.left _⦋0⦌) :
    TopologicalSpace.Opens (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom x)) :=
  (hP x).choose

variable (hP : IsZariskiOpen (animatedAlgebras.piZero k) W.hom P) {x y : W.left _⦋0⦌}

/-- The pushforwards in `P`. -/
theorem mem_iff_range_subset_openAt (e : Edge x y) :
    y ∈ P ↔ Set.range (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom) ⊆ (openAt hP x : Set _) :=
  (hP x).choose_spec y e

/-- A point lies in `P` exactly when the open is everything. -/
theorem mem_iff_openAt_eq_univ : x ∈ P ↔ ∀ q, q ∈ openAt hP x := by
  refine ⟨fun hx q => (mem_iff_range_subset_openAt hP (Edge.id x)).1 hx ⟨q, ?_⟩,
    fun h => (mem_iff_range_subset_openAt hP (Edge.id x)).2 fun q _ => h q⟩
  rw [show pointMap (animatedAlgebras.piZero k) W.hom (Edge.id x) = 𝟙 _ by
    rw [pointMap, Edge.map_id]; exact nerve.homEquiv_id _]
  rfl

/-- A field has a prime, read through an isomorphism of algebras. -/
theorem exists_prime_of_isField {z : DiscretePoint W.hom} (hz : IsField z.R) :
    ∃ _ : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom z.pt),
      IsField (pointRing (animatedAlgebras.piZero k) W.hom z.pt) :=
  let := hz.toField
  ⟨PrimeSpectrum.comap z.ringIso.hom.hom.toRingHom ⟨⊥, Ideal.isPrime_bot⟩,
    (CommAlgCat.algEquivOfIso z.ringIso).toMulEquiv.isField hz⟩

/-- **The open is determined by `P`.** -/
theorem eq_openAt (hW : leftFibrations W.hom)
    (U : TopologicalSpace.Opens (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom x)))
    (hU : ∀ (y : W.left _⦋0⦌) (e : Edge x y), y ∈ P ↔ Set.range (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom) ⊆ (U : Set _)) :
    U = openAt hP x := by
  refine TopologicalSpace.Opens.ext (Set.ext fun q => ?_)
  obtain ⟨z, e, hz, he⟩ := exists_field_point hW x q
  obtain ⟨r, -⟩ := exists_prime_of_isField hz
  have hrange : Set.range (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom) = {q} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨r, he r⟩, fun _ ⟨s, hs⟩ => hs ▸ he s⟩
  have h := (hU _ e).symm.trans (mem_iff_range_subset_openAt hP e)
  rwa [hrange, Set.singleton_subset_iff, Set.singleton_subset_iff] at h

/-- A composite of maps of rings hits an open if the second map hits its preimage. -/
theorem range_comap_comp_subset_iff {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C} {h : A →+* C} (hfg : g.comp f = h)
    (U : TopologicalSpace.Opens (PrimeSpectrum A)) :
    Set.range (PrimeSpectrum.comap h) ⊆ (U : Set _) ↔ Set.range (PrimeSpectrum.comap g) ⊆
      (TopologicalSpace.Opens.comap ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩ U :
        Set (PrimeSpectrum B)) := by
  subst hfg
  rw [Set.range_subset_iff, Set.range_subset_iff]
  exact Iff.rfl

/-- **The open pulls back along edges.** -/
theorem mem_openAt_of_edge (hW : leftFibrations W.hom) (e : Edge x y)
    (q : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom y)) :
    q ∈ openAt hP y ↔ PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom q ∈ openAt hP x := by
  have := animatedAlgebras.quasicategory k
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  have hU := eq_openAt hP hW (x := y) (TopologicalSpace.Opens.comap
    ⟨PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom,
      PrimeSpectrum.continuous_comap _⟩ (openAt hP x)) fun z g => by
    obtain ⟨h, ⟨s⟩⟩ := InfinityCat.exists_compStruct e g
    exact (mem_iff_range_subset_openAt hP h).trans (range_comap_comp_subset_iff
      (congrArg (fun f => f.hom.toRingHom)
        (AffineOpenPoints.pointMap_comp (animatedAlgebras.piZero k) W.hom s)) _)
  rw [← hU]
  exact TopologicalSpace.Opens.mem_comap

/-- **Opens covering the points with values in fields cover every spectrum.** -/
theorem exists_mem_openAt (hW : leftFibrations W.hom) {ι : Sort*} {P : ι → Set (W.left _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) W.hom (P i))
    (hcov : ∀ z, IsField (pointRing (animatedAlgebras.piZero k) W.hom z) → ∃ i, z ∈ P i)
    (x : W.left _⦋0⦌) (q : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom x)) :
    ∃ i, q ∈ openAt (hP i) x := by
  obtain ⟨z, e, hz, he⟩ := exists_field_point hW x q
  obtain ⟨r, hz'⟩ := exists_prime_of_isField hz
  obtain ⟨i, hi⟩ := hcov z.pt hz'
  exact ⟨i, he r ▸ (mem_openAt_of_edge (hP i) hW e r).1 ((mem_iff_openAt_eq_univ (hP i)).1 hi r)⟩

end DerivedGeometry

end
