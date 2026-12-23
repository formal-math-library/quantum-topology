import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverDescent
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.InfinityCat.CoCartesianInitialPush
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Basic opens of an affine open subprestack

Let `y` be strongly initial among the points in a Zariski open `P` of a left fibration of points.
An element `f` of the ring of `y` cuts out the points in `P` at which it becomes invertible.
These sets are open in `P` and multiply under intersection; if elements can be inverted by
coCartesian edges of the base, each has a strongly initial point; and an open inside `P` seen
from `y` as a compact open, which every open is if the ring of `y` is Noetherian, is covered, on
points with values in fields, by finitely many of them inside it.

## Main definitions and results

* `DerivedGeometry.basicPoints`
* `DerivedGeometry.isZariskiOpen_preimage_basicPoints`
* `DerivedGeometry.exists_basicPoints_cover_of_isCompact`, `exists_basicPoints_cover`
* `DerivedGeometry.exists_isStronglyInitial_basicPoints`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B X : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {p : X ⟶ B}

/-- An element becomes invertible along a map of algebras exactly when the map of spectra lands
in the basic open of the element. -/
theorem range_comap_subset_basicOpen_iff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : R) :
    Set.range (PrimeSpectrum.comap φ) ⊆ (PrimeSpectrum.basicOpen a : Set _) ↔ IsUnit (φ a) := by
  refine ⟨fun h => ?_, fun hu => ?_⟩
  · by_contra hu
    obtain ⟨m, hm, ha⟩ := exists_max_ideal_of_mem_nonunits hu
    exact h ⟨⟨m, hm.isPrime⟩, rfl⟩ ha
  · rintro _ ⟨q, rfl⟩ ha
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hu)

/-- Intersections of two Zariski opens are Zariski open. -/
theorem IsZariskiOpen.inter {P Q : Set (X _⦋0⦌)} (hP : IsZariskiOpen π p P)
    (hQ : IsZariskiOpen π p Q) : IsZariskiOpen π p (P ∩ Q) := fun x => by
  obtain ⟨U, hU⟩ := hP x
  obtain ⟨V, hV⟩ := hQ x
  exact ⟨U ⊓ V, fun y e => (and_congr (hU y e) (hV y e)).trans Set.subset_inter_iff.symm⟩

variable (π p) in
/-- The points to which an edge leads from `y` along which `f` becomes invertible. -/
def basicPoints (y : X _⦋0⦌) (f : pointRing π p y) : Set (X _⦋0⦌) :=
  {x | ∃ e : SSet.Edge y x, IsUnit ((pointMap π p e).hom f)}

variable {P : Set (X _⦋0⦌)} {y : X _⦋0⦌} {hy : y ∈ (InfinityCat.fullSubcomplex X P).obj (op ⦋0⦌)}

section

variable (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex X P : SSet.{u + 1})) ⟨y, hy⟩)

include hinit

/-- Every point of `P` is reached by an edge from the initial one. -/
theorem nonempty_edge_of_mem {x : X _⦋0⦌} (hx : x ∈ P) : Nonempty (SSet.Edge y x) :=
  (hinit.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩).map
    fun e => e.map (InfinityCat.fullSubcomplex X P).ι

/-- Inside `P` the maps of rings out of the initial point compose. -/
theorem pointMap_comp_of_mem {x z : X _⦋0⦌} (hx : x ∈ P) (hz : z ∈ P) (e : SSet.Edge y x)
    (g : SSet.Edge x z) (e' : SSet.Edge y z) :
    pointMap π p e ≫ pointMap π p g = pointMap π p e' := by
  have hyP : y ∈ P := (vertex_mem_fullSubcomplex_iff _).1 hy
  let a : SSet.Edge (X := (InfinityCat.fullSubcomplex X P : SSet.{u + 1})) ⟨y, hy⟩
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩ :=
    SSet.Edge.mk ⟨e.edge, edge_mem_fullSubcomplex_of_mem e hyP hx⟩ (Subtype.ext e.src_eq)
      (Subtype.ext e.tgt_eq)
  let b : SSet.Edge (X := (InfinityCat.fullSubcomplex X P : SSet.{u + 1}))
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩ ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩ :=
    SSet.Edge.mk ⟨g.edge, edge_mem_fullSubcomplex_of_mem g hx hz⟩ (Subtype.ext g.src_eq)
      (Subtype.ext g.tgt_eq)
  let c : SSet.Edge (X := (InfinityCat.fullSubcomplex X P : SSet.{u + 1})) ⟨y, hy⟩
      ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩ :=
    SSet.Edge.mk ⟨e'.edge, edge_mem_fullSubcomplex_of_mem e' hyP hz⟩ (Subtype.ext e'.src_eq)
      (Subtype.ext e'.tgt_eq)
  obtain ⟨σ, hσ, hext⟩ := exists_boundary_two a b c
  obtain ⟨t⟩ := hext.1 (hinit 1 σ hσ)
  exact nerve.homEquiv_comp ((t.map (InfinityCat.fullSubcomplex X P).ι).map (p ≫ π))

/-- Membership in a basic open is read off any edge from the initial point. -/
theorem mem_basicPoints_iff {x : X _⦋0⦌} (hx : x ∈ P) (e : SSet.Edge y x) (f : pointRing π p y) :
    x ∈ basicPoints π p y f ↔ IsUnit ((pointMap π p e).hom f) := by
  refine ⟨fun ⟨e', h⟩ => ?_, fun h => ⟨e, h⟩⟩
  rw [← pointMap_comp_of_mem hinit hx hx e' (SSet.Edge.id x) e]
  exact h.map (pointMap π p (SSet.Edge.id x)).hom

variable (hP : IsZariskiOpen π p P)

include hP

omit hinit in
/-- A basic open lies in `P`. -/
theorem basicPoints_subset (hyP : y ∈ P) (f : pointRing π p y) : basicPoints π p y f ⊆ P :=
  fun _ ⟨e, _⟩ => hP.mem_of_edge e hyP

/-- The intersection of two basic opens is that of the product. -/
theorem basicPoints_mul (f g : pointRing π p y) :
    basicPoints π p y (f * g) = basicPoints π p y f ∩ basicPoints π p y g := by
  have hyP : y ∈ P := (vertex_mem_fullSubcomplex_iff _).1 hy
  refine Set.ext fun x => ⟨fun ⟨e, h⟩ => ?_, fun ⟨⟨e, h⟩, hg⟩ => ⟨e, ?_⟩⟩
  · rw [map_mul, IsUnit.mul_iff] at h
    exact ⟨⟨e, h.1⟩, ⟨e, h.2⟩⟩
  · rw [map_mul, IsUnit.mul_iff]
    exact ⟨h, (mem_basicPoints_iff hinit (hP.mem_of_edge e hyP) e g).1 hg⟩

/-- A basic open contains the targets of the edges out of its points. -/
theorem mem_basicPoints_of_edge {x z : X _⦋0⦌} {f : pointRing π p y} (g : SSet.Edge x z)
    (hx : x ∈ basicPoints π p y f) : z ∈ basicPoints π p y f := by
  obtain ⟨e, h⟩ := hx
  have hxP := basicPoints_subset hP ((vertex_mem_fullSubcomplex_iff _).1 hy) f ⟨e, h⟩
  obtain ⟨e'⟩ := nonempty_edge_of_mem hinit (hP.mem_of_edge g hxP)
  refine ⟨e', ?_⟩
  rw [← pointMap_comp_of_mem hinit hxP (hP.mem_of_edge g hxP) e g e']
  exact h.map (pointMap π p g).hom

omit hP in
/-- On any family of points in `P` a basic open is open. -/
theorem isZariskiOpen_preimage_basicPoints {Z : SSet.{u + 1}} (φ : Z ⟶ X)
    (hφ : ∀ z, φ.app _ z ∈ P) (f : pointRing π p y) :
    IsZariskiOpen π (φ ≫ p) (φ.app _ ⁻¹' basicPoints π p y f) := fun z => by
  obtain ⟨e⟩ := nonempty_edge_of_mem hinit (hφ z)
  refine ⟨PrimeSpectrum.basicOpen ((pointMap π p e).hom f), fun z' g => ?_⟩
  obtain ⟨e'⟩ := nonempty_edge_of_mem hinit (hφ z')
  refine (mem_basicPoints_iff hinit (hφ z') e' f).trans ?_
  rw [← pointMap_comp_of_mem hinit (hφ z) (hφ z') e (g.map φ) e']
  exact (range_comap_subset_basicOpen_iff (pointMap π p (g.map φ)).hom.toRingHom _).symm

omit hP in
/-- An open inside `P` that is seen from the initial point as a compact open is covered, on points
with values in fields, by finitely many basic opens inside it. -/
theorem exists_basicPoints_cover_of_isCompact {V : Set (X _⦋0⦌)} (hVP : V ⊆ P)
    (W : TopologicalSpace.Opens (PrimeSpectrum (pointRing π p y)))
    (hW : ∀ (x : X _⦋0⦌) (e : SSet.Edge y x),
      x ∈ V ↔ Set.range (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) ⊆ (W : Set _))
    (hcompact : IsCompact (W : Set (PrimeSpectrum (pointRing π p y)))) :
    ∃ (n : ℕ) (f : Fin (n + 1) → pointRing π p y), (∀ j, basicPoints π p y (f j) ⊆ V) ∧
      ∀ x ∈ V, IsField (pointRing π p x) → ∃ j, x ∈ basicPoints π p y (f j) := by
  have hbasic : ∀ q : {q // q ∈ W}, ∃ r : pointRing π p y,
      q.1 ∈ PrimeSpectrum.basicOpen r ∧ PrimeSpectrum.basicOpen r ≤ W := fun q => by
    obtain ⟨a, ⟨r, rfl⟩, h₁, h₂⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open q.2 W.isOpen
    exact ⟨r, h₁, h₂⟩
  choose r hr hle using hbasic
  have hcover : (W : Set (PrimeSpectrum (pointRing π p y))) ⊆
      ⋃ q : {q // q ∈ W}, SetLike.coe (PrimeSpectrum.basicOpen (r q)) :=
    fun q hq => Set.mem_iUnion.2 ⟨⟨q, hq⟩, hr ⟨q, hq⟩⟩
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover _
    (fun q => (PrimeSpectrum.basicOpen (r q)).isOpen) hcover
  let f : Fin (t.card + 1) → pointRing π p y :=
    Fin.cases 0 fun j => r (t.equivFin.symm j).1
  refine ⟨t.card, f, fun j => ?_, fun x hx hfield => ?_⟩
  · rintro x ⟨e, he⟩
    refine (hW x e).2 ?_
    refine ((range_comap_subset_basicOpen_iff (pointMap π p e).hom.toRingHom (f j)).2 he).trans ?_
    cases j using Fin.cases with
    | zero => simp [f]
    | succ j =>
      simp only [f, Fin.cases_succ]
      exact hle _
  · obtain ⟨e⟩ := nonempty_edge_of_mem hinit (hVP hx)
    have := hfield.nontrivial
    let q : PrimeSpectrum (pointRing π p x) := ⟨⊥, by
      let := hfield.toField
      exact Ideal.isPrime_bot⟩
    obtain ⟨q', hq't, hq'⟩ := Set.mem_iUnion₂.1 (ht ((hW x e).1 hx ⟨q, rfl⟩))
    refine ⟨(t.equivFin ⟨q', hq't⟩).succ, e, ?_⟩
    simp only [f, Fin.cases_succ, Equiv.symm_apply_apply]
    obtain ⟨c, hc⟩ := hfield.mul_inv_cancel (a := (pointMap π p e).hom (r q')) fun h => hq' h
    exact IsUnit.of_mul_eq_one c hc

omit hP in
/-- When the ring of the initial point is Noetherian, an open inside `P` is covered, on points
with values in fields, by finitely many basic opens inside it. -/
theorem exists_basicPoints_cover [IsNoetherianRing (pointRing π p y)] {V : Set (X _⦋0⦌)}
    (hV : IsZariskiOpen π p V) (hVP : V ⊆ P) :
    ∃ (n : ℕ) (f : Fin (n + 1) → pointRing π p y), (∀ j, basicPoints π p y (f j) ⊆ V) ∧
      ∀ x ∈ V, IsField (pointRing π p x) → ∃ j, x ∈ basicPoints π p y (f j) := by
  obtain ⟨W, hW⟩ := hV y
  exact exists_basicPoints_cover_of_isCompact hinit hVP W hW
    (TopologicalSpace.NoetherianSpace.isCompact _)

omit hP in
/-- **A basic open is affine.** If an element is inverted by a coCartesian edge of the base whose
map of rings is a localisation, its basic open has a strongly initial point. -/
theorem exists_isStronglyInitial_basicPoints (hp : SSet.leftFibrations p)
    (hP : IsZariskiOpen π p P) (f : pointRing π p y)
    (hloc : ∃ (t : B _⦋0⦌) (e : SSet.Edge (p.app _ y) t),
      InfinityCat.IsCoCartesianEdge π e.edge ∧ Epi (edgeMap π e) ∧
      IsUnit ((edgeMap π e).hom f) ∧
      ∀ (A : CommAlgCat.{u} k) (g : pointRing π (𝟙 B) (p.app _ y) ⟶ A), IsUnit (g.hom f) →
        ∃ h, edgeMap π e ≫ h = g) :
    ∃ (z : X _⦋0⦌) (hz : z ∈ (InfinityCat.fullSubcomplex X (basicPoints π p y f)).obj (op ⦋0⦌)),
      IsStronglyInitial
        (X := (InfinityCat.fullSubcomplex X (basicPoints π p y f) : SSet.{u + 1})) ⟨z, hz⟩ := by
  obtain ⟨t, e, hco, hepi, hu, hfac⟩ := hloc
  obtain ⟨g, hg₁, hg₂⟩ := SSet.leftFibrations.exists_lift_edge hp y e.edge e.src_eq
  let e' : SSet.Edge y (X.δ 0 g) := SSet.Edge.mk g hg₁ rfl
  obtain rfl : p.app _ (X.δ 0 g) = t :=
    (SSet.δ_naturality_apply p 0 g).trans ((congrArg (B.δ 0) hg₂).trans e.tgt_eq)
  obtain rfl : e'.map p = e := SSet.Edge.ext hg₂
  have hz : X.δ 0 g ∈ basicPoints π p y f := ⟨e', hu⟩
  have hyP : y ∈ P := (vertex_mem_fullSubcomplex_iff _).1 hy
  refine ⟨X.δ 0 g, (vertex_mem_fullSubcomplex_iff _).2 hz, ?_⟩
  have : Epi (nerve.homEquiv (e'.map (p ≫ π))) := hepi
  refine hinit.push_nerve hp (basicPoints_subset hP hyP f) e' hco fun x hx h => ?_
  exact hfac _ (pointMap π p h) ((mem_basicPoints_iff hinit (hP.mem_of_edge h hyP) h f).1 hx)

end

end DerivedGeometry

end
