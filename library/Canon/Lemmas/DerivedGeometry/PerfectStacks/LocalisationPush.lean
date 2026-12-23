import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverDescent
import Canon.Lemmas.InfinityCat.CoCartesianInitialPush
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Functions on a prestack and localisations of its affine pieces

A function on a prestack is a compatible family of elements of the rings of its points.  The
points at which it is invertible form a sieve, and an initial point of a sieve pushed along a
localisation at the value of the function is initial among the points of the sieve at which the
function is invertible.

## Main definitions and results

* `DerivedGeometry.IsLocalisationAt`: a coCartesian edge inverting an element universally.
* `DerivedGeometry.IsNaturalElement`, `DerivedGeometry.unitLocus`: functions and their loci.
* `DerivedGeometry.IsLocalisationAt.isStronglyInitial_push`: the pushforward of initial points.
* `DerivedGeometry.exists_isStronglyInitial_inter_unitLocus`: initial points of loci.
* `DerivedGeometry.restricts_union_unitLocus`: descent to two loci covering a prestack.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- The edge `e` is a localisation of its source at `r`: it is coCartesian and inverts `r`
universally. -/
structure IsLocalisationAt {s t : B _⦋0⦌} (e : SSet.Edge s t) (r : pointRing π (𝟙 B) s) :
    Prop where
  isCoCartesian : IsCoCartesianEdge π e.edge
  isUnit : IsUnit ((edgeMap π e).hom r)
  existsUnique : ∀ (T : CommAlgCat.{u} k) (g : pointRing π (𝟙 B) s ⟶ T),
    IsUnit (g.hom r) → ∃! f, edgeMap π e ≫ f = g

/-- Localisation at an element exists. -/
def HasLocalisations : Prop :=
  ∀ (s : B _⦋0⦌) (r : pointRing π (𝟙 B) s),
    ∃ (t : B _⦋0⦌) (e : SSet.Edge s t), IsLocalisationAt π e r

/-- Maps into `q` descend along the covers of every algebra by finitely many basic opens. -/
def HasBasicDescent {Y : SSet.{u + 1}} (q : Y ⟶ B) : Prop :=
  ∀ (s : B _⦋0⦌) (n : ℕ) (f : Fin n → pointRing π (𝟙 B) s), Ideal.span (Set.range f) = ⊤ →
    Restricts (subι (sliceEnd s) (fullSubcomplex _ (unitArrows π f))) (Over.mk q)

variable {π} (p : X ⟶ B)

variable (π) in
/-- An element of the ring of every point, compatible with the pushforwards. -/
def IsNaturalElement (r : ∀ x : X _⦋0⦌, pointRing π p x) : Prop :=
  ∀ {x y : X _⦋0⦌} (e : SSet.Edge x y), (pointMap π p e).hom (r x) = r y

variable (π) in
/-- The points at which a family of elements is invertible. -/
def unitLocus (r : ∀ x : X _⦋0⦌, pointRing π p x) : Set (X _⦋0⦌) :=
  {x | IsUnit (r x)}

variable {p} {r : ∀ x : X _⦋0⦌, pointRing π p x}

/-- The complement of a function is a function. -/
theorem IsNaturalElement.one_sub (hr : IsNaturalElement π p r) :
    IsNaturalElement π p fun x ↦ 1 - r x := fun e ↦ by rw [map_sub, map_one, hr e]

/-- The locus of invertibility contains the pushforwards of its points. -/
theorem IsNaturalElement.mem_unitLocus_of_edge (hr : IsNaturalElement π p r) {x y : X _⦋0⦌}
    (e : SSet.Edge x y) (hx : x ∈ unitLocus π p r) : y ∈ unitLocus π p r := by
  change IsUnit (r y)
  rw [← hr e]
  exact hx.map (pointMap π p e).hom

/-- A localisation is epi on the rings. -/
theorem IsLocalisationAt.epi {s t : B _⦋0⦌} {e : SSet.Edge s t} {a : pointRing π (𝟙 B) s}
    (he : IsLocalisationAt π e a) : Epi (edgeMap π e) := by
  refine ⟨fun {T} f f' h ↦ ?_⟩
  obtain ⟨g, -, hg⟩ := he.existsUnique T (edgeMap π e ≫ f) (he.isUnit.map f.hom)
  exact (hg f rfl).trans (hg f' h.symm).symm

/-- **Pushforward along a localisation.** An initial point of a sieve pushed forward along a
localisation at the value of a function is initial among those points of the sieve at which the
function is invertible. -/
theorem IsLocalisationAt.isStronglyInitial_push (hp : SSet.leftFibrations p)
    (hr : IsNaturalElement π p r) {P : Set (X _⦋0⦌)} {x y : X _⦋0⦌} {hx : x ∈ P}
    (hinit : IsStronglyInitial (X := (fullSubcomplex X P : SSet.{u + 1}))
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩)
    (e : SSet.Edge x y) (he : IsLocalisationAt π (e.map p) (r x))
    (hy : y ∈ P ∩ unitLocus π p r) :
    IsStronglyInitial (X := (fullSubcomplex X (P ∩ unitLocus π p r) : SSet.{u + 1}))
      ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩ := by
  have hmap : ∀ {a b : X _⦋0⦌} (h : SSet.Edge a b),
      nerve.homEquiv (h.map (p ≫ π)) = pointMap π p h := fun _ ↦ rfl
  have : Epi (nerve.homEquiv (e.map (p ≫ π))) := he.epi
  refine IsStronglyInitial.push_nerve (π := π) hp Set.inter_subset_left hinit e he.isCoCartesian
    fun z hz h ↦ ?_
  obtain ⟨g, hg, -⟩ := he.existsUnique _ (pointMap π p h) (by
    have hz' : IsUnit (r z) := hz.2
    rwa [← hr h] at hz')
  exact ⟨g, hg⟩

/-- The locus of invertibility of a function on a sieve with an initial point has an initial
point, a localisation of it. -/
theorem exists_isStronglyInitial_inter_unitLocus (hπ : HasLocalisations π)
    (hp : SSet.leftFibrations p) (hr : IsNaturalElement π p r) {P : Set (X _⦋0⦌)}
    (hP : ∀ {a b : X _⦋0⦌}, SSet.Edge a b → a ∈ P → b ∈ P) {x : X _⦋0⦌} {hx : x ∈ P}
    (hinit : IsStronglyInitial (X := (fullSubcomplex X P : SSet.{u + 1}))
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩) :
    ∃ (y : X _⦋0⦌) (e : SSet.Edge x y) (hy : y ∈ P ∩ unitLocus π p r),
      IsLocalisationAt π (e.map p) (r x) ∧
        IsStronglyInitial (X := (fullSubcomplex X (P ∩ unitLocus π p r) : SSet.{u + 1}))
          ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩ := by
  obtain ⟨t, e₀, he₀⟩ := hπ (p.app _ x) (r x)
  obtain ⟨e₁, hx₁, hpe⟩ := hp.exists_lift_edge x e₀.edge e₀.src_eq
  let e : SSet.Edge x (X.δ 0 e₁) := SSet.Edge.mk e₁ hx₁ rfl
  obtain rfl : p.app _ (X.δ 0 e₁) = t := by
    rw [SSet.δ_naturality_apply p 0 e₁, hpe, e₀.tgt_eq]
  have he : IsLocalisationAt π (e.map p) (r x) := by
    rwa [show e.map p = e₀ from SSet.Edge.ext hpe]
  have hy : X.δ 0 e₁ ∈ P ∩ unitLocus π p r := ⟨hP e hx, by
    change IsUnit (r _)
    rw [← hr e]
    exact he.isUnit⟩
  exact ⟨_, e, hy, he, he.isStronglyInitial_push hp hr (hx := hx) hinit e hy⟩

/-- A localisation followed by an invertible edge is a localisation. -/
theorem IsLocalisationAt.comp_isInvertibleEdge [SSet.Quasicategory B] {s t t' : B _⦋0⦌}
    {e : SSet.Edge s t} {a : pointRing π (𝟙 B) s} (he : IsLocalisationAt π e a)
    {m : SSet.Edge t t'} (hm : InfinityCat.IsInvertibleEdge m) {e' : SSet.Edge s t'}
    (σ : SSet.Edge.CompStruct e m e') : IsLocalisationAt π e' a := by
  have hπ := innerFibration_of_quasicategory_nerve π
  have hi : IsIso (edgeMap π m) :=
    (isInvertibleEdge_iff_isIso_homEquiv _).1 (hm.map (𝟙 B ≫ π))
  have hcomp : edgeMap π e ≫ edgeMap π m = edgeMap π e' :=
    nerve.homEquiv_comp (σ.map (𝟙 B ≫ π))
  refine ⟨?_, ?_, fun T g hg ↦ ?_⟩
  · rw [← σ.d₁]
    refine IsCoCartesianEdge.long_of_triangle hπ σ.simplex ?_ ?_
    · rw [σ.d₂]
      exact he.isCoCartesian
    · rw [σ.d₀]
      exact isCoCartesianEdge_of_isInvertibleEdge hπ m
        ((InfinityCat.isInvertibleEdge_iff_edge _).1 hm)
  · rw [← hcomp]
    exact he.isUnit.map (edgeMap π m).hom
  · obtain ⟨f, hf, huniq⟩ := he.existsUnique T g hg
    refine ⟨inv (edgeMap π m) ≫ f, ?_, fun f' hf' ↦ ?_⟩
    · change edgeMap π e' ≫ inv (edgeMap π m) ≫ f = g
      rw [← hcomp, Category.assoc, IsIso.hom_inv_id_assoc, hf]
    · rw [IsIso.eq_inv_comp]
      refine huniq _ ?_
      change edgeMap π e ≫ edgeMap π m ≫ f' = g
      rw [← Category.assoc, hcomp, hf']

/-- **Descent to two loci covering a prestack.** Maps into a left fibration with descent along
basic covers descend to the loci of invertibility of a function and of its complement. -/
theorem restricts_union_unitLocus [SSet.Quasicategory B] {Y : SSet.{u + 1}} {q : Y ⟶ B}
    (hq : SSet.leftFibrations q) (hdesc : HasBasicDescent π q) (hp : SSet.leftFibrations p)
    (hr : IsNaturalElement π p r) :
    Restricts
      (subι p (fullSubcomplex X (unitLocus π p r ∪ unitLocus π p fun x ↦ 1 - r x)))
      (Over.mk q) := by
  refine restricts_of_slices hp _ hq fun x ↦ ?_
  let f : Fin 2 → pointRing π (𝟙 B) (p.app _ x) := ![r x, (1 - r x : pointRing π p x)]
  refine ⟨fullSubcomplex _ (unitArrows π f), preimage_fullSubcomplex_eq _ _ fun c ↦ ?_,
    hdesc _ _ f ?_⟩
  · have key : ∀ a : pointRing π p x,
        IsUnit ((edgeMap π (sliceEdge ((sliceMap p x).app _ c))).hom a) ↔
          IsUnit ((pointMap π p (sliceEdge c)).hom a) := fun a ↦
      isUnit_edgeMap_congr π _ ((sliceEdge c).map p) (map_sliceEdge_edge p x c).symm a
    change (∃ i, IsUnit _) ↔ IsUnit _ ∨ IsUnit _
    rw [Fin.exists_fin_two]
    refine or_congr ((key (r x)).trans ?_) ((key (1 - r x)).trans ?_)
    · rw [hr (sliceEdge c)]
    · rw [map_sub, map_one, hr (sliceEdge c)]
  · refine (Ideal.eq_top_iff_one _).2 ?_
    have h : (1 : pointRing π (𝟙 B) (p.app _ x)) = f 0 + f 1 := by
      change (1 : pointRing π p x) = r x + (1 - r x)
      rw [add_sub_cancel]
    rw [h]
    exact add_mem (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)

end DerivedGeometry

end
