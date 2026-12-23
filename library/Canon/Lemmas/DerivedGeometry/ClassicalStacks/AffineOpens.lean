import Canon.DerivedGeometry.ClassicalAmong
import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.StackificationPoints
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.EtaleRefinement
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.VanishingLocus
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Affine opens of classical stacks

Let a derived stack be the universal one under its points over ordinary algebras.  Then the algebras
of its affine opens are discrete.  For consider the points under which every map from the initial
point `y` of an affine open to points of this open is zero on higher homotopy groups.  They form a
part that is local and contains all points over discrete algebras, as these lie in the open étale
locally, so it contains every point.  At `y` itself this says that its algebra has no higher
homotopy.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, chapter 2, 3.3.8.

## Main results

* `DerivedGeometry.Prestack.mem_higherVanishing_of_isTruncated`: points over discrete algebras.
* `DerivedGeometry.Prestack.isTruncated_of_isClassicalAmong`: affine opens of classical stacks.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open animatedAlgebras

/-- Inside a set of points with an initial one, the maps out of it factor through each other. -/
theorem exists_compStruct_of_mem {X : SSet.{u}} {P : Set (X _⦋0⦌)} {y : X _⦋0⦌}
    {hy : y ∈ (InfinityCat.fullSubcomplex X P).obj (op ⦋0⦌)}
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex X P : SSet.{u})) ⟨y, hy⟩)
    {x z : X _⦋0⦌} (hx : x ∈ P) (hz : z ∈ P) (g : Edge x z) (c : Edge y z) :
    ∃ e : Edge y x, Nonempty (Edge.CompStruct e g c) := by
  let x' : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
  let z' : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌ :=
    ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩
  obtain ⟨e⟩ := hinit.nonempty_edge x'
  obtain ⟨g, rfl⟩ := exists_map_ι_eq (x := x') (y := z') g
  obtain ⟨c, rfl⟩ := exists_map_ι_eq (x := ⟨y, hy⟩) (y := z') c
  exact ⟨e.map (InfinityCat.fullSubcomplex X P).ι,
    (hinit.nonempty_compStruct e g c).map fun s => s.map _⟩

namespace Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} {Q : Set (Y.points _⦋0⦌)} {y : Y.points _⦋0⦌}

/-- The vanishing locus contains the targets of edges. -/
theorem mem_higherVanishing_of_edge {a b : Y.points _⦋0⦌} (e : Edge a b)
    (h : a ∈ Y.higherVanishing Q y) : b ∈ Y.higherVanishing Q y := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  intro z d hz g
  exact h z (InfinityCat.exists_compStruct e d).choose hz g

variable [Algebra ℚ k]

/-- **Points over discrete algebras lie in the vanishing locus.**  A map from the initial point of
an affine open to a point under such a point passes, étale locally, through a discrete algebra. -/
theorem mem_higherVanishing_of_isTruncated (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hQ : IsZariskiOpen (piZero k) Y.proj Q)
    {hy : y ∈ (InfinityCat.fullSubcomplex Y.points Q).obj (op ⦋0⦌)}
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex Y.points Q : SSet.{u + 1}))
      ⟨y, hy⟩) {w : Y.points _⦋0⦌} (ht : IsTruncated 0 (Y.proj.app _ w)) : w ∈ Y.higherVanishing Q y := by
  intro z e hz g
  obtain ⟨U, hU⟩ := hQ w
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 U.isOpen.isClosed_compl
  have hU' : ∀ (x : Y.points _⦋0⦌) (d : Edge w x),
      x ∈ Q ↔ I.map (pointMap (piZero k) Y.proj d).hom.toRingHom = ⊤ := fun x d => by
    rw [hU x d, ← Ideal.range_comap_subset_compl_zeroLocus_iff, ← hI, compl_compl]
  obtain ⟨A', S', a, f, b, c, ha, haI, hf, ⟨s⟩, ⟨t⟩⟩ :=
    exists_etale_refinement hT (e.map Y.proj) ((hU' z e).1 hz)
  obtain ⟨w', d, rfl, hd⟩ := Y.property.exists_edge_lift w a
  obtain rfl : d.map Y.proj = a := Edge.ext hd
  obtain ⟨z', δ, hδ, ⟨ε⟩⟩ := Y.property.exists_common_target d e s t
  have hw' : w' ∈ Q := (hU' w' d).2 haI
  have hz' : z' ∈ Y.higherVanishing Q y := mem_higherVanishing_of_edge ε fun x i hx g => by
    obtain ⟨j, ⟨r⟩⟩ := exists_compStruct_of_mem hinit hw' hx i g
    exact .of_isTruncated (r.map Y.proj) (isTruncated_of_isFlat _ ha.1 ht)
  exact mem_higherVanishing_of_etaleCovering hT (fun _ _ e => hQ.mem_of_edge e) δ
    ((congrArg (· ∈ etaleCoverings k) hδ).mpr hf) hz' z (Edge.id z) hz g

/-- **Affine opens of classical stacks.**  If a derived stack is the universal one under its points
over ordinary algebras, the algebras of its affine opens are discrete. -/
theorem isTruncated_of_isClassicalAmong (h : IsClassicalAmong IsDerivedStack Y.obj)
    (hy : IsAffineOpenPoint Y y) : IsTruncated 0 (Y.proj.app _ y) := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  obtain ⟨Q, hQ, hyQ, hinit⟩ := hy
  have hmem : y ∈ Y.higherVanishing Q y := forall_point_of_isUniversalMapTo h _
    (fun _ _ => mem_higherVanishing_of_edge)
    (mem_higherVanishing_of_descentCone hT fun _ _ e => hQ.mem_of_edge e)
    (fun t => mem_higherVanishing_of_isTruncated hT hQ hinit ((congrArg (IsTruncated 0)
      (t.2.trans (congrArg _ (nerveEquiv.symm_apply_apply t.1.2).symm))).mpr
        (isTruncated_discreteVertex _))) y
  have := hmem y (Edge.id y) ((vertex_mem_fullSubcomplex_iff _).1 hyQ) (Edge.id y)
  rw [Edge.map_id] at this
  exact isTruncated_of_isZeroOnHomotopy_id this

end Prestack

end DerivedGeometry

end
