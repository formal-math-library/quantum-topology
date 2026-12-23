import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.SchematicMap
import Canon.DerivedGeometry.SmoothStack
import Canon.Lemmas.DerivedGeometry.ArtinStack.LevelIndependence
import Canon.Lemmas.InfinityCat.StronglyInitialFullSubcomplex
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Equivalence
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineStack

/-!
# Affine schemes as stacks

A prestack with an initial point is the affine scheme of the algebra of that point.  So it is an
Artin stack with affine diagonal, with an atlas by itself; it is a smooth stack when the algebra is
smooth over the ground ring; and affine maps with smooth base changes are smooth and schematic.

## Main results

* `ComplementaryLemmas.DerivedScheme.isArtinStack_of_isStronglyInitial`
* `ComplementaryLemmas.DerivedScheme.isSmoothStack_of_isStronglyInitial`
* `ComplementaryLemmas.DerivedScheme.isSmoothSchematic_of_isAffineMorphismWith`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas.DerivedScheme

variable {k : Type u} [CommRing k] {Y : Prestack k} {c : Y.points _⦋0⦌}

/-- An initial point of a prestack is a smooth atlas by itself. -/
theorem isSmoothAtlas_of_isStronglyInitial (hc : IsStronglyInitial c) :
    IsSmoothAtlas Y fun _ : PUnit.{u + 2} => c := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  refine ⟨fun _ => isSmoothPoint_of_isHomInitial Y hc.isHomInitial, fun y p => ?_⟩
  obtain ⟨e⟩ := hc.nonempty_edge y
  refine ⟨PUnit.unit, y, SSet.Edge.id y, e, p, ?_⟩
  rw [show pointMap (animatedAlgebras.piZero k) Y.proj (SSet.Edge.id y) = 𝟙 _ by
    rw [pointMap, SSet.Edge.map_id]
    exact nerve.homEquiv_id _]
  rfl

variable [Algebra ℚ k]

/-- **Affine schemes are Artin stacks with affine diagonal.** -/
theorem isArtinStack_of_isStronglyInitial (hc : IsStronglyInitial c) : IsArtinStack Y :=
  ⟨FurtherNotions.isDerivedStack_of_isStronglyInitial Y.property hc,
    FurtherTheorems.PerfectStacks.hasAffineDiagonal_of_isStronglyInitial hc, PUnit.{u + 2},
    inferInstance, _, isSmoothAtlas_of_isStronglyInitial hc⟩

/-- An affine scheme almost of finite type is an Artin stack with affine diagonal and has an atlas
by one affine. -/
theorem isArtinStack_and_exists_atlas (hc : IsStronglyInitial c)
    (hY : IsLocallyAlmostOfFiniteType Y) : IsArtinStack Y ∧ IsLocallyAlmostOfFiniteType Y ∧
      ∃ u : PUnit.{u + 2} → Y.points _⦋0⦌, IsSmoothAtlas Y u :=
  ⟨isArtinStack_of_isStronglyInitial hc, hY, _, isSmoothAtlas_of_isStronglyInitial hc⟩

/-- **The affine scheme of a smooth algebra is a smooth stack.** -/
theorem isSmoothStack_of_isStronglyInitial (hc : IsStronglyInitial c)
    (hs : animatedAlgebras.IsSmoothOverBase (Y.proj.app _ c)) : IsSmoothStack Y := by
  have := animatedAlgebras.quasicategory k
  have hY := FurtherNotions.isDerivedStack_of_isStronglyInitial Y.property hc
  obtain ⟨e, he⟩ := hs
  refine ⟨⟨hY, 0, c, hc⟩, fun y hy => ?_⟩
  obtain ⟨m⟩ := hc.nonempty_edge y
  obtain ⟨g, ⟨s⟩⟩ := InfinityCat.exists_compStruct e (m.map Y.proj)
  exact ⟨g, he.comp s ((isSmoothOfLevel_of_isStronglyInitial 0 Y.property hc).2
    ((Prestack.isSmoothOver_iff hY (n := 0) ⟨_, hc⟩).1 hy) m)⟩

/-- **Affine maps with smooth base changes are smooth and schematic.** -/
theorem isSmoothSchematic_of_isAffineMorphismWith {V X : Prestack k} {f : V ⟶ X}
    (hf : IsAffineMorphismWith X.proj {e | animatedAlgebras.IsSmooth e} (Hom.points f)) :
    IsSmoothSchematic f := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  refine ⟨fun x => FurtherNotions.isAffineMorphismWith_diagonal_baseChange
    (fun y => (hf.exists_initial y).imp fun _ h => h.1) x, fun x => ?_⟩
  obtain ⟨a, ha, hs⟩ := hf.exists_initial x
  exact ⟨FurtherNotions.isDerivedStack_of_isStronglyInitial
      (FurtherNotions.leftFibrations_baseChange V.property _ x) ha,
    PUnit, fun _ => Set.univ,
    fun _ => ⟨fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩,
      ⟨a, fun _ => trivial⟩, ha.fullSubcomplex _, hs⟩, fun _ _ => ⟨PUnit.unit, trivial⟩⟩

end ComplementaryLemmas.DerivedScheme

end
