import Canon.DerivedGeometry.Etale
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.EtaleConerve
import Canon.Lemmas.InfinityCat.AdjunctionConerve
import Canon.Lemmas.InfinityCat.NerveCechConerve

/-!
# The components of an étale Čech conerve

The functor of components is a left adjoint, so it carries an augmented Čech conerve of an étale
faithfully flat map of animated algebras to the Čech conerve of an étale covering of commutative
algebras.

## Main results

* `DerivedGeometry.exists_conerveDiagram_eq`: diagrams in algebras are those of functors.
* `DerivedGeometry.isAugmentedCechConerve_piZero`: `π₀` preserves Čech conerves.
* `DerivedGeometry.isEtaleConerve_piZero`: `π₀` of an étale Čech conerve is one.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The algebras and their small category have the same nerve. -/
abbrev algebrasAsSmallIso :
    nerve (CommAlgCat.{u} k) ≅ nerve (AsSmall.{u + 1} (CommAlgCat.{u} k)) :=
  asIso (nerveToAsSmall (CommAlgCat.{u} k))

/-- Read in the small category, the diagram of a functor is the nerve of that functor. -/
theorem conerveDiagram_comp_toAsSmall (F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k) :
    conerveDiagram F ≫ nerveToAsSmall (CommAlgCat.{u} k) = nerveMap (AsSmall.down ⋙ F ⋙
      (AsSmall.up : CommAlgCat.{u} k ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k))) :=
  rfl

/-- Every augmented cosimplicial object of the nerve of algebras is the diagram of a functor. -/
theorem exists_conerveDiagram_eq
    (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ nerve (CommAlgCat.{u} k)) :
    ∃ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, conerveDiagram F = X := by
  refine ⟨AsSmall.up ⋙ functorOfNerveMap (X ≫ nerveToAsSmall (CommAlgCat.{u} k)) ⋙ AsSmall.down,
    (cancel_mono (nerveToAsSmall (CommAlgCat.{u} k))).1 ?_⟩
  rw [conerveDiagram_comp_toAsSmall]
  exact nerveMap_functorOfNerveMap (X ≫ nerveToAsSmall (CommAlgCat.{u} k))

/-- `π₀` carries augmented Čech conerves to augmented Čech conerves. -/
theorem isAugmentedCechConerve_piZero {A B : (animatedAlgebras k) _⦋0⦌} {f : SSet.Edge A B}
    {X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k}
    (hX : IsAugmentedCechConerve f X) :
    IsAugmentedCechConerve (f.map (animatedAlgebras.piZero k))
      (X ≫ animatedAlgebras.piZero k) := by
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  exact adj.isAugmentedCechConerve_comp hX

/-- **`π₀` of an augmented Čech conerve of an étale covering is the Čech conerve of an étale
covering.** -/
theorem isEtaleConerve_piZero {A B : (animatedAlgebras k) _⦋0⦌} {f : SSet.Edge A B}
    (he : animatedAlgebras.IsEtale f.edge) (hf : animatedAlgebras.IsFaithfullyFlat f.edge)
    {X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k}
    (hX : IsAugmentedCechConerve f X) {F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k}
    (hF : conerveDiagram F = X ≫ animatedAlgebras.piZero k) : IsEtaleConerve F := by
  let up : CommAlgCat.{u} k ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k) := AsSmall.up
  let e : ComposableArrows (CommAlgCat.{u} k) 1 := animatedAlgebras.piZeroChain f.edge
  let φ : e.obj 0 ⟶ e.obj 1 := e.map (homOfLE (Fin.zero_le 1))
  have h := (isAugmentedCechConerve_piZero hX).map_iso algebrasAsSmallIso
  rw [← hF, asIso_hom, conerveDiagram_comp_toAsSmall] at h
  have h' : IsAugmentedCechConerve (nerve.edgeMk (up.map φ))
      (nerveMap (AsSmall.down.{0, 0, u + 1} ⋙ F ⋙ up)) := by
    let ε := (f.map (animatedAlgebras.piZero k)).map (nerveToAsSmall (CommAlgCat.{u} k))
    have h₀ : ε.edge = (nerve.edgeMk (up.map φ)).edge :=
      ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
    exact isAugmentedCechConerve_of_edge_eq h₀ h
  obtain ⟨i⟩ := h'.nonempty_arrowIso_nerve
  let U : AsSmall.{u + 1} (CommAlgCat.{u} k) ⥤ CommRingCat.{u} := AsSmall.down ⋙ underlyingRing
  let j : Arrow.mk (underlyingRing.map φ) ≅
      Arrow.mk (underlyingRing.map (conerveAugmentation F)) := U.mapArrow.mapIso i
  refine ⟨?_, ?_, fun n T g hg => ?_⟩
  · have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
      RingHom.Etale.isStableUnderBaseChange
    exact ((RingHom.toMorphismProperty RingHom.Etale).arrow_mk_iso_iff j).1 he.2
  · have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
      RingHom.FaithfullyFlat.isStableUnderBaseChange
    exact ((RingHom.toMorphismProperty RingHom.FaithfullyFlat).arrow_mk_iso_iff j).1 hf.2
  · obtain ⟨m, hm, hu⟩ := h'.existsUnique_desc_nerve n (T := up.obj T) (fun i => up.map (g i))
      fun i j => ULift.ext _ _ (hg i j)
    exact ⟨m.down, fun i => congrArg ULift.down (hm i), fun m' hm' =>
      congrArg ULift.down (hu (up.map m') fun i => ULift.ext _ _ (hm' i))⟩

end DerivedGeometry

end
