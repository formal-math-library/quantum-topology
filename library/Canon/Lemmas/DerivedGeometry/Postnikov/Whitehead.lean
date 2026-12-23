import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.ElementsDetect
import Canon.Lemmas.SSet.ClassesTransport
import Canon.Lemmas.SSet.ContractibleCompact

/-!
# Whitehead's theorem for animated algebras

A map of Kan complexes with a subtraction on the target is a weak equivalence if it is bijective on
free homotopy classes of maps from spheres.  The space of elements of an animated algebra has a
subtraction, so an edge of animated algebras is invertible if it is bijective on homotopy groups.
This holds over every ring.

## Main results

* `DerivedGeometry.isInvertibleEdge_of_bijective_homotopyGroups`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace SSet

open HigherCat HomotopicalAlgebra modelCategoryQuillen in
/-- **Whitehead's theorem with a subtraction.** A map of Kan complexes that is bijective on homotopy
classes of maps from spheres, without base points, is a weak equivalence if its target has a
subtraction. -/
theorem isWeakEquivalence_of_bijective_classes {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    {f : X ⟶ Y} (hY : HasSubtraction Y)
    (h : ∀ i, Function.Bijective (HomotopyClass.postcomp (∂Δ[i + 1] : SSet.{u}) f)) :
    HigherCat.IsWeakEquivalence f := by
  let d := MorphismProperty.factorizationData J.{u}.rlp.llp J.{u}.rlp f
  have hp : Fibration d.p := (fibration_iff _).2 d.hp
  have : KanComplex d.Z := by
    have e : Limits.terminal.from d.Z = d.p ≫ Limits.terminal.from Y := Limits.terminal.hom_ext _ _
    have : Fibration (Limits.terminal.from d.Z) := by
      rw [e]
      infer_instance
    exact ⟨this.mem⟩
  have hi : HigherCat.IsWeakEquivalence d.i := .of_anodyneExtensions d.hi
  have hb (i : ℕ) : Function.Bijective (HomotopyClass.postcomp (∂Δ[i + 1] : SSet.{u}) d.p) := by
    refine (Function.Bijective.of_comp_iff _
      (bijective_postcomp_of_isWeakEquivalence (K := ∂Δ[i + 1]) hi)).1 ?_
    rw [← postcomp_comp_eq, d.fac]
    exact h i
  rw [← d.fac]
  exact hi.comp ((isEquivalence_iff_isWeakEquivalence _).1 (isEquivalence_of_trivialFibration _
    fun i => hasLiftingProperty_boundary_of_bijective d.p hY (fun j _ => hb j) le_rfl))

end SSet

namespace DerivedGeometry

open FurtherNotions ComplementaryLemmas.DeformationTheory animatedAlgebras

/-- **Whitehead's theorem for animated algebras**: an edge that is bijective on the homotopy groups
is invertible. -/
theorem isInvertibleEdge_of_bijective_homotopyGroups {k : Type u} [CommRing k]
    (e : (animatedAlgebras k) _⦋1⦌)
    (h : ∀ i, Function.Bijective (homotopyGroupMap i e (Fin.zero_le (1 : Fin 2)))) :
    (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge e := by
  obtain ⟨P, Y, f, he⟩ : ∃ (P Y : InfinityCat.Kan.{u}) (f : P ⟶ Y),
      (FurtherTheory.AnimatedEquivalence.animatedValue k ⟨1⟩).app _ e =
        (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ _⟩
  have : KanComplex P.obj := P.property
  have : KanComplex Y.obj := Y.property
  refine isInvertibleEdge_of_animatedValue e ?_
  rw [he]
  exact isInvertibleEdge_ofNerve _ (isHomotopyEquivalence_of_isWeakEquivalence
    (isWeakEquivalence_of_bijective_classes (hasSubtraction_of_edge he) fun i =>
      bijective_postcomp_of_edge he (fun j _ => h j) le_rfl))

end DerivedGeometry
