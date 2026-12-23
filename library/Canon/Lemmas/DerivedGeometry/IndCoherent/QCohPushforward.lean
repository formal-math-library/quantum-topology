import Canon.DerivedGeometry.PerfectStack
import Canon.InfinityCat.TStructure
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.SheafSuspensions
import Canon.Lemmas.FoundationalLemmas.PrL.AdjointFunctors
import Canon.Lemmas.FurtherNotions.SelfModule.Sheaves

/-!
# Pushforward of quasi-coherent sheaves

Pullback of quasi-coherent sheaves keeps the connective ones, so its right adjoint is left t-exact.
Along a map of perfect stacks it keeps the dualisable sheaves, which are the compact ones, so it has
a right adjoint that preserves small colimits.

## Main results

* `DerivedGeometry.Prestack.pushforward_mem_rightOrthogonal`
* `DerivedGeometry.Prestack.IsPerfectStack.preservesSmallColimits_pushforward`
* `DerivedGeometry.Prestack.IsPerfectStack.exists_pushforward`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : Prestack k}
  {qX : Quasicategory (QCoh X : SSet.{u + 1})} {qY : Quasicategory (QCoh Y : SSet.{u + 1})}

open SheafSuspensions in
/-- **Pushforward of quasi-coherent sheaves is left t-exact.** -/
theorem pushforward_mem_rightOrthogonal {f : X ⟶ Y}
    {G : (⟨(QCoh X : SSet.{u + 1}), qX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨(QCoh Y : SSet.{u + 1}), qY⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) G)
    {x : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (hx : x ∈ rightOrthogonal (QCoh X : SSet.{u + 1}) (connectiveSheaves X)) :
    G.hom.app _ x ∈ rightOrthogonal (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y) := by
  intro c hc w hw
  obtain ⟨c', hc'⟩ := exists_isSuspension (qcoh_stable_colimits Y).1 c
  obtain ⟨x', hx'⟩ := exists_isSuspension_to (qcoh_stable_colimits X).1 x
  obtain ⟨E, _, hE⟩ := LeftClass.exists_equivalence_of_isSuspension (qcoh_stable_colimits X).1
  obtain ⟨E', _, hE'⟩ := LeftClass.exists_equivalence_of_isSuspension (qcoh_stable_colimits Y).1
  obtain ⟨a⟩ := hE _ _ (isSuspension_underlyingPullback f hc')
  obtain ⟨b⟩ := hE _ _ hx'
  obtain ⟨a'⟩ := hE' _ _ hc'
  obtain ⟨b'⟩ := hE' _ _ hw
  have h₁ := hx ((underlyingPullback f).app _ c) (fun y => by
    rw [valueTuple_pullback]
    exact hc _) x' hx'
  have h₂ : Subsingleton (hoObj ((underlyingPullback f).app _ c') ⟶ hoObj x) :=
    ((Functor.FullyFaithful.ofFullyFaithful E).homEquiv.trans
      (a.homCongr b)).subsingleton_congr.1 h₁
  have h₃ : Subsingleton (hoObj c' ⟶ hoObj (G.hom.app _ x)) :=
    (adj.homotopyCategoryAdjunction.homEquiv (hoObj c') (hoObj x)).subsingleton_congr.1 h₂
  exact ((Functor.FullyFaithful.ofFullyFaithful E').homEquiv.trans
    (a'.homCongr b')).subsingleton_congr.2 h₃

/-- **Pushforward along a map of perfect stacks** preserves small colimits. -/
theorem IsPerfectStack.preservesSmallColimits_pushforward (hX : IsPerfectStack X)
    (hY : IsPerfectStack Y) {f : X ⟶ Y}
    {G : (⟨(QCoh X : SSet.{u + 1}), qX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨(QCoh Y : SSet.{u + 1}), qY⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) G) :
    SSet.PreservesSmallColimits.{u} G.hom := by
  have := quasicategory_dgAlgebra k
  obtain ⟨-, cX, dX, -⟩ := hX
  obtain ⟨-, cY, dY, -⟩ := hY
  have pX := cX.isPresentable
  have pY := cY.isPresentable
  obtain ⟨S, hS, hSc, hSd⟩ := cY.exists_detectsInvertible
  obtain ⟨T, hT, hTc, hTd⟩ := cX.exists_detectsInvertible
  refine adj.preservesSmallColimits_of_detectsInvertible
    (FurtherNotions.isStableCategory_sheaves Y) (FurtherNotions.isStableCategory_sheaves X) pY.1 pX.1
    pY.2.1 pX.2.1 hSc (fun s hs => (dX _).2 ?_) hSd T hTc hTd
  exact Operators.isDualisable_map (C := FurtherNotions.sheafTensor Y) (D := FurtherNotions.sheafTensor X)
    (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f) ((dY s).1 (hSc s hs))

/-- **Pushforward along a map of perfect stacks** exists. -/
theorem IsPerfectStack.exists_pushforward (hX : IsPerfectStack X) (hY : IsPerfectStack Y)
    (f : X ⟶ Y) :
    ∃ G : (⟨(QCoh X : SSet.{u + 1}), qX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨(QCoh Y : SSet.{u + 1}), qY⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) G) :=
  (FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction
    (X := ⟨(QCoh Y : SSet.{u + 1}), qY, hY.2.1.isPresentable⟩)
    (Y := ⟨(QCoh X : SSet.{u + 1}), qX, hX.2.1.isPresentable⟩) (underlyingPullback f)).1
      (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback f)

end DerivedGeometry.Prestack
