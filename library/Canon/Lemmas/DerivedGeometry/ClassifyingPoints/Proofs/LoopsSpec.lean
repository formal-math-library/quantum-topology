import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.LoopsLifts
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.InfinityCat.PathFibreProduct.LoopsOfPoint
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# The loops at the trivial torsor are the spectrum of the group

Let `v` be the image of the trivial torsor in a left fibration `S` over animated algebras, and
suppose that the universal pair over the ground ring is initial over its source.  The arrows out of
`v` lie over animated algebras by a trivial fibration, so the loops of `S` at a section of them are
corepresented by the pairs of arrows out of `v`, that is by the discrete algebra `k ⊗ H`, which is
equivalent to the resolution of `H`.  Hence the loops map to the spectrum of that resolution by a
weak equivalence on all fibres.

## Main results

* `DerivedGeometry.exists_map_spec_of_isStronglyInitial`: maps to the spectrum of a
  corepresenting algebra.
* `DerivedGeometry.exists_invertible_edge_resolvedPoint`: discrete algebras are their resolutions.
* `DerivedGeometry.exists_map_spec_loops_torsorVertex`: the loops at the trivial torsor.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration
open CommDGAlgCat
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A left fibration with a strongly initial point over a vertex with an invertible edge to `A`
maps to `Spec A` by a weak equivalence on all fibres. -/
theorem exists_map_spec_of_isStronglyInitial {G : Over (animatedAlgebras k)}
    (hG : leftFibrations G.hom) {x : G.left _⦋0⦌} (hx : IsStronglyInitial x)
    {A₀ A : (animatedAlgebras k) _⦋0⦌} (hxA : G.hom.app _ x = A₀) (e : SSet.Edge A₀ A)
    (he : IsInvertibleEdge e) :
    ∃ u : G ⟶ (Prestack.Spec A).obj, ∀ a : (animatedAlgebras k) _⦋0⦌,
      HigherCat.IsWeakEquivalence
        (pullbackFibreMap u.left (Over.w u) (SSet.const (X := Δ[0]) a)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨x', -, hx', hx'A, -⟩ :=
    hG.exists_isStronglyInitial_of_invertible hx hxA e he.nonempty_invStruct
  obtain ⟨u, hu, hux⟩ := leftFibrations.exists_map_of_isStronglyInitial (Prestack.Spec A).property
    G.hom hx' (Prestack.Spec.identityPoint A)
    ((Prestack.Spec.proj_identityPoint A).trans hx'A.symm)
  let Y : Prestack k := ⟨G, hG⟩
  let f : Y ⟶ Prestack.Spec A := ObjectProperty.homMk (Over.homMk u hu)
  refine ⟨Over.homMk u hu, fun a => Prestack.isWeakEquivalence_fibre_of_isEquivalence f ?_ a⟩
  exact leftFibrations.isEquivalence_of_isStronglyInitial hG (Prestack.Spec A).property u hu hx'
    (hux.symm ▸ AffineOpenPoints.isStronglyInitial_identityPoint A)

variable [Algebra ℚ k]

/-- The discrete animated algebra of an algebra isomorphic to `R` has an invertible edge to the
resolution of `R`. -/
theorem exists_invertible_edge_resolvedPoint {A R : CommAlgCat.{u} k} (φ : A ≅ R) :
    ∃ e : SSet.Edge ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A))
      (resolvedPoint (ofAlgebra k R)), IsInvertibleEdge e := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm.exists_edge
    (nerveEquiv.symm R)
  have hv : (resolvedPoints k ≫ toAnimated k).app (op ⦋0⦌) (nerveEquiv.symm R) =
      resolvedPoint (ofAlgebra k R) :=
    congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
      (ComposableArrows.ext₀ rfl)
  obtain ⟨I⟩ := nerve.nonempty_invStruct_edgeMk φ.hom
  rw [← hv]
  let J := I.map (animatedAlgebras.ofAlgebraFunctor k)
  exact exists_invertible_composite_edge ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩ he

/-- **The loops at the trivial torsor are the spectrum of the group**: they map to the spectrum of
the resolution of `H` by a weak equivalence on all fibres, when the universal pair over the ground
ring is initial over its source. -/
theorem exists_map_spec_loops_torsorVertex {H : Type u} [CommRing H] [HopfAlgebra k H]
    {S : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ S)
    (hS : leftFibrations S.hom)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))))
    (τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      Over.mk (sliceEnd (torsorVertex H η) ≫ S.hom))
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫
        arrowSource S.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k))))) :
    ∃ u : pathFibreProduct (τ ≫ Over.homMk (sliceEnd (torsorVertex H η)) rfl)
        (τ ≫ Over.homMk (sliceEnd (torsorVertex H η)) rfl) ⟶
          (Prestack.Spec (resolvedPoint (ofAlgebra k H))).obj,
      ∀ a : (animatedAlgebras k) _⦋0⦌, HigherCat.IsWeakEquivalence
        (pullbackFibreMap u.left (Over.w u) (SSet.const (X := Δ[0]) a)) := by
  have := animatedAlgebras.quasicategory k
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  let π : Over.mk (sliceEnd (torsorVertex H η) ≫ S.hom) ⟶ S :=
    Over.homMk (sliceEnd (torsorVertex H η)) rfl
  obtain ⟨w, hw, hwA⟩ := exists_isStronglyInitial_torsorIntersection η hS hloop
  obtain ⟨x, hx, hxw⟩ := pathFibreProduct.exists_isStronglyInitial_loops_of_section π τ hS
    (leftFibrations_sliceEnd _) (rlp_slice_torsorVertex H η hS hk) hw
  obtain ⟨e, he⟩ := exists_invertible_edge_resolvedPoint
    (A := CommAlgCat.of k (k ⊗[k] H)) (R := CommAlgCat.of k H)
    (CommAlgCat.isoMk (Algebra.TensorProduct.lid k H))
  refine exists_map_spec_of_isStronglyInitial (pathFibreProduct.leftFibrations_hom (τ ≫ π) (τ ≫ π)
    (MorphismProperty.id_mem SSet.leftHornInclusions.rlp _)
    (MorphismProperty.id_mem SSet.leftHornInclusions.rlp _) hS) hx (hxw.trans ?_) e he
  refine Eq.trans ?_ hwA
  exact congrArg (fun φ : pullback (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η)) ⟶
      animatedAlgebras k => φ.app (op ⦋0⦌) w) (pullback.condition_assoc S.hom)

end DerivedGeometry

end
