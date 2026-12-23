/-
The surfaces whose value is the value of the pair of pants.
-/
import Canon.Lemmas.Bordism.ConnectedClassification
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.ThreeHoles

/-!
# The value on the three-holed sphere

The bordism `BordismB.threeIncoming` is made of two pairs of pants and a disc.  Its class consists
of the connected surfaces of genus zero with three incoming circles, so that each of them has the
value of the pair of pants in a field theory of Hamiltonian algebras.

## Main results

* `BordismB.mk_eq_threeIncoming_iff`: the surfaces of this class.
* `HamiltonianAlgebra.isPantsValue_iff_of_genus`: the value of such a surface.
-/

noncomputable section

open CategoryTheory BordismB

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- Two connected two-dimensional oriented bordisms from the same one-manifold to the empty manifold
are equivalent if their genera agree. -/
theorem equiv_of_genus_eq_left (V V' : BordismB M (ClosedOrientedManifold.empty 1))
    [hV : ConnectedSpace V.carrier] [hV' : ConnectedSpace V'.carrier]
    (h : ∀ c c', genus V c = genus V' c') : V.Equiv V' := by
  have : ConnectedSpace V.reverse.carrier := hV
  have : ConnectedSpace V'.reverse.carrier := hV'
  exact reverse_equiv_reverse_iff.1 (equiv_of_genus_eq V.reverse V'.reverse fun c c' ↦
    (genus_reverse V c).trans ((h c c').trans (genus_reverse V' c').symm))

/-- The surfaces in the class of the sphere with three incoming circles are the connected ones of
genus zero. -/
theorem mk_eq_threeIncoming_iff
    (V : BordismB ((circle.sum circle).sum circle) (ClosedOrientedManifold.empty 1)) :
    Hom.mk V = threeIncoming ↔ ConnectedSpace V.carrier ∧ ∀ c, genus V c = 0 := by
  obtain ⟨V', hV', h, hg⟩ := exists_rep_threeIncoming
  have hc : ConnectedSpace V'.carrier :=
    { isPreconnected_univ := preconnectedSpace_iff_connectedComponent.2 (fun x ↦
        Set.eq_univ_of_forall fun y ↦ ConnectedComponents.coe_eq_coe'.1
          (Subsingleton.elim (ConnectedComponents.mk y) (ConnectedComponents.mk x)))
          |>.isPreconnected_univ
      toNonempty := let ⟨x, _⟩ := ConnectedComponents.surjective_coe hV'.default; ⟨x⟩ }
  have hg' : ∀ c, genus V' c = 0 := fun c ↦ by rwa [Subsingleton.elim c hV'.default]
  rw [← h, Hom.mk_eq_mk_iff]
  refine ⟨fun e ↦ ?_, fun ⟨hV, hVg⟩ ↦ equiv_of_genus_eq_left V V' fun c c' ↦
    (hVg c).trans (hg' c').symm⟩
  obtain ⟨ψ, hin, hout⟩ := e.exists_homeomorph
  exact ⟨ψ.symm.surjective.connectedSpace ψ.symm.continuous, fun c ↦
    (genus_homeomorph ψ hin hout c).symm.trans (hg' _)⟩

end BordismB

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup} {symplectic : Prop}
  {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
    (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G) symplectic}
  {W : HamiltonianAlgebra (fun _ : Fin 3 ↦ G) symplectic}

/-- The value on the pair of pants is the value on any connected surface of genus zero with three
incoming circles, the factors of `G³` being numbered by the circles. -/
theorem isPantsValue_iff_of_genus
    (V : BordismB ((circle.sum circle).sum circle) (ClosedOrientedManifold.empty 1))
    [hV : ConnectedSpace V.carrier] (h : ∀ c, genus V c = 0) :
    IsPantsValue Z W ↔ W.Isomorphic ((Z (Hom.mk V)).reindex threeCircles) := by
  rw [(mk_eq_threeIncoming_iff V).2 ⟨hV, h⟩]
  unfold IsPantsValue IsIsomorphicAlong
  exact Iff.rfl

end HamiltonianAlgebra

end
