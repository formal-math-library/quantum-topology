import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Algebra

noncomputable section

namespace LinkRepLoopWidening

open TensorProduct HopfAlgebra

/-- One loop at a single vertex: the links `true` and `false = -true` both point to `()`. -/
def loopGraph : LinkGraph Unit Bool where
  reverse := not
  reverse_reverse := by decide
  reverse_ne := by decide
  target _ := ()

/-- The source's assumption that the ends `t(-i)` and `t(i)` of a link are distinct fails at the
link `true` of the loop. -/
theorem not_source_ne_target : ¬loopGraph.source true ≠ loopGraph.target true :=
  fun h => h rfl

variable {k : Type*} [CommRing k] {G : Unit → Type*} [∀ x, Ring (G x)] [∀ x, HopfAlgebra k (G x)]
  {M : Type*} [AddCommGroup M] [Module k M]

/-- At the loop the local representation of `τ^{I,true}` at the vertex `()` is the tensor
product `τ ✷× τ̄` of the vertex representation and its contragredient, carried along
`⨂_{pt} V ≅ V` and `⨂_{pt} V* ≅ V*`: both slots are those of an end of the link. -/
theorem linkLocalRep_loop (τ : ∀ x, G x →ₐ[k] Module.End k M) :
    loopGraph.linkLocalRep τ true () = Bialgebra.tensorRep
      (((PiTensorProduct.subsingletonEquiv (R := k)
        (s := fun _ : PLift (loopGraph.target true = ()) => M)
          ⟨rfl⟩).symm.conjAlgEquiv k).toAlgHom.comp (τ ()))
      (((PiTensorProduct.subsingletonEquiv (R := k)
        (s := fun _ : PLift (loopGraph.source true = ()) => Module.Dual k M)
          ⟨rfl⟩).symm.conjAlgEquiv k).toAlgHom.comp (dualRep (τ ()))) := by
  rw [LinkGraph.linkLocalRep]
  congr 1

/-- The link representation `τ^{I,true}` of the loop is the gauge representation of that local
representation: `linkRep` is evaluated at the loop with no hypothesis on its ends. -/
theorem linkRep_loop (τ : ∀ x, G x →ₐ[k] Module.End k M) :
    loopGraph.linkRep τ true = ChernSimons.gaugeRep (loopGraph.linkLocalRep τ true) :=
  rfl

end LinkRepLoopWidening
