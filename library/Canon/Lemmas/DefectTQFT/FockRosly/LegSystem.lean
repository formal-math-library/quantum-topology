/-
Operators of the legs of a set of half-edges.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.LegAction

/-!
# Systems of legs

A system of legs gives to each half-edge, at a vertex and of a side, operators of the entries of
all representations on one module: natural, multiplicative by the product of the side, commuting
at different vertices and, at one vertex, exchanged by the crossing of the outer factors, the
later leg standing first.

## Main definitions

* `DefectTQFT.FockRosly.IsLegSystem`: the rules of a system of legs.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics.CiliatedGraph

noncomputable section

namespace DefectTQFT.FockRosly

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]

/-- The rules of a system of legs on a module, for half-edges with vertices, sides and the order
`below` at each vertex. -/
structure IsLegSystem {H V : Type*} (vert : H → V) (side : H → Bool) (below : H → H → Prop)
    {N : Type*} [AddCommGroup N] [Module ℂ⟦X⟧ N]
    (op : H → ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N) : Prop where
  /-- The operators are natural in the representation. -/
  natural : ∀ h, IsEntryNatural (op h)
  /-- The product of two operators of one leg is that of the merged entry. -/
  mul : ∀ h (W W' : HadicWeightRep Λ B α) (z : EntryPair W) (z' : EntryPair W'),
    op h W z * op h W' z' = op h (W ⊗ W') (pairMul (side h) W W' (z ⊗ₜ[ℂ⟦X⟧] z'))
  /-- The entries of the trivial representation act by their values. -/
  map_trivial : ∀ h (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (v : ℂ⟦X⟧),
    op h (trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] v) = φ v • LinearMap.id
  /-- Legs at different vertices commute. -/
  commute : ∀ h h', vert h ≠ vert h' → ∀ (W W' : HadicWeightRep Λ B α) (z : EntryPair W)
    (z' : EntryPair W'), Commute (op h W z) (op h' W' z')
  /-- Legs at one vertex are exchanged by the crossing of the earlier over the later. -/
  exchange : ∀ h h', below h h' → ∀ (W W' : HadicWeightRep Λ B α) (i : (legInt (side h) W).M)
    (i' : (legInt (side h') W').M)
    (u : (legExt (side h') W').M ⊗[ℂ⟦X⟧] (legExt (side h) W).M),
    mulMap (legOp (op h') (side h') W' i') (legOp (op h) (side h) W i)
        (crossingOp (legExt (side h) W) (legExt (side h') W') u) =
      mulMap (legOp (op h) (side h) W i) (legOp (op h') (side h') W' i')
        (TensorProduct.comm ℂ⟦X⟧ (legExt (side h') W').M (legExt (side h) W).M u)

end DefectTQFT.FockRosly
