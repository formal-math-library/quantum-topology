/-
The vectors of the colourings of a spine.
-/
import Canon.DGGPR.SpineHandlebody
import Canon.Homfly.GraphBasis.Proofs.Setting
import Canon.Lemmas.SkeinStructure.Interface.EdgeColourings
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The vectors of the colourings of a spine

## Main definitions

* `SkeinStructure.GraphBasis.vertexSpace M V c v`: the space at a vertex of a coloured spine.
* `SkeinStructure.GraphBasis.spineVectors map u V M`: the vectors of all colourings of a spine.
* `SkeinStructure.GraphBasis.HasSpineBases map u V S`: for every spine of `S` these vectors span
  and the space has at least as many dimensions as there are colourings with basis vectors.
-/

open CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
  (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty) {ι : Type*} (V : ι → C)
  {S : DecoratedSurface C}

/-- The space of the colours of a vertex in a colouring of the ribbons. -/
abbrev vertexSpace (M : DecoratedCobordism DecoratedSurface.empty S) (c : M.edgeColourings V)
    (v : Fin M.graph.diagram.graph.coupons) : Type v :=
  M.graph.diagram.graph.baseColour (fun r => V (c.1 r)) v false ⟶
    M.graph.diagram.graph.baseColour (fun r => V (c.1 r)) v true

/-- The vectors of the recolourings of a spine by colours from `V` and morphisms at the
vertices. -/
def spineVectors (M : DecoratedCobordism DecoratedSurface.empty S) : Set (obj S) :=
  ⋃ c : M.edgeColourings V, Set.range fun f : ∀ v, vertexSpace V M c v =>
    fillingVector map u (M.recolour ⟨fun r => V (c.1 r), f⟩ (eq_of_mem_edgeColourings c.2))

variable [Preadditive C] [Linear k C]

variable (S) in
/-- For every spine of `S` the vectors of its colourings span, and there are at least as many
dimensions as colourings with basis vectors at the vertices. -/
def HasSpineBases : Prop :=
  ∀ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine →
    Submodule.span k (spineVectors map u V M) = ⊤ ∧
      Nat.card (Σ c : M.edgeColourings V, ∀ v, Fin (Module.finrank k (vertexSpace V M c v))) ≤
        Module.finrank k (obj S)

end SkeinStructure.GraphBasis

end
