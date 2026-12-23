/-
The strands of the walls around a point on a line.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.DrawnPoints
import Canon.Lemmas.FurtherNotions.RTDefect.LabelProjection
import Canon.Lemmas.FurtherNotions.RTDefect.SignedAction
import Canon.Lemmas.FurtherNotions.RTDefect.StrandProjection

/-!
# The strands around a point on a line

On the sphere around a point on a line the walls of the line run between the two punctures.  Each
wall adds a strand of its algebra, joined to a morphism of the multimodules before it and after it.

## Main results

* `AdditionalLemmas.RTDefect.isProj_lineStrand`: these strands project to the morphisms of multimodules.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect
open FurtherTheory.RTDefect FurtherNotions.RTDefect

noncomputable section

universe v

namespace AdditionalLemmas.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj regionPivotal

variable (x : LineLabel P E) (M : Bool → LineModule x)

/-- The algebra of the wall `i` of a line. -/
abbrev lineAlgebra (i : Fin x.size) : (regionProduct E (loopRegions x.region)).carrier :=
  (wallFunctor P E _ (x.wall i).2.1 (x.wall i).2.2).obj (x.wall i).1.surface.obj

/-- The strand of the wall `i` of a line, joined to a morphism before it and after it. -/
abbrev lineStrand (i : Fin x.size) : Module.End k ((M false).obj ⟶ (M true).obj) :=
  betweenStrands k (A := lineAlgebra x i) (x.sign i)
    ((withModule x (M false)).act i) ((withModule x (M true)).act i)

/-- The strands of all walls of a line project a morphism to the morphisms of multimodules. -/
theorem isProj_lineStrand : LinearMap.IsProj
    (⨅ i, moduleMaps k ((withModule x (M false)).act i) ((withModule x (M true)).act i))
    (List.ofFn (lineStrand x M)).prod := by
  have hp (i : Fin x.size) := isProj_betweenStrands (k := k) (A := lineAlgebra x i)
    (comul_mul_wall (x.wall i)) (isSignedAction_act (withModule x (M false)) i)
    (isSignedAction_act (withModule x (M true)) i)
  refine isProj_prod hp fun i j f hf => ?_
  have hc (b : Bool) {i j : Fin x.size} (h : i < j) := braidCommute_act (withModule x (M b)) h
  rcases lt_trichotomy i j with h | rfl | h
  · exact betweenStrands_mem_moduleMaps (A := lineAlgebra x i) (.inl ⟨hc false h, hc true h⟩) hf
  · exact (hp i).map_mem f
  · exact betweenStrands_mem_moduleMaps (A := lineAlgebra x i) (.inr ⟨hc false h, hc true h⟩) hf

end AdditionalLemmas.RTDefect

end
