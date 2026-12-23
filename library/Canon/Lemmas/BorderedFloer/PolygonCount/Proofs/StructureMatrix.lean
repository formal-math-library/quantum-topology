/-
The type D structure of a nice diagram and the structure matrix of its code.
-/
import Canon.Lemmas.BorderedFloer.PolygonCount.Proofs.Coefficients
import Canon.Lemmas.BorderedFloer.TorusPart.TypeD
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.StructureEquation

/-!
# From rigid domains to the structure matrix

Where the rigid domains of a nice diagram are counted by the counted polygons of a code, its type D
structure, read in the torus algebra, is the structure matrix of the code.

## Main results

* `BorderedFloer.PolygonCount.algebraPart_typeDCoefficient`: the coefficients.
-/

open BorderedFloer.MatchedAlgebra BorderedFloer.CodeGluing BorderedFloer.TorusPart
  BorderedFloer.CurveClassification FloerTheory.BorderedPairing FurtherProofs
  FloerTheory.BorderedUniqueness.CodeSquare
open BorderedFloer.AnalyticDiagramTest (torusCircle)

namespace BorderedFloer.PolygonCount

variable {H : AnalyticBorderedDiagram torusCircle} {J : H.StructureFamily} {m g : ℕ} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- **The type D structure of a nice diagram in the torus algebra** is the structure matrix of a
code whose counted polygons are as many as the rigid domains. -/
theorem algebraPart_typeDCoefficient (hnice : Gluing.IsNiceBordered H)
    (hJ : J ∈ H.admissibleStructures) (h : IsLoopCode p₀ edge low P)
    (x y : BorderedGenerators p₀ low up) {x' y' : H.Generator}
    (hx : H.occupied x' = {if generatorIdem low x.1 = 0 then 0 else 1})
    (hy : H.occupied y' = {if generatorIdem low y.1 = 0 then 0 else 1})
    (h₀ : ((rigidDomains H x' y' []).ncard : ZMod 2) = labelCount p₀ edge P ∅ x.1 y.1)
    (h₁ : ∀ c ∈ properChords torusCircle, ((rigidDomains H x' y' [{c}]).ncard : ZMod 2) =
      labelCount p₀ edge P (chordLabels c) x.1 y.1) :
    algebraPart (H.typeDCoefficient J x' y') = typeDMatrix p₀ edge low up P x y := by
  classical
  have hidem : ∀ {z : BorderedGenerators p₀ low up} {z' : H.Generator},
      H.occupied z' = {if generatorIdem low z.1 = 0 then 0 else 1} →
      algebraPart (idempotent torusCircle.reverse (H.occupied z')ᶜ) =
        TorusAlgebra.ι (generatorIdem low z.1) := fun {z z'} hz => by
    have key : ∀ i : ZMod 2, ({if i = 0 then 0 else 1}ᶜ : Finset (Fin 2)).card = 1 ∧
        partIdem ({if i = 0 then 0 else 1}ᶜ : Finset (Fin 2)) = i := by decide
    rw [hz]
    exact (algebraPart_ι (key _).1).trans (congrArg _ (key _).2)
  refine Subtype.ext (Matrix.ext fun k l => Eq.trans ?_
    (block_typeDMatrix h.edge_edge h.faceNext_mem k l x y).symm)
  rw [typeDCoefficient_torusCircle hnice hJ, map_mul, map_mul, hidem hx, hidem hy,
    coe_ι_mul_mul_ι_apply]
  refine if_ctx_congr Iff.rfl (fun hkl => ?_) fun _ => rfl
  have hρ : ∀ q : Fin 4 × Fin 4, ∀ T : Finset (ZMod 4), T ∉ ({∅, {3}, {2}, {1}, {1, 2, 3}} :
      Finset (Finset (ZMod 4))) → (TorusAlgebra.ρ T).1 q.1 q.2 = 0 ∨
        T = {1, 2} ∧ sideIdem q.1 = 0 ∨ T = {2, 3} ∧ sideIdem q.1 = 1 := by
    decide +kernel
  rw [← Finset.sum_subset (Finset.subset_univ {∅, {3}, {2}, {1}, {1, 2, 3}}) fun T _ hT => by
    obtain ⟨h₁₂, h₂₃⟩ := labelCount_two h x.2 y.2
    rcases hρ (k, l) T hT with e | ⟨rfl, e⟩ | ⟨rfl, e⟩
    · rw [e, zero_mul]
    · rw [h₁₂ (hkl.1.symm.trans e), mul_zero]
    · rw [h₂₃ (hkl.1.symm.trans e), mul_zero]]
  have hC : ∀ c ∈ ({(0, 1), (1, 2), (2, 3), (0, 3)} : Finset (Fin 4 × Fin 4)),
      c ∈ properChords torusCircle := by
    unfold properChords
    decide
  have hone : (1 : TorusAlgebra) = TorusAlgebra.ρ ∅ :=
    TorusAlgebra.ext rfl rfl rfl rfl rfl rfl rfl rfl
  rw [map_add, map_sum, map_smul, map_one, h₀, hone, Finset.sum_congr rfl fun c hc =>
    (map_smul algebraPart _ _).trans <| congrArg₂ _ (h₁ c (hC c hc))
      (algebraPart_chordElement (hC c hc).1)]
  have hinj : ∀ c ∈ ({(0, 1), (1, 2), (2, 3), (0, 3)} : Finset (Fin 4 × Fin 4)),
      ∀ c' ∈ ({(0, 1), (1, 2), (2, 3), (0, 3)} : Finset (Fin 4 × Fin 4)),
        chordLabels c = chordLabels c' → c = c' := by decide
  have himage : ({(0, 1), (1, 2), (2, 3), (0, 3)} : Finset (Fin 4 × Fin 4)).image chordLabels =
      {{3}, {2}, {1}, {1, 2, 3}} := by decide
  rw [← Finset.sum_image (f := fun T => labelCount p₀ edge P T x.1 y.1 • TorusAlgebra.ρ T)
    (g := chordLabels) hinj, himage, ← Finset.sum_insert (a := ∅)
      (f := fun T => labelCount p₀ edge P T x.1 y.1 • TorusAlgebra.ρ T) (by decide)]
  rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun T _ => mul_comm _ _

end BorderedFloer.PolygonCount
