import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory.Basic.Sanity

universe v₁ u₁ u
open CategoryTheory Limits Opposite Simplicial SimplexCategory unitInterval
namespace SegalCategorySanity

/-- Give-back: the faces `d₂ : X(a, b, c) → X(a, b)` and `d₀ : X(a, b, c) → X(b, c)` are the two
edge components of the Segal map `s₂ : X₂ → X₁ ×_{X₀} X₁` restricted to `X(a, b, c)`, the map
that the source says the Segal maps induce (Schommer-Pries, Dualizability in low-dimensional
higher category theory, §4.3, prose and diagram). -/
theorem homFiber₃_fst_snd_segalMap (X : SimplicialObject DeltaGenerated.{u}) {a b c : X _⦋0⦌}
    (s : X.homFiber₃ a b c) :
    (SimplicialObject.homFiber₃.fst s).1 =
        (Multiequalizer.ι (X.spineIndex 2) (Sum.inr 0)).hom.hom ((X.segalMap 2).hom.hom s.1) ∧
      (SimplicialObject.homFiber₃.snd s).1 =
        (Multiequalizer.ι (X.spineIndex 2) (Sum.inr 1)).hom.hom ((X.segalMap 2).hom.hom s.1) := by
  have h0 : (SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌) = mkOfSucc 0 := by
    ext i
    fin_cases i <;> rfl
  have h1 : (SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌) = mkOfSucc 1 := by
    ext i
    fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · show (X.map (SimplexCategory.δ 2).op).hom.hom s.1 = _
    rw [h0]
    exact (congrArg (fun g => g.hom.hom s.1) (segalMap_ι_inr X 2 0)).symm
  · show (X.map (SimplexCategory.δ 0).op).hom.hom s.1 = _
    rw [h1]
    exact (congrArg (fun g => g.hom.hom s.1) (segalMap_ι_inr X 2 1)).symm

end SegalCategorySanity
