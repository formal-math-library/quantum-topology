/-
The facts that a quadruple takes from the theorem on triangles and associativity.
-/
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice

/-!
# From the theorem on triangles to the facts of a quadruple

The theorem on triangles compares two choices of families and speaks of every four families in
increasing order.  A quadruple uses it for one choice and the order `0, 1, 2, 3`.

## Main results

* `FloerAnalysis.HS.holdsForGenericPaths_triangleFacts`: the passage, whatever else is asserted
  of each triple.
-/

noncomputable section

open scoped Manifold TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis.HS

/-- **The facts of the theorem on triangles**: chain maps for the triples and associativity for
the quadruple, as given for any two choices of families. -/
theorem holdsForGenericPaths_triangleFacts {Q : MultiDiagram 4} {Δ : MultiAnalyticData Q}
    {z : Finset Q.Surface}
    {R R' : (Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
        TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) →
      (Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
        TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) →
      (Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
        TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) →
      (∀ i j, Q.Generator i j → ℚ) → ∀ i j l : Fin 4, i < j → j < l → Prop}
    (h : Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K K' =>
      ∀ A, Q.IsLevelSystem z A →
        (∀ i j l (hij : i < j) (hjl : j < l), R J K K' A i j l hij hjl ∧
          IsFilteredChainMap ((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct
              (Finsupp.basisSingleOne (R := ZMod 2))) (tensorLevel (A i j) (A j l)) (A i l)
            (tensorDifferential ((Q.pair i j hij.ne).hatDifferential (J i j))
              ((Q.pair j l hjl.ne).hatDifferential (J j l)))
            ((Q.pair i l (hij.trans hjl).ne).hatDifferential (J i l)) (tri Q K i j l) ∧
          R' J K K' A i j l hij hjl) ∧
        ∀ i j l m (hij : i < j) (hjl : j < l) (hlm : l < m),
          AreFilteredHomotopic (((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct
              (Finsupp.basisSingleOne (R := ZMod 2))).tensorProduct
                (Finsupp.basisSingleOne (R := ZMod 2)))
            (tensorLevel (tensorLevel (A i j) (A j l)) (A l m)) (A i m)
            (tensorDifferential (tensorDifferential ((Q.pair i j hij.ne).hatDifferential (J i j))
                ((Q.pair j l hjl.ne).hatDifferential (J j l)))
              ((Q.pair l m hlm.ne).hatDifferential (J l m)))
            ((Q.pair i m ((hij.trans hjl).trans hlm).ne).hatDifferential (J i m))
            (tri Q K i l m ∘ₗ (tri Q K i j l).rTensor _)
            ((tri Q K i j m ∘ₗ (tri Q K j l m).lTensor _) ∘ₗ
              (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap)) :
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => TriangleFacts Q z J K := by
  obtain ⟨P, hP, hQ⟩ := h
  refine ⟨P, hP, fun J hJ => ?_⟩
  obtain ⟨F, hF, hK⟩ := hQ J hJ
  refine ⟨F, hF, fun K K' hk _ A hA => ?_⟩
  obtain ⟨hc, ha⟩ := hK K K hk hk A hA
  exact ⟨fun i j l hij hjl => (hc i j l hij hjl).2.1,
    ha 0 1 2 3 (by decide) (by decide) (by decide)⟩

end FloerAnalysis.HS
