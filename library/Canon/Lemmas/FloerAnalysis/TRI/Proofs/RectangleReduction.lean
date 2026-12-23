/-
The theorem on triangles and associativity from the parity of the ends of rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakingsIncoming
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.HomotopyEndsRegular
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm

/-!
# Triangles and associativity from the ends of rectangles

Over good paths the linearised equations at triangles are Fredholm of the index of the class, so
the breakings of a regular family and the homotopy ends of two of them are evenly many.  Hence of
the theorem on triangles and associativity only the parity of the ends of the spaces of rectangles
remains (Ozsváth and Szabó, Theorems 8.12 and 8.16 and Proposition 8.13).

## Main results

* `FloerAnalysis.MultiAnalyticData.triangles_and_associativity_of_rectangles`: the reduction.
-/

open Set HeegaardFloer
open scoped Manifold ENNReal TensorProduct

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

/-- **Triangles and associativity from rectangles.**  The theorem holds once, for good paths and
regular families over the four triples of `i < j < l < o`, the associativity ends are evenly
many. -/
theorem triangles_and_associativity_of_rectangles {D : MultiDiagram 4} (Δ : MultiAnalyticData D)
    {z : Finset D.Surface} (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    (hadm : D.IsAdmissible) (hvanish : ∀ φ, D.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hassoc : ∀ (J : Fin 4 → Fin 4 → D.PathOn),
      (∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j)) → ∀ A, D.IsLevelSystem z A →
      ∀ i j l o, i < j → j < l → l < o → ∀ K₁ K₂ K₃ K₄, Δ.IsRegularFamily p J i j l K₁ →
      Δ.IsRegularFamily p J i l o K₂ → Δ.IsRegularFamily p J j l o K₃ →
      Δ.IsRegularFamily p J i j o K₄ → Δ.HasEvenAssociativityEnds z A J i j l o K₁ K₂ K₃ K₄) :
    (∃ A, D.IsLevelSystem z A) ∧
      (∀ A A', D.IsLevelSystem z A → (D.IsLevelSystem z A' ↔ D.IsLevelShift (A' - A))) ∧
      Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K K' =>
        ∀ A, D.IsLevelSystem z A →
        let f := fun i j l L =>
          triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w L
        let d := fun i j (h : i < j) => (D.pair i j h.ne).hatDifferential (J i j)
        let e := fun i j : Fin 4 => (Finsupp.basisSingleOne :
          Module.Basis (D.Generator i j) (ZMod 2) (D.Generator i j →₀ ZMod 2))
        (∀ i j l (hij : i < j) (hjl : j < l),
          (∀ x y v, (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j)
            (range ∘ D.curve l) D.w (K i j l) x y v).Finite) ∧
          IsFilteredChainMap ((e i j).tensorProduct (e j l)) (tensorLevel (A i j) (A j l)) (A i l)
            (tensorDifferential (d i j hij) (d j l hjl)) (d i l (hij.trans hjl))
            (f i j l (K i j l)) ∧
          AreFilteredHomotopic ((e i j).tensorProduct (e j l)) (tensorLevel (A i j) (A j l)) (A i l)
            (tensorDifferential (d i j hij) (d j l hjl)) (d i l (hij.trans hjl))
            (f i j l (K i j l)) (f i j l (K' i j l))) ∧
        ∀ i j l m (hij : i < j) (hjl : j < l) (hlm : l < m),
          AreFilteredHomotopic (((e i j).tensorProduct (e j l)).tensorProduct (e l m))
            (tensorLevel (tensorLevel (A i j) (A j l)) (A l m)) (A i m)
            (tensorDifferential (tensorDifferential (d i j hij) (d j l hjl)) (d l m hlm))
            (d i m ((hij.trans hjl).trans hlm))
            (f i l m (K i l m) ∘ₗ (f i j l (K i j l)).rTensor _)
            ((f i j m (K i j m) ∘ₗ (f j l m (K j l m)).lTensor _) ∘ₗ
              (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap) := by
  have hfred : ∀ (J : Fin 4 → Fin 4 → D.PathOn),
      (∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j)) → ∀ i j l, i < j → j < l → ∀ T, 1 ≤ T →
      HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p :=
    fun J hJ i j l hij hjl T _ => Δ.hasTriangleFredholm hij.ne hjl.ne (hij.trans hjl).ne
      (hJ i j hij).path (hJ j l hjl).path (hJ i l (hij.trans hjl)).path hp hp' T
  have hindex : ∀ (J : Fin 4 → Fin 4 → D.PathOn),
      (∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j)) → ∀ i j l, i < j → j < l → ∀ T, 1 ≤ T →
      HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p :=
    fun J hJ i j l hij hjl T _ => Δ.hasTriangleFredholmIndex hij.ne hjl.ne (hij.trans hjl).ne
      (hJ i j hij).path (hJ j l hjl).path (hJ i l (hij.trans hjl)).path hp hp' T
  exact Δ.triangles_and_associativity_of_regular hz hadm hvanish hp hp' hfred
    (fun J hJ i j l hij hjl K hK => Δ.hasEvenBreakings_of_regular hij.ne hjl.ne (hij.trans hjl).ne
      hp hp' (hfred J hJ i j l hij hjl) (hindex J hJ i j l hij hjl) hK (hJ i j hij) (hJ j l hjl)
      (hJ i l (hij.trans hjl)))
    (fun J hJ i j l hij hjl K K' hK hK' => Δ.hasEvenHomotopyEnds_of_regular hij.ne hjl.ne
      (hij.trans hjl).ne hp hp' (hJ i j hij) (hJ j l hjl) (hJ i l (hij.trans hjl))
      (hfred J hJ i j l hij hjl) (hindex J hJ i j l hij hjl) hK hK' hadm)
    hassoc

end FloerAnalysis.MultiAnalyticData

end
