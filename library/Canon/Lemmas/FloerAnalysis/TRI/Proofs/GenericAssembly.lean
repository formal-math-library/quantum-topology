/-
The theorem on triangles and associativity from the parities of regular families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericPaths
import Canon.Lemmas.FloerAnalysis.TRI.RegularFamilies
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients

/-!
# Triangles and associativity from regular families

Good paths are generic, and over them the families with regular triangles are generic once the
linearised operators are Fredholm.  So the theorem holds when, for good paths and families with
regular triangles, the three kinds of ends are evenly many.

## Main definitions

* `FloerAnalysis.MultiAnalyticData.IsRegularFamily`: a family of some corner size with regular
  triangles.

## Main results

* `FloerAnalysis.MultiAnalyticData.triangles_and_associativity_of_regular`: the reduction.
-/

open Set HeegaardFloer
open scoped Manifold ENNReal TensorProduct

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- A family over the triangle of a triple, for given paths and some corner size, whose triangles
are regular. -/
def IsRegularFamily (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : Fin n → Fin n → D.PathOn) (i j l : Fin n)
    (K : D.FamilyOn) : Prop :=
  HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K ∧
    ∃ T, 1 ≤ T ∧ IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K

/-- **Triangles and associativity from regular families.**  For good paths and regular families
it remains that the linearised operators are Fredholm and that the three kinds of ends are evenly
many. -/
theorem triangles_and_associativity_of_regular {D : MultiDiagram 4} (Δ : MultiAnalyticData D)
    {z : Finset D.Surface} (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    (hadm : D.IsAdmissible) (hvanish : ∀ φ, D.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ (J : Fin 4 → Fin 4 → D.PathOn),
      (∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j)) → ∀ i j l, i < j → j < l → ∀ T, 1 ≤ T →
      HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
        Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
    (hbreak : ∀ (J : Fin 4 → Fin 4 → D.PathOn),
      (∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j)) → ∀ i j l, i < j → j < l → ∀ K,
      Δ.IsRegularFamily p J i j l K → HasEvenBreakings J i j l K)
    (hhom : ∀ (J : Fin 4 → Fin 4 → D.PathOn),
      (∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j)) → ∀ i j l, i < j → j < l → ∀ K K',
      Δ.IsRegularFamily p J i j l K → Δ.IsRegularFamily p J i j l K' →
      Δ.HasEvenHomotopyEnds J i j l K K')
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
  refine Δ.triangles_and_associativity_of_parities hz hadm hvanish
    (P := fun i j P' => ∀ h : i < j, Δ.IsGoodPath p i j h.ne P')
    (fun i j hij => ?_) (F := Δ.IsRegularFamily p) (fun J hJ i j l hij hjl => ?_)
    (fun i j P' hij h x y => (h hij).finite x y)
    (fun J hJ => hbreak J fun i j h => hJ i j h h)
    (fun J hJ => hhom J fun i j h => hJ i j h h)
    fun J hJ => hassoc J fun i j h => hJ i j h h
  · obtain ⟨G, hGδ, hd, hG⟩ := Δ.holdsForGenericPath_isGoodPath hp hp' hij.ne (hadm.pair hij.ne)
    exact ⟨G, hGδ, hd, fun P' hP' _ => hG P' hP'⟩
  · have hgood : ∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j) := fun i j h => hJ i j h h
    have hil := hij.trans hjl
    intro T hT
    obtain ⟨hex, G, hGδ, hd, hG⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij.ne
      hjl.ne hil.ne (hgood i j hij).path (hgood j l hjl).path (hgood i l hil).path hp hp'
      (fun T _ => Δ.hasTriangleCoefficients hij.ne hjl.ne _ _ _ T)
      (fun T hT => hfred J hgood i j l hij hjl T hT) T hT
    exact ⟨hex, G, hGδ, hd, fun L hL => ⟨hG L hL, T, hT, L.2⟩⟩

end FloerAnalysis.MultiAnalyticData
