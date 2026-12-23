/-
Proof that holomorphic triangles give filtered chain maps that compose associatively.
-/
import Canon.FloerAnalysis.TrianglesAndAssociativity.Statements
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleEndsAssembly
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleReduction

/-!
# Holomorphic triangles and associativity, proved

Levels exist and are unique up to a shift.  For generic paths and generic families over the
triangle the triangle maps are filtered chain maps, independent of the families up to filtered
homotopy, and associative up to filtered homotopy.
-/

open Set HeegaardFloer
open scoped Manifold ENNReal TensorProduct

namespace FloerAnalysis

-- The statement's imports find the norm of `ℂ` through `NormedField`; elaborate to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2500] Real.semiring

/-- Holomorphic triangles give filtered chain maps that compose associatively.

Route: Ozsváth and Szabó, Theorem 8.12, Proposition 8.13 and Theorem 8.16.  Levels exist
(`exists_isLevelSystem`) and differ by shifts (`isLevelSystem_iff_isLevelShift_sub`); the three
identities follow from parities of ends (`triangles_and_associativity_of_parities`).  No Sard–Smale
theorem is used: good paths are generic by `holdsForGenericPath_isGoodPath` and regular families
over them by `holdsForGenericTriangleFamily_hasRegularTriangles`, both from finitely many
perturbations and the finite-dimensional theorem of Sard.  The ends of triangles of index one are
counted by `hasEvenBreakings_of_regular` (compactness and gluing at the three vertices), those
along a regular path of families by `hasEvenHomotopyEnds_of_regular`, and those of rectangles of
one family plumbed from the four and perturbed by `hasEvenAssociativityEnds_of_regular`.
Coefficients lie in a field of two elements, so no orientations enter. -/
theorem triangles_and_associativity_proved (D : MultiDiagram 4) (Δ : MultiAnalyticData D)
    (z : Finset D.Surface) (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    (hadm : D.IsAdmissible)
    (hvanish : ∀ φ, D.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    (∃ A, D.IsLevelSystem z A) ∧
      (∀ A A', D.IsLevelSystem z A → (D.IsLevelSystem z A' ↔ D.IsLevelShift (A' - A))) ∧
      Δ.HoldsForGenericPaths fun (J : Fin 4 → Fin 4 → ℝ →
          ∀ x : SymmetricProductSpace D.Surface D.d,
          TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) =>
        Δ.HoldsForGenericTriangleFamilies J fun (K K' : Fin 4 → Fin 4 → Fin 4 → ℂ →
            ∀ x : SymmetricProductSpace D.Surface D.d,
              TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) =>
        ∀ A, D.IsLevelSystem z A →
        let f := fun i j l (L : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
            TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) =>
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
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  exact Δ.triangles_and_associativity_of_rectangles hz hadm hvanish hp hp'
    fun J hJ A hA i j l o hij hjl hlo K₁ K₂ K₃ K₄ h₁ h₂ h₃ h₄ =>
      Δ.hasEvenAssociativityEnds_of_regular hadm hz hp hp' hJ hA hij hjl hlo h₁ h₂ h₃ h₄ he

end FloerAnalysis
