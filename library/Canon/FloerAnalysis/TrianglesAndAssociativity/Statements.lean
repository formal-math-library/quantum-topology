/-
Holomorphic triangles give filtered chain maps that compose associatively.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.MultiDiagram
import Canon.FloerAnalysis.TriangleLevels
import Canon.FloerAnalysis.TriangleMap
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure

/-!
# Holomorphic triangles and associativity

For an admissible quadruple of families of circles the triangle maps of its four triples respect
compatible filtration levels, are chain maps whose filtered homotopy classes do not depend on the
families of structures, and satisfy associativity up to filtered homotopy.
-/

open scoped Manifold TensorProduct

namespace FloerAnalysis

/-- **Holomorphic triangles and associativity.** Let `D` be an admissible pointed quadruple with
data `Δ` and `z` a finite set of points off the circles whose total multiplicity vanishes on every
multi-periodic domain that vanishes at all basepoints.  Levels compatible with all `w`-free discs
and triangles exist, and they are unique up to a shift of levels.  For generic paths `J` of the
six pairs, any two choices `K`, `K'` of generic families over the triangle for the four triples
and any such levels `A`: the rigid triangles are finite in number, the triangle map is a chain
map that does not raise the level, those of `K` and `K'` are filtered chain homotopic, and for the
families `i < j < l < m`, which are `α, β, γ, δ`, the map `f_{αγδ} (f_{αβγ} ⊗ 1)` is filtered
chain homotopic to `f_{αβδ} (1 ⊗ f_{βγδ})`.

Catalogue: qt-thm-w-step-floer-triangles-and-associativity
See more: ozsvath-szabo-holomorphic-disks p.77
Convention: levels are rational, the claim being false over the integers; generic is a dense `G_δ` set of paths per pair and, given these, of families per triple and corner size, which exist; families over the rectangle are not quantified: associativity holds for every generic choice over the triangles. -/
theorem triangles_and_associativity (D : MultiDiagram 4) (Δ : MultiAnalyticData D)
    (z : Finset D.Surface) (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, Set.range (D.curve i c))
    (hadm : D.IsAdmissible)
    (hvanish : ∀ φ, D.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    (∃ A, D.IsLevelSystem z A) ∧
      (∀ A A', D.IsLevelSystem z A → (D.IsLevelSystem z A' ↔ D.IsLevelShift (A' - A))) ∧
      Δ.HoldsForGenericPaths fun (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
          TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) =>
        Δ.HoldsForGenericTriangleFamilies J fun (K K' : Fin 4 → Fin 4 → Fin 4 → ℂ →
            ∀ x : SymmetricProductSpace D.Surface D.d,
              TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) =>
        ∀ A, D.IsLevelSystem z A →
        let f := fun i j l (L : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
            TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) =>
          triangleMap (Set.range ∘ D.curve i) (Set.range ∘ D.curve j) (Set.range ∘ D.curve l) D.w L
        let d := fun i j (h : i < j) => (D.pair i j h.ne).hatDifferential (J i j)
        let e := fun i j : Fin 4 => (Finsupp.basisSingleOne :
          Module.Basis (D.Generator i j) (ZMod 2) (D.Generator i j →₀ ZMod 2))
        (∀ i j l (hij : i < j) (hjl : j < l),
          (∀ x y v, (rigidTriangles (Set.range ∘ D.curve i) (Set.range ∘ D.curve j)
            (Set.range ∘ D.curve l) D.w (K i j l) x y v).Finite) ∧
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
              (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap) := sorry

end FloerAnalysis
