/-
The two-handle maps of the triples of a quadruple on hat homology.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.CycleMap
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice

/-!
# The maps of subordinate triples under a slide

For three families and a cycle of the last two the rigid triangles give a map of hat homology,
the map of the two-handles of a subordinate triple.  In a quadruple `(α, β, γ, γ')` with the
facts of the theorem on triangles, the composite of the map of `(α, β, γ)` with that of
`(α, γ, γ')` is the map of `(α, β, γ')` when the product of the cycles is homologous to the
third one.  So a change of the framings `γ` by isotopies and handleslides composes the map with
that of the move, and the map read in the system does not change.

## Main definitions

* `FloerAnalysis.TwoHandle.triangleHomologyMap`: the map of a triple and a cycle.
* `FloerAnalysis.TwoHandle.quadrupleMap`: that of a triple of a quadruple.

## Main results

* `FloerAnalysis.TwoHandle.triangleHomologyMap_comp`: the composite in a quadruple.
* `FloerAnalysis.TwoHandle.triangleHomologyMap_eq_symm_comp`: invariance under a slide.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis.TwoHandle

variable {Q : MultiDiagram 4}
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}

/-- The hat differential of a pair of families of the quadruple for its path. -/
abbrev pairDifferential (Q : MultiDiagram 4)
    (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x)
    {i j : Fin 4} (h : i < j) :
    (Q.Generator i j →₀ ZMod 2) →ₗ[ZMod 2] (Q.Generator i j →₀ ZMod 2) :=
  (Q.pair i j h.ne).hatDifferential (J i j)

/-- The triangle map of the three families commutes with the differentials. -/
def IsTriangleChainMap (Q : MultiDiagram 4)
    (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x)
    (K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x)
    {i j l : Fin 4} (hij : i < j) (hjl : j < l) : Prop :=
  pairDifferential Q J (hij.trans hjl) ∘ₗ HS.tri Q K i j l =
    HS.tri Q K i j l ∘ₗ
      tensorDifferential (pairDifferential Q J hij) (pairDifferential Q J hjl)

/-- The map of hat homology of a triple and a cycle of its last two families. -/
def triangleHomologyMap {i j l : Fin 4} (hij : i < j) (hjl : j < l)
    (hf : IsTriangleChainMap Q J K hij hjl) (θ : LinearMap.ker (pairDifferential Q J hjl)) :
    differentialHomology (pairDifferential Q J hij) →ₗ[ZMod 2]
      differentialHomology (pairDifferential Q J (hij.trans hjl)) :=
  cycleMap hf θ

/-- The facts of the theorem on triangles make every triangle map a chain map. -/
theorem isTriangleChainMap_of_triangleFacts (h : HS.TriangleFacts Q ∅ J K) {i j l : Fin 4}
    (hij : i < j) (hjl : j < l) : IsTriangleChainMap Q J K hij hjl :=
  ((h _ (HS.isLevelSystem_zero Q)).1 i j l hij hjl).1

/-- The map of a triple of a quadruple with the facts of the theorem on triangles. -/
abbrev quadrupleMap (h : HS.TriangleFacts Q ∅ J K) {i j l : Fin 4} (hij : i < j) (hjl : j < l)
    (θ : LinearMap.ker (pairDifferential Q J hjl)) :
    differentialHomology (pairDifferential Q J hij) →ₗ[ZMod 2]
      differentialHomology (pairDifferential Q J (hij.trans hjl)) :=
  triangleHomologyMap hij hjl (isTriangleChainMap_of_triangleFacts h hij hjl) θ

variable (h : HS.TriangleFacts Q ∅ J K)
  (θ : LinearMap.ker (pairDifferential Q J (show (1 : Fin 4) < 2 by decide)))
  (θ' : LinearMap.ker (pairDifferential Q J (show (2 : Fin 4) < 3 by decide)))
  (θ'' : LinearMap.ker (pairDifferential Q J (show (1 : Fin 4) < 3 by decide)))

/-- **The composite of the maps of two triples** is that of the third one, for a cycle homologous
to the product of their cycles. -/
theorem triangleHomologyMap_comp
    (hprod : HS.tri Q K 1 2 3 (θ.1 ⊗ₜ θ'.1) - θ''.1 ∈
      LinearMap.range (pairDifferential Q J (show (1 : Fin 4) < 3 by decide))) :
    quadrupleMap h (i := 0) (by decide) (by decide) θ' ∘ₗ
        quadrupleMap h (i := 0) (by decide) (by decide) θ =
      quadrupleMap h (i := 0) (by decide) (by decide) θ'' := by
  obtain ⟨H, -, hH⟩ := (h _ (HS.isLevelSystem_zero Q)).2
  exact cycleMap_comp _ _ _ hH θ θ' θ'' hprod

/-- **Invariance under a slide**: when the triangle map `e` of the move from the third family to
the fourth one is bijective, the map of the first triple is that of the slid one followed by the
inverse of `e`. -/
theorem triangleHomologyMap_eq_symm_comp
    (hprod : HS.tri Q K 1 2 3 (θ.1 ⊗ₜ θ'.1) - θ''.1 ∈
      LinearMap.range (pairDifferential Q J (show (1 : Fin 4) < 3 by decide)))
    (e : differentialHomology (pairDifferential Q J (show (0 : Fin 4) < 2 by decide)) ≃ₗ[ZMod 2]
      differentialHomology (pairDifferential Q J (show (0 : Fin 4) < 3 by decide)))
    (he : e.toLinearMap = quadrupleMap h (i := 0) (by decide) (by decide) θ') :
    quadrupleMap h (i := 0) (by decide) (by decide) θ =
      e.symm.toLinearMap ∘ₗ quadrupleMap h (i := 0) (by decide) (by decide) θ'' := by
  rw [← triangleHomologyMap_comp h θ θ' θ'' hprod, ← he, ← LinearMap.comp_assoc,
    LinearEquiv.comp_coe, e.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.id_comp]

end FloerAnalysis.TwoHandle

end
