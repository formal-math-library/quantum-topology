/-
The universal construction of a modular category, and the semion category.
-/
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Theory
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# The semion theory

The spaces and maps of the Reshetikhin–Turaev graph field theory of a modular category are the
universal construction on the numbers of the category.  The semion category is modular of dimension
`2`, so it has such a theory for each square root of `2`.

## Main results

* `Checks.exists_isGraphTQFT_semion`: the theory of the semion category as data.
* `Checks.exists_isUniversalConstruction_of_isModular`: the universal construction on the numbers
  of a modular category.
* `Checks.exists_isUniversalConstruction_semion`: that of the semion category.
-/

open CategoryTheory MonoidalCategory DGGPR TensorCat
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

universe v u

namespace Checks

/-- **The graph field theory of the semion category** exists for each square root of `2`. -/
theorem exists_isGraphTQFT_semion {D : ℂ} (hD : D ^ 2 = 2) :
    ∃ (obj : DecoratedSurface (VecG ℂ (toCocycle VecG.semion)) → ModuleCat.{0} ℂ)
      (map : ∀ {S T : DecoratedSurface (VecG ℂ (toCocycle VecG.semion))},
        DecoratedCobordism S T → (obj S ⟶ obj T))
      (μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
      ReshetikhinTuraev.IsGraphTQFT ℂ (VecG.twist VecG.semion) D obj map μ u := by
  have hdim : premodularDim ℂ (VecG.twist VecG.semion) = 2 := by
    simp [VecG.premodularDim_twist]
  obtain ⟨Z, -⟩ := DefectTQFT.RT.exists_rtTheory_of_isModular VecG.isModular_semion
    (hD.trans hdim.symm)
  exact ⟨Z.obj, Z.map, Z.μ, Z.unit, Z.isGraphTQFT⟩

/-- **The universal construction on the numbers of a modular category**: for each square root `D` of
its dimension there is a function `τ` of closed cobordisms whose value on every connected one is the
number `τ(M, T, n)` of the category, and there are spaces, maps and a unit that are the universal
construction on `τ`. -/
theorem exists_isUniversalConstruction_of_isModular {k : Type v} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (hθ : IsModular k θ)
    (hD : D ^ 2 = premodularDim k θ) :
    ∃ (τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
          DecoratedSurface.empty → k)
      (obj : DecoratedSurface C → ModuleCat.{v} k)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty),
      ReshetikhinTuraev.IsUniversalConstruction k τ obj map u ∧
        ∀ X, ConnectedSpace X.toBordismB.carrier →
          ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
            (∃ z, ReshetikhinTuraev.IsGraphInvariant k θ D T X.weight z) ∧
              ∀ z, ReshetikhinTuraev.IsGraphInvariant k θ D T X.weight z → τ X = z := by
  obtain ⟨Z, -⟩ := DefectTQFT.RT.exists_rtTheory_of_isModular hθ hD
  refine ⟨_, Z.obj, Z.map, Z.unit, Z.isGraphTQFT.2.1, fun X hX => ?_⟩
  obtain ⟨T, hT, hex, hval⟩ := Z.isGraphTQFT.2.2 X hX
  refine ⟨T, hT, hex, fun z hz => ?_⟩
  simpa using congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
    (hval z hz)

/-- **The universal construction on the numbers of the semion category**: for each square root `D`
of `2` there is a function `τ` of closed cobordisms whose value on every connected one is the
number `τ(M, T, n)` of the semion category, and there are spaces, maps and a unit that are the
universal construction on `τ`. -/
theorem exists_isUniversalConstruction_semion {D : ℂ} (hD : D ^ 2 = 2) :
    ∃ (τ : DecoratedCobordism
          (DecoratedSurface.empty : DecoratedSurface (VecG ℂ (toCocycle VecG.semion)))
          DecoratedSurface.empty → ℂ)
      (obj : DecoratedSurface (VecG ℂ (toCocycle VecG.semion)) → ModuleCat.{0} ℂ)
      (map : ∀ {S T : DecoratedSurface (VecG ℂ (toCocycle VecG.semion))},
        DecoratedCobordism S T → (obj S ⟶ obj T))
      (u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty),
      ReshetikhinTuraev.IsUniversalConstruction ℂ τ obj map u ∧
        ∀ X, ConnectedSpace X.toBordismB.carrier →
          ∃ T : RibbonGraphB.InManifold _ X.toBordismB.orientation, X.HasClosedGraph T ∧
            (∃ z, ReshetikhinTuraev.IsGraphInvariant ℂ (VecG.twist VecG.semion) D T X.weight z) ∧
              ∀ z, ReshetikhinTuraev.IsGraphInvariant ℂ (VecG.twist VecG.semion) D T X.weight z →
                τ X = z :=
  exists_isUniversalConstruction_of_isModular VecG.isModular_semion
    (hD.trans (by simp [VecG.premodularDim_twist]))

end Checks
