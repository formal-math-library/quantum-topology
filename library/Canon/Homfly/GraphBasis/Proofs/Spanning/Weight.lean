/-
The weight of a filling scales its vector.
-/
import Canon.Homfly.GraphBasis.Proofs.Setting
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnit
import Canon.Lemmas.DGGPR.Operations.Gluing
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The weight of a filling

A change of the weight of a filling is a gluing with a weighted cylinder of the empty surface, so
it multiplies the vector of the filling by a number.

## Main results

* `SkeinStructure.GraphBasis.IsLocalTheory.exists_fillingVector_weight`.
-/

open CategoryTheory MonoidalCategory DGGPR
open scoped Manifold

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty} {S : DecoratedSurface C}

/-- **The weight scales.** Fillings that differ in the weight alone have proportional vectors. -/
theorem IsLocalTheory.exists_fillingVector_weight (hT : IsLocalTheory θ obj map μ u)
    (W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) (m n : ℤ) :
    ∃ c : k, fillingVector map u (⟨W, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
      c • fillingVector map u (⟨W, T, m⟩ : DecoratedCobordism DecoratedSurface.empty S) := by
  set M : DecoratedCobordism DecoratedSurface.empty S := ⟨W, T, m⟩
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl
    (DecoratedSurface.empty : DecoratedSurface C)
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing I M
  set I' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty :=
    ⟨I.toBordismB, I.graph, I.weight + (n - m)⟩
  have hg : I'.IsGluing M ⟨X.toBordismB, X.graph, X.weight + (n - m)⟩ := by
    obtain ⟨j₁, j₂, h1, h2, h3, h4, β, hβ, hw⟩ := hX
    exact ⟨j₁, j₂, h1, h2, h3, h4, β, hβ, by show X.weight + (n - m) = _; rw [hw]; ring⟩
  obtain ⟨ψ, hψ, hfig, hw⟩ := DecoratedCobordism.refl_gluing hI hX
  have hd : (⟨X.toBordismB, X.graph, X.weight + (n - m)⟩ :
      DecoratedCobordism DecoratedSurface.empty S).IsDiffeomorphic ⟨W, T, n⟩ := by
    refine ⟨ψ, hψ, hfig, ?_⟩
    show X.weight + (n - m) = n
    rw [show X.weight = m from hw]
    ring
  refine ⟨(u.inv).hom ((u.hom ≫ map I').hom (1 : k)), ?_⟩
  rw [fillingVector, ← hT.functor.map_congr _ _ hd, hT.functor.map_comp _ _ _ hg, ← Category.assoc]
  set y := (u.hom ≫ map I').hom (1 : k)
  have hy : u.hom.hom (u.inv.hom y) = y := by simp
  show (map M).hom y = u.inv.hom y • fillingVector map u M
  conv_lhs => rw [← hy]
  rw [fillingVector, ← map_smul]
  refine congrArg (map M).hom ?_
  exact congrArg u.hom.hom (mul_one (u.inv.hom y)).symm

end SkeinStructure.GraphBasis

end
