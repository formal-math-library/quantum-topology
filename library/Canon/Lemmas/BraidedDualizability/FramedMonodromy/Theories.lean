/-
The monodromies of mapping loops on the value of a framed field theory.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.MappingLoops
import Canon.Lemmas.PrTensor.FramedBordismFaces
import Canon.PrTensor.FramedFieldTheory

/-!
# Monodromies in framed field theories of dimensions 2 and 3

At a marked closed framed manifold `M` a framed field theory sends the loops of a mapping class
to one automorphism of the value of `M`, multiplicatively in the class. So the framed mapping class
group acts on the value through its loops, whichever loops are taken.

## Main results

* `BraidedDualizability.FFT.exists_monoidHom_monodromy_two`,
  `exists_monoidHom_monodromy_three`: the homomorphism whose values they are.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor HigherBord
open scoped Manifold ContDiff

namespace BraidedDualizability.FFT

section Two

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 2) M]
  {Fr : (x : M) → EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) x}
  {hFr : Manifold.IsTangentFraming Fr}
  {p : (((framedBord.{u} 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌}

/-- The monodromies of the mapping loops at a marked closed framed surface under a framed
2-dimensional field theory are the values of a homomorphism from the framed mapping class group
to the endomorphisms of the value of the surface. -/
theorem exists_monoidHom_monodromy_two {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3}
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj)
    (hp : PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr)
    {r : ℕ} {j : M → (Fin r → ℝ) × (Fin 2 → ℝ)}
    (hj : PBordFrGamma.IsMarking (ULift.down p) M Fr j) :
    ∃ m : Manifold.FramedMCG hFr →* End (hoCat.mk (objMap
        (@symmMonoidalFun.closedCellsValue 2 1 _ _ Z)
        (@closedCells.ofCell 1 2 (framedBord.{u} 2) (zeroIndex 1) p
            (FramedBordism.hasUnitFaces_two hp)))),
      ∀ (a : Manifold.FramedMCG hFr)
        (q : Δ[1] ⟶ (@closedCells 1 2 (framedBord.{u} 2)).zeroSlice _⦋0⦌)
        (h₀ : intervalVertex 0 ≫ q = SSet.const
          ((@closedCells 1 2 (framedBord.{u} 2)).objZero
          (@closedCells.ofCell 1 2 (framedBord.{u} 2) (zeroIndex 1) p
            (FramedBordism.hasUnitFaces_two hp))))
        (h₁ : intervalVertex 1 ≫ q = SSet.const
          ((@closedCells 1 2 (framedBord.{u} 2)).objZero
          (@closedCells.ofCell 1 2 (framedBord.{u} 2) (zeroIndex 1) p
            (FramedBordism.hasUnitFaces_two hp)))),
        PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
          (q ≫ @closedCells.toCell 1 2 (framedBord.{u} 2)
            ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) M hFr j a →
          (hoCat.map (@symmMonoidalFun.closedCellsValue 2 1 _ _ Z)).map
            (hoCat.homOfPath q h₀ h₁) = m a :=
  (exists_monoidHom_monodromy 2 Z
    (extendedFrGamma.contraction (n := 2) (loopBaseObj (k := 2) (F := framedBord.{u} 2) p))
    (fun L => extendedFrGamma.isComponentwiseMono_emptyBoundaryIncl (n := 2) _ L) p
    (FramedBordism.hasUnitFaces_two hp)
    (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) M hFr j a)
    fun _ _ μ hone hmul => exists_monoidHom_edges (n := 2) p hp hj μ hone hmul).imp
      fun _ h a q h₀ h₁ => h a q (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

end Two

section Three

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M]
  {Fr : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) x}
  {hFr : Manifold.IsTangentFraming Fr}
  {p : (((framedBord.{u} 3).obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}

/-- The monodromies of the mapping loops at a marked closed framed 3-manifold under a framed
3-dimensional field theory are the values of a homomorphism from the framed mapping class group
to the endomorphisms of the value of the manifold. -/
theorem exists_monoidHom_monodromy_three {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj)
    (hp : PBordFrGamma.IsClosedFramedManifold (ULift.down p) M Fr)
    {r : ℕ} {j : M → (Fin r → ℝ) × (Fin 3 → ℝ)}
    (hj : PBordFrGamma.IsMarking (ULift.down p) M Fr j) :
    ∃ m : Manifold.FramedMCG hFr →* End (hoCat.mk (objMap
        (@symmMonoidalFun.closedCellsValue 3 1 _ _ Z)
        (@closedCells.ofCell 1 3 (framedBord.{u} 3) (zeroIndex 1) p
            (FramedBordism.hasUnitFaces_three hp)))),
      ∀ (a : Manifold.FramedMCG hFr)
        (q : Δ[1] ⟶ (@closedCells 1 3 (framedBord.{u} 3)).zeroSlice _⦋0⦌)
        (h₀ : intervalVertex 0 ≫ q = SSet.const
          ((@closedCells 1 3 (framedBord.{u} 3)).objZero
          (@closedCells.ofCell 1 3 (framedBord.{u} 3) (zeroIndex 1) p
            (FramedBordism.hasUnitFaces_three hp))))
        (h₁ : intervalVertex 1 ≫ q = SSet.const
          ((@closedCells 1 3 (framedBord.{u} 3)).objZero
          (@closedCells.ofCell 1 3 (framedBord.{u} 3) (zeroIndex 1) p
            (FramedBordism.hasUnitFaces_three hp)))),
        PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
          (q ≫ @closedCells.toCell 1 3 (framedBord.{u} 3)
            ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) M hFr j a →
          (hoCat.map (@symmMonoidalFun.closedCellsValue 3 1 _ _ Z)).map
            (hoCat.homOfPath q h₀ h₁) = m a :=
  (exists_monoidHom_monodromy 3 Z
    (extendedFrGamma.contraction (n := 3) (loopBaseObj (k := 3) (F := framedBord.{u} 3) p))
    (fun L => extendedFrGamma.isComponentwiseMono_emptyBoundaryIncl (n := 3) _ L) p
    (FramedBordism.hasUnitFaces_three hp)
    (fun a γ => PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv γ)) M hFr j a)
    fun _ _ μ hone hmul => exists_monoidHom_edges (n := 3) p hp hj μ hone hmul).imp
      fun _ h a q h₀ h₁ => h a q (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

end Three

end BraidedDualizability.FFT
