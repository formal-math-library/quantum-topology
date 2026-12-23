import Canon.CobordismLurie.AnyUniverse
import Canon.Lemmas.HigherCat.ExtendedSingularFiller
import Canon.Lemmas.HigherCat.FixedPointMapHomotopy
import Canon.Lemmas.HigherCat.FreeEquivariantLift
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Equivariant maps into the lifted singular simplices of a weakly contractible space

For a weakly contractible space `P` with an action of `G`, equivariant maps from the universal
space of the lifted singular group to the lifted singular complex of `P` exist in every universe,
and any two of them pull equivariant maps back by homotopic maps.

## Main results

* `CobordismLurie.exists_boundary_filler_liftSSet`
* `CobordismLurie.nonempty_homotopyFixedPoints_liftSSet`
* `CobordismLurie.nonempty_homotopy_precomp_liftSSet`
* `CobordismLurie.nonempty_homotopy_comp_precomp_liftSSet`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial HigherCat

namespace CobordismLurie

section Filler

variable {P : Type} [TopologicalSpace P]

/-- Boundaries in the lifted singular simplices of a weakly contractible space can be filled. -/
theorem exists_boundary_filler_liftSSet (hne : Nonempty P)
    (hP : ∀ (k : ℕ) (x : P), Subsingleton (HomotopyGroup.Pi k P x)) (n : ℕ)
    (f : (∂Δ[n] : SSet.{w}) ⟶ liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P)) :
    ∃ g : Δ[n] ⟶ liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P),
      ∂Δ[n].ι ≫ g = f := by
  let f₀ : (∂Δ[n] : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P :=
    { app := fun c => ↾fun x =>
        (f.app c ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩).down
      naturality := fun c d θ => by
        ext x
        exact congrArg ULift.down (NatTrans.naturality_apply f θ
          ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩) }
  obtain ⟨g₀, hg₀⟩ := extSing.exists_boundary_filler hne hP n f₀
  refine ⟨{ app := fun c => ↾fun x =>
      ULift.up (g₀.app c (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x)))
            naturality := fun c d θ => by
              ext x
              exact congrArg ULift.up (NatTrans.naturality_apply g₀ θ
                (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x))) }, ?_⟩
  ext c x
  exact congrArg ULift.up (congrArg (fun φ => φ.app c
    ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩) hg₀)

end Filler

variable {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]

/-- There is an equivariant map from the universal space of the lifted group to the lifted
singular simplices of a weakly contractible space with an action. -/
theorem nonempty_homotopyFixedPoints_liftSSet (hne : Nonempty P)
    (hP : ∀ (k : ℕ) (x : P), Subsingleton (HomotopyGroup.Pi k P x)) :
    Nonempty ((homotopyFixedPoints
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) :=
  nonempty_equivariantHom_of_free (fun _ p => smulApp_universalSpace_injective _ p)
    (exists_boundary_filler_liftSSet hne hP)

/-- Two equivariant maps from the universal space to the lifted singular complex of a weakly
contractible space pull equivariant maps back by homotopic maps. -/
theorem nonempty_homotopy_precomp_liftSSet (hne : Nonempty P)
    (hP : ∀ (k : ℕ) (x : P), Subsingleton (HomotopyGroup.Pi k P x))
    (Y : SSet.{w}) [ModObj (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)) Y]
    (u u' : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) :
    Nonempty (SSet.Homotopy (homotopyFixedPoints.precomp (Y := Y) u)
      (homotopyFixedPoints.precomp u')) := by
  obtain ⟨e⟩ := nonempty_edge_of_free (fun _ p => smulApp_universalSpace_injective _ p)
    (exists_boundary_filler_liftSSet hne hP) u u'
  obtain ⟨H, h₀, h₁⟩ := equivariantHom.exists_homotopy_precomp (Y := Y) e
  exact ⟨{ h := H
           h₀ := h₀
           h₁ := h₁
           rel := by
             ext _ ⟨⟨_, hx⟩, _⟩
             simp at hx }⟩

/-- So are the composites with a map into the equivariant maps out of the singular complex. -/
theorem nonempty_homotopy_comp_precomp_liftSSet (hne : Nonempty P)
    (hP : ∀ (k : ℕ) (x : P), Subsingleton (HomotopyGroup.Pi k P x))
    {Z : SSet.{w}} (Y : SSet.{w})
    [ModObj (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)) Y]
    (f : Z ⟶ (equivariantHom (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P)) Y).toSSet)
    (u u' : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) :
    Nonempty (SSet.Homotopy (f ≫ homotopyFixedPoints.precomp u)
      (f ≫ homotopyFixedPoints.precomp u')) := by
  obtain ⟨H⟩ := nonempty_homotopy_precomp_liftSSet hne hP Y u u'
  exact ⟨{ h := f ▷ Δ[1] ≫ H.h
           h₀ := by rw [SSet.ι₀_comp_assoc, H.h₀]; rfl
           h₁ := by rw [SSet.ι₁_comp_assoc, H.h₁]; rfl
           rel := by
             ext _ ⟨⟨_, hx⟩, _⟩
             simp at hx }⟩

end CobordismLurie
