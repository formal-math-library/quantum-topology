import Canon.Bordism.Higher.ClosedFramedManifold
import Canon.Lemmas.Bordism.Higher.LoopImage
import Canon.Lemmas.HigherCat.LoopingSlice
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# A loop in the component of the empty manifold that is the image of no loop

For the constant `Γ`-object at the interval, under the map to its last vertex, the loop at that
vertex whose cell is the first vertex and whose two paths run along the interval slides along
the interval to the identity loop, which is the image of the identity loop of the framed
bordisms.  Its cell is no image of a bordism, so it is the image of no loop of framed bordisms.

## Main results

* `HigherBord.exists_π₀_mk_eq_and_not_isLoopImage`
-/

universe w

open CategoryTheory Opposite HigherCat Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

/-- The constant `Γ`-object at the constant simplicial space on the interval. -/
abbrev slideGamma : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1 :=
  (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 1 (Δ[1] : SSet.{w}))

/-- The map from the framed one-dimensional bordisms to the constant `Γ`-object at the interval
that sends everything to the last vertex. -/
abbrev slideMap : frGammaLift.{w} 1 ⟶ slideGamma.{w} :=
  toConstGamma (frGammaLift.{w} 1)
    (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{w}) _⦋0⦌)

/-- The loops that are closed framed manifolds are more than the images of loops: under the
constant map to the last vertex of the interval, some loop in the component of the image of the
identity loop is the image of no loop over a closed framed manifold. -/
theorem exists_π₀_mk_eq_and_not_isLoopImage :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (k : frGammaLift.{w} 1 ⟶ B)
      (γ' : ((nFoldLoopGamma 1 (B ⋙ NUpleSimplicialSpace.extensionFunctor 1)
        (((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
          (framedCircleLoopBase (𝟙 (frGammaLift.{w} 1))))).obj (1 : ℕ)).Obj),
      SSet.π₀.mk γ' = SSet.π₀.mk (framedLoopImage k (framedEmptyLoop (𝟙 _))) ∧
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 1) M] [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 1) M]
          (F : (x : M) → EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) x),
          ¬ PBordFrGamma.IsLoopImage k γ' M F := by
  let b : (slideGamma.{w}.obj (0 : ℕ)).Obj := ((slideMap.{w}.app (0 : ℕ)).app
    (op fun _ => ⦋0⦌)).app (op ⦋0⦌) (framedCircleLoopBase (𝟙 (frGammaLift.{w} 1)))
  let X := (oneFoldExtension (slideGamma.{w}.obj (1 : ℕ))).zeroSlice
  let g := gammaBase ((slideGamma.{w} ⋙ NUpleSimplicialSpace.extensionFunctor 1) ⋙
    renumberFunctor 1) b (1 : ℕ)
  let y : (X _⦋0⦌) _⦋0⦌ := (oneFoldExtension (slideGamma.{w}.obj (1 : ℕ))).objZero g
  let γ : Δ[1] ⟶ X _⦋0⦌ := show Δ[1] ⟶ (Δ[1] : SSet.{w}) from 𝟙 _
  have h₁ : intervalVertex 1 ≫ γ = SSet.const y := Category.comp_id _
  let E := mapSpace.pathEdge X γ h₁
  have hloop : framedLoopImage slideMap.{w} (framedEmptyLoop (𝟙 _)) =
      mapSpace.idPoint X y := by
    refine Eq.trans ?_ (NUpleSimplicialSpace.idHom_eq_idPoint
      (oneFoldExtension (slideGamma.{w}.obj (1 : ℕ))) g)
    exact NUpleSimplicialSpace.objMap_homSpaceMapOfEq_idHom
      ((Functor.whiskerRight (Functor.whiskerRight slideMap.{w}
        (NUpleSimplicialSpace.extensionFunctor 1)) (renumberFunctor 1)).app (1 : ℕ))
      (objMap_app_gammaBase_of_eq (Functor.whiskerRight (Functor.whiskerRight slideMap.{w}
        (NUpleSimplicialSpace.extensionFunctor 1)) (renumberFunctor 1)) rfl (1 : ℕ))
  refine ⟨slideGamma.{w}, slideMap.{w}, SSet.yonedaEquiv (intervalVertex 0 ≫ E), ?_, ?_⟩
  · rw [hloop]
    have e := edgeOfEndpoints E (rfl : intervalVertex 0 ≫ E = _)
      (mapSpace.vertex_one_comp_pathEdge X γ h₁)
    exact SSet.π₀.sound e
  · rintro M _ _ _ _ _ _ _ F ⟨e, h, γ₀, -, himg⟩
    have h0 : (hoPullback.fst _ _).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 0 ≫ E)) =
        (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{w}) _⦋0⦌) :=
      (SSet.yonedaEquiv_comp (intervalVertex 0 ≫ E) _).symm.trans
        ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
          ((congrArg (intervalVertex 0 ≫ ·) (hoPullback.mk_fst _ _ _ _ _)).trans
            (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _))
    have h1 := congrArg (fun t => t.app (op ⦋0⦌) γ₀)
      (HigherCat.NUpleSimplicialSpace.iteratedLoopingMap_app_comp_toCell 1
        ((Functor.whiskerRight (Functor.whiskerRight slideMap.{w}
          (NUpleSimplicialSpace.extensionFunctor 1)) (renumberFunctor 1)).app (1 : ℕ))
        (objMap_app_gammaBase_of_eq (Functor.whiskerRight (Functor.whiskerRight slideMap.{w}
          (NUpleSimplicialSpace.extensionFunctor 1)) (renumberFunctor 1)) h (1 : ℕ))
        (fun _ => ⦋0⦌))
    have h2 : (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{w}) _⦋0⦌) =
        SSet.stdSimplex.obj₀Equiv.symm 1 :=
      h0.symm.trans ((congrArg ((hoPullback.fst _ _).app (op ⦋0⦌)) himg.symm).trans
        (h1.trans (HigherCat.const_app_vertex _ _)))
    exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective h2) (by decide)

end HigherBord
