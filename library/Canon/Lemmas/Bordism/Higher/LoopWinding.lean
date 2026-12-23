import Canon.Bordism.Higher.ClosedFramedManifold
import Canon.Lemmas.Bordism.Higher.CircleFraming
import Canon.Lemmas.Bordism.Higher.LoopImage
import Canon.Lemmas.HigherCat.MapOverPoint
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# A loop with the cell of the framed circle that is not the framed circle

An object of the looping of a `Γ`-object `B` under the framed one-dimensional bordisms is a
cell of `B⟨1⟩` together with two paths of objects, from the ends of the cell to the base object.
Being a closed framed manifold asks that the object be the image of a loop of the framed
bordisms: the cell and the paths have to come from the bordisms.  This file shows that
the paths matter.  For the constant `Γ`-object on the nerve of a monoid, under the constant map,
every cell is the one vertex, so every loop has the cell of the image of the framed circle; the
image of a loop of the framed bordisms has constant paths; and the loop whose second path is
the edge of a non-unit element is therefore the image of no loop of the framed bordisms.

## Main definitions

* `HigherBord.windingSpace`: the nerve of the multiplicative monoid of natural numbers, with
  its vertex `windingVertex` and its edge `windingEdge` of the element `0`.
* `HigherBord.windingLoop`: the loop at the vertex whose second path runs along that edge.

## Main results

* `HigherBord.exists_path_objMap_homSpaceMapOfEq`: the paths of the image of an arrow under a
  map of uple simplicial spaces are the images of paths.
* `HigherBord.exists_toCell_eq_and_not_isLoopImage`: a loop with the cell of the image
  of the framed circle that is not the framed circle.
-/

universe w

open CategoryTheory Opposite Bundle HigherCat
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace HigherBord

open MonoidalCategory CartesianMonoidalCategory in
/-- The paths of the image of an arrow are images of paths: for a map `f` of (n+1)-uple
simplicial spaces and an object `γ₀` of the space of arrows from `x` to `x`, the path
component of the image of `γ₀` under the map that `f` induces on spaces of arrows is the path
along `ρ` followed by the map of `f` on pairs of objects, for some map `ρ` from the interval to
the pairs of objects of the source. -/
theorem exists_path_objMap_homSpaceMapOfEq {n : ℕ} {X Y : NUpleSimplicialSpace.{w} (n + 1)}
    (f : X ⟶ Y) {x : X.Obj} {y : Y.Obj} (hx : NUpleSimplicialSpace.objMap f x = y)
    (γ₀ : (X.homSpace x x).Obj) :
    ∃ ρ : Δ[1] ⟶ ((X.curry _⦋0⦌) ⊗ (X.curry _⦋0⦌)).obj (op (zeroIndex n)),
      SSet.yonedaEquiv.symm (NUpleSimplicialSpace.objMap
          (NUpleSimplicialSpace.homSpaceMapOfEq f hx hx) γ₀) ≫ hoPullback.path _ _ =
        pathSpace.ofHom (ρ ≫
          ((((NUpleSimplicialSpace.curryMap f).app (op ⦋0⦌)) ⊗ₘ
            ((NUpleSimplicialSpace.curryMap f).app (op ⦋0⦌))).app (op (zeroIndex n)))) := by
  obtain ⟨ρ, hρ⟩ :=
    pathSpace.exists_ofHom_eq (SSet.yonedaEquiv.symm γ₀ ≫ hoPullback.path _ _)
  refine ⟨ρ, ?_⟩
  rw [← pathSpace.ofHom_map, hρ, ← SSet.yonedaEquiv_symm_comp]
  refine (Category.assoc _ _ _).trans
    ((congrArg (SSet.yonedaEquiv.symm γ₀ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  dsimp only [NUpleSimplicialSpace.homSpaceMapOfEq, hoPullbackFunctor.map]
  exact hoPullback.map_path _ _ _ _ _

/-! ### The nerve of a monoid with a non-unit element -/

/-- The nerve of the one-object category of the multiplicative monoid of natural numbers, in
the universe `w`: a simplicial set with one vertex whose edges are the natural numbers. -/
abbrev windingSpace : SSet.{w} := nerve (SingleObj (ULift.{w} ℕ))

/-- The nerve of the monoid of natural numbers has only one vertex. -/
instance : Subsingleton ((windingSpace.{w}) _⦋0⦌) :=
  (nerveEquiv (C := SingleObj (ULift.{w} ℕ))).subsingleton

/-- The vertex of the nerve of the monoid of natural numbers. -/
def windingVertex : (windingSpace.{w}) _⦋0⦌ :=
  nerveEquiv.symm (SingleObj.star (ULift.{w} ℕ))

/-- The edge of the nerve of the monoid of natural numbers given by the element `0`, which is
not the unit. -/
def windingEdge : (windingSpace.{w}) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star (ULift.{w} ℕ))
    (X₁ := SingleObj.star (ULift.{w} ℕ)) (ULift.up 0)

/-- The map from the interval along the edge of `0` is not constant: the edge is not
degenerate. -/
theorem yonedaEquiv_symm_windingEdge_ne_const (v : (windingSpace.{w}) _⦋0⦌) :
    SSet.yonedaEquiv.symm windingEdge.{w} ≠ SSet.const v := by
  intro h
  have h1 : windingEdge.{w} = SSet.yonedaEquiv (SSet.const v : Δ[1] ⟶ windingSpace.{w}) := by
    rw [← h, Equiv.apply_symm_apply]
  have h2 : SSet.yonedaEquiv (SSet.const v : Δ[1] ⟶ windingSpace.{w}) =
      (windingSpace.{w}).σ 0 v := by
    have h0 : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 :=
      Subsingleton.elim _ _
    have h5 := SSet.yonedaEquiv_comp (𝟙 _) (SSet.const v : Δ[1] ⟶ windingSpace.{w})
    rw [Category.id_comp] at h5
    rw [h5]
    show (windingSpace.{w}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v =
      (windingSpace.{w}).map (SimplexCategory.σ 0).op v
    rw [h0]
  have h3 := eq_one_of_σ_eq_mk₁ (ULift.{w} ℕ) (ULift.up 0) v (h2.symm.trans h1.symm)
  exact absurd (congrArg ULift.down h3) (by decide)

/-! ### The constant `Γ`-object and the winding loop -/

/-- The constant `Γ`-object at the constant simplicial space on the nerve of the monoid of
natural numbers. -/
abbrev windingGamma : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1 :=
  (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 1 windingSpace.{w})

/-- The map from the framed one-dimensional bordisms to the constant `Γ`-object that sends
everything to the vertex. -/
abbrev windingMap : frGammaLift.{w} 1 ⟶ windingGamma.{w} :=
  toConstGamma (frGammaLift.{w} 1) windingVertex.{w}

/-- The framed one-dimensional bordisms, extended by a constant direction and renumbered: the
`Γ`-object that is looped. -/
abbrev frGammaExt : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1) :=
  (frGammaLift.{w} 1 ⋙ NUpleSimplicialSpace.extensionFunctor 1) ⋙ renumberFunctor 1

/-- The constant `Γ`-object, extended by a constant direction and renumbered. -/
abbrev windingExt : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1) :=
  (windingGamma.{w} ⋙ NUpleSimplicialSpace.extensionFunctor 1) ⋙ renumberFunctor 1

/-- The constant map, extended by a constant direction and renumbered. -/
abbrev windingExtMap : frGammaExt.{w} ⟶ windingExt.{w} :=
  Functor.whiskerRight (Functor.whiskerRight windingMap.{w}
    (NUpleSimplicialSpace.extensionFunctor 1)) (renumberFunctor 1)

/-- The winding loop: the object of the looping of the constant `Γ`-object, at the image of the
empty bordism, whose cell is the vertex, whose first path is constant and whose second path
runs along the edge of the element `0`. -/
def windingLoop :
    ((nFoldLoopGamma 1 (windingGamma.{w} ⋙ NUpleSimplicialSpace.extensionFunctor 1)
      (((windingMap.{w}.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (framedCircleLoopBase (𝟙 (frGammaLift.{w} 1))))).obj (1 : ℕ)).Obj :=
  SSet.yonedaEquiv (mapSpace.pathPoint
    (oneFoldExtension (windingGamma.{w}.obj (1 : ℕ))).zeroSlice
    (x := (oneFoldExtension (windingGamma.{w}.obj (1 : ℕ))).objZero
      (gammaBase windingExt.{w}
        (((windingMap.{w}.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
          (framedCircleLoopBase (𝟙 (frGammaLift.{w} 1)))) (1 : ℕ)))
    (y := (oneFoldExtension (windingGamma.{w}.obj (1 : ℕ))).objZero
      (gammaBase windingExt.{w}
        (((windingMap.{w}.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
          (framedCircleLoopBase (𝟙 (frGammaLift.{w} 1)))) (1 : ℕ)))
    (show (windingSpace.{w}) _⦋0⦌ from windingVertex.{w})
    (SSet.const (show (windingSpace.{w}) _⦋0⦌ from windingVertex.{w}))
    (show Δ[1] ⟶ windingSpace.{w} from SSet.yonedaEquiv.symm windingEdge.{w})
    ((SSet.comp_const _ _).trans (congrArg SSet.const
      (@Subsingleton.elim ((windingSpace.{w}) _⦋0⦌) inferInstance _ _)))
    ((SSet.comp_const _ _).trans (congrArg SSet.const
      (@Subsingleton.elim ((windingSpace.{w}) _⦋0⦌) inferInstance _ _)))
    ((intervalVertex_zero_comp_yonedaEquiv_symm windingEdge.{w}).trans (congrArg SSet.const
      (@Subsingleton.elim ((windingSpace.{w}) _⦋0⦌) inferInstance _ _)))
    ((intervalVertex_one_comp_yonedaEquiv_symm windingEdge.{w}).trans (congrArg SSet.const
      (@Subsingleton.elim ((windingSpace.{w}) _⦋0⦌) inferInstance _ _))))

open MonoidalCategory CartesianMonoidalCategory in
/-- The paths of a loop matter: there are a `Γ`-object `B` under the framed one-dimensional
bordisms, with a map `k`, and an object `γ'` of the looping of `B` at the image of the empty
bordism such that the cell under `γ'` is the cell under the image of the loop over the framed
circle, and yet `γ'` is not the circle with its tangent framing.  Here `B` is
constant at the nerve of the monoid of natural numbers and `k` is the constant map, so that
every cell is the one vertex, and `γ'` is the winding loop: the image of a loop of the framed
bordisms has constant paths, and the second path of `γ'` is an edge that is not degenerate. -/
theorem exists_toCell_eq_and_not_isLoopImage :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (k : frGammaLift.{w} 1 ⟶ B)
      (γ' : ((nFoldLoopGamma 1 (B ⋙ NUpleSimplicialSpace.extensionFunctor 1)
        (((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
          (framedCircleLoopBase (𝟙 (frGammaLift.{w} 1))))).obj (1 : ℕ)).Obj),
      (NUpleSimplicialSpace.iteratedLooping.toCell 1 _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌) γ' =
          (NUpleSimplicialSpace.iteratedLooping.toCell 1 _ _ (fun _ => ⦋0⦌)).app (op ⦋0⦌)
            (framedLoopImage k (framedCircleLoop (𝟙 (frGammaLift.{w} 1)))) ∧
        ¬ PBordFrGamma.IsLoopImage k γ' (Manifold.OverHalfSpace 1 Circle)
          circleTangentFraming := by
  refine ⟨windingGamma.{w}, windingMap.{w}, windingLoop.{w}, ?_, ?_⟩
  · exact @Subsingleton.elim ((windingSpace.{w}) _⦋0⦌) inferInstance _ _
  · rintro ⟨e, h, γ₀, -, himg⟩
    have hx : NUpleSimplicialSpace.objMap (windingExtMap.{w}.app (1 : ℕ))
        (gammaBase frGammaExt.{w} e (1 : ℕ)) =
        gammaBase windingExt.{w}
          (((windingMap.{w}.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
            (framedCircleLoopBase (𝟙 (frGammaLift.{w} 1)))) (1 : ℕ) :=
      objMap_app_gammaBase_of_eq windingExtMap.{w} h (1 : ℕ)
    obtain ⟨ρ, h1⟩ :=
      exists_path_objMap_homSpaceMapOfEq (windingExtMap.{w}.app (1 : ℕ)) hx γ₀
    have h2 : NUpleSimplicialSpace.objMap (NUpleSimplicialSpace.homSpaceMapOfEq
        (windingExtMap.{w}.app (1 : ℕ)) hx hx) γ₀ = windingLoop.{w} := himg
    rw [h2] at h1
    have h3 : SSet.yonedaEquiv.symm windingLoop.{w} ≫ hoPullback.path _ _ =
        pathSpace.ofHom (lift (SSet.const windingVertex.{w})
          (SSet.yonedaEquiv.symm windingEdge.{w})) :=
      (congrArg (· ≫ hoPullback.path _ _) (Equiv.symm_apply_apply SSet.yonedaEquiv _)).trans
        (hoPullback.mk_path _ _ _ _ _)
    have h4 := pathSpace.ofHom_injective (h3.symm.trans h1)
    have hc :
        ((NUpleSimplicialSpace.curryMap (windingExtMap.{w}.app (1 : ℕ))).app (op ⦋0⦌) ⊗ₘ
          (NUpleSimplicialSpace.curryMap (windingExtMap.{w}.app (1 : ℕ))).app (op ⦋0⦌)).app
            (op (zeroIndex 1)) ≫ snd windingSpace.{w} windingSpace.{w} =
          SSet.const windingVertex.{w} :=
      (tensorHom_snd
        (SSet.const windingVertex.{w} :
          ((frGammaExt.{w}.obj (1 : ℕ)).curry _⦋0⦌).obj (op (zeroIndex 1)) ⟶
            windingSpace.{w})
        (SSet.const windingVertex.{w} :
          ((frGammaExt.{w}.obj (1 : ℕ)).curry _⦋0⦌).obj (op (zeroIndex 1)) ⟶
            windingSpace.{w})).trans
        (SSet.comp_const _ _)
    have h5 : SSet.yonedaEquiv.symm windingEdge.{w} = SSet.const windingVertex.{w} :=
      (lift_snd (SSet.const windingVertex.{w})
          (SSet.yonedaEquiv.symm windingEdge.{w})).symm.trans
        ((congrArg (· ≫ snd windingSpace.{w} windingSpace.{w}) h4).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (ρ ≫ ·) hc).trans (SSet.comp_const _ _))))
    exact yonedaEquiv_symm_windingEdge_ne_const _ h5

end HigherBord
