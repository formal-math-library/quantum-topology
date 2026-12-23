import Canon.CobordismSingularities.Proofs.Structured.Assembly.EvalPairs
import Canon.CobordismSingularities.Proofs.Structured.Assembly.OrbitCocartesian
import Canon.CobordismSingularities.Proofs.Structured.Assembly.ProductSquare
import Canon.CobordismSingularities.Proofs.Structured.Assembly.SuspensionConfig
import Canon.CobordismSingularities.Structured.Proofs.Collar.Export
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeSquare

/-!
# The square of orbits of the products with smoothed fibres

Let families of configurations of a datum be smoothed and let the orbits of configurations of the
point datum and smoothed frames lift to its collar families by a cocartesian square.  When the
encoded products are these lifts of the suspended bordisms seen as configurations, the products
with the smoothed fibres form a cocartesian square with the inclusion of the shorter datum, for
every symmetric monoidal complete target with duals.

## Main results

* `CobordismSingularities.Structured.desc_product_inclusion`: the square of the products commutes.
* `CobordismSingularities.Structured.isCocartesianFor_datum_products`: it is cocartesian.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord
open CobordismLow (PairOrbit.diagram PairOrbit.map PairOrbit.desc)
open CobordismLow.Local
open CobordismSingularities.Collar (pointShape isRotationStable_pointShape configModObj
  configIsModHom lowerModObj lowerIsModHom lowerInclusionIsModHom configOrbitsWith
  lowerOrbitsWith lowerOrbitsIncl)

noncomputable section

namespace CobordismSingularities.Structured

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- **The square of the products commutes**: on orbits the products agree along the inclusions. -/
theorem desc_product_inclusion :
    PairOrbit.desc (F := framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
        (F' := Functor.uncurry.obj X.below.bord) X.product.1.app X.product_natural
        X.product_invariant ≫ Functor.uncurry.map X.inclusion =
      PairOrbit.map (G := orthogonalSing (n - (k + 1))) (suspendedInclusion X)
          (𝟙 X.smoothFrames) ≫
        PairOrbit.desc (F := boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
          (F' := Functor.uncurry.obj X.bord) X.productBdry X.productBdry_natural
          X.productBdry_invariant := by
  refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
  ext z
  induction z using Quot.ind with
  | _ z => exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.product_inclusion d) c) z

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **The square of orbits of the products is cocartesian**, once families of configurations of
the datum are smoothed, the orbits of configurations of the point datum and smoothed frames lift
to its collar families by a cocartesian square, and on representatives the encoded products with
free boundary are the lifts of the suspended bordisms as configurations.  Those of the framed
bordisms then are, the encodings commuting with the inclusions. -/
theorem isCocartesianFor_datum_products (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hs : ∀ m K, Excision.HasConfigSmoothing (Excision.ofShape X.toStructuredShape) m K)
    (hn : n = n - (k + 1) + 1 + k) (hk : k < n)
    {p : lowerOrbitsWith (isRotationStable_pointShape hk) X.smoothFrames ⟶
      (Excision.collarLowerSub (Excision.ofShape X.toStructuredShape)).toDiagram}
    {q : configOrbitsWith (isRotationStable_pointShape hk) X.smoothFrames ⟶
      (Excision.collarSub (Excision.ofShape X.toStructuredShape)).toDiagram}
    (hpq : lowerOrbitsIncl (isRotationStable_pointShape hk) X.smoothFrames ≫ q =
      p ≫ Sub.homOfLE
        (Excision.collarLowerSub_le_collarSub (Excision.ofShape X.toStructuredShape)))
    (hsq : IsCocartesianFor C p
      (lowerOrbitsIncl (isRotationStable_pointShape hk) X.smoothFrames)
      (Sub.homOfLE (Excision.collarLowerSub_le_collarSub (Excision.ofShape X.toStructuredShape)))
      q)
    (hq : ∀ (d : Index n) (c : SimplexCategoryᵒᵖ)
      (x : ((boundaryDiagram (n - (k + 1)) X.length_eq).obj d).obj c) (s : X.smoothFrames.obj c),
      ((Excision.encodeConfig X.toStructuredShape X.length_le X.isLink).app d).app c
          ((X.productBdry d).app c (x, s)) =
        ((q ≫ Excision.collarToConfig (Excision.ofShape X.toStructuredShape)).app d).app c
          (Quot.mk _ (((suspensionConfig hn X.length_eq).app d).app c x, s))) :
    IsCocartesianFor C
      (PairOrbit.desc (F := framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
        (F' := Functor.uncurry.obj X.below.bord) X.product.1.app X.product_natural
        X.product_invariant)
      (PairOrbit.map (G := orthogonalSing (n - (k + 1))) (suspendedInclusion X)
        (𝟙 X.smoothFrames))
      (Functor.uncurry.map X.inclusion)
      (PairOrbit.desc (F := boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _)
        (F' := Functor.uncurry.obj X.bord) X.productBdry X.productBdry_natural
        X.productBdry_invariant) := by
  let hX := isRotationStable_pointShape (n := n) hk
  let _ := configModObj hX
  let _ := lowerModObj hX
  have := configIsModHom hX
  have := lowerIsModHom hX
  have := lowerInclusionIsModHom hX Collar.lowerSub_le_configSub
  have := fun d => isModHom_suspensionConfig hk hn X.length_eq d
  have := fun d => isModHom_suspensionBelowConfig hk hn X.length_eq d
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have hfree := smulApp_smoothFrames_injective X
  let G := orthogonalSing (n - (k + 1))
  let i₁ := Sub.homOfLE (Collar.lowerSub_le_configSub (X := pointShape n k))
  let eP := suspensionBelowConfig hn X.length_eq
  let eQ := suspensionConfig hn X.length_eq
  have he : suspendedInclusion X ≫ eQ = eP ≫ i₁ :=
    cubeProductMap_suspensionConfig hn X.length_eq
  have hl := pairOrbitMap_comm (G := G) (S := X.smoothFrames) he
  refine Excision.isCocartesianFor_of_collarLifts hT hs
    (p := PairOrbit.map (G := G) eP (𝟙 X.smoothFrames) ≫ p)
    (q := PairOrbit.map (G := G) eQ (𝟙 X.smoothFrames) ≫ q) ?_ ?_ ?_
    (desc_product_inclusion X) ?_
  · refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
    ext z
    induction z using Quot.ind with
    | _ z =>
      refine Subtype.ext (Eq.trans (b := (((Functor.uncurry.map X.inclusion ≫
        Excision.encodeConfig X.toStructuredShape X.length_le X.isLink).app d).app c
          ((X.product.1.app d).app c z)).1) rfl ?_)
      refine Eq.trans (congrArg (fun w =>
        (((Excision.encodeConfig X.toStructuredShape X.length_le X.isLink).app d).app c w).1)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (X.product_inclusion d) c) z)) ?_
      refine (congrArg Subtype.val (hq d c _ z.2)).trans ?_
      have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app he d) c) z.1
      refine (congrArg (fun y => (((q ≫ Excision.collarToConfig
        (Excision.ofShape X.toStructuredShape)).app d).app c (Quot.mk _ (y, z.2))).1) e₁).trans ?_
      exact congrArg (fun y =>
        (((Excision.collarToConfig (Excision.ofShape X.toStructuredShape)).app d).app c y).1)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hpq d) c)
          (Quot.mk _ ((eP.app d).app c z.1, z.2)))
  · refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
    ext z
    induction z using Quot.ind with
    | _ z => exact hq d c z.1 z.2
  · rw [Category.assoc, ← hpq, reassoc_of% hl]
    rfl
  · exact (isCocartesianFor_comp_source hT
      (isEquivFor_pairOrbitMap hfree hT eP (isEquivFor_suspensionBelowConfig hn X.length_eq hC hD))
      (isEquivFor_pairOrbitMap hfree hT eQ (isEquivFor_suspensionConfig hn X.length_eq hC hD))
      hl hpq.symm).2 hsq

end CobordismSingularities.Structured
