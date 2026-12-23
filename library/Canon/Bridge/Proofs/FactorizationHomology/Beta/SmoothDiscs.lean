/-
The value at a surface from the tensor products over fibres on disjoint unions of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.Components
import Canon.Bridge.Proofs.FactorizationHomology.Beta.Map
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.RepExtension.SmoothBasis

/-!
# Universal cocones from the representations of powers

Let a linear functor on disjoint unions of planes receive, for every cover by planes, a universal
functor of that many copies of the comodules, in which the functor of a morphism is the tensor
product over the fibres of its map of planes, coherently.  Then a bicolimit of the disc algebra
of representations of powers over a copy of a surface is the value of a universal cocone at the
surface.

## Main results

* `FactorizationHomology.Bridge.exists_smoothDiscsMap`: the map of diagrams.
* `FactorizationHomology.Bridge.exists_universal_of_repBicolimit`: the universal cocone.
-/

universe u w

open CategoryTheory Limits Bicategory PrTensor
open scoped Pseudofunctor.StrongTrans
open Canon (AlgebraicRep groupFunctorPi affineGroupPoints DiscOpens discRestrict)

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [Field k] {H : Type w} [CommRing H] [HopfAlgebra k H] (T : SubsetTensor k H)
  {F : DiskFunctor.{w, w + 1} (C := Surface.{u} false) (Surface.continuous_comp false)
    (Surface.IsDiskUnion false)} (L : F.LinearStructure k)

/-- A value of a linear functor on disks, as a locally presentable linear category. -/
abbrev valuePr (D : {D : Surface.{u} false // D.IsDiskUnion false}) : Pr.{w, w, w+1} k :=
  letI := L.preadditive D
  letI := L.linear D
  haveI := L.isLocallyPresentable D
  ⟨F.obj D⟩

variable (μ : ∀ (D : {D : Surface.{u} false // D.IsDiskUnion false}) (c : DiskCover D.1),
    Variables k H c.card ⥤ (valuePr L D).carrier)
  (θ : ∀ {D D' : {D : Surface.{u} false // D.IsDiskUnion false}} (c : DiskCover D.1)
    (c' : DiskCover D'.1) (f : D.1 ⟶ D'.1),
      μ D c ⋙ (F.map D D').obj ⟨f⟩ ≅ T.fibreValue (c.index c' f) ⋙ μ D' c')

variable {M : Surface.{u} false} {M₀ : Type w} [TopologicalSpace M₀] (e : M ≃ₜ M₀)
  (hμ : ∀ D c, IsUniversal (piTests fun _ : Fin c.card => idTests (comodPr k H))
    (idTests (valuePr L D)) (μ D c))
  (θ_id : ∀ (D : {D : Surface.{u} false // D.IsDiskUnion false}) (c : DiskCover D.1)
    (υ : T.fibreValue (c.index c (𝟙 D.1)) ≅ 𝟭 _),
    (∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j)
      (T.fibrePure (c.index c (𝟙 D.1)) x v j) = v j) →
    ∀ x, (θ c c (𝟙 D.1)).hom.app x ≫ (μ D c).map (υ.hom.app x) =
      (F.mapId D).hom.app ((μ D c).obj x))
  (θ_comp : ∀ {D D' D'' : {D : Surface.{u} false // D.IsDiskUnion false}} (c : DiskCover D.1)
    (c' : DiskCover D'.1) (c'' : DiskCover D''.1) (f : D.1 ⟶ D'.1) (g : D'.1 ⟶ D''.1)
    (h : D.1 ⟶ D''.1) (w : f ≫ g = h)
    (φ : T.fibreValue (c.index c'' h) ≅
      T.fibreValue (c.index c' f) ⋙ T.fibreValue (c'.index c'' g)),
    (∀ x v j, Comod.Hom.toLinearMap (φ.hom.app x j) (T.fibrePure (c.index c'' h) x v j) =
      T.fibrePure (c'.index c'' g) _ (T.fibrePure (c.index c' f) x v) j) →
    ∀ x, (θ c c'' h).hom.app x ≫ (μ D'' c'').map (φ.hom.app x) =
      (F.mapComp f g h w).hom.app ((μ D c).obj x) ≫
        ((F.map D' D'').obj ⟨g⟩).map ((θ c c' f).hom.app x) ≫
          (θ c' c'' g).hom.app ((T.fibreValue (c.index c' f)).obj x))

include hμ θ_id θ_comp

/-- The representations of powers map by equivalences to the values at the unions of smooth
discs. -/
theorem exists_smoothDiscsMap
    (hobj : ∀ U : DiscOpens 2 M₀, IsLocallyPresentable.{w}
      (AlgebraicRep (groupFunctorPi k (affineGroupPoints k H) U.components)))
    (hmap : ∀ ⦃U V : DiscOpens 2 M₀⦄ (h : U ≤ V),
      PreservesColimitsOfSize.{w, w} (discRestrict (affineGroupPoints k H) 2 M₀ h)) :
    ∃ β : repDiscPseudofunctorOn (affineGroupPoints k H)
        (fun U : DiscOpens 2 M₀ => (M.restrict (pullOpens e U.1)).IsDiskUnion false) hobj hmap ⟶
          L.diagram (smoothDiscsRepresentatives e) (smoothDiscs_le_iff e),
      ∀ U, (componentFunctor β U).IsEquivalence := by
  let R := smoothDiscsRepresentatives e
  have hc : ∀ U : SmoothDiscs e, Nonempty (DiskCover (R.obj U).1) := fun U =>
    nonempty_diskCover (R.obj U).2
  let c : ∀ U : SmoothDiscs e, DiskCover (R.obj U).1 := fun U => Classical.choice (hc U)
  let a : ∀ {U V : SmoothDiscs e}, (U ⟶ V) → ((R.obj U).1 ⟶ (R.obj V).1) :=
    fun f => DiskFunctor.LinearStructure.arrow R (smoothDiscs_le_iff e) (leOfHom f)
  refine exists_repDiscMap (L.diagram R (smoothDiscs_le_iff e)) T (fun U => (c U).card)
    (fun U => SmoothDiscs.componentEquiv (c U)) (fun {U V} f => (c U).index (c V) (a f))
    (fun {U V} f i => ?_) (fun U => μ (R.obj U) (c U)) (fun U => hμ (R.obj U) (c U))
    (fun {U V} f => θ (c U) (c V) (a f)) (fun U υ hυ x => ?_)
    (fun {U V W} f g φ hφ x => θ_comp (c U) (c V) (c W) (a f) (a g) (a (f ≫ g))
      (DiskFunctor.LinearStructure.arrow_comp R (smoothDiscs_le_iff e) (leOfHom f) (leOfHom g))
      φ hφ x)
  · have h : a f = SmoothDiscs.hom e (leOfHom f) :=
      SmoothDiscs.eq_hom e (a f) (DiskFunctor.LinearStructure.arrow_incl R _ _)
    rw [h]
    exact congrFun (SmoothDiscs.componentsMap_componentEquiv (c U) (c V) (leOfHom f)) i
  · have key : ∀ (b : (R.obj U).1 ⟶ (R.obj U).1) (hb : b = 𝟙 (R.obj U).1)
        (υ : T.fibreValue ((c U).index (c U) b) ≅ 𝟭 _),
        (∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j)
          (T.fibrePure ((c U).index (c U) b) x v j) = v j) →
        ∀ x, (θ (c U) (c U) b).hom.app x ≫ (μ (R.obj U) (c U)).map (υ.hom.app x) =
          (eqToIso (congrArg (fun b => (F.map (R.obj U) (R.obj U)).obj ⟨b⟩) hb) ≪≫
            F.mapId (R.obj U)).hom.app ((μ (R.obj U) (c U)).obj x) := by
      rintro b rfl υ hυ x
      refine (θ_id (R.obj U) (c U) υ hυ x).trans ?_
      simp
    exact key _ (DiskFunctor.LinearStructure.arrow_refl R (smoothDiscs_le_iff e) U) υ hυ x

include e

/-- **A bicolimit of the representations of powers is the value of a universal cocone.** -/
theorem exists_universal_of_repBicolimit [BoundarylessManifold M.corners M]
    {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {hobj : ∀ U : DiscOpens 2 M₀, IsLocallyPresentable.{w}
      (AlgebraicRep (groupFunctorPi k (affineGroupPoints k H) U.components))}
    {hmap : ∀ ⦃U V : DiscOpens 2 M₀⦄ (h : U ≤ V),
      PreservesColimitsOfSize.{w, w} (discRestrict (affineGroupPoints k H) 2 M₀ h)}
    {σ : Canon.repDiscPseudofunctor (affineGroupPoints k H) 2 M₀ hobj hmap ⟶
      Canon.constPseudofunctor _ D}
    (hσ : Canon.IsBicolimit σ) :
    ∃ G : F.PathCocone M D.carrier, L.IsUniversal G := by
  obtain ⟨β, hβ⟩ := exists_smoothDiscsMap T L μ θ e hμ θ_id θ_comp hobj hmap
  obtain ⟨τ, hτ, -⟩ := exists_isBicolimit_of_equivalence β hβ
    (isBicolimit_restrictCocone (isFiniteSubsetBasis_smoothDiscs e) hσ)
  exact exists_universal_of_isBicolimit e L hτ

end FactorizationHomology.Bridge

end
