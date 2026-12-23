import Canon.Lemmas.ComplementaryLemmas.BettiAction.LocalSystem

/-!
# Coherence of the representations along a local system

The functors from the representations of `G ^ I` to the local systems on `X ^ I`, with the
comparisons along the diagonals, form a family over the finite sets: the comparisons are compatible
with identities and composites.
-/

universe w u₁ u₂ u₃ u₄ v₄

noncomputable section

open CategoryTheory GeometricLanglands

namespace ComplementaryLemmas

variable {X : Type u₃} [TopologicalSpace X]

section Target

variable {D : Type u₄} [Category.{v₄} D]

/-- The components of an equality of functors to a functor category are equalities. -/
theorem eqToHom_toNatTrans_app_app {A : Cat} {C : Type*} [Category* C] {P Q : A ⟶ Cat.of (C ⥤ D)}
    (h : P = Q) (F : A) (x : C) :
    NatTrans.app (C := C) (D := D) ((eqToHom h).toNatTrans.app F) x =
      eqToHom (congrArg (fun R : A ⟶ Cat.of (C ⥤ D) => (show C ⥤ D from R.toFunctor.obj F).obj x)
        h) := by
  subst h
  rfl

/-- The unitor of `I ↦ Fun(Π₁(X ^ I), D)` has identity components. -/
theorem bettiPowers_mapId_app (I : LocallyDiscrete FintypeCat.{w})
    (F : FundamentalGroupoid (I.as → X) ⥤ D) (x : FundamentalGroupoid (I.as → X)) :
    NatTrans.app (C := FundamentalGroupoid (I.as → X)) (D := D)
      (((bettiPowers.{w} X D).mapId I).hom.toNatTrans.app F) x = 𝟙 _ :=
  eqToHom_toNatTrans_app_app ((bettiPowersFunctor.{w} X D).map_id I.as) F x

/-- The compositors of `I ↦ Fun(Π₁(X ^ I), D)` have identity components. -/
theorem bettiPowers_mapComp_app {I J K : LocallyDiscrete FintypeCat.{w}} (f : I ⟶ J) (g : J ⟶ K)
    (F : FundamentalGroupoid (I.as → X) ⥤ D) (x : FundamentalGroupoid (K.as → X)) :
    NatTrans.app (C := FundamentalGroupoid (K.as → X)) (D := D)
      (((bettiPowers.{w} X D).mapComp f g).hom.toNatTrans.app F) x = 𝟙 _ :=
  eqToHom_toNatTrans_app_app ((bettiPowersFunctor.{w} X D).map_comp f.as g.as) F x

end Target

variable {k : Type u₁} [CommRing k] {G : Type u₂} [Group G] {E : Type u₄} [Category.{v₄} E]
  (Φ : ModuleCat.{u₁} k ⥤ E) (σ : FundamentalGroupoid X ⥤ SingleObj G)

/-- The functor from the representations of `G ^ I` to the local systems on `X ^ I`. -/
def monodromyApp (I : LocallyDiscrete FintypeCat.{w}) :
    (repPowers.{w} k G).obj I ⥤ (bettiPowers.{w} X E).obj I :=
  monodromyFunctor (powerLocalSystem σ I.as) Φ

/-- The comparison along the diagonal of a map of finite sets. -/
def monodromyAppNaturality {I J : LocallyDiscrete FintypeCat.{w}} (f : I ⟶ J) :
    ((repPowers.{w} k G).map f).toFunctor ⋙ monodromyApp Φ σ J ≅
      monodromyApp Φ σ I ⋙ ((bettiPowers.{w} X E).map f).toFunctor :=
  monodromyNaturality Φ σ f.as.hom

/-- The comparison along an identity is the identity. -/
theorem monodromyApp_naturality_id (I : LocallyDiscrete FintypeCat.{w})
    (V : (repPowers.{w} k G).obj I) :
    (monodromyAppNaturality Φ σ (𝟙 I)).hom.app V ≫
        ((bettiPowers.{w} X E).mapId I).hom.toNatTrans.app ((monodromyApp Φ σ I).obj V) =
      (monodromyApp Φ σ I).map (((repPowers.{w} k G).mapId I).hom.toNatTrans.app V) := by
  refine NatTrans.ext (funext fun x => ?_)
  let F := monodromyFunctor (powerLocalSystem σ I.as) Φ
  have h := bettiPowers_mapId_app I (F.obj V) x
  have h' := congrArg (fun t => NatTrans.app t x) (F.map_id V)
  exact (congrArg (fun t => 𝟙 ((F.obj V).obj x) ≫ t) h).trans ((Category.id_comp _).trans h'.symm)

/-- The comparison along a composite is the pasting of the comparisons. -/
theorem monodromyApp_naturality_comp {I J K : LocallyDiscrete FintypeCat.{w}} (f : I ⟶ J)
    (g : J ⟶ K) (V : (repPowers.{w} k G).obj I) :
    (monodromyAppNaturality Φ σ (f ≫ g)).hom.app V ≫
        ((bettiPowers.{w} X E).mapComp f g).hom.toNatTrans.app ((monodromyApp Φ σ I).obj V) =
      (monodromyApp Φ σ K).map (((repPowers.{w} k G).mapComp f g).hom.toNatTrans.app V) ≫
        (monodromyAppNaturality Φ σ g).hom.app (((repPowers.{w} k G).map f).toFunctor.obj V) ≫
          ((bettiPowers.{w} X E).map g).toFunctor.map
            ((monodromyAppNaturality Φ σ f).hom.app V) := by
  refine NatTrans.ext (funext fun x => ?_)
  let F := monodromyFunctor (powerLocalSystem σ K.as) Φ
  let W : Rep.{u₁} k (K.as → G) := ((repPowers.{w} k G).map (f ≫ g)).toFunctor.obj V
  let i := 𝟙 ((F.obj W).obj x)
  have h := bettiPowers_mapComp_app f g ((monodromyFunctor (powerLocalSystem σ I.as) Φ).obj V) x
  have h' := congrArg (fun t => NatTrans.app t x) (F.map_id W)
  have e : i ≫ i = i := Category.id_comp _
  exact (congrArg (fun t => i ≫ t) h).trans ((congrArg (fun t => i ≫ t) e.symm).trans
    (congrArg (fun t => t ≫ i ≫ i) h'.symm))

end ComplementaryLemmas
