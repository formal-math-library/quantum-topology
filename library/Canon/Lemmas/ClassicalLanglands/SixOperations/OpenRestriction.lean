import Canon.Lemmas.ClassicalLanglands.SixOperations.ExactLeftAdjoint
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Restriction of sheaves of modules to an open set

For a sheaf of rings `R` on a space `X` and an open `D`, restriction of `R`-modules to `D` is
exact, with right adjoint the direct image and invertible counit.  On derived categories it
therefore has a right adjoint `Rj_*`, again with invertible counit, and the cone of
`N ⟶ Rj_* j^* N` restricts to zero on `D`.

## Main definitions

* `ClassicalLanglands.restrictModules`: restriction of modules to an open.
* `ClassicalLanglands.restrictModulesAdjunction`: its adjunction with direct image.

## Main results

* `ClassicalLanglands.exists_derived_restrictModules_adjunction`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite Pretriangulated

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} (D : Opens X) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- Taking images of opens of `D`. -/
abbrev openImage : Opens ((Opens.toTopCat X).obj D) ⥤ Opens X :=
  D.isOpenEmbedding.isOpenMap.functor

instance : (openImage D).IsContinuous (Opens.grothendieckTopology ((Opens.toTopCat X).obj D))
    (Opens.grothendieckTopology X) :=
  D.isOpenEmbedding.functor_isContinuous

/-- The restriction of a sheaf of rings to an open. -/
abbrev restrictSheafRing :
    Sheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj D)) RingCat.{u} :=
  ((openImage D).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology ((Opens.toTopCat X).obj D))
    (Opens.grothendieckTopology X)).obj R

/-- The restriction maps `R(W) → R(D ⊓ W)`, into the direct image of the restriction. -/
def directImageRingMap : R ⟶ ((Opens.map D.inclusion').sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology ((Opens.toTopCat X).obj D))).obj
      (restrictSheafRing D R) :=
  ⟨Functor.whiskerRight (NatTrans.op D.isOpenEmbedding.isOpenMap.adjunction.counit) R.obj⟩

/-- Restriction of modules to an open. -/
def restrictModules : SheafOfModules.{u} R ⥤ SheafOfModules.{u} (restrictSheafRing D R) :=
  SheafOfModules.pushforward.{u} (𝟙 (restrictSheafRing D R))

/-- Direct image of modules from an open. -/
def directImageModules : SheafOfModules.{u} (restrictSheafRing D R) ⥤ SheafOfModules.{u} R :=
  SheafOfModules.pushforward.{u} (directImageRingMap D R)

instance : (restrictModules D R).Additive where
  map_add := rfl

instance : (directImageModules D R).Additive where
  map_add := rfl

/-- Restriction is left adjoint to direct image. -/
def restrictModulesAdjunction : restrictModules D R ⊣ directImageModules D R :=
  SheafOfModules.pushforwardPushforwardAdj D.isOpenEmbedding.isOpenMap.adjunction _ _
    (by ext W : 2; exact (Category.comp_id _).symm)
    (by
      ext W : 2
      exact (Category.id_comp _).trans ((R.obj.map_comp _ _).symm.trans
        ((congrArg R.obj.map (Subsingleton.elim _ (𝟙 _))).trans (R.obj.map_id _))))

/-- The direct image from an open restricts back to the module. -/
instance : IsIso (restrictModulesAdjunction D R).counit := by
  suffices ∀ M, IsIso ((restrictModulesAdjunction D R).counit.app M) from
    NatIso.isIso_of_isIso_app _
  intro M
  let f := (restrictModulesAdjunction D R).counit.app M
  have hiso (W : Opens ((Opens.toTopCat X).obj D)) :
      IsIso (D.isOpenEmbedding.isOpenMap.adjunction.unit.app W) :=
    ⟨homOfLE (fun x hx => by
      obtain ⟨y, hy, hxy⟩ := hx
      exact D.isOpenEmbedding.injective hxy ▸ hy), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have (W : (Opens ((Opens.toTopCat X).obj D))ᵒᵖ) : IsIso (f.val.app W) := by
    have := hiso W.unop
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ConcreteCategory.bijective_of_isIso
      (M.val.presheaf.map (D.isOpenEmbedding.isOpenMap.adjunction.unit.app W.unop).op)
  have : IsIso ((SheafOfModules.forget _).map f) :=
    (PresheafOfModules.isoMk (fun W => asIso (f.val.app W))
      fun {_ _} i => f.val.naturality i).isIso_hom
  exact isIso_of_reflects_iso f (SheafOfModules.forget _)

instance : PreservesFiniteColimits (restrictModules D R) :=
  have : PreservesColimitsOfSize.{0, 0} (restrictModules D R) :=
    (restrictModulesAdjunction D R).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

instance : PreservesFiniteLimits (restrictModules D R) :=
  have : (PresheafOfModules.pushforward.{u} (F := openImage D) (R := R.obj)
      (𝟙 (restrictSheafRing D R) : restrictSheafRing D R ⟶ _).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top _)
  have : PreservesLimitsOfSize.{0, 0} (restrictModules D R) :=
    (SheafOfModules.pullbackPushforwardAdjunction
      (𝟙 (restrictSheafRing D R))).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

/-- Restriction followed by direct image is the extension `j_* j^*`. -/
def restrictDirectImageIso :
    restrictModules D R ⋙ directImageModules D R ≅ extendFromOpen D R :=
  letI := Functor.isContinuous_comp (Opens.map D.inclusion') (openImage D)
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology ((Opens.toTopCat X).obj D))
    (Opens.grothendieckTopology X)
  SheafOfModules.pushforwardComp _ _ ≪≫
    SheafOfModules.pushforwardCongr₂ _ (meetOpenIso D).symm (by
      ext W : 3
      exact (congrArg (· ≫ _) (Category.comp_id _)).trans
        ((R.obj.map_comp _ _).symm.trans (congrArg R.obj.map (Subsingleton.elim _ _))))

/-- Under this isomorphism the unit is the map to the extension. -/
theorem restrictModulesAdjunction_unit_comp (M : SheafOfModules.{u} R) :
    (restrictModulesAdjunction D R).unit.app M ≫ (restrictDirectImageIso D R).hom.app M =
      (extendFromOpenUnit D R).app M :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <|
    LinearMap.ext fun x => by
      refine (M.val.map_comp_apply _ _ x).symm.trans ?_
      rfl

/-- **Derived direct image from an open**: it is right adjoint to restriction, with invertible
counit, and the cone of `N ⟶ Rj_* j^* N` restricts to zero on the open. -/
theorem exists_derived_restrictModules_adjunction
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))] :
    ∃ (J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R)) ⥤
        DerivedCategory (SheafOfModules.{u} R))
      (adj : (restrictModules D R).mapDerivedCategory ⊣ J),
      IsIso adj.counit ∧ ∀ (N Z : DerivedCategory (SheafOfModules.{u} R))
        (p : J.obj ((restrictModules D R).mapDerivedCategory.obj N) ⟶ Z)
        (q : Z ⟶ N⟦(1 : ℤ)⟧),
        Triangle.mk (adj.unit.app N) p q ∈ distTriang (DerivedCategory (SheafOfModules.{u} R)) →
          IsZero ((restrictModules D R).mapDerivedCategory.obj Z) := by
  have := SheafOfModules.isGrothendieckAbelian (restrictSheafRing D R)
  obtain ⟨I, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (SheafOfModules.{u} (restrictSheafRing D R))
  obtain ⟨J, adj, hc⟩ :=
    (restrictModulesAdjunction D R).exists_derived_adjunction_isIso_counit fun L =>
      ⟨I.obj L, η.app L, (h L).2.2.1, (h L).2.1⟩
  exact ⟨J, adj, hc, fun N Z p q hT => Adjunction.isZero_map_cone_unit adj hT⟩

end ClassicalLanglands
