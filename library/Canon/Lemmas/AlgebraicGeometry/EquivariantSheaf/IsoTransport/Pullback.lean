/-
Pullbacks commute with isomorphisms of diagrams of graded rings.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.IsoTransport.Basic
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Reindex
import Canon.Lemmas.Algebra.Homology.TotalisationSquare

/-!
# Pullbacks and transport

In a commutative square of morphisms whose vertical sides are isomorphisms, the two derived
pullbacks correspond under transport.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing.derivedPullbackTransportIso`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']
  {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} {X' : GradedRingDiagram P'}
  {Y' : GradedRingDiagram Q'} {φ : Map X' X} (hφ : φ.IsReindexing) {χ : Map Y' Y}
  (hχ : χ.IsReindexing)

/-- Pullback of the functions in the bimodule of `ψ`. -/
def sourceValue (ψ : Map X Y) (A : Y.Site) (B : X'.Site) :
    ψ.homTo A (hφ.site.obj B) →ₗ[ℂ] (φ.comp ψ).homTo A B :=
  (φ.app B.pos).toLinearMap.restrict fun f hf =>
    ⟨φ.app_mem_piece hf.1, fun hn => by
      rw [hf.2 hn]
      exact map_zero _⟩

include hφ in
/-- Pulling back commutes with restricting and multiplying. -/
theorem app_resMul {B B' : X'.Site} (g : B ⟶ B') (f : X.ring (φ.base B.pos)) :
    φ.app B'.pos (resMul (X := X) (B := ⟨φ.base B.pos, B.wt⟩) (B' := ⟨φ.base B'.pos, B'.wt⟩)
      (hφ.site.map g) f) = resMul g (φ.app B.pos f) := by
  by_cases h : B.pos ≤ B'.pos
  · rw [resMul_apply g h]
    refine (congrArg (φ.app B'.pos) (resMul_apply (X := X) (B := ⟨φ.base B.pos, B.wt⟩)
      (B' := ⟨φ.base B'.pos, B'.wt⟩) (hφ.site.map g) (φ.base_monotone h) f)).trans ?_
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (φ.natural h _).symm
      (φ.siteFunctor_map_app hφ.bijective_app g))
  · have h0 : resMul (X := X) (B := ⟨φ.base B.pos, B.wt⟩) (B' := ⟨φ.base B'.pos, B'.wt⟩)
        (hφ.site.map g) = 0 := dif_neg fun h' => h (hφ.le_of_base_le h')
    exact ((congrArg (φ.app B'.pos) (LinearMap.congr_fun h0 f)).trans (map_zero _)).trans
      (LinearMap.congr_fun (show resMul g = 0 from dif_neg h) _).symm

theorem app_pullFun_mul (ψ : Map X Y) {A' A : Y.Site} (h : A' ⟶ A) (U : P')
    (f : X.ring (φ.base U)) :
    φ.app U (ψ.pullFun h (φ.base U) * f) = (φ.comp ψ).pullFun h U * φ.app U f := by
  rw [map_mul]
  refine congrArg (· * φ.app U f) ?_
  by_cases hA : A.pos ≤ ψ.base (φ.base U)
  · rw [ψ.pullFun_of_le _ hA]
    exact ((φ.comp ψ).pullFun_of_le h hA).symm
  · rw [pullFun, pullFun, dif_neg hA, dif_neg (show ¬ A.pos ≤ (φ.comp ψ).base U from hA)]
    exact map_zero _

theorem bijective_sourceValue (ψ : Map X Y) (A : Y.Site) (B : X'.Site) :
    Function.Bijective (sourceValue hφ ψ A B) := by
  refine ⟨fun f g h => Subtype.ext ((hφ.bijective_app B.pos).1 (congrArg Subtype.val h)),
    fun v => ?_⟩
  obtain ⟨f, hf⟩ := (hφ.bijective_app B.pos).2 v.1
  refine ⟨⟨f, φ.mem_piece_of_app_mem hφ.bijective_app (hf.symm ▸ v.2.1), fun hn =>
    (hφ.bijective_app B.pos).1 ?_⟩, Subtype.ext hf⟩
  exact (hf.trans (v.2.2 hn)).trans (map_zero _).symm

/-- The bimodule of a composite with an isomorphism at the source. -/
def bimoduleSourceMap (ψ : Map X Y) :
    ψ.bimodule ⋙ hφ.restriction ⟶ (φ.comp ψ).bimodule where
  app A := ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (sourceValue hφ ψ A.unop B)
      naturality := fun _ _ g => ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <|
        app_resMul hφ g v.1 }
  naturality _ _ h := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <|
      app_pullFun_mul ψ h.unop B.pos v.1

instance isIso_bimoduleSourceMap (ψ : Map X Y) : IsIso (bimoduleSourceMap hφ ψ) := by
  have (A : Y.Siteᵒᵖ) : IsIso ((bimoduleSourceMap hφ ψ).app A) := by
    rw [← isIso_iff_of_reflects_iso _ (IsLinearCopresheaf ℂ X'.Site).ι, NatTrans.isIso_iff_isIso_app]
    intro B
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_sourceValue hφ ψ A.unop B
  exact NatIso.isIso_of_isIso_app _

/-- The inclusion of the values of two bimodules with the same functions. -/
def targetValue (ψ : Map X' Y') (A : Y'.Site) (B : X'.Site) :
    ψ.homTo A B →ₗ[ℂ] (ψ.comp χ).homTo (hχ.site.obj A) B :=
  LinearMap.codRestrict _ (ψ.homTo A B).subtype fun f =>
    ⟨f.2.1, fun hn => f.2.2 fun h => hn (χ.base_monotone h)⟩

theorem bijective_targetValue (ψ : Map X' Y') (A : Y'.Site) (B : X'.Site) :
    Function.Bijective (targetValue hχ ψ A B) :=
  ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h :),
    fun v => ⟨⟨v.1, v.2.1, fun hn => v.2.2 fun h => hn (hχ.le_of_base_le h)⟩, Subtype.ext rfl⟩⟩

/-- The bimodule of a composite with an isomorphism at the target. -/
def bimoduleTargetMap (ψ : Map X' Y') :
    ψ.bimodule ⟶ hχ.site.op ⋙ (ψ.comp χ).bimodule where
  app A := ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (targetValue hχ ψ A.unop B)
      naturality := fun _ _ _ => rfl }
  naturality A A' h := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <| by
      show ψ.pullFun h.unop B.pos * v.1 =
        (ψ.comp χ).pullFun (hχ.site.map h.unop) B.pos * v.1
      by_cases hA : A.unop.pos ≤ ψ.base B.pos
      · rw [ψ.pullFun_of_le _ hA,
          (ψ.comp χ).pullFun_of_le (hχ.site.map h.unop) (χ.base_monotone hA)]
        refine congrArg (fun r => ψ.app B.pos r * v.1) ?_
        refine Eq.trans (congrArg (Y'.res hA) (χ.siteFunctor_map_app hχ.bijective_app h.unop).symm) ?_
        exact χ.natural hA _
      · rw [v.2.2 hA, mul_zero, mul_zero]

instance isIso_bimoduleTargetMap (ψ : Map X' Y') : IsIso (bimoduleTargetMap hχ ψ) := by
  have (A : Y'.Siteᵒᵖ) : IsIso ((bimoduleTargetMap hχ ψ).app A) := by
    rw [← isIso_iff_of_reflects_iso _ (IsLinearCopresheaf ℂ X'.Site).ι, NatTrans.isIso_iff_isIso_app]
    intro B
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_targetValue hχ ψ A.unop B
  exact NatIso.isIso_of_isIso_app _

/-- The comparison of the bimodules in a commutative square. -/
def bimoduleSquareMap (ψ : Map X Y) (ψ' : Map X' Y') (h : φ.comp ψ = ψ'.comp χ) :
    ψ'.bimodule ⟶ hχ.site.op ⋙ ψ.bimodule ⋙ hφ.restriction :=
  bimoduleTargetMap hχ ψ' ≫ Functor.whiskerLeft hχ.site.op
    (eqToHom (congrArg Map.bimodule h.symm) ≫ inv (bimoduleSourceMap hφ ψ))

instance isIso_bimoduleSquareMap (ψ : Map X Y) (ψ' : Map X' Y')
    (h : φ.comp ψ = ψ'.comp χ) : IsIso (bimoduleSquareMap hφ hχ ψ ψ' h) := by
  unfold bimoduleSquareMap
  infer_instance

/-- **Derived pullbacks in a commutative square with isomorphisms for vertical sides.** -/
def derivedPullbackTransportIso (ψ : Map X Y) (ψ' : Map X' Y') (h : φ.comp ψ = ψ'.comp χ) :
    hχ.transport ⋙ derivedPullback ψ' ≅ derivedPullback ψ ⋙ hφ.transport :=
  haveI := hχ.full_site
  haveI := hχ.faithful_site
  let θ := RightModule.barReindex hχ.site hφ.site (bimoduleSquareMap hφ hχ ψ ψ' h)
  haveI : IsIso θ := RightModule.isIso_barReindex hχ.site hφ.site (bimoduleSquareMap hφ hχ ψ ψ' h)
    hχ.bijective_site_obj
  derivedTotalisationSquareIso θ _ _

end AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing

end
