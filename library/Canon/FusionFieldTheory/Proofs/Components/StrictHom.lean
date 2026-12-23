/-
Coherent transformations as natural maps into the cobar construction.
-/
import Canon.FusionFieldTheory.Proofs.RotationSphere.StrictValue
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties

/-!
# Coherent transformations as natural maps

The strict values of a homotopy coherent transformation form a natural map into the cobar
construction, compatible with composition on either side and with restriction of indices.

## Main definitions and results

* `FusionFieldTheory.strictHom`: the natural map.
* `FusionFieldTheory.ofHom_strictHom`: it is the vertex of the identification of mapping spaces.
* `FusionFieldTheory.strictHom_precomp`, `strictHom_postcomp`, `strictHom_reindex`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace FusionFieldTheory

variable {D : Type} [SmallCategory D] {F F' G G' : D ⥤ SSet.{u}}

/-- A homotopy coherent transformation, as a natural map into the cobar construction. -/
def strictHom (φ : coherentNat F G _⦋0⦌) : F ⟶ Canon.InjectiveReplacement.obj G where
  app d := strictValue φ d
  naturality _ _ f := strictValue_naturality φ f

/-- It is the vertex of the identification with maps into the cobar construction. -/
theorem ofHom_strictHom (φ : coherentNat F G _⦋0⦌) :
    Canon.mapSpace.ofHom (strictHom φ) = (Bridge.coherentNatIso F G).hom.app (op ⦋0⦌) φ := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change fst (F.obj d) Δ[0] ≫ lift (𝟙 _) _ ≫ _ = _
  rw [← Category.assoc]
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  ext : 1
  · simp
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The natural map of a precomposed transformation. -/
theorem strictHom_precomp (α : F' ⟶ F) (φ : coherentNat F G _⦋0⦌) :
    strictHom ((coherentNat.precomp α G).app (op ⦋0⦌) φ) = α ≫ strictHom φ :=
  NatTrans.ext (funext fun d ↦ strictValue_precomp α φ d)

/-- The natural map of a postcomposed transformation. -/
theorem strictHom_postcomp (β : G ⟶ G') (φ : coherentNat F G _⦋0⦌) :
    strictHom ((coherentNat.postcomp F β).app (op ⦋0⦌) φ) =
      strictHom φ ≫ Canon.InjectiveReplacement.map β := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  exact (congrArg (fun t : (Canon.mapSpace F (Canon.InjectiveReplacement.obj G')) _⦋0⦌ ↦
    lift (𝟙 (F.obj d)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ t.app d)
      (congrArg (fun t ↦ t.app (op ⦋0⦌) φ) (Bridge.postcomp_coherentNatIso F β))).trans
        (Category.assoc _ _ _).symm

/-- The natural map of a reindexed transformation. -/
theorem strictHom_reindex {D' : Type} [SmallCategory D'] (Φ : D' ⥤ D)
    (φ : coherentNat F G _⦋0⦌) :
    strictHom ((coherentNat.reindex Φ F G).app (op ⦋0⦌) φ) =
      Functor.whiskerLeft Φ (strictHom φ) ≫ Canon.InjectiveReplacement.reindex Φ G := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    Canon.InjectiveReplacement.Family.ext' fun m σ a ↦ ?_)
  rfl

end FusionFieldTheory
