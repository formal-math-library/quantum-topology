/-
Families of restrictions of all transformations along a pairing.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.FamilyMaps
import Canon.FusionFieldTheory.Proofs.Powers.RestrictedFamily
import Canon.Lemmas.HigherCat.MappingFibres

/-!
# Families of restrictions, for all transformations

The transformations out of a diagram, restricted along a pairing at parameters, are families of
transformations; as natural maps on products they are the natural maps along the pairing, for
simplices of transformations as for single ones.

## Main definitions

* `FusionFieldTheory.pairFamilies`: all transformations as families along a pairing.
* `FusionFieldTheory.familyFibre`: families with homotopies of their images, as natural maps with
  paths of their images.

## Main results

* `FusionFieldTheory.pair_familyMaps`: **families of restrictions as natural maps.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {F F' G : J ⥤ SSet.{0}} {K S : SSet.{0}}

/-- The transformations out of `F'`, as families over `K` along a pairing at parameters. -/
abbrev pairFamilies (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : J) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) (k : K ⟶ S)
    (G : J ⥤ SSet.{0}) : coherentNat F' G ⟶ (ihom K).obj (coherentNat F G) :=
  MonoidalClosed.curry (lift (snd K (coherentNat F' G)) (fst _ _ ≫ k) ≫
    coherentNat.pair ι hι G)

/-- **Families of restrictions as natural maps**: along the pairing, on all simplices. -/
theorem pair_familyMaps (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : J) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) (k : K ⟶ S) :
    pairFamilies ι hι k G ≫ (familyMaps K F G).hom =
      (Bridge.coherentNatIso F' G).hom ≫ Canon.mapSpace.precomp
        (Functor.whiskerLeft F ((tensoringRight SSet.{0}).map k) ≫ pairingHom ι hι) _ := by
  have := isIso_familyCurry F (Canon.InjectiveReplacement.obj G) K
  rw [← cancel_mono (familyCurry F (Canon.InjectiveReplacement.obj G) K), Category.assoc,
    familyMaps_familyCurry, ← MonoidalClosed.curry_natural_right]
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left, familyCurry,
    MonoidalClosed.uncurry_curry, ← CobordismLow.MappingTensor.tensorEquiv_naturality,
    Category.comp_id]
  refine Canon.mapSpace.homEquiv.injective (NatTrans.ext (funext fun j ↦ ?_))
  rw [Canon.mapSpace.homEquiv_tensorEquiv]
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, c, φ⟩ ↦
    Canon.InjectiveReplacement.Family.ext' fun m σ a ↦ SSet.hom_ext fun i ↦
      ConcreteCategory.hom_ext _ _ fun ⟨s, t⟩ ↦ ?_
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  refine congrArg ((φ.1 m σ).app i) (Prod.ext ?_ rfl)
  let v : S.obj l := k.app l c
  let z : (F.obj j ⊗ S).obj i := ((F.obj j).map θ.op x, S.map θ.op v)
  have h : (ι σ.left).app i ((F.map a).app i ((F.obj j).map θ.op x), S.map θ.op v) =
      (F'.map a).app i ((ι j).app i z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hι j σ.left a) i) z
  refine Eq.trans ?_ (h.trans (Eq.trans (congrArg ((F'.map a).app i)
    (NatTrans.naturality_apply (ι j) θ.op ((x, v) : (F.obj j ⊗ S).obj l))) ?_))
  · exact congrArg (fun u ↦ (ι σ.left).app i
      ((F.map a).app i ((F.obj j).map θ.op x), S.map (Quiver.Hom.op u) v)) (Category.comp_id θ)
  · rfl

/-- **Families with homotopies of their images** as natural maps with paths of their images. -/
def familyFibre {G' : J ⥤ SSet.{0}} (β : G ⟶ G') (z : coherentNat F G' _⦋0⦌) :
    mappingFibre K (coherentNat.postcomp F β) z ⟶
      hoFiber (Canon.mapSpace.postcomp (F ⋙ tensorRight K) (Canon.InjectiveReplacement.map β))
        (Canon.mapSpace.ofHom (Canon.mapSpace.proj F K ≫ strictHom z)) :=
  hoPullback.map (familyMaps K F G).hom (𝟙 _) (familyMaps K F G').hom (familyMaps_postcomp β)
    (by
      rw [Category.id_comp, constMapPoint, ← strictHom_familyTheory_const, ← familyMaps_curry,
        SSet.comp_const])

end FusionFieldTheory

end
