import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.HoCatFamilies
import Canon.Lemmas.CobordismLow.ObjectPart
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete

/-!
# Fibres of simplicial spaces over discrete ones

A union of components of a simplicial space that contains the arrows out of its objects has the
same spaces of arrows. The fibres over a simplicial space that maps injectively to a constant
discrete one are of this kind, so their homotopy categories are full subcategories.

## Main results

* `FurtherProofs.CatC.isIso_homSpaceMap`: unions of components.
* `FurtherProofs.CatC.full_and_faithful_hoCat_map_fst`: fibres.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace Simplicial Opposite
  CobordismLow.DualLink MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace FurtherProofs.CatC

section Components

variable {P Z : NUpleSimplicialSpace.{u} 1} {i : P ⟶ Z} (hi : ∀ K, IsComponentInclusion (i.app K))
  (he : ∀ e : (Z.zeroSlice _⦋1⦌) _⦋0⦌,
    edgeSource Z.zeroSlice e ∈ Set.range ((i.app _).app (op ⦋0⦌)) →
      e ∈ Set.range ((i.app _).app (op ⦋0⦌)))

include hi he

/-- A union of components that contains the arrows out of its objects has the same spaces of
arrows. -/
theorem isIso_homSpaceMap (p q : P.Obj) :
    IsIso ((homSpaceMap i p q).app (op (zeroIndex 0))) := by
  refine IsComponentInclusion.isIso_hoPullback_map (hi _) (.of_isIso (𝟙 _))
    ((hi _).tensorHom (hi _)) ?_ ?_ (fun y => ⟨y, rfl⟩) ?_
  · refine NatTrans.congr_app (α := lift (P.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (P.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        ((curryMap i).app (op ⦋0⦌) ⊗ₘ (curryMap i).app (op ⦋0⦌)))
      (β := (curryMap i).app (op ⦋1⦌) ≫ _) ?_ (op (zeroIndex 0))
    ext : 1 <;> simp
  · refine NatTrans.congr_app (α := lift (P.objPoint p) (P.objPoint q) ≫
      ((curryMap i).app (op ⦋0⦌) ⊗ₘ (curryMap i).app (op ⦋0⦌)))
      (β := 𝟙 _ ≫ _) ?_ (op (zeroIndex 0))
    ext : 1 <;> simp [objPoint_comp_curryMap]
  · rintro x ⟨y, hy⟩
    exact he x ⟨y.1, congrArg Prod.fst hy⟩

end Components

section Point

variable {D Z : SSet.{u}} {I : Type u}

/-- A point of a simplicial set that maps injectively to a discrete one is a component. -/
theorem isComponentInclusion_point {m : D ⟶ discrete.obj I}
    (hm : ∀ l, Function.Injective (m.app l)) (b : Δ[0] ⟶ D) : IsComponentInclusion b where
  injective _ _ _ _ := point_obj_ext _ _
  mem_range := by
    rintro n s v ⟨t, ht⟩
    have h (x : D _⦋n⦌) : m.app (op ⦋n⦌) x = m.app (op ⦋0⦌) (D.map v.op x) :=
      (discrete_app_map m v.op x).symm
    refine ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0),
      hm _ ((h _).trans (Eq.trans (congrArg (m.app (op ⦋0⦌)) ?_) (h s).symm))⟩
    rw [← ht, ← NatTrans.naturality_apply]
    exact congrArg _ (point_obj_ext _ _)

/-- The fibre over a component is a union of components. -/
theorem isComponentInclusion_fst (hD : HasConstantPaths D) (f : Z ⟶ D) {b : Δ[0] ⟶ D}
    (hb : IsComponentInclusion b) : IsComponentInclusion (hoPullback.fst f b) := by
  have := hD.isIso_hoPullback_fst f (𝟙 D)
  have e : hoPullback.map (𝟙 Z) b (𝟙 D) rfl rfl ≫ hoPullback.fst f (𝟙 D) = hoPullback.fst f b :=
    (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)
  exact e ▸ (IsComponentInclusion.hoPullback_map (.of_isIso (𝟙 Z)) hb (.of_isIso (𝟙 D)) _ _).comp
    (.of_isIso (hoPullback.fst f (𝟙 D)))

end Point

section Fibre

variable {Z D : NUpleSimplicialSpace.{u} 1} {I : Type u}
  {m : D ⟶ (Functor.const _).obj (discrete.obj I)}
  (hm : ∀ K l, Function.Injective ((m.app K).app l))

include hm

/-- The levels of a simplicial space that maps injectively to a constant discrete one have only
constant paths. -/
theorem hasConstantPaths_of_injective (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HasConstantPaths (D.obj K) := by
  have : ∀ l, Mono ((m.app K).app l) := fun l => (mono_iff_injective _).2 (hm K l)
  have := NatTrans.mono_of_mono_app (m.app K)
  exact .of_mono (m.app K) (hasConstantPaths_discrete I)

/-- The homotopy category of a fibre over a simplicial space that maps injectively to a constant
discrete one is a full subcategory. -/
theorem full_and_faithful_hoCat_map_fst (f : Z ⟶ D) (b : (Functor.const _).obj Δ[0] ⟶ D)
    (hZ : IsSegalSpace Z.zeroSlice)
    (hP : IsSegalSpace (zeroSlice (hoPullbackFunctor f b : NUpleSimplicialSpace.{u} 1))) :
    (hoCat.map (hoPullbackFunctor.fst f b : (_ : NUpleSimplicialSpace.{u} 1) ⟶ Z)).Full ∧
      (hoCat.map (hoPullbackFunctor.fst f b : (_ : NUpleSimplicialSpace.{u} 1) ⟶ Z)).Faithful := by
  have hD := hasConstantPaths_of_injective hm
  refine full_and_faithful_hoCat_map _ hP hZ fun x y => @isWeakEquivalence_of_isIso _ _ _
    (isIso_homSpaceMap (fun K => isComponentInclusion_fst (hD K) _
      (isComponentInclusion_point (hm K) _)) ?_ x y)
  rintro e ⟨p, hp⟩
  -- the image of an arrow is known by that of its source
  let θ := (consFunctor 0).op.map ((prodOpEquiv SimplexCategory).inverse.map
    (((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op, 𝟙 (op (zeroIndex 0))) : (_, _) ⟶ (_, _)))
  have h (w) : (m.app _).app (op ⦋0⦌) ((D.map θ).app (op ⦋0⦌) w) = (m.app _).app (op ⦋0⦌) w :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (m.naturality θ) (op ⦋0⦌)) w
  refine hoPullback.exists_fst_app_eq _ _ _ (hm _ _ ((h _).symm.trans (Eq.trans ?_ (h _))))
  refine congrArg _ ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (f.naturality θ) (op ⦋0⦌)) e).symm.trans ?_)
  refine (congrArg ((f.app _).app (op ⦋0⦌)) hp).symm.trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((hD _).hoPullback_condition (f.app _) (b.app _)) (op ⦋0⦌)) p).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (b.naturality θ) (op ⦋0⦌)) _)
  exact congrArg _ (point_obj_ext _ _)

end Fibre

end FurtherProofs.CatC
