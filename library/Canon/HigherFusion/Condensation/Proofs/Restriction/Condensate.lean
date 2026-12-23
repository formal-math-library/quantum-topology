import Canon.HigherFusion.Condensation.Proofs.Calculus.Retract
import Canon.HigherFusion.Condensation.Proofs.Restriction.Pairs
import Canon.HigherFusion.Condensation.Proofs.Restriction.Transport
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# Trivial restriction at condensates

Let an enriched category act on two families over a base, compatibly with maps between them. The
underlying spaces of morphisms into a fixed object over the base are acted on by the underlying
category. If an object condenses onto another one and restriction along the map at the first is
an equivalence, so is restriction along the map at the second, as a retract in the sense of the
retract lemma.

## Main definitions

* `HigherFusion.Condensation.FamilyAction.precompAction`: composition before, on underlying
  spaces of morphisms.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_underlying_precomp_of_condenses`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  Functor.LaxMonoidal
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

open Canon

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)} {C : Type u}
  [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]

namespace FamilyAction

variable {x : C → Over B} (φ : FamilyAction C x)

/-- The morphisms act on the morphisms into an object over the base. -/
noncomputable def precompMap (i j : C) (E : Over B) :
    enrichedHom (n := n) i j ⊗ mapsAlongLevels (x j) E ⟶ mapsAlongLevels (x i) E :=
  φ.map i j ▷ _ ≫ mapsAlongLevels.comp (x i) (x j) E

/-- The underlying morphisms act on the underlying morphisms into an object over the base. -/
noncomputable def precompAction (i j : C) (E : Over B) :
    (underlyingSegal n).obj (enrichedHom (n := n) i j) ⊗
      (underlyingSegal n).obj (mapsAlongLevels (x j) E) ⟶
      (underlyingSegal n).obj (mapsAlongLevels (x i) E) :=
  μ (underlyingSegal n) _ _ ≫ (underlyingSegal n).map (φ.precompMap i j E)

/-- The identity acts trivially. -/
theorem lift_id_precompMap (i : C) (E : Over B) :
    lift (toUnit _ ≫ enrichedId i) (𝟙 (mapsAlongLevels (x i) E)) ≫ φ.precompMap i i E = 𝟙 _ := by
  rw [precompMap, lift_whiskerRight_assoc, Category.assoc, φ.map_id]
  ext k l f
  refine Subtype.ext ?_
  change lift (fst _ _) (snd _ _) ≫ f.1 = f.1
  simp

/-- The identity object acts trivially. -/
theorem actionAt_id (i : C) (E : Over B) :
    actionAt (φ.precompAction i i E)
        (objMap (ε (underlyingSegal n) ≫ (underlyingSegal n).map (enrichedId i))
          PUnit.unit) = 𝟙 _ := by
  have h : toObj ((underlyingSegal n).obj (mapsAlongLevels (x i) E))
      (objMap (ε (underlyingSegal n) ≫ (underlyingSegal n).map (enrichedId (n := n) i))
        PUnit.unit) =
        (underlyingSegal n).map (toUnit (mapsAlongLevels (x i) E) ≫ enrichedId i) := by
    rw [← toObj_comp, Functor.map_comp, ← Functor.Monoidal.toUnit_ε_assoc]
    congr 1
  rw [actionAt, h, precompAction, ← (underlyingSegal n).map_id, Functor.Monoidal.lift_μ_assoc,
    ← Functor.map_comp, lift_id_precompMap]

/-- Composites act as composites. -/
theorem whiskerRight_precompMap (i j l : C) (E : Over B) :
    enrichedComp (n := n) i j l ▷ mapsAlongLevels (x l) E ≫ φ.precompMap i l E =
      (α_ _ _ _).hom ≫ enrichedHom (n := n) i j ◁ φ.precompMap j l E ≫ φ.precompMap i j E := by
  rw [precompMap, precompMap, precompMap, ← comp_whiskerRight_assoc, φ.map_comp]
  ext k m ⟨⟨f, g⟩, h⟩
  refine Subtype.ext ?_
  change lift (lift (((φ.map i j).app k).app m f).1 (snd _ _) ≫
      (((φ.map j l).app k).app m g).1) (snd _ _) ≫ h.1 =
    lift (((φ.map i j).app k).app m f).1 (snd _ _) ≫
      lift (((φ.map j l).app k).app m g).1 (snd _ _) ≫ h.1
  simp [← Category.assoc]

/-- Composite objects act as composites. -/
theorem actionAt_comp (i j l : C) (E : Over B)
  (g : ((underlyingSegal n).obj (enrichedHom (n := n) i j)).Obj)
    (f : ((underlyingSegal n).obj (enrichedHom (n := n) j l)).Obj) :
    actionAt (φ.precompAction i l E)
        (objMap (μ (underlyingSegal n) _ _ ≫ (underlyingSegal n).map (enrichedComp i j l)) ((g, f) :
          ((underlyingSegal n).obj (enrichedHom (n := n) i j) ⊗
            (underlyingSegal n).obj (enrichedHom (n := n) j l)).Obj)) =
      actionAt (φ.precompAction j l E) f ≫ actionAt (φ.precompAction i j E) g := by
  have h : ∀ (P : NUpleSimplicialSpace.{u} n),
      toObj P (objMap (μ (underlyingSegal n) _ _ ≫ (underlyingSegal n).map
          (enrichedComp (n := n) i j l))
        ((g, f) :
        ((underlyingSegal n).obj (enrichedHom (n := n) i j) ⊗
          (underlyingSegal n).obj (enrichedHom (n := n) j l)).Obj)) =
        lift (toObj P g) (toObj P f) ≫ μ (underlyingSegal n) _ _ ≫
          (underlyingSegal n).map (enrichedComp (n := n) i j l) :=
    fun P => (toObj_comp (C := P) _ _).symm
  have e : (μ (underlyingSegal n) _ _ ≫ (underlyingSegal n).map (enrichedComp (n := n) i j l)) ▷
        (underlyingSegal n).obj (mapsAlongLevels (x l) E) ≫ φ.precompAction i l E =
      (α_ _ _ _).hom ≫ (underlyingSegal n).obj (enrichedHom (n := n) i j) ◁ φ.precompAction j l E ≫
        φ.precompAction i j E := by
    rw [precompAction, precompAction, precompAction, comp_whiskerRight_assoc,
      μ_natural_left_assoc, ← Functor.map_comp, φ.whiskerRight_precompMap, Functor.map_comp,
      Functor.map_comp, MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc,
      associativity_assoc]
  rw [actionAt, h, ← lift_whiskerRight_assoc, e,
    ← Category.assoc (lift (lift _ _) _), lift_lift_associator_hom,
    ← Category.assoc (lift _ _) (_ ◁ _), lift_whiskerLeft, actionAt, actionAt, Category.assoc]
  rw [← Category.assoc _ (φ.precompAction j l E) (lift _ _ ≫ _), ← Category.assoc _ (lift _ _),
    comp_lift, comp_toObj, Category.comp_id]

end FamilyAction

variable {u y : C → Over B} (φu : FamilyAction C u) (φy : FamilyAction C y) (ι : ∀ i, u i ⟶ y i)
  (hι : ∀ i j, φy.map i j ≫ mapsAlongLevels.precomp (ι i) (y j) =
    φu.map i j ≫ mapsAlongLevels.postcomp (u i) (ι j))

include hι

/-- The action commutes with restriction along the maps between the families. -/
theorem precompMap_precomp (i j : C) (E : Over B) :
    φy.precompMap i j E ≫ mapsAlongLevels.precomp (ι i) E =
      enrichedHom (n := n) i j ◁ mapsAlongLevels.precomp (ι j) E ≫ φu.precompMap i j E := by
  rw [FamilyAction.precompMap, FamilyAction.precompMap, Category.assoc,
    ← mapsAlongLevels.precomp_whiskerRight_comp, ← comp_whiskerRight_assoc, hι,
    comp_whiskerRight_assoc, mapsAlongLevels.postcomp_whiskerRight_comp, ← whisker_exchange_assoc]

/-- The underlying action commutes with restriction along the maps between the families. -/
theorem precompAction_precomp (i j : C) (E : Over B) :
    φy.precompAction i j E ≫ (underlyingSegal n).map (mapsAlongLevels.precomp (ι i) E) =
      (underlyingSegal n).obj (enrichedHom (n := n) i j) ◁
        (underlyingSegal n).map (mapsAlongLevels.precomp (ι j) E) ≫
        φu.precompAction i j E := by
  rw [FamilyAction.precompAction, FamilyAction.precompAction, Category.assoc, ← Functor.map_comp,
    precompMap_precomp φu φy ι hι, Functor.map_comp, μ_natural_right_assoc]

/-- **Trivial restriction at condensates.** If restriction along the map at `X` is an equivalence
of underlying spaces of morphisms into `E` and a composite `Y ⟶ X ⟶ Y` condenses onto the
identity of `Y`, then restriction along the map at `Y` is an equivalence. -/
theorem isWeakEquivalence_underlying_precomp_of_condenses {E : Over B} {X Y : C}
    (hH : IsNFoldSegal ((underlyingSegal n).obj (enrichedHom (n := n) Y Y)))
    (kH : ∀ k, SSet.KanComplex (((underlyingSegal n).obj (enrichedHom (n := n) Y Y)).obj k))
    (hy : ∀ i, IsCompleteNFoldSegal ((underlyingSegal n).obj (mapsAlongLevels (y i) E)))
    (hu : ∀ i, IsCompleteNFoldSegal ((underlyingSegal n).obj (mapsAlongLevels (u i) E)))
    (hA : IsAbsolute ((underlyingSegal n).obj (mapsAlongLevels (y Y) E)))
    (hc : IsCondensationComplete ((underlyingSegal n).obj (mapsAlongLevels (u Y) E)))
    {g : ((underlyingSegal n).obj (enrichedHom (n := n) Y X)).Obj}
      {f : ((underlyingSegal n).obj (enrichedHom (n := n) X Y)).Obj}
    (hgf : Condenses ((underlyingSegal n).obj (enrichedHom (n := n) Y Y))
      (objMap (μ (underlyingSegal n) _ _ ≫ (underlyingSegal n).map (enrichedComp Y X Y)) ((g, f) :
          ((underlyingSegal n).obj (enrichedHom (n := n) Y X) ⊗
            (underlyingSegal n).obj (enrichedHom (n := n) X Y)).Obj))
      (objMap (ε (underlyingSegal n) ≫ (underlyingSegal n).map (enrichedId Y)) PUnit.unit))
    (hX : ∀ k, HigherCat.IsWeakEquivalence
      (((underlyingSegal n).map (mapsAlongLevels.precomp (ι X) E)).app k))
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      (((underlyingSegal n).map (mapsAlongLevels.precomp (ι Y) E)).app k) := by
  have w := fun i j => precompAction_precomp φu φy ι hι i j E
  have hn : IsNullSquare ((underlyingSegal n).map (mapsAlongLevels.precomp (ι Y) E))
      ((underlyingSegal n).map (mapsAlongLevels.precomp (ι Y) E))
      (actionAt (φy.precompAction Y Y E)
        (objMap (μ (underlyingSegal n) _ _ ≫ (underlyingSegal n).map (enrichedComp Y X Y)) ((g, f) :
          ((underlyingSegal n).obj (enrichedHom (n := n) Y X) ⊗
            (underlyingSegal n).obj (enrichedHom (n := n) X Y)).Obj)))
      (actionAt (φu.precompAction Y Y E)
        (objMap (μ (underlyingSegal n) _ _ ≫ (underlyingSegal n).map (enrichedComp Y X Y)) ((g, f) :
          ((underlyingSegal n).obj (enrichedHom (n := n) Y X) ⊗
            (underlyingSegal n).obj (enrichedHom (n := n) X Y)).Obj))) := by
    rw [φy.actionAt_comp, φu.actionAt_comp]
    exact isNullSquare_of_factor (fun K => (hy X).2.1 K.unop) (fun K => (hu X).2.1 K.unop) hX
      (actionAt_square (w X Y) f) (actionAt_square (w Y X) g)
  exact (isDwyerKanEquivalence_of_isNullSquare (w Y Y) hH kH (hy Y) (hu Y) (hy Y)
    (hu Y) hA hc hgf (φy.actionAt_id Y E ▸ isDwyerKanEquivalence_id_hom _)
    (φu.actionAt_id Y E ▸ isDwyerKanEquivalence_id_hom _) hn).1
      |>.isWeakEquivalence_app_of_isCompleteNFoldSegal (hy Y) (hu Y) k

end HigherFusion.Condensation
