import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.DeloopDense.Transition
import Canon.Bridge.Proofs.HigherCat.Tower.Projection
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda

/-!
# The tower at a corepresented source

For a symmetric monoidal `C` the value at `(⟨n⟩, K)` maps by a weak equivalence to the homotopy
limit of the tower of restrictions at the corepresented source, once this holds at each stage
for a single mark: the restrictions to the single marks interleave the tower with a tower of weak
equivalences.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_precomp_markProj`: the Segal map at corepresented sources.
* `HigherCat.Bridge.isWeakEquivalence_toRestrictionTower_corep`: the equivalence.
-/

open CategoryTheory Limits Simplicial MonoidalCategory Opposite

namespace HigherCat.Bridge

open InfinityCat

variable {k : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)

/-- The index functors of the deloopings. -/
abbrev deloopShapes (k : ℕ) (m : ℕ) :
    PointedIndex m k ⥤ SegalGamma × (Fin k → SimplexCategory)ᵒᵖ :=
  pointedIndex m k

/-- The tower of restrictions along the index functors of the deloopings. -/
abbrev deloopTower (F : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) : ℕᵒᵖ ⥤ SSet.{0} :=
  restrictionTower (deloopShapes k) (fun m => layerFunctor m k ⦋1⦌)
    layerFunctor_comp_pointedIndex F (Functor.uncurry.obj C)

/-- The map to the homotopy limit of the tower. -/
abbrev toDeloopTower (F : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    coherentNat F (Functor.uncurry.obj C) ⟶ towerHolim (deloopTower C F) :=
  toRestrictionTower (deloopShapes k) (fun m => layerFunctor m k ⦋1⦌)
    layerFunctor_comp_pointedIndex F (Functor.uncurry.obj C)

section General

variable {E : Type} [SmallCategory E] {D : ℕ → Type} [∀ m, SmallCategory (D m)]
  (Φ : ∀ m, D m ⥤ E) (ι : ∀ m, D m ⥤ D (m + 1)) (hι : ∀ m, ι m ⋙ Φ (m + 1) = Φ m)

/-- The transitions are natural in the source. -/
theorem restrictionStep_precomp {F F' G : E ⥤ SSet.{0}} (α : F' ⟶ F) (m : ℕ) :
    restrictionStep Φ ι hι F G m ≫ coherentNat.precomp (Functor.whiskerLeft (Φ m) α) _ =
      coherentNat.precomp (Functor.whiskerLeft (Φ (m + 1)) α) _ ≫
        restrictionStep Φ ι hι F' G m := by
  have key : ∀ (Ψ : D m ⥤ E) (e : ι m ⋙ Φ (m + 1) = Ψ),
      (coherentNat.reindex (ι m) (Φ (m + 1) ⋙ F) (Φ (m + 1) ⋙ G) ≫
          coherentNat.precomp (eqToHom (congrArg (· ⋙ F) e).symm) _ ≫
            coherentNat.postcomp _ (eqToHom (congrArg (· ⋙ G) e))) ≫
        coherentNat.precomp (Functor.whiskerLeft Ψ α) _ =
      coherentNat.precomp (Functor.whiskerLeft (Φ (m + 1)) α) _ ≫
        coherentNat.reindex (ι m) (Φ (m + 1) ⋙ F') (Φ (m + 1) ⋙ G) ≫
          coherentNat.precomp (eqToHom (congrArg (· ⋙ F') e).symm) _ ≫
            coherentNat.postcomp _ (eqToHom (congrArg (· ⋙ G) e)) := by
    rintro _ rfl
    simp only [eqToHom_refl, coherentNat.precomp_id, coherentNat.postcomp_id]
    rfl
  exact key _ (hι m)

/-- The constant tower projects to its value. -/
theorem constToCoherentNat_towerπ (W : SSet.{0}) :
    constToCoherentNat W ≫ towerπ ((Functor.const ℕᵒᵖ).obj W) = 𝟙 W := by
  ext l z
  show SSet.yonedaEquiv _ = z
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

/-- A simplicial set maps by a weak equivalence to the homotopy limit of the constant tower. -/
theorem isWeakEquivalence_constToCoherentNat (W : SSet.{0}) :
    IsWeakEquivalence (constToCoherentNat (J := ℕᵒᵖ) W) := by
  refine (isWeakEquivalence_evalAt_const (T := op 0)
    (fun j => (homOfLE (Nat.zero_le j.unop) : 0 ⟶ j.unop).op) W).of_comp_right ?_
  rw [constToCoherentNat_towerπ]
  exact isWeakEquivalence_id W

/-- Coherent transformations out of a corepresented diagram are the level of the cobar
construction. -/
noncomputable def coherentNatCorepIso (y : E) (G : E ⥤ SSet.{0}) :
    coherentNat (Canon.mapSpace.corep y) G ≅ (Canon.InjectiveReplacement.obj G).obj y :=
  coherentNatIso _ G ≪≫ Canon.mapSpace.evalCorep y _

/-- The identification is natural in the index. -/
theorem precomp_coherentNatCorepIso {y y' : E} (a : y ⟶ y') (G : E ⥤ SSet.{0}) :
    coherentNat.precomp (Canon.mapSpace.corepMap a) G ≫ (coherentNatCorepIso y' G).hom =
      (coherentNatCorepIso y G).hom ≫ (Canon.InjectiveReplacement.obj G).map a := by
  simp only [coherentNatCorepIso, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, precomp_coherentNatIso, Category.assoc, Canon.mapSpace.precomp_corepMap]

end General

variable {C} (hC : IsSymmetricMonoidalComplete C) (x : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ)

include hC

/-- The Segal map at corepresented sources. -/
theorem isWeakEquivalence_precomp_markProj :
    IsWeakEquivalence (Pi.lift fun j : Fin x.1 =>
      coherentNat.precomp (Canon.mapSpace.corepMap (markProj x j)) (Functor.uncurry.obj C)) := by
  let G := Functor.uncurry.obj C
  have hG : ∀ y, SSet.KanComplex (G.obj y) := fun y => (hC.2 y.1).2.1 _
  have hR : ∀ y, SSet.KanComplex ((Canon.InjectiveReplacement.obj G).obj y) := fun y =>
    have := kanComplex_coherentNat (Canon.mapSpace.corep y) hG
    kanComplex_of_isIso (coherentNatCorepIso y G).inv
  have hu : ∀ y, IsWeakEquivalence ((Canon.InjectiveReplacement.unit G).app y) := fun y =>
    (isWeakEquivalence_iff _).1 (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G y)
  have hseg : IsWeakEquivalence (Pi.lift fun j : Fin x.1 => G.map (markProj x j)) := by
    have e : (fun j : Fin x.1 => G.map (markProj x j)) =
        fun j : Fin x.1 => (C.map (SegalGamma.segalMorphism x.1 j)).app x.2 := funext fun j => by
      show (C.map (SegalGamma.segalMorphism x.1 j)).app x.2 ≫ (C.obj _).map (𝟙 x.2) = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [e]
    exact hC.1.2 x.1 x.2
  have h1 : IsWeakEquivalence (Pi.lift fun j : Fin x.1 =>
      (Canon.InjectiveReplacement.obj G).map (markProj x j)) := by
    refine (hu x).of_comp_left ?_
    have e : (Canon.InjectiveReplacement.unit G).app x ≫ (Pi.lift fun j : Fin x.1 =>
        (Canon.InjectiveReplacement.obj G).map (markProj x j)) =
        (Pi.lift fun j : Fin x.1 => G.map (markProj x j)) ≫ Limits.Pi.map fun _ =>
          (Canon.InjectiveReplacement.unit G).app (singleMark x) := by
      refine Limits.Pi.hom_ext _ _ fun j => ?_
      simp only [Category.assoc, limit.lift_π, Fan.mk_π_app, Limits.Pi.map_π, limit.lift_π_assoc]
      exact ((Canon.InjectiveReplacement.unit G).naturality _).symm
    rw [e]
    exact hseg.comp (@isWeakEquivalence_pi_map (Fin x.1) (fun _ => G.obj (singleMark x))
      (fun _ => (Canon.InjectiveReplacement.obj G).obj (singleMark x)) _ (fun _ => hG _)
      (fun _ => hR _) _ fun _ => hu _)
  have h2 : (Pi.lift fun j : Fin x.1 =>
      coherentNat.precomp (Canon.mapSpace.corepMap (markProj x j)) G) ≫
        (Limits.Pi.map fun _ => (coherentNatCorepIso (singleMark x) G).hom) =
      (coherentNatCorepIso x G).hom ≫ Pi.lift fun j : Fin x.1 =>
        (Canon.InjectiveReplacement.obj G).map (markProj x j) := by
    refine Limits.Pi.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, limit.lift_π, Fan.mk_π_app, Limits.Pi.map_π, limit.lift_π_assoc]
    exact precomp_coherentNatCorepIso _ G
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_of_isIso (Limits.Pi.map fun _ : Fin x.1 =>
      (coherentNatCorepIso (singleMark x) G).hom)) ?_
  rw [h2]
  exact (isWeakEquivalence_of_isIso _).comp h1

/-- The value at `x` maps by a weak equivalence to the homotopy limit of the tower at the source
corepresented by `x`, once each restriction for the single mark is a weak equivalence. -/
theorem isWeakEquivalence_toRestrictionTower_corep
    (hone : ∀ m, IsWeakEquivalence (coherentNat.reindex (pointedIndex m k)
      (Canon.mapSpace.corep (singleMark x)) (Functor.uncurry.obj C))) :
    IsWeakEquivalence (toDeloopTower C (Canon.mapSpace.corep x)) := by
  let G := Functor.uncurry.obj C
  let X := deloopTower C (Canon.mapSpace.corep x)
  let T := deloopTower C (Canon.mapSpace.corep (singleMark x))
  have hG : ∀ y, SSet.KanComplex (G.obj y) := fun y => (hC.2 y.1).2.1 _
  have hX : ∀ j, SSet.KanComplex (X.obj j) := fun j => kanComplex_coherentNat _ fun d => hG _
  have hT : ∀ j, SSet.KanComplex (T.obj j) := fun j => kanComplex_coherentNat _ fun d => hG _
  let P : ℕᵒᵖ ⥤ SSet.{0} := Functor.ofOpSequence
    (X := fun m => ∏ᶜ fun _ : Fin x.1 => T.obj (op m)) fun m =>
      Limits.Pi.map fun _ => transition T m
  have hP : ∀ j, SSet.KanComplex (P.obj j) := fun j =>
    @kanComplex_pi _ (fun _ : Fin x.1 => T.obj (op j.unop)) fun _ => hT _
  have htT : ∀ m, transition T m = restrictionStep (deloopShapes k)
      (fun m => layerFunctor m k ⦋1⦌) layerFunctor_comp_pointedIndex
      (Canon.mapSpace.corep (singleMark x)) G m := restrictionTower_map_succ _ _ _ _ _
  have htX : ∀ m, transition X m = restrictionStep (deloopShapes k)
      (fun m => layerFunctor m k ⦋1⦌) layerFunctor_comp_pointedIndex
      (Canon.mapSpace.corep x) G m := restrictionTower_map_succ _ _ _ _ _
  let e : X ⟶ P := NatTrans.ofOpSequence (fun m => toSingleMarks x m G) fun m => by
    refine Limits.Pi.hom_ext _ _ fun j => ?_
    have ht : P.map (homOfLE (Nat.le_succ m)).op = Limits.Pi.map fun _ => transition T m :=
      Functor.ofOpSequence_map_homOfLE_succ _ m
    rw [ht]
    dsimp only [toSingleMarks]
    erw [Category.assoc, limit.lift_π, Category.assoc, Limits.Pi.map_π, limit.lift_π_assoc]
    show transition X m ≫ _ = _ ≫ transition T m
    rw [htX, htT]
    exact restrictionStep_precomp _ _ _ _ m
  let c := restrictionCone (deloopShapes k) (fun m => layerFunctor m k ⦋1⦌)
    layerFunctor_comp_pointedIndex (Canon.mapSpace.corep x) G
  have hce : ∀ m, c.app (op m) ≫ e.app (op m) =
      (Pi.lift fun j : Fin x.1 =>
        coherentNat.precomp (Canon.mapSpace.corepMap (markProj x j)) G) ≫
        Limits.Pi.map fun _ => coherentNat.reindex (pointedIndex m k)
          (Canon.mapSpace.corep (singleMark x)) G := fun m => by
    refine Limits.Pi.hom_ext _ _ fun j => ?_
    show (coherentNat.reindex (pointedIndex m k) _ G ≫ toSingleMarks x m G) ≫ _ = _
    dsimp only [toSingleMarks]
    erw [Category.assoc, limit.lift_π, Category.assoc, Limits.Pi.map_π, limit.lift_π_assoc]
    exact (coherentNat.precomp_reindex (pointedIndex m k)
      (Canon.mapSpace.corepMap (markProj x j)) G).symm
  have hw : ∀ m, IsWeakEquivalence (c.app (op m) ≫ e.app (op m)) := fun m => by
    rw [hce]
    exact (isWeakEquivalence_precomp_markProj hC x).comp
      (@isWeakEquivalence_pi_map (Fin x.1)
        (fun _ => coherentNat (Canon.mapSpace.corep (singleMark x)) G) (fun _ => T.obj (op m)) _
        (fun _ => kanComplex_coherentNat _ hG) (fun _ => hT _) _ fun _ => hone m)
  have htP : ∀ m, IsWeakEquivalence (transition P m) := fun m => by
    show IsWeakEquivalence (P.map _)
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    refine @isWeakEquivalence_pi_map (Fin x.1) _ _ _ (fun _ => hT _) (fun _ => hT _) _ fun _ => ?_
    rw [htT]
    refine (hone (m + 1)).of_comp_left ?_
    erw [reindex_restrictionStep (deloopShapes k) (fun m => layerFunctor m k ⦋1⦌)
      layerFunctor_comp_pointedIndex (Canon.mapSpace.corep (singleMark x)) G m]
    exact hone m
  have hs : ∀ m, ∃ s : P.obj (op m) ⟶ X.obj (op m),
      HomotopyClass.mk (s ≫ e.app (op m)) = HomotopyClass.mk (𝟙 _) := fun m => by
    obtain ⟨w, -, hw'⟩ := @IsWeakEquivalence.exists_homotopyInverse _ _
      (kanComplex_coherentNat (Canon.mapSpace.corep x) hG) (hP (op m)) _ (hw m)
    exact ⟨w ≫ c.app (op m), (congrArg HomotopyClass.mk (Category.assoc _ _ _)).trans hw'⟩
  choose h hh using fun m => exists_step_factor x m hC
  have he := isWeakEquivalence_holim_postcomp hX hP htP e hs h fun m => by
    rw [htX]
    exact hh m
  refine (isWeakEquivalence_constToCoherentNat _).comp (he.of_comp_right ?_)
  rw [← coherentNat.postcomp_comp]
  exact isWeakEquivalence_postcomp _ (fun j => hw j.unop)
    (fun _ => kanComplex_coherentNat _ hG) hP

end HigherCat.Bridge
