import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Good
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# The space of pairings as a pullback

The maps out of the diagram of a pairing are the arrows at the label `1` with an object over
`⟨2⟩` and a point over `⟨0⟩`, such that the source of the arrow is the fold of the object and
its target the image of the point.  Into an injectively fibrant diagram the ends of arrows form a
Kan fibration.

## Main results

* `CobordismLow.DimensionOne.isPullback_pairingSquare`: the pullback square.
* `CobordismLow.DimensionOne.fibration_edgeEnds`: the ends of arrows form a fibration.
* `CobordismLow.DimensionOne.fibration_map_labelLevel_segalMorphism`: so does a Segal morphism on
  objects over `⟨2⟩`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherCat.NUpleSimplicialSpace
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {G : Diagram}

/-- The identification of the two forms is an isomorphism. -/
instance isIso_objectsLevel (m : ℕ) : IsIso (objectsLevel m) := by
  refine ⟨(𝟙 _, Quiver.Hom.op (Fin.cases (𝟙 _) fun i => i.elim0)),
    Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj ?_),
    Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj ?_)⟩
  · exact hom_zeroIndex_ext _ _
  · funext k
    refine Fin.cases ?_ (fun k => k.elim0) k
    exact (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c =>
      Subsingleton.elim (α := Fin 1) _ _)))

/-- The two ways to write the arrows at a label are isomorphic. -/
instance isIso_arrowLevel : IsIso arrowLevel := by
  refine ⟨(𝟙 _, Quiver.Hom.op (Fin.cases (𝟙 _) fun i => i.elim0)),
    Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj ?_),
    Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj ?_)⟩ <;>
  · funext k
    refine Fin.cases ?_ (fun k => k.elim0) k
    rfl

section Coproduct

variable (A B : Diagram)

/-- The maps out of a coproduct are the pairs of maps. -/
theorem isIso_lift_precomp_coprod (G : Diagram) :
    IsIso (lift (Canon.mapSpace.precomp (coprod.inl : A ⟶ A ⨿ B) G)
      (Canon.mapSpace.precomp (coprod.inr : B ⟶ A ⨿ B) G)) := by
  have pb := Canon.mapSpace.isPullback_precomp
    (IsPushout.of_hasBinaryCoproduct' A B) G
  have hsub : ∀ (K : SSet.{0}) (f g : K ⟶ mapSpace (⊥_ Diagram) G), f = g := fun K f g =>
    (Canon.mapSpace.cotensorEquiv K).injective (initialIsInitial.hom_ext _ _)
  refine ⟨pb.lift (fst _ _) (snd _ _) (hsub _ _ _), ?_, ?_⟩
  · refine pb.hom_ext ?_ ?_
    · rw [Category.assoc, pb.lift_fst, lift_fst, Category.id_comp]
    · rw [Category.assoc, pb.lift_snd, lift_snd, Category.id_comp]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, pb.lift_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, pb.lift_snd, Category.id_comp]

end Coproduct

/-- The maps out of a corepresentable diagram are the level at an isomorphic index. -/
noncomputable def evalIso (G : Diagram) {d d' : Index} (u : d ⟶ d') [IsIso u] :
    mapSpace (corep d) G ≅ G.obj d' :=
  Canon.mapSpace.evalCorep d G ≪≫ asIso (G.map u)

/-- The maps out of two corepresentable diagrams are the pairs of points of the levels. -/
noncomputable def evalPairIso (G : Diagram) {a a' b b' : Index} (u : a ⟶ a') (v : b ⟶ b')
    [IsIso u] [IsIso v] : mapSpace (corep a ⨿ corep b) G ≅ G.obj a' ⊗ G.obj b' :=
  have := isIso_lift_precomp_coprod (corep a) (corep b) G
  asIso (lift (Canon.mapSpace.precomp (coprod.inl : corep a ⟶ _) G)
    (Canon.mapSpace.precomp (coprod.inr : corep b ⟶ _) G)) ≪≫ (evalIso G u ⊗ᵢ evalIso G v)

/-- Restriction along a map of corepresentable diagrams, read at isomorphic indices. -/
theorem precomp_evalIso {a a' b b' : Index} (u : a ⟶ a') (v : b ⟶ b') [IsIso u] [IsIso v]
    (f : a ⟶ b) (f' : a' ⟶ b') (h : f ≫ v = u ≫ f') :
    Canon.mapSpace.precomp (corepMap f) G ≫ (evalIso G v).hom =
      (evalIso G u).hom ≫ G.map f' := by
  change _ ≫ (Canon.mapSpace.evalCorep b G).hom ≫ G.map v =
    ((Canon.mapSpace.evalCorep a G).hom ≫ G.map u) ≫ G.map f'
  have hm := G.map_comp f v
  rw [h, G.map_comp] at hm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map v)
    (Canon.mapSpace.precomp_corepMap f G)).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg ((Canon.mapSpace.evalCorep a G).hom ≫ ·) hm.symm).trans
    (Category.assoc _ _ _).symm

/-- The index of the arrows at the label `1`, as it occurs in the slice at zero. -/
abbrev arrowsIndex : Index :=
  (((1 : ℕ) : SegalGamma), op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))

/-- A map of labels, on the indices of objects. -/
abbrev labelLevel {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    objectsIndex m ⟶ objectsIndex k :=
  (f, 𝟙 _)

/-- The source and the target of the arrows at the label `1`. -/
noncomputable abbrev edgeEnds (G : Diagram) :
    G.obj arrowsIndex ⟶ G.obj (objectsIndex 1) ⊗ G.obj (objectsIndex 1) :=
  lift (G.map (vertexLevel 0)) (G.map (vertexLevel 1))

/-- Changing a label commutes with the two ways to write objects. -/
theorem objectsLevel_comp_labelLevel {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    ((f, 𝟙 _) : Index.mk m 0 ⟶ Index.mk k 0) ≫ objectsLevel k = objectsLevel m ≫ labelLevel f :=
  Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

/-- The arrows of the pairings. -/
noncomputable def arrowsMap (G : Diagram) :
    mapSpace dualBase G ⟶ G.obj arrowsIndex :=
  Canon.mapSpace.precomp dualBase.arrow G ≫ (evalIso G arrowLevel).hom

/-- The objects over `⟨2⟩` and over `⟨0⟩` of the pairings. -/
noncomputable def objectsMap (G : Diagram) : mapSpace dualBase G ⟶
    G.obj (objectsIndex 2) ⊗ G.obj (objectsIndex 0) :=
  lift (Canon.mapSpace.precomp dualBase.points G ≫ (evalIso G (objectsLevel 2)).hom)
    (Canon.mapSpace.precomp dualBase.unit G ≫ (evalIso G (objectsLevel 0)).hom)

/-- Restriction to a summand of a coproduct of corepresentable diagrams. -/
theorem evalPairIso_hom_fst {a a' b b' : Index} (u : a ⟶ a') (v : b ⟶ b') [IsIso u] [IsIso v] :
    (evalPairIso G u v).hom ≫ fst _ _ =
      Canon.mapSpace.precomp (coprod.inl : corep a ⟶ corep a ⨿ corep b) G ≫
        (evalIso G u).hom := by
  simp [evalPairIso]

/-- Restriction to the other summand. -/
theorem evalPairIso_hom_snd {a a' b b' : Index} (u : a ⟶ a') (v : b ⟶ b') [IsIso u] [IsIso v] :
    (evalPairIso G u v).hom ≫ snd _ _ =
      Canon.mapSpace.precomp (coprod.inr : corep b ⟶ corep a ⨿ corep b) G ≫
        (evalIso G v).hom := by
  simp [evalPairIso]

/-- The ends of arrows, as restriction along the inclusion of the ends. -/
theorem precomp_pairingEnds :
    Canon.mapSpace.precomp pairingEnds G ≫
        (evalPairIso G (objectsLevel 1) (objectsLevel 1)).hom =
      (evalIso G arrowLevel).hom ≫ edgeEnds G := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, evalPairIso_hom_fst, ← Category.assoc, ← Canon.mapSpace.precomp_comp,
      pairingEnds, coprod.inl_desc, Category.assoc, lift_fst]
    exact precomp_evalIso _ _ _ _ (arrowLevel_comp_vertexLevel 1 0 rfl).symm
  · rw [Category.assoc, evalPairIso_hom_snd, ← Category.assoc, ← Canon.mapSpace.precomp_comp,
      pairingEnds, coprod.inr_desc, Category.assoc, lift_snd]
    exact precomp_evalIso _ _ _ _ (arrowLevel_comp_vertexLevel 0 1 rfl).symm

/-- The objects and arrows of a pairing form a pullback. -/
theorem isPullback_pairingSquare (G : Diagram) :
    IsPullback (arrowsMap G) (objectsMap G) (edgeEnds G)
      (G.map (labelLevel (SegalGamma.ofFun (m' := 1) ![1, 1])) ⊗ₘ
        G.map (labelLevel (SegalGamma.ofFun (m' := 1) ![]))) := by
  refine (Canon.mapSpace.isPullback_precomp (IsPushout.of_hasPushout pairingEnds pairingAttach)
    G).of_iso (Iso.refl _) (evalIso G arrowLevel)
    (evalPairIso G (objectsLevel 2) (objectsLevel 0))
    (evalPairIso G (objectsLevel 1) (objectsLevel 1)) ?_ ?_ precomp_pairingEnds ?_
  · exact (Category.id_comp _).symm
  · refine Eq.trans ?_ (Category.id_comp _).symm
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, evalPairIso_hom_fst, ← Category.assoc, ← Canon.mapSpace.precomp_comp]
      exact (lift_fst _ _).symm
    · rw [Category.assoc, evalPairIso_hom_snd, ← Category.assoc, ← Canon.mapSpace.precomp_comp]
      exact (lift_snd _ _).symm
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, evalPairIso_hom_fst, ← Category.assoc, ← Canon.mapSpace.precomp_comp,
        pairingAttach, coprod.inl_map, Category.assoc, tensorHom_fst, ← Category.assoc,
        evalPairIso_hom_fst, Category.assoc, Canon.mapSpace.precomp_comp, Category.assoc]
      refine congrArg (_ ≫ ·) (precomp_evalIso (objectsLevel 2) (objectsLevel 1) _ _ ?_)
      exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
    · rw [Category.assoc, evalPairIso_hom_snd, ← Category.assoc, ← Canon.mapSpace.precomp_comp,
        pairingAttach, coprod.inr_map, Category.assoc, tensorHom_snd, ← Category.assoc,
        evalPairIso_hom_snd, Category.assoc, Canon.mapSpace.precomp_comp, Category.assoc]
      refine congrArg (_ ≫ ·) (precomp_evalIso (objectsLevel 0) (objectsLevel 1) _ _ ?_)
      exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

/-- Maps of corepresentable diagrams given by the ends of arrows are monomorphisms. -/
theorem injective_endArrow_comp (i : Fin 2) (d : Index) :
    Function.Injective fun g : Index.mk 1 0 ⟶ d => endArrow i ≫ g := by
  intro g g' h
  exact Prod.ext ((Category.id_comp g.1).symm.trans ((congrArg Prod.fst h).trans
    (Category.id_comp g'.1))) (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

/-- The two ends of an arrow are disjoint. -/
theorem endArrow_comp_ne (d : Index) (g g' : Index.mk 1 0 ⟶ d) :
    endArrow 1 ≫ g ≠ endArrow 0 ≫ g' := by
  intro h
  have e := congrArg (fun t : d.2.unop ⟶ _ => (t 0).toOrderHom 0)
    (congrArg Quiver.Hom.unop (congrArg Prod.snd h))
  have h₀ : ∀ (i : Fin 2) (u : Index.mk 1 0 ⟶ d),
      ((endArrow i ≫ u).2.unop 0).toOrderHom 0 = i.succAbove (0 : Fin 1) := fun i u =>
    congrArg i.succAbove (Subsingleton.elim (α := Fin 1) _ _)
  exact absurd ((h₀ 1 g).symm.trans (e.trans (h₀ 0 g'))) (by decide)

/-- The inclusion of the ends of an arrow is a monomorphism. -/
instance mono_pairingEnds : Mono pairingEnds := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun d => ?_
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun n => (mono_iff_injective _).2 ?_
  let E := (evaluation Index SSet.{0}).obj d ⋙ (evaluation SimplexCategoryᵒᵖ (Type)).obj n
  obtain ⟨hl, hr, hc⟩ := (Types.binaryCofan_isColimit_iff _).1
    ⟨isColimitOfHasBinaryCoproductOfPreservesColimit E (corep (Index.mk 1 0))
      (corep (Index.mk 1 0))⟩
  have hl' : ∀ g, (pairingEnds.app d).app n (((coprod.inl :
      corep (Index.mk 1 0) ⟶ corep (Index.mk 1 0) ⨿ corep (Index.mk 1 0)).app d).app n g) =
        endArrow 1 ≫ g :=
    fun g => ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (coprod.inl_desc (corepMap (endArrow 1)) (corepMap (endArrow 0))) d) n) g
  have hr' : ∀ g, (pairingEnds.app d).app n (((coprod.inr :
      corep (Index.mk 1 0) ⟶ corep (Index.mk 1 0) ⨿ corep (Index.mk 1 0)).app d).app n g) =
        endArrow 0 ≫ g :=
    fun g => ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (coprod.inr_desc (corepMap (endArrow 1)) (corepMap (endArrow 0))) d) n) g
  have hcover := fun a => Set.eq_univ_iff_forall.1 hc.sup_eq_top a
  intro a b hab
  rcases hcover a with ⟨g, rfl⟩ | ⟨g, rfl⟩ <;> rcases hcover b with ⟨g', rfl⟩ | ⟨g', rfl⟩
  · exact congrArg _ (injective_endArrow_comp 1 d ((hl' g).symm.trans (hab.trans (hl' g'))))
  · exact absurd ((hl' g).symm.trans (hab.trans (hr' g'))) (endArrow_comp_ne d g g')
  · exact absurd ((hl' g').symm.trans (hab.symm.trans (hr' g))) (endArrow_comp_ne d g' g)
  · exact congrArg _ (injective_endArrow_comp 0 d ((hr' g).symm.trans (hab.trans (hr' g'))))

/-- Into an injectively fibrant diagram the ends of arrows form a fibration. -/
theorem fibration_edgeEnds (hG : Canon.IsInjectivelyFibrant G) : Fibration (edgeEnds G) := by
  have h := Canon.mapSpace.fibration_precomp pairingEnds hG
  rw [fibration_iff] at h ⊢
  exact (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk (evalIso G arrowLevel)
    (evalPairIso G (objectsLevel 1) (objectsLevel 1)) precomp_pairingEnds.symm)).1 h

/-- A Segal morphism out of two labels is an epimorphism. -/
theorem injective_pointArrow_comp (β : Fin 2) (d : Index) :
    Function.Injective fun g : Index.mk 1 0 ⟶ d => pointArrow β ≫ g := by
  intro g g' h
  refine Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j => ?_)))
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
  fin_cases j
  · exact g.1.hom.map_point.trans g'.1.hom.map_point.symm
  · have e := congrArg (fun u : @Quiver.Hom SegalGamma _ (2 : ℕ) d.1 => u.hom.toFun β.succ)
      (congrArg Prod.fst h)
    change g.1.hom.toFun (if β.succ.val = β.succ.val then 1 else 0) =
      g'.1.hom.toFun (if β.succ.val = β.succ.val then 1 else 0) at e
    rw [if_pos rfl] at e
    exact e

/-- A Segal morphism on objects over `⟨2⟩` is a fibration when the diagram is injectively
fibrant. -/
theorem fibration_map_labelLevel_segalMorphism (hG : Canon.IsInjectivelyFibrant G) (β : Fin 2) :
    Fibration (G.map (labelLevel (SegalGamma.segalMorphism 2 β))) := by
  have : Mono (corepMap (pointArrow β)) := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun d => ?_
    exact @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun n =>
      (mono_iff_injective _).2 (injective_pointArrow_comp β d)
  have h := Canon.mapSpace.fibration_precomp (corepMap (pointArrow β)) hG
  rw [fibration_iff] at h ⊢
  refine (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk (evalIso G (objectsLevel 2))
    (evalIso G (objectsLevel 1)) ?_)).1 h
  exact (precomp_evalIso (objectsLevel 2) (objectsLevel 1) (pointArrow β) _
    (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))).symm

end CobordismLow.DimensionOne
