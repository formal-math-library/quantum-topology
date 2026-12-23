import Canon.CobordismProgram.Powers.Proofs.SpreadPower
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections

/-!
# Spaces of maps out of corepresentable diagrams

Spaces of maps are contravariant in the source, and out of a product with a constant diagram they
are exponentials.  A corepresentable diagram is the product of the one with a vanishing index in a
direction and of a simplex spread along that direction, so an edge of the spaces of maps out of it
is invertible when its restrictions to the vertices of that simplex are.

## Main definitions and results

* `CobordismProgram.Powers.homSpacesMap`
* `CobordismProgram.Powers.homSpacesExp`
* `CobordismProgram.Powers.isInvertibleEdge_homSpaces_corep`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift toUnit)

namespace CobordismProgram.Powers

open Canon Canon.GammaSpace
open Canon.MultiSimplicialSpace (directionFunctor directionFunctor_obj_self
  directionFunctor_obj_of_ne OtherCoordinates)

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ}

/-- The spaces of maps are contravariant in the source. -/
noncomputable def homSpacesMap {P' P : GammaSpace.{0} n} (x : P' ⟶ P) (Z : GammaSpace.{0} n) :
    homSpaces P Z ⟶ homSpaces P' Z where
  app κ := mapSpace.precomp (x ▷ shape κ.unop) Z
  naturality κ κ' g := by
    change mapSpace.precomp (P ◁ shapeMap g.unop) Z ≫ _ =
      _ ≫ mapSpace.precomp (P' ◁ shapeMap g.unop) Z
    rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, whisker_exchange]

/-- The evaluation of the spaces of maps. -/
noncomputable abbrev homSpacesEval (P Z : GammaSpace.{0} n) :
    P ⊗ constantLevels (homSpaces P Z) ⟶ Z :=
  homSpacesEquiv P Z _ (𝟙 (homSpaces P Z))

/-- The change of source corresponds to evaluation along it. -/
theorem homSpacesEquiv_homSpacesMap {P' P : GammaSpace.{0} n} (x : P' ⟶ P) (Z : GammaSpace.{0} n) :
    homSpacesEquiv P' Z _ (homSpacesMap x Z) = x ▷ _ ≫ homSpacesEval P Z := by
  refine NatTrans.ext (funext fun p => SSet.hom_ext fun l => ?_)
  ext z
  rfl

variable {C P : GammaSpace.{0} n} {A : MultiSimplicialSpace.{0} n}

/-- Maps out of a product with a constant diagram, into the exponential. -/
noncomputable def homSpacesExp (r : C ⊗ constantLevels A ⟶ P) (Z : GammaSpace.{0} n) :
    homSpaces P Z ⟶ diagramExp A (homSpaces C Z) :=
  curry ((homSpacesEquiv C Z _).symm ((α_ C (constantLevels A) (constantLevels (homSpaces P Z))).inv
    ≫ r ▷ _ ≫ homSpacesEval P Z))

/-- Out of a product with a constant diagram the spaces of maps are the exponential. -/
theorem isIso_homSpacesExp (r : C ⊗ constantLevels A ⟶ P) [IsIso r] (Z : GammaSpace.{0} n) :
    IsIso (homSpacesExp r Z) := by
  refine isIso_of_yoneda_map_bijective _ fun X => ?_
  let e : (X ⟶ homSpaces P Z) ≃ (X ⟶ diagramExp A (homSpaces C Z)) :=
    (homSpacesEquiv P Z X).trans <|
      (((α_ C (constantLevels A) (constantLevels X)).symm ≪≫
          whiskerRightIso (asIso r) (constantLevels X)).symm.homCongr (Iso.refl Z)).trans <|
        (homSpacesEquiv C Z (A ⊗ X)).symm.trans ((ihom.adjunction A).homEquiv _ _)
  convert e.bijective using 1
  funext u
  refine uncurry_injective ((uncurry_natural_left _ _).trans
    ((congrArg (_ ≫ ·) (uncurry_curry _)).trans (Eq.trans ?_ (uncurry_curry _).symm)))
  refine (homSpacesEquiv C Z _).injective ?_
  refine (homSpacesEquiv_comp _ _).trans ((congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _)).trans
    (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm))
  refine NatTrans.ext (funext fun p => SSet.hom_ext fun l => ?_)
  ext z
  rfl

/-- Evaluation at a point of the constant factor is the change of source. -/
theorem homSpacesExp_exponentialEval (r : C ⊗ constantLevels A ⟶ P)
    (a : 𝟙_ (MultiSimplicialSpace.{0} n) ⟶ A) (Z : GammaSpace.{0} n) :
    homSpacesExp r Z ≫ exponentialEval a =
      homSpacesMap (lift (𝟙 C) (toUnit C ≫ Functor.whiskerLeft _ a) ≫ r) Z := by
  refine (homSpacesEquiv C Z _).injective ?_
  rw [homSpacesEquiv_homSpacesMap]
  have h : homSpacesExp r Z ≫ exponentialEval a =
      lift (toUnit _ ≫ a) (𝟙 _) ≫ uncurry (homSpacesExp r Z) := by
    rw [exponentialEval, uncurry_eq, CartesianMonoidalCategory.lift_whiskerLeft_assoc,
      CartesianMonoidalCategory.comp_lift_assoc]
    simp
  rw [h, homSpacesEquiv_comp, homSpacesExp, uncurry_curry, Equiv.apply_symm_apply]
  refine NatTrans.ext (funext fun p => SSet.hom_ext fun l => ?_)
  ext z
  rfl

variable (m : ℕ) (i : Fin n) (l : MultiSimplex n)

/-- The corepresentable diagram at a level and a multi-index. -/
abbrev levelCorep (m : ℕ) (l : MultiSimplex n) : GammaSpace.{0} n :=
  mapSpace.corep ((SegalGamma.mk m, op l) : SegalGamma × (MultiSimplex n)ᵒᵖ)

/-- The inclusion of the index at a vertex of a direction. -/
def vertexIndex (v : Fin ((l i).len + 1)) : Function.update l i ⦋0⦌ ⟶ l := fun j =>
  if h : j = i then SimplexCategory.const _ (l i) v ≫ eqToHom (by rw [h])
  else eqToHom (Function.update_of_ne h _ _)

/-- A corepresentable diagram as a product with a spread simplex. -/
def splitCorep :
    levelCorep m (Function.update l i ⦋0⦌) ⊗
      constantLevels (spreadShape i (SSet.stdSimplex.{0}.obj (l i))) ⟶ levelCorep m l where
  app q :=
    { app := fun d => ↾fun x =>
        ((x.1.1, Quiver.Hom.op fun j => if h : j = i then
            eqToHom (by subst h; rfl) ≫ SSet.stdSimplex.objEquiv x.2.2 ≫
              eqToHom (by subst h; rfl)
          else x.1.2.unop j ≫ eqToHom (Function.update_of_ne h _ _)) :
          (SegalGamma.mk m, op l) ⟶ q)
      naturality := fun _ _ _ => rfl }
  naturality q q' g := by
    refine SSet.hom_ext fun d => ?_
    ext ⟨⟨g₁, g₂⟩, g₀, t⟩
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun j => ?_))
    change dite (j = i) _ _ = g.2.unop j ≫ dite (j = i) _ _
    by_cases h : j = i
    · subst h
      simp only [dif_pos, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · simp only [dif_neg h]
      exact Category.assoc _ _ _

/-- The splitting of a corepresentable diagram is an isomorphism. -/
theorem isIso_splitCorep : IsIso (splitCorep m i l) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro q
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  refine (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · rintro ⟨⟨g₁, g₂⟩, g₀, t⟩ ⟨⟨g₁', g₂'⟩, g₀', t'⟩ e
    obtain ⟨rfl, e₂⟩ := Prod.ext_iff.1 e
    have e₂ := congrFun (congrArg Quiver.Hom.unop e₂)
    refine Prod.ext (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun j => ?_)))
      (Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _)) ?_)
    · by_cases h : j = i
      · have : Subsingleton (q.2.unop j ⟶ Function.update l i ⦋0⦌ j) := by
          rw [h, Function.update_self]
          infer_instance
        exact Subsingleton.elim _ _
      · exact (cancel_mono (eqToHom (Function.update_of_ne h ⦋0⦌ l))).1
          ((dif_neg h).symm.trans ((e₂ j).trans (dif_neg h)))
    · refine SSet.stdSimplex.objEquiv.injective ?_
      have := (dif_pos rfl).symm.trans ((e₂ i).trans (dif_pos rfl))
      simpa using this
  · rintro ⟨g₁, g₂⟩
    refine ⟨((g₁, Quiver.Hom.op fun j => if h : j = i then
        SimplexCategory.const _ ⦋0⦌ 0 ≫ eqToHom (by rw [h, Function.update_self])
      else g₂.unop j ≫ eqToHom (Function.update_of_ne h _ _).symm),
      ⟨fun j => SimplexCategory.const _ _ 0⟩, SSet.stdSimplex.objEquiv.symm (g₂.unop i)),
      Prod.ext rfl (Quiver.Hom.unop_inj (funext fun j => ?_))⟩
    change dite (j = i) _ _ = g₂.unop j
    by_cases h : j = i
    · subst h
      simp
    · simp only [dif_neg h]
      change (dite (j = i) _ _) ≫ _ = _
      simp [dif_neg h]

/-- The splitting at a vertex is the inclusion of the index at it. -/
theorem lift_spreadPoint_comp_splitCorep (v : (SSet.stdSimplex.{0}.obj (l i)) _⦋0⦌) :
    lift (𝟙 (levelCorep m (Function.update l i ⦋0⦌)))
        (toUnit _ ≫ Functor.whiskerLeft _ (spreadPoint i v)) ≫ splitCorep m i l =
      mapSpace.corepMap (((𝟙 (SegalGamma.mk m)),
        (vertexIndex i l ((SSet.stdSimplex.objEquiv v).toOrderHom 0)).op) :
          (SegalGamma.mk m, op l) ⟶ (SegalGamma.mk m, op (Function.update l i ⦋0⦌))) := by
  refine NatTrans.ext (funext fun q => SSet.hom_ext fun d => ?_)
  ext ⟨g₁, g₂⟩
  refine Prod.ext (Category.id_comp g₁).symm (Quiver.Hom.unop_inj (funext fun j => ?_))
  change dite (j = i) _ _ = g₂.unop j ≫ dite (j = i) _ _
  by_cases h : j = i
  · subst h
    simp only [dif_pos, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      congrArg (fun t => (SSet.stdSimplex.objEquiv v).toOrderHom t)
        (Subsingleton.elim (α := Fin 1) _ _)))
  · simp only [dif_neg h]
    rfl

/-- An edge of the spaces of maps out of a corepresentable diagram is invertible when its
restrictions to the vertices in the direction are. -/
theorem isInvertibleEdge_homSpaces_corep {Z : GammaSpace.{0} n}
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : IsInjectivelyFibrant Z)
    (k : MultiSimplex n) (f : (((homSpaces (levelCorep m l) Z).direction i k) _⦋1⦌) _⦋0⦌)
    (h : ∀ v : Fin ((l i).len + 1),
      ((homSpaces (levelCorep m (Function.update l i ⦋0⦌)) Z).direction i k).IsInvertibleEdge
        (((homSpacesMap (mapSpace.corepMap ((𝟙 (SegalGamma.mk m), (vertexIndex i l v).op) :
          (SegalGamma.mk m, op l) ⟶ (SegalGamma.mk m, op (Function.update l i ⦋0⦌)))) Z).app
            (op ((directionFunctor i k).obj ⦋1⦌))).app (op ⦋0⦌) f)) :
    ((homSpaces (levelCorep m l) Z).direction i k).IsInvertibleEdge f := by
  have := isIso_splitCorep m i l
  have := isIso_homSpacesExp (splitCorep m i l) Z
  let C := levelCorep m (Function.update l i ⦋0⦌)
  let A := spreadShape i (SSet.stdSimplex.{0}.obj (l i))
  let Φ : (homSpaces (levelCorep m l) Z).direction i k ⟶
      MultiSimplicialSpace.direction (diagramExp A (homSpaces C Z)) i k :=
    Functor.whiskerLeft (directionFunctor i k).op (homSpacesExp (splitCorep m i l) Z)
  have hC := isInjectivelyFibrant_homSpaces C hZ'
  have hΦ : (MultiSimplicialSpace.direction (diagramExp A (homSpaces C Z)) i k).IsInvertibleEdge
      ((Φ.app _).app _ f) := by
    refine isInvertibleEdge_of_exponentialEval
      (MultiSimplicialSpace.isDiscretelyFibrant_direction hC i k)
      (isCompleteSegalSpace_direction_homSpaces hZ hZ' C i k).toIsSegalSpace _ fun v => ?_
    refine (congrArg ((homSpaces C Z).direction i k).IsInvertibleEdge ?_).mpr
      (h ((SSet.stdSimplex.objEquiv v).toOrderHom 0))
    rw [← lift_spreadPoint_comp_splitCorep, ← homSpacesExp_exponentialEval]
    rfl
  have hI : IsIso Φ := inferInstanceAs (IsIso (Functor.whiskerLeft _ _))
  have := hΦ.map (inv Φ)
  rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app, IsIso.hom_inv_id] at this

end CobordismProgram.Powers
