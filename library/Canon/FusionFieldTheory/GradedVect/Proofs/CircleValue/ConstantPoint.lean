/-
Shifted cells on collapsed curves made constant at the point.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.EmptyCollapse
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.HeadedTrans
import Canon.FusionFieldTheory.Proofs.Boundary.ConstantRims
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PinnedSquareRows
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Models.WeakEquivalence.TrivialFibration

/-!
# Constant values at the collapsed point

Over no labels the spaces of cells are contractible, and the point over no labels is initial among
the indices. So shifted cells natural at a point are determined up to homotopy by their first
column and outer face, relative to both. Hence a family of cells on collapsed curves whose first
column and outer face are constant in the parameter is joined, keeping both, to one whose value at
the collapsed point is constant in the parameter.

## Main results

* `FusionFieldTheory.CircleValue.exists_pointEnds_extension`: cells at the point with given ends.
* `FusionFieldTheory.CircleValue.exists_constantPoint`: **a constant value at the point.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits HigherCat HomotopicalAlgebra CobordismLow
open scoped SSet.modelCategoryQuillen
open CobordismLow.DimensionOne (constPower)
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels shiftHead shiftTail joinIndex
  joinRight pointIndex)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- The point over no labels. -/
abbrev originIndex : Index 2 := Index.mk 0 pointIndex

/-- Maps out of the point over no labels agree. -/
theorem originIndex_hom_ext {x : Index 2} (f g : originIndex ⟶ x) : f = g :=
  Prod.ext (SegalGamma.hom_zero_ext _ _) (Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _))))

/-- The map from the point over no labels to an index. -/
abbrev fromOrigin (x : Index 2) : originIndex ⟶ x :=
  (SegalGamma.unitHom x.1,
    Quiver.Hom.op fun i ↦ SimplexCategory.const (x.2.unop i) (pointIndex i) (Fin.last _))

/-- The column of the point is the point. -/
abbrev fromColumn : (onLevels colLevels).obj originIndex ⟶ originIndex :=
  (𝟙 _, Quiver.Hom.op fun i ↦ SimplexCategory.const (pointIndex i)
    (colLevels.obj pointIndex i) 0)

/-- The column of the point and the point are isomorphic indices. -/
theorem fromColumn_fromOrigin :
    fromColumn ≫ fromOrigin ((onLevels colLevels).obj originIndex) = 𝟙 _ :=
  Prod.ext (SegalGamma.hom_zero_ext _ _) (Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _))))

/-- The two ends of a shifted cell at the point: its first column and its outer face. -/
abbrev pointEnd : Fin 2 → ((onLevels shiftLevels).obj originIndex ⟶ originIndex) :=
  ![(NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op shiftHead)).app originIndex ≫ fromColumn,
    (NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op shiftTail)).app originIndex]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- In the replacement of a target the cells over no labels are contractible. -/
theorem isWeakEquivalence_toUnit_model_zero (hC : IsTarget C)
    (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (toUnit ((model C).obj (((0 : ℕ) : SegalGamma), k))) := by
  let P := fun _ : Fin 0 ↦ (C.obj (1 : ℕ)).obj k
  have hiso : IsIso (toUnit (∏ᶜ P)) :=
    ⟨Limits.Pi.lift fun i ↦ i.elim0, Limits.Pi.hom_ext _ _ fun i ↦ i.elim0, toUnit_unique _ _⟩
  refine HigherCat.IsWeakEquivalence.of_comp_left ((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit (Functor.uncurry.obj C)
      (((0 : ℕ) : SegalGamma), k))) ?_
  rw [toUnit_unique (_ ≫ toUnit _)
    (Limits.Pi.lift (fun β : Fin 0 ↦ (C.map (SegalGamma.segalMorphism 0 β)).app k) ≫ toUnit _)]
  exact (hC.special 0 k).comp (@isWeakEquivalence_of_isIso _ _ _ hiso)

/-- **Cells at the point with given ends.** Over no labels shifted cells at the point with given
first column and outer face extend along monomorphisms. -/
theorem exists_pointEnds_extension (hC : IsTarget C) {A B : SSet.{0}} (i : A ⟶ B) [Mono i]
    (u : A ⟶ (model C).obj ((onLevels shiftLevels).obj originIndex))
    (v : Fin 2 → (B ⟶ (model C).obj originIndex))
    (hu : ∀ j, u ≫ (model C).map (pointEnd j) = i ≫ v j) :
    ∃ w, i ≫ w = u ∧ ∀ j, w ≫ (model C).map (pointEnd j) = v j := by
  have hM := Local.isInjectivelyFibrant_model hC
  have := Boundary.fibration_lift_map hM pointEnd fun {e} g g' j j' h ↦ by
    refine ⟨?_, originIndex_hom_ext g g'⟩
    have key : ∀ (j : Fin 2) (g : originIndex ⟶ e), Local.vertexMap (pointEnd j ≫ g) 0 0 = j := by
      intro j g
      fin_cases j
      · rfl
      · exact congrArg Fin.succ (Subsingleton.elim (α := Fin 1) _ 0)
    exact (key j g).symm.trans ((congrArg (fun z ↦ Local.vertexMap z 0 0) h).trans (key j' g'))
  have : Fibration (lift ((model C).map (pointEnd 0)) ((model C).map (pointEnd 1))) :=
    fibration_lift_of_vertexPower fun j : Fin 2 ↦ (model C).map (pointEnd j)
  let p := lift ((model C).map (pointEnd 0)) ((model C).map (pointEnd 1))
  have : SSet.KanComplex ((model C).obj ((onLevels shiftLevels).obj originIndex)) :=
    hM.kanComplex_obj _
  have : SSet.KanComplex ((model C).obj originIndex) := hM.kanComplex_obj _
  have h₀ := isWeakEquivalence_toUnit_model_zero hC (op pointIndex)
  have := kanComplex_tensor ((model C).obj originIndex) ((model C).obj originIndex)
  have hp : HigherCat.IsWeakEquivalence p := by
    refine HigherCat.IsWeakEquivalence.of_comp_right (g := toUnit _) ?_ ?_
    · rw [toUnit_unique (toUnit ((model C).obj originIndex ⊗ (model C).obj originIndex))
        ((model C).obj originIndex ◁ toUnit _ ≫ (ρ_ _).hom ≫ toUnit _)]
      exact (HigherCat.IsWeakEquivalence.tensor_left _ h₀).comp
        ((isWeakEquivalence_of_isIso _).comp h₀)
    · rw [toUnit_unique (p ≫ toUnit _) (toUnit _)]
      exact isWeakEquivalence_toUnit_model_zero hC _
  have := hasLiftingProperty_of_fibration_of_isWeakEquivalence hp i
  have sq : CommSq u i p (lift (v 0) (v 1)) :=
    ⟨CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (lift_fst _ _)).trans ((hu 0).trans
        ((congrArg (i ≫ ·) (lift_fst (v 0) (v 1)).symm).trans (Category.assoc _ _ _).symm))))
      ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (lift_snd _ _)).trans ((hu 1).trans
        ((congrArg (i ≫ ·) (lift_snd (v 0) (v 1)).symm).trans (Category.assoc _ _ _).symm))))⟩
  refine ⟨sq.lift, sq.fac_left, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [← lift_fst ((model C).map (pointEnd 0)) ((model C).map (pointEnd 1)),
      ← Category.assoc, sq.fac_right, lift_fst]
  · rw [← lift_snd ((model C).map (pointEnd 0)) ((model C).map (pointEnd 1)),
      ← Category.assoc, sq.fac_right, lift_snd]

/-- **Homotopies at the point.** A family of cells at the point whose ends are constant in the
parameter is joined, keeping both ends, to a constant family. -/
theorem exists_pointHomotopy (hC : IsTarget C) {K Q : SSet.{0}}
    (a : K ⊗ Q ⟶ (model C).obj ((onLevels shiftLevels).obj originIndex))
    (v : Fin 2 → (Q ⟶ (model C).obj originIndex))
    (ha : ∀ j, a ≫ (model C).map (pointEnd j) = snd K Q ≫ v j) :
    ∃ (b : Q ⟶ (model C).obj ((onLevels shiftLevels).obj originIndex))
      (G : (K ⊗ Q) ⊗ (Δ[1] : SSet.{0}) ⟶ (model C).obj ((onLevels shiftLevels).obj originIndex)),
      SSet.ι₀ ≫ G = a ∧ SSet.ι₁ ≫ G = snd K Q ≫ b ∧
        (∀ j, b ≫ (model C).map (pointEnd j) = v j) ∧
        ∀ j, G ≫ (model C).map (pointEnd j) = fst _ _ ≫ snd K Q ≫ v j := by
  obtain ⟨b, -, hb⟩ := exists_pointEnds_extension hC (⊥ : Q.Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to _) v fun j ↦ SSet.Subcomplex.isInitialBot.hom_ext _ _
  have := WeakEquivalence.mono_coprod_desc_ι (K ⊗ Q)
  obtain ⟨G, hG, hGv⟩ := exists_pointEnds_extension hC
    (coprod.desc (SSet.ι₀ : K ⊗ Q ⟶ (K ⊗ Q) ⊗ Δ[1]) SSet.ι₁) (coprod.desc a (snd K Q ≫ b))
    (fun j ↦ fst _ _ ≫ snd K Q ≫ v j) fun j ↦ coprod.hom_ext
      (by rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, ha, SSet.ι₀_fst_assoc])
      (by rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, Category.assoc, hb,
        SSet.ι₁_fst_assoc])
  refine ⟨b, G, ?_, ?_, hb, hGv⟩
  · rw [← coprod.inl_desc a (snd K Q ≫ b), ← hG, coprod.inl_desc_assoc]
  · rw [← coprod.inr_desc a (snd K Q ≫ b), ← hG, coprod.inr_desc_assoc]

/-- Natural maps out of a diagram moved along surjectively agree when they do at the point over
no labels. -/
theorem eq_of_app_originIndex {X Y : Index 2 ⥤ SSet.{0}} (hX : ∀ d, Epi (X.map (fromOrigin d)))
    {f g : X ⟶ Y} (h : f.app originIndex = g.app originIndex) : f = g :=
  NatTrans.ext (funext fun d ↦ by
    have := hX d
    rw [← cancel_epi (X.map (fromOrigin d)), f.naturality, g.naturality, h])

/-- The interchange of the ends of a cylinder with a factor on the left. -/
theorem whiskerLeft_end_associator (K Q : SSet.{0}) :
    K ◁ (SSet.ι₀ : Q ⟶ Q ⊗ Δ[1]) ≫ (α_ K Q Δ[1]).inv = SSet.ι₀ ∧
      K ◁ (SSet.ι₁ : Q ⟶ Q ⊗ Δ[1]) ≫ (α_ K Q Δ[1]).inv = SSet.ι₁ :=
  ⟨SSet.hom_ext fun _ ↦ rfl, SSet.hom_ext fun _ ↦ rfl⟩

/-- **A constant value at the point.** A family of shifted cells with first column constant in
the parameter, whose outer face at a point part is constant in it, is joined, keeping both, to
one whose value at that part is constant in it. -/
theorem exists_constantPoint (hC : IsTarget C) {K : SSet.{0}} {X : Local.Diagram 2}
    (i : joinIndex ⋙ pointLines ⟶ X) [Mono i]
    (z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ model C)
    (t : joinIndex ⋙ pointLines ⟶ model C) (W : X ⟶ onLevels shiftLevels ⋙ (model C ⋙ ihom K))
    (hW : W ≫ headRestrict (model C ⋙ ihom K) =
      pointFrom _ ≫ z ≫ constPower (onLevels colLevels ⋙ model C) K)
    (hWt : i ≫ W ≫ tailRestrict (model C ⋙ ihom K) = t ≫ constPower (model C) K) :
    ∃ (H : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ (model C ⋙ ihom K))
      (e : joinIndex ⋙ pointLines ⟶ onLevels shiftLevels ⋙ model C),
      cylinderStart X ≫ H = W ∧
        H ≫ headRestrict (model C ⋙ ihom K) =
          pointFrom _ ≫ z ≫ constPower (onLevels colLevels ⋙ model C) K ∧
        H ≫ tailRestrict (model C ⋙ ihom K) =
          cylinderProj X ≫ W ≫ tailRestrict (model C ⋙ ihom K) ∧
        i ≫ cylinderStop X ≫ H = e ≫ constPower (onLevels shiftLevels ⋙ model C) K := by
  let P := joinIndex ⋙ pointLines
  let M := model C
  let O := (onLevels shiftLevels).obj originIndex
  let v : Fin 2 → (P.obj originIndex ⟶ M.obj originIndex) :=
    ![toUnit _ ≫ z.app originIndex ≫ M.map fromColumn, t.app originIndex]
  have hv : ∀ j, (i.app originIndex ≫ W.app originIndex) ≫ (ihom K).map (M.map (pointEnd j)) =
      v j ≫ (constPower M K).app originIndex := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have h₁ := congrArg (fun f ↦ f.app originIndex) hW
      change _ = (toUnit _ ≫ z.app originIndex ≫ M.map fromColumn) ≫ _
      rw [show pointEnd 0 = (NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op shiftHead)).app
        originIndex ≫ fromColumn from rfl, Functor.map_comp, Functor.map_comp, Category.assoc,
        ← Category.assoc (W.app _)]
      refine (congrArg (fun f ↦ i.app _ ≫ f ≫ _) h₁).trans ?_
      change i.app _ ≫ (toUnit _ ≫ z.app _ ≫ (constPower M K).app _) ≫ _ = _
      rw [Category.assoc, Category.assoc]
      refine (congrArg (fun f ↦ i.app _ ≫ toUnit _ ≫ z.app _ ≫ f)
        ((constPower M K).naturality fromColumn).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (toUnit_unique _ (toUnit _))).trans ?_)
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
    · exact (Category.assoc _ _ _).trans (congrArg (fun f ↦ f.app originIndex) hWt)
  obtain ⟨b, G, hG₀, hG₁, hb, hGv⟩ := exists_pointHomotopy hC
    (uncurry (i.app originIndex ≫ W.app originIndex)) v fun j ↦ by
      rw [← uncurry_natural_right, hv]
      exact (uncurry_natural_left _ _).trans ((congrArg (_ ≫ ·) (uncurry_curry _)).trans
        (whiskerLeft_snd _ _))
  let G' : P.obj originIndex ⊗ Δ[1] ⟶ (ihom K).obj (M.obj O) :=
    curry ((α_ K _ Δ[1]).inv ≫ G)
  let Γ : P ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ (M ⋙ ihom K) :=
    { app := fun d ↦ G' ≫ (M ⋙ ihom K).map ((onLevels shiftLevels).map (fromOrigin d))
      naturality := fun d d' f ↦ by
        change (P.map f ▷ _) ≫ G' ≫ _ =
          (G' ≫ _) ≫ (M ⋙ ihom K).map ((onLevels shiftLevels).map f)
        rw [show P.map f = 𝟙 _ from rfl, id_whiskerRight, Category.id_comp, Category.assoc,
          ← Functor.map_comp, ← Functor.map_comp,
          originIndex_hom_ext (fromOrigin d ≫ f) (fromOrigin d')] }
  let e : P ⟶ onLevels shiftLevels ⋙ M :=
    { app := fun d ↦ b ≫ M.map ((onLevels shiftLevels).map (fromOrigin d))
      naturality := fun d d' f ↦ by
        change P.map f ≫ b ≫ _ = (b ≫ _) ≫ M.map ((onLevels shiftLevels).map f)
        rw [show P.map f = 𝟙 _ from rfl, Category.id_comp, Category.assoc,
          ← Functor.map_comp, ← Functor.map_comp,
          originIndex_hom_ext (fromOrigin d ≫ f) (fromOrigin d')] }
  have hPe : ∀ d, Epi (P.map (fromOrigin d)) := fun _ ↦
    inferInstanceAs (Epi (𝟙 (Δ[0] : SSet.{0})))
  have hCe : ∀ d, Epi ((P ⋙ tensorRight (Δ[1] : SSet.{0})).map (fromOrigin d)) := fun d ↦ by
    rw [Functor.comp_map, show P.map (fromOrigin d) = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
    exact ⟨fun g h e ↦ ((Category.id_comp g).symm.trans e).trans (Category.id_comp h)⟩
  have hΓ : Γ.app originIndex = G' := by
    change G' ≫ _ = G'
    rw [originIndex_hom_ext (fromOrigin originIndex) (𝟙 _), CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have he : e.app originIndex = b := by
    change b ≫ _ = b
    rw [originIndex_hom_ext (fromOrigin originIndex) (𝟙 _), CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have hend : ∀ j, G' ≫ (ihom K).map (M.map (pointEnd j)) =
      fst _ _ ≫ v j ≫ (constPower M K).app originIndex := fun j ↦ by
    refine (curry_natural_right _ _).symm.trans (uncurry_injective ?_)
    rw [uncurry_curry, uncurry_natural_left, uncurry_natural_left, Category.assoc, hGv]
    change _ = _ ≫ _ ≫ uncurry (curry (snd _ _))
    rw [uncurry_curry, whiskerLeft_snd, whiskerLeft_snd_assoc]
    exact SSet.hom_ext fun _ ↦ rfl
  obtain ⟨H, hH₀, hHh, hHt, hH₁⟩ := exists_homotopy_extension i
    (DimensionOne.isInjectivelyFibrant_power K (Local.isInjectivelyFibrant_model hC))
    (z ≫ constPower (onLevels colLevels ⋙ M) K) W hW Γ
    (eq_of_app_originIndex hPe (by
      rw [NatTrans.comp_app, NatTrans.comp_app, hΓ]
      refine (curry_natural_left _ _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ G) (whiskerLeft_end_associator K _).1).trans hG₀)))
    (eq_of_app_originIndex hCe (by
      rw [NatTrans.comp_app, NatTrans.comp_app, hΓ]
      change G' ≫ (ihom K).map (M.map
        ((NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op shiftHead)).app originIndex)) =
          toUnit _ ≫ z.app _ ≫ _
      rw [← Category.comp_id ((NatTrans.prod _ (NatTrans.op shiftHead)).app originIndex),
        ← fromColumn_fromOrigin, ← Category.assoc, Functor.map_comp, Functor.map_comp,
        ← Category.assoc]
      refine (congrArg (· ≫ _) (hend 0)).trans ?_
      rw [Category.assoc, Category.assoc, ← Functor.comp_map, ← (constPower M K).naturality]
      change fst _ _ ≫ (toUnit _ ≫ z.app _ ≫ M.map fromColumn) ≫ M.map _ ≫ _ = _
      rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, fromColumn_fromOrigin,
        CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc (fst _ _),
        toUnit_unique (fst _ _ ≫ toUnit _) (toUnit _)]
      rfl))
    (eq_of_app_originIndex hCe (by
      rw [hWt, NatTrans.comp_app, NatTrans.comp_app, hΓ]
      exact hend 1))
  refine ⟨H, e, hH₀, hHh, hHt, hH₁.trans (eq_of_app_originIndex hPe ?_)⟩
  rw [NatTrans.comp_app, NatTrans.comp_app, hΓ, he]
  refine (curry_natural_left _ _).symm.trans (uncurry_injective ?_)
  rw [uncurry_curry]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ G) (whiskerLeft_end_associator K _).2).trans (hG₁.trans ?_))
  rw [uncurry_natural_left]
  exact ((congrArg (K ◁ b ≫ ·) (uncurry_curry _)).trans (whiskerLeft_snd _ _)).symm

end FusionFieldTheory.CircleValue
