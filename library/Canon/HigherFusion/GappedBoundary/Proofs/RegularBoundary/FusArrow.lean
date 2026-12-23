import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.TargetValue
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.LabelTarget
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.HomSpaceFst
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.TensorCat.SubcategoryModels
import Canon.Lemmas.TensorCat.VecFusion

/-!
# The regular module in `Fus`

In every presentation the regular module of a fusion category is a 1-morphism of `Fus` from the
unit, and the objects of `Fus` in one component of the presentation are in one component of
`Fus`.

## Main results

* `HigherFusion.isRegularModule_regularFromVect`
* `HigherFusion.labelPoint_mem_fusGamma`: 1-morphisms of `Fus` from labels.
* `HigherFusion.π₀_mk_fusGamma_obj_eq`: `Fus` is injective on components of objects.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace TensorCat CobordismProgram
open FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

/-- A fusion category acting on itself from the right is its regular module. -/
theorem isRegularModule_regularFromVect (Φ : FinTensorCat.{0, 0, 1} ℂ) :
    IsRegularModule (regularFromVect Φ) :=
  ⟨𝟭 _, (BimoduleFunctor.id ℂ Φ.carrier Φ.carrier (FinBimodCat.regular Φ).carrier).rightLinear,
    inferInstanceAs (𝟭 Φ.carrier).IsEquivalence, isRightExactLinear_id⟩

/-- The category of finite-dimensional vector spaces is a fusion category. -/
theorem isFusionCat_vectCat : IsFusionCat (FinTensorCat.vect ℂ) :=
  ⟨fgModuleCat_isMultifusion, TensorCat.Witnesses.fgModuleCat_not_isZero_unit⟩

/-- The arrows of a complete fold Segal space form one. -/
theorem isCompleteNFoldSegal_firstArrows {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    (h : IsCompleteNFoldSegal X) : IsCompleteNFoldSegal (X.curry.obj (op ⦋1⦌)) :=
  ⟨h.1.curry_obj _, fun _ => h.2.1 _, fun i => (h.2.2 i.succ).curry_obj _⟩

/-- The endomorphisms of `⟨1⟩`: the identity and the map through `⟨0⟩`. -/
theorem segalGamma_one_cases (g : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :
    g = 𝟙 _ ∨ ∃ z : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ),
      g = z ≫ SegalGamma.unitHom (1 : ℕ) := by
  rcases Fin.exists_fin_two.1 ⟨g.hom.toFun (1 : Fin 2), rfl⟩ with h | h
  · refine Or.inr ⟨InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl }, ?_⟩
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    fin_cases j
    · exact g.hom.map_point
    · exact h
  · refine Or.inl ?_
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    fin_cases j
    · exact g.hom.map_point
    · exact h

/-- The endomorphisms of the interval: the identity and the constants. -/
theorem interval_cases (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    f = 𝟙 _ ∨ ∃ i, f = SimplexCategory.const _ _ i := by
  have hm : f.toOrderHom (0 : Fin 2) ≤ f.toOrderHom (1 : Fin 2) :=
    f.toOrderHom.monotone (Fin.zero_le _)
  by_cases h : f.toOrderHom (0 : Fin 2) = f.toOrderHom (1 : Fin 2)
  · refine Or.inr ⟨f.toOrderHom (0 : Fin 2), SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun j => ?_))⟩
    fin_cases j
    · rfl
    · exact h.symm
  · refine Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_)))
    have hlt : (f.toOrderHom (0 : Fin 2)).val < (f.toOrderHom (1 : Fin 2)).val :=
      lt_of_le_of_ne hm fun h' => h (Fin.ext h')
    have hb : (f.toOrderHom (1 : Fin 2)).val < 2 := (f.toOrderHom (1 : Fin 2)).isLt
    fin_cases j
    · exact Fin.ext (show (f.toOrderHom (0 : Fin 2)).val = 0 by omega)
    · exact Fin.ext (show (f.toOrderHom (1 : Fin 2)).val = 1 by omega)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- A 1-morphism in the component of one of `Fus` is one of `Fus`. -/
theorem mem_fusArrows_of_π₀_mk_eq {f f' : ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (hf : f' ∈ fusArrows P) (h : SSet.π₀.mk f' = SSet.π₀.mk f) : f ∈ fusArrows P := by
  obtain ⟨Φ, Ψ, M, hΦ, hΨ, hM, he⟩ := hf
  exact ⟨Φ, Ψ, M, hΦ, hΨ, hM, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_firstArrows P.complete) he
    (isEquivalentObj_arrows_of_π₀_mk_eq P.monoidal h)⟩

/-- The identity of an object of `Fus` is a 1-morphism of `Fus`. -/
theorem degenerate_mem_fusArrows {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    {x : (A.obj (1 : ℕ)).Obj} (hx : SSet.π₀.mk x = SSet.π₀.mk (P.obj Φ))
    (φ : op (zeroIndex 3) ⟶ op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) :
    ((A.obj (1 : ℕ)).map φ).app (op ⦋0⦌) x ∈ fusArrows P := by
  refine ⟨Φ, Φ, FinBimodCat.regular Φ, hΦ, hΦ, hΦ.1.toIsSemisimple,
    isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_firstArrows P.complete) ?_
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_firstArrows P.complete) _ _).2
        (congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).map φ)) hx.symm))⟩
  rw [show φ = (toZero _).op from Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)]
  exact homSpaceFst_idHom_toZero _ _ ▸ IsEquivalentObj.map _ (P.one_regular _)

/-- The images over `⟨1⟩` of the cells of `⟨0⟩` are identities of the unit. -/
theorem π₀_mk_map_unitHom (hA : IsSymmetricMonoidalComplete A) (e : (A.obj (0 : ℕ)).Obj) (K : (Fin 3 → SimplexCategory)ᵒᵖ)
    (w : ((A.obj (0 : ℕ)).obj K) _⦋0⦌) :
    SSet.π₀.mk (((A.map (SegalGamma.unitHom (1 : ℕ))).app K).app (op ⦋0⦌) w) =
      SSet.π₀.mk (((A.obj (1 : ℕ)).map (toZero K.unop).op).app (op ⦋0⦌)
        (gammaBase A e (1 : ℕ))) := by
  have := subsingleton_π₀_gammaZero hA K
  refine (congrArg (SSet.mapπ₀ ((A.map (SegalGamma.unitHom (1 : ℕ))).app K))
    (Subsingleton.elim (SSet.π₀.mk w)
      (SSet.π₀.mk (((A.obj (0 : ℕ)).map (toZero K.unop).op).app (op ⦋0⦌) e)))).trans ?_
  exact congrArg SSet.π₀.mk
    (congrArg (fun t => t.app (op ⦋0⦌) e)
      ((A.map (SegalGamma.unitHom (1 : ℕ))).naturality (toZero K.unop).op))

/-- A 1-morphism labelled by a semisimple bimodule category of fusion categories, and with
ends labelled by them, is a cell of `Fus`. -/
theorem labelPoint_mem_fusGamma {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (hΨ : IsFusionCat Ψ) (M : FinBimodCat ℂ Φ Ψ) (hM : IsSemisimple M.carrier) :
    labelPoint P M ∈ (subGammaLevel A
      {x | ∃ Φ, IsFusionCat Φ ∧ IsEquivalentObj (A.obj (1 : ℕ)) (P.obj Φ) x}
      (fusArrows P) (1 : ℕ) (op (arrowIndex 2))).obj (op ⦋0⦌) := by
  obtain ⟨-, e, he⟩ := P.obj_vect
  have hsrc := π₀_mk_sourceMap_labelPoint P M
  have htgt := π₀_mk_targetMap_labelPoint P M
  have he' : SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk (P.obj (FinTensorCat.vect ℂ)) :=
    (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he
  intro g v
  obtain rfl : v = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  simp only [CategoryTheory.Functor.map_id, types_id_apply]
  rcases segalGamma_one_cases g with rfl | ⟨z, rfl⟩
  · simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, types_id_apply]
    refine ⟨fun φ => ?_, fun φ => ?_⟩
    · rcases Fin.exists_fin_two.1 ⟨(φ.unop 0).toOrderHom (0 : Fin 1), rfl⟩ with h | h
      · refine ⟨Φ, hΦ, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2
          (hsrc.symm.trans (congrArg (fun t => SSet.π₀.mk (((A.obj (1 : ℕ)).map t).app (op ⦋0⦌)
            (labelPoint P M))) ?_))⟩
        exact Quiver.Hom.unop_inj (hom_three_ext
          ((SimplexCategory.eq_const_of_zero (φ.unop 0)).trans
            (congrArg (SimplexCategory.const _ _) h)).symm
          (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))
      · refine ⟨Ψ, hΨ, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2
          (htgt.symm.trans (congrArg (fun t => SSet.π₀.mk (((A.obj (1 : ℕ)).map t).app (op ⦋0⦌)
            (labelPoint P M))) ?_))⟩
        exact Quiver.Hom.unop_inj (hom_three_ext
          ((SimplexCategory.eq_const_of_zero (φ.unop 0)).trans
            (congrArg (SimplexCategory.const _ _) h)).symm
          (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))
    · rcases interval_cases (φ.unop 0) with h | ⟨i, h⟩
      · obtain rfl : φ = 𝟙 _ := Quiver.Hom.unop_inj (hom_three_ext h
          (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))
        rw [(A.obj (1 : ℕ)).map_id]
        exact ⟨Φ, Ψ, M, hΦ, hΨ, hM, IsEquivalentObj.refl _ _⟩
      · have key : ∀ ψ : zeroIndex 3 ⟶ arrowIndex 2, φ.unop = toZero _ ≫ ψ →
            ∀ Θ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Θ →
              SSet.π₀.mk (((A.obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌) (labelPoint P M)) =
                SSet.π₀.mk (P.obj Θ) →
              ((A.obj (1 : ℕ)).map φ).app (op ⦋0⦌) (labelPoint P M) ∈ fusArrows P := by
          intro ψ hψ Θ hΘ hp
          rw [show φ = ψ.op ≫ (toZero _).op from Quiver.Hom.unop_inj hψ, Functor.map_comp]
          exact degenerate_mem_fusArrows P hΘ hp _
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
        · exact key (sourceHom 2) (hom_three_ext (h.trans rfl)
            (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))
            Φ hΦ hsrc
        · exact key (HalfInterval.targetHom 2) (hom_three_ext (h.trans rfl)
            (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))
            Ψ hΨ htgt
  · have hz := π₀_mk_map_unitHom P.monoidal e (op (arrowIndex 2))
      (((A.map z).app (op (arrowIndex 2))).app (op ⦋0⦌) (labelPoint P M))
    rw [show ((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (arrowIndex 2))).app (op ⦋0⦌)
        (((A.map z).app (op (arrowIndex 2))).app (op ⦋0⦌) (labelPoint P M)) =
      ((A.map (z ≫ SegalGamma.unitHom (1 : ℕ))).app (op (arrowIndex 2))).app (op ⦋0⦌)
        (labelPoint P M) by rw [A.map_comp]; rfl] at hz
    have hn : ∀ {K : Fin 3 → SimplexCategory} (φ : op (arrowIndex 2) ⟶ op K),
        SSet.π₀.mk (((A.obj (1 : ℕ)).map (toZero K).op).app (op ⦋0⦌) (gammaBase A e (1 : ℕ))) =
          SSet.π₀.mk (((A.map (z ≫ SegalGamma.unitHom (1 : ℕ))).app (op K)).app (op ⦋0⦌)
            (((A.obj (1 : ℕ)).map φ).app (op ⦋0⦌) (labelPoint P M))) := by
      intro K φ
      rw [show (toZero K).op = (toZero (arrowIndex 2)).op ≫ φ from
        Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _), Functor.map_comp]
      refine (congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).map φ)) hz.symm).trans ?_
      exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) (labelPoint P M))
        ((A.map (z ≫ SegalGamma.unitHom (1 : ℕ))).naturality φ)).symm
    refine ⟨fun φ => ⟨_, isFusionCat_vectCat,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 ?_⟩,
      fun φ => mem_fusArrows_of_π₀_mk_eq P
        (degenerate_mem_fusArrows P isFusionCat_vectCat he' (toZero _).op) (hn φ)⟩
    refine he'.symm.trans (Eq.trans (congrArg SSet.π₀.mk ?_) (hn φ))
    rw [show (toZero (zeroIndex 3)).op = 𝟙 _ from Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _),
      CategoryTheory.Functor.map_id]
    rfl

/-- Over `⟨0⟩` there is an object of `Fus`, the unit. -/
theorem nonempty_fusGamma_obj_zero : Nonempty ((fusGamma P).obj (0 : ℕ)).Obj := by
  obtain ⟨-, e, he⟩ := P.obj_vect
  have he' : SSet.π₀.mk (gammaBase A e (1 : ℕ)) = SSet.π₀.mk (P.obj (FinTensorCat.vect ℂ)) :=
    (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he
  refine ⟨⟨e, fun g v => ?_⟩⟩
  obtain rfl : v = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  obtain rfl : g = SegalGamma.unitHom (1 : ℕ) := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    fin_cases j
    exact g.hom.map_point
  simp only [CategoryTheory.Functor.map_id, types_id_apply]
  refine ⟨fun φ => ?_, fun φ => ?_⟩
  · obtain rfl : φ = 𝟙 _ := Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    rw [CategoryTheory.Functor.map_id]
    exact ⟨_, isFusionCat_vectCat,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 he'.symm⟩
  · exact mem_fusArrows_of_π₀_mk_eq P (degenerate_mem_fusArrows P isFusionCat_vectCat he' φ)
      (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) e)
        ((A.map (SegalGamma.unitHom (1 : ℕ))).naturality φ)).symm)

/-- `Fus` is injective on components of objects. -/
theorem π₀_mk_fusGamma_obj_eq {y y' : ((fusGamma P).obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk (objMap ((fusGamma.ι P).app (1 : ℕ)) y) =
      SSet.π₀.mk (objMap ((fusGamma.ι P).app (1 : ℕ)) y')) :
    SSet.π₀.mk y = SSet.π₀.mk y' := by
  have : SSet.KanComplex ((A.obj (1 : ℕ)).obj (op (zeroIndex 3))) :=
    (P.monoidal.2 (1 : ℕ)).2.1 (zeroIndex 3)
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq (K := (A.obj (1 : ℕ)).obj (op (zeroIndex 3))) h
  have hv : ∀ i : Fin 2, ∃ t : ((fusGamma P).obj (1 : ℕ)).Obj,
      ((A.obj (1 : ℕ)).obj (op (zeroIndex 3))).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op E.edge =
        t.1 := fun i => by
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · refine ⟨y, Eq.trans ?_ E.src_eq⟩
      exact congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ =>
        ((A.obj (1 : ℕ)).obj (op (zeroIndex 3))).map f.op E.edge)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by fin_cases j; rfl)))
    · refine ⟨y', Eq.trans ?_ E.tgt_eq⟩
      exact congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ =>
        ((A.obj (1 : ℕ)).obj (op (zeroIndex 3))).map f.op E.edge)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by fin_cases j; rfl)))
  refine SSet.π₀.sound (SSet.Edge.mk ⟨E.edge, fun g v => ?_⟩ (Subtype.ext E.src_eq)
    (Subtype.ext E.tgt_eq))
  obtain ⟨t, ht⟩ := hv ((v.unop).toOrderHom (0 : Fin 1))
  rw [show v = (SimplexCategory.const ⦋0⦌ ⦋1⦌ ((v.unop).toOrderHom (0 : Fin 1))).op from
    Quiver.Hom.unop_inj (SimplexCategory.eq_const_of_zero v.unop), ht]
  have := t.2 g (𝟙 _)
  simpa only [CategoryTheory.Functor.map_id, types_id_apply] using this

end HigherFusion
