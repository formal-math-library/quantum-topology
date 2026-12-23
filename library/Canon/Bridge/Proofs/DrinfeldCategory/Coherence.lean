import Canon.Bridge.Proofs.DrinfeldCategory.Operators

/-!
# The constraints of the Drinfeld category through the functor to weight representations

The functor from formal representations to weight representations takes the tensor products of
morphisms, the unit constraints, the associativity constraint of the Knizhnik–Zamolodchikov
associator and the braiding of the Casimir tensor to those of the Drinfeld category of weight
representations, through the identification of tensor products.

## Main results

* `Bridge.FormalRep.IsGroupMatch.map_associator`
* `Bridge.FormalRep.IsGroupMatch.map_braiding`
-/

noncomputable section

open CategoryTheory LinearAlgebraicGroup TopologicallyFreeLieModule

open scoped TensorProduct Matrix.Norms.L2Operator
open TensorProduct.AlgebraTensorModule (distribBaseChange)

namespace Bridge.FormalRep

open Canon.WeightRepresentation (IsSeriesAssociator IsExpBraiding IsCasimirTensorAction tensorHom
  leftUnitor rightUnitor)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Canon.WeightRepresentation.endAlgebra

/-- A conjugated map at the image of a vector. -/
theorem apply_eq_conj_apply {S M N : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M]
    [AddCommMonoid N] [Module S N] (e : M ≃ₗ[S] N) (f : Module.End S M) (y : M) :
    e (f y) = e.conj f (e y) := by
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

section Linear

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The two ways of identifying the extension of a triple tensor product agree. -/
theorem rTensor_distrib_distrib (y : PowerSeries ℂ ⊗[ℂ] ((U ⊗[ℂ] V) ⊗[ℂ] W)) :
    (distribBaseChange ℂ (PowerSeries ℂ) U V).toLinearMap.rTensor (PowerSeries ℂ ⊗[ℂ] W)
        (distribBaseChange ℂ (PowerSeries ℂ) (U ⊗[ℂ] V) W y) =
      tripleDistrib U V W
        ((TensorProduct.assoc ℂ U V W).toLinearMap.baseChange (PowerSeries ℂ) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul r m =>
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    simp only [map_smul]
    congr 1
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
    | tmul uv w =>
      induction uv using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hp, hq]
      | tmul u v => simp [tripleDistrib_tmul]

/-- An operator on a triple tensor product, seen through the identifications. -/
theorem conj_tripleDistrib_coherence
    (Q : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (U ⊗[ℂ] (V ⊗[ℂ] W))))
    (y : PowerSeries ℂ ⊗[ℂ] ((U ⊗[ℂ] V) ⊗[ℂ] W)) :
    (distribBaseChange ℂ (PowerSeries ℂ) U (V ⊗[ℂ] W)).symm
        ((distribBaseChange ℂ (PowerSeries ℂ) V W).symm.toLinearMap.lTensor (PowerSeries ℂ ⊗[ℂ] U)
          ((TensorProduct.assoc (PowerSeries ℂ) _ _ _).toLinearMap ((tripleDistrib U V W).conj Q
            ((distribBaseChange ℂ (PowerSeries ℂ) U V).toLinearMap.rTensor (PowerSeries ℂ ⊗[ℂ] W)
              (distribBaseChange ℂ (PowerSeries ℂ) (U ⊗[ℂ] V) W y))))) =
      Q ((TensorProduct.assoc ℂ U V W).toLinearMap.baseChange (PowerSeries ℂ) y) := by
  rw [rTensor_distrib_distrib, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (tripleDistrib U V W).symm_apply_apply _

/-- An operator on a triple tensor product and the reassociation, seen through the identifications
as a map. -/
theorem comp_assoc_coherence
    (Q : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (U ⊗[ℂ] (V ⊗[ℂ] W)))) :
    Q ∘ₗ (TensorProduct.assoc ℂ U V W).toLinearMap.baseChange (PowerSeries ℂ) =
      (((distribBaseChange ℂ (PowerSeries ℂ) U (V ⊗[ℂ] W)).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id
            (distribBaseChange ℂ (PowerSeries ℂ) V W).symm.toLinearMap) ∘ₗ
        ((TensorProduct.assoc (PowerSeries ℂ) _ _ _).toLinearMap ∘ₗ
          (tripleDistrib U V W).conj Q)) ∘ₗ
        (TensorProduct.map (distribBaseChange ℂ (PowerSeries ℂ) U V).toLinearMap LinearMap.id ∘ₗ
          (distribBaseChange ℂ (PowerSeries ℂ) (U ⊗[ℂ] V) W).toLinearMap) :=
  LinearMap.ext fun y => (conj_tripleDistrib_coherence Q y).symm

/-- The exchange of factors, seen through the identifications. -/
theorem comm_distrib (y : PowerSeries ℂ ⊗[ℂ] (V ⊗[ℂ] W)) :
    (distribBaseChange ℂ (PowerSeries ℂ) W V).symm
        ((TensorProduct.comm (PowerSeries ℂ) _ _).toLinearMap
          (distribBaseChange ℂ (PowerSeries ℂ) V W y)) =
      (TensorProduct.comm ℂ V W).toLinearMap.baseChange (PowerSeries ℂ) y :=
  LinearMap.congr_fun (f := (distribBaseChange ℂ (PowerSeries ℂ) W V).symm.toLinearMap ∘ₗ
      (TensorProduct.comm (PowerSeries ℂ) _ _).toLinearMap ∘ₗ
        (distribBaseChange ℂ (PowerSeries ℂ) V W).toLinearMap)
    (g := (TensorProduct.comm ℂ V W).toLinearMap.baseChange (PowerSeries ℂ))
    (Canon.WeightRepresentation.baseChange_ext₂ fun v w => by simp) y

/-- The linear map of a series of endomorphisms after a constant series. -/
theorem seriesHom_ofSeries_comp_const [Module.Finite ℂ V] [Module.Finite ℂ W]
    (a : PowerSeries (Module.End ℂ W)) (f : V →ₗ[ℂ] W) :
    seriesHom (FormalHom.comp (FormalHom.ofSeries a) (FormalHom.const f)) =
      Canon.seriesEnd ℂ W a ∘ₗ f.baseChange (PowerSeries ℂ) := by
  rw [seriesHom_comp, seriesHom_ofSeries, seriesHom_const]

/-- The linear map of a constant series after a series of endomorphisms. -/
theorem seriesHom_const_comp_ofSeries [Module.Finite ℂ V] [Module.Finite ℂ W]
    (f : V →ₗ[ℂ] W) (a : PowerSeries (Module.End ℂ V)) :
    seriesHom (FormalHom.comp (FormalHom.const f) (FormalHom.ofSeries a)) =
      f.baseChange (PowerSeries ℂ) ∘ₗ Canon.seriesEnd ℂ V a := by
  rw [seriesHom_comp, seriesHom_ofSeries, seriesHom_const]

end Linear

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- The linear map of the associativity constraint of an invariant tensor. -/
theorem seriesHom_assocSeries {t : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    (ht : ∀ x : lieAlgebra G, ⁅x, t⁆ = 0)
    (X X' X'' : TopologicallyFreeLieModule ℂ (lieAlgebra G)) [Module.Finite ℂ X.V]
    [Module.Finite ℂ X'.V] [Module.Finite ℂ X''.V] :
    seriesHom (assocSeries (LieAlgebra.kzAssociator (lieAlgebra G) t) X X' X'') =
      Canon.seriesEnd ℂ _ (actSeries₃ X X' X'' (LieAlgebra.kzAssociator (lieAlgebra G) t)) ∘ₗ
        (TensorProduct.assoc ℂ X.V X'.V X''.V).toLinearMap.baseChange (PowerSeries ℂ) :=
  (congrArg seriesHom (congrArg (fun u => FormalHom.comp (FormalHom.ofSeries
      (actSeries₃ X X' X'' u)) (FormalHom.const (TensorProduct.assoc ℂ X.V X'.V X''.V).toLinearMap))
    (assocUnit_kzAssociator ht))).trans (seriesHom_ofSeries_comp_const _ _)

/-- An adic sum of the KZ series at two extended operators is the action of the associator. -/
theorem adicSum_kzAssociator_eq {X X' X'' : TopologicallyFreeLieModule ℂ (lieAlgebra G)}
    (hX : IsFormalRep G X) (hX' : IsFormalRep G X') (hX'' : IsFormalRep G X'')
    [Module.Finite ℂ X.V] [Module.Finite ℂ X'.V] [Module.Finite ℂ X''.V]
    {E : Type} [AddCommGroup E] [Module (PowerSeries ℂ) E] [Module.Free (PowerSeries ℂ) E]
    (e : PowerSeries ℂ ⊗[ℂ] (X.V ⊗[ℂ] (X'.V ⊗[ℂ] X''.V)) ≃ₗ[PowerSeries ℂ] E)
    {A A' P : Module.End (PowerSeries ℂ) E} {t : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    (hA : A = e.conj (((TensorProduct.assoc ℂ X.V X'.V X''.V).conj
      ((pairOp (classicalAction X) (classicalAction X') t).rTensor X''.V)).baseChange
        (PowerSeries ℂ)))
    (hA' : A' = e.conj (((pairOp (classicalAction X') (classicalAction X'') t).lTensor
      X.V).baseChange (PowerSeries ℂ)))
    (hP : Canon.WeightRepresentation.IsAdicSum
      (Canon.WeightRepresentation.seriesTerm Canon.FiniteType.kzSeries A A') P) :
    e.conj (Canon.seriesEnd ℂ _
      (actSeries₃ X X' X'' (LieAlgebra.kzAssociator (lieAlgebra G) t))) = P := by
  subst hA hA'
  exact (isAdicSum_seriesTerm_kzAssociator hX hX' hX'' e t).unique hP

variable {I : Type} [DecidableEq I] {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y]
  {T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {R : Canon.RootDatum D Y}
  {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ} {φ : Y →+ Module.Dual ℂ (lieSubalgebra G T)}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

namespace IsGroupMatch

variable (h : IsGroupMatch G T κ R B φ Ψ)
  (hw : ∀ X, IsFormalRep G X → IsWeightDiagonal φ (classicalAction X))

include h

/-- The functor takes a morphism tensored on the left to the tensor product. -/
theorem map_lTensorHom (U : (IsFormalRep G).FullSubcategory)
    {V W : (IsFormalRep G).FullSubcategory} (f : V ⟶ W) :
    (h.toWeightFunctor hw).map (ObjectProperty.homMk (lTensorHom U.obj f.hom) : tensorObj U V ⟶
        tensorObj U W) =
      (h.tensorIso hw U V).inv ≫ tensorHom (𝟙 ((h.toWeightFunctor hw).obj U))
          ((h.toWeightFunctor hw).map f) ≫
        (h.tensorIso hw U W).hom :=
  Canon.WeightRepresentation.hom_ext (seriesHom_lTensor f.hom.1)

/-- The functor takes a morphism tensored on the right to the tensor product. -/
theorem map_rTensorHom {V W : (IsFormalRep G).FullSubcategory} (f : V ⟶ W)
    (U : (IsFormalRep G).FullSubcategory) :
    (h.toWeightFunctor hw).map (ObjectProperty.homMk (rTensorHom f.hom U.obj) : tensorObj V U ⟶
        tensorObj W U) =
      (h.tensorIso hw V U).inv ≫ tensorHom ((h.toWeightFunctor hw).map f)
          (𝟙 ((h.toWeightFunctor hw).obj U)) ≫
        (h.tensorIso hw W U).hom :=
  Canon.WeightRepresentation.hom_ext (seriesHom_rTensor f.hom.1)

/-- The functor takes the left unit constraint to that of weight representations. -/
theorem map_leftUnitor
    (V : (IsFormalRep G).FullSubcategory) :
    (h.toWeightFunctor hw).map (ObjectProperty.homMk (TopologicallyFreeLieModule.lid V.obj).hom :
        tensorObj (formalUnit G) V ⟶ V) =
      ((h.tensorIso hw (formalUnit G) V).inv ≫
        tensorHom (h.unitIso hw).inv (𝟙 ((h.toWeightFunctor hw).obj V))) ≫
            (leftUnitor ((h.toWeightFunctor hw).obj V)).hom := by
  refine Canon.WeightRepresentation.hom_ext ((seriesHom_const _).trans ?_)
  exact Canon.WeightRepresentation.baseChange_ext₂
    (M := ℂ) (N := V.obj.V) fun r v => by
      show (TensorProduct.lid ℂ V.obj.V).toLinearMap.baseChange (PowerSeries ℂ)
          ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] (r ⊗ₜ[ℂ] v)) =
        TensorProduct.lid (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V.obj.V)
          (TensorProduct.map
            (TensorProduct.AlgebraTensorModule.rid ℂ (PowerSeries ℂ) (PowerSeries ℂ)).toLinearMap
            LinearMap.id (distribBaseChange ℂ (PowerSeries ℂ) ℂ V.obj.V
              ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] (r ⊗ₜ[ℂ] v))))
      simp [TensorProduct.smul_tmul']

/-- The functor takes the right unit constraint to that of weight representations. -/
theorem map_rightUnitor
    (V : (IsFormalRep G).FullSubcategory) :
    (h.toWeightFunctor hw).map (ObjectProperty.homMk (TopologicallyFreeLieModule.rid V.obj).hom :
        tensorObj V (formalUnit G) ⟶ V) =
      ((h.tensorIso hw V (formalUnit G)).inv ≫
        tensorHom (𝟙 ((h.toWeightFunctor hw).obj V)) (h.unitIso hw).inv) ≫
            (rightUnitor ((h.toWeightFunctor hw).obj V)).hom := by
  refine Canon.WeightRepresentation.hom_ext ((seriesHom_const _).trans ?_)
  exact Canon.WeightRepresentation.baseChange_ext₂
    (M := V.obj.V) (N := ℂ) fun v r => by
      show (TensorProduct.rid ℂ V.obj.V).toLinearMap.baseChange (PowerSeries ℂ)
          ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] r)) =
        TensorProduct.rid (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V.obj.V)
          (TensorProduct.map LinearMap.id
            (TensorProduct.AlgebraTensorModule.rid ℂ (PowerSeries ℂ) (PowerSeries ℂ)).toLinearMap
            (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V ℂ
              ((1 : PowerSeries ℂ) ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] r))))
      simp [TensorProduct.smul_tmul']

/-- The action of a Casimir tensor is determined. -/
theorem casimirTensorAction_eq {s : ℂ} (hs0 : s ≠ 0) {V W : (IsFormalRep G).FullSubcategory}
    {Ω : Module.End (PowerSeries ℂ)
        (((h.toWeightFunctor hw).obj V).space ⊗[PowerSeries ℂ]
            ((h.toWeightFunctor hw).obj W).space)}
    (hΩ : IsCasimirTensorAction (s • B) ((h.toWeightFunctor hw).obj V)
        ((h.toWeightFunctor hw).obj W) Ω) :
    Ω = (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).conj
      ((pairOp (classicalAction V.obj) (classicalAction W.obj)
        (s • LieAlgebra.casimirTensor κ)).baseChange (PowerSeries ℂ)) := by
  classical
  have := h.reductive.free
  have := h.reductive.finite
  have := h.reductive.finiteType.1
  let _ := Fintype.ofFinite I
  obtain ⟨t, hu, -⟩ := h.exists_casimir_split (Module.finBasis ℤ Y) h.reductive.finiteType hs0
  exact (hu _ _ _ hΩ).trans (hu _ _ _
    (h.isCasimirTensorAction_pairOp (hw _ V.property) (hw _ W.property) hs0)).symm

/-- The sum of the KZ series at two Casimir actions is the action of the associator. -/
theorem adicSum_seriesTerm_eq {s : ℂ} (hs0 : s ≠ 0) {U V W : (IsFormalRep G).FullSubcategory}
    {Ω : Module.End (PowerSeries ℂ)
        (((h.toWeightFunctor hw).obj U).space ⊗[PowerSeries ℂ]
            ((h.toWeightFunctor hw).obj V).space)}
    {Ω' : Module.End (PowerSeries ℂ)
        (((h.toWeightFunctor hw).obj V).space ⊗[PowerSeries ℂ]
            ((h.toWeightFunctor hw).obj W).space)}
    {P : Module.End (PowerSeries ℂ)
      ((((h.toWeightFunctor hw).obj U).space ⊗[PowerSeries ℂ] ((h.toWeightFunctor hw).obj V).space)
          ⊗[PowerSeries ℂ] ((h.toWeightFunctor hw).obj W).space)}
    (hΩ : IsCasimirTensorAction (s • B) ((h.toWeightFunctor hw).obj U)
        ((h.toWeightFunctor hw).obj V) Ω)
    (hΩ' : IsCasimirTensorAction (s • B) ((h.toWeightFunctor hw).obj V)
        ((h.toWeightFunctor hw).obj W) Ω')
    (hP : Canon.WeightRepresentation.IsAdicSum (Canon.WeightRepresentation.seriesTerm
      Canon.FiniteType.kzSeries (Ω.rTensor ((h.toWeightFunctor hw).obj W).space)
      ((TensorProduct.assoc (PowerSeries ℂ) ((h.toWeightFunctor hw).obj U).space
          ((h.toWeightFunctor hw).obj V).space
        ((h.toWeightFunctor hw).obj W).space).symm.conj
            (Ω'.lTensor ((h.toWeightFunctor hw).obj U).space))) P) :
    (tripleDistrib U.obj.V V.obj.V W.obj.V).conj (Canon.seriesEnd ℂ _
      (actSeries₃ U.obj V.obj W.obj (LieAlgebra.kzAssociator (lieAlgebra G)
        (s • LieAlgebra.casimirTensor κ)))) = P := by
  exact @adicSum_kzAssociator_eq _ _ _ _ U.obj V.obj W.obj U.property V.property W.property _ _ _
    _ _ _ (Canon.WeightRepresentation.tensor
        (Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj U)
      ((h.toWeightFunctor hw).obj V)) ((h.toWeightFunctor hw).obj W)).free
          (tripleDistrib U.obj.V V.obj.V W.obj.V) _ _ _ _
    ((congrArg (fun f : Module.End (PowerSeries ℂ)
        (((h.toWeightFunctor hw).obj U).space ⊗[PowerSeries ℂ]
            ((h.toWeightFunctor hw).obj V).space) => f.rTensor ((h.toWeightFunctor hw).obj W).space)
      (h.casimirTensorAction_eq hw hs0 hΩ)).trans (conj_tripleDistrib_rTensor _))
    ((congrArg (fun f : Module.End (PowerSeries ℂ)
        (((h.toWeightFunctor hw).obj V).space ⊗[PowerSeries ℂ]
            ((h.toWeightFunctor hw).obj W).space) =>
        (TensorProduct.assoc (PowerSeries ℂ) ((h.toWeightFunctor hw).obj U).space
            ((h.toWeightFunctor hw).obj V).space
          ((h.toWeightFunctor hw).obj W).space).symm.conj
              (f.lTensor ((h.toWeightFunctor hw).obj U).space))
      (h.casimirTensorAction_eq hw hs0 hΩ')).trans (conj_tripleDistrib_lTensor _)) hP

/-- **The associativity constraint.** The functor takes the constraint of the
Knizhnik–Zamolodchikov associator to any constraint of the KZ series. -/
theorem map_associator {s : ℂ} (hs0 : s ≠ 0)
    (ht : ∀ x : lieAlgebra G, ⁅x, s • LieAlgebra.casimirTensor κ⁆ = 0)
    (U V W : (IsFormalRep G).FullSubcategory)
    (α : Canon.WeightRepresentation.tensor
        (Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj U)
        ((h.toWeightFunctor hw).obj V)) ((h.toWeightFunctor hw).obj W) ⟶
      Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj U)
        (Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj V)
            ((h.toWeightFunctor hw).obj W)))
    (hα : IsSeriesAssociator (s • B) Canon.FiniteType.kzSeries ((h.toWeightFunctor hw).obj U)
        ((h.toWeightFunctor hw).obj V)
      ((h.toWeightFunctor hw).obj W) α) :
    (h.toWeightFunctor hw).map (ObjectProperty.homMk (TopologicallyFreeLieModule.associator
        (LieAlgebra.kzAssociator (lieAlgebra G) (s • LieAlgebra.casimirTensor κ))
        U.obj V.obj W.obj).hom :
          tensorObj (tensorObj U V) W ⟶ tensorObj U (tensorObj V W)) =
      ((h.tensorIso hw (tensorObj U V) W).inv ≫
          tensorHom (h.tensorIso hw U V).inv (𝟙 ((h.toWeightFunctor hw).obj W))) ≫ α ≫
        tensorHom (𝟙 ((h.toWeightFunctor hw).obj U)) (h.tensorIso hw V W).hom ≫
          (h.tensorIso hw U (tensorObj V W)).hom := by
  obtain ⟨Ω, Ω', P, hΩ, hΩ', hP, hαP⟩ := hα
  set t := s • LieAlgebra.casimirTensor κ with htdef
  have key := h.adicSum_seriesTerm_eq hw hs0 hΩ hΩ' hP
  rw [← htdef] at key
  subst key
  refine Canon.WeightRepresentation.hom_ext (((seriesHom_assocSeries ht U.obj V.obj W.obj).trans
    (comp_assoc_coherence (U := U.obj.V) (V := V.obj.V) (W := W.obj.V) _)).trans ?_)
  exact congrArg
    (fun F : (((h.toWeightFunctor hw).obj U).space ⊗[PowerSeries ℂ]
        ((h.toWeightFunctor hw).obj V).space) ⊗[PowerSeries ℂ]
          ((h.toWeightFunctor hw).obj W).space →ₗ[PowerSeries ℂ]
        ((h.toWeightFunctor hw).obj U).space ⊗[PowerSeries ℂ]
            (((h.toWeightFunctor hw).obj V).space ⊗[PowerSeries ℂ]
                ((h.toWeightFunctor hw).obj W).space) =>
      (((h.tensorIso hw U (tensorObj V W)).hom.toLinearMap ∘ₗ
          (tensorHom (𝟙 ((h.toWeightFunctor hw).obj U)) (h.tensorIso hw V W).hom).toLinearMap) ∘ₗ
              F) ∘ₗ
        ((tensorHom (h.tensorIso hw U V).inv (𝟙 ((h.toWeightFunctor hw).obj W))).toLinearMap ∘ₗ
          (h.tensorIso hw (tensorObj U V) W).inv.toLinearMap)) hαP.symm

/-- **The braiding.** The functor takes the braiding of a multiple of the Casimir tensor to any
exponential braiding. -/
theorem map_braiding {s : ℂ} (hs0 : s ≠ 0)
    (ht : ∀ x : lieAlgebra G, ⁅x, s • LieAlgebra.casimirTensor κ⁆ = 0)
    (V W : (IsFormalRep G).FullSubcategory)
    (c : Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj V)
        ((h.toWeightFunctor hw).obj W) ⟶
      Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj W)
          ((h.toWeightFunctor hw).obj V))
    (hc : IsExpBraiding (s • B) ((h.toWeightFunctor hw).obj V) ((h.toWeightFunctor hw).obj W) c) :
    (h.toWeightFunctor hw).map (TopologicallyFreeLieModule.IsDrinfeldCategory.braidingHom
      (isFormalRep_tensorObj G) (s • LieAlgebra.casimirTensor κ) V
        W) =
      (h.tensorIso hw V W).inv ≫ c ≫ (h.tensorIso hw W V).hom := by
  obtain ⟨Ω, P, hΩ, hP, hcP⟩ := hc
  set t := s • LieAlgebra.casimirTensor κ with htdef
  have : Module.Finite ℂ (TopologicallyFreeLieModule.tensorObj V.obj W.obj).V :=
    (tensorObj V W).property.1
  have : Module.Finite ℂ (TopologicallyFreeLieModule.tensorObj W.obj V.obj).V :=
    (tensorObj W V).property.1
  have key : (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).conj (Canon.seriesEnd ℂ _
      (actSeries₂ V.obj W.obj (UniversalEnvelopingAlgebra.expHalf ℂ (lieAlgebra G) t))) = P := by
    refine @Canon.WeightRepresentation.IsAdicSum.unique ℂ _ _ _ _
      (Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj V)
          ((h.toWeightFunctor hw).obj W)).free _ _ _ ?_ hP
    rw [h.casimirTensorAction_eq hw hs0 hΩ, ← htdef]
    exact isAdicSum_expTerm_braid V.property W.property
      (E := ((h.toWeightFunctor hw).obj V).space ⊗[PowerSeries ℂ]
          ((h.toWeightFunctor hw).obj W).space)
      (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V) t
  subst key
  refine Canon.WeightRepresentation.hom_ext (LinearMap.ext fun y => ?_)
  refine (LinearMap.congr_fun (f := seriesHom (braidHom ℂ (lieAlgebra G) t V.obj W.obj).1)
    (show _ = _ by
      change seriesHom (M := V.obj.V ⊗[ℂ] W.obj.V) (N := W.obj.V ⊗[ℂ] V.obj.V)
        (FormalHom.comp (FormalHom.const (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap)
          (FormalHom.ofSeries (actSeries₂ V.obj W.obj
            (UniversalEnvelopingAlgebra.expHalf ℂ (lieAlgebra G) (braidTensor t))))) = _
      rw [show braidTensor t = t from if_pos ht]
      exact seriesHom_const_comp_ofSeries
        (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap (actSeries₂ V.obj W.obj
          (UniversalEnvelopingAlgebra.expHalf ℂ (lieAlgebra G) t))) y).trans ?_
  refine (comm_distrib _).symm.trans ?_
  simp only [Canon.WeightRepresentation.comp_toLinearMap, hcP]
  refine congrArg _ (congrArg _ ?_)
  exact apply_eq_conj_apply (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V) _ y

end IsGroupMatch

end Bridge.FormalRep

end
