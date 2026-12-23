import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismLow.Structured.Proofs.Semiadditive.Product

/-!
# Coherent transformations out of finite products

A symmetric monoidal n-fold Segal space with Kan levels is special for all finite wedges, and so
is its cobar construction.  So coherent transformations into it out of a finite levelwise
product of pointed diagrams are the families of coherent transformations out of the factors.

## Main results

* `CobordismLow.Semiadditive.isSpecial_uncurry`, `isSpecial_cobar`: the speciality.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CartesianMonoidalCategory (toUnit)

namespace CobordismLow.Semiadditive

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [SmallCategory K]

/-- A projection of a wedge followed by a Segal morphism of the member is the Segal morphism
of the corresponding element of the wedge. -/
theorem wedgeProj_segalMorphism (S : ι → SegalGamma) (i : ι) (β : Fin (rank (S i))) :
    (wedgeProj i).app S ≫ SegalGamma.segalMorphism (rank (S i)) β =
      SegalGamma.segalMorphism (rank (wedgeObj S)) ((summand S).symm ⟨i, β⟩) := by
  refine (valuesEquiv _ _).injective (funext fun δ ↦ ?_)
  obtain ⟨⟨j, γ⟩, rfl⟩ := (summand S).symm.surjective δ
  show (SegalGamma.segalMorphism (rank (S i)) β).hom.toFun
      (((wedgeProj i).app S).hom.toFun ((summand S).symm ⟨j, γ⟩).succ) =
    (SegalGamma.segalMorphism (rank (wedgeObj S)) ((summand S).symm ⟨i, β⟩)).hom.toFun
      ((summand S).symm ⟨j, γ⟩).succ
  rw [wedgeProj_apply]
  show (if _ then (1 : Fin 2) else 0) = if _ then (1 : Fin 2) else 0
  by_cases h : j = i
  · subst h
    refine if_congr ?_ rfl rfl
    rw [show toMember j S j = 𝟙 (S j) from dif_pos rfl]
    change γ.succ.val = β.succ.val ↔ _
    simp only [Fin.val_inj, Fin.succ_inj]
    exact ⟨fun e ↦ by rw [e], fun e ↦ eq_of_heq (Sigma.mk.inj ((summand S).symm.injective e)).2⟩
  · rw [show toMember i S j = zeroMap _ _ from dif_neg h]
    rw [if_neg, if_neg]
    · intro e
      exact h (congrArg Sigma.fst ((summand S).symm.injective (Fin.succ_inj.1 (Fin.ext e))))
    · exact (Nat.succ_ne_zero β.val).symm

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- A symmetric monoidal Segal space is special for every finite wedge. -/
theorem isSpecial_uncurry (hC : ∀ (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ), IsWeakEquivalence
      (Pi.lift fun β : Fin m ↦ (C.map (SegalGamma.segalMorphism m β)).app k)) :
    IsSpecial ι (Functor.uncurry.obj C) := fun X ↦ by
  obtain ⟨S, k⟩ := X
  let A : SegalGamma → SSet.{0} := fun U ↦ (C.obj U).obj k
  let seg : ∀ U : SegalGamma, A U ⟶ ∏ᶜ fun _ : Fin (rank U) ↦ A (1 : ℕ) := fun U ↦
    Pi.lift fun β : Fin (rank U) ↦ (C.map (SegalGamma.segalMorphism (rank U) β)).app k
  have hseg : ∀ U, Canon.IsWeakEquivalence (seg U) := fun U ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hC (rank U) k)
  let w : A (wedgeObj S) ⟶ ∏ᶜ fun i ↦ A (S i) :=
    Pi.lift fun i ↦ (C.map ((wedgeProj i).app S)).app k
  suffices hw : Canon.IsWeakEquivalence w by
    refine (congrArg Canon.IsWeakEquivalence (?_ : (Pi.lift fun i ↦
      (Functor.uncurry.obj C).map ((wedgeProjAt i _).app (S, k))) = w)).mpr hw
    refine Pi.hom_ext _ _ fun i ↦ (Pi.lift_π _ i).trans (Eq.trans ?_ (Pi.lift_π _ i).symm)
    show (C.map ((wedgeProj i).app S)).app k ≫ (C.obj (S i)).map (𝟙 k) = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  let flat : (∏ᶜ fun i ↦ ∏ᶜ fun _ : Fin (rank (S i)) ↦ A (1 : ℕ)) ⟶
      ∏ᶜ fun _ : Fin (rank (wedgeObj S)) ↦ A (1 : ℕ) :=
    Pi.lift fun δ ↦ Pi.π _ (summand S δ).1 ≫ Pi.π _ (summand S δ).2
  have : IsIso flat := by
    refine ⟨Pi.lift fun i ↦ Pi.lift fun β ↦ Pi.π _ ((summand S).symm ⟨i, β⟩),
      Pi.hom_ext _ _ fun i ↦ Pi.hom_ext _ _ fun β ↦ ?_, Pi.hom_ext _ _ fun δ ↦ ?_⟩
    · simp only [flat, Category.assoc, Category.id_comp, Pi.lift_π]
      exact congrArg (fun t : Σ i, Fin (rank (S i)) ↦
        (Pi.π (fun i ↦ ∏ᶜ fun _ : Fin (rank (S i)) ↦ A (1 : ℕ)) t.1 ≫ Pi.π _ t.2))
        (Equiv.apply_symm_apply (summand S) ⟨i, β⟩)
    · simp only [flat, Category.assoc, Category.id_comp, Pi.lift_π, Pi.lift_π_assoc]
      exact congrArg (Pi.π _) (Equiv.symm_apply_apply (summand S) δ)
  refine (Canon.IsWeakEquivalence.comp_iff_left
    ((Canon.isWeakEquivalence_piMap (fun i ↦ seg (S i)) fun i ↦ hseg _).comp
      (Canon.IsWeakEquivalence.of_isIso flat))).1 ?_
  refine (congrArg Canon.IsWeakEquivalence ?_).mpr (hseg (wedgeObj S))
  refine Pi.hom_ext _ _ fun δ ↦ ?_
  simp only [flat, w, seg, Category.assoc, Pi.lift_π, Limits.Pi.map_π_assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Pi.lift_π (fun i ↦ (C.map ((wedgeProj i).app S)).app k) _)).trans ?_)
  refine (congrArg (NatTrans.app · k) (C.map_comp _ _)).symm.trans ?_
  rw [wedgeProj_segalMorphism, Sigma.eta, Equiv.symm_apply_apply]
  rfl

/-- The cobar construction of a special diagram is special. -/
theorem isSpecial_cobar {F : SegalGamma × K ⥤ SSet.{0}} (h : IsSpecial ι F) :
    IsSpecial ι (Canon.InjectiveReplacement.obj F) := fun X ↦ by
  have hu := fun U ↦ Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit F U
  refine (Canon.IsWeakEquivalence.comp_iff_right (hu ((wedgeAt ι K).obj X))).1 ?_
  refine (congrArg Canon.IsWeakEquivalence ?_).mpr ((h X).comp
    (Canon.isWeakEquivalence_piMap
      (fun i ↦ (Canon.InjectiveReplacement.unit F).app ((member i K).obj X)) fun i ↦ hu _))
  refine Pi.hom_ext _ _ fun i ↦ ?_
  rw [Category.assoc, Pi.lift_π, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc,
    NatTrans.naturality]

end CobordismLow.Semiadditive
