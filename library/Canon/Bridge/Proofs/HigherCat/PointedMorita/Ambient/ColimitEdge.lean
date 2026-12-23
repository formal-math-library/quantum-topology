import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitTriangle
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleDiagram

/-!
# The edge between the cone points of equivalent diagrams

A homotopy between colimit cylinders which is invertible on the diagrams moves the cone point along
an equivalence.

## Main results

* `SSet.IsColimitCylinder.isEquivalenceEdge_of_start`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {K X : SSet.{u}} [Quasicategory X] {k k' : K ⊗ Δ[1] ⟶ X} {z z' : X _⦋0⦌}

/-- A homotopy of colimit cylinders which is invertible at the start moves the cone point along an
equivalence. -/
theorem IsColimitCylinder.isEquivalenceEdge_of_start (hk : IsColimitCylinder k z)
    (hk' : IsColimitCylinder k' z') (L : Homotopy k k')
    (hL : ∀ x, IsEquivalenceEdge_o (Edge.mk' (leg (ι₀ ▷ Δ[1] ≫ L.h) x)))
    (e : Edge z z') (he : ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ yonedaEquiv.symm e.edge) :
    IsEquivalenceEdge_o e := by
  -- the square at a point of the base, read along the diagonal and along the interval maximum
  let T : K ⊗ Δ[2] ⟶ X := K ◁ lift (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
    (stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫ (α_ _ _ _).inv ≫ L.h
  let S : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ Canon.intervalMax)
  have app_eq : ∀ {m} (a b : ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj m), a.1.1 = b.1.1 →
      (∀ i, stdSimplex.asOrderHom a.1.2 i = stdSimplex.asOrderHom b.1.2 i) →
      (∀ i, stdSimplex.asOrderHom a.2 i = stdSimplex.asOrderHom b.2 i) →
      L.h.app m a = L.h.app m b := fun a b h h' h'' ↦
    congrArg _ (Prod.ext (Prod.ext h (stdSimplex.ext _ _ h')) (stdSimplex.ext _ _ h''))
  have h₂ : K ◁ stdSimplex.δ 2 ≫ T = k := by
    rw [← L.h₀]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ app_eq _ _ ?_
      (fun a ↦ ?_) (fun a ↦ ?_)
    · rfl
    · show (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((SimplexCategory.δ (2 : Fin 3)).toOrderHom
        ((stdSimplex.objEquiv q.2).toOrderHom a)) = (stdSimplex.objEquiv q.2).toOrderHom a
      generalize (stdSimplex.objEquiv q.2).toOrderHom a = b
      fin_cases b <;> rfl
    · show (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((SimplexCategory.δ (2 : Fin 3)).toOrderHom
        ((stdSimplex.objEquiv q.2).toOrderHom a)) = 0
      generalize (stdSimplex.objEquiv q.2).toOrderHom a = b
      fin_cases b <;> rfl
  have h₀ : K ◁ stdSimplex.δ 0 ≫ T = snd _ _ ≫ yonedaEquiv.symm e.edge := by
    rw [← he]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ app_eq _ _ ?_
      (fun a ↦ ?_) (fun a ↦ ?_)
    · rfl
    · show (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((SimplexCategory.δ (0 : Fin 3)).toOrderHom
        ((stdSimplex.objEquiv q.2).toOrderHom a)) = 1
      generalize (stdSimplex.objEquiv q.2).toOrderHom a = b
      fin_cases b <;> rfl
    · show (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((SimplexCategory.δ (0 : Fin 3)).toOrderHom
        ((stdSimplex.objEquiv q.2).toOrderHom a)) = (stdSimplex.objEquiv q.2).toOrderHom a
      generalize (stdSimplex.objEquiv q.2).toOrderHom a = b
      fin_cases b <;> rfl
  let L' : Homotopy (K ◁ stdSimplex.δ 1 ≫ T) k' := Homotopy.ofCylinder (S ≫ L.h)
    (show ι₀ ≫ S ≫ L.h = K ◁ stdSimplex.δ 1 ≫ T by
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ app_eq _ _ ?_
        (fun a ↦ ?_) (fun a ↦ ?_)
      · rfl
      · show (stdSimplex.objEquiv q.2).toOrderHom a = (SimplexCategory.σ (1 : Fin 2)).toOrderHom
          ((SimplexCategory.δ (1 : Fin 3)).toOrderHom ((stdSimplex.objEquiv q.2).toOrderHom a))
        generalize (stdSimplex.objEquiv q.2).toOrderHom a = b
        fin_cases b <;> rfl
      · show max ((stdSimplex.objEquiv q.2).toOrderHom a) 0 =
          (SimplexCategory.σ (0 : Fin 2)).toOrderHom
          ((SimplexCategory.δ (1 : Fin 3)).toOrderHom ((stdSimplex.objEquiv q.2).toOrderHom a))
        generalize (stdSimplex.objEquiv q.2).toOrderHom a = b
        fin_cases b <;> rfl)
    (by
      refine Eq.trans ?_ L.h₁
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ app_eq _ _ ?_
        (fun a ↦ ?_) (fun a ↦ ?_)
      · rfl
      · rfl
      · exact max_eq_right (Fin.le_last _))
  have hend : ι₁ ▷ Δ[1] ≫ L'.h = snd _ _ ≫ yonedaEquiv.symm (Edge.id z').edge := by
    have k₁ : ι₁ ≫ k' = const z' := by
      refine (congrArg (ι₁ ≫ ·) L.h₁.symm).trans ?_
      rw [← ι₁_comp_assoc, he]
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      refine Eq.trans ?_ (congrArg (X.map _) e.tgt_eq)
      refine Eq.trans ?_ (X.map_comp_apply _ _ e.edge)
      rfl
    have k₁' : ι₁ ≫ ι₁ ≫ L.h = const z' := (congrArg (ι₁ ≫ ·) L.h₁).trans k₁
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ ↦ ?_
    refine Eq.trans (congrArg (L.h.app m) (Prod.ext (y := ((ι₁ : K ⊗ Δ[1] ⟶ _).app m
      ((ι₁ : K ⟶ _).app m x))) rfl (stdSimplex.objEquiv.injective ?_))) ?_
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
      exact max_eq_left (Fin.le_last _)
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app k₁' m) x).trans ?_
      rw [Edge.id_edge]
      refine Eq.trans ?_ (X.map_comp_apply (SimplexCategory.σ (0 : Fin 1)).op
        (stdSimplex.objEquiv t).op z')
      exact congrArg (fun g ↦ X.map (Quiver.Hom.op g) z') (Subsingleton.elim _ _)
  have hL' : L'.IsInvertible := by
    rintro ⟨x, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (hL x)
      refine congrArg (L.h.app (op ⦋1⦌)) (Prod.ext ?_ (stdSimplex.objEquiv.injective ?_))
      · exact Prod.ext rfl (stdSimplex.objEquiv.injective (by ext j; fin_cases j <;> rfl))
      · ext j; fin_cases j <;> rfl
    · refine isEquivalenceEdge_of_edge_eq ?_ ⟨Edge.InvStruct.invStructId z'⟩
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hend.symm (op ⦋1⦌))
        ((K.σ 0 x, stdSimplex.objMk₁ 1) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌))
      show _ = (yonedaEquiv.symm (Edge.id z').edge).app _ (stdSimplex.objMk₁ 1)
      rw [show (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) =
          stdSimplex.objEquiv.symm (𝟙 _) from stdSimplex.ext _ _ fun i ↦ by
            fin_cases i <;> rfl,
        yonedaEquiv_symm_app_objEquiv_symm]
      exact (X.map_id_apply _ _).symm
  refine IsColimitCylinder.isEquivalenceEdge_of_triangle T e (h₂.symm ▸ hk) ?_ h₀
  exact (IsColimitCylinder.iff_of_homotopy L' hL' (Edge.id z')
    ⟨Edge.InvStruct.invStructId _⟩ hend).2 hk'

end SSet
