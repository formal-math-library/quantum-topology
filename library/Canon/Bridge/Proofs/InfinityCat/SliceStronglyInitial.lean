/-
Strongly initial vertices of slices.
-/
import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FullSubcomplexFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexFibration

/-!
# Strongly initial vertices of slices

A vertex of the slice over a vertex whose source is strongly initial is strongly initial in the
slice: a boundary in the slice is all faces but the last of a boundary one dimension up, and both
the last face and the simplex are filled by strong initiality of the source.  Strong initiality
passes to the full parts through the vertex.

See more: Lurie, *Higher topos theory*, Proposition 1.2.13.8.

## Main results

* `InfinityCat.IsStronglyInitial.overVertex_of_forget`
* `InfinityCat.IsStronglyInitial.fullSubcomplex_of_prop`
-/

universe u

open CategoryTheory Simplicial Opposite SSet
open SSet.overVertex (forget initialFace extendLast)

namespace InfinityCat

variable {X : SSet.{u}}

/-- Strong initiality passes to a full part through the vertex. -/
theorem IsStronglyInitial.fullSubcomplex_of_prop {v : X _⦋0⦌} (hv : IsStronglyInitial v)
    {P : X _⦋0⦌ → Prop} (hP : P v) :
    IsStronglyInitial (X := (X.fullSubcomplex_o P : SSet.{u}))
      ⟨v, mem_fullSubcomplex_of_prop hP⟩ := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hv n (σ ≫ (X.fullSubcomplex_o P).ι) (congrArg Subtype.val hσ)
  refine ⟨Subcomplex.lift τ ?_, (cancel_mono (X.fullSubcomplex_o P).ι).1 ?_⟩
  · rintro ⟨a⟩ _ ⟨s, rfl⟩ i
    change P (X.map _ (τ.app _ s))
    rw [← NatTrans.naturality_apply]
    let w : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
      ⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ a i).op s,
        (boundary_obj_eq_univ 0 (n + 1)).symm ▸ Set.mem_univ _⟩
    have h : τ.app _ w.1 = (σ.app _ w).1 :=
      congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ X => φ.app _ w) hτ
    exact h ▸ prop_of_mem_fullSubcomplex (σ.app _ w).2
  · rw [Category.assoc, Subcomplex.lift_ι, hτ]

/-- A vertex of a slice whose source is strongly initial is strongly initial in the slice. -/
theorem IsStronglyInitial.overVertex_of_forget {x : X _⦋0⦌} (e : (SSet.overVertex x) _⦋0⦌)
    (he : IsStronglyInitial ((forget x).app _ e)) : IsStronglyInitial e := by
  intro n σ hσ
  let face := fun j : Fin (n + 2) ↦ yonedaEquiv (boundary.ι j ≫ σ)
  have hvertex : ∀ (j : Fin (n + 2)) (i : Fin (n + 1)), j.succAbove i = 0 →
      (SSet.overVertex x).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op (face j) = e := fun j i h ↦ by
    refine Eq.trans ?_ hσ
    refine (NatTrans.naturality_apply (boundary.ι j ≫ σ) _ _).symm.trans
      (congrArg (σ.app _) (Subtype.ext (stdSimplex.ext _ _ fun k ↦ ?_)))
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h
  obtain ⟨τ₀, hτ₀⟩ := he n (σ ≫ forget x) (congrArg ((forget x).app _) hσ)
  have hlast : ∀ j, X.δ j (yonedaEquiv τ₀) = (forget x).app _ (face j) := fun j ↦ by
    refine (stdSimplex.yonedaEquiv_δ_comp τ₀ j).symm.trans ?_
    rw [← boundary.ι_ι, Category.assoc, hτ₀]
    exact yonedaEquiv_comp _ _
  let F : Fin (n + 3) → (Δ[n + 1] ⟶ X) :=
    Fin.lastCases τ₀ fun j ↦ yonedaEquiv.symm (face j).1
  have hF : ∀ j k (hjk : j < k),
      stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ F j =
        stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ F k := by
    intro j k hjk
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    induction k using Fin.lastCases with
    | last =>
      simp only [F, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.castPred_castSucc,
        Equiv.apply_symm_apply]
      refine Eq.trans ?_ (hlast j).symm
      rw [overVertex.forget_app_eq_δ]
      rfl
    | cast k =>
      simp only [F, Fin.lastCases_castSucc, Fin.castPred_castSucc, Equiv.apply_symm_apply]
      obtain _ | n := n
      · -- both edges end at the vertex
        obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by
          have h : (j : ℕ) < k := hjk
          exact ⟨Fin.ext (show (j : ℕ) = 0 by omega), Fin.ext (show (k : ℕ) = 1 by omega)⟩
        have h := fun i ↦ (congrArg (fun φ ↦ X.map (Quiver.Hom.op φ) (face i).1)
          (show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _) by
            ext i : 3
            fin_cases i
            rfl)).trans (face i).2
        exact (h 0).trans (h 1).symm
      have hk₀ : k ≠ 0 := Fin.ne_zero_of_lt (show j < k from hjk)
      have hjl : j ≠ Fin.last (n + 2) := Fin.ne_last_of_lt (show j < k from hjk)
      have key : (SSet.overVertex x).δ (k.pred hk₀) (face j) =
          (SSet.overVertex x).δ (j.castPred hjl) (face k) := by
        simp only [face, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        refine congrArg (fun a ↦ yonedaEquiv (a ≫ σ)) ((cancel_mono (∂Δ[n + 2]).ι).1 ?_)
        simp only [Category.assoc, boundary.ι_ι]
        obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last hjl
        obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero hk₀
        rw [Fin.pred_succ, Fin.castPred_castSucc]
        exact (stdSimplex.δ_comp_δ (Fin.castSucc_lt_succ_iff.1
          (show j.castSucc < k.succ from hjk))).symm
      have h := congrArg Subtype.val key
      rw [overVertex.δ_val, overVertex.δ_val] at h
      refine Eq.trans ?_ (h.trans ?_) <;> exact congrArg (fun a ↦ X.δ a _) (Fin.ext rfl)
  obtain ⟨φ, hφ⟩ := boundary.exists_desc F hF
  obtain ⟨T, hT⟩ := he (n + 1) φ (by
    let v : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hv : (boundary.ι (1 : Fin (n + 2)).castSucc).app _ v = boundaryVertex (n + 1) 0 :=
      Subtype.ext (stdSimplex.ext _ _ fun k ↦ by
        obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
        show (1 : Fin (n + 2)).castSucc.succAbove 0 = 0
        exact Fin.succAbove_ne_zero_zero (fun h ↦ absurd (congrArg Fin.val h) (by simp)))
    rw [← hv]
    refine (ConcreteCategory.congr_hom (congr_app (hφ _) _) v).trans ?_
    simp only [F, Fin.lastCases_castSucc]
    refine Eq.trans ?_ (congrArg ((forget x).app _) (hvertex 1 0
      (Fin.succAbove_ne_zero_zero (fun h ↦ absurd (congrArg Fin.val h) (by simp)))))
    refine (yonedaEquiv_symm_app_objEquiv_symm (face 1).1
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)).trans ?_
    show _ = X.map (initialFace ⦋0⦌).op
      (X.map (extendLast (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).op (face 1).1)
    rw [← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun θ ↦ X.map (Quiver.Hom.op θ) (face 1).1) ?_
    ext k : 3
    exact (overVertex.extendLast_castSucc (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) k).symm)
  let t := yonedaEquiv T
  have hδ : ∀ j : Fin (n + 2), X.δ j.castSucc t = (face j).1 := fun j ↦ by
    refine (stdSimplex.yonedaEquiv_δ_comp T j.castSucc).symm.trans ?_
    rw [← boundary.ι_ι, Category.assoc, hT, hφ]
    simp only [F, Fin.lastCases_castSucc, Equiv.apply_symm_apply]
  have ht : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last _)).op t = x := by
    have h : SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last _) =
        SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _) ≫
          SimplexCategory.δ (0 : Fin (n + 2)).castSucc := by
      ext k : 3
      exact (Fin.succAbove_ne_last_last
        (Fin.castSucc_lt_last (0 : Fin (n + 2))).ne).symm
    rw [h, op_comp, Functor.map_comp_apply]
    exact (congrArg _ (hδ 0)).trans (face 0).2
  refine ⟨SSet.yonedaEquiv.symm (⟨t, ht⟩ : (SSet.overVertex x) _⦋n + 1⦌),
    boundary.hom_ext fun j ↦ SSet.yonedaEquiv.injective ?_⟩
  rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
  refine (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans ?_
  exact Subtype.ext ((overVertex.δ_val j _).trans (hδ j))

end InfinityCat
