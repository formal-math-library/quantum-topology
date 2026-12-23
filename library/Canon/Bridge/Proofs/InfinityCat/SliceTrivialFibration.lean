/-
Slices along a right fibration.
-/
import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexFibration

/-!
# Slices along a right fibration

A right fibration maps the slice over a vertex to the slice over its image by a trivial fibration:
a sphere in the upper slice over a simplex of the lower one is a horn whose missing face is
opposite the last vertex.

## Main results

* `SSet.trivialFibrations_mapTo`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace SSet

open overVertex

variable {W S : SSet.{u}} {p : W ⟶ S}

/-- Along a right fibration the map of slices over a vertex is a trivial fibration. -/
theorem trivialFibrations_mapTo (hp : IsRightFibration_o p) (x : W _⦋0⦌) :
    trivialFibrations (mapTo p x) := by
  unfold trivialFibrations
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let τ := yonedaEquiv g
  have hsq (j) (z : (∂Δ[n] : SSet.{u}).obj j) :
      (mapTo p x).app j (f.app j z) = g.app j z.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w j) z
  obtain _ | n := n
  · have : HasLiftingProperty Λ[1, (1 : Fin 2)].ι p := hp 0 1 (by decide)
    have hF : horn.IsCompatible (i := (1 : Fin 2)) fun _ _ ↦ yonedaEquiv.symm x := trivial
    have w : CommSq hF.desc Λ[1, (1 : Fin 2)].ι p (yonedaEquiv.symm τ.1) := ⟨by
      refine horn.hom_ext' fun j hj ↦ yonedaEquiv.injective ?_
      rw [hF.ι_desc_assoc, horn.ι_ι_assoc, yonedaEquiv_comp, Equiv.apply_symm_apply,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      obtain rfl : j = 0 := by fin_cases j <;> simp_all
      refine τ.2.symm.trans ?_
      exact congrArg (fun k ↦ S.map k τ.1) (Quiver.Hom.unop_inj
        (by ext i : 3; fin_cases i; rfl))⟩
    let σ := yonedaEquiv w.lift
    have hσ : W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op σ = x := by
      refine Eq.trans ?_ ((congrArg yonedaEquiv (hF.ι_desc 0 (by decide))).trans
        (Equiv.apply_symm_apply _ _))
      rw [← w.fac_left, horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg (fun k ↦ W.map k σ) (Quiver.Hom.unop_inj
        (by ext i : 3; fin_cases i; rfl))
    refine ⟨⟨⟨yonedaEquiv.symm (⟨σ, hσ⟩ : (overVertex x) _⦋0⦌), boundary.hom_ext₀, ?_⟩⟩⟩
    refine yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (Subtype.ext ?_)))
    show p.app _ (yonedaEquiv w.lift) = τ.1
    exact (yonedaEquiv_comp _ _).symm.trans
      ((congrArg _ w.fac_right).trans (Equiv.apply_symm_apply _ _))
  · let face (j : Fin (n + 2)) := yonedaEquiv (boundary.ι j ≫ f)
    have hface : ∀ j, p.app _ (face j).1 = S.δ j.castSucc τ.1 := fun j ↦ by
      have h : yonedaEquiv (boundary.ι j ≫ f ≫ mapTo p x) =
          (overVertex (p.app _ x)).δ j τ := by
        rw [sq.w, boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
      rw [← Category.assoc, yonedaEquiv_comp] at h
      exact (congrArg Subtype.val h).trans (overVertex.δ_val j τ)
    let F : ∀ j : Fin (n + 3), j ≠ Fin.last (n + 2) → (Δ[n + 1] ⟶ W) := fun j hj ↦
      yonedaEquiv.symm (face (j.castPred hj)).1
    have hF : horn.IsCompatible F := by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last hj
      obtain ⟨k, rfl⟩ := k.eq_castSucc_of_ne_last hk
      refine yonedaEquiv.injective ?_
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
      simp only [F, Fin.castPred_castSucc, Equiv.apply_symm_apply]
      have hjk' : j < k := hjk
      have hk₀ : k ≠ 0 := Fin.ne_zero_of_lt hjk'
      have hjl : j ≠ Fin.last (n + 1) := Fin.ne_last_of_lt hjk'
      obtain _ | m := n
      · obtain rfl : j = 0 := by fin_cases j <;> simp_all
        obtain rfl : k = 1 := by fin_cases k <;> simp_all
        have e : ∀ l : Fin 2, W.δ 0 (face l).1 = x := fun l ↦ (congrArg (fun k ↦ W.map k (face l).1)
          (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))))).trans (face l).2
        exact (e 0).trans (e 1).symm
      have key : (overVertex x).δ (k.pred hk₀) (face j) =
          (overVertex x).δ (j.castPred hjl) (face k) := by
        simp only [face, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        congr 2
        refine (cancel_mono ∂Δ[m + 2].ι).1 ?_
        simp only [Category.assoc, boundary.ι_ι]
        obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last hjl
        obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero hk₀
        rw [Fin.pred_succ, Fin.castPred_castSucc]
        exact (stdSimplex.δ_comp_δ (Fin.castSucc_lt_succ_iff.1
          (show j.castSucc < k.succ from hjk'))).symm
      have h := congrArg Subtype.val key
      rw [overVertex.δ_val, overVertex.δ_val] at h
      refine Eq.trans ?_ (h.trans ?_) <;> exact congrArg (fun a ↦ W.δ a _) (Fin.ext rfl)
    have : HasLiftingProperty Λ[n + 2, Fin.last (n + 2)].ι p :=
      hp (n + 1) (Fin.last _) (Fin.last_pos')
    have w : CommSq hF.desc Λ[n + 2, Fin.last (n + 2)].ι p (yonedaEquiv.symm τ.1) := ⟨by
      refine horn.hom_ext' fun j hj ↦ yonedaEquiv.injective ?_
      rw [hF.ι_desc_assoc, horn.ι_ι_assoc, yonedaEquiv_comp, Equiv.apply_symm_apply,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hface, Fin.castSucc_castPred]⟩
    let σ := yonedaEquiv w.lift
    have hσδ : ∀ j : Fin (n + 2), W.δ j.castSucc σ = (face j).1 := fun j ↦ by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι _ _ (Fin.castSucc_lt_last j).ne,
        Category.assoc, w.fac_left, hF.ι_desc]
      simp only [F, Equiv.apply_symm_apply, Fin.castPred_castSucc]
    have hσ : W.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last _)).op σ = x := by
      have e : SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last _) =
          SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _) ≫
            SimplexCategory.δ (Fin.castSucc (0 : Fin (n + 2))) := by
        ext i : 3
        exact (Fin.succAbove_ne_last_last (Fin.castSucc_lt_last (0 : Fin (n + 2))).ne).symm
      rw [e, op_comp, Functor.map_comp_apply]
      exact (congrArg _ (hσδ 0)).trans (face 0).2
    refine ⟨⟨⟨yonedaEquiv.symm (⟨σ, hσ⟩ : (overVertex x) _⦋n + 1⦌),
      boundary.hom_ext fun j ↦ yonedaEquiv.injective ?_, ?_⟩⟩⟩
    · rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
      exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans
        (Subtype.ext ((overVertex.δ_val j _).trans (hσδ j)))
    · refine yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans
        ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (Subtype.ext ?_)))
      show p.app _ (yonedaEquiv w.lift) = τ.1
      exact (yonedaEquiv_comp _ _).symm.trans
        ((congrArg _ w.fac_right).trans (Equiv.apply_symm_apply _ _))

end SSet
