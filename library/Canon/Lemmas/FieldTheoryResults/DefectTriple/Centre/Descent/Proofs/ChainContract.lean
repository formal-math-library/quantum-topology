/-
Properties of the contraction onto a chain of arrows.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.LandingChains

/-!
# Properties of the contraction onto a chain of arrows

The contraction of a simplex of a slice onto a chain of arrows only reads the faces on the
vertices it does not move, and contracting again at an earlier time changes nothing.

## Main results

* `SSet.coneSlice.chainContract_eq_of_faces`
* `SSet.coneSlice.chainContract_chainContract`

See more: Lurie, *Higher algebra*, proof of Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CoherentNerve
open CategoryTheory.SimplicialNerve.HornFilling (pt)

universe w v

noncomputable section

namespace SSet.coneSlice

variable {C : Type w} [Category.{v} C] [SimplicialCategory C] {m : SimplexCategoryᵒᵖ}
  {y : (SimplicialNerve C) _⦋0⦌} {G : Fin (m.unop.len + 1) → Arrow (point y)}
  {σ σ' : (overVertex y).obj m} {e e' : (Δ[1] : SSet.{max w v}).obj m}

/-- The simplex collapsed at a time only reads the faces on the vertices before it. -/
theorem collapse_eq_of_faces
    (hσ : ∀ {m' : SimplexCategoryᵒᵖ} (g : m ⟶ m'),
      (∀ a, (stdSimplex.objEquiv e).toOrderHom (g.unop.toOrderHom a) = 0) →
        (overVertex y).map g σ = (overVertex y).map g σ') :
    (overVertex.collapse y).app m (σ, e) = (overVertex.collapse y).app m (σ', e) := by
  classical
  let t := (stdSimplex.objEquiv e).toOrderHom
  by_cases h₁ : ∀ a, t a = 1
  · exact (overVertex.collapse_app_one y σ e h₁).trans
      (overVertex.collapse_app_one y σ' e h₁).symm
  have h₀ : ∀ a, t a ≠ 1 → t a = 0 := fun a h ↦
    (Fin.exists_fin_two.1 ⟨t a, rfl⟩).resolve_right h
  let S := Finset.univ.filter fun a ↦ t a = 0
  obtain ⟨a₀, ha₀⟩ := not_forall.1 h₁
  have hS : S.Nonempty := ⟨a₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀ a₀ ha₀⟩⟩
  let K := S.max' hS
  have hK : ∀ a, t a = 0 ↔ a ≤ K := fun a ↦
    ⟨fun h ↦ S.le_max' a (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), fun h ↦ by
      have := (Finset.mem_filter.1 (S.max'_mem hS)).2
      exact le_antisymm ((t.monotone h).trans this.le) (Fin.zero_le _)⟩
  let g₀ : ⦋(K : ℕ)⦌ ⟶ m.unop := SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨(i : ℕ), by
      have := i.2
      have := K.2
      show (i : ℕ) < m.unop.len + 1
      simp only [SimplexCategory.len_mk] at *
      omega⟩, fun i j h ↦ h⟩
  have hg₀ : ∀ i, t (g₀.toOrderHom i) = 0 := fun i ↦ (hK _).2 (Nat.lt_succ_iff.1 i.2)
  let φ := overVertex.collapseExtend (stdSimplex.objEquiv e)
  let ψ : ⦋m.unop.len + 1⦌ ⟶ ⦋(K : ℕ) + 1⦌ := SimplexCategory.Hom.mk
    ⟨Fin.lastCases (Fin.last _) fun a ↦
      if h : t a = 0 then ⟨(a : ℕ), Nat.lt_succ_of_lt (Nat.lt_succ_of_le ((hK a).1 h))⟩
        else Fin.last _, fun i j hij ↦ by
      induction j using Fin.lastCases with
      | last =>
        dsimp only
        rw [Fin.lastCases_last]
        exact Fin.le_last _
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
        | cast i =>
          have hij' := Fin.castSucc_le_castSucc_iff.1 hij
          dsimp only
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          by_cases hj : t j = 0
          · have hi : t i = 0 := (hK i).2 (hij'.trans ((hK j).1 hj))
            rw [dif_pos hi, dif_pos hj]
            exact hij'
          · rw [dif_neg hj]
            exact Fin.le_last _⟩
  have hψ : ψ ≫ overVertex.extendLast g₀ = φ := by
    ext i : 3
    show (overVertex.extendLast g₀).toOrderHom (ψ.toOrderHom i) = _
    induction i using Fin.lastCases with
    | last =>
      rw [show ψ.toOrderHom (Fin.last _) = Fin.last _ from
          Fin.lastCases_last (motive := fun _ ↦ Fin ((K : ℕ) + 1 + 1)),
        show φ.toOrderHom (Fin.last _) = Fin.last _ from overVertex.collapseExtend_last _]
      exact overVertex.extendLast_last _
    | cast a =>
      rw [show φ.toOrderHom a.castSucc = _ from overVertex.collapseExtend_castSucc _ a,
        show ψ.toOrderHom a.castSucc = if h : t a = 0 then
          (⟨(a : ℕ), Nat.lt_succ_of_lt (Nat.lt_succ_of_le ((hK a).1 h))⟩ : Fin ((K : ℕ) + 1 + 1))
          else Fin.last _ from Fin.lastCases_castSucc (motive := fun _ ↦ Fin ((K : ℕ) + 1 + 1)) a]
      by_cases h : t a = 0
      · rw [dif_pos h, if_pos h]
        let i : Fin ((K : ℕ) + 1) := ⟨(a : ℕ), Nat.lt_succ_of_le ((hK a).1 h)⟩
        exact (overVertex.extendLast_castSucc g₀ i).trans (Fin.ext rfl)
      · rw [dif_neg h, if_neg h]
        exact overVertex.extendLast_last _
  refine Subtype.ext ?_
  show (SimplicialNerve C).map φ.op σ.1 = (SimplicialNerve C).map φ.op σ'.1
  rw [← hψ, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact congrArg _ (congrArg Subtype.val (hσ g₀.op hg₀))

/-- The contraction only reads the faces on the vertices it does not move. -/
theorem chainContract_eq_of_faces (hG : IsArrowChain G) (h : FactorsChain G σ e)
    (h' : FactorsChain G σ' e)
    (hσ : ∀ {m' : SimplexCategoryᵒᵖ} (g : m ⟶ m'),
      (∀ a, (stdSimplex.objEquiv e).toOrderHom (g.unop.toOrderHom a) = 0) →
        (overVertex y).map g σ = (overVertex y).map g σ') :
    chainContract G σ e hG h = chainContract G σ' e hG h' := by
  have hb := collapse_eq_of_faces hσ
  refine Subtype.ext (lift_congr (congrArg Subtype.val hb) (fun b ↦ ?_) _ _)
  induction b using Fin.lastCases with
  | last =>
    rw [chainCorner_last, chainCorner_last]
    exact congr_arg_heq Arrow.refl (congrArg (fun z : (overVertex y).obj m ↦ z.1.obj (pt _)) hb)
  | cast a =>
    by_cases hc : collapseAt (stdSimplex.objEquiv e) a.castSucc = Fin.last _
    · exact (chainCorner_moved hc).trans (chainCorner_moved hc).symm
    · rw [chainCorner_fixed hc, chainCorner_fixed hc]
      exact congr_arg_heq Arrow.refl (congrArg (fun z : (overVertex y).obj m ↦ z.1.obj (pt _)) hb)

/-- Contracting again at a time before the first changes nothing. -/
theorem chainContract_chainContract (hG : IsArrowChain G) (h : FactorsChain G σ e)
    (h' : FactorsChain G (chainContract G σ e hG h) e')
    (he : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 0 →
      (stdSimplex.objEquiv e').toOrderHom a = 0) :
    chainContract G (chainContract G σ e hG h) e' hG h' = chainContract G σ e hG h := by
  let τ₀ := base σ e
  let φ : ⦋m.unop.len + 1⦌ ⟶ ⦋m.unop.len + 1⦌ := overVertex.collapseExtend (stdSimplex.objEquiv e')
  let D₀ := chainCorner G σ e
  have hl : Lifts (m := op ⦋m.unop.len + 1⦌) τ₀ D₀ := lifts_chainCorner hG h
  have hφ : φ ≫ overVertex.collapseExtend (stdSimplex.objEquiv e) =
      overVertex.collapseExtend (stdSimplex.objEquiv e) := by
    ext i : 3
    show (overVertex.collapseExtend _).toOrderHom (φ.toOrderHom i) = _
    induction i using Fin.lastCases with
    | last => rw [show φ.toOrderHom (Fin.last _) = _ from overVertex.collapseExtend_last _]
    | cast a =>
      rw [show φ.toOrderHom a.castSucc = _ from overVertex.collapseExtend_castSucc _ a]
      split_ifs with ht
      · rfl
      · rw [overVertex.collapseExtend_last, overVertex.collapseExtend_castSucc,
          if_neg (mt (he a) ht)]
  have hτ : (SimplicialNerve C).map φ.op τ₀ = τ₀ := by
    show (SimplicialNerve C).map φ.op ((SimplicialNerve C).map _ σ.1) =
      (SimplicialNerve C).map _ σ.1
    rw [← Functor.map_comp_apply, ← op_comp, hφ]
  have hbase : base (chainContract G σ e hG h) e' = lift ((SimplicialNerve C).map φ.op τ₀)
      (fun a ↦ D₀ (φ.toOrderHom a)) (hl.restrict φ.op) :=
    map_lift φ.op hl
  refine Subtype.ext ?_
  let E : ∀ a, Arrow (D₀ (φ.toOrderHom a)).obj := fun a ↦
    chainCorner G (chainContract G σ e hG h) e' a
  have hE : Lifts (lift ((SimplicialNerve C).map φ.op τ₀) (fun a ↦ D₀ (φ.toOrderHom a))
      (hl.restrict φ.op)) E := lifts_chainCorner hG h'
  refine (lift_congr hbase (fun a ↦ HEq.rfl) (lifts_chainCorner hG h') hE).trans ?_
  refine (lift_lift (hl.restrict φ.op) hE).trans ?_
  refine lift_congr hτ (fun a ↦ ?_) _ _
  induction a using Fin.lastCases with
  | last =>
    show (D₀ (φ.toOrderHom (Fin.last _))).comp (E (Fin.last _)) ≍ D₀ (Fin.last _)
    have hEl : E (Fin.last _) = Arrow.refl _ := chainCorner_last
    rw [hEl, Arrow.comp_refl]
    exact congr_arg_heq D₀ (overVertex.collapseExtend_last _ : φ.toOrderHom (Fin.last _) = _)
  | cast a =>
    show (D₀ (φ.toOrderHom a.castSucc)).comp (E a.castSucc) ≍ D₀ a.castSucc
    by_cases hc : collapseAt (stdSimplex.objEquiv e') a.castSucc = Fin.last _
    · have hD : D₀ (φ.toOrderHom a.castSucc) ≍ Arrow.refl (point y) := by
        have : D₀ (φ.toOrderHom a.castSucc) ≍ D₀ (Fin.last _) := congr_arg_heq D₀ hc
        exact this.trans ((heq_of_eq chainCorner_last).trans (congr_arg_heq Arrow.refl
          (base_obj_of_eq_last σ (overVertex.collapseExtend_last _))))
      refine (Arrow.comp_congr (base_obj_of_eq_last σ ?_) hD
        ((chainCorner_moved hc).trans HEq.rfl)).trans ?_
      · show collapseAt (stdSimplex.objEquiv e) (φ.toOrderHom a.castSucc) = Fin.last _
        rw [hc]
        exact overVertex.collapseExtend_last _
      rw [Arrow.refl_comp]
      refine (chainCorner_moved ((overVertex.collapseExtend_castSucc _ a).trans
        (if_neg fun ht ↦ ?_))).symm
      exact (Fin.castSucc_lt_last a).ne (((overVertex.collapseExtend_castSucc _ a).trans
        (if_pos (he a ht))).symm.trans hc)
    · have hEa : E a.castSucc = Arrow.refl _ := chainCorner_fixed hc
      rw [hEa, Arrow.comp_refl]
      exact congr_arg_heq D₀ (collapseAt_of_ne hc).1

end SSet.coneSlice
