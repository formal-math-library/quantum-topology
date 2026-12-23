/-
Lifts over simplicial sets with one vertex from the triangles in one fibre.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.VertexLift
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSet.BoundaryColimits

/-!
# Lifts from the triangles in one fibre

For a Kan fibration that lifts against the boundaries of dimension at least three, a map out of a
simplicial set with one vertex lifts as soon as its edges lift to loops at `v` and the triangles
of loops at `v` over a point bound over it: a triangle over any simplex differs from a filled one
by such a loop.

## Main results

* `FusionFieldTheory.exists_lift_of_edges_of_fibre`: the lift from the triangles in one fibre.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

namespace FusionFieldTheory

variable {K E B : SSet.{u}}

/-- **A lift from the triangles in one fibre.** -/
theorem exists_lift_of_edges_of_fibre (p : E ⟶ B) [Fibration p] (hp : LiftsFrom p 3) (φ : K ⟶ B)
    {s : K _⦋0⦌} (hK : ∀ x : K _⦋0⦌, x = s) (v : E _⦋0⦌)
    (hv : p.app (op ⦋0⦌) v = φ.app (op ⦋0⦌) s)
    (hedge : ∀ e : K _⦋1⦌, ∃ a : E _⦋1⦌,
      (∀ i, E.δ i a = v) ∧ p.app (op ⦋1⦌) a = φ.app (op ⦋1⦌) e)
    (htri : ∀ f : (∂Δ[2] : SSet.{u}) ⟶ E, f ≫ p = SSet.const (φ.app (op ⦋0⦌) s) →
      (∀ x : (∂Δ[2] : SSet.{u}) _⦋0⦌, f.app (op ⦋0⦌) x = v) →
      ∃ τ : Δ[2] ⟶ E, ∂Δ[2].ι ≫ τ = f ∧ τ ≫ p = SSet.const (φ.app (op ⦋0⦌) s)) :
    ∃ w : K ⟶ E, w ≫ p = φ ∧ w.app (op ⦋0⦌) s = v := by
  refine exists_lift_of_edges p φ hK v hv hedge fun m hm f g hfg hf => ?_
  obtain rfl | hm' : m = 2 ∨ 3 ≤ m := by omega
  swap
  · have := hp m hm'
    have sq : CommSq f ∂Δ[m].ι p g := ⟨hfg⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  let G : B _⦋2⦌ := SSet.yonedaEquiv g
  let e : Fin 3 → E _⦋1⦌ := fun j => SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)
  have he : ∀ j i, E.δ i (e j) = v := fun j i => by
    refine (SSet.stdSimplex.yonedaEquiv_δ_comp _ i).symm.trans ?_
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hf _
  have hep : ∀ j, p.app _ (e j) = B.δ j G := fun j => by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hfg, SSet.boundary.ι_ι_assoc,
      SSet.stdSimplex.yonedaEquiv_δ_comp]
  -- composites of simplicial operators
  have hmap : ∀ {X : SSet.{u}} {a b b' c : SimplexCategory} (θ : a ⟶ b) (η : b ⟶ c)
      (θ' : a ⟶ b') (η' : b' ⟶ c) (x : X.obj (op c)), θ ≫ η = θ' ≫ η' →
      X.map θ.op (X.map η.op x) = X.map θ'.op (X.map η'.op x) := fun θ η θ' η' x h => by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]
  have hid : ∀ {X : SSet.{u}} {a b : SimplexCategory} (θ : a ⟶ b) (η : b ⟶ a) (x : X.obj (op a)),
      θ ≫ η = 𝟙 _ → X.map θ.op (X.map η.op x) = x := fun θ η x h => by
    rw [← Functor.map_comp_apply, ← op_comp, h, op_id, Functor.map_id_apply]
  -- a filled triangle with the given outer edges, and the loop by which it differs
  obtain ⟨τ, hτ, hτp⟩ := exists_horn_filler_over p 1 G e (fun j _ => hep j)
    (fun j k _ _ _ => (he _ _).trans (he _ _).symm)
  let c : E _⦋1⦌ := E.δ 1 τ
  have hcp : p.app _ c = B.δ 1 G := (NatTrans.naturality_apply p _ τ).trans (congrArg _ hτp)
  have hc : ∀ i, E.δ i c = v := fun i => by
    fin_cases i
    · exact (hmap _ _ (SimplexCategory.δ (0 : Fin 2)) (SimplexCategory.δ (0 : Fin 3)) τ
        (by decide)).trans ((congrArg (E.δ 0) (hτ 0 (by decide))).trans (he _ _))
    · exact (hmap _ _ (SimplexCategory.δ (1 : Fin 2)) (SimplexCategory.δ (2 : Fin 3)) τ
        (by decide)).trans ((congrArg (E.δ 1) (hτ 2 (by decide))).trans (he _ _))
  obtain ⟨R, hR, hRp⟩ := exists_horn_filler_over p 0 (B.σ 1 (B.δ 1 G))
    (fun j : Fin 3 => if j = 1 then e 1 else c) (fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · exact (hep 1).trans (hid _ _ _ (by decide)).symm
      · exact hcp.trans (hid _ _ _ (by decide)).symm)
    (fun j k _ _ _ => by
      have h : ∀ j : Fin 3, ∀ i, E.δ i (if j = 1 then e 1 else c) = v := fun j i => by
        split
        exacts [he _ _, hc _]
      exact (h _ _).trans (h _ _).symm)
  let d : E _⦋1⦌ := E.δ 0 R
  have hd : ∀ i, E.δ i d = v := fun i => by
    fin_cases i
    · exact (hmap _ _ (SimplexCategory.δ (0 : Fin 2)) (SimplexCategory.δ (1 : Fin 3)) R
        (by decide)).trans ((congrArg (E.δ 0) (hR 1 (by decide))).trans (he _ _))
    · exact (hmap _ _ (SimplexCategory.δ (0 : Fin 2)) (SimplexCategory.δ (2 : Fin 3)) R
        (by decide)).trans ((congrArg (E.δ 0) (hR 2 (by decide))).trans (hc _))
  have hb : φ.app (op ⦋0⦌) s = B.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op G := by
    rw [← hv, ← he 1 0]
    refine (NatTrans.naturality_apply p _ (e 1)).trans ((congrArg (B.δ 0) (hep 1)).trans ?_)
    refine (Functor.map_comp_apply B _ _ G).symm.trans ?_
    exact congrArg (fun k : ⦋0⦌ ⟶ ⦋2⦌ => B.map k.op G) (by decide)
  have hG : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (η : b ⟶ ⦋2⦌) (η' : a ⟶ ⦋2⦌), θ ≫ η = η' →
      B.map θ.op (B.map η.op G) = B.map η'.op G := fun θ η η' h => by
    rw [← Functor.map_comp_apply, ← op_comp, h]
  have hdp : p.app _ d = B.map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 2).op G :=
    (NatTrans.naturality_apply p _ R).trans ((congrArg _ hRp).trans
      ((congrArg (B.δ 0) (hG _ _ _ rfl)).trans (hG _ _ _ (by decide))))
  -- the loop bounds in the fibre
  obtain ⟨f₂, hf₂⟩ := Canon.BoundaryColimit.exists_desc (n := 0)
    (fun j : Fin 3 => SSet.yonedaEquiv.symm (if j = 0 then d else E.σ 0 v)) fun j k _ => by
      have h : ∀ j : Fin 3, ∀ i : Fin 2, E.δ i (if j = 0 then d else E.σ 0 v) = v := fun j i => by
        split
        · exact hd i
        · exact hid _ _ v (Subsingleton.elim _ _)
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        h, h]
  obtain ⟨t, ht, htp⟩ := htri f₂ (SSet.boundary.hom_ext fun j => by
      rw [reassoc_of% (hf₂ j), SSet.comp_const]
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hb]
      refine Eq.trans ?_ (hG _ _ (SimplexCategory.const ⦋1⦌ ⦋2⦌ 2) (by decide)).symm
      split
      · exact hdp
      · refine (NatTrans.naturality_apply p _ v).trans ?_
        rw [hv, hb]
        exact hG _ _ _ (by decide)) (fun x => by
    obtain ⟨j, y, rfl⟩ : ∃ (j : Fin 3) (y : (Δ[1] : SSet.{u}) _⦋0⦌),
        (SSet.boundary.ι j).app (op ⦋0⦌) y = x := by
      obtain ⟨j, i, hji⟩ := (by decide : ∀ a : Fin 3, ∃ (j : Fin 3) (i : Fin 2), j.succAbove i = a)
        (x.1 0)
      refine ⟨j, SSet.stdSimplex.obj₀Equiv.symm i,
        Subtype.ext (SSet.stdSimplex.ext _ _ fun k => ?_)⟩
      obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) k 0
      exact hji
    refine (congrArg (fun k => k.app (op ⦋0⦌) y) (hf₂ j)).trans ?_
    obtain ⟨i, rfl⟩ : ∃ i : Fin 2, y = SSet.yonedaEquiv (SSet.stdSimplex.δ i) :=
      ⟨(y 0).rev, by
        refine SSet.stdSimplex.ext _ _ fun k => ?_
        obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) k 0
        exact (by decide : ∀ a : Fin 2, a = (Fin.rev a).succAbove 0) (y 0)⟩
    rw [← SSet.yonedaEquiv_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply]
    split
    · exact hd i
    · exact hid _ _ v (Subsingleton.elim _ _))
  let t' : E _⦋2⦌ := SSet.yonedaEquiv t
  have ht' : ∀ j, E.δ j t' = if j = 0 then d else E.σ 0 v := fun j => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι_assoc j t, ht, hf₂ j,
      Equiv.apply_symm_apply]
  have ht'p : p.app _ t' = B.map (SimplexCategory.const ⦋2⦌ ⦋2⦌ 2).op G := by
    rw [← SSet.yonedaEquiv_comp, htp, hb]
    exact hG _ _ _ (by decide)
  -- two tetrahedra remove the loop
  have hs : ∀ j : Fin 3, E.δ j (E.σ 1 (e 0)) = if j = 0 then E.σ 0 v else e 0 := fun j => by
    fin_cases j
    · refine Eq.trans ?_ (congrArg (E.σ 0) (he 0 0))
      exact hmap _ _ _ _ _ (by decide)
    · exact hid _ _ _ (by decide)
    · exact hid _ _ _ (by decide)
  have hsp : p.app _ (E.σ 1 (e 0)) =
      B.map (SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)).op G :=
    (NatTrans.naturality_apply p _ (e 0)).trans
      ((congrArg (B.σ 1) (hep 0)).trans (hG _ _ _ rfl))
  obtain ⟨A, hA, hAp⟩ := exists_horn_filler_over p (1 : Fin 4)
    (B.map (SimplexCategory.σ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) ≫
      SimplexCategory.δ (0 : Fin 3)).op G)
    (fun j : Fin 4 => if j = 0 then t' else E.σ 1 (e 0)) (fun j hj => by
      refine Eq.trans ?_ (hG _ _ _ rfl).symm
      fin_cases j
      · exact ht'p.trans (congrArg (fun k : ⦋2⦌ ⟶ ⦋2⦌ => B.map k.op G) (by decide))
      · exact absurd rfl hj
      · exact hsp.trans (congrArg (fun k : ⦋2⦌ ⟶ ⦋2⦌ => B.map k.op G) (by decide))
      · exact hsp.trans (congrArg (fun k : ⦋2⦌ ⟶ ⦋2⦌ => B.map k.op G) (by decide)))
    (fun j k hjk hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hjk hj hk ⊢
      · exact (ht' 1).trans (hs 0).symm
      · exact (ht' 2).trans (hs 0).symm
      · rfl)
  let P : E _⦋2⦌ := E.δ 1 A
  have hP0 : E.δ 0 P = d :=
    (hmap _ _ (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.δ (0 : Fin 4)) A (by decide)).trans
      ((congrArg (E.δ 0) (hA 0 (by decide))).trans (ht' 0))
  have hP1 : E.δ 1 P = e 0 :=
    (hmap _ _ (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (2 : Fin 4)) A (by decide)).trans
      ((congrArg (E.δ 1) (hA 2 (by decide))).trans (hs 1))
  have hP2 : E.δ 2 P = e 0 :=
    (hmap _ _ (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (3 : Fin 4)) A (by decide)).trans
      ((congrArg (E.δ 1) (hA 3 (by decide))).trans (hs 1))
  obtain ⟨S, hS, hSp⟩ := exists_horn_filler_over p (2 : Fin 4) (B.σ 2 G)
    (fun j : Fin 4 => if j = 0 then P else if j = 1 then R else τ) (fun j hj => by
      refine Eq.trans ?_ (hG _ _ _ rfl).symm
      fin_cases j
      · refine (NatTrans.naturality_apply p _ A).trans ((congrArg _ hAp).trans
          (hG _ _ (SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.σ (2 : Fin 3)) ?_))
        decide
      · exact hRp.trans (hG _ _ _ (by decide))
      · exact absurd rfl hj
      · exact hτp.trans ((hid _ _ G (by decide)).symm.trans (hG _ _ _ rfl)))
    (fun j k hjk hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hjk hj hk ⊢
      · exact hP0
      · exact hP2.trans (hτ 0 (by decide)).symm
      · exact hR 2 (by decide))
  refine ⟨SSet.yonedaEquiv.symm (E.δ 2 S), SSet.boundary.hom_ext fun j => ?_, ?_⟩
  · rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    refine SSet.yonedaEquiv.symm_apply_eq.2 ?_
    fin_cases j
    · exact (hmap _ _ (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (0 : Fin 4)) S
        (by decide)).trans ((congrArg (E.δ 1) (hS 0 (by decide))).trans hP1)
    · exact (hmap _ _ (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (1 : Fin 4)) S
        (by decide)).trans ((congrArg (E.δ 1) (hS 1 (by decide))).trans (hR 1 (by decide)))
    · exact (hmap _ _ (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (3 : Fin 4)) S
        (by decide)).trans ((congrArg (E.δ 2) (hS 3 (by decide))).trans (hτ 2 (by decide)))
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ p).trans ?_)
    rw [Equiv.apply_symm_apply]
    refine (NatTrans.naturality_apply p _ S).trans ((congrArg _ hSp).trans ?_)
    refine (hG _ _ (𝟙 _) (by decide)).trans ?_
    rw [op_id, Functor.map_id_apply]

end FusionFieldTheory

end
