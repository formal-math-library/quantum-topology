import Canon.Other.Proofs.HigherCategory.SegalSpace.Delooping
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents

/-!
# Closed components of a delooping are closed under the maps of Segal's category

Let components of the delooping of a diagram on `Γ × (Δ^op)^n` be closed under restriction and
contain a simplex as soon as they contain its halves. If they contain everything at `⟨0⟩`, a
component at `⟨m⟩` is among them exactly when its `m` images at `⟨1⟩` are, and so they are closed
under all maps of Segal's category, not only those coming from simplices.

## Main results

* `CobordismGeneral.DualPart.mem_levelIndex_iff`
* `CobordismGeneral.DualPart.mapπ₀_levelMap_mem`
-/

open CategoryTheory Simplicial Opposite
open Canon Canon.MultiSimplicialSpace

namespace CobordismGeneral.DualPart

variable {n : ℕ} {P : Canon.GammaSpace.{0} n}

/-- The index of the delooping with first entry `⦋m⦌`, where it is the level at `⟨m⟩`. -/
abbrev levelIndex (m : ℕ) (K : MultiSimplex n) : MultiSimplex (n + 1) :=
  (MultiSimplex.cons n).obj (⦋m⦌, K)

variable (Q : ClosedComponents P.deloop)

/-- Membership at equal indices. -/
theorem mem_carrier_iff_of_heq {k k' : MultiSimplex (n + 1)} (e : k = k')
    {c : SSet.π₀ (P.deloop.obj (op k))} {c' : SSet.π₀ (P.deloop.obj (op k'))} (h : HEq c c') :
    c ∈ Q.carrier k ↔ c' ∈ Q.carrier k' := by
  subst e
  rw [eq_of_heq h]

/-- The index of a level, as a value of the first direction through it. -/
theorem directionFunctor_zero_obj (m : ℕ) (K : MultiSimplex n) :
    (directionFunctor (0 : Fin (n + 1)) (levelIndex 0 K)).obj ⦋m⦌ = levelIndex m K :=
  funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

/-- Images under the maps of simplices stay among the chosen components. -/
theorem mapπ₀_ofSimplexHom_mem {a b : ℕ} (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) (K : MultiSimplex n)
    (c : SSet.π₀ ((P.level b).obj (op K))) (hc : c ∈ Q.carrier (levelIndex b K)) :
    SSet.mapπ₀ ((P.levelMap (Canon.SegalGamma.ofSimplexHom θ)).app (op K)) c ∈
      Q.carrier (levelIndex a K) :=
  Q.map_mem ((MultiSimplex.cons n).map (Prod.mkHom θ (𝟙 K))) hc

/-- Segal's map to `⟨1⟩` at a point comes from an edge of the simplex. -/
theorem proj_eq_ofSimplexHom {m : ℕ} (β : Fin m) :
    Canon.SegalGamma.proj m β = Canon.SegalGamma.ofSimplexHom
      (SimplexCategory.mkOfLe (n := m) β.castSucc β.succ β.castSucc_le_succ) := by
  refine Canon.SegalGamma.Hom.ext (funext fun (j : Fin m) ↦ Option.ext fun (i : Fin 1) ↦ ?_)
  rw [Canon.SegalGamma.ofSimplexHom_eq_some_iff]
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change (if j = β then some 0 else none) = some (0 : Fin 1) ↔ β.val ≤ j.val ∧ j.val < β.val + 1
  split_ifs with h
  · exact iff_of_true rfl (by rw [h]; omega)
  · exact iff_of_false (by simp) fun hj ↦ h (Fin.ext (by omega))

variable (hQ : Q.IsSegalClosed)
  (hzero : ∀ (K : MultiSimplex n) (c : SSet.π₀ ((P.level 0).obj (op K))),
    c ∈ Q.carrier (levelIndex 0 K))
include hQ hzero

/-- A component at `⟨m⟩` is chosen exactly when its `m` images at `⟨1⟩` are. -/
theorem mem_levelIndex_iff (m : ℕ) (K : MultiSimplex n)
    (c : SSet.π₀ ((P.level m).obj (op K))) :
    c ∈ Q.carrier (levelIndex m K) ↔ ∀ β : Fin m,
      SSet.mapπ₀ ((P.levelMap (Canon.SegalGamma.proj m β)).app (op K)) c ∈
        Q.carrier (levelIndex 1 K) := by
  refine ⟨fun hc β ↦ ?_, fun h ↦ ?_⟩
  · rw [proj_eq_ofSimplexHom]
    exact mapπ₀_ofSimplexHom_mem Q _ K c hc
  induction m with
  | zero => exact hzero K c
  | succ b ih =>
    have face : ∀ {a : ℕ} (θ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b + 1⦌) (β : Fin a) (γ : Fin (b + 1)),
        (θ.toOrderHom β.castSucc).val = γ.val → (θ.toOrderHom β.succ).val = γ.val + 1 →
        SSet.mapπ₀ ((P.levelMap (Canon.SegalGamma.proj a β)).app (op K))
            (SSet.mapπ₀ ((P.levelMap (Canon.SegalGamma.ofSimplexHom θ)).app (op K)) c) ∈
          Q.carrier (levelIndex 1 K) := fun {a} θ β γ h₁ h₂ ↦ by
      rw [← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app,
        show P.levelMap (Canon.SegalGamma.ofSimplexHom θ) ≫
            P.levelMap (Canon.SegalGamma.proj a β) =
          P.levelMap (Canon.SegalGamma.proj (b + 1) γ) from ?_]
      · exact h γ
      refine (P.levels.map_comp _ _).symm.trans (congrArg P.levels.map ?_)
      rw [proj_eq_ofSimplexHom β, proj_eq_ofSimplexHom γ]
      refine (Canon.SegalGamma.ofSimplex.map_comp θ.op
        (SimplexCategory.mkOfLe (n := a) β.castSucc β.succ β.castSucc_le_succ).op).symm.trans ?_
      refine congrArg Canon.SegalGamma.ofSimplexHom
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r ↦ Fin.ext ?_)))
      fin_cases r
      · exact h₁
      · exact h₂
    refine (mem_carrier_iff_of_heq Q (directionFunctor_zero_obj (b + 1) K) HEq.rfl).1
      (hQ 0 (levelIndex 0 K) b 1 c ?_ ?_)
    · refine (mem_carrier_iff_of_heq Q (directionFunctor_zero_obj b K) HEq.rfl).2 (ih
        (SSet.mapπ₀ ((P.levelMap (Canon.SegalGamma.ofSimplexHom
          (SimplicialSpace.frontIncl b 1))).app (op K)) c)
          fun β ↦ face (SimplicialSpace.frontIncl b 1) β β.castSucc rfl rfl)
    · refine (mem_carrier_iff_of_heq Q (directionFunctor_zero_obj 1 K) HEq.rfl).2 ?_
      have := face (SimplicialSpace.backIncl b 1) 0 (Fin.last b) rfl rfl
      rwa [← SSet.mapπ₀_comp_apply, show Canon.SegalGamma.proj 1 0 = 𝟙 _ from
        Canon.SegalGamma.Hom.ext (funext fun i ↦ by
          obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
          rfl), show P.levelMap (𝟙 (Canon.SegalGamma.mk 1)) = 𝟙 _ from P.levels.map_id _,
        NatTrans.id_app, Category.comp_id] at this

/-- The chosen components are closed under every map of Segal's category. -/
theorem mapπ₀_levelMap_mem {a b : ℕ} (g : Canon.SegalGamma.mk a ⟶ Canon.SegalGamma.mk b)
    (K : MultiSimplex n) (c : SSet.π₀ ((P.level a).obj (op K)))
    (hc : c ∈ Q.carrier (levelIndex a K)) :
    SSet.mapπ₀ ((P.levelMap g).app (op K)) c ∈ Q.carrier (levelIndex b K) := by
  refine (mem_levelIndex_iff Q hQ hzero b K _).2 fun γ ↦ ?_
  rw [← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app]
  rw [show P.levelMap g ≫ P.levelMap (Canon.SegalGamma.proj b γ) =
    P.levelMap (g ≫ Canon.SegalGamma.proj b γ) from (P.levels.map_comp _ _).symm]
  generalize g ≫ Canon.SegalGamma.proj b γ = f
  -- a map to `⟨1⟩` forgets some points and then multiplies the others
  let e := (Fintype.equivFin {i : Fin a // f.toFun i = some 0}).symm
  let l := Fintype.card {i : Fin a // f.toFun i = some 0}
  let π : Canon.SegalGamma.mk a ⟶ Canon.SegalGamma.mk l :=
    ⟨fun i ↦ if h : f.toFun i = some 0 then some (e.symm ⟨i, h⟩) else none⟩
  let total : (⦋1⦌ : SimplexCategory) ⟶ ⦋l⦌ :=
    SimplexCategory.mkOfLe (n := l) 0 (Fin.last l) (Fin.zero_le _)
  have hf : f = π ≫ Canon.SegalGamma.ofSimplexHom total := by
    refine Canon.SegalGamma.Hom.ext (funext fun (i : Fin a) ↦ ?_)
    change f.toFun i = (π.toFun i).bind (Canon.SegalGamma.ofSimplexHom total).toFun
    by_cases h : f.toFun i = some 0
    · simp only [π, dif_pos h, Option.bind_some]
      refine h.trans ?_
      exact ((Canon.SegalGamma.ofSimplexHom_eq_some_iff total _ _).2
        ⟨Nat.zero_le _, (e.symm ⟨i, h⟩).isLt⟩).symm
    · simp only [π, dif_neg h, Option.bind_none]
      match hi : f.toFun i with
      | none => rfl
      | some r => exact absurd (hi.trans (congrArg some (Subsingleton.elim (α := Fin 1) r 0))) h
  rw [hf, show P.levelMap (π ≫ Canon.SegalGamma.ofSimplexHom total) =
      P.levelMap π ≫ P.levelMap (Canon.SegalGamma.ofSimplexHom total) from P.levels.map_comp _ _,
    NatTrans.comp_app, SSet.mapπ₀_comp_apply]
  refine mapπ₀_ofSimplexHom_mem Q total K _ ((mem_levelIndex_iff Q hQ hzero l K _).2 fun β ↦ ?_)
  rw [← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app,
    show P.levelMap π ≫ P.levelMap (Canon.SegalGamma.proj l β) =
      P.levelMap (Canon.SegalGamma.proj a (e β).1) from ?_]
  · exact (mem_levelIndex_iff Q hQ hzero a K c).1 hc _
  refine (P.levels.map_comp _ _).symm.trans (congrArg P.levels.map
    (Canon.SegalGamma.Hom.ext (funext fun (i : Fin a) ↦ ?_)))
  change (π.toFun i).bind (Canon.SegalGamma.proj l β).toFun =
    if i = (e β).1 then some 0 else none
  by_cases h : f.toFun i = some 0
  · simp only [π, dif_pos h, Option.bind_some, Canon.SegalGamma.proj]
    by_cases hi : i = (e β).1
    · subst hi
      simp
    · rw [if_neg hi, if_neg fun he ↦ hi (by rw [← he, e.apply_symm_apply])]
  · simp only [π, dif_neg h, Option.bind_none]
    rw [if_neg fun (hi : i = (e β).1) ↦ h (hi.symm ▸ (e β).2)]

end CobordismGeneral.DualPart
