/-
Cartesian squares between the chains of isomorphisms of families of bordisms.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Groupoid
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Composition and division in the groupoid of families of bordisms

A chain of isomorphisms and an isomorphism that ends where it begins form one chain, and two
isomorphisms with the same target form a chain.

## Main results

* `HigherBord.FamilyKind.isPullback_comp`, `HigherBord.FamilyKind.isPullback_div`: the two
  statements as Cartesian squares of spaces of chains.
-/

open CategoryTheory Limits Opposite Simplicial

namespace HigherBord.FamilyKind

variable {n d l N : ℕ} {k : Fin d → ℕ} {ν Y : Type} {L : FamilyKind n d k ν Y}

namespace Chain

theorem swap_swap (c : L.Chain 1 l) : (c.pull ![1, 0]).pull ![1, 0] = c :=
  (c.pull_pair _ _ _).trans c.pull_pair_self

/-- A chain of isomorphisms is given by its isomorphisms from one of its members. -/
theorem exists_pull_eq (p : L.Chain 0 l) (j : Fin (N + 1)) (c : Fin (N + 1) → L.Chain 1 l)
    (h : ∀ i, (c i).member 0 = p) (hj : c j = p.pull ![0, 0]) :
    ∃ q : L.Chain N l, ∀ i, q.pull ![j, i] = c i := by
  obtain ⟨q, -, hq⟩ := exists_star p c h
  refine ⟨q.pull Fin.succ, fun i => (q.pull_pair _ _ _).trans ?_⟩
  have h₁ : q.pull ![j.succ, 0] = (c i).pull ![0, 0] := by
    refine (q.pull_pair ![0, j.succ] 1 0).symm.trans ((congrArg (pull · ![1, 0]) (hq j)).trans ?_)
    rw [hj, pull_pair, ← h i]
    exact pull_pair _ _ _ _
  refine Subtype.ext (Prod.ext (congrArg (fun b => b.1.1) (hq i)) ?_)
  refine (q.compGraph_pull j.succ 0 i.succ).symm.trans ((congrArg₂ compGraph h₁ (hq i)).trans ?_)
  have h₃ := (c i).compGraph_pull 0 0 1
  rwa [pull_pair_self] at h₃

/-- A chain of isomorphisms and an isomorphism that ends at its first member form one chain. -/
theorem existsUnique_comp (p : L.Chain N l) (c : L.Chain 1 l) (h : p.member 0 = c.member 1) :
    ∃! q : L.Chain (N + 1) l, q.pull Fin.succ = p ∧ q.pull ![0, 1] = c := by
  let e : Fin (N + 1 + 1) → L.Chain 1 l := Fin.cons (c.pull ![1, 0]) fun i => p.pull ![0, i]
  obtain ⟨q, hq⟩ := exists_pull_eq (p.member 0) (Fin.succ 0) e
    (Fin.cases ((c.member_pull _ _).trans h.symm) fun i => p.member_pull _ _)
    (p.pull_pair (fun _ : Fin 1 => 0) 0 0).symm
  have h₁ : q.pull ![0, 1] = c := (q.pull_pair ![1, 0] 1 0).symm.trans
    ((congrArg (pull · ![1, 0]) (hq 0)).trans c.swap_swap)
  refine ⟨q, ⟨ext_pull 0 fun i => (q.pull_pair _ _ _).trans (hq i.succ), h₁⟩, ?_⟩
  rintro q' ⟨rfl, rfl⟩
  refine ext_pull (Fin.succ 0) (Fin.cases ?_ fun i => ?_)
  · exact (q'.pull_pair ![0, 1] 1 0).symm.trans (hq 0).symm
  · exact (q'.pull_pair Fin.succ 0 i).symm.trans (hq i.succ).symm

/-- Two isomorphisms with the same target form a chain. -/
theorem existsUnique_div (c c' : L.Chain 1 l) (h : c.member 1 = c'.member 1) :
    ∃! q : L.Chain 2 l, q.pull ![0, 2] = c ∧ q.pull ![1, 2] = c' := by
  obtain ⟨q, hq⟩ := exists_pull_eq (N := 2) (c.member 1) 2
    ![c.pull ![1, 0], c'.pull ![1, 0], c.pull ![1, 1]]
    (Fin.cases (c.member_pull _ _) (Fin.cases ((c'.member_pull _ _).trans h.symm)
      (Fin.cases (c.member_pull _ _) finZeroElim)))
    (c.pull_pair (fun _ : Fin 1 => 1) 0 0).symm
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · exact (q.pull_pair ![2, 0] 1 0).symm.trans
      ((congrArg (pull · ![1, 0]) (hq 0)).trans c.swap_swap)
  · exact (q.pull_pair ![2, 1] 1 0).symm.trans
      ((congrArg (pull · ![1, 0]) (hq 1)).trans c'.swap_swap)
  · rintro q' ⟨rfl, rfl⟩
    refine ext_pull 2 (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ finZeroElim)))
    · exact (q'.pull_pair ![0, 2] 1 0).symm.trans (hq 0).symm
    · exact (q'.pull_pair ![1, 2] 1 0).symm.trans (hq 1).symm
    · exact (q'.pull_pair ![0, 2] 1 1).symm.trans (hq 2).symm

end Chain

variable (L)

theorem isPullback_of_existsUnique {a b : ℕ} {f : ⦋a⦌ ⟶ ⦋N⦌} {g : ⦋b⦌ ⟶ ⦋N⦌} {u : ⦋0⦌ ⟶ ⦋a⦌}
    {v : ⦋0⦌ ⟶ ⦋b⦌} (w : u ≫ f = v ≫ g) (h : ∀ l (p : L.Chain a l) (c : L.Chain b l),
      p.pull u.toOrderHom = c.pull v.toOrderHom →
        ∃! q : L.Chain N l, q.pull f.toOrderHom = p ∧ q.pull g.toOrderHom = c) :
    IsPullback (L.nerve.map f.op) (L.nerve.map g.op) (L.nerve.map u.op) (L.nerve.map v.op) := by
  have w' : L.nerve.map f.op ≫ L.nerve.map u.op = L.nerve.map g.op ≫ L.nerve.map v.op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, w]
  refine IsPullback.of_forall_isPullback_app fun l => (Types.isPullback_iff _ _ _ _).2
    ⟨congrArg (fun t => t.app l) w', fun p q hpq => ?_, fun p c hpc => ?_⟩
  · exact (h l.unop.len _ _ (types_congr_hom (congrArg (fun t => NatTrans.app t l) w') q)).unique
      hpq ⟨rfl, rfl⟩
  · exact (h l.unop.len p c hpc).exists

theorem coe_δ_zero : ⇑(SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom = fun _ => 1 :=
  funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl

/-- **Composition**: a chain of isomorphisms and an isomorphism that ends at its first member. -/
theorem isPullback_comp (N : ℕ) :
    IsPullback (L.nerve.map (SimplexCategory.δ 0 : ⦋N⦌ ⟶ ⦋N + 1⦌).op)
      (L.nerve.map (SimplexCategory.mkOfSucc (0 : Fin (N + 1))).op)
      (L.nerve.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ 0).op)
      (L.nerve.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).op) := by
  have h₀ : ⇑(SimplexCategory.δ 0 : ⦋N⦌ ⟶ ⦋N + 1⦌).toOrderHom = (Fin.succ : Fin (N + 1) → _) :=
    funext fun i => Fin.succAbove_zero_apply i
  have h₁ : ⇑(SimplexCategory.mkOfSucc (0 : Fin (N + 1))).toOrderHom = ![0, 1] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine L.isPullback_of_existsUnique ?_ fun l p c h => ?_
  · ext i : 3
    rw [Fin.fin_one_eq_zero i]
    exact (congrFun h₀ 0).trans (congrFun h₁ 1).symm
  · rw [h₀, h₁]
    rw [coe_δ_zero] at h
    exact p.existsUnique_comp c h

/-- **Division**: two isomorphisms with the same target. -/
theorem isPullback_div :
    IsPullback (L.nerve.map (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).op)
      (L.nerve.map (SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌).op)
      (L.nerve.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).op)
      (L.nerve.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).op) := by
  have h₁ : ⇑(SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom = ![0, 2] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h₀ : ⇑(SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom = ![1, 2] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine L.isPullback_of_existsUnique (by decide) fun l c c' h => ?_
  rw [h₀, h₁]
  rw [coe_δ_zero] at h
  exact c.existsUnique_div c' h

end HigherBord.FamilyKind
