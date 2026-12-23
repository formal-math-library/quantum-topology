/-
A boundary circle carried from one component of a cobordism to another.
-/
import Canon.Lemmas.BarNatan.FlipNatural

/-!
# Moving a boundary circle

By `4Tu`, a cobordism with a port on one of two components and the cobordism with that port on
the other add up to the one in which the two components are joined and the port bounds a disk,
with the one in which the port bounds a punctured torus.

## Main results

* `BarNatan.Cobordism.homMk_move`: the relation;
* `BarNatan.flipLoop_comp_surf`: the flip of a loop carries it to another component, up to the
  joined cobordism.
-/

open CategoryTheory Finset

namespace BarNatan

namespace Cobordism

variable {O O' : Smoothing 0} {L : Type} [DecidableEq L]

/-- The labels after the port `x` is cut off and the rest of its component joins that of `r`. -/
def joinLabel (f : O.Loop ⊕ O'.Loop → L) (x : O.Loop ⊕ O'.Loop) (r : L)
    (y : O.Loop ⊕ O'.Loop) : Option L :=
  if y = x then none else some (if f y = f x then r else f y)

/-- The genera after the components `q` and `r` are joined and a disk is split off. -/
def joinGenus (γ : L → ℕ) (q r : L) : Option L → ℕ :=
  fun c => c.elim 0 fun c => if c = r then γ q + γ r else γ c

/-- **The move relation.**  A port on one component plus the same port on another is the disk at
the port beside the two components joined, plus the punctured torus at the port. -/
theorem homMk_move (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ)
    (x : O.Loop ⊕ O'.Loop) (r : L) (hr : r ≠ f x) (hr' : ∃ u, f u = r)
    (hx : ∃ y, y ≠ x ∧ f y = f x) :
    Cob3l.homMk (surf f γ cl) + Cob3l.homMk (surf (Function.update f x r) γ cl) =
      Cob3l.homMk (surf (joinLabel f x r) (joinGenus γ (f x) r) cl) +
        Cob3l.homMk (cut f γ cl x 1 0) := by
  obtain ⟨y, hyx, fy⟩ := hx
  obtain ⟨u₀, fu₀⟩ := hr'
  have hu₀ : u₀ ≠ x := fun e => hr ((congrArg f e) ▸ fu₀).symm
  let F : (O.addLoops 4).Loop ⊕ O'.Loop → Option L :=
    Sum.elim (fun m => Sum.elim (fun y => cutAt f x (Sum.inl y))
      (![some (f x), some r, none, none]) (O.splitLoop m)) fun y => cutAt f x (Sum.inr y)
  let Γ : Option L → ℕ := fun c => c.elim 0 γ
  have hold : ∀ u, F (tubePort O O' 4 u) = cutAt f x u := by rintro (u | u) <;> rfl
  have hnew : ∀ j, F (tubeNew O O' j) = (![some (f x), some r, none, none] : Fin 4 → _) j := by
    intro j
    fin_cases j <;> rfl
  have hkept : ∀ (j : Fin 4), ∃ u, cutAt f x u = F (tubeNew O O' j) := by
    intro j
    rw [hnew]
    fin_cases j
    · exact ⟨y, by simp [cutAt, hyx, fy]⟩
    · exact ⟨u₀, by simp [cutAt, hu₀, fu₀]⟩
    · exact ⟨x, by simp [cutAt]⟩
    · exact ⟨x, by simp [cutAt]⟩
  have key : ∀ {K : Type} [DecidableEq K] (a b : Fin 4) (ν : Option L → K)
      (g : O.Loop ⊕ O'.Loop → K) (δ : K → ℕ), a ≠ b → (∀ u, g u = ν (cutAt f x u)) →
      ν (F (tubeNew O O' a)) = ν (F (tubeNew O O' b)) →
      (∀ c c', ν c = ν c' → c = c' ∨ (c = F (tubeNew O O' a) ∧ c' = F (tubeNew O O' b)) ∨
        (c = F (tubeNew O O' b) ∧ c' = F (tubeNew O O' a))) →
      (∀ c, δ (ν c) = if ν c = ν (F (tubeNew O O' a)) then
        (if F (tubeNew O O' a) = F (tubeNew O O' b) then Γ (F (tubeNew O O' a)) + 1
          else Γ (F (tubeNew O O' a)) + Γ (F (tubeNew O O' b))) else Γ c) →
      (Cobordism.tube O a b).comp (surf F Γ cl) = surf g δ cl := by
    intro K _ a b ν g δ hab hg hb hker hδ
    refine tube_comp_surf_of_kept hab F Γ cl ν g δ (fun u => (hg u).trans (by rw [hold u])) hb
      (fun u u' h => hker _ _ h) (fun u => hδ _) fun j => ?_
    obtain ⟨u, hu⟩ := hkept j
    exact ⟨u, (hg u).trans (by rw [hu])⟩
  have h02 : (Cobordism.tube O 0 2).comp (surf F Γ cl) = surf f γ cl := by
    refine key 0 2 (fun c => c.getD (f x)) f γ (by decide) (fun u => ?_) ?_ ?_ ?_
    · by_cases hu : u = x <;> simp [cutAt, hu]
    · simp [hnew]
    · rintro (_ | c) (_ | c') e <;> simp only [hnew, Option.getD_none, Option.getD_some] at e ⊢ <;>
        simp [e]
    · rintro (_ | c)
      · simp [hnew, Γ]
      · by_cases hc : c = f x <;> simp [hnew, Γ, hc]
  have h13 : (Cobordism.tube O 1 3).comp (surf F Γ cl) =
      surf (Function.update f x r) γ cl := by
    refine key 1 3 (fun c => c.getD r) _ γ (by decide) (fun u => ?_) ?_ ?_ ?_
    · by_cases hu : u = x <;> simp [cutAt, hu]
    · simp [hnew]
    · rintro (_ | c) (_ | c') e <;> simp only [hnew, Option.getD_none, Option.getD_some] at e ⊢ <;>
        simp [e]
    · rintro (_ | c)
      · simp [hnew, Γ]
      · by_cases hc : c = r <;> simp [hnew, Γ, hc]
  have h01 : (Cobordism.tube O 0 1).comp (surf F Γ cl) =
      surf (joinLabel f x r) (joinGenus γ (f x) r) cl := by
    refine key 0 1 (Option.map fun c => if c = f x then r else c) _ _ (by decide) (fun u => ?_)
      ?_ ?_ ?_
    · by_cases hu : u = x <;> simp [cutAt, joinLabel, hu]
    · simp [hnew, hr]
    · rintro (_ | c) (_ | c') e <;> simp only [hnew, Option.map_none, Option.map_some,
        Matrix.cons_val_zero, Matrix.cons_val_one, Option.some.injEq, reduceCtorEq] at e ⊢
      · exact Or.inl trivial
      · split_ifs at e with h₁ h₂ h₂
        · exact Or.inl (h₁.trans h₂.symm)
        · exact Or.inr (Or.inl ⟨h₁, e.symm⟩)
        · exact Or.inr (Or.inr ⟨e, h₂⟩)
        · exact Or.inl e
    · rintro (_ | c)
      · simp [hnew, Γ, joinGenus]
      · by_cases hc : c = f x
        · simp [hnew, Γ, joinGenus, hc, Ne.symm hr]
        · by_cases hc' : c = r <;> simp [hnew, Γ, joinGenus, hc, hc', hr, Ne.symm hr]
  have hcl : cl + cutClosed f γ x 0 = cl := by
    rw [cutClosed, if_neg fun h => hyx (h y fy), add_zero]
  have h23 : (Cobordism.tube O 2 3).comp (surf F Γ cl) = cut f γ cl x 1 0 := by
    rw [cut, hcl]
    refine key 2 3 id _ _ (by decide) (fun _ => rfl) ?_ (fun c c' e => Or.inl e) ?_
    · simp [hnew]
    · rintro (_ | c) <;> simp [hnew, Γ]
  have h := Cob3l.homMk_fourTu (surf F Γ cl)
  rw [h01, h23, h02, h13] at h
  exact h.symm

end Cobordism

open Cobordism

variable {O O' : Smoothing 0} {L : Type} [DecidableEq L]

/-- **The flip of a loop moves it to another component**, up to the cobordism in which the two
components are joined and the loop bounds a disk. -/
theorem flipLoop_comp_surf (f : O.Loop ⊕ O'.Loop → L) (γ : L → ℕ) (cl : Multiset ℕ)
    (l : O.Loop) (r : L) (hr : r ≠ f (Sum.inl l)) (hr' : ∃ u, f u = r)
    (hx : ∃ y, y ≠ Sum.inl l ∧ f y = f (Sum.inl l)) :
    flipLoop O l ≫ Cob3l.homMk (surf f γ cl) =
      Cob3l.homMk (surf (Function.update f (Sum.inl l) r) γ cl) -
        Cob3l.homMk (surf (joinLabel f (Sum.inl l) r) (joinGenus γ (f (Sum.inl l)) r) cl) := by
  have h := homMk_move f γ cl (Sum.inl l) r hr hr' hx
  refine (psi_surf' f γ cl (Sum.inl l)).trans ?_
  linear_combination (norm := abel) -h

end BarNatan
