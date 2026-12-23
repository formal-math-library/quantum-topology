/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookTransfer

/-!
# The steps of a list of flips on tables of colours

A step of a flip between two tables of colours keeps the colours away from the flip and weighs
the colours at the four faces of its tetrahedron.  From a table whose two triangles at the flip
carry the labels of the edges of the tetrahedron, a step sums over the label of the new diagonal
and the states of the two new triangles.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Flip.step`: the step of a flip.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Flip.transfer_eq_step`: the transfer of a layering.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Flip.sum_step_smul`: the step from a table of labelled
  edges.
-/

open Function Set
open StateSum (TetWeights)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open TetraSystem

/-- The sides of the face `j` of a tetrahedron with labelled edges. -/
def faceSides {J : Type*} (e : Fin 4 → Fin 4 → J) (j : Fin 4) (m : Fin 3) : J :=
  e (j.succAbove (m.succAbove 0)) (j.succAbove (m.succAbove 1))

/-- An edge away from a corner is a side of the face opposite it. -/
theorem exists_side_of_ne {j a b : Fin 4} (hab : a < b) (ha : j ≠ a) (hb : j ≠ b) :
    ∃ m : Fin 3, j.succAbove (m.succAbove 0) = a ∧ j.succAbove (m.succAbove 1) = b := by
  revert hab ha hb
  revert j a b
  decide

/-- The weight of faces with the sides of labelled edges is that of the six labels. -/
theorem colourWeight_of_sides {J I₀ K : Type*} [CommRing K]
    (gp gn : J → J → J → J → J → J → I₀ → I₀ → I₀ → I₀ → K) (σ : Bool)
    {F : Fin 4 → (Fin 3 → J) × I₀} (e : Fin 4 → Fin 4 → J) (h : ∀ j, (F j).1 = faceSides e j) :
    colourWeight gp gn σ F =
      (bif σ then gp else gn) (e 0 1) (e 0 2) (e 1 2) (e 2 3) (e 1 3) (e 0 3)
        (F 0).2 (F 1).2 (F 2).2 (F 3).2 := by
  obtain ⟨-, he⟩ := pairLabel_of_sides (F := F) e fun j m => congrFun (h j) m
  rw [colourWeight, he 0 1 (by decide), he 0 2 (by decide), he 1 2 (by decide),
    he 2 3 (by decide), he 1 3 (by decide), he 0 3 (by decide)]

namespace Flip

variable {V : Type*} {N : ℕ} (f : Flip V N)

/-- The colours at the four faces of the tetrahedron of a flip between two tables. -/
def colours {α : Type*} (σ σ' : Fin N → α) (j : Fin 4) : α :=
  if j = lowerFace f.order false then σ (f.pair false)
  else if j = lowerFace f.order true then σ (f.pair true)
  else if j = upperFace f.order false then σ' (f.pair false)
  else σ' (f.pair true)

theorem colours_lower {α : Type*} (σ σ' : Fin N → α) (b : Bool) :
    f.colours σ σ' (lowerFace f.order b) = σ (f.pair b) := by
  cases b <;> simp [colours, (lowerFace_injective f.order).eq_iff]

theorem colours_upper {α : Type*} (σ σ' : Fin N → α) (b : Bool) :
    f.colours σ σ' (upperFace f.order b) = σ' (f.pair b) := by
  cases b <;>
    simp [colours, (lowerFace_ne_upperFace f.order _ _).symm,
      (upperFace_injective f.order).eq_iff]

theorem comp_colours {α β : Type*} (g : α → β) (σ σ' : Fin N → α) :
    g ∘ f.colours σ σ' = f.colours (g ∘ σ) (g ∘ σ') := by
  funext j
  simp only [comp_apply, colours, apply_ite g]

/-- An edge other than the new diagonal is a side of a triangle before the flip. -/
theorem exists_lower_side {a b : Fin 4} (hab : a < b) (hd : s(a, b) ≠ s(f.order 0, f.order 2)) :
    ∃ c m, (lowerFace f.order c).succAbove (Fin.succAbove m 0) = a ∧
      (lowerFace f.order c).succAbove (Fin.succAbove m 1) = b := by
  by_cases h : f.order 0 = a ∨ f.order 0 = b
  · refine ⟨true, exists_side_of_ne hab ?_ ?_⟩ <;>
      intro h' <;> simp only [lowerFace, cond_true] at h' <;>
      rcases h with h | h <;>
      first
        | exact absurd (f.order.injective (h'.trans h.symm)) (by decide)
        | exact hd (Sym2.eq_iff.2 (Or.inl ⟨h.symm, h'.symm⟩))
        | exact hd (Sym2.eq_iff.2 (Or.inr ⟨h'.symm, h.symm⟩))
  · rw [not_or] at h
    exact ⟨false, exists_side_of_ne hab h.1 h.2⟩

/-- The new diagonal is a side of each triangle after the flip. -/
theorem exists_upper_diag (b : Bool) :
    ∃ m, s((upperFace f.order b).succAbove (Fin.succAbove m 0),
        (upperFace f.order b).succAbove (Fin.succAbove m 1)) = s(f.order 0, f.order 2) := by
  obtain ⟨m, h₀, h₁⟩ := exists_side_of_ne
    (min_lt_max.2 (f.order.injective.ne (show (0 : Fin 4) ≠ 2 by decide)))
    (j := upperFace f.order b)
    (by
      rcases min_choice (f.order 0) (f.order 2) with h | h <;> rw [h] <;>
        exact f.order.injective.ne (by cases b <;> decide))
    (by
      rcases max_choice (f.order 0) (f.order 2) with h | h <;> rw [h] <;>
        exact f.order.injective.ne (by cases b <;> decide))
  refine ⟨m, ?_⟩
  rw [h₀, h₁]
  rcases le_total (f.order 0) (f.order 2) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]

/-- The new diagonal is no side of a triangle before the flip. -/
theorem lower_side_ne (b : Bool) (m : Fin 3) :
    s((lowerFace f.order b).succAbove (Fin.succAbove m 0),
        (lowerFace f.order b).succAbove (Fin.succAbove m 1)) ≠ s(f.order 0, f.order 2) := fun h => by
  rcases Sym2.eq_iff.1 h with ⟨h₀, h₂⟩ | ⟨h₂, h₀⟩ <;> cases b
  exacts [Fin.succAbove_ne _ _ h₀, Fin.succAbove_ne _ _ h₂, Fin.succAbove_ne _ _ h₀,
    Fin.succAbove_ne _ _ h₂]

variable {J I₀ K : Type*} [Field K] (gp gn : TetWeights K J I₀) (dim : J → K)

/-- The weight of the tetrahedron of a flip with labelled edges and states at its faces. -/
def edgeWeight (e : Fin 4 → Fin 4 → J) (s : Fin 4 → I₀) : K :=
  (bif f.positive then gp else gn) (e 0 1) (e 0 2) (e 1 2) (e 2 3) (e 1 3) (e 0 3)
    (s 0) (s 1) (s 2) (s 3)

open scoped Classical in
/-- **The step of a flip**: the other triangles keep their colours, the four faces give every
edge one label, and the tetrahedron weighs by them and the dimension of the new diagonal. -/
def step (σ σ' : Fin N → (Fin 3 → J) × I₀) : K :=
  if (∀ i, (∀ b, f.pair b ≠ i) → σ' i = σ i) ∧ SidesAgree (f.colours σ σ') then
    colourWeight gp gn f.positive (f.colours σ σ') *
      dim (pairLabel (f.colours σ σ') (f.order 0) (f.order 2))
  else 0

/-- The labels of the edges with the label `j` at the new diagonal of a flip. -/
def newLabels (e : Fin 4 → Fin 4 → J) (j : J) (a b : Fin 4) : J :=
  if s(a, b) = s(f.order 0, f.order 2) then j else e a b

/-- The new diagonal is no side of a triangle before the flip. -/
theorem faceSides_newLabels_lower (e : Fin 4 → Fin 4 → J) (j : J) (b : Bool) :
    faceSides (f.newLabels e j) (lowerFace f.order b) = faceSides e (lowerFace f.order b) := by
  funext m
  exact if_neg (f.lower_side_ne b m)

/-- The new diagonal is a side of both triangles after the flip. -/
theorem exists_faceSides_newLabels_upper (b : Bool) :
    ∃ m, ∀ (e : Fin 4 → Fin 4 → J) (j : J),
      faceSides (f.newLabels e j) (upperFace f.order b) m = j := by
  obtain ⟨m, h⟩ := f.exists_upper_diag b
  exact ⟨m, fun e j => if_pos h⟩

theorem pairLabel_newLabels (e : Fin 4 → Fin 4 → J) (j : J) {F : Fin 4 → (Fin 3 → J) × I₀}
    (h : ∀ a b, a < b → pairLabel F a b = f.newLabels e j a b) :
    pairLabel F (f.order 0) (f.order 2) = j := by
  have hne := f.order.injective.ne (show (0 : Fin 4) ≠ 2 by decide)
  rcases hne.lt_or_gt with hl | hl
  · exact (h _ _ hl).trans (if_pos rfl)
  · exact (pairLabel_comm F hne).trans ((h _ _ hl).trans (if_pos Sym2.eq_swap))

open scoped Classical in
/-- **The step from labelled edges**: a sum over the label of the new diagonal and the states of
the two new triangles. -/
theorem sum_step_smul {Q : Type*} [AddCommMonoid Q] [Module K Q]
    (hf : f.pair false ≠ f.pair true) {σ : Fin N → (Fin 3 → J) × I₀}
    {B' : Finset (Fin N → (Fin 3 → J) × I₀)} (A : Finset J) (st : (Fin 3 → J) → Finset I₀)
    (e : Fin 4 → Fin 4 → J) (hlow : ∀ b, (σ (f.pair b)).1 = faceSides e (lowerFace f.order b))
    (hnew : ∀ j ∈ A, ∀ i ∈ st (faceSides (f.newLabels e j) (upperFace f.order false)),
      ∀ l ∈ st (faceSides (f.newLabels e j) (upperFace f.order true)),
        update (update σ (f.pair false) (faceSides (f.newLabels e j) (upperFace f.order false), i))
          (f.pair true) (faceSides (f.newLabels e j) (upperFace f.order true), l) ∈ B')
    (hmem : ∀ σ' ∈ B', ∀ j,
      (∀ b, (σ' (f.pair b)).1 = faceSides (f.newLabels e j) (upperFace f.order b)) →
        j ∈ A ∧ ∀ b, (σ' (f.pair b)).2 ∈ st (σ' (f.pair b)).1)
    (G : (Fin N → (Fin 3 → J) × I₀) → Q) :
    ∑ σ' ∈ B', f.step gp gn dim σ σ' • G σ' =
      ∑ j ∈ A, dim j • ∑ i ∈ st (faceSides (f.newLabels e j) (upperFace f.order false)),
        ∑ l ∈ st (faceSides (f.newLabels e j) (upperFace f.order true)),
          let σ' := update (update σ (f.pair false)
            (faceSides (f.newLabels e j) (upperFace f.order false), i)) (f.pair true)
            (faceSides (f.newLabels e j) (upperFace f.order true), l)
          f.edgeWeight gp gn (f.newLabels e j) (f.colours (Prod.snd ∘ σ) (Prod.snd ∘ σ')) •
            G σ' := by
  set new : J × I₀ × I₀ → Fin N → (Fin 3 → J) × I₀ := fun x =>
    update (update σ (f.pair false)
      (faceSides (f.newLabels e x.1) (upperFace f.order false), x.2.1)) (f.pair true)
      (faceSides (f.newLabels e x.1) (upperFace f.order true), x.2.2) with hnew'
  have hF : ∀ x, new x (f.pair false) =
      (faceSides (f.newLabels e x.1) (upperFace f.order false), x.2.1) := fun x => by
    simp [hnew', hf]
  have hT : ∀ x, new x (f.pair true) =
      (faceSides (f.newLabels e x.1) (upperFace f.order true), x.2.2) := fun x => by simp [hnew']
  have hK : ∀ x i, (∀ b, f.pair b ≠ i) → new x i = σ i := fun x i hi => by
    simp [hnew', (hi false).symm, (hi true).symm]
  have hs : ∀ x j, (f.colours σ (new x) j).1 = faceSides (f.newLabels e x.1) j := by
    intro x j
    rcases eq_lowerFace_or_eq_upperFace f.order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [colours_lower, hlow, faceSides_newLabels_lower]
    · cases b <;> simp only [colours_upper, hF, hT]
  set s := A.biUnion fun j => ({j} : Finset J) ×ˢ
    ((st (faceSides (f.newLabels e j) (upperFace f.order false))) ×ˢ
      (st (faceSides (f.newLabels e j) (upperFace f.order true)))) with hsdef
  have hs' : ∀ x, x ∈ s ↔ x.1 ∈ A ∧
      x.2.1 ∈ st (faceSides (f.newLabels e x.1) (upperFace f.order false)) ∧
      x.2.2 ∈ st (faceSides (f.newLabels e x.1) (upperFace f.order true)) := by
    rintro ⟨j, i, l⟩
    simp [hsdef]
  have hstep : ∀ x, f.step gp gn dim σ (new x) = dim x.1 *
      f.edgeWeight gp gn (f.newLabels e x.1) (f.colours (Prod.snd ∘ σ) (Prod.snd ∘ new x)) := by
    intro x
    obtain ⟨hag, hpl⟩ := pairLabel_of_sides (F := f.colours σ (new x)) _
      fun j m => congrFun (hs x j) m
    rw [step, if_pos ⟨hK x, hag⟩, f.pairLabel_newLabels e x.1 hpl, mul_comm, edgeWeight,
      colourWeight_of_sides gp gn _ _ (hs x), ← comp_colours]
    rfl
  calc ∑ σ' ∈ B', f.step gp gn dim σ σ' • G σ'
      = ∑ x ∈ s, (dim x.1 * f.edgeWeight gp gn (f.newLabels e x.1)
          (f.colours (Prod.snd ∘ σ) (Prod.snd ∘ new x))) • G (new x) := by
        refine (Finset.sum_of_injOn new ?_ ?_ ?_ fun x _ => by rw [hstep]).symm
        · rintro ⟨j, i, l⟩ _ ⟨j', i', l'⟩ _ h
          have h₀ := congrFun h (f.pair false)
          have h₁ := congrFun h (f.pair true)
          rw [hF, hF, Prod.mk.injEq] at h₀
          rw [hT, hT, Prod.mk.injEq] at h₁
          obtain ⟨m, hm⟩ := f.exists_faceSides_newLabels_upper (J := J) false
          exact Prod.ext ((hm e j).symm.trans ((congrFun h₀.1 m).trans (hm e j')))
            (Prod.ext h₀.2 h₁.2)
        · intro x hx
          obtain ⟨hj, hi, hl⟩ := (hs' x).1 hx
          exact hnew _ hj _ hi _ hl
        · intro σ' hσ' hne
          by_cases hc : (∀ i, (∀ b, f.pair b ≠ i) → σ' i = σ i) ∧ SidesAgree (f.colours σ σ')
          · refine absurd ?_ hne
            obtain ⟨hk, hag⟩ := hc
            set j := pairLabel (f.colours σ σ') (f.order 0) (f.order 2) with hj
            have hpl : ∀ a b, a < b → pairLabel (f.colours σ σ') a b = f.newLabels e j a b := by
              intro a b hab
              unfold newLabels
              split_ifs with hd
              · rcases Sym2.eq_iff.1 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · exact pairLabel_comm _ hab.ne
              · obtain ⟨c, m, h₀, h₁⟩ := f.exists_lower_side hab hd
                have h₂ := hag (lowerFace f.order c) m
                rw [colours_lower, hlow, faceSides, h₀, h₁] at h₂
                exact h₂.symm
            have hside : ∀ b, (σ' (f.pair b)).1 =
                faceSides (f.newLabels e j) (upperFace f.order b) := fun b => funext fun m => by
              have h := hag (upperFace f.order b) m
              rw [colours_upper] at h
              exact h.trans (hpl _ _ (Fin.strictMono_succAbove _
                (Fin.strictMono_succAbove m Fin.zero_lt_one)))
            obtain ⟨hjA, hst⟩ := hmem σ' hσ' j hside
            refine ⟨(j, (σ' (f.pair false)).2, (σ' (f.pair true)).2),
              (hs' _).2 ⟨hjA, hside false ▸ hst false, hside true ▸ hst true⟩, funext fun i => ?_⟩
            by_cases hi : ∀ b, f.pair b ≠ i
            · rw [hK _ i hi, hk i hi]
            · push Not at hi
              obtain ⟨b, rfl⟩ := hi
              cases b
              · rw [hF]; exact Prod.ext (hside false).symm rfl
              · rw [hT]; exact Prod.ext (hside true).symm rfl
          · rw [step, if_neg hc, zero_smul]
    _ = _ := by
        rw [hsdef, Finset.sum_biUnion fun j _ j' _ hjj' => Finset.disjoint_left.2 fun x hx hx' =>
          hjj' ((Finset.mem_singleton.1 (Finset.mem_product.1 hx).1).symm.trans
            (Finset.mem_singleton.1 (Finset.mem_product.1 hx').1))]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.sum_product, Finset.sum_singleton, Finset.smul_sum, smul_smul]
        rfl

open scoped Classical in
/-- **The transfer of a flip of a layering is its step.** -/
theorem transfer_eq_step {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y}
    (L : Layering Y U μ) (k : Fin L.flips) (f : Flip V L.size) (hp : L.pair k = f.pair)
    (ho : L.order k = f.order) (hs : L.positive k = f.positive)
    (σ σ' : Fin L.size → (Fin 3 → J) × I₀) :
    L.transfer (L.flipWeight gp gn dim) k σ σ' = f.step gp gn dim σ σ' := by
  have hc : L.flipColours k σ σ' = f.colours σ σ' := funext fun j => by
    rcases eq_lowerFace_or_eq_upperFace (L.order k) j with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [Layering.flipColours, if_pos ⟨b, rfl⟩, L.stageOf_lowerFace]
      rw [ho, colours_lower, hp]
    · rw [Layering.flipColours, if_neg fun ⟨b', e⟩ => lowerFace_ne_upperFace _ _ _ e.symm,
        L.stageOf_upperFace]
      rw [ho, colours_upper, hp]
  unfold Layering.transfer Layering.flipWeight step Layering.Keeps
  rw [hc, hp, ho, hs]
  by_cases hk : ∀ i, (∀ b, f.pair b ≠ i) → σ' i = σ i
  · by_cases ha : SidesAgree (f.colours σ σ')
    · rw [if_pos hk, if_pos ha, if_pos ⟨hk, ha⟩]
    · rw [if_pos hk, if_neg ha, if_neg fun h => ha h.2]
  · rw [if_neg hk, if_neg fun h => hk h.1]

end Flip

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
