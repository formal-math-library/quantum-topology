/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.Crossing

/-!
# The excursions at rest over labels of finitely many degrees

An excursion at rest makes flips and undoes them in the reversed order.  The weights of a flip and
of the flip undone give the identity when the labels resolve the product at the new diagonal, so
it is enough that the degrees of the edges of the tetrahedra of the book are among the chosen
ones: then the operator of the excursions at rest is the identity on the colourings of the row.

The states at the faces and their sums repeat those of
`Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.FlipUndone`, where the weights undo each other
at all degrees rather than at given ones.

## Main definitions

* `FieldTheoryResults.HQFTRows.IsUndoneAt`: weights that undo each other at given degrees.

## Main results

* `FieldTheoryResults.HQFTRows.sum_stepSum_staticFlips`: the excursions at rest on free colourings.
-/

open Set Function CategoryTheory MonoidalCategory StateSum TensorNetwork TensorCat
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open TetraSystem
open FieldTheoryResults.BookStages

universe w' u u₁ v₁

noncomputable section

namespace FieldTheoryResults.HQFTRows

section Undone

variable {V : Type*} {N : ℕ} (f : Flip V N) {G : Type w'} {J I₀ K : Type*} [Field K]

/-- States at the four faces: two before the flip and two after it. -/
def faceStates {α : Type*} (s t i l : α) (j : Fin 4) : α :=
  if j = lowerFace f.order false then s
  else if j = lowerFace f.order true then t
  else if j = upperFace f.order false then i
  else l

theorem colours_eq_faceStates {α : Type*} (σ σ' : Fin N → α) :
    f.colours σ σ' = faceStates f (σ (f.pair false)) (σ (f.pair true)) (σ' (f.pair false))
      (σ' (f.pair true)) :=
  rfl

theorem faceStates_upper {α : Type*} (s t i l : α) (b : Bool) :
    faceStates f s t i l (upperFace f.order b) = bif b then l else i := by
  cases b <;> simp [faceStates, (lowerFace_ne_upperFace f.order _ _).symm,
    (upperFace_injective f.order).eq_iff]

theorem colours_back {α : Type*} (σ σ' : Fin N → α) :
    f.back.colours σ σ' = f.colours σ' σ := by
  funext j
  rcases eq_lowerFace_or_eq_upperFace f.order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [f.colours_lower, ← (f.back_faces b).2, f.back.colours_upper]
    rfl
  · rw [f.colours_upper, ← (f.back_faces b).1, f.back.colours_lower]
    rfl

/-- The old diagonal is the new one of the flip undone. -/
theorem back_order_ends : f.back.order 0 = f.order 1 ∧ f.back.order 2 = f.order 3 := by
  constructor <;> exact congrArg f.order (by decide)

/-- Away from the new diagonal the label given to it is not seen. -/
theorem faceSides_back_newLabels (e : Fin 4 → Fin 4 → J) (j x : J) (b : Bool) :
    faceSides (f.back.newLabels (f.newLabels e j) x) (lowerFace f.order b) =
      faceSides (f.back.newLabels e x) (lowerFace f.order b) := by
  funext m
  simp only [faceSides, Flip.newLabels, if_neg (f.lower_side_ne b m)]

/-- The old label put back leaves the two triangles before the flip. -/
theorem faceSides_back_self (e : Fin 4 → Fin 4 → J) (b : Bool) :
    faceSides (f.back.newLabels e (e (min (f.order 1) (f.order 3)) (max (f.order 1) (f.order 3))))
        (lowerFace f.order b) = faceSides e (lowerFace f.order b) := by
  funext m
  have hlt := Fin.strictMono_succAbove (lowerFace f.order b)
    (Fin.strictMono_succAbove m Fin.zero_lt_one)
  simp only [faceSides, Flip.newLabels, (back_order_ends f).1, (back_order_ends f).2]
  split_ifs with h
  · rcases Sym2.eq_iff.1 h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] at hlt ⊢
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
  · rfl

variable (gp gn : TetWeights K J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀)
  (dim : J → K)

open scoped Classical in
/-- **The weights of a flip and of the flip undone give the identity at the old diagonal**, for
labels at the other edges of the degrees `T`. -/
def IsUndoneAt (T : Fin 4 → Fin 4 → G) : Prop :=
  ∀ e : Fin 4 → Fin 4 → J,
    (∀ a b, a < b → s(a, b) ≠ s(f.order 0, f.order 2) → e a b ∈ col (T b a)) →
    ∀ x ∈ col (T (max (f.order 1) (f.order 3)) (min (f.order 1) (f.order 3))),
    ∀ (s t s' t' : I₀),
      (fun z : Fin 3 → J => s ∈ st (z 0) (z 1) (z 2)) (faceSides e (lowerFace f.order false)) →
      (fun z : Fin 3 → J => t ∈ st (z 0) (z 1) (z 2)) (faceSides e (lowerFace f.order true)) →
      (fun z : Fin 3 → J => s' ∈ st (z 0) (z 1) (z 2))
        (faceSides (f.back.newLabels e x) (lowerFace f.order false)) →
      (fun z : Fin 3 → J => t' ∈ st (z 0) (z 1) (z 2))
        (faceSides (f.back.newLabels e x) (lowerFace f.order true)) →
      ∑ j ∈ col (T (max (f.order 0) (f.order 2)) (min (f.order 0) (f.order 2))), dim j *
          ∑ i ∈ (fun z : Fin 3 → J => st (z 0) (z 1) (z 2))
            (faceSides (f.newLabels e j) (upperFace f.order false)),
          ∑ l ∈ (fun z : Fin 3 → J => st (z 0) (z 1) (z 2))
            (faceSides (f.newLabels e j) (upperFace f.order true)),
            f.edgeWeight gp gn (f.newLabels e j) (faceStates f s t i l) *
              f.back.edgeWeight gp gn (f.back.newLabels (f.newLabels e j) x)
                (faceStates f s' t' i l) =
        if x = e (min (f.order 1) (f.order 3)) (max (f.order 1) (f.order 3)) ∧ s' = s ∧ t' = t
        then (dim x)⁻¹ else 0

open scoped Classical in
/-- Two sums with weights that undo each other leave the value at the first label and states. -/
theorem sum_mul_sum_of_undone {A X : Finset J} (dim : J → K)
    (U₁ U₂ D₁ D₂ : J → Finset I₀) (W : J → I₀ → I₀ → K)
    (W' : J → I₀ → I₀ → J → I₀ → I₀ → K) (Φ : J → I₀ → I₀ → K) {x₀ : J} {s t : I₀}
    (hx : x₀ ∈ X) (hs : s ∈ D₁ x₀) (ht : t ∈ D₂ x₀) (hdim : dim x₀ ≠ 0)
    (h : ∀ x ∈ X, ∀ s' ∈ D₁ x, ∀ t' ∈ D₂ x,
      ∑ j ∈ A, dim j * ∑ i ∈ U₁ j, ∑ l ∈ U₂ j, W j i l * W' j i l x s' t' =
        if x = x₀ ∧ s' = s ∧ t' = t then (dim x)⁻¹ else 0) :
    ∑ j ∈ A, dim j * ∑ i ∈ U₁ j, ∑ l ∈ U₂ j, W j i l *
        ∑ x ∈ X, dim x * ∑ s' ∈ D₁ x, ∑ t' ∈ D₂ x, W' j i l x s' t' * Φ x s' t' = Φ x₀ s t := by
  calc _ = ∑ x ∈ X, dim x * ∑ s' ∈ D₁ x, ∑ t' ∈ D₂ x,
        (∑ j ∈ A, dim j * ∑ i ∈ U₁ j, ∑ l ∈ U₂ j, W j i l * W' j i l x s' t') *
          Φ x s' t' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, j, 2, i]; rw [Finset.sum_comm]
        conv_lhs => enter [2, j]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_lhs => enter [2, j, 2, i]; rw [Finset.sum_comm]
        conv_lhs => enter [2, j]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => ?_
        conv_lhs => enter [2, j, 2, i]; rw [Finset.sum_comm]
        conv_lhs => enter [2, j]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
        rw [Finset.sum_congr rfl fun x hx => congrArg (dim x * ·)
          (Finset.sum_congr rfl fun s' hs' => Finset.sum_congr rfl fun t' ht' =>
            congrArg (· * Φ x s' t') (h x hx s' hs' t' ht')),
          Finset.sum_eq_single_of_mem x₀ hx fun x _ hne => by simp [hne],
          Finset.sum_eq_single_of_mem s hs fun s' _ hne => by simp [hne],
          Finset.sum_eq_single_of_mem t ht fun t' _ hne => by simp [hne]]
        simp [← mul_assoc, mul_inv_cancel₀ hdim]

end Undone

section Static

theorem inv_eq_of_trans {G : Type w'} [Group G] {T : Fin 4 → Fin 4 → G}
    (hT : ∀ a b c, T a c = T a b * T b c) (a b : Fin 4) : (T a b)⁻¹ = T b a := by
  have h₁ : T a a = 1 := mul_eq_left.1 (hT a a a).symm
  exact inv_eq_of_mul_eq_one_right ((hT a b a).symm.trans h₁)

theorem ite_eq_and_comm {J I₀ K : Type*} [Zero K] {x₀ x : J} {s s' t t' : I₀} (F : J → K)
    [Decidable (x₀ = x ∧ s = s' ∧ t = t')] {_ : Decidable (x = x₀ ∧ s' = s ∧ t' = t)} :
    (if x₀ = x ∧ s = s' ∧ t = t' then F x₀ else 0) =
      if x = x₀ ∧ s' = s ∧ t' = t then F x else 0 := by
  split_ifs with h h' h' <;> first | rfl | exact congrArg F h.1 |
    exact absurd ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩ h' |
    exact absurd ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩ h

variable {V : Type*} {N : ℕ} {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} {S : J → C} {I₀ : Type*} [Fintype I₀]
  {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  {st : J → J → J → Finset I₀}
  (hst : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)

include hst in
/-- The states at the two new triangles may run over all states. -/
theorem sum_states_eq_univ (f : Flip V N) (e : Fin 4 → Fin 4 → J) (s t : I₀)
    (W' : I₀ → I₀ → k) :
    ∑ i ∈ (fun z : Fin 3 → J => st (z 0) (z 1) (z 2)) (faceSides e (upperFace f.order false)),
      ∑ l ∈ (fun z : Fin 3 → J => st (z 0) (z 1) (z 2)) (faceSides e (upperFace f.order true)),
        f.edgeWeight (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn e
            (faceStates f s t i l) * W' i l =
      ∑ i, ∑ l,
        f.edgeWeight (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn e
            (faceStates f s t i l) * W' i l := by
  have h : ∀ b i l, (bif b then l ∉ st (faceSides e (upperFace f.order b) 0)
        (faceSides e (upperFace f.order b) 1) (faceSides e (upperFace f.order b) 2)
      else i ∉ st (faceSides e (upperFace f.order b) 0)
        (faceSides e (upperFace f.order b) 1) (faceSides e (upperFace f.order b) 2)) →
      f.edgeWeight (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn e
          (faceStates f s t i l) * W' i l = 0 := fun b i l hm => by
    rw [f.edgeWeight_eq_zero_of_notMem hB hst e _ (q := upperFace f.order b), zero_mul]
    rw [faceStates_upper]
    cases b <;> exact hm
  rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    Finset.sum_eq_zero fun l _ => h false i l hi]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_subset (Finset.subset_univ _) fun l _ hl => h true i l hl

end Static

/-- The diagonal removed by a flip at rest is no slit. -/
theorem vertex_ne_slit_of_static : ∀ {n : ℕ}, ∀ E ∈ staticWalks n, ∀ f ∈ E,
    ∀ l : Fin n, s(f.vertex (f.order 1), f.vertex (f.order 3)) ≠
      s(Vertex.leftEnd l, Vertex.rightEnd l) := by
  intro n E hE f hf l
  match n with
  | 0 => exact l.elim0
  | 1 =>
    simp only [staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;>
      first
        | subst hf
        | rcases hf with rfl | rfl
    all_goals simp [cornerLeft, cornerRight, lowRightFlip, highLeftFlip, sideLeftFlip,
      lowLeftFlip, sideRightFlip, highRightFlip, quadFlip, gapLeft, gapRight]
  | m + 2 =>
    simp only [staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hf <;>
      subst hf <;> simp [cornerLeft, cornerRight, quadFlip, gapLeft, gapRight]

section Free

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {G : Type w'} [Group G]
  {δ : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G}
  {E : Fin (bookFlips w).length → Fin 4 → Fin 4 → G} (hδ : IsFlipDegrees w δ E)
  {K : Type*} [Field K] {I I₀ : Type*} (gp gn : TetWeights K I I₀)
  (col : G → Finset I) (st : I → I → I → Finset I₀) (dim : I → K)
  (lab : Fin 6 ⊕ (Fin n × Bool) → I)

include hδ in
/-- **The five edges before a flip** have one label each, of their degree. -/
theorem exists_edgeLabels (k : Fin (bookFlips w).length)
    (hns : ∀ l, s((bookFlips w)[k.val].vertex ((bookFlips w)[k.val].order 1),
        (bookFlips w)[k.val].vertex ((bookFlips w)[k.val].order 3)) ≠
      s(Vertex.leftEnd l, Vertex.rightEnd l))
    {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} (hσ : σ ∈ freeColourings w δ col st lab k) :
    ∃ e : Fin 4 → Fin 4 → I,
      (∀ b, (σ ((bookFlips w)[k.val].pair b)).1 =
        faceSides e (lowerFace (bookFlips w)[k.val].order b)) ∧
      ∀ a b, a < b → s(a, b) ≠ s((bookFlips w)[k.val].order 0, (bookFlips w)[k.val].order 2) →
        e a b ∈ col (E k b a) := by
  classical
  set f := (bookFlips w)[k.val] with hf
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  obtain ⟨hσ₁, hσ₂, -⟩ := mem_freeColourings.1 hσ
  have hside : ∀ c m c' m',
      s((lowerFace f.order c).succAbove (Fin.succAbove m 0),
        (lowerFace f.order c).succAbove (Fin.succAbove m 1)) =
      s((lowerFace f.order c').succAbove (Fin.succAbove m' 0),
        (lowerFace f.order c').succAbove (Fin.succAbove m' 1)) →
      (σ (f.pair c)).1 m = (σ (f.pair c')).1 m' := by
    intro c m c' m' h
    have hd : ∀ (j j' : Fin 4) (m m' : Fin 3),
        s(j.succAbove (m.succAbove 0), j.succAbove (m.succAbove 1)) =
          s(j'.succAbove (m'.succAbove 0), j'.succAbove (m'.succAbove 1)) →
        (j = j' → m = m') ∧ j' ≠ j.succAbove (m.succAbove 0) ∧
          j' ≠ j.succAbove (m.succAbove 1) := by
      decide
    obtain ⟨h₁, h₂, h₃⟩ := hd _ _ _ _ h
    by_cases hcc : c = c'
    · subst hcc
      rw [h₁ rfl]
    · refine hσ₂ _ _ _ _ ?_ fun l hl => hns l ?_
      · simp only [hv.eq_lower]
        exact congrArg (Sym2.map f.vertex) h
      · rw [hv.eq_lower] at hl
        refine Eq.trans ?_ hl
        obtain ⟨q₁, q₂, q₃⟩ := hd _ _ _ _ h.symm
        have key : ∀ (π : Equiv.Perm (Fin 4)) (c : Bool) (a b : Fin 4), a ≠ b →
            lowerFace π c ≠ a → lowerFace π c ≠ b → lowerFace π (!c) ≠ a →
            lowerFace π (!c) ≠ b → s(π 1, π 3) = s(a, b) := by
          decide +kernel
        refine congrArg (Sym2.map f.vertex) (key f.order c _ _
          ((Fin.succAbove_right_injective).ne (Fin.succAbove_right_injective.ne (by decide)))
          (Fin.succAbove_ne _ _).symm (Fin.succAbove_ne _ _).symm ?_ ?_)
        all_goals rw [show (!c) = c' from (Bool.eq_not.2 (Ne.symm hcc)).symm]
        exacts [h₂, h₃]
  have hex : ∀ a b : Fin 4, ∃ v : I, ∀ c m,
      s((lowerFace f.order c).succAbove (Fin.succAbove m 0),
        (lowerFace f.order c).succAbove (Fin.succAbove m 1)) = s(a, b) →
      (σ (f.pair c)).1 m = v := fun a b => by
    by_cases h : ∃ c m, s((lowerFace f.order c).succAbove (Fin.succAbove m 0),
        (lowerFace f.order c).succAbove (Fin.succAbove m 1)) = s(a, b)
    · obtain ⟨c, m, hcm⟩ := h
      exact ⟨_, fun c' m' h' => hside _ _ _ _ (h'.trans hcm.symm)⟩
    · exact ⟨(σ (f.pair false)).1 0, fun c m h' => absurd ⟨c, m, h'⟩ h⟩
  choose e he using hex
  have hlow : ∀ b, (σ (f.pair b)).1 = faceSides e (lowerFace f.order b) := fun b =>
    funext fun m => he _ _ b m rfl
  exact ⟨e, hlow, fun a b hab hd => mem_col_edge hδ hσ hlow hab hd⟩

include hδ in
/-- **The diagonal of the flip undone** has the degree of the old one. -/
theorem diagDegree_back (k k' : Fin (bookFlips w).length)
    (hflip : (bookFlips w)[k'.val] = (bookFlips w)[k.val].back)
    (hdeg : δ (k' + 1) = δ k) :
    E k' (max ((bookFlips w)[k'.val].order 0) ((bookFlips w)[k'.val].order 2))
        (min ((bookFlips w)[k'.val].order 0) ((bookFlips w)[k'.val].order 2)) =
      E k (max ((bookFlips w)[k.val].order 1) ((bookFlips w)[k.val].order 3))
        (min ((bookFlips w)[k.val].order 1) ((bookFlips w)[k.val].order 3)) := by
  set f := (bookFlips w)[k.val]
  obtain ⟨m, hm⟩ := f.back.exists_upper_diag false
  have hm' := hm
  rw [(f.back_faces false).2, (back_order_ends f).1, (back_order_ends f).2] at hm'
  rw [← hflip] at hm
  rw [← degree_upperDiag hδ k' hm, hflip, hdeg]
  show δ k (f.pair false) _ _ = _
  rw [(hδ k).lower false]
  have hlt := Fin.strictMono_succAbove (lowerFace f.order false)
    (Fin.strictMono_succAbove m Fin.zero_lt_one)
  rcases Sym2.eq_iff.1 hm' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] at hlt ⊢
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
  · rw [min_eq_right hlt.le, max_eq_left hlt.le]

include hδ in
/-- **The step at the flip undone** after the step at the flip. -/
theorem sum_freeStep_after (k k' : Fin (bookFlips w).length)
    {f : Flip (Vertex n) (4 * (n + 1))} (hf : (bookFlips w)[k.val] = f)
    (hflip : (bookFlips w)[k'.val] = f.back)
    (hcol : freeColourings w δ col st lab k' = freeColourings w δ col st lab (k + 1))
    {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} (hσ : σ ∈ freeColourings w δ col st lab k)
    (e : Fin 4 → Fin 4 → I) (hlow : ∀ b, (σ (f.pair b)).1 =
      faceSides e (lowerFace f.order b))
    (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → K) {j : I}
    (hj : j ∈ col (E k (max ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))
      (min ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2)))) {i l : I₀}
    (hi : i ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
      (f.newLabels e j) (upperFace f.order false)))
    (hl : l ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
      (f.newLabels e j) (upperFace f.order true))) :
    ∑ υ ∈ freeColourings w δ col st lab (k' + 1), freeStep w gp gn dim k'
        (update (update σ (f.pair false)
            (faceSides (f.newLabels e j)
              (upperFace f.order false), i))
          (f.pair true)
            (faceSides (f.newLabels e j)
              (upperFace f.order true), l)) υ * Φ υ =
      ∑ x ∈ col (E k' (max ((bookFlips w)[k'.val].order 0) ((bookFlips w)[k'.val].order 2))
      (min ((bookFlips w)[k'.val].order 0) ((bookFlips w)[k'.val].order 2))), dim x *
        ∑ s' ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
            (f.back.newLabels e x) (lowerFace f.order false)),
        ∑ t' ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
            (f.back.newLabels e x) (lowerFace f.order true)),
          f.back.edgeWeight gp gn
              (f.back.newLabels (f.newLabels e j) x)
              (faceStates f s' t' i l) *
            Φ (update (update σ (f.pair false)
                (faceSides (f.back.newLabels e x)
                  (lowerFace f.order false), s'))
              (f.pair true)
                (faceSides (f.back.newLabels e x)
                  (lowerFace f.order true), t')) := by
  classical
  subst hf
  set f := (bookFlips w)[k.val]
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  set τ := update (update σ (f.pair false)
    (faceSides (f.newLabels e j) (upperFace f.order false), i))
    (f.pair true) (faceSides (f.newLabels e j) (upperFace f.order true), l) with hτ
  have hτmem := update_mem_freeColourings hδ hσ hlow hj hi hl
  rw [← hτ, ← hcol] at hτmem
  have hp : ∀ b, τ (f.pair b) =
      (faceSides (f.newLabels e j) (upperFace f.order b), bif b then l else i) := by
    intro b
    cases b <;> simp [hτ, hv.pair_ne]
  have hs := sum_freeStep_smul (gp := gp) (gn := gn) (dim := dim) hδ k' hτmem (f.newLabels e j)
    (fun b => by
      rw [hflip, (f.back_faces b).1]
      exact congrArg Prod.fst (hp b)) Φ
  simp only [smul_eq_mul] at hs
  refine hs.trans (Finset.sum_congr rfl fun x _ => congrArg _ ?_)
  rw [hflip, (f.back_faces false).2, (f.back_faces true).2, faceSides_back_newLabels f e j x false,
    faceSides_back_newLabels f e j x true]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun t' _ => ?_
  set υ := update (update σ (f.pair false)
    (faceSides (f.back.newLabels e x) (lowerFace f.order false), s'))
    (f.pair true) (faceSides (f.back.newLabels e x) (lowerFace f.order true), t') with hυ
  have hupd : update (update τ (f.pair false)
      (faceSides (f.back.newLabels e x) (lowerFace f.order false), s'))
      (f.pair true) (faceSides (f.back.newLabels e x) (lowerFace f.order true), t') = υ := by
    funext c
    simp only [hυ, hτ, update_apply]
    split_ifs <;> rfl
  rw [show f.back.pair = f.pair from rfl, hupd, colours_back f, colours_eq_faceStates f]
  refine congrArg (· * Φ υ) (congrArg _ ?_)
  have e₁ : ∀ b, (υ (f.pair b)).2 = bif b then t' else s' := fun b => by
    cases b <;> simp [hυ, hv.pair_ne]
  simp only [comp_apply, e₁, hp]
  rfl

include hδ in
/-- **A flip and, after nothing has changed, the flip undone** give back the colours. -/
theorem sum_freeStep_back (hdim : ∀ j, dim j ≠ 0) (k k' : Fin (bookFlips w).length)
    (hflip : (bookFlips w)[k'.val] = (bookFlips w)[k.val].back)
    (hcol : freeColourings w δ col st lab k' = freeColourings w δ col st lab (k + 1))
    (hcol' : freeColourings w δ col st lab (k' + 1) = freeColourings w δ col st lab k)
    (hdeg : δ (k' + 1) = δ k)
    (hns : ∀ l, s((bookFlips w)[k.val].vertex ((bookFlips w)[k.val].order 1),
        (bookFlips w)[k.val].vertex ((bookFlips w)[k.val].order 3)) ≠
      s(Vertex.leftEnd l, Vertex.rightEnd l))
    (hu : IsUndoneAt (bookFlips w)[k.val] gp gn col st dim (E k))
    {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} (hσ : σ ∈ freeColourings w δ col st lab k)
    (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → K) :
    ∑ τ ∈ freeColourings w δ col st lab (k + 1), freeStep w gp gn dim k σ τ *
        ∑ υ ∈ freeColourings w δ col st lab (k' + 1), freeStep w gp gn dim k' τ υ * Φ υ =
      Φ σ := by
  classical
  set f := (bookFlips w)[k.val] with hf
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  obtain ⟨e, hlow, hmem⟩ := exists_edgeLabels hδ col st lab k hns hσ
  have hσst : ∀ b, (σ (f.pair b)).2 ∈
      (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides e (lowerFace f.order b)) := fun b => by
    rw [← hlow b]
    exact ((mem_freeColourings.1 hσ).1 _).2
  have hs1 := sum_freeStep_smul (gp := gp) (gn := gn) (dim := dim) hδ k hσ e hlow
    fun τ => ∑ υ ∈ freeColourings w δ col st lab (k' + 1), freeStep w gp gn dim k' τ υ * Φ υ
  simp only [smul_eq_mul] at hs1
  refine hs1.trans ((Finset.sum_congr rfl fun j hj => congrArg _ (Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun l hl => congrArg₂ (· * ·)
      (congrArg (f.edgeWeight gp gn (f.newLabels e j))
        ((colours_eq_faceStates f _ _).trans (show _ = faceStates f (σ (f.pair false)).2
          (σ (f.pair true)).2 i l by
            simp only [comp_apply]
            rw [update_self, update_of_ne hv.pair_ne, update_self])))
      (sum_freeStep_after hδ gp gn col st dim lab k k' rfl hflip hcol hσ e hlow Φ hj
        hi hl))).trans ?_)
  set x₀ := e (min (f.order 1) (f.order 3)) (max (f.order 1) (f.order 3)) with hx₀
  have hself := faceSides_back_self f e
  have hx₀mem : x₀ ∈ col (E k' (max ((bookFlips w)[k'.val].order 0) ((bookFlips w)[k'.val].order 2))
      (min ((bookFlips w)[k'.val].order 0) ((bookFlips w)[k'.val].order 2))) := by
    obtain ⟨m, hm⟩ := f.back.exists_upper_diag false
    have hm' := hm
    rw [← hflip] at hm'
    rw [← degree_upperDiag hδ k' hm']
    have h := ((mem_freeColourings.1 (hcol'.symm ▸ hσ)).1
      ((bookFlips w)[k'.val].pair false)).1 m
    have e₁ : (σ ((bookFlips w)[k'.val].pair false)).1 m = x₀ := by
      rw [hflip]
      show (σ (f.pair false)).1 m = _
      rw [hlow, ← hself, ← hx₀]
      show f.back.newLabels e x₀ _ _ = _
      rw [← (f.back_faces false).2]
      exact if_pos hm
    rwa [e₁] at h
  refine (sum_mul_sum_of_undone dim _ _ _ _ _ _ _ hx₀mem (s := (σ (f.pair false)).2)
    (t := (σ (f.pair true)).2) (by rw [hself]; exact hσst false) (by rw [hself]; exact hσst true)
    (hdim x₀) fun x hx s' hs' t' ht' => ?_).trans (congrArg Φ (funext fun c => ?_))
  · exact hu e hmem x (diagDegree_back hδ k k' hflip hdeg ▸ hx) _ _ s' t' (hσst false) (hσst true)
      hs' ht'
  · simp only [update_apply]
    split_ifs with h₁ h₂
    · rw [h₁]
      exact Prod.ext ((hself true).trans (hlow true).symm) rfl
    · rw [h₂]
      exact Prod.ext ((hself false).trans (hlow false).symm) rfl
    · rfl

/-- A run of steps in two parts, applied to values at its end. -/
theorem sum_stepSum_add_mul {α : Type*} (B : ℕ → Finset α) (step : ℕ → α → α → K) (p m m' : ℕ)
    (x : α) (Φ : α → K) :
    ∑ y ∈ B (p + m + m'), stepSum B step p (m + m') x y * Φ y =
      ∑ z ∈ B (p + m), stepSum B step p m x z *
        ∑ y ∈ B (p + m + m'), stepSum B step (p + m) m' z y * Φ y := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [StateSum.stepSum_add B step p m m' hy, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => mul_assoc _ _ _

variable (hdim : ∀ j, dim j ≠ 0)

include hδ hdim in
/-- **A walk there and back** gives back table, degrees and colours. -/
theorem sum_stepSum_walk_back : ∀ (W : List (Flip (Vertex n) (4 * (n + 1)))) (k : ℕ),
    k ≤ (bookFlips w).length →
    (∀ m f, (W ++ W.reverse.map Flip.back)[m]? = some f → (bookFlips w)[k + m]? = some f) →
    (∀ f ∈ W, (∀ a : Fin (bookFlips w).length,
        IsUndoneAt f gp gn col st dim (E a)) ∧
      ∀ l, s(f.vertex (f.order 1), f.vertex (f.order 3)) ≠
        s(Vertex.leftEnd l, Vertex.rightEnd l)) →
    let q := k + (W ++ W.reverse.map Flip.back).length
    q ≤ (bookFlips w).length ∧ bookTable w q = bookTable w k ∧
      δ q = δ k ∧
      ∀ σ ∈ freeColourings w δ col st lab k, ∀ Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → K,
        ∑ τ ∈ freeColourings w δ col st lab q,
          StateSum.stepSum (freeColourings w δ col st lab) (freeStep w gp gn dim) k
              (W ++ W.reverse.map Flip.back).length σ τ * Φ τ = Φ σ
  | [], k, hk, _, _ => by
    classical
    refine ⟨hk, rfl, rfl, fun σ hσ Φ => ?_⟩
    simp [stepSum, hσ]
  | f :: W, k, _, hget, hW => by
    classical
    have e : f :: W ++ (f :: W).reverse.map Flip.back =
        f :: ((W ++ W.reverse.map Flip.back) ++ [f.back]) := by simp
    rw [e] at hget ⊢
    set l := W ++ W.reverse.map Flip.back with hl
    obtain ⟨hk₀, hf₀⟩ := List.getElem?_eq_some_iff.1 (hget 0 f rfl)
    obtain ⟨hk₁, hf₁⟩ := List.getElem?_eq_some_iff.1 (hget (l.length + 1) f.back (by simp))
    simp only [Nat.add_zero] at hk₀ hf₀
    obtain ⟨hle, htab, hdeg, hsum⟩ := sum_stepSum_walk_back W (k + 1) hk₀ (fun m f' hm => by
      rw [show k + 1 + m = k + (m + 1) by omega]
      refine hget (m + 1) f' ?_
      rw [List.getElem?_cons_succ, List.getElem?_append_left]
      · exact hm
      · exact (List.getElem?_eq_some_iff.1 hm).1) fun f' hf' => hW f' (List.mem_cons_of_mem f hf')
    have hlen : (f :: (l ++ [f.back])).length = 1 + (l.length + 1) := by
      simp [Nat.add_comm]
    rw [show k + (l.length + 1) = k + 1 + l.length by omega] at hk₁
    simp only [show k + (l.length + 1) = k + 1 + l.length by omega] at hf₁
    let a : Fin (bookFlips w).length := ⟨k, hk₀⟩
    let b : Fin (bookFlips w).length := ⟨k + 1 + l.length, hk₁⟩
    have hflip : (bookFlips w)[b.val] = (bookFlips w)[a.val].back := by
      show (bookFlips w)[k + 1 + l.length] = (bookFlips w)[k].back
      rw [hf₁, hf₀]
    have hv : f.Valid (bookTable w k) := hf₀ ▸ (bookSchedule w).valid hk₀
    have htab₀ : bookTable w (k + 1) = f.apply (bookTable w k) := by
      rw [bookTable_succ w a]
      exact congrArg (fun f : Flip _ _ => f.apply (bookTable w k)) hf₀
    have htab₂ : bookTable w (k + 1 + l.length + 1) = bookTable w k := by
      rw [bookTable_succ w b]
      show ((bookFlips w)[k + 1 + l.length]).apply (bookTable w (k + 1 + l.length)) = _
      rw [hf₁, htab, htab₀, Flip.back_apply hv]
    have hdeg₂ : δ (k + 1 + l.length + 1) = δ k := by
      have h₀ := hδ a
      have h₁ := hδ b
      rw [hflip] at h₁
      simp only [a, b] at h₀ h₁
      rw [hdeg] at h₁
      exact h₀.back_eq h₁
    have hq : k + (f :: (l ++ [f.back])).length = k + 1 + (l.length + 1) := by omega
    refine ⟨?_, ?_, ?_, fun σ hσ Φ => ?_⟩
    · rw [hq]; omega
    · rw [hq]; exact htab₂
    · rw [hq]; exact hdeg₂
    rw [hq, hlen, sum_stepSum_add_mul]
    obtain ⟨hu, hns⟩ := hW f List.mem_cons_self
    have hcol := freeColourings_congr (col := col) (st := st) (lab := lab) htab hdeg
    have hcol₂ := freeColourings_congr (col := col) (st := st) (lab := lab) htab₂ hdeg₂
    refine Eq.trans (Finset.sum_congr rfl fun z hz => congrArg₂ (· * ·)
      (StateSum.stepSum_one _ _ k hσ) ?_) (sum_freeStep_back hδ gp gn col st dim lab hdim
        a b
        hflip hcol hcol₂ hdeg₂ (by simpa [a, hf₀] using hns) (by simpa [a, hf₀] using hu a) hσ Φ)
    rw [← Nat.add_assoc (k + 1), sum_stepSum_add_mul]
    refine (Finset.sum_congr rfl fun y hy => congrArg _ (Finset.sum_congr rfl fun υ _ =>
      congrArg (· * Φ υ) (StateSum.stepSum_one _ _ _ hy))).trans ?_
    exact hsum z hz fun y => ∑ υ ∈ freeColourings w δ col st lab (k + 1 + l.length + 1),
      freeStep w gp gn dim (k + 1 + l.length) y υ * Φ υ

include hδ hdim in
/-- **The excursions at rest keep the free colourings**: their runs give back every function. -/
theorem sum_stepSum_staticFlips
    (hu : ∀ W ∈ staticWalks n, ∀ f ∈ W, ∀ a : Fin (bookFlips w).length,
      IsUndoneAt f gp gn col st dim (E a))
    {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} (hσ : σ ∈ freeColourings w δ col st lab 0)
    (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → K) :
    ∑ τ ∈ freeColourings w δ col st lab (staticFlips n).length,
      StateSum.stepSum (freeColourings w δ col st lab) (freeStep w gp gn dim) 0
        (staticFlips n).length σ τ * Φ τ = Φ σ := by
  classical
  have hwalks : ∀ (L : List (List (Flip (Vertex n) (4 * (n + 1))))) (k : ℕ),
      k ≤ (bookFlips w).length →
      (∀ W ∈ L, W ∈ staticWalks n) →
      (∀ m f, (L.flatMap fun W => W ++ W.reverse.map Flip.back)[m]? = some f →
        (bookFlips w)[k + m]? = some f) →
      ∀ σ ∈ freeColourings w δ col st lab k,
      ∀ Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → K,
        ∑ τ ∈ freeColourings w δ col st lab
            (k + (L.flatMap fun W => W ++ W.reverse.map Flip.back).length),
          StateSum.stepSum (freeColourings w δ col st lab) (freeStep w gp gn dim) k
              (L.flatMap fun W => W ++ W.reverse.map Flip.back).length σ τ * Φ τ = Φ σ := by
    intro L
    induction L with
    | nil => exact fun k _ _ _ σ hσ Φ => by simp [stepSum, hσ]
    | cons W L ih =>
      intro k hk hL hget σ hσ Φ
      simp only [List.flatMap_cons] at hget ⊢
      obtain ⟨hle, htab, hdeg, hsum⟩ := sum_stepSum_walk_back hδ gp gn col st dim lab hdim
        W k hk (fun m f hm => hget m f (by
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm).1]
          exact hm))
        fun f hf => ⟨hu W (hL W List.mem_cons_self) f hf,
          vertex_ne_slit_of_static W (hL W List.mem_cons_self) f hf⟩
      rw [List.length_append, ← Nat.add_assoc, sum_stepSum_add_mul]
      refine (Finset.sum_congr rfl fun z hz => congrArg _ ?_).trans (hsum σ hσ Φ)
      refine ih _ hle (fun W' hW' => hL W' (List.mem_cons_of_mem _ hW')) (fun m f hm => ?_) z hz Φ
      rw [Nat.add_assoc k]
      refine hget _ f ?_
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hm
  have := hwalks (staticWalks n) 0 (Nat.zero_le _) (fun _ hW => hW)
    (fun m f hm => by
      obtain ⟨hm', rfl⟩ := List.getElem?_eq_some_iff.1 hm
      rw [Nat.zero_add]
      exact (List.getElem?_append_left hm').trans hm) σ hσ Φ
  rw [Nat.zero_add] at this
  exact this

end Free

end FieldTheoryResults.HQFTRows
