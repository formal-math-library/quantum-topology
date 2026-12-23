/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookFlips

/-!
# A flip of an open book and its undoing

The weights of a flip undo each other when, summed over the label of the new diagonal and its two
states with the dimension of the label, the weights there and back give the identity on the label
and the states at the old diagonal, divided by its dimension.  Then two steps of an open book at a
flip and later at its undoing, with nothing changed between, give back the colours.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Flip.IsUndone`: weights that undo each other.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.sum_mul_sum_of_undone`: two sums that undo each other.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.sum_bookStep_back`: the two steps.
-/

open Set Function
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages
open StateSum (TetWeights)
open Model (Vertex)

namespace Stages.Flip

variable {V : Type*} {N : ℕ} (f : Flip V N) {G : Type*} [Mul G] {J I₀ K : Type*} [Field K]

/-- States at the four faces: two before the flip and two after it. -/
def faceStates {α : Type*} (s t i l : α) (j : Fin 4) : α :=
  if j = lowerFace f.order false then s
  else if j = lowerFace f.order true then t
  else if j = upperFace f.order false then i
  else l

theorem colours_eq_faceStates {α : Type*} (σ σ' : Fin N → α) :
    f.colours σ σ' = f.faceStates (σ (f.pair false)) (σ (f.pair true)) (σ' (f.pair false))
      (σ' (f.pair true)) :=
  rfl

theorem colours_back {α : Type*} (σ σ' : Fin N → α) :
    f.back.colours σ σ' = f.colours σ' σ := by
  funext j
  rcases eq_lowerFace_or_eq_upperFace f.order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [colours_lower, ← (f.back_faces b).2, colours_upper]
    rfl
  · rw [colours_upper, ← (f.back_faces b).1, colours_lower]
    rfl

/-- The old diagonal is the new one of the flip undone. -/
theorem back_order_ends : f.back.order 0 = f.order 1 ∧ f.back.order 2 = f.order 3 := by
  constructor <;> exact congrArg f.order (by decide)

/-- Away from the new diagonal the label given to it is not seen. -/
theorem faceSides_back_newLabels (e : Fin 4 → Fin 4 → J) (j x : J) (b : Bool) :
    faceSides (f.back.newLabels (f.newLabels e j) x) (lowerFace f.order b) =
      faceSides (f.back.newLabels e x) (lowerFace f.order b) := by
  funext m
  simp only [faceSides, newLabels, if_neg (f.lower_side_ne b m)]

/-- The old label put back leaves the two triangles before the flip. -/
theorem faceSides_back_self (e : Fin 4 → Fin 4 → J) (b : Bool) :
    faceSides (f.back.newLabels e (e (min (f.order 1) (f.order 3)) (max (f.order 1) (f.order 3))))
        (lowerFace f.order b) = faceSides e (lowerFace f.order b) := by
  funext m
  have hlt := Fin.strictMono_succAbove (lowerFace f.order b)
    (Fin.strictMono_succAbove m Fin.zero_lt_one)
  simp only [faceSides, newLabels, f.back_order_ends.1, f.back_order_ends.2]
  split_ifs with h
  · rcases Sym2.eq_iff.1 h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] at hlt ⊢
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
  · rfl

variable (gp gn : TetWeights K J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀)
  (dim : J → K)

open scoped Classical in
/-- **The weights of a flip and of the flip undone** give the identity at the old diagonal, for
all labels of degrees that multiply along the triangles. -/
def IsUndone : Prop :=
  ∀ g : Fin 4 → Fin 4 → G, (∀ a b c, a < b → b < c → g a c = g b c * g a b) →
    ∀ e : Fin 4 → Fin 4 → J,
      (∀ a b, a < b → s(a, b) ≠ s(f.order 0, f.order 2) → e a b ∈ col (g a b)) →
      ∀ x ∈ col (g (min (f.order 1) (f.order 3)) (max (f.order 1) (f.order 3))),
      ∀ (s t s' t' : I₀),
        (fun z : Fin 3 → J => s ∈ st (z 0) (z 1) (z 2)) (faceSides e (lowerFace f.order false)) →
        (fun z : Fin 3 → J => t ∈ st (z 0) (z 1) (z 2)) (faceSides e (lowerFace f.order true)) →
        (fun z : Fin 3 → J => s' ∈ st (z 0) (z 1) (z 2))
          (faceSides (f.back.newLabels e x) (lowerFace f.order false)) →
        (fun z : Fin 3 → J => t' ∈ st (z 0) (z 1) (z 2))
          (faceSides (f.back.newLabels e x) (lowerFace f.order true)) →
        ∑ j ∈ col (g (min (f.order 0) (f.order 2)) (max (f.order 0) (f.order 2))), dim j *
            ∑ i ∈ (fun z : Fin 3 → J => st (z 0) (z 1) (z 2))
              (faceSides (f.newLabels e j) (upperFace f.order false)),
            ∑ l ∈ (fun z : Fin 3 → J => st (z 0) (z 1) (z 2))
              (faceSides (f.newLabels e j) (upperFace f.order true)),
              f.edgeWeight gp gn (f.newLabels e j) (f.faceStates s t i l) *
                f.back.edgeWeight gp gn (f.back.newLabels (f.newLabels e j) x)
                  (f.faceStates s' t' i l) =
          if x = e (min (f.order 1) (f.order 3)) (max (f.order 1) (f.order 3)) ∧ s' = s ∧ t' = t
          then (dim x)⁻¹ else 0

end Stages.Flip

namespace Stages

open scoped Classical in
/-- **Two sums with weights that undo each other** leave the value at the first label and
states. -/
theorem sum_mul_sum_of_undone {K J I₀ : Type*} [Field K] {A X : Finset J} (dim : J → K)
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
        rw [Finset.sum_congr rfl fun x hx => congrArg (dim x * ·) (Finset.sum_congr rfl fun s' hs' =>
          Finset.sum_congr rfl fun t' ht' => congrArg (· * Φ x s' t') (h x hx s' hs' t' ht')),
          Finset.sum_eq_single_of_mem x₀ hx fun x _ hne => by simp [hne],
          Finset.sum_eq_single_of_mem s hs fun s' _ hne => by simp [hne],
          Finset.sum_eq_single_of_mem t ht fun t' _ hne => by simp [hne]]
        simp [← mul_assoc, mul_inv_cancel₀ hdim]

end Stages

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t₀ : Fin n → G}
  {d₀ : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {g : C(M, X)}
  (P : Presentation φ w t₀ d₀ o g) [T2Space M] {C : Fin (bookLayering w).flips → Set (page n)}
  {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) {B : Set M} (hB : B = ∅)
  (ρ : PathDegree M G) {K : Type*} [Field K] {I I₀ : Type*} (gp gn : TetWeights K I I₀)
  (col : G → Finset I) (st : I → I → I → Finset I₀) (dim : I → K)
  (β : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → I)

include hB in
/-- A label on the binding has the degree of every edge of the system there. -/
theorem colourDeg_bindingCentre (z : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool)) :
    colourDeg ρ (((bookLayering w).withHeights hh).system P.isBookMap_bookMap)
      ((P.bindingCentre ∘ classEdge w) z) = (P.bindingDegree ρ (classEdge w z))⁻¹ := by
  obtain ⟨s, a, b, hab, e, hd⟩ := P.exists_system_edge hh hB ρ (classEdge w z)
  rw [comp_apply, ← e, ← hd]
  exact congrArg (·⁻¹) (ρ.centreValue_eq id (P.isGlued_system hh hB) hab)

include hB in
/-- **The labels allowed at a side have its degree.** -/
theorem sideColours_subset
    (hβ : ∀ z, β z ∈ col (P.bindingDegree ρ (classEdge w z))⁻¹) (k : ℕ) (i : Fin (4 * (n + 1)))
    (m : Fin 3) :
    P.sideColours hh ρ col β k i m ⊆
      col (colourDeg ρ (((bookLayering w).withHeights hh).system P.isBookMap_bookMap)
        (((bookLayering w).withHeights hh).sideMiddle P.isBookMap_bookMap k i m)) := by
  set L := (bookLayering w).withHeights hh
  by_cases hz : ∃ z, (P.bindingCentre ∘ classEdge w) z = L.sideMiddle P.isBookMap_bookMap k i m
  · obtain ⟨z, hz⟩ := hz
    rw [sideColours, ← hz, fixColours_apply P.injective_bindingCentre_classEdge,
      Finset.singleton_subset_iff, P.colourDeg_bindingCentre hh hB]
    exact hβ z
  · rw [sideColours, fixColours_of_notMem _ _ (not_exists.1 hz)]

include hB in
/-- The new diagonal has the degree of that edge of the tetrahedron. -/
theorem diagColours_eq (k : Fin (bookFlips w).length) :
    P.diagColours hh ρ col k = col (P.flipDegree hh ρ k
      (max ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))
      (min ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))) := by
  set L := (bookLayering w).withHeights hh
  set f := (bookFlips w)[k.val]
  have hd : L.diagCentre P.isBookMap_bookMap k =
      (L.system P.isBookMap_bookMap).edgeCentre k (min (f.order 0) (f.order 2))
        (max (f.order 0) (f.order 2)) := by
    rcases le_total (f.order 0) (f.order 2) with h | h
    · rw [min_eq_left h, max_eq_right h]
      rfl
    · rw [min_eq_right h, max_eq_left h]
      exact congrArg (L.cellMap P.isBookMap_bookMap k) (edgeMiddle_comm _ _)
  unfold diagColours flipDegree
  rw [hd]
  exact congrArg col (colourDeg_edgeCentre ρ _ (fun y y' e => P.isGlued_system hh hB y y' e)
    (min_lt_max.2 (f.order.injective.ne (by decide))))

include hB in
/-- **The five edges before a flip** have one label each, of their degree. -/
theorem exists_edgeLabels (hβ : ∀ z, β z ∈ col (P.bindingDegree ρ (classEdge w z))⁻¹)
    (k : Fin (bookFlips w).length)
    (hns : ∀ l, s((bookFlips w)[k.val].vertex ((bookFlips w)[k.val].order 1),
        (bookFlips w)[k.val].vertex ((bookFlips w)[k.val].order 3)) ≠
      s(Vertex.leftEnd l, Vertex.rightEnd l))
    {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} (hσ : σ ∈ P.bookColourings hh ρ col st β k) :
    ∃ e : Fin 4 → Fin 4 → I,
      (∀ b, (σ ((bookFlips w)[k.val].pair b)).1 =
        faceSides e (lowerFace (bookFlips w)[k.val].order b)) ∧
      ∀ a b, a < b → s(a, b) ≠ s((bookFlips w)[k.val].order 0, (bookFlips w)[k.val].order 2) →
        e a b ∈ col (P.flipDegree hh ρ k b a) := by
  classical
  set L := (bookLayering w).withHeights hh with hL
  set f := (bookFlips w)[k.val] with hf
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  obtain ⟨hσ₁, hσ₂⟩ := (P.mem_bookColourings hh ρ col st β).1 hσ
  simp only [P.mem_stageColours hh ρ col st β] at hσ₁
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
  refine ⟨e, hlow, ?_⟩
  have hlt : ∀ (j : Fin 4) (m : Fin 3), j.succAbove (m.succAbove 0) < j.succAbove (m.succAbove 1) :=
    fun j m => Fin.strictMono_succAbove _ (Fin.strictMono_succAbove m Fin.zero_lt_one)
  intro a b hab hd
  obtain ⟨c, m, rfl, rfl⟩ := f.exists_lower_side hab hd
  rw [← he _ _ c m rfl]
  have := P.sideColours_subset hh hB ρ col β hβ k (f.pair c) m ((hσ₁ (f.pair c)).1 m)
  rw [show L.sideMiddle P.isBookMap_bookMap k (f.pair c) m =
      (L.system P.isBookMap_bookMap).edgeCentre k _ _ from
      L.sideMiddle_lowerFace P.isBookMap_bookMap k c m] at this
  exact Eq.mp (congrArg (fun q => (σ (f.pair c)).1 m ∈ col q) (colourDeg_edgeCentre ρ _
    (fun y y' e => P.isGlued_system hh hB y y' e) (hlt _ _))) this

include hB in
/-- **The diagonal of the flip undone** has the degree of the old one. -/
theorem diagColours_back (k k' : Fin (bookFlips w).length)
    (hflip : (bookFlips w)[k'.val] = (bookFlips w)[k.val].back)
    (hdeg : P.bookDegree hh ρ (k' + 1) = P.bookDegree hh ρ k) :
    P.diagColours hh ρ col k' = col (P.flipDegree hh ρ k
      (max ((bookFlips w)[k.val].order 1) ((bookFlips w)[k.val].order 3))
      (min ((bookFlips w)[k.val].order 1) ((bookFlips w)[k.val].order 3))) := by
  set L := (bookLayering w).withHeights hh
  set f := (bookFlips w)[k.val]
  obtain ⟨m, hm⟩ := f.back.exists_upper_diag false
  have hm' := hm
  rw [(f.back_faces false).2, f.back_order_ends.1, f.back_order_ends.2] at hm'
  rw [← hflip] at hm
  rw [diagColours, ← L.sideMiddle_upperDiag P.isBookMap_bookMap k' hm,
    Layering.colourDeg_sideMiddle L P.isBookMap_bookMap ρ
      (fun y y' e => P.isGlued_system hh hB y y' e) k'.isLt]
  show col (P.bookDegree hh ρ (k' + 1) ((bookFlips w)[k'.val].pair false) _ _) = _
  rw [hflip, hdeg]
  show col (P.bookDegree hh ρ k (f.pair false) _ _) = _
  rw [(P.isFlipDegree_bookDegree hh ρ k).lower false]
  refine congrArg col ?_
  have hlt := Fin.strictMono_succAbove (lowerFace f.order false)
    (Fin.strictMono_succAbove m Fin.zero_lt_one)
  rcases Sym2.eq_iff.1 hm' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] at hlt ⊢
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
  · rw [min_eq_right hlt.le, max_eq_left hlt.le]

/-- **The step at the flip undone** after the step at the flip. -/
theorem sum_bookStep_after (k k' : Fin (bookFlips w).length)
    {f : Flip (Vertex n) (4 * (n + 1))} (hf : (bookFlips w)[k.val] = f)
    (hflip : (bookFlips w)[k'.val] = f.back)
    (hcol : P.bookColourings hh ρ col st β k' = P.bookColourings hh ρ col st β (k + 1))
    {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} (hσ : σ ∈ P.bookColourings hh ρ col st β k)
    (e : Fin 4 → Fin 4 → I) (hlow : ∀ b, (σ (f.pair b)).1 =
      faceSides e (lowerFace f.order b))
    (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → K) {j : I}
    (hj : j ∈ P.diagColours hh ρ col k) {i l : I₀}
    (hi : i ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
      (f.newLabels e j) (upperFace f.order false)))
    (hl : l ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
      (f.newLabels e j) (upperFace f.order true))) :
    ∑ υ ∈ P.bookColourings hh ρ col st β (k' + 1), bookStep hh gp gn dim k'
        (update (update σ (f.pair false)
            (faceSides (f.newLabels e j)
              (upperFace f.order false), i))
          (f.pair true)
            (faceSides (f.newLabels e j)
              (upperFace f.order true), l)) υ * Φ υ =
      ∑ x ∈ P.diagColours hh ρ col k', dim x *
        ∑ s' ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
            (f.back.newLabels e x) (lowerFace f.order false)),
        ∑ t' ∈ (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides
            (f.back.newLabels e x) (lowerFace f.order true)),
          f.back.edgeWeight gp gn
              (f.back.newLabels (f.newLabels e j) x)
              (f.faceStates s' t' i l) *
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
  have hτmem := P.update_mem_bookColourings hh ρ col st β k hσ e hlow hj hi hl
  rw [← hτ, ← hcol] at hτmem
  have hp : ∀ b, τ (f.pair b) =
      (faceSides (f.newLabels e j) (upperFace f.order b), bif b then l else i) := by
    intro b
    cases b <;> simp [hτ, hv.pair_ne]
  have hs := P.sum_bookStep_smul hh ρ gp gn col st dim β k' hτmem (f.newLabels e j)
    (fun b => by
      rw [hflip, (f.back_faces b).1]
      exact congrArg Prod.fst (hp b)) Φ
  simp only [smul_eq_mul] at hs
  refine hs.trans (Finset.sum_congr rfl fun x _ => congrArg _ ?_)
  rw [hflip, (f.back_faces false).2, (f.back_faces true).2, f.faceSides_back_newLabels e j x false,
    f.faceSides_back_newLabels e j x true]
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
  rw [show f.back.pair = f.pair from rfl, hupd, f.colours_back, f.colours_eq_faceStates]
  refine congrArg (· * Φ υ) (congrArg _ ?_)
  have e₁ : ∀ b, (υ (f.pair b)).2 = bif b then t' else s' := fun b => by
    cases b <;> simp [hυ, hv.pair_ne]
  simp only [comp_apply, e₁, hp]
  rfl

include hB in
/-- **A flip and, after nothing has changed, the flip undone** give back the colours. -/
theorem sum_bookStep_back (hβ : ∀ z, β z ∈ col (P.bindingDegree ρ (classEdge w z))⁻¹)
    (hdim : ∀ j, dim j ≠ 0) (k k' : Fin (bookFlips w).length)
    (hflip : (bookFlips w)[k'.val] = (bookFlips w)[k.val].back)
    (hcol : P.bookColourings hh ρ col st β k' = P.bookColourings hh ρ col st β (k + 1))
    (hcol' : P.bookColourings hh ρ col st β (k' + 1) = P.bookColourings hh ρ col st β k)
    (hdeg : P.bookDegree hh ρ (k' + 1) = P.bookDegree hh ρ k)
    (hns : ∀ l, s((bookFlips w)[k.val].vertex ((bookFlips w)[k.val].order 1),
        (bookFlips w)[k.val].vertex ((bookFlips w)[k.val].order 3)) ≠
      s(Vertex.leftEnd l, Vertex.rightEnd l))
    (hu : (bookFlips w)[k.val].IsUndone gp gn col st dim)
    {σ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀} (hσ : σ ∈ P.bookColourings hh ρ col st β k)
    (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → K) :
    ∑ τ ∈ P.bookColourings hh ρ col st β (k + 1), bookStep hh gp gn dim k σ τ *
        ∑ υ ∈ P.bookColourings hh ρ col st β (k' + 1), bookStep hh gp gn dim k' τ υ * Φ υ =
      Φ σ := by
  classical
  set f := (bookFlips w)[k.val] with hf
  have hv : f.Valid (bookTable w k) := (bookSchedule w).valid k.isLt
  obtain ⟨e, hlow, hmem⟩ := P.exists_edgeLabels hh hB ρ col st β hβ k hns hσ
  have hσst : ∀ b, (σ (f.pair b)).2 ∈
      (fun z : Fin 3 → I => st (z 0) (z 1) (z 2)) (faceSides e (lowerFace f.order b)) := fun b => by
    rw [← hlow b]
    exact ((P.mem_stageColours hh ρ col st β).1
      (((P.mem_bookColourings hh ρ col st β).1 hσ).1 _)).2
  have hs1 := P.sum_bookStep_smul hh ρ gp gn col st dim β k hσ e hlow
    fun τ => ∑ υ ∈ P.bookColourings hh ρ col st β (k' + 1), bookStep hh gp gn dim k' τ υ * Φ υ
  simp only [smul_eq_mul] at hs1
  refine hs1.trans ((Finset.sum_congr rfl fun j hj => congrArg _ (Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun l hl => congrArg₂ (· * ·)
      (congrArg (f.edgeWeight gp gn (f.newLabels e j))
        ((f.colours_eq_faceStates _ _).trans (show _ = f.faceStates (σ (f.pair false)).2
          (σ (f.pair true)).2 i l by
            simp only [comp_apply]
            rw [update_self, update_of_ne hv.pair_ne, update_self])))
      (P.sum_bookStep_after hh ρ gp gn col st dim β k k' rfl hflip hcol hσ e hlow Φ hj hi hl))).trans ?_)
  set x₀ := e (min (f.order 1) (f.order 3)) (max (f.order 1) (f.order 3)) with hx₀
  have hself := f.faceSides_back_self e
  have hx₀mem : x₀ ∈ P.diagColours hh ρ col k' := by
    obtain ⟨m, hm⟩ := f.back.exists_upper_diag false
    have hm' := hm
    rw [← hflip] at hm'
    rw [← P.sideColours_upperDiag hh ρ col β k' hm']
    have h := ((P.mem_stageColours hh ρ col st β).1
      (((P.mem_bookColourings hh ρ col st β).1 (hcol'.symm ▸ hσ)).1
        ((bookFlips w)[k'.val].pair false))).1 m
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
  · rw [P.diagColours_eq hh hB]
    exact hu (fun a b => P.flipDegree hh ρ k b a)
      (fun a b c _ _ => (P.isFlipDegree_bookDegree hh ρ k).trans c b a) e hmem x
      (P.diagColours_back hh hB ρ col k k' hflip hdeg ▸ hx) _ _ s' t' (hσst false) (hσst true)
      hs' ht'
  · simp only [update_apply]
    split_ifs with h₁ h₂
    · rw [h₁]
      exact Prod.ext ((hself true).trans (hlow true).symm) rfl
    · rw [h₂]
      exact Prod.ext ((hself false).trans (hlow false).symm) rfl
    · rfl

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
