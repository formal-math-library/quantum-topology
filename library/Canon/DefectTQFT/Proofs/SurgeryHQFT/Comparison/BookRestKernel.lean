/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.FlipUndone

/-!
# The excursions at rest keep the colours

An excursion at rest makes flips and undoes them in the reversed order, so that between a flip
and its undoing the table and the degrees come back.  If the weights of each flip undo each
other, the operator of the excursions at rest is the identity on the colourings of the row.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.vertex_ne_slit_of_static`: no diagonal removed at rest
  is a slit.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.sum_stepSum_walk_back`: a walk there and back.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.sum_restKernel_mul`: the operator at rest.
-/

open Set Function
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages
open StateSum (TetWeights stepSum)
open Model (Vertex)

/-- The diagonal removed by a flip at rest is no slit. -/
theorem Stages.vertex_ne_slit_of_static : ∀ {n : ℕ}, ∀ E ∈ staticWalks n, ∀ f ∈ E,
    ∀ l : Fin n, s(Flip.vertex f (f.order 1), Flip.vertex f (f.order 3)) ≠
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

omit [T2Space M] in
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

variable (hβ : ∀ z, β z ∈ col (P.bindingDegree ρ (classEdge w z))⁻¹) (hdim : ∀ j, dim j ≠ 0)

include hB hβ hdim in
/-- **A walk there and back** gives back table, degrees and colours. -/
theorem sum_stepSum_walk_back : ∀ (W : List (Flip (Vertex n) (4 * (n + 1)))) (k : ℕ),
    k ≤ (bookFlips w).length →
    (∀ m f, (W ++ W.reverse.map Flip.back)[m]? = some f → (bookFlips w)[k + m]? = some f) →
    (∀ f ∈ W, f.IsUndone gp gn col st dim ∧ ∀ l, s(f.vertex (f.order 1), f.vertex (f.order 3)) ≠
      s(Vertex.leftEnd l, Vertex.rightEnd l)) →
    let q := k + (W ++ W.reverse.map Flip.back).length
    q ≤ (bookFlips w).length ∧ bookTable w q = bookTable w k ∧
      P.bookDegree hh ρ q = P.bookDegree hh ρ k ∧
      ∀ σ ∈ P.bookColourings hh ρ col st β k, ∀ Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → K,
        ∑ τ ∈ P.bookColourings hh ρ col st β q,
          stepSum (P.bookColourings hh ρ col st β) (bookStep hh gp gn dim) k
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
    have hdeg₂ : P.bookDegree hh ρ (k + 1 + l.length + 1) = P.bookDegree hh ρ k := by
      have h₀ := P.isFlipDegree_bookDegree hh ρ a
      have h₁ := P.isFlipDegree_bookDegree hh ρ b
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
    have hcol := P.bookColourings_congr hh hB ρ col st β (Nat.succ_le_of_lt hk₀) hle htab hdeg
    have hcol₂ := P.bookColourings_congr hh hB ρ col st β (Nat.le_of_lt hk₀)
      (Nat.succ_le_of_lt hk₁) htab₂ hdeg₂
    refine Eq.trans (Finset.sum_congr rfl fun z hz => congrArg₂ (· * ·)
      (StateSum.stepSum_one _ _ k hσ) ?_) (P.sum_bookStep_back hh hB ρ gp gn col st dim β hβ hdim a b
        hflip hcol hcol₂ hdeg₂ (by simpa [a, hf₀] using hns) (by simpa [a, hf₀] using hu) hσ Φ)
    rw [← Nat.add_assoc (k + 1), sum_stepSum_add_mul]
    refine (Finset.sum_congr rfl fun y hy => congrArg _ (Finset.sum_congr rfl fun υ _ =>
      congrArg (· * Φ υ) (StateSum.stepSum_one _ _ _ hy))).trans ?_
    exact hsum z hz fun y => ∑ υ ∈ P.bookColourings hh ρ col st β (k + 1 + l.length + 1),
      bookStep hh gp gn dim (k + 1 + l.length) y υ * Φ υ

include hB hβ hdim in
/-- **The excursions at rest keep the colourings of the row**: their operator is the identity. -/
theorem sum_restKernel_mul
    (hu : ∀ W ∈ staticWalks n, ∀ f ∈ W, f.IsUndone gp gn col st dim)
    {σ : Index n → (Fin 3 → I) × I₀} (hσ : σ ∈ P.rowColourings hh ρ col st β 0)
    (Φ : (Index n → (Fin 3 → I) × I₀) → K) :
    ∑ τ ∈ P.rowColourings hh ρ col st β 0, P.restKernel hh ρ gp gn col st dim β σ τ * Φ τ =
      Φ σ := by
  classical
  have hwalks : ∀ (L : List (List (Flip (Vertex n) (4 * (n + 1))))) (k : ℕ),
      k ≤ (bookFlips w).length →
      (∀ W ∈ L, W ∈ staticWalks n) →
      (∀ m f, (L.flatMap fun W => W ++ W.reverse.map Flip.back)[m]? = some f →
        (bookFlips w)[k + m]? = some f) →
      ∀ σ ∈ P.bookColourings hh ρ col st β k,
      ∀ Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → K,
        ∑ τ ∈ P.bookColourings hh ρ col st β
            (k + (L.flatMap fun W => W ++ W.reverse.map Flip.back).length),
          stepSum (P.bookColourings hh ρ col st β) (bookStep hh gp gn dim) k
              (L.flatMap fun W => W ++ W.reverse.map Flip.back).length σ τ * Φ τ = Φ σ := by
    intro L
    induction L with
    | nil => exact fun k _ _ _ σ hσ Φ => by simp [stepSum, hσ]
    | cons W L ih =>
      intro k hk hL hget σ hσ Φ
      simp only [List.flatMap_cons] at hget ⊢
      obtain ⟨hle, htab, hdeg, hsum⟩ := P.sum_stepSum_walk_back hh hB ρ gp gn col st dim β hβ hdim
        W k hk (fun m f hm => hget m f (by
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm).1]
          exact hm))
        fun f hf => ⟨hu W (hL W List.mem_cons_self) f hf,
          vertex_ne_slit_of_static W (hL W List.mem_cons_self) f hf⟩
      have hcol := P.bookColourings_congr hh hB ρ col st β hk hle htab hdeg
      rw [List.length_append, ← Nat.add_assoc, sum_stepSum_add_mul]
      refine (Finset.sum_congr rfl fun z hz => congrArg _ ?_).trans (hsum σ hσ Φ)
      refine ih _ hle (fun W' hW' => hL W' (List.mem_cons_of_mem _ hW')) (fun m f hm => ?_) z hz Φ
      rw [Nat.add_assoc k]
      refine hget _ f ?_
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hm
  have hlen : letterStart n 0 = (staticFlips n).length := by simp [letterStart]
  set e : (Index n → (Fin 3 → I) × I₀) ≃ (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) :=
    (rowPlace w 0).arrowCongr (Equiv.refl _)
  have hmap : ∀ τ, τ ∈ P.rowColourings hh ρ col st β 0 ↔
      e τ ∈ P.bookColourings hh ρ col st β (staticFlips n).length := fun τ => by
    rw [← hlen]
    exact (P.mem_rowColourings_iff hh ρ col st β (Nat.zero_le _)).symm
  have hσ₀ : e σ ∈ P.bookColourings hh ρ col st β 0 := by
    rw [← P.bookColourings_rest hh hB ρ col st β]
    exact (hmap σ).1 hσ
  refine Eq.trans ?_ ((hwalks (staticWalks n) 0 (Nat.zero_le _) (fun _ hW => hW)
    (fun m f hm => by
      obtain ⟨hm', rfl⟩ := List.getElem?_eq_some_iff.1 hm
      rw [Nat.zero_add]
      exact (List.getElem?_append_left hm').trans hm) _ hσ₀ (Φ ∘ e.symm)).trans (congrArg Φ (e.symm_apply_apply σ)))
  rw [Nat.zero_add]
  exact Finset.sum_equiv e hmap fun τ _ => by
    show _ * Φ τ = _ * Φ (e.symm (e τ))
    rw [e.symm_apply_apply]
    rfl

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
