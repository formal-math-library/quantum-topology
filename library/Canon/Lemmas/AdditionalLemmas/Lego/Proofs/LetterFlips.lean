/-
Half twists and rotations commute.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.WordLabels

/-!
# Half twists and rotations

The labels of a half twist or a twist of two neighbouring holes and of a rotation commute, if the holes
form a node before and after the rotation.

## Main results

* `AdditionalLemmas.Lego.IsFlip.letter_comm`
-/

open scoped Manifold ContDiff Topology
open Metric Set BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings
  BordismPresentation.FlagWalks Surface
open FreeGroup (of)

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k s p q r g n i i' : ℕ} {Ψ : ℂ → S} {t t' : Bracketing Unit} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}

/-- Nodes of two letters which stay are apart from the rotation. -/
theorem IsFlip.disjoint_pair (h : IsFlip k t t' s p q r) (hi : (i, 1, 1) ∈ pieces 0 t)
    (hi' : (i, 1, 1) ∈ pieces 0 t') :
    Disjoint (ball (nodeCentre k i 2) (nodeRadius 2)) (fourRegion k s p q r) := by
  obtain ⟨hp, hq, hr, -⟩ := h.one_le
  have hik := (mem_pieces hi).2.2.2
  rw [h.size_eq] at hik
  have hd := disjoint_nodeClosure_fourRegion (k := k) h.upper h.lower hi
    (fun e => by simp only [Prod.mk.injEq] at e; omega) fun e => by
      rcases (h.mem_iff _).1 hi' with e' | e' | ⟨-, -, e'⟩
      · simp only [Prod.mk.injEq] at e'
        omega
      · simp only [Prod.mk.injEq] at e e'
        omega
      · exact e' e
  refine disjoint_left.2 fun z hz hz' => disjoint_left.1 hd (nodeRegion_subset_nodeClosure ?_) hz'
  rw [nodeRegion_eq_blockRegion (by simp only at hik; omega)]
  exact ⟨hz, fourRegion_subset_modelRegion h.size_eq h.upper h.lower hz'⟩

/-- **Nodes which stay.** -/
theorem IsFlip.letter_comm_of_mem (h : IsFlip k t t' s p q r) (hm : SimpleMoves) (hθ : IsFlat θ)
    (hS : IsOfType S g n 0) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (hik : i + 2 ≤ k)
    (hi : (i, 1, 1) ∈ pieces 0 t) (hi' : (i, 1, 1) ∈ pieces 0 t') (a : Fin (2 - 1) ⊕ Fin 2) :
    θ (cls (treeStd hΨ hk h.size_eq)) (cls (wordStd hΨ hk (blockWord hik (of a)) h.size_eq)) *
        θ (cls (wordStd hΨ hk (blockWord hik (of a)) h.size_eq))
          (cls (wordStd hΨ hk (blockWord hik (of a)) h.size_eq')) =
      θ (cls (treeStd hΨ hk h.size_eq)) (cls (treeStd hΨ hk h.size_eq')) *
        θ (cls (treeStd hΨ hk h.size_eq'))
          (cls (wordStd hΨ hk (blockWord hik (of a)) h.size_eq')) := by
  have hw := hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk (blockWord hik (of a)))
  have hf : ∀ z ∉ ball (nodeCentre k i 2) (nodeRadius 2),
      wordHomeo k (blockWord hik (of a)) z = z :=
    fun z hz => wordHomeo_blockWord_of_notMem le_rfl hik (of a) hz
  have hd := h.disjoint_pair hi hi'
  have hreg : (Ψ ∘ wordHomeo k (blockWord hik (of a))) '' fourRegion k s p q r =
      Ψ '' fourRegion k s p q r :=
    image_congr fun z hz => congrArg Ψ (hf z (disjoint_right.1 hd hz))
  have hsub := (fourRegion_subset_modelRegion h.size_eq h.upper h.lower).trans
    modelRegion_subset_modelDisc
  have hpair := (nodeRegion_subset_modelRegion h.size_eq hi).trans modelRegion_subset_modelDisc
  have hβ : Marking.AgreeOutside (Ψ '' fourRegion k s p q r)
      (wordStd hΨ hk (blockWord hik (of a)) h.size_eq).1
      (wordStd hΨ hk (blockWord hik (of a)) h.size_eq').1 :=
    hreg ▸ h.agreeOutside_treeStd hw hk
  have hβ' : Joins θ (Ψ '' fourRegion k s p q r) (wordStd hΨ hk (blockWord hik (of a)) h.size_eq)
      (wordStd hΨ hk (blockWord hik (of a)) h.size_eq') _ := hreg ▸ h.joins hθ hw hk
  have hd' : Disjoint (Ψ '' nodeRegion k (i, 1, 1)) (Ψ '' fourRegion k s p q r) :=
    (hd.mono_left (nodeRegion_subset_ball (x := (i, 1, 1)))).image hΨ.injOn hpair hsub
  exact Joins.square hm hθ hS (.inl (isPants_node hΨ hk h.size_eq hi).isOfType) (h.isMovePiece hΨ hk)
    hd' (agreeOutside_wordPair hΨ hk h.size_eq hi hik (of a))
    (agreeOutside_wordPair hΨ hk h.size_eq' hi' hik (of a))
    (h.agreeOutside_treeStd hΨ hk) hβ
    (joins_letter hθ hS hΨ hk h.size_eq hi hik a) (joins_letter hθ hS hΨ hk h.size_eq' hi' hik a)
    (h.joins hθ hΨ hk) hβ'

/-- **Half twists and rotations commute.** -/
theorem IsFlip.letter_comm (h : IsFlip k t t' s p q r) (hm : SimpleMoves) (hθ : IsFlat θ)
    (hS : IsOfType S g n 0) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (hik : i + 2 ≤ k) (hik' : i' + 2 ≤ k)
    (hi : (i, 1, 1) ∈ pieces 0 t) (hi' : (i', 1, 1) ∈ pieces 0 t') {a a' : Fin (2 - 1) ⊕ Fin 2}
    {w : FreeGroup (Fin (k - 1) ⊕ Fin k)} (ha : blockWord hik (of a) = w)
    (ha' : blockWord hik' (of a') = w) :
    θ (cls (treeStd hΨ hk h.size_eq)) (cls (wordStd hΨ hk w h.size_eq)) *
        θ (cls (wordStd hΨ hk w h.size_eq)) (cls (wordStd hΨ hk w h.size_eq')) =
      θ (cls (treeStd hΨ hk h.size_eq)) (cls (treeStd hΨ hk h.size_eq')) *
        θ (cls (treeStd hΨ hk h.size_eq')) (cls (wordStd hΨ hk w h.size_eq')) := by
  by_cases h1 : (i, 1, 1) ∈ pieces 0 t'
  · subst ha
    exact h.letter_comm_of_mem hm hθ hS hΨ hk hik hi h1 a
  by_cases h2 : (i', 1, 1) ∈ pieces 0 t
  · subst ha'
    exact h.letter_comm_of_mem hm hθ hS hΨ hk hik' h2 hi' a'
  obtain ⟨hp, hq, hr, hs⟩ := h.one_le
  have e1 : s = i ∧ p = 1 ∧ q = 1 := by
    by_contra hne
    refine h1 ((h.mem_iff _).2 (.inr (.inr ⟨hi, fun e => ?_, fun e => ?_⟩))) <;>
      simp only [Prod.mk.injEq] at e <;> omega
  obtain ⟨rfl, rfl, rfl⟩ := e1
  have e2 : i' = s + 1 ∧ r = 1 := by
    rcases (h.mem_iff _).1 hi' with e | e | e
    · simp only [Prod.mk.injEq] at e
      omega
    · simp only [Prod.mk.injEq] at e
      omega
    · exact absurd e.1 h2
  obtain ⟨rfl, rfl⟩ := e2
  have hw := hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk w)
  have hreg : (Ψ ∘ wordHomeo k w) '' fourRegion k s 1 1 1 = Ψ '' fourRegion k s 1 1 1 := by
    rw [image_comp, fourRegion_eq_blockRegion hs, image_blockRegion (isModelHomeo_wordHomeo hk _)]
    intro z hz
    rw [← ha]
    exact wordHomeo_blockWord_of_notMem le_rfl hik _
      fun h => hz (ball_node_subset (by norm_num) le_rfl (by omega) h)
  have hα := (joins_letter hθ hS hΨ hk h.size_eq hi hik a).mono (image_mono h.nodeRegion_subset.2)
  have hα' := (joins_letter hθ hS hΨ hk h.size_eq' hi' hik' a').mono
    (image_mono h.subset_fourRegion.2.1)
  have hβ' : Joins θ (Ψ '' fourRegion k s 1 1 1) (wordStd hΨ hk w h.size_eq)
      (wordStd hΨ hk w h.size_eq') _ := hreg ▸ h.joins hθ hw hk
  rw [ha] at hα
  rw [ha'] at hα'
  have hβ := h.joins hθ hΨ hk
  exact (hα.trans hβ').unique hm hθ hS (h.isMovePiece hΨ hk)
    ((hα.trans hβ').agreeOutside hS (h.agreeOutside_treeStd hΨ hk).1) (hβ.trans hα')

/-- **Half twists and twists of disjoint nodes commute.** -/
theorem IsPotential.comm {hΨ : IsParam X k Ψ} {hk : 2 ≤ k}
    {F : FreeGroup (Fin (k - 1) ⊕ Fin k) → ∀ t : Bracketing Unit, size t = k → Γ}
    (hF : IsPotential hΨ hk θ F) (hm : SimpleMoves) (hθ : IsFlat θ) (hS : IsOfType S g n 0)
    (ht : size t = k) {j : ℕ} (hij : i + 2 ≤ j) (hi : i + 2 ≤ k) (hj : j + 2 ≤ k)
    (hit : (i, 1, 1) ∈ pieces 0 t) (hjt : (j, 1, 1) ∈ pieces 0 t)
    (x y : FreeGroup (Fin (2 - 1) ⊕ Fin 2)) (v : FreeGroup (Fin (k - 1) ⊕ Fin k)) :
    F (v * blockWord hi x * blockWord hj y) t ht = F (v * blockWord hj y * blockWord hi x) t ht := by
  have hc : Commute (wordHomeo k (blockWord hi x)) (wordHomeo k (blockWord hj y)) :=
    commute_of_fixed (a := nodeCentre k i 2) (b := nodeCentre k j 2) (r := nodeRadius 2)
      (s := nodeRadius 2) (by
        have := nodeRadius_add_le (k := k) (m := 2) (m' := 2) hij
        norm_num at this ⊢
        linarith)
      (fun z hz => wordHomeo_blockWord_of_notMem le_rfl hi x (by simpa [dist_eq_norm] using hz))
      fun z hz => wordHomeo_blockWord_of_notMem le_rfl hj y (by simpa [dist_eq_norm] using hz)
  have e : wordStd hΨ hk (v * blockWord hi x * blockWord hj y) ht =
      wordStd hΨ hk (v * blockWord hj y * blockWord hi x) ht :=
    treeStd_congr _ _ _ _ (by simp only [map_mul, mul_assoc, hc.eq])
  have hd : Disjoint (closedBall (nodeCentre k i 2) (nodeRadius 2))
      (closedBall (nodeCentre k j 2) (nodeRadius 2)) := disjoint_closedBall_node (by norm_num) hij
  have hsub (i) : nodeRegion k (i, 1, 1) ⊆ closedBall (nodeCentre k i 2) (nodeRadius 2) :=
    (nodeRegion_subset_ball (x := (i, 1, 1))).trans ball_subset_closedBall
  have reg {i j : ℕ} (hj : j + 2 ≤ k) (hd : Disjoint (closedBall (nodeCentre k i 2) (nodeRadius 2))
      (closedBall (nodeCentre k j 2) (nodeRadius 2))) (y) :
      (Ψ ∘ wordHomeo k (v * blockWord hj y)) '' nodeRegion k (i, 1, 1) =
        (Ψ ∘ wordHomeo k v) '' nodeRegion k (i, 1, 1) := image_congr fun z hz => by
    rw [map_mul]
    exact congrArg (Ψ ∘ wordHomeo k v) (wordHomeo_blockWord_of_notMem le_rfl hj y
      fun h => disjoint_left.1 hd (hsub i hz) (ball_subset_closedBall h))
  have hv := hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk v)
  have hU := isPants_node hv hk ht hit
  have hV := isPants_node hv hk ht hjt
  have hx := isPants_node (hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk (v * blockWord hi x)))
    hk ht hjt
  have hy := isPants_node (hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk (v * blockWord hj y)))
    hk ht hit
  have α := hF.joins_pair hm hθ hS ht hi hit x v
  have β := hF.joins_pair hm hθ hS ht hj hjt y v
  have α' := hF.joins_pair hm hθ hS ht hi hit x (v * blockWord hj y)
  have β' := hF.joins_pair hm hθ hS ht hj hjt y (v * blockWord hi x)
  rw [reg hj hd] at α' hy
  rw [reg hi hd.symm, e] at β'
  rw [reg hi hd.symm] at hx
  have hdisc {i} (hi : (i, 1, 1) ∈ pieces 0 t) : nodeRegion k (i, 1, 1) ⊆ modelDisc k :=
    (nodeRegion_subset_modelRegion ht hi).trans modelRegion_subset_modelDisc
  have hd' := (hd.mono (hsub i) (hsub j)).image hv.injOn (hdisc hit) (hdisc hjt)
  have key := Joins.square hm hθ hS (.inl hU.isOfType) (.inl hV.isOfType) hd'
    (α.agreeOutside hS hU.isAdapted) (α'.agreeOutside hS hy.isAdapted)
    (β.agreeOutside hS hV.isAdapted) (β'.agreeOutside hS hx.isAdapted) α α' β β'
  simpa only [mul_assoc, mul_inv_cancel_left, mul_right_inj] using key

end AdditionalLemmas.Lego
