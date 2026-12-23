/-
Making the second function of a cell Morse.
-/
import Canon.Lemmas.Bordism.Torus.MorseSlab
import Canon.Lemmas.Bordism.Torus.SlabCuts

/-!
# Making the second function of a cell Morse

A cell given by short intervals round two values in each direction is joined by a path to one
whose second function has, over the closed box, finitely many critical points, with distinct
values, each inside the box and each with a chart in which the function is exactly quadratic.

## Main results

* `HigherBord.StructuredSubset.IsTame.exists_morse`: this change of the second function.
-/

open Bundle Set Function Filter Metric CategoryTheory Simplicial Opposite HigherCat
  HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {N : StructuredSubset F E n V} {s t : V → ℝ} {x y : Fin (1 + 1) →o ℝ} {δ : ℝ}

/-- **Morse perturbation of a cell.** -/
theorem StructuredSubset.IsTame.exists_morse (h : N.IsTame s t x y δ) (hs : ContDiff ℝ ∞ s)
    (ht : ContDiff ℝ ∞ t) (hδ : 0 < δ) :
    ∃ (t' : V → ℝ) (ht' : ContDiff ℝ ∞ t') (δ' : ℝ) (hδ' : 0 < δ')
      (h' : N.IsTame s t' x y δ') (S : Finset V),
      SSet.π₀.mk (N.cell (pairMap s t) (contDiff_pairMap hs ht) _ (h.fits hs ht hδ)) =
        SSet.π₀.mk (N.cell (pairMap s t') (contDiff_pairMap hs ht') _ (h'.fits hs ht' hδ')) ∧
      Set.InjOn t' S ∧
      (∀ p ∈ S, p ∈ N.carrier ∧ x 0 + δ' < s p ∧ s p < x 1 - δ' ∧
        y 0 + δ' < t' p ∧ t' p < y 1 - δ') ∧
      (∀ v ∈ N.closedBox s t' x y δ', v ∉ S → N.IsSubmersiveAt t' v) ∧
      ∀ p ∈ S, ∃ (C : GraphChart n N.carrier p) (w : Fin n → ℝ), (∀ i, w i = 1 ∨ w i = -1) ∧
        ∀ u ∈ ball 0 C.radius, t' (C.param u) = t' p + ∑ i, w i * u i ^ 2 := by
  set O : Set V := s ⁻¹' Ioo (x 0 + δ / 2) (x 1 - δ / 2) ∩ t ⁻¹' Ioo (y 0 + δ / 2) (y 1 - δ / 2)
  set W : Set V :=
    s ⁻¹' Icc (x 0 + δ / 2) (x 1 - δ / 2) ∩ t ⁻¹' Icc (y 0 + δ / 2) (y 1 - δ / 2)
  have hOo : IsOpen O := (isOpen_Ioo.preimage hs.continuous).inter
    (isOpen_Ioo.preimage ht.continuous)
  have hWc : IsClosed W := (isClosed_Icc.preimage hs.continuous).inter
    (isClosed_Icc.preimage ht.continuous)
  have hOW : O ⊆ W := fun v hv => ⟨Ioo_subset_Icc_self hv.1, Ioo_subset_Icc_self hv.2⟩
  have hreg : ∀ v ∈ N.closedBox s t x y δ, v ∉ O → N.IsSubmersiveAt t v := by
    intro v hv hvO
    have hjs : ∀ j, |s v - x j| ≤ δ → N.IsSubmersiveAt t v := fun j hj => by
      obtain ⟨u, hu, -, hu1⟩ := h.jointly v hv ⟨j, hj⟩ (0, 1)
      exact ⟨u, hu, by simp [hu1]⟩
    have hv₀ := hv
    obtain ⟨-, hsv, htv⟩ := hv
    simp only [O, mem_inter_iff, mem_preimage, mem_Ioo, not_and_or, not_lt] at hvO
    rcases hvO with (h₁ | h₁) | (h₁ | h₁)
    · exact hjs 0 (abs_le.2 ⟨by linarith [hsv.1], by linarith⟩)
    · exact hjs 1 (abs_le.2 ⟨by linarith, by linarith [show s v ≤ x 1 + δ from hsv.2]⟩)
    · exact h.submersive v hv₀ ⟨0, abs_le.2 ⟨by linarith [htv.1], by linarith⟩⟩
    · exact h.submersive v hv₀ ⟨1, abs_le.2 ⟨by linarith, by
        linarith [show t v ≤ y 1 + δ from htv.2]⟩⟩
  obtain ⟨t', ht', hout, heps, S, hS, hinj, -, hcrit, hchart⟩ :=
    exists_morse_slab N.isSubmanifold ht h.isCompact (fun v hv => hv.1) hOo hreg
      Set.finite_empty (show 0 < δ / 8 by linarith)
  -- the functions between `t` and `t'`
  let tp : ℝ → V → ℝ := fun p w => (1 - p) * t w + p * t' w
  have htp : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v, |tp p v - t v| ≤ δ / 8 := fun p hp v => by
    rw [show tp p v - t v = p * (t' v - t v) by simp only [tp]; ring, abs_mul,
      abs_of_nonneg hp.1]
    exact (mul_le_mul_of_nonneg_right hp.2 (abs_nonneg _)).trans (by simpa using heps v)
  have hW : ∀ p : ℝ, ∀ v ∉ W, tp p v = t v ∧ fderiv ℝ (tp p) v = fderiv ℝ t v := fun p v hv => by
    have he : tp p =ᶠ[𝓝 v] t := by
      filter_upwards [hWc.isOpen_compl.mem_nhds hv] with w hw
      simp only [tp, hout w fun hwO => hw (hOW hwO)]
      ring
    exact ⟨he.eq_of_nhds, he.fderiv_eq⟩
  have hbox : ∀ p ∈ Icc (0 : ℝ) 1, ∀ δp ≤ δ,
      N.closedBox s (tp p) x y δp ⊆ N.closedBox s t x y δ := by
    intro p hp δp hle v ⟨hv, hsv, htv⟩
    refine ⟨hv, ⟨by linarith [hsv.1], by linarith [hsv.2]⟩, ?_⟩
    by_cases hvO : v ∈ O
    · have h₁ : y 0 + δ / 2 < t v := hvO.2.1
      have h₂ : t v < y 1 - δ / 2 := hvO.2.2
      exact ⟨by linarith, show t v ≤ y 1 + δ by linarith⟩
    · have he : tp p v = t v := by simp only [tp, hout v hvO]; ring
      exact ⟨by linarith [htv.1], by linarith [htv.2]⟩
  have hjoint : ∀ p : ℝ, ∀ v ∈ N.closedBox s t x y δ, ∀ j, |s v - x j| ≤ δ / 4 →
      N.IsJointlySubmersiveAt s (tp p) v := by
    intro p v hv j hj
    have hvW : v ∉ W := fun hW' => by
      obtain ⟨hj₁, hj₂⟩ := abs_le.1 hj
      obtain ⟨h₁, h₂⟩ : x 0 + δ / 2 ≤ s v ∧ s v ≤ x 1 - δ / 2 := hW'.1
      fin_cases j
      · simp only [Fin.zero_eta] at hj₂
        linarith
      · simp only [Fin.mk_one] at hj₁
        linarith
    simp only [IsJointlySubmersiveAt, (hW p v hvW).2]
    exact h.jointly v hv ⟨j, by linarith⟩
  have hsubm : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ N.closedBox s t x y δ, ∀ j,
      |tp p v - y j| ≤ δ / 4 → N.IsSubmersiveAt (tp p) v := by
    intro p hp v hv j hj
    have hvW : v ∉ W := fun hW' => by
      obtain ⟨hj₁, hj₂⟩ := abs_le.1 hj
      obtain ⟨he₁, he₂⟩ := abs_le.1 (htp p hp v)
      obtain ⟨h₁, h₂⟩ : y 0 + δ / 2 ≤ t v ∧ t v ≤ y 1 - δ / 2 := hW'.2
      fin_cases j
      · simp only [Fin.zero_eta] at hj₂
        linarith
      · simp only [Fin.mk_one] at hj₁
        linarith
    obtain ⟨he, hd⟩ := hW p v hvW
    simp only [IsSubmersiveAt, hd]
    exact h.submersive v hv ⟨j, by rw [he] at hj; linarith⟩
  have ht1 : tp 1 = t' := funext fun v => by simp [tp]
  have h' : N.IsTame s t' x y (δ / 4) := by
    have hsub : N.closedBox s t' x y (δ / 4) ⊆ N.closedBox s t x y δ :=
      ht1 ▸ hbox 1 (right_mem_Icc.2 zero_le_one) _ (by linarith)
    refine ⟨N.isCompact_setOf_mem_Icc hs.continuous ht'.continuous h.isCompact (fun v hv => hv.1)
        fun v hv hsv htv => hsub ⟨hv, hsv, htv⟩,
      fun v hv ⟨j, hj⟩ => ht1 ▸ hjoint 1 v (hsub hv) j hj, fun v hv ⟨j, hj⟩ => ?_⟩
    have := hsubm 1 (right_mem_Icc.2 zero_le_one) v (hsub hv) j (by rw [ht1]; exact hj)
    rwa [ht1] at this
  have hfit : N.IsTame s t x y (δ / 4) :=
    h.comp hs.continuous ht.continuous OrderHom.id OrderHom.id (by linarith)
  refine ⟨t', ht', δ / 4, by linarith, h', S, ?_, hinj, fun p hp => ?_,
    fun v hv hvS => hcrit v (?_) hvS, hchart⟩
  · refine (h.piZero_mk_cell_eq hs ht (show 0 < δ / 4 by linarith) (by linarith) hδ
      (hfit.fits hs ht _)).trans (N.piZero_mk_cell_pairMap_eq hs ht hs ht' _ _ _ _ h.isCompact
        (fun v hv => hv.1) fun p hp v hv hsv htv => ?_)
    simp only [← add_mul, sub_add_cancel, one_mul] at hsv htv ⊢
    have hmem := hbox p hp (δ / 4) (by linarith) ⟨hv, hsv, htv⟩
    exact ⟨hmem, fun j hj => hjoint p v hmem j hj, fun j hj => hsubm p hp v hmem j hj⟩
  · obtain ⟨hpK, hpO⟩ := hS hp
    obtain ⟨he₁, he₂⟩ := abs_le.1 (heps p)
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hpO
    exact ⟨hpK.1, by linarith, by linarith, by linarith, by linarith⟩
  · exact (ht1 ▸ hbox 1 (right_mem_Icc.2 zero_le_one) _ (by linarith) :
      N.closedBox s t' x y (δ / 4) ⊆ _) hv

end HigherBord
