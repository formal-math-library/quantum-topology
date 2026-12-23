/-
Values at words and bracketings which change by the labels of the moves.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BlockMarkings

/-!
# Labels of words

Let `F` be a function of words in the half twists and twists of the holes and of bracketings.  If it
changes by the labels along rotations and along the half twists and twists of nodes with two holes,
then it does so along all words in two or three neighbouring holes which form a node.

## Main definitions

* `AdditionalLemmas.Lego.IsPotential`: such functions.

## Main results

* `AdditionalLemmas.Lego.IsPotential.joins_pair`, `AdditionalLemmas.Lego.IsPotential.joins_block`
-/

open scoped Manifold ContDiff Topology
open Metric Set BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings
  BordismPresentation.FlagWalks Surface
open FreeGroup (of)

noncomputable section

namespace AdditionalLemmas.Lego

/-- An equivalence relation which holds along letters holds along words. -/
theorem rel_mul_word {α G : Type*} [Group G] {R : G → G → Prop} (hR : Equivalence R)
    (φ : FreeGroup α →* G) (h : ∀ v a, R v (v * φ (of a))) (w : FreeGroup α) (v : G) :
    R v (v * φ w) := by
  induction w using FreeGroup.induction_on generalizing v with
  | C1 => simpa using hR.refl v
  | of a => exact h v a
  | inv_of a _ => simpa using hR.symm (h (v * φ (of a)⁻¹) a)
  | mul x y hx hy =>
    rw [map_mul, ← mul_assoc]
    exact hR.trans (hx v) (hy _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k s g n : ℕ} {Ψ : ℂ → S} {t t' : Bracketing Unit} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}

/-- The function `F` of words and bracketings changes by the labels along rotations and along the half
twists and twists of two neighbouring holes which form a node. -/
structure IsPotential (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    (θ : StandardMarkingClass X → StandardMarkingClass X → Γ)
    (F : FreeGroup (Fin (k - 1) ⊕ Fin k) → ∀ t : Bracketing Unit, size t = k → Γ) : Prop where
  /-- Rotations. -/
  rotation : ∀ v {t t'} (ht : size t = k) (ht' : size t' = k), t.Rotates t' →
    (F v t ht)⁻¹ * F v t' ht' = θ (cls (wordStd hΨ hk v ht)) (cls (wordStd hΨ hk v ht'))
  /-- Half twists and twists. -/
  letter : ∀ v {t} (ht : size t = k) {i} (hi : i + 2 ≤ k), (i, 1, 1) ∈ pieces 0 t → ∀ a,
    (F v t ht)⁻¹ * F (v * blockWord hi (of a)) t ht =
      θ (cls (wordStd hΨ hk v ht)) (cls (wordStd hΨ hk (v * blockWord hi (of a)) ht))

variable {hΨ : IsParam X k Ψ} {hk : 2 ≤ k}
  {F : FreeGroup (Fin (k - 1) ⊕ Fin k) → ∀ t : Bracketing Unit, size t = k → Γ}

/-- **Words in two neighbouring holes.** -/
theorem IsPotential.joins_pair (hF : IsPotential hΨ hk θ F) (hm : SimpleMoves) (hθ : IsFlat θ)
    (hS : IsOfType S g n 0) (ht : size t = k) {i : ℕ} (hik : i + 2 ≤ k) (hi : (i, 1, 1) ∈ pieces 0 t)
    (w : FreeGroup (Fin (2 - 1) ⊕ Fin 2)) (v : FreeGroup (Fin (k - 1) ⊕ Fin k)) :
    Joins θ ((Ψ ∘ wordHomeo k v) '' nodeRegion k (i, 1, 1)) (wordStd hΨ hk v ht)
      (wordStd hΨ hk (v * blockWord hik w) ht) ((F v t ht)⁻¹ * F (v * blockWord hik w) t ht) := by
  have hv (v) := hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk v)
  refine (rel_mul_word (Joins.equivalence hm hθ hS (M := fun v => wordStd hΨ hk v ht)
    (fun v => F v t ht) (fun v => .inl (isPants_node (hv v) hk ht hi).isOfType)
      fun v => (isPants_node (hv v) hk ht hi).isAdapted) (blockWord hik) (fun v a => ⟨?_, ?_⟩) w v).2
  · rw [map_mul, nodeRegion_eq_blockRegion hik]
    exact image_comp_blockRegion (Ψ := Ψ ∘ wordHomeo k v) hk le_rfl hik (of a)
  · rw [hF.letter v ht hik hi a, wordStd_mul]
    exact joins_letter hθ hS (hv v) hk ht hi hik a

/-- **Words in three neighbouring holes.** -/
theorem IsPotential.joins_block (hF : IsPotential hΨ hk θ F) (hm : SimpleMoves) (hθ : IsFlat θ)
    (hS : IsOfType S g n 0) (h : IsFlip k t t' s 1 1 1) (hs : s + 3 ≤ k)
    (w : FreeGroup (Fin (3 - 1) ⊕ Fin 3)) (v : FreeGroup (Fin (k - 1) ⊕ Fin k)) :
    Joins θ ((Ψ ∘ wordHomeo k v) '' fourRegion k s 1 1 1) (wordStd hΨ hk v h.size_eq)
      (wordStd hΨ hk (v * blockWord hs w) h.size_eq)
      ((F v t h.size_eq)⁻¹ * F (v * blockWord hs w) t h.size_eq) := by
  have hv (v) := hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk v)
  have hreg (v) (w) : (Ψ ∘ wordHomeo k (v * blockWord hs w)) '' fourRegion k s 1 1 1 =
      (Ψ ∘ wordHomeo k v) '' fourRegion k s 1 1 1 := by
    rw [map_mul, fourRegion_eq_blockRegion hs]
    exact image_comp_blockRegion (Ψ := Ψ ∘ wordHomeo k v) hk (by norm_num) hs w
  have hp (v) := h.isMovePiece (hv v) hk
  have hM (v) := (h.agreeOutside_treeStd (hv v) hk).1
  refine (rel_mul_word (Joins.equivalence hm hθ hS (M := fun v => wordStd hΨ hk v h.size_eq)
    (fun v => F v t h.size_eq) hp hM) (blockWord hs) (fun v a => ⟨hreg v _, ?_⟩) w v).2
  obtain ⟨b, e⟩ | ⟨b, e⟩ := blockWord_of_three hs a
  · rw [e, hF.letter v h.size_eq _ h.lower b, wordStd_mul]
    exact (joins_letter hθ hS (hv v) hk h.size_eq h.lower _ b).mono (image_mono h.nodeRegion_subset.2)
  · have hc := (h.mem_iff (s + 1, 1, 1)).2 (.inr (.inl rfl))
    have h1 := h.joins hθ (hv v) hk
    have h2 := (joins_letter hθ hS (hv v) hk h.size_eq' hc (by omega) b).mono
      (image_mono h.subset_fourRegion.2.1)
    have h3 := (h.joins hθ (hv (v * blockWord hs (of a))) hk).symm hm hθ hS (hp _) (hM _)
    rw [hreg] at h3
    rw [← wordStd_mul hΨ, ← e] at h2
    have e1 := hF.rotation v h.size_eq h.size_eq' h.rotates
    have e2 := hF.rotation (v * blockWord hs (of a)) h.size_eq h.size_eq' h.rotates
    have e3 := hF.letter v h.size_eq' (by omega) hc b
    rw [← e] at e3
    have e4 : ∀ a b c d : Γ, a⁻¹ * d = a⁻¹ * b * (b⁻¹ * c) * (d⁻¹ * c)⁻¹ := fun a b c d => by group
    rw [e4, e1, e2, e3]
    exact (h1.trans h2).trans h3

end AdditionalLemmas.Lego
