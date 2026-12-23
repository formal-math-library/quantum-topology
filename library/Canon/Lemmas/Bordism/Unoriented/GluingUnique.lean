/-
Uniqueness of gluings of collared bordisms, without orientations.
-/
import Canon.Bordism.Unoriented.Gluing
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Uniqueness of gluings

Two gluings `X`, `X'` of the same pair of composable bordisms `W₁`, `W₂` (in the sense of
`Unoriented.BordismB.IsGluing`) are equivalent bordisms: `Unoriented.BordismB.IsGluing.equiv`.

The comparison map `ψ : X → X'` sends `j₁ w` to `j₁' w` and `j₂ w` to `j₂' w`.  It is a bijection.
Away from the seam it is a local diffeomorphism because `j₁`, `j₁'` (or `j₂`, `j₂'`) are; at the
seam because it intertwines the two bicollars.  Finally it respects the collars of `X` and `X'`,
which are those of `W₁` and `W₂`.
-/

namespace Unoriented

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section


namespace BordismB

variable {m : ℕ} {M N P : ClosedManifold m}
  {W₁ : BordismB M N} {W₂ : BordismB N P} {X X' : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {j₁' : W₁.carrier → X'.carrier} {j₂' : W₂.carrier → X'.carrier}

namespace IsGluing

/-- Every point of a gluing lies in one of the two pieces. -/
theorem exists_eq (h : IsGluing W₁ W₂ X j₁ j₂) (x : X.carrier) :
    (∃ w, j₁ w = x) ∨ ∃ w, j₂ w = x := by
  have hx : x ∈ range j₁ ∪ range j₂ := by rw [h.range_union]; trivial
  exact hx

/-- A seam point of the first piece is the out-collar of a point with collar coordinate `0`. -/
theorem mem_outSeam_iff (W₁ : BordismB M N) (w : W₁.carrier) :
    w ∈ W₁.outCollar '' {p | p.1.1 0 = 0} ↔ ∃ y, w = W₁.outCollar (Manifold.halfLineMk 0, y) :=
  Manifold.mem_image_halfLine_zero_iff W₁.outCollar w

/-- A seam point of the second piece is the in-collar of a point with collar coordinate `0`. -/
theorem mem_inSeam_iff (W₂ : BordismB N P) (w : W₂.carrier) :
    w ∈ W₂.inCollar '' {p | p.1.1 0 = 0} ↔ ∃ y, w = W₂.inCollar (Manifold.halfLineMk 0, y) :=
  Manifold.mem_image_halfLine_zero_iff W₂.inCollar w

/-- The value of the bicollar at a seam point. -/
theorem bicollar_zero (_h : IsGluing W₁ W₂ X j₁ j₂) (y : N.carrier) :
    bicollar W₁ W₂ j₁ j₂ (0, y) = j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) := by
  simp [bicollar]

/-- Two gluings of the same pair of bordisms are compared by a map which carries the pieces of
the first to the pieces of the second. -/
theorem exists_comparison (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁ W₂ X' j₁' j₂') :
    ∃ ψ : X.carrier → X'.carrier, (∀ w, ψ (j₁ w) = j₁' w) ∧ ∀ w, ψ (j₂ w) = j₂' w := by
  have hq : Surjective (Sum.elim j₁ j₂) := by
    intro x
    rcases h.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨Sum.inl w, rfl⟩
    · exact ⟨Sum.inr w, rfl⟩
  have key : ∀ a b : W₁.carrier ⊕ W₂.carrier, Sum.elim j₁ j₂ a = Sum.elim j₁ j₂ b →
      Sum.elim j₁' j₂' a = Sum.elim j₁' j₂' b := by
    rintro (a | a) (b | b) hab
    · simp only [Sum.elim_inl] at hab ⊢
      rw [h.injective_left hab]
    · simp only [Sum.elim_inl, Sum.elim_inr] at hab ⊢
      exact (h'.eq_iff a b).mpr ((h.eq_iff a b).mp hab)
    · simp only [Sum.elim_inl, Sum.elim_inr] at hab ⊢
      exact ((h'.eq_iff b a).mpr ((h.eq_iff b a).mp hab.symm)).symm
    · simp only [Sum.elim_inr] at hab ⊢
      rw [h.injective_right hab]
  refine ⟨fun x => Sum.elim j₁' j₂' (surjInv hq x), fun w => ?_, fun w => ?_⟩
  · exact key _ (Sum.inl w) (surjInv_eq hq (j₁ w))
  · exact key _ (Sum.inr w) (surjInv_eq hq (j₂ w))

/-- The comparison map intertwines the bicollars. -/
theorem comparison_bicollar {ψ : X.carrier → X'.carrier} (hψ₁ : ∀ w, ψ (j₁ w) = j₁' w)
    (hψ₂ : ∀ w, ψ (j₂ w) = j₂' w) (p : ℝ × N.carrier) :
    ψ (bicollar W₁ W₂ j₁ j₂ p) = bicollar W₁ W₂ j₁' j₂' p := by
  unfold bicollar
  split_ifs
  · exact hψ₁ _
  · exact hψ₂ _

/-- The comparison map between two gluings is a bijection. -/
theorem bijective_comparison (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁ W₂ X' j₁' j₂')
    {ψ : X.carrier → X'.carrier} (hψ₁ : ∀ w, ψ (j₁ w) = j₁' w) (hψ₂ : ∀ w, ψ (j₂ w) = j₂' w) :
    Bijective ψ := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := h'.exists_comparison h
  have h1 : LeftInverse φ ψ := by
    intro x
    rcases h.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hψ₁, hφ₁]
    · rw [hψ₂, hφ₂]
  have h2 : RightInverse φ ψ := by
    intro x
    rcases h'.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hφ₁, hψ₁]
    · rw [hφ₂, hψ₂]
  exact ⟨h1.injective, h2.surjective⟩

/-- The comparison map between two gluings is a local diffeomorphism at every seam point. -/
theorem isLocalDiffeomorphAt_comparison_seam (h : IsGluing W₁ W₂ X j₁ j₂)
    (h' : IsGluing W₁ W₂ X' j₁' j₂') {ψ : X.carrier → X'.carrier}
    (hψ₁ : ∀ w, ψ (j₁ w) = j₁' w) (hψ₂ : ∀ w, ψ (j₂ w) = j₂' w) (y : N.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ψ
      (j₁ (W₁.outCollar (Manifold.halfLineMk 0, y))) := by
  rw [← h.bicollar_zero y]
  apply Manifold.isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorphAt_bicollar y)
  have : ψ ∘ bicollar W₁ W₂ j₁ j₂ = bicollar W₁ W₂ j₁' j₂' :=
    funext (comparison_bicollar hψ₁ hψ₂)
  rw [this]
  exact h'.isLocalDiffeomorphAt_bicollar y

/-- The comparison map between two gluings is a local diffeomorphism. -/
theorem isLocalDiffeomorph_comparison (h : IsGluing W₁ W₂ X j₁ j₂)
    (h' : IsGluing W₁ W₂ X' j₁' j₂') {ψ : X.carrier → X'.carrier}
    (hψ₁ : ∀ w, ψ (j₁ w) = j₁' w) (hψ₂ : ∀ w, ψ (j₂ w) = j₂' w) :
    IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ψ := by
  intro x
  rcases h.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).mp hw
      exact h.isLocalDiffeomorphAt_comparison_seam h' hψ₁ hψ₂ y
    · apply Manifold.isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorphAt_left w hw)
      have : ψ ∘ j₁ = j₁' := funext hψ₁
      rw [this]
      exact h'.isLocalDiffeomorphAt_left w hw
  · by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).mp hw
      have : j₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) =
          j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) :=
        ((h.eq_iff _ _).mpr ⟨y, rfl, rfl⟩).symm
      rw [this]
      exact h.isLocalDiffeomorphAt_comparison_seam h' hψ₁ hψ₂ y
    · apply Manifold.isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorphAt_right w hw)
      have : ψ ∘ j₂ = j₂' := funext hψ₂
      rw [this]
      exact (h'.isLocalDiffeomorphAt_right w hw)

/-- Two gluings of the same pair of bordisms are equivalent bordisms. -/
theorem equiv (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁ W₂ X' j₁' j₂') : X.Equiv X' := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h.exists_comparison h'
  have hloc := h.isLocalDiffeomorph_comparison h' hψ₁ hψ₂
  have hbij := h.bijective_comparison h' hψ₁ hψ₂
  refine ⟨hloc.diffeomorphOfBijective hbij, ?_, ?_⟩
  · obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
    obtain ⟨ε', hε', hc'⟩ := h'.exists_inCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    change ψ (X.inCollar p) = X'.inCollar p
    rw [← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₁,
      hc' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    obtain ⟨ε', hε', hc'⟩ := h'.exists_outCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    change ψ (X.outCollar p) = X'.outCollar p
    rw [← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₂,
      hc' p (lt_of_lt_of_le hp (min_le_right _ _))]

end IsGluing

end BordismB

end

end Unoriented
