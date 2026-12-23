import Canon.FiniteTypeFoundations.LMOFunctor.Gaussian
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SmallPairings

/-!
# Gaussians as products

A series is Gaussian in a variable exactly when it is the exponential of the struts of a symmetric
matrix times a substantial series, and a single strut with both ends on integrated colours is
Gaussian for no matrix.

## Main results

* `FiniteTypeFoundations.isGaussianAlong_iff_exists`: `G` is Gaussian with the matrix `L` when
  `G = [L/2] ⊔ P` with `P` substantial.
* `FiniteTypeFoundations.not_isGaussianAlong_strut_inr`: a strut on the integrated colours is not
  Gaussian.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi DiagramSpace SmallPairings

variable {C S : Type} [Fintype S]

/-- A series is Gaussian in the variable `S` with the matrix `L` exactly when `L` is symmetric and
the series is the product of the exponential `[L/2]` and an `S`-substantial series. -/
theorem isGaussianAlong_iff_exists {L : Matrix S S ℚ} {G : JacobiSeries ℚ (C ⊕ S)} :
    IsGaussianAlong L G ↔ L.IsSymm ∧ ∃ P ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr),
      G = JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L)) * P := by
  have hinv (a b : ℚ) (hab : a + b = 0) (P : JacobiSeries ℚ (C ⊕ S)) :
      JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ (a • L)) *
        (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ (b • L)) * P) = P := by
    rw [← mul_assoc, ← map_mul,
      expStruts_mul_expStruts_neg _ _ (by rw [← add_smul, hab, zero_smul]), map_one, one_mul]
  refine and_congr_right fun _ => ⟨fun h => ⟨_, h, (hinv _ _ (by norm_num) _).symm⟩, ?_⟩
  rintro ⟨P, hP, rfl⟩
  rwa [gaussianRemainder, hinv _ _ (by norm_num)]

/-- A strut with both ends on integrated colours, without the empty diagram, is Gaussian for no
matrix. -/
theorem not_isGaussianAlong_strut_inr (L : Matrix S S ℚ) (s t : S) : ¬ IsGaussianAlong L
    (GradedCompletion.ofHomogeneous _ 1 ⟨strut ℚ (Sum.inr s : C ⊕ S) (Sum.inr t),
      strut_mem_degreePart _ _⟩) := by
  intro h
  have hmem := JacobiSeries.mem_substantial.mp h.2 1
  rw [gaussianRemainder, GradedCompletion.component_mul, Finset.sum_eq_single (0, 1)] at hmem
  · rw [GradedCompletion.component_ofHomogeneous_self, JacobiSeries.recolour,
      GradedCompletion.component_map, JacobiSeries.expStruts,
      GradedCompletion.component_zero_exp, map_one (DiagramSpace.recolour ℚ _), one_mul] at hmem
    have hfix : ∀ x ∈ substantialPart ℚ (Set.range (Sum.inr : S → C ⊕ S)),
        keep ℚ (isSubstantial_stable (Set.range (Sum.inr : S → C ⊕ S))) x = x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n, m, G, col, hG, rfl⟩ := hx
        rw [keep_of, if_pos hG]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb]
      | smul r a _ ha => rw [map_smul, ha]
    have hne : strut ℚ (Sum.inr s : C ⊕ S) (Sum.inr t) ≠ 0 :=
      show of ℚ oneStrut _ ≠ 0 by
        rw [DiagramSpace.of_eq]
        exact BasedSpace.of_ne_zero_of_isEmpty _ (inferInstanceAs (IsEmpty Empty))
    refine hne ((hfix _ hmem).symm.trans ((keep_of _ _ _).trans (if_neg fun hs => ?_)))
    exact hs (0 : Fin 2) (1 : Fin 2) rfl ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩
  · intro p hp hne
    rw [GradedCompletion.component_ofHomogeneous, if_neg, mul_zero]
    intro h1
    exact hne (by rw [Finset.mem_antidiagonal] at hp; ext <;> simp <;> omega)
  · simp

end FiniteTypeFoundations

end
