import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Holonomic

/-!
# Modules that are finite over the functions

A module with a differential frame that is finitely generated over the functions, an integrable
connection, has its characteristic variety in the zero section: its dimension is at most that of
the functions.

## Main results

* `DifferentialFrame.hasCharDimLE_of_finite`.
-/

noncomputable section

open MvPolynomial

universe u v w

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ}
  (Φ : DifferentialFrame R D n) (M : Type w) [AddCommGroup M] [Module D M]

/-- The filtration with a single step. -/
def trivialFiltration : Φ.Filtration M where
  level j := if j = 0 then ⊥ else ⊤
  level_zero := if_pos rfl
  mono' i j h := by
    simp only
    by_cases hi : i = 0
    · rw [if_pos hi]
      exact bot_le
    · rw [if_neg (show j ≠ 0 by omega)]
      exact le_top
  exhaustive m := ⟨1, AddSubgroup.mem_top m⟩
  smul_mem' {a j P m} _ hm := by
    by_cases hj : j = 0
    · rw [if_pos hj, AddSubgroup.mem_bot] at hm
      rw [hm, smul_zero]
      exact zero_mem _
    · rw [if_neg (show a + j ≠ 0 by omega)]
      exact AddSubgroup.mem_top _

variable {M} [Module R M] (hsmul : ∀ (r : R) (m : M), r • m = Φ.coeff r • m) [Module.Finite R M]

include hsmul in
theorem trivialFiltration_isGood : (Φ.trivialFiltration M).IsGood := by
  classical
  set G := Φ.trivialFiltration M
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨⟨s.image fun g => G.cls 0 ⟨g, AddSubgroup.mem_top g⟩, eq_top_iff.2 fun y htop => ?_⟩⟩
  clear htop
  induction y using G.gr_induction with
  | zero => exact zero_mem _
  | add p q hp hq => exact add_mem hp hq
  | cls j x =>
    obtain ⟨x, hx⟩ := x
    rcases j with _ | j
    · suffices h : ∀ y ∈ Submodule.span R (s : Set M),
          G.cls 0 ⟨y, AddSubgroup.mem_top y⟩ ∈ Submodule.span (MvPolynomial (Fin n) R)
            ((s.image fun g => G.cls 0 ⟨g, AddSubgroup.mem_top g⟩ : Finset G.Gr) : Set G.Gr) from
        h x (hs ▸ Submodule.mem_top)
      intro y hy
      induction hy using Submodule.span_induction with
      | mem g hg => exact Submodule.subset_span (by simpa using ⟨g, hg, rfl⟩)
      | zero =>
        rw [show (⟨0, AddSubgroup.mem_top 0⟩ : G.level (0 + 1)) = 0 from rfl, map_zero]
        exact zero_mem _
      | add p q _ _ hp hq =>
        rw [show (⟨p + q, AddSubgroup.mem_top _⟩ : G.level (0 + 1)) =
          ⟨p, AddSubgroup.mem_top p⟩ + ⟨q, AddSubgroup.mem_top q⟩ from rfl, map_add]
        exact add_mem hp hq
      | smul r g _ hg =>
        have h := G.smul_cls (isHomogeneous_C (Fin n) r) 0 ⟨g, AddSubgroup.mem_top g⟩
        have e : Φ.nf (C r) • g = r • g := by rw [Φ.nf_C, ← hsmul]
        have h' := h.trans (G.cls_congr (zero_add 0) (y := ⟨r • g, AddSubgroup.mem_top _⟩) e)
        exact h' ▸ Submodule.smul_mem _ _ hg
    · rw [(G.cls_eq_zero_iff ⟨x, hx⟩).2 (AddSubgroup.mem_top x)]
      exact zero_mem _

omit [Module R M] [Module.Finite R M] in
theorem X_mem_annihilator_trivialFiltration (i : Fin n) :
    X i ∈ Module.annihilator (MvPolynomial (Fin n) R) (Φ.trivialFiltration M).Gr := by
  set G := Φ.trivialFiltration M
  refine Module.mem_annihilator.2 fun y => ?_
  induction y using G.gr_induction with
  | zero => rw [smul_zero]
  | add p q hp hq => rw [smul_add, hp, hq, add_zero]
  | cls j x =>
    rw [G.smul_cls (isHomogeneous_X R i), G.cls_eq_zero_iff]
    change _ ∈ (if 1 + j = 0 then ⊥ else ⊤ : AddSubgroup M)
    rw [if_neg (by omega)]
    exact AddSubgroup.mem_top _

include hsmul in
/-- A module finite over the functions has a characteristic variety no bigger than the space. -/
theorem hasCharDimLE_of_finite {d : ℕ} (hd : ringKrullDim R ≤ d) : Φ.HasCharDimLE M d := by
  refine hasCharDimLE_of_isGood (Φ.trivialFiltration_isGood hsmul) fun P _ hP => ?_
  refine (ringKrullDim_le_of_surjective ((Ideal.Quotient.mk P).comp C) fun q => ?_).trans hd
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨constantCoeff s, Ideal.Quotient.eq.2 ?_⟩
  induction s using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, C_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p i _ =>
    rw [map_mul, constantCoeff_X, mul_zero, C_0, zero_sub]
    exact neg_mem (Ideal.mul_mem_left _ _ (hP (Φ.X_mem_annihilator_trivialFiltration i)))

end DifferentialFrame
