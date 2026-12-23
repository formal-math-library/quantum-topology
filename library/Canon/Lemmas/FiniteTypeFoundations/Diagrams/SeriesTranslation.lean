import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SeriesWick
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.Translation

/-!
# The translation rule for series

Gluing a series times the exponential of struts from glued colours to kept ones gives the
exponential of half the induced struts times the gluing of the series with its colours replaced
linearly.

## Main definitions and results

* `JacobiSeries.mix M`: a linear change of the colours of a series.
* `JacobiSeries.shiftExp`, `JacobiSeries.shiftQuadExp`: the two exponentials.
* `JacobiSeries.wick_shiftExp_mul`: the translation rule.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C D S ι : Type}

namespace DiagramSpace

/-- A linear change of colours keeps the degree. -/
theorem mix_mem_degreePart [Fintype D] (M : C → D → k) (d : ℕ) (x : DiagramSpace k C)
    (hx : x ∈ degreePart k C d) : mix M x ∈ degreePart k D d := by
  classical
  refine degreePart_induction (P := fun x => mix M x ∈ degreePart k D d) hx (by simp)
    (fun n L _ _ G col hn => ?_) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r a ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha)
  change mixHom M (of k G col) ∈ _
  rw [mixHom_of]
  exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _
    (of_mem_degreePart G f (by rwa [Fintype.card_fin]))

/-- A linear change of colours that gives no new colour in `T'` to a colour outside `T` keeps the
substantial diagrams. -/
theorem mix_mem_substantialPart [Fintype D] {T : Set C} {T' : Set D} (M : C → D → k)
    (hM : ∀ c, c ∉ T → ∀ d ∈ T', M c d = 0) {x : DiagramSpace k C}
    (hx : x ∈ substantialPart k T) : mix M x ∈ substantialPart k T' := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, m, G, col, hG, rfl⟩ := hx
    change mixHom M (of k G col) ∈ _
    rw [mixHom_of]
    refine Submodule.sum_mem _ fun f _ => ?_
    by_cases hf : IsSubstantial T' G f
    · exact Submodule.smul_mem _ _ (of_mem_substantialPart hf)
    · have hzero : ∏ l, M (col l) (f l) = 0 := by
        simp only [IsSubstantial, not_forall, not_not] at hf
        obtain ⟨l, l', hp, hl, hl'⟩ := hf
        rcases not_and_or.mp (hG l l' hp) with h | h
        · exact Finset.prod_eq_zero (Finset.mem_univ l) (hM _ h _ hl)
        · exact Finset.prod_eq_zero (Finset.mem_univ l') (hM _ h _ hl')
      rw [hzero, zero_smul]
      exact Submodule.zero_mem _
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

variable [Fintype ι] (r : ι → k) (a : ι → S) (c : ι → C)

/-- The struts of a shift have degree one. -/
theorem shiftStruts_mem_degreePart : shiftStruts r a c ∈ degreePart k (C ⊕ S) 1 :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (strut_mem_degreePart _ _)

/-- The struts of a shift join no two glued colours. -/
theorem shiftStruts_mem_substantialPart :
    shiftStruts r a c ∈ substantialPart k (Set.range Sum.inr) := by
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  rw [strut_eq]
  refine of_mem_substantialPart fun l l' h hl => ?_
  rcases l with l | l <;> rcases l' with l' | l' <;>
    simp [strutColours, strutsGraph] at h hl

/-- A shift gives no glued colour to a kept one. -/
theorem shiftColours_eq_zero [Fintype C] [Fintype S] (w : Sym2 S → k) (c₀ : C ⊕ S)
    (hc : c₀ ∉ Set.range Sum.inr) (d : C ⊕ S) (hd : d ∈ Set.range Sum.inr) :
    shiftColours w r a c c₀ d = 0 := by
  classical
  obtain ⟨s, rfl⟩ := hd
  rcases c₀ with c₀ | t
  · simp [shiftColours, shiftMatrix]
  · exact absurd ⟨t, rfl⟩ hc

end DiagramSpace

namespace JacobiSeries

/-- The colour `c` of every leg of a series replaced by the combination `M c`. -/
def mix [Fintype D] (M : C → D → k) : JacobiSeries k C →ₐ[k] JacobiSeries k D :=
  GradedCompletion.map (DiagramSpace.mix M) (DiagramSpace.mix_mem_degreePart M)

/-- A truncation of a changed series. -/
theorem truncation_mix [Fintype D] (M : C → D → k) (x : JacobiSeries k C) (N : ℕ) :
    truncation (mix M x) N = DiagramSpace.mix M (truncation x N) := by
  simp only [truncation, map_sum, mix, GradedCompletion.component_map]

variable [Algebra ℚ k] [Fintype ι] (w : Sym2 S → k) (r : ι → k) (a : ι → S) (c : ι → C)

/-- The exponential of the struts of a shift. -/
def shiftExp : JacobiSeries k (C ⊕ S) :=
  GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1
    ⟨DiagramSpace.shiftStruts r a c, DiagramSpace.shiftStruts_mem_degreePart r a c⟩)

/-- The exponential of half the induced struts. -/
def shiftQuadExp : JacobiSeries k C :=
  GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1
    ⟨algebraMap ℚ k (1 / 2) • DiagramSpace.shiftQuad w r a c,
      Submodule.smul_mem _ _ (DiagramSpace.shiftQuad_mem_degreePart w r a c)⟩)

/-- The exponential of the struts of a shift joins no two glued colours. -/
theorem shiftExp_mem_substantial :
    shiftExp r a c ∈ substantial k (Set.range Sum.inr) := by
  refine exp_mem_substantial (mem_substantial.mpr fun d => ?_)
  rw [GradedCompletion.component_ofHomogeneous]
  split_ifs
  · exact DiagramSpace.shiftStruts_mem_substantialPart r a c
  · exact Submodule.zero_mem _

/-- The truncations of the exponential of the struts of a shift. -/
theorem truncation_shiftExp (N : ℕ) :
    truncation (shiftExp r a c) N = DiagramSpace.expShift r a c N := by
  simp only [truncation, shiftExp, component_exp_ofHomogeneous, DiagramSpace.expShift]

/-- The truncations of the exponential of half the induced struts. -/
theorem truncation_shiftQuadExp (M : ℕ) :
    truncation (shiftQuadExp w r a c) M = DiagramSpace.expShiftQuad w r a c M := by
  simp only [truncation, shiftQuadExp, component_exp_ofHomogeneous, DiagramSpace.expShiftQuad,
    smul_pow, smul_smul, ← map_pow, ← map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, one_div, mul_inv, mul_comm]

variable [Fintype C] [Fintype S]

/-- **The translation rule**: gluing a series times the exponential of struts from glued to kept
colours. -/
theorem wick_shiftExp_mul {P : JacobiSeries k (C ⊕ S)}
    (hP : P ∈ substantial k (Set.range Sum.inr)) :
    wick w (shiftExp r a c * P) =
      shiftQuadExp w r a c * wick w (mix (DiagramSpace.shiftColours w r a c) P) := by
  refine GradedCompletion.ext fun n => ?_
  have hmix : mix (DiagramSpace.shiftColours w r a c) P ∈ substantial k (Set.range Sum.inr) := by
    rw [mem_substantial] at hP ⊢
    intro d
    rw [mix, GradedCompletion.component_map]
    exact DiagramSpace.mix_mem_substantialPart _
      (DiagramSpace.shiftColours_eq_zero r a c w) (hP d)
  rw [component_wick_mul w (shiftExp_mem_substantial r a c) hP (Nat.lt_succ_self (4 * n))
    (show 4 * n + 1 ≤ 2 * n + 2 * (4 * n + 1) + 1 by omega), truncation_shiftExp,
    ← degreeTrunc_truncation P (le_refl (4 * n + 1)),
    DiagramSpace.degreeProj_wick_expShift w r a c (Nat.lt_succ_self _) (Nat.lt_succ_self n),
    degreeTrunc_truncation P le_rfl, ← truncation_mix, DiagramSpace.degreeProj_mul,
    GradedCompletion.component_mul, ← truncation_shiftQuadExp]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.mem_antidiagonal.mp hp
  rw [degreeProj_truncation _ (show p.1 < n + 1 by omega),
    component_wick w hmix (show 4 * p.2 < 4 * n + 1 by omega)]

end JacobiSeries

end FiniteTypeFoundations

end
