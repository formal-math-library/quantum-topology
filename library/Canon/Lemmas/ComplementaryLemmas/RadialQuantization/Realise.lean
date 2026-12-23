import Canon.Algebra.Vertex.Conformal.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Radial quantizations with given correlators

Symmetric correlators with the value `1` without insertions are those of a radial quantization on a
state space that depends on the set of fields only: the finitely supported functions on words of
insertions.
-/

open CFT

noncomputable section

namespace ComplementaryLemmas.RadialQuantization

section Realise

open Classical

variable {Φ : Type*} (F : List (Φ × ℂ) → ℂ)

/-- The vectors `F w • δ_[] + δ_w` (`δ_[]` for the empty word) of `ℓ²(List (Φ × ℂ))`. -/
def wordVec (w : List (Φ × ℂ)) : lp (fun _ : List (Φ × ℂ) => ℂ) 2 :=
  if w = [] then lp.single 2 [] 1 else F w • lp.single 2 [] 1 + lp.single 2 w 1

lemma wordVec_apply (w v : List (Φ × ℂ)) :
    (wordVec F w : List (Φ × ℂ) → ℂ) v =
      if v = [] then (if w = [] then 1 else F w) else if v = w then 1 else 0 := by
  unfold wordVec
  by_cases hw : w = []
  · subst hw
    rw [if_pos rfl, lp.coeFn_single, Pi.single_apply]
    by_cases hv : v = [] <;> simp [hv]
  · rw [if_neg hw, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_single, lp.coeFn_single, Pi.add_apply,
      Pi.smul_apply, Pi.single_apply, Pi.single_apply]
    by_cases hv : v = [] <;> simp [hv, hw]

theorem wordVec_linearIndependent : LinearIndependent ℂ (wordVec F) := by
  rw [linearIndependent_iff']
  intro s g hg
  have hc : ∀ v, ∑ j ∈ s, g j * (wordVec F j : List (Φ × ℂ) → ℂ) v = 0 := by
    intro v
    have := congrArg (fun f : lp (fun _ : List (Φ × ℂ) => ℂ) 2 => (f : List (Φ × ℂ) → ℂ) v) hg
    simp only [lp.coeFn_sum, lp.coeFn_zero, Pi.zero_apply] at this
    rw [Finset.sum_apply] at this
    simpa [lp.coeFn_smul] using this
  have hne : ∀ i ∈ s, i ≠ [] → g i = 0 := by
    intro i hi hi0
    have := hc i
    simp only [wordVec_apply, if_neg hi0, mul_ite, mul_one, mul_zero] at this
    rwa [Finset.sum_ite_eq, if_pos hi] at this
  intro i hi
  by_cases hi0 : i = []
  · subst hi0
    have := hc []
    rw [Finset.sum_eq_single_of_mem [] hi] at this
    · simpa [wordVec_apply] using this
    · intro j hj hj0
      rw [hne j hj hj0, zero_mul]
  · exact hne i hi hi0

/-- The state space: the span of the `wordVec F w`. -/
abbrev RealiseH := Submodule.span ℂ (Set.range (wordVec F))

/-- The basis `wordVec F w` of `RealiseH F`. -/
def wordBasis : Module.Basis (List (Φ × ℂ)) ℂ (RealiseH F) :=
  Module.Basis.span (wordVec_linearIndependent F)

/-- The field at a point prepends its letter to the word. -/
def wordOp (p : Φ × ℂ) : Module.End ℂ (RealiseH F) :=
  (wordBasis F).constr ℂ fun w => wordBasis F (p :: w)

lemma wordOp_basis (p : Φ × ℂ) (w : List (Φ × ℂ)) :
    wordOp F p (wordBasis F w) = wordBasis F (p :: w) :=
  (wordBasis F).constr_basis ℂ _ w

lemma prod_wordOp (l : List (Φ × ℂ)) :
    (l.map fun p => wordOp F (p.1, p.2)).prod (wordBasis F []) = wordBasis F l := by
  induction l with
  | nil => simp
  | cons p l ih => simp [Module.End.mul_apply, ih, wordOp_basis]

lemma coe_wordBasis (w : List (Φ × ℂ)) : (wordBasis F w : lp (fun _ => ℂ) 2) = wordVec F w := by
  simp [wordBasis]

lemma inner_wordBasis (hF : F [] = 1) (w : List (Φ × ℂ)) :
    inner ℂ (wordBasis F []) (wordBasis F w) = F w := by
  rw [Submodule.coe_inner, coe_wordBasis, coe_wordBasis]
  conv_lhs => rw [wordVec, if_pos rfl]
  rw [lp.inner_single_left, wordVec_apply]
  by_cases hw : w = [] <;> simp [hw, hF]

/-- The radial quantization with correlators `F` (of the radially ordered insertions). -/
def realise (hF : F [] = 1) : RadialQuantization Φ (RealiseH F) where
  vacuum := wordBasis F []
  norm_vacuum := by
    rw [Submodule.coe_norm, coe_wordBasis, wordVec, if_pos rfl, lp.norm_single (by norm_num),
      norm_one]
  op i z := wordOp F (i, z)
  corr l := F (l.mergeSort fun p q => radialTime q.2 ≤ radialTime p.2)
  corr_eq l _ _ := by
    rw [prod_wordOp, inner_wordBasis F hF]

lemma realise_corr (hF : F [] = 1) (hperm : ∀ l l', l.Perm l' → F l = F l')
    (l : List (Φ × ℂ)) : (realise F hF).corr l = F l :=
  hperm _ _ (List.mergeSort_perm l _)

lemma wordVec_zero (w : List (Φ × ℂ)) :
    wordVec (0 : List (Φ × ℂ) → ℂ) w = lp.single 2 w 1 := by
  unfold wordVec
  split_ifs with h
  · rw [h]
  · simp

lemma span_wordVec (F : List (Φ × ℂ) → ℂ) :
    RealiseH F = RealiseH (0 : List (Φ × ℂ) → ℂ) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have hs : ∀ v, lp.single 2 v (1 : ℂ) ∈ RealiseH (0 : List (Φ × ℂ) → ℂ) := fun v =>
      wordVec_zero v ▸ Submodule.subset_span ⟨v, rfl⟩
    unfold wordVec
    split_ifs
    · exact hs _
    · exact add_mem (Submodule.smul_mem _ _ (hs _)) (hs _)
  · rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have hF : ∀ v, wordVec F v ∈ RealiseH F := fun v => Submodule.subset_span ⟨v, rfl⟩
    rw [SetLike.mem_coe, wordVec_zero]
    by_cases hw : w = []
    · subst hw
      simpa [wordVec] using hF []
    · have : lp.single 2 w (1 : ℂ) = wordVec F w - F w • wordVec F [] := by
        simp [wordVec, hw]
      rw [this]
      exact sub_mem (hF w) (Submodule.smul_mem _ _ (hF []))

end Realise

section Transport

variable {Φ H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

lemma prod_conj (e : H₁ ≃ₗᵢ[ℂ] H₂) (L : List (Module.End ℂ H₁)) (v : H₁) :
    (L.map e.toLinearEquiv.conj).prod (e v) = e (L.prod v) := by
  induction L with
  | nil => simp
  | cons f L ih => simp [Module.End.mul_apply, ih]

/-- A radial quantization carried along a linear isometry of state spaces. -/
def transportRQ (Q : RadialQuantization Φ H₁) (e : H₁ ≃ₗᵢ[ℂ] H₂) : RadialQuantization Φ H₂ where
  vacuum := e Q.vacuum
  norm_vacuum := by rw [e.norm_map, Q.norm_vacuum]
  op i z := e.toLinearEquiv.conj (Q.op i z)
  corr := Q.corr
  corr_eq l h1 h2 := by
    rw [Q.corr_eq l h1 h2]
    have := prod_conj e ((l.mergeSort fun p q => radialTime q.2 ≤ radialTime p.2).map
      fun p => Q.op p.1 p.2) Q.vacuum
    rw [List.map_map] at this
    exact (congrArg (inner ℂ (e Q.vacuum)) this).trans (e.inner_map_map _ _) |>.symm

end Transport

/-- The state space `span {δ_w}` of finitely supported sequences in `ℓ²(List (Φ × ℂ))`. -/
abbrev StdH (Φ : Type*) := RealiseH (0 : List (Φ × ℂ) → ℂ)

/-- The radial quantization with correlators `F`, on the fixed state space `StdH Φ`. -/
def realiseStd {Φ : Type*} (F : List (Φ × ℂ) → ℂ) (hF : F [] = 1) :
    RadialQuantization Φ (StdH Φ) :=
  transportRQ (realise F hF) (LinearIsometryEquiv.ofEq _ _ (span_wordVec F))

lemma realiseStd_corr {Φ : Type*} (F : List (Φ × ℂ) → ℂ) (hF : F [] = 1)
    (hperm : ∀ l l', l.Perm l' → F l = F l') (l : List (Φ × ℂ)) :
    (realiseStd F hF).corr l = F l :=
  realise_corr F hF hperm l

end ComplementaryLemmas.RadialQuantization

end
