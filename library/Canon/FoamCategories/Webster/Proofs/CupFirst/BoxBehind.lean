import Canon.Bridge.Proofs.Stendhal.Equiv
import Canon.FoamCategories.Webster.Proofs.FirstRed.Projection
import Canon.GradedModule.Restriction
import Canon.KLR.CupCap
import Canon.Lemmas.FloerLinks.Webster.ClassScale
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Juxtapose

/-!
# The module of a box behind a red strand

Let `a`, `b`, `c` be three labels such that the boxes of `a` and of `b` have the same strands.
Forgetting the first red strand and putting one more at the right maps the block of `(a, b)` to
that of `(b, c)`, so the module of the box of `(b, c)` is one over the block of `(a, b)`. It is
what a cap of `(b, c)` leaves behind the red strand `a`.

## Main definitions

* `FloerLinks.Webster.CupFirst.dropAppend`: the map of the blocks.
* `FloerLinks.Webster.CupFirst.boxBehind`: the module.

## Main statements

* `FloerLinks.Webster.CupFirst.dropFirstRed_mem_degreePiece`: forgetting keeps degrees.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open Canon.Stendhal (redValue HasDegree)
open scoped Classical

section Degree

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {ℓ : ℕ} {lam : Fin (ℓ + 2) → I → ℕ} {μ : I →₀ ℕ}

/-- The labels after the first are read one place further. -/
theorem redValue_succ (m : ℕ) : redValue lam (m + 1) = redValue (lam ∘ Fin.succ) m := by
  funext i
  by_cases h : m < ℓ + 1 <;> simp [redValue, h]

/-- Forgetting the first red strand keeps degrees. -/
theorem dropFirstRed_mem_degreePiece {n : ℤ} {y : Canon.TensorProductAlgebra P lam μ}
    (hy : y ∈ Canon.TensorProductAlgebra.degreePiece P lam μ n) :
    dropFirstRed P lam μ y ∈ Canon.TensorProductAlgebra.degreePiece P (lam ∘ Fin.succ) μ n := by
  obtain ⟨r₀, hr₀, rfl⟩ := hy
  suffices h : Canon.StendhalAlgebra.degreePiece P lam μ n ≤
      (Canon.TensorProductAlgebra.degreePiece P (lam ∘ Fin.succ) μ n).comap
        ((dropFirstRed P lam μ).comp
          (Canon.TensorProductAlgebra.ofStendhal P lam μ)).toLinearMap from h hr₀
  clear hr₀
  refine Submodule.span_le.2 fun r hr => ?_
  show dropFirstRed P lam μ (Canon.TensorProductAlgebra.ofStendhal P lam μ r) ∈
    Canon.TensorProductAlgebra.degreePiece P (lam ∘ Fin.succ) μ n
  induction hr with
  | e w =>
    rw [Canon.StendhalAlgebra.e, dropFirstRed_mk]
    rcases eq_redCons_or w with ⟨w', rfl⟩ | ⟨i, L, h⟩
    · rw [dropGen_redCons]
      exact Canon.TensorProductAlgebra.e_mem_degreePiece _ _ _
    · rw [dropGen_eq_zero h]
      exact zero_mem _
  | x a w =>
    rw [map_mul, map_mul, Canon.StendhalAlgebra.e, dropFirstRed_mk]
    rcases a with _ | a
    · rw [Canon.StendhalAlgebra.x, dropFirstRed_mk, show dropGen P lam μ (.x 0) = 0 from rfl,
        zero_mul]
      exact zero_mem _
    rcases eq_redCons_or w with ⟨w', rfl⟩ | ⟨i, L, h⟩
    · rw [dropGen_redCons, Canon.StendhalAlgebra.x, dropFirstRed_mk]
      refine ⟨_, Submodule.subset_span ?_,
        map_mul (Canon.TensorProductAlgebra.ofStendhal P _ μ) _ _⟩
      exact HasDegree.x a w'
    · rw [dropGen_eq_zero h, mul_zero]
      exact zero_mem _
  | tau a w =>
    rw [map_mul, map_mul, Canon.StendhalAlgebra.e, dropFirstRed_mk]
    rcases a with _ | a
    · rw [Canon.StendhalAlgebra.tau, dropFirstRed_mk, show dropGen P lam μ (.tau 0) = 0 from rfl,
        zero_mul]
      exact zero_mem _
    rcases eq_redCons_or w with ⟨w', rfl⟩ | ⟨i, L, h⟩
    · rw [dropGen_redCons, Canon.StendhalAlgebra.tau, dropFirstRed_mk,
        show Canon.Stendhal.crossingDegree D lam (redCons w').1 (a + 1) =
          Canon.Stendhal.crossingDegree D (lam ∘ Fin.succ) w'.1 a by
            simp [Canon.Stendhal.crossingDegree, redCons, redValue_succ]]
      exact ⟨_, Submodule.subset_span (HasDegree.tau a w'),
        map_mul (Canon.TensorProductAlgebra.ofStendhal P _ μ) _ _⟩
    · rw [dropGen_eq_zero h, mul_zero]
      exact zero_mem _
  | mul _ _ ha hb =>
    rw [map_mul, map_mul]
    exact SetLike.GradedMul.mul_mem ha hb

end Degree

section Block

variable {I : Type u} {D' : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D' k}

/-- Two descriptions of one block by equal labels. -/
def castLabels {n : ℕ} {lam lam' : Fin n → I → ℕ} (h : lam = lam') (μ : I →₀ ℕ) :
    Canon.TensorProductAlgebra P lam μ ≃ₐ[k] Canon.TensorProductAlgebra P lam' μ :=
  h ▸ AlgEquiv.refl

/-- Renaming the labels keeps the classes of diagrams. -/
theorem castLabels_ofStendhal {n : ℕ} {lam lam' : Fin n → I → ℕ} (h : lam = lam') (μ : I →₀ ℕ)
    (v : FreeAlgebra k (Canon.Stendhal.Gen μ n)) :
    castLabels (P := P) h μ
        (Canon.TensorProductAlgebra.ofStendhal P lam μ (Canon.StendhalAlgebra.mk P lam μ v)) =
      Canon.TensorProductAlgebra.ofStendhal P lam' μ (Canon.StendhalAlgebra.mk P lam' μ v) := by
  subst h
  rfl

/-- Renaming the labels keeps degrees. -/
theorem castLabels_mem_degreePiece {n : ℕ} {lam lam' : Fin n → I → ℕ} (h : lam = lam')
    (μ : I →₀ ℕ) {d : ℤ} {y : Canon.TensorProductAlgebra P lam μ}
    (hy : y ∈ Canon.TensorProductAlgebra.degreePiece P lam μ d) :
    castLabels h μ y ∈ Canon.TensorProductAlgebra.degreePiece P lam' μ d := by
  subst h
  exact hy

omit [Field k] in
/-- The label after the first of `(a, b)` is the one before the last of `(b, c)`. -/
theorem succ_eq_init (a b c : I → ℕ) : ![a, b] ∘ Fin.succ = Fin.init ![b, c] :=
  funext fun m => by fin_cases m; rfl

end Block

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) [NeZero D]
  (w : List I) (a b c : I → ℕ) (hc : content C w b = content C w a)

/-- Forgetting the first red strand of `(a, b)` and putting `c` at the right. -/
def dropAppend : Block C Q w a b →ₙₐ[k] Block C Q w b c :=
  let μ := Multiset.toFinsupp (content C w a)
  let hQ : IsParameterPolynomials C Q := Fact.out
  ((TensorProductAlgebra.otherEquiv hQ ![b, c]
      ((Multiset.toFinsupp_toMultiset (content C w a)).trans hc.symm)).symm.toAlgHom
        |>.toNonUnitalAlgHom).comp
    ((Canon.TensorProductAlgebra.appendRed hQ.toOther μ ![b, c]).comp
      (((castLabels (succ_eq_init a b c) μ).toAlgHom.comp
        ((dropFirstRed hQ.toOther ![a, b] μ).comp
          (TensorProductAlgebra.otherEquiv hQ ![a, b]
            (Multiset.toFinsupp_toMultiset (content C w a))).toAlgHom)).toNonUnitalAlgHom))

/-- The map keeps degrees. -/
theorem dropAppend_mem_grading (n : ℤ) (y : Block C Q w a b)
    (hy : y ∈ FoamCat.Webster.grading C Q D ![a, b] (content C w a) n) :
    dropAppend C Q w a b c hc y ∈ FoamCat.Webster.grading C Q D ![b, c] (content C w b) n := by
  by_cases hn : (D : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [grading_mul] at hy ⊢
    exact TensorProductAlgebra.otherEquiv_symm_mem_grading _ _
      (Canon.TensorProductAlgebra.appendRed_mem_degreePiece _ _ _
        (castLabels_mem_degreePiece _ _ (dropFirstRed_mem_degreePiece
          (TensorProductAlgebra.otherEquiv_mem_degreePiece _ _ hy))))
  · rw [grading_eq_bot hn] at hy
    obtain rfl := (Submodule.mem_bot k).1 hy
    rw [map_zero]
    exact zero_mem _

/-- The box of `(b, c)` behind the red strand `a`, over the block of `(a, b)`. -/
def boxBehind : GradedModuleCatB (FoamCat.Webster.grading C Q D ![a, b] (content C w a)) :=
  GradedModuleCatB.restrictObj
    ({ dropAppend C Q w a b c hc with } : Block C Q w a b →ₙ+* Block C Q w b c)
    (dropAppend_mem_grading C Q D w a b c hc) (pairModule C Q D w b c)

end FloerLinks.Webster.CupFirst

end
