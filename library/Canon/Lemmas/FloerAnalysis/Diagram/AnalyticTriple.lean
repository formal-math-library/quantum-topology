/-
The triple diagram of a diagram with analytic data and a further family of circles.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Mathlib.Tactic

/-!
# Triple diagrams of diagrams with analytic data

A diagram with analytic data of positive genus and a further family of attaching circles in
general position with its two families form a triple diagram on the same surface.

## Main definitions and results

* `FloerAnalysis.AnalyticBridge.tripleOf`: the triple diagram.
* `FloerAnalysis.AnalyticBridge.iUnion_three`: the union of the circles of three families.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.AnalyticBridge

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- The circles of three families, taken family by family or index by index. -/
theorem iUnion_three {S : Type} {n : ℕ} (a b c : Fin n → Circle → S) :
    (⋃ i, ⋃ k, range (![a, b, c] i k)) = ⋃ k, range (a k) ∪ range (b k) ∪ range (c k) := by
  ext p
  simp only [mem_iUnion, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.exists_iff, mem_union, exists_or, or_false]
  tauto

variable (hd : 0 < D.genus + 1 - 1) {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface}
  (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
  (hdis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
  (hl : ∀ i j s t, D.lower i s = γ j t →
    ((starRingEnd ℂ) (velocity (D.lower i) s) * velocity (γ j) t).im ≠ 0)
  (hu : ∀ i j s t, D.upper i s = γ j t →
    ((starRingEnd ℂ) (velocity (D.upper i) s) * velocity (γ j) t).im ≠ 0)
  (h3 : ∀ i j l, range (D.lower i) ∩ range (D.upper j) ∩ range (γ l) = ∅)
  (hz : D.basepoint ∉ ⋃ i, range (γ i))
  (hcomp : ∀ p ∉ ⋃ i, range (γ i), D.basepoint ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p)

/-- The triple diagram of a diagram with a circle and a third family. -/
abbrev tripleOf : MultiDiagram 3 where
  two_le := by norm_num
  genus := D.genus
  k := 1
  d := D.genus + 1 - 1
  d_add_one := by omega
  d_pos := hd
  Surface := D.Surface
  isOfType := (pointed D hd).isOfType
  curve := ![D.lower, D.upper, γ]
  w _ := D.basepoint
  curve_isSmoothEmbedding := Fin.forall_fin_succ.2
    ⟨(pointed D hd).lower_isSmoothEmbedding, Fin.forall_fin_succ.2
      ⟨(pointed D hd).upper_isSmoothEmbedding, Fin.forall_fin_one.2 he⟩⟩
  curve_disjoint := Fin.forall_fin_succ.2
    ⟨(pointed D hd).lower_disjoint, Fin.forall_fin_succ.2
      ⟨(pointed D hd).upper_disjoint, Fin.forall_fin_one.2 hdis⟩⟩
  transverse i j hij m m' s t h := by
    have hlu := (pointed D hd).transverse
    have swap : ∀ {A B : ℂ}, ((starRingEnd ℂ) A * B).im ≠ 0 →
        ((starRingEnd ℂ) B * A).im ≠ 0 := fun {A B} hAB h0 => hAB (by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
      linarith)
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hlu m m' s t h
      | exact hl m m' s t h
      | exact hu m m' s t h
      | exact swap (hlu m' m t s h.symm)
      | exact swap (hl m' m t s h.symm)
      | exact swap (hu m' m t s h.symm)
  no_triple_point i j l hij hjl hil m m' m'' := by
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have h := fun a b c => Set.eq_empty_iff_forall_notMem.1 (h3 a b c) p
    fin_cases i <;> fin_cases j <;> fin_cases l <;> first
      | exact absurd rfl hij
      | exact absurd rfl hjl
      | exact absurd rfl hil
      | exact h m m' m'' ⟨⟨hp.1.1, hp.1.2⟩, hp.2⟩
      | exact h m m'' m' ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩
      | exact h m' m m'' ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      | exact h m'' m m' ⟨⟨hp.2, hp.1.1⟩, hp.1.2⟩
      | exact h m' m'' m ⟨⟨hp.1.2, hp.2⟩, hp.1.1⟩
      | exact h m'' m' m ⟨⟨hp.2, hp.1.2⟩, hp.1.1⟩
  w_injective _ _ _ := Subsingleton.elim _ _
  w_notMem m := Fin.forall_fin_succ.2
    ⟨fun h => (pointed D hd).w_notMem 0 (Or.inl h), Fin.forall_fin_succ.2
      ⟨fun h => (pointed D hd).w_notMem 0 (Or.inr h), Fin.forall_fin_one.2 hz⟩⟩
  component := Fin.forall_fin_succ.2
    ⟨(pointed D hd).lower_component, Fin.forall_fin_succ.2
      ⟨(pointed D hd).upper_component, Fin.forall_fin_one.2 fun p hp =>
        ⟨0, hcomp p hp, fun _ _ => Subsingleton.elim _ _⟩⟩⟩

end FloerAnalysis.AnalyticBridge
