/-
Adding an unknown and an equation to the first of two framings written one after the other.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.InstantonFloer.RelSignCocycle

/-!
# Stabilising the first of two framings

An operator of index zero is framed by nothing, or by one unknown equal to one equation, and these
agree.  Followed by a framing with one equation of an operator with a line as kernel, they differ:
the unknown has passed an index one.

## Main results

* `FloerAnalysis.Orientation.relSign_stabilised`: the two framings agree.
* `FloerAnalysis.Orientation.relSign_append_stabilised`: followed by one equation, they differ.
-/

open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

/-- The constant section one. -/
def unitSection : ℝ × ℝ → Fin 1 → ℂ := fun _ _ => 1

/-- The constant real sections. -/
def constantSections : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ) :=
  Submodule.span ℝ {unitSection}

/-- The framing by nothing. -/
def emptyFraming : StripBorder 1 :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

/-- The framing by one unknown equal to one equation. -/
def stabilisedFraming : StripBorder 1 :=
  ⟨1, 1, 0, 0, 1⟩

/-- The framing by the real value at the origin. -/
def valueFraming : StripBorder 1 :=
  ⟨0, 1, Fin.elim0, fun u _ => (u (0, 0) 0).re, 0⟩

theorem mem_constantSections {u : ℝ × ℝ → Fin 1 → ℂ} :
    u ∈ constantSections ↔ ∃ a : ℝ, a • unitSection = u :=
  Submodule.mem_span_singleton

theorem isLinearMap_zero (U0 : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) :
    IsLinearMap ℝ fun _ : U0 => (0 : ℝ × ℝ → Fin 1 → ℂ) :=
  ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩

theorem isFraming_emptyFraming :
    emptyFraming.IsFraming (fun _ => 0) ((⊥ : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) : Set _)
      ((⊥ : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) : Set _) univ := by
  refine ⟨fun j => j.elim0, fun _ => mem_univ _, fun _ _ _ _ => funext fun i => i.elim0,
    fun _ _ _ => funext fun i => i.elim0, fun f hf y => ?_⟩
  obtain rfl : f = 0 := by simpa using hf
  refine ⟨(0, Fin.elim0), ⟨Submodule.zero_mem _, Prod.ext ?_ (funext fun i => i.elim0)⟩, ?_⟩
  · show 0 + ∑ j : Fin 0, _ = _
    simp
  · rintro ⟨u, q⟩ ⟨hu, -⟩
    obtain rfl : u = 0 := by simpa using hu
    exact Prod.ext rfl (funext fun i => i.elim0)

theorem isFraming_stabilisedFraming :
    stabilisedFraming.IsFraming (fun _ => 0) ((⊥ : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) : Set _)
      ((⊥ : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) : Set _) univ := by
  refine ⟨fun j => Submodule.zero_mem _, fun _ => mem_univ _, fun _ _ _ _ => ?_,
    fun _ _ _ => ?_, fun f hf y => ?_⟩
  · exact (add_zero (0 : Fin 1 → ℝ)).symm
  · exact (smul_zero _).symm
  · obtain rfl : f = 0 := by simpa using hf
    refine ⟨(0, y), ⟨Submodule.zero_mem _, Prod.ext ?_ ?_⟩, ?_⟩
    · simp [Border.extend, stabilisedFraming, Border.ψ]
    · show (0 : Fin 1 → ℝ) + (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec y = y
      exact (zero_add _).trans (Matrix.one_mulVec (show Fin 1 → ℝ from y))
    · rintro ⟨u, q⟩ ⟨hu, hq⟩
      obtain rfl : u = 0 := by simpa using hu
      refine Prod.ext rfl ?_
      have h : (0 : Fin 1 → ℝ) + (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec q = y := congrArg Prod.snd hq
      exact (Matrix.one_mulVec (show Fin 1 → ℝ from q)).symm.trans ((zero_add _).symm.trans h)

/-- The framing by one unknown equal to one equation is positive. -/
theorem relSign_stabilised :
    relSign (fun _ => 0) ((⊥ : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) : Set _)
      ((⊥ : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) : Set _) univ emptyFraming stabilisedFraming = 1 := by
  rw [relSign_eq (isLinearMap_zero _) isFraming_emptyFraming isFraming_stabilisedFraming
    (μ := 1) (ν := 1) (a := 1) (b := 0) rfl rfl rfl rfl]
  have H := isFraming_stabilisedFraming.isUniquelySolvable_pad 0 (μ := 1) (ν := 1) rfl rfl
  have hψ : emptyFraming.padψ 1 = stabilisedFraming.padψ 1 := funext fun j => by
    simp [Border.padψ, emptyFraming, stabilisedFraming, Border.ψ]
  have hQ : emptyFraming.padQ 1 = stabilisedFraming.padQ 1 := funext fun u => funext fun i => by
    simp [Border.padQ, emptyFraming, stabilisedFraming, Border.Q]
  have hM : emptyFraming.padM 1 1 = stabilisedFraming.padM 1 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Border.padM, emptyFraming, stabilisedFraming, Border.M]
  rw [hψ, hQ, hM]
  rw [H.det_compMatrix_self (isLinearMap_zero _)]
  simp

/-- The unknown equal to an equation, then the value. -/
def stabilisedSum : StripBorder 1 :=
  ⟨1, 2, 0, fun u => ![0, (u (0, 0) 0).re], !![1; 0]⟩

/-- The value alone. -/
def plainSum : StripBorder 1 :=
  ⟨0, 1, Fin.elim0, fun u _ => (u (0, 0) 0).re, 0⟩

theorem append_eq :
    stabilisedFraming.append valueFraming = stabilisedSum ∧
      emptyFraming.append valueFraming = plainSum := by
  constructor
  · refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun u => funext fun i => ?_)
      (Matrix.ext fun i j => ?_))
    · fin_cases j; rfl
    · fin_cases i <;> rfl
    · fin_cases j; fin_cases i <;> rfl
  · refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    refine Prod.ext (funext fun j => j.elim0) (Prod.ext (funext fun u => funext fun i => ?_)
      (Matrix.ext fun i j => j.elim0))
    fin_cases i; rfl

theorem isFraming_plainSum :
    plainSum.IsFraming (fun _ => 0) (constantSections : Set _)
      ((⊥ : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) : Set _) univ := by
  refine ⟨fun j => j.elim0, fun _ => mem_univ _, fun u _ v _ => funext fun _ => ?_,
    fun c u _ => funext fun _ => ?_, fun f hf y => ?_⟩
  · exact Complex.add_re _ _
  · show (c • u (0, 0) 0).re = c * (u (0, 0) 0).re
    simp
  · obtain rfl : f = 0 := by simpa using hf
    let w : Fin 1 → ℝ := y
    refine ⟨(w 0 • unitSection, Fin.elim0), ⟨mem_constantSections.2 ⟨_, rfl⟩, Prod.ext ?_ ?_⟩, ?_⟩
    · show 0 + ∑ j : Fin 0, _ = _
      simp
    · funext i
      show (w 0 • unitSection (0, 0) 0).re + (0 : Matrix (Fin 1) (Fin 0) ℝ).mulVec _ i = w i
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      simp [unitSection]
    · rintro ⟨u, q⟩ ⟨hu, hq⟩
      obtain ⟨a, rfl⟩ := mem_constantSections.1 hu
      have h0 : (a • unitSection (0, 0) 0).re + (0 : Matrix (Fin 1) (Fin 0) ℝ).mulVec q 0 = w 0 :=
        congrFun (congrArg Prod.snd hq) (0 : Fin 1)
      have ha : a = w 0 := by simpa [unitSection, Matrix.mulVec, dotProduct] using h0
      exact Prod.ext (congrArg (fun c : ℝ => c • unitSection) ha) (funext fun i => i.elim0)

theorem isFraming_stabilisedSum :
    stabilisedSum.IsFraming (fun _ => 0) (constantSections : Set _)
      ((⊥ : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) : Set _) univ := by
  refine ⟨fun j => Submodule.zero_mem _, fun _ => mem_univ _, fun u _ v _ => ?_,
    fun c u _ => ?_, fun f hf y => ?_⟩
  · show (![0, ((u + v) (0, 0) 0).re] : Fin 2 → ℝ) =
      ![0, (u (0, 0) 0).re] + ![0, (v (0, 0) 0).re]
    funext i
    fin_cases i <;> simp
  · show (![0, ((c • u) (0, 0) 0).re] : Fin 2 → ℝ) = c • ![0, (u (0, 0) 0).re]
    funext i
    fin_cases i <;> simp
  · obtain rfl : f = 0 := by simpa using hf
    let w : Fin 2 → ℝ := y
    refine ⟨(w 1 • unitSection, fun _ => w 0), ⟨mem_constantSections.2 ⟨_, rfl⟩, Prod.ext ?_ ?_⟩, ?_⟩
    · show 0 + ∑ j : Fin 1, _ • (0 : ℝ × ℝ → Fin 1 → ℂ) = _
      simp
    · show (![0, (w 1 • unitSection (0, 0) 0).re] : Fin 2 → ℝ) +
        (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ).mulVec (fun _ => w 0) = w
      funext i
      fin_cases i <;> simp [unitSection, dotProduct]
    · rintro ⟨u, q⟩ ⟨hu, hq⟩
      obtain ⟨a, rfl⟩ := mem_constantSections.1 hu
      have h : (![0, (a • unitSection (0, 0) 0).re] : Fin 2 → ℝ) +
        (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ).mulVec q = w := congrArg Prod.snd hq
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [unitSection, Matrix.mulVec, dotProduct] at h0 h1
      refine Prod.ext (by rw [h1]) (funext fun i => ?_)
      show (show Fin 1 → ℝ from q) i = w 0
      rw [Subsingleton.elim (α := Fin 1) i 0]
      exact (Finset.sum_singleton (fun x => q x) _).symm.trans h0

theorem pad_values (u : ℝ × ℝ → Fin 1 → ℂ) :
    (stabilisedSum.padψ 1 = 0 ∧ plainSum.padψ 1 = 0) ∧
      (stabilisedSum.padQ 2 u = ![0, (u (0, 0) 0).re] ∧
        plainSum.padQ 2 u = ![(u (0, 0) 0).re, 0]) ∧
      stabilisedSum.padM 1 2 = !![1; 0] ∧ plainSum.padM 1 2 = !![0; 1] := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · funext j; fin_cases j; rfl
  · funext j; fin_cases j; rfl
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · ext i j; fin_cases j; fin_cases i <;> rfl
  · ext i j; fin_cases j; fin_cases i <;> rfl

/-- Followed by one equation, the two framings of the first operator differ. -/
theorem relSign_append_stabilised :
    relSign (fun _ => 0) (constantSections : Set _)
      ((⊥ : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) : Set _) univ
      (stabilisedFraming.append valueFraming) (emptyFraming.append valueFraming) = -1 := by
  rw [append_eq.1, append_eq.2, relSign_eq (isLinearMap_zero _) isFraming_stabilisedSum
    isFraming_plainSum (μ := 1) (ν := 2) (a := 0) (b := 1) rfl rfl rfl rfl]
  have H := isFraming_plainSum.isUniquelySolvable_pad 1 (μ := 1) (ν := 2) rfl rfl
  have hv := pad_values
  have hs : ∀ y : Fin 2 → ℝ, Border.solve (fun _ => 0) (constantSections : Set _)
      (plainSum.padψ 1) (plainSum.padQ 2) (plainSum.padM 1 2) (0, y) =
        (y 0 • unitSection, fun _ => y 1) := fun y =>
    Border.solve_eq (H.existsUnique 0 (Submodule.zero_mem _) y)
      ⟨mem_constantSections.2 ⟨_, rfl⟩, by
        refine Prod.ext ?_ ?_
        · simp [Border.extend, (hv 0).1.2]
        · funext i
          fin_cases i <;>
            simp [Border.extend, (hv _).2.1.2, (hv 0).2.2.2, unitSection,
              dotProduct]⟩
  rw [(hv 0).1.2, (hv 0).2.2.2] at hs
  let e : Fin 3 ≃ Fin 1 ⊕ Fin 2 := (finSumFinEquiv (m := 1) (n := 2)).symm
  have h : (Border.compMatrix (fun _ => 0) (constantSections : Set _) (stabilisedSum.padψ 1)
      (plainSum.padψ 1) (stabilisedSum.padQ 2) (plainSum.padQ 2) (stabilisedSum.padM 1 2)
      (plainSum.padM 1 2)).submatrix e e = !![1, 0, 1; 0, 0, 1; 0, 1, 0] := by
    have e0 : e 0 = Sum.inl 0 := rfl
    have e1 : e 1 = Sum.inr 0 := rfl
    have e2 : e 2 = Sum.inr 1 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e0, e1, e2, Border.compMatrix, (hv 0).1.1, (hv 0).1.2, hs, (hv _).2.1.1,
        (hv _).2.1.2, (hv 0).2.2.1, (hv 0).2.2.2, unitSection, Matrix.one_apply, dotProduct]
  rw [← Matrix.det_submatrix_equiv_self e, h, Matrix.det_fin_three]
  simp

end FloerAnalysis.Orientation
