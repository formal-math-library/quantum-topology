import Canon.Lemmas.TangleGeneral.SmoothFaces

/-!
# Smooth functions on extended simplices

Functions on an extended simplex are smooth when they are smooth in the coordinates after the
first, so composites and pairs of smooth functions are smooth.  Continuous functions are
approximated by smooth ones, and a function smooth on a face agrees there with a smooth one.

## Main results

* `CobordismProgram.RoundDiscs.exists_isSmooth_eq_on_face`: agreement on a face.
* `CobordismProgram.RoundDiscs.exists_isSmooth_dist_lt`: the approximation.
-/

open HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismProgram.RoundDiscs

variable {l : ℕ}

/-- The point with the given coordinates after the first. -/
def coordInv (v : Fin l → ℝ) : ExtSimplex l :=
  ⟨Fin.cons (1 - ∑ i, v i) v, by simp [Fin.sum_univ_succ]⟩

/-- The coordinates vary smoothly. -/
theorem contDiff_coordInv_val : ContDiff ℝ ∞ fun v : Fin l → ℝ => (coordInv v).1 :=
  contDiff_pi.2 (Fin.cases (by simp only [coordInv, Fin.cons_zero]; fun_prop)
    fun i => by simp only [coordInv, Fin.cons_succ]; fun_prop)

/-- The coordinates after the first determine the point. -/
theorem coordInv_succ (s : ExtSimplex l) : coordInv (fun i => s.1 i.succ) = s := by
  refine ExtSimplex.ext (funext (Fin.cases ?_ fun i => by simp [coordInv]))
  have := s.sum_eq_one
  rw [Fin.sum_univ_succ] at this
  simp [coordInv]
  linarith

/-- A function smooth in the coordinates is smooth. -/
theorem isSmooth_of_contDiff_coordInv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ExtSimplex l → F} (hg : ContDiff ℝ ∞ fun v => g (coordInv v)) : ExtSimplex.IsSmooth g :=
  ⟨fun x => g (coordInv fun i => x i.succ),
    hg.comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ),
    fun s => congrArg g (coordInv_succ s)⟩

/-- A smooth function is smooth in the coordinates. -/
theorem contDiff_coordInv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ExtSimplex l → F} (hg : ExtSimplex.IsSmooth g) : ContDiff ℝ ∞ fun v => g (coordInv v) :=
  hg.comp_curve contDiff_coordInv_val

/-- A smooth function is continuous. -/
theorem continuous_of_isSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ExtSimplex l → F} (hg : ExtSimplex.IsSmooth g) : Continuous g := by
  obtain ⟨G, hG, hGg⟩ := hg
  exact (hG.continuous.comp continuous_subtype_val).congr hGg

/-- A smooth map followed by one that is smooth at its values is smooth. -/
theorem isSmooth_comp {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {g : ExtSimplex l → F} (hg : ExtSimplex.IsSmooth g)
    {φ : F → H} (hφ : ∀ s, ContDiffAt ℝ ∞ φ (g s)) : ExtSimplex.IsSmooth fun s => φ (g s) :=
  isSmooth_of_contDiff_coordInv (contDiff_iff_contDiffAt.2 fun v =>
    (hφ _).comp (g := φ) v (contDiff_coordInv hg).contDiffAt)

/-- Two smooth maps as one. -/
theorem isSmooth_prod {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {g : ExtSimplex l → F} (hg : ExtSimplex.IsSmooth g)
    {h : ExtSimplex l → H} (hh : ExtSimplex.IsSmooth h) :
    ExtSimplex.IsSmooth fun s => (g s, h s) :=
  isSmooth_of_contDiff_coordInv ((contDiff_coordInv hg).prodMk (contDiff_coordInv hh))

/-- **Smooth approximation** on an extended simplex. -/
theorem exists_isSmooth_dist_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ExtSimplex l → F} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ExtSimplex l → F, ExtSimplex.IsSmooth a ∧ ∀ s, dist (a s) (f s) < ε := by
  obtain ⟨a, ha, hd, -⟩ := TangleGeneral.exists_isSmooth_near (F := ∅) hf (by simp) hε
  exact ⟨a, ha, fun s => (dist_eq_norm (a s) (f s)).trans_lt (hd s)⟩

/-- A function smooth on a face agrees there with a smooth one. -/
theorem exists_isSmooth_eq_on_face {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (j : Fin (m + 2)) {f : ExtSimplex (m + 1) → F}
    (hf : ExtSimplex.IsSmooth fun z => f (ExtSimplex.map j.succAbove z)) :
    ∃ g : ExtSimplex (m + 1) → F, ExtSimplex.IsSmooth g ∧
      ∀ s : ExtSimplex (m + 1), s.1 j = 0 → g s = f s :=
  ⟨fun s => f (ExtSimplex.map j.succAbove (ExtSimplex.faceProj j s)),
    hf.comp_map (Function.invFun j.succAbove),
    fun s hs => congrArg f (ExtSimplex.map_faceProj j s hs)⟩

end CobordismProgram.RoundDiscs

end
