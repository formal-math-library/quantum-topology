/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.SingleColours
import Canon.Lemmas.CircleCore.States.StatePaths
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarSurfaces

/-!
# Surfaces up to the bounding circle as surfaces with levels

A planar surface from the circles round some discs up to the bounding circle has two levels, its
ends. Surfaces with the same ends are positions of each other.

## Main definitions

* `AdditionalLemmas.Discs.SurfaceFamily.stack`: the surface with its levels.
* `AdditionalLemmas.Discs.SurfaceFamily.colouring`: the surface in one colour.
* `AdditionalLemmas.Discs.SurfaceFamily.motion`: its positions.
-/

open CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set Simplicial
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas

open CircleCore

namespace Discs.SurfaceFamily

variable {l : ℕ} (Z : SurfaceFamily l)

/-- The two levels. -/
def levels : Fin 2 → ℝ := ![Z.level, 0]

theorem monotone_levels : Monotone Z.levels :=
  Fin.monotone_iff_le_succ.2 fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    exact Z.level_nonpos

/-- The heights of the surfaces with the same ends. -/
def heights : Set (ℝ × ℝ → ℝ) :=
  {h | ContDiff ℝ ∞ h ∧ IsCut (fun d : Z.discs => discHeight d.1) Z.level h ∧
    IsCut (fun _ : Unit => circleHeight) 0 h}

theorem height_mem (i : Fin (l + 1)) : Z.height i ∈ Z.heights :=
  ⟨Z.contDiff i, Z.isCut i, Z.isCut_zero i⟩

variable {Z}

theorem exists_fderiv_ne_zero {h : ℝ × ℝ → ℝ} (hh : h ∈ Z.heights) (j : Fin 2) (q : ℝ × ℝ)
    (hq : h q ∈ Icc (Z.levels j) (Z.levels j + 1)) : ∃ v, fderiv ℝ h q v ≠ 0 := by
  fin_cases j
  · exact hh.2.1.exists_fderiv_ne_zero (fun d => (contDiff_discHeight d.1).continuous)
      (fun d q hq => exists_fderiv_discHeight_ne_zero (by linarith [hq.1])) hq.1 hq.2
  · exact hh.2.2.exists_fderiv_ne_zero (fun _ => contDiff_circleHeight.continuous)
      (fun _ q hq => exists_fderiv_circleHeight_ne_zero (by linarith [hq.1])) hq.1 hq.2

/-- At their ends the surfaces agree. -/
theorem eq_iff_of_mem {h h' : ℝ × ℝ → ℝ} (hh : h ∈ Z.heights) (hh' : h' ∈ Z.heights) (j : Fin 2)
    {t : ℝ} (ht : t ∈ Icc (Z.levels j) (Z.levels j + 1)) (q : ℝ × ℝ) : h q = t ↔ h' q = t := by
  fin_cases j
  · exact (hh.2.1.eq_iff ht.1 ht.2).trans (hh'.2.1.eq_iff ht.1 ht.2).symm
  · exact (hh.2.2.eq_iff ht.1 ht.2).trans (hh'.2.2.eq_iff ht.1 ht.2).symm

theorem convex_heights : Convex ℝ Z.heights := by
  intro h hh h' hh' a b ha hb hab
  have hw : ∀ i : Fin 2, 0 ≤ ![a, b] i := Fin.forall_fin_two.2 ⟨ha, hb⟩
  have hs : ∑ i, ![a, b] i = 1 := Fin.sum_univ_two _ |>.trans hab
  have key {ι : Type} {g : ι → ℝ × ℝ → ℝ} {c : ℝ} (e : IsCut g c h) (e' : IsCut g c h') :
      IsCut g c (a • h + b • h') := by
    have H := IsCut.sum (c := fun _ : Fin 2 => c) (h := ![h, h']) (Fin.forall_fin_two.2 ⟨e, e'⟩) hw
      hs
    rw [← Finset.sum_mul, hs, one_mul] at H
    convert H using 1
    ext q
    simp
  exact ⟨(contDiff_const.smul hh.1).add (contDiff_const.smul hh'.1), key hh.2.1 hh'.2.1,
    key hh.2.2 hh'.2.2⟩

/-- The disc of the bounding circle with a small margin. -/
def innerPlate : Set (ℝ × ℝ) := {q | circleHeight q ≤ 9 / 8}

theorem isClosed_innerPlate : IsClosed innerPlate :=
  isClosed_le contDiff_circleHeight.continuous continuous_const

theorem mem_interior_of_circleHeight_lt {q : ℝ × ℝ} {c : ℝ} (hq : circleHeight q < c) :
    q ∈ interior {q | circleHeight q ≤ c} :=
  interior_maximal (fun _ (h : _ < _) => h.le)
    (isOpen_lt contDiff_circleHeight.continuous continuous_const) hq

theorem innerPlate_subset : innerPlate ⊆ interior plate := fun q hq =>
  mem_interior_plate (lt_of_le_of_lt (show circleHeight q ≤ 9 / 8 from hq) (by norm_num))

theorem mem_interior_innerPlate {h : ℝ × ℝ → ℝ} (hh : h ∈ Z.heights) {q : ℝ × ℝ}
    (hq : h q ≤ Z.levels (Fin.last 1) + 1) : q ∈ interior innerPlate := by
  refine mem_interior_of_circleHeight_lt ?_
  by_contra hq'
  exact (hh.2.2.above fun _ => not_lt.1 hq').not_ge hq

variable (Z)

/-- **The surface with its levels.** -/
def stack (i : Fin (l + 1)) : Stack 1 where
  M := Z.height i
  c := Z.levels
  contDiff := Z.contDiff i
  mono := Z.monotone_levels
  regular := exists_fderiv_ne_zero (Z.height_mem i)

/-- **The positions of the surface.** -/
def motion (i : Fin (l + 1)) : (Z.stack i).Motion innerPlate where
  carrier := Z.heights
  mem := Z.height_mem i
  convex := convex_heights
  contDiff _ hM := hM.1
  regular _ := exists_fderiv_ne_zero
  isInside _ hM _ := mem_interior_innerPlate hM
  subset := innerPlate_subset.trans interior_subset

/-- **The surface in one colour.** -/
def colouring (i : Fin (l + 1)) : Colouring (Z.stack i) 1 :=
  (Z.stack i).colouring (P := plate) (fun _ hq => interior_mono
    (innerPlate_subset.trans interior_subset) (mem_interior_innerPlate (Z.height_mem i) hq))
    isCompact_plate subset_rfl

/-- The cuts of the surface. -/
theorem cuts_eq : Z.bordism.1.1 = levelCuts Z.levels Z.monotone_levels l := by
  have h₀ (j : Fin 2) (p) := Z.cut_zero j p
  refine funext fun i => ?_
  fin_cases i
  · refine IntSimplex.ext (funext fun j => funext fun p => ?_) (funext fun j => funext fun p => ?_)
    · change Fin 2 at j
      fin_cases j
      · exact (h₀ 0 p).1
      · exact (h₀ 1 p).1
    · change Fin 2 at j
      fin_cases j
      · exact (h₀ 0 p).2
      · exact (h₀ 1 p).2
  · exact IntSimplex.ext (funext fun j => funext fun p => (Z.cut_one j p).1)
      (funext fun j => funext fun p => (Z.cut_one j p).2)
  · exact IntSimplex.ext (funext fun j => funext fun p => (Z.cut_two j p).1)
      (funext fun j => funext fun p => (Z.cut_two j p).2)

variable {Z} in
/-- A position of a surface as a bordism is that of its colour. -/
theorem bordism_colouring_of_eq {Z' : SurfaceFamily 0} (hl : Z'.level = Z.level) {i : Fin (l + 1)}
    (hh : Z'.height 0 = Z.height i) : (Z.colouring i).bordism 0 = Z'.bordism := by
  have hI : levelCuts Z.levels Z.monotone_levels 0 = Z'.bordism.1.1 := by
    have key {c c' : Fin 2 → ℝ} (h : c = c') (hc hc') : levelCuts c hc 0 = levelCuts c' hc' 0 := by
      subst h
      rfl
    exact (key (congrArg (![·, 0]) hl.symm) _ _).trans Z'.cuts_eq.symm
  refine (toTuple_eq_of_iff hI fun s x t _ => ?_).trans Z'.toTuple_family
  have hs := ExtSimplex.sum_mixWeight s
  rw [Fin.sum_univ_one] at hs
  change Z.height i (x, t 0) = t 1 ↔ ∑ i, ExtSimplex.mixWeight i s.1 * Z'.height i (x, t 0) = t 1
  rw [Fin.sum_univ_one, hs, one_mul, hh]

/-- The surface as a bordism is that of its colour. -/
theorem bordism_colouring (Z : SurfaceFamily 0) : (Z.colouring 0).bordism 0 = Z.bordism :=
  bordism_colouring_of_eq rfl rfl

/-- The surfaces over a simplex as a moving surface. -/
theorem bordism_motion (i : Fin (l + 1)) :
    Stack.Motion.bordism (C := Z.motion i) (M := Z.height) Z.height_mem = Z.bordism := by
  rw [← Z.toTuple_family]
  exact toTuple_eq_of_iff Z.cuts_eq.symm fun _ _ _ _ => Iff.rfl

/-- The lines of the bounding circle run beside the surface. -/
theorem isBetween_colouring (i : Fin (l + 1)) :
    ((Z.colouring i).site fun _ => 𝟙 ⦋1⦌).IsBetween ![(0, 1 / 4), (3 / 4, 1)] where
  lt j := by
    fin_cases j
    · exact (by norm_num : (0 : ℝ) < 1 / 4)
    · exact (by norm_num : (3 / 4 : ℝ) < 1)
  mono := Fin.monotone_iff_le_succ.2 fun j => by
    obtain rfl := Fin.fin_one_eq_zero j
    exact ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4), (by norm_num : (1 / 4 : ℝ) ≤ 1)⟩
  left j q hq := by
    obtain ⟨_, hj, hq'⟩ := mem_iUnion₂.1 hq
    obtain rfl : j = 1 := hj
    exact (mem_Ioo_of_mem_plate hq').2
  right j q hq := by
    obtain ⟨_, hj, hq'⟩ := mem_iUnion₂.1 hq
    obtain rfl : j = 0 := hj
    exact (mem_Ioo_of_mem_plate hq').1

/-- **There are sheets over the surface** that agree with it over the inner plate. -/
theorem exists_sheet (i : Fin (l + 1)) :
    ∃ v : (Z.colouring i).Sheets, ∀ q ∈ innerPlate, v.1.2 q = Z.height i q := by
  have hX : ((Z.colouring i).site fun _ => 𝟙 ⦋1⦌).pit = plate := iUnion_const (ι := Fin 1) plate
  obtain ⟨r, u, hu, hu'⟩ := (Stack.eventually_exists_over (Z := Z.stack i)
    (Z.isBetween_colouring i) isClosed_innerPlate (hX.symm ▸ innerPlate_subset)
    fun q _ hq => mem_interior_innerPlate (Z.height_mem i) hq).exists
  exact ⟨⟨_, hu'⟩, hu.eq⟩

end Discs.SurfaceFamily

end AdditionalLemmas

end
