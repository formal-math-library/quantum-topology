/-
Tests of normal loops on cusps and of the equations read off from them.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.ComplementaryLemmas.CuspLoop.PeripheralFlattening
import Canon.Lemmas.Checks.CuspLoop.TorusGenerators
import Canon.Lemmas.Checks.KnotResurgence.CuspLoop
import Canon.Lemmas.Checks.KnotResurgence.DevelopingHolonomy
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Lemmas.KnotResurgence.FigureEightMeridians
import Canon.Lemmas.KnotResurgence.IndexStructureExamples
import Canon.Lemmas.ThreeDIndex.EdgeEnds
import Canon.Lemmas.TuraevViro.IdealExamples
import Canon.Lemmas.TuraevViro.TurnedFigureEight
import Canon.Lemmas.KnotResurgence.SimpleLoops
import Canon.Lemmas.ThreeDIndex.Models
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Tests: cusp loops, holonomies, complete shapes and combinatorial flattenings

* The index of the parameter of an edge agrees with the cross-ratio at that edge, for both
  orientations of the ordering.
* Consecutive segments of every loop meet in the glued space, so every loop has a realization;
  there are no loops where no vertex is ideal.
* The figure-eight triangulation is one-cusped; gluings that are not oriented, have a spherical
  cusp, are empty or have two components are not.
* The circle around an end of an edge, counterclockwise from the cusp, gives the equation of that
  edge; the short loop of the figure-eight knot has the row of the meridian of the sources.
* The longitude of the figure-eight knot has the holonomy of the source, starting at another step
  changes nothing, and parallel meridians have one holonomy on the solutions of the edge equations.
* Normal loops are the closed curves on the cusps that cut off one corner of each triangle they
  enter, and the holonomy is the factor by which the developing map scales the cusp along them.
* On every triangulation with torus cusps the holonomy belongs to the homotopy class of the curve,
  it has to be asked for generators of the groups of the cusps only, and every peripheral simple
  closed curve has a flattening.
* The complete shapes of the figure-eight knot are the regular one and its conjugate, and its
  flattenings along the short loop are the family of the sources; they do not change when the
  loop is moved across the end of an edge or reversed, and the circle around an end has none.
-/

noncomputable section

open Finset UpperHalfSpace
open scoped MatrixGroups OnePoint

namespace TuraevViro.GluedTetrahedra.CuspLoopSanity

open IdealExamples FigureEightCusp

/-! ### The parameter of an edge -/

theorem parameterIndex_values :
    TetEdge.parameterIndex ⟨{0, 1}, rfl⟩ = 0 ∧ TetEdge.parameterIndex ⟨{2, 3}, rfl⟩ = 0 ∧
      TetEdge.parameterIndex ⟨{0, 2}, rfl⟩ = 1 ∧ TetEdge.parameterIndex ⟨{1, 3}, rfl⟩ = 1 ∧
      TetEdge.parameterIndex ⟨{0, 3}, rfl⟩ = 2 ∧ TetEdge.parameterIndex ⟨{1, 2}, rfl⟩ = 2 := by
  decide

theorem even_cases (π : Equiv.Perm (Fin 4)) (h : Equiv.Perm.sign π = 1) :
    ⇑π ∈ ({![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![1, 0, 3, 2], ![1, 2, 0, 3],
      ![1, 3, 2, 0], ![2, 0, 1, 3], ![2, 1, 3, 0], ![2, 3, 0, 1], ![3, 0, 2, 1], ![3, 1, 0, 2],
      ![3, 2, 1, 0]} : Finset (Fin 4 → Fin 4)) := by
  revert π; decide +kernel

/-- The parameter of the edge from the first to the second vertex of an even ordering is the
cross-ratio of the four vertices in that order. -/
theorem edgeParameters_leadingEdge (π : Equiv.Perm (Fin 4)) (hπ : Equiv.Perm.sign π = 1)
    (z : ℂ) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    edgeParameters z (leadingEdge π).parameterIndex =
      shapeParameter ((![∞, (0 : ℂ), (1 : ℂ), z] : Fin 4 → OnePoint ℂ) (π 0))
        ((![∞, (0 : ℂ), (1 : ℂ), z] : Fin 4 → OnePoint ℂ) (π 1))
        ((![∞, (0 : ℂ), (1 : ℂ), z] : Fin 4 → OnePoint ℂ) (π 2))
        ((![∞, (0 : ℂ), (1 : ℂ), z] : Fin 4 → OnePoint ℂ) (π 3)) := by
  have a : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have b : z - 1 ≠ 0 := sub_ne_zero.2 h1
  have hc := even_cases π hπ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp +decide [h, leadingEdge, TetEdge.parameterIndex, edgeParameters, shapeParameter,
      show ({1, 0} : Finset (Fin 4)) = {0, 1} by decide,
      show ({2, 0} : Finset (Fin 4)) = {0, 2} by decide,
      show ({2, 1} : Finset (Fin 4)) = {1, 2} by decide,
      show ({3, 0} : Finset (Fin 4)) = {0, 3} by decide,
      show ({3, 1} : Finset (Fin 4)) = {1, 3} by decide,
      show ({3, 2} : Finset (Fin 4)) = {2, 3} by decide] <;>
    field_simp <;> ring

/-! ### Consecutive segments meet -/

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- Two glued triangles have the middles of their glued sides in common. -/
theorem segmentPoint_zero_eq (π π' g : Equiv.Perm (Fin 4)) (h2 : π' 2 = g (π 3))
    (h0 : π' 0 = g (π 0)) :
    CuspLoop.segmentPoint π' 0 = CuspLoop.segmentPoint π 1 ∘ g.symm :=
  CuspLoop.segmentPoint_zero_eq π π' g h2 h0

/-- The end of each segment of a loop is glued to the beginning of the next one. -/
theorem mk_segmentPoint_one (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    (Quot.mk (TuraevViro.GlueStep T.side T.perm T.ideal) ⟨(L.step i).1,
        ⟨CuspLoop.segmentPoint (L.step i).2 1, CuspLoop.segmentPoint_mem _ _ _⟩⟩) =
      Quot.mk (TuraevViro.GlueStep T.side T.perm T.ideal) ⟨(L.step (i + 1)).1,
        ⟨CuspLoop.segmentPoint (L.step (i + 1)).2 0, CuspLoop.segmentPoint_mem _ _ _⟩⟩ :=
  L.mk_segmentPoint_one i

/-- Every loop has a realization: its segments close up to a closed path. -/
theorem exists_isRealization (L : T.CuspLoop) :
    ∃ (x : M) (γ : Path x x), L.IsRealization γ :=
  L.exists_isRealization

/-- A loop leaves through one side of a face and enters through the other. -/
theorem exists_face_between {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M)
    (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    ∃ f s, T.side (f, s) = ((L.step i).1, (L.step i).2 3) ∧
      T.side (f, !s) = ((L.step (i + 1)).1, (L.step (i + 1)).2 2) :=
  ⟨(T.side.symm ((L.step i).1, (L.step i).2 3)).1, (T.side.symm ((L.step i).1, (L.step i).2 3)).2,
    Equiv.apply_symm_apply _ _, (L.tet_step_succ i).symm⟩

/-- Every step of a loop is at an ideal vertex, so a triangulation without ideal vertices has no
loops. -/
theorem isEmpty_of_not_ideal (h : ∀ t a, ¬T.ideal t a) : IsEmpty T.CuspLoop :=
  ⟨fun L => h _ _ (L.ideal_step 0)⟩

/-- The doubled tetrahedron without ideal vertices has no truncation triangles and no loops. -/
theorem isEmpty_loop_doubled_nonIdeal :
    IsEmpty (doubledTetrahedron fun _ => False).CuspLoop :=
  isEmpty_of_not_ideal _ fun _ _ => id

/-! ### The figure-eight knot -/

theorem isOrientedIdeal_figureEight : figureEight.IsOrientedIdeal :=
  FigureEightCusp.isOrientedIdeal_figureEight

theorem not_isOrientedIdeal_doubled : ¬doubled.IsOrientedIdeal := fun h =>
  absurd ((map_one Equiv.Perm.sign).symm.trans (h.2 0)) (by decide)

theorem not_isOrientedIdeal_of_not_ideal (t : T.Tet) (a : Fin 4) (h : ¬T.ideal t a) :
    ¬T.IsOrientedIdeal := fun h' => h (h'.1 t a)

/-- The loop is closed only after both tetrahedra have been visited. -/
theorem exists_loop_figureEight : ∃ L : figureEight.CuspLoop,
    Function.Injective (fun i => ((L.step i).1, (L.step i).2 0)) ∧
      L.cornerCount false 0 = -1 ∧ L.cornerCount true 1 = 1 :=
  ⟨shortLoop, by decide +kernel, by rw [cornerCount_shortLoop]; rfl,
    by rw [cornerCount_shortLoop]; rfl⟩

theorem n_ne_zero (L : figureEight.CuspLoop) : L.n ≠ 0 := fun h => by
  have h1 := L.tet_step_succ 0
  have e : (0 + 1 : Fin (L.n + 1)) = 0 := Fin.ext (by simp [h])
  rw [e] at h1
  have : ∀ (t : Bool) (b : Fin 4), (figureEight.neighbourSide t b).1 = !t := by decide +kernel
  have h2 := congrArg Prod.fst h1
  rw [this] at h2
  cases hh : (L.step 0).1 <;> simp_all

/-- The circle around the end of an edge, counterclockwise from the cusp, has the incidence numbers
of that edge as its counts. -/
theorem cornerCount_linkingLoop (first : Bool) (t : Bool) (j : Fin 3) :
    (linkingLoop first).cornerCount t j =
      (figureEight.edgeCount
        (figureEight.edge false (if first then ⟨{0, 1}, rfl⟩ else ⟨{0, 2}, rfl⟩)) t j : ℤ) := by
  cases first <;>
    simp only [Bool.false_eq_true, if_false, if_true, edgeCount_figureEight] <;>
    (revert t j; simp only [CuspLoop.cornerCount]; intro t j) <;>
    fin_cases t <;> fin_cases j <;> simp +decide

/-- A loop that starts on the corner at `0` of the triangle at `∞` of the standard tetrahedron,
from the side towards `1` to the side towards `z`, and goes on around it counts `+1` there. -/
theorem exists_counterclockwise_loop : ∃ L : figureEight.CuspLoop,
    L.n = 5 ∧ L.step 0 = (false, Equiv.swap 2 3) ∧ L.cornerCount false 0 = 2 :=
  ⟨linkingLoop true, rfl, by decide +kernel, by
    rw [cornerCount_linkingLoop]; simp [FigureEightCusp.edgeCount_figureEight]⟩

/-- Its holonomy is the product of the parameters around the edge. -/
theorem holonomy_linkingLoop (first : Bool) (z : Bool → ℂ) :
    (linkingLoop first).holonomy z = ∏ t : Bool, ∏ j, edgeParameters (z t) j ^
      figureEight.edgeCount
        (figureEight.edge false (if first then ⟨{0, 1}, rfl⟩ else ⟨{0, 2}, rfl⟩)) t j := by
  simp only [CuspLoop.holonomy, cornerCount_linkingLoop, zpow_natCast]

set_option synthInstance.maxSize 1024 in
/-- Turning always counterclockwise from the corner on the edge `{0, 1}` of the first tetrahedron,
a loop of six steps gives the equation `z² z' w w''² = 1` of that edge, and not its inverse. -/
theorem holonomy_counterclockwise (L : figureEight.CuspLoop) (hn : L.n = 5)
    (h0 : L.step 0 = (false, Equiv.swap 2 3)) (hs : ∀ i, Equiv.Perm.sign (L.step i).2 = -1)
    (z : Bool → ℂ) :
    L.holonomy z = z false ^ 2 * (1 / (1 - z false)) * z true * (1 - 1 / z true) ^ 2 := by
  obtain ⟨n, step, hid, ht, hv⟩ := L
  subst hn
  have first : (linkingLoop true).step 0 = (false, Equiv.swap (2 : Fin 4) 3) := by decide +kernel
  have next : ∀ (i : Fin (5 + 1)) (t : Bool) (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = -1 →
      (t, π 2) = figureEight.neighbourSide ((linkingLoop true).step i).1
        (((linkingLoop true).step i).2 3) →
      π 0 = figureEight.gluingPerm ((linkingLoop true).step i).1
        (((linkingLoop true).step i).2 3) (((linkingLoop true).step i).2 0) →
      (linkingLoop true).step (i + 1) = (t, π) := by
    decide +kernel
  have hstep : step = (linkingLoop true).step := by
    funext i
    induction i using Fin.induction with
    | zero => exact h0.trans first.symm
    | succ i ih =>
      rw [← Fin.coeSucc_eq_succ]
      refine (next _ _ _ (hs _) ?_ ?_).symm
      · rw [← ih]
        exact ht _
      · rw [← ih]
        exact hv _
  have hc : ∀ t j, CuspLoop.cornerCount ⟨5, step, hid, ht, hv⟩ t j =
      (linkingLoop true).cornerCount t j := fun t j => by
    subst hstep
    rfl
  show ∏ t : Bool, ∏ j, edgeParameters (z t) j ^ _ = _
  simp only [hc, cornerCount_linkingLoop, Fintype.prod_bool, Fin.prod_univ_three, if_true,
    fun t j => (edgeCount_figureEight t j).1]
  simp [edgeParameters]
  ring

/-- The holonomy of the short loop is `w' / z`: the meridian row of the sources. -/
theorem holonomy_shortLoop (z : Bool → ℂ) :
    shortLoop.holonomy z = (z false)⁻¹ * (1 / (1 - z true)) := by
  simp [CuspLoop.holonomy, cornerCount_shortLoop, Fin.prod_univ_three, edgeParameters, mul_comm]

/-- The short loop run backwards. -/
@[reducible] def shortLoopBack : figureEight.CuspLoop where
  n := 1
  step := ![(true, ofValues ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide)),
    (false, Equiv.swap 2 3)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- Backwards, the corner counts change sign. -/
theorem cornerCount_shortLoopBack (t : Bool) (j : Fin 3) :
    shortLoopBack.cornerCount t j = -shortLoop.cornerCount t j := by
  rw [cornerCount_shortLoop]
  revert t j
  simp only [CuspLoop.cornerCount]
  intro t j
  fin_cases t <;> fin_cases j <;> simp +decide

/-- Backwards, the holonomy is inverted. -/
theorem holonomy_shortLoopBack (z : Bool → ℂ) :
    shortLoopBack.holonomy z = (shortLoop.holonomy z)⁻¹ := by
  simp [CuspLoop.holonomy, cornerCount_shortLoopBack, zpow_neg, Finset.prod_inv_distrib]

/-- Every loop has holonomy `1` at two regular tetrahedra, and `1` is no constant of the loop. -/
theorem holonomy_figureEight (L : figureEight.CuspLoop) :
    L.holonomy (fun _ => ω) = 1 ∧ shortLoop.holonomy (fun _ => -1) = -1 / 2 :=
  ⟨FigureEightCusp.holonomy_figureEight L, by rw [holonomy_shortLoop]; norm_num⟩

/-- In numbers: every normal loop on the cusp has holonomy `1` where both tetrahedra have the shape
`(1 + i √3) / 2` of the regular ideal tetrahedron. -/
theorem holonomy_regular (L : figureEight.CuspLoop) :
    L.holonomy (fun _ => ⟨1 / 2, Real.sqrt 3 / 2⟩) = 1 :=
  (holonomy_figureEight L).1

/-- Among loops of two steps the corner counts `-1` and `1` at two parameters fix the holonomy,
`-1 / 2` at the shapes `-1`. -/
theorem holonomy_two_steps (L : figureEight.CuspLoop) (hn : L.n = 1)
    (h0 : L.cornerCount false 0 = -1) (h1 : L.cornerCount true 1 = 1) :
    L.holonomy (fun _ => -1) = -1 / 2 := by
  have hb : ∀ (t : Bool) (b : Fin 4), (figureEight.neighbourSide t b).1 = !t := by decide +kernel
  obtain ⟨n, step, hid, ht, hv⟩ := L
  subst hn
  have hs : (step 1).1 = !(step 0).1 := (congrArg Prod.fst (ht 0)).trans (hb _ _)
  have key : ∀ a b : Bool × Equiv.Perm (Fin 4), b.1 = (!a.1) →
      let c : Bool → Fin 3 → ℤ := fun t j =>
        (if a.1 = t ∧ (leadingEdge a.2).parameterIndex = j then
          -(Equiv.Perm.sign a.2 : ℤ) else 0) +
        (if b.1 = t ∧ (leadingEdge b.2).parameterIndex = j then
          -(Equiv.Perm.sign b.2 : ℤ) else 0)
      c false 0 = -1 → c true 1 = 1 →
        ∀ t j, c t j = if t then ![0, 1, 0] j else ![-1, 0, 0] j := by
    decide +kernel
  have h2 : ∀ F : Fin (1 + 1) → ℤ, ∑ i, F i = F 0 + F 1 := Fin.sum_univ_two
  simp only [CuspLoop.cornerCount, h2] at h0 h1
  have hc : ∀ t j, CuspLoop.cornerCount ⟨1, step, hid, ht, hv⟩ t j =
      if t then ![0, 1, 0] j else ![-1, 0, 0] j := fun t j => by
    refine Eq.trans ?_ (key (step 0) (step 1) hs ?_ ?_ t j)
    · simp only [CuspLoop.cornerCount, h2]
    · convert h0 using 3
    · convert h1 using 3
  show ∏ t : Bool, ∏ j, edgeParameters (-1) j ^ _ = _
  simp only [hc, Fintype.prod_bool, Fin.prod_univ_three]
  simp [edgeParameters]
  norm_num

/-- A longitude of the figure-eight knot: eight steps, four in each tetrahedron. -/
@[reducible] def longLoop : figureEight.CuspLoop where
  n := 7
  step := ![
    (false, ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)),
    (true, ofValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)),
    (false, ofValues ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)),
    (true, ofValues ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)),
    (false, ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide)),
    (true, ofValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)),
    (false, ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)),
    (true, ofValues ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The corner counts of the longitude. -/
theorem cornerCount_longLoop (t : Bool) (j : Fin 3) :
    longLoop.cornerCount t j = if t then ![-2, 0, -2] j else ![2, 2, 0] j := by
  revert t j
  simp only [CuspLoop.cornerCount]
  intro t j
  fin_cases t <;> fin_cases j <;> simp +decide

/-- The value of the source at the longitude `α` of the figure-eight knot: the square of
`z₂ z₃ / (w₂ w₃)`, for the first tetrahedron with `z₂ = z`, `z₃ = 1 / (1 - z)` and the second
with `w₂ = 1 - 1 / w`, `w₃ = w`. -/
theorem holonomy_longLoop (z : Bool → ℂ) :
    longLoop.holonomy z = (edgeParameters (z false) 0 * edgeParameters (z false) 1 /
      (edgeParameters (z true) 2 * edgeParameters (z true) 0)) ^ 2 := by
  show ∏ t : Bool, ∏ j, edgeParameters (z t) j ^ _ = _
  simp only [cornerCount_longLoop, Fintype.prod_bool, Fin.prod_univ_three]
  simp [zpow_neg, zpow_ofNat, div_pow, mul_pow]
  ring

/-- The two curves of the source generate the completeness equations: at `z = w = -1` the meridian
and the longitude have the holonomies `-1 / 2` and `1 / 16`. -/
theorem holonomy_meridian_longitude :
    shortLoop.holonomy (fun _ => -1) = -1 / 2 ∧ longLoop.holonomy (fun _ => -1) = 1 / 16 := by
  refine ⟨by rw [holonomy_shortLoop]; norm_num, ?_⟩
  rw [holonomy_longLoop]
  simp [edgeParameters]
  norm_num

/-- The holonomy does not depend on the step at which the loop starts. -/
theorem holonomy_start {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (L : T.CuspLoop)
    (a : Fin (L.n + 1)) (z : T.Tet → ℂ) :
    CuspLoop.holonomy
      ⟨L.n, fun i => L.step (i + a), fun i => L.ideal_step (i + a),
        fun i => by rw [show i + 1 + a = i + a + 1 from add_right_comm i 1 a]
                    exact L.tet_step_succ (i + a),
        fun i => by rw [show i + 1 + a = i + a + 1 from add_right_comm i 1 a]
                    exact L.vertex_step_succ (i + a)⟩ z = L.holonomy z := by
  classical
  unfold CuspLoop.holonomy
  refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun j _ => congrArg _ ?_
  exact Equiv.sum_comp (Equiv.addRight a) fun i =>
    if (L.step i).1 = t ∧ (leadingEdge (L.step i).2).parameterIndex = j
      then -(Equiv.Perm.sign (L.step i).2 : ℤ) else 0

/-- Homotopic loops through different triangles: where the edge equations hold the two parallel
meridians have one holonomy, and the null-homotopic circles around the ends of the edges have
holonomy `1`. -/
theorem holonomy_homotopic (z : Bool → ℂ) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (he : ∀ e, ∏ t : Bool, ∏ j, edgeParameters (z t) j ^ figureEight.edgeCount e t j = 1) :
    FigureEightCusp.sideLoop.holonomy z = shortLoop.holonomy z ∧
      ∀ b, (linkingLoop b).holonomy z = 1 := by
  refine ⟨?_, fun b => by rw [holonomy_linkingLoop]; exact he _⟩
  have h := he (figureEight.edge false ⟨{0, 1}, rfl⟩)
  show ∏ t : Bool, ∏ j, edgeParameters (z t) j ^ _ = ∏ t : Bool, ∏ j, edgeParameters (z t) j ^ _
  simp only [cornerCount_sideLoop, cornerCount_shortLoop, Fintype.prod_bool, Fin.prod_univ_three,
    fun t j => (edgeCount_figureEight t j).1] at h ⊢
  obtain ⟨hF, hF'⟩ := hz false
  obtain ⟨hT, hT'⟩ := hz true
  have a : (1 : ℂ) - z false ≠ 0 := sub_ne_zero.2 (Ne.symm hF')
  have b : (1 : ℂ) - z true ≠ 0 := sub_ne_zero.2 (Ne.symm hT')
  have c : z false - 1 ≠ 0 := sub_ne_zero.2 hF'
  have d : z true - 1 ≠ 0 := sub_ne_zero.2 hT'
  simp [edgeParameters, zpow_neg] at h ⊢
  field_simp at h ⊢
  linear_combination -h

/-- At shapes off the edge equations the parallel meridians differ. -/
theorem holonomy_sideLoop_ne :
    FigureEightCusp.sideLoop.holonomy (fun _ => -1) ≠ shortLoop.holonomy (fun _ => -1) := by
  rw [holonomy_shortLoop]
  show (∏ t : Bool, ∏ j, edgeParameters (-1) j ^ _) ≠ _
  simp only [cornerCount_sideLoop, Fintype.prod_bool, Fin.prod_univ_three]
  simp [edgeParameters]
  norm_num

/-- Two regular tetrahedra solve the gluing and completeness equations of the figure-eight
knot. -/
theorem isCompleteShape_figureEight : figureEight.IsCompleteShape fun _ => ω :=
  FigureEightCusp.isCompleteShape_figureEight

/-- The complex conjugate of a solution is a solution: orientations of tetrahedra are not
prescribed. -/
theorem isCompleteShape_conj (z : T.Tet → ℂ) (h : T.IsCompleteShape z) :
    T.IsCompleteShape fun t => starRingEnd ℂ (z t) :=
  FigureEightCusp.isCompleteShape_conj T z h

/-- The complete shapes of the figure-eight knot are the regular one and its conjugate. -/
theorem isCompleteShape_iff_figureEight (z : Bool → ℂ) :
    figureEight.IsCompleteShape z ↔ z = (fun _ => ω) ∨ z = fun _ => starRingEnd ℂ ω :=
  FigureEightCusp.isCompleteShape_iff_figureEight z

/-- The source's form of the equations: the edge equations and one loop give back completeness. -/
theorem isCompleteShape_iff_equations (z : Bool → ℂ) :
    figureEight.IsCompleteShape z ↔ (∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
      (∀ e, ∏ t : Bool, ∏ j, edgeParameters (z t) j ^ figureEight.edgeCount e t j = 1) ∧
      shortLoop.holonomy z = 1 :=
  ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2 _⟩, fun h =>
    (isCompleteShape_iff_figureEight z).2 (eq_ω_of_equations h.1 (h.2.1 _) h.2.2)⟩

/-- The shape `-1` in both tetrahedra is not complete. -/
theorem not_isCompleteShape_neg_one : ¬figureEight.IsCompleteShape fun _ => -1 := fun h => by
  have := h.2.2.2 shortLoop
  rw [holonomy_shortLoop] at this
  norm_num at this

/-- The shapes `-1` and `2 + √3` solve both edge equations, but not the completeness equation. -/
theorem not_isCompleteShape_of_loop :
    ¬figureEight.IsCompleteShape fun t => if t then 2 + (Real.sqrt 3 : ℂ) else -1 := fun h => by
  rcases (isCompleteShape_iff_figureEight _).1 h with e | e <;>
    have h' := congrArg Complex.re (congrFun e false) <;> norm_num [ω] at h'

/-- The signs need ideal vertices and an orientation: without them no shapes are complete. -/
theorem not_isCompleteShape_nonIdeal (z : Bool → ℂ) :
    ¬(doubledTetrahedron fun _ => False).IsCompleteShape z :=
  fun h => h.1.1 false 0

/-- Yet the shapes `ω`, `1 - ω` solve the equations of the edges of that gluing. -/
theorem edge_equations_nonIdeal (e : (doubledTetrahedron fun _ => False).Edge) :
    ∏ t : Bool, ∏ j, edgeParameters (if t then 1 - ω else ω) j ^
      (doubledTetrahedron fun _ => False).edgeCount e t j = 1 := by
  have hc : ∀ (s : TetEdge) (t : Bool) (j : Fin 3),
      (doubledTetrahedron fun _ => False).edgeCount
        ((doubledTetrahedron fun _ => False).edge false s) t j =
          if s.parameterIndex = j then 1 else 0 := edgeCount_edges_doubled
  induction e using Quot.ind with
  | _ x =>
    rw [show Quot.mk (doubledTetrahedron fun _ => False).EdgeStep x =
      (doubledTetrahedron fun _ => False).edge false x.2 from
        (edge_doubled_eq_iff x.1 false x.2 x.2).2 rfl]
    simp only [hc]
    generalize x.2.parameterIndex = k
    fin_cases k <;> simp [edgeParameters_ω] <;> linear_combination -ω_sq

/-- With its second tetrahedron numbered against the orientation the figure-eight triangulation is
ideal, but the signs of its loops have no common meaning: no shapes are complete. -/
theorem not_isCompleteShape_turned (z : Bool → ℂ) : ¬turned.IsCompleteShape z :=
  fun h => absurd (h.1.2 0) (by decide)

/-- The flattening of the figure-eight knot along the short loop. -/
theorem isCombinatorialFlattening_figureEight :
    figureEight.IsCombinatorialFlattening shortLoop
      fun t => if t then ![1, 0, 0] else ![0, 1, 0] :=
  (isCombinatorialFlattening_iff_figureEight _).2 ⟨0, 0, by funext t; cases t <;> simp⟩

/-- The flattenings along the short loop are those of the sources. -/
theorem isCombinatorialFlattening_iff (f : Bool → Fin 3 → ℤ) :
    figureEight.IsCombinatorialFlattening shortLoop f ↔
      ∃ a b : ℤ, f = fun t => if t then ![1 - a - b, b, a] else ![b, 1 - a - b, a] :=
  isCombinatorialFlattening_iff_figureEight f

/-- The edge equations alone do not make a flattening: `(0, 1, 0)` with `(-1, 1, 1)` fails on a
loop. -/
theorem not_isCombinatorialFlattening_of_loop :
    ¬figureEight.IsCombinatorialFlattening shortLoop
      fun t => if t then ![-1, 1, 1] else ![0, 1, 0] :=
  fun h => by
    have := h.2.2.2
    simp [cornerCount_shortLoop, Fin.sum_univ_three] at this

/-- The parallel meridian, moved by one strip of the cusp, has the same flattenings: which simple
meridian is taken does not matter here. -/
theorem isCombinatorialFlattening_sideLoop (f : Bool → Fin 3 → ℤ) :
    figureEight.IsCombinatorialFlattening FigureEightCusp.sideLoop f ↔
      figureEight.IsCombinatorialFlattening shortLoop f :=
  FigureEightCusp.isCombinatorialFlattening_sideLoop f

/-- The row of a loop with all counts negated gives the same flattenings, so the sign convention
of the counts does not matter for them. -/
theorem isCombinatorialFlattening_of_neg {L L' : T.CuspLoop}
    (h : ∀ t j, L'.cornerCount t j = -L.cornerCount t j) (f : T.Tet → Fin 3 → ℤ) :
    T.IsCombinatorialFlattening L' f ↔ T.IsCombinatorialFlattening L f := by
  simp only [IsCombinatorialFlattening, h, neg_mul, Finset.sum_neg_distrib, neg_eq_zero]

/-- The meridian run backwards has the same flattenings. -/
theorem isCombinatorialFlattening_shortLoopBack (f : Bool → Fin 3 → ℤ) :
    figureEight.IsCombinatorialFlattening shortLoopBack f ↔
      figureEight.IsCombinatorialFlattening shortLoop f :=
  isCombinatorialFlattening_of_neg figureEight (fun t j => by
    rw [cornerCount_shortLoop]
    revert t j
    simp only [CuspLoop.cornerCount]
    intro t j
    fin_cases t <;> fin_cases j <;> simp +decide) f

/-- There is a loop along which that family has a member. -/
theorem exists_isCombinatorialFlattening : ∃ L : figureEight.CuspLoop,
    figureEight.IsCombinatorialFlattening L fun t => if t then ![1, 0, 0] else ![0, 1, 0] :=
  ⟨shortLoop, isCombinatorialFlattening_figureEight⟩

/-- The loop of a flattening matters. -/
theorem exists_not_isCombinatorialFlattening : ∃ L : figureEight.CuspLoop,
    ¬figureEight.IsCombinatorialFlattening L fun t => if t then ![-1, 1, 1] else ![0, 1, 0] :=
  ⟨shortLoop, not_isCombinatorialFlattening_of_loop⟩

/-! ### Choice of the loop of a flattening -/

/-- The change `δ = ±(X_e - (Z + Z' + Z'') - (W + W' + W''))` by which the sources move a meridian
path across the end of an edge leaves the flattenings as they are. -/
theorem isCombinatorialFlattening_move {L L' : T.CuspLoop} (e : T.Edge) (u u' : T.Tet) (ε : ℤ)
    [DecidableEq T.Tet]
    (h : ∀ t j, L'.cornerCount t j = L.cornerCount t j + ε * ((T.edgeCount e t j : ℤ) -
      (if t = u then 1 else 0) - (if t = u' then 1 else 0)))
    (f : T.Tet → Fin 3 → ℤ) :
    T.IsCombinatorialFlattening L' f ↔ T.IsCombinatorialFlattening L f := by
  refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  have hs : ∑ t, ∑ j, L'.cornerCount t j * f t j = (∑ t, ∑ j, L.cornerCount t j * f t j) +
      ε * ((∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j) - (∑ j, f u j) - ∑ j, f u' j) := by
    simp only [h, add_mul, sub_mul, mul_assoc, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [hs, h1, h2 e]

/-- The parallel meridian is one such move, across the end of the first edge. -/
theorem isCombinatorialFlattening_sideLoop_of_move (f : Bool → Fin 3 → ℤ) :
    figureEight.IsCombinatorialFlattening FigureEightCusp.sideLoop f ↔
      figureEight.IsCombinatorialFlattening shortLoop f := by
  refine isCombinatorialFlattening_move _ (figureEight.edge false ⟨{0, 1}, rfl⟩) false true 1
    (fun t j => ?_) f
  rw [cornerCount_sideLoop, cornerCount_shortLoop, (edgeCount_figureEight t j).1]
  cases t <;> fin_cases j <;> simp

/-- The loop has to be a peripheral curve: along the circle around an end of an edge, which
bounds on the cusp, there is no flattening, as the sum there is `2`. -/
theorem not_isCombinatorialFlattening_linkingLoop (first : Bool) (f : Bool → Fin 3 → ℤ) :
    ¬figureEight.IsCombinatorialFlattening (linkingLoop first) f := by
  rintro ⟨-, -, h2, h3⟩
  have h := h2 (figureEight.edge false (if first then ⟨{0, 1}, rfl⟩ else ⟨{0, 2}, rfl⟩))
  simp only [cornerCount_linkingLoop] at h3
  rw [h] at h3
  norm_num at h3

/-! ### Homotopy classes of curves -/

/-- The short loop is that of a closed curve without self-intersections; run through twice it has a
curve, but none without self-intersections. -/
theorem exists_isSimpleRealization_shortLoop :
    (∃ (x : _) (γ : Path x x), shortLoop.IsSimpleRealization γ) ∧
      (∃ (x : _) (γ : Path x x), shortLoop.twice.IsRealization γ) ∧
        ¬∃ (x : _) (γ : Path x x), shortLoop.twice.IsSimpleRealization γ := by
  refine ⟨?_, shortLoop.twice.exists_isRealization, fun ⟨x, γ, hγ⟩ => ?_⟩
  · obtain ⟨x, γ, hγ⟩ := shortLoop.exists_isRealization
    exact ⟨x, γ, CuspLoop.isSimpleRealization_of_injective (L := shortLoop)
      (by decide +kernel) hγ⟩
  · exact CuspLoop.not_isSimpleRealization_twice
      (fun i => decide (Equiv.Perm.sign (shortLoop.step i).2 = 1))
      (fun i => (CuspLoop.corner_succ_iff isOrientedIdeal_figureEight shortLoop i).trans
        (by rcases Int.units_eq_one_or (Equiv.Perm.sign (shortLoop.step i).2) with a | a <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign (shortLoop.step (i + 1)).2) with b | b <;>
          simp [a, b])) γ hγ

/-- Normal loops are the closed curves of the source: a sequence of corners is that of a normal loop
exactly when a closed curve on the cusps cuts off these corners, running through each triangle that
it enters from the inside of one side to the inside of another. -/
theorem exists_cutsOff_iff {n : ℕ} {c : Fin (n + 1) → T.Tet × Equiv.Perm (Fin 4)} :
    (∃ (x : M) (γ : Path x x), Checks.KnotResurgence.CutsOff T γ n c) ↔
      ∃ L : T.CuspLoop, (⟨L.n, L.step⟩ : Σ n : ℕ, Fin (n + 1) → T.Tet × Equiv.Perm (Fin 4)) =
        ⟨n, c⟩ :=
  Checks.KnotResurgence.exists_cutsOff_iff

/-- The geometric meaning of the holonomy `H`: where the shapes develop with the representation `ρ`
of the fundamental group, the Möbius transformation of a loop on a cusp has the multiplier `H`, so
its trace is `m + m⁻¹` for a root `m` of `H`. -/
theorem exists_trace_eq (hT : T.IsOrientedIdeal) {x₀ : M} {z : T.Tet → ℂ}
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : T.HasDevelopingHolonomy z ρ) (L : T.CuspLoop) {x : M} {q : Path x x}
    (hq : L.IsRealization q) (d : Path.Homotopic.Quotient x₀ x) {m : ℂ}
    (hm : m ^ 2 = L.holonomy z) :
    ∃ A : SL(2, ℂ), (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
        ρ (FundamentalGroup.fromPath (d.trans ((Path.Homotopic.Quotient.mk q).trans d.symm))) ∧
      (A : Matrix (Fin 2) (Fin 2) ℂ).trace = m + m⁻¹ :=
  Checks.KnotResurgence.exists_lift_of_sq_eq_holonomy hT h L hq d hm

/-- The holonomy belongs to the homotopy class of the curve: where the edge equations hold, all
normal loops that represent one closed curve on the cusp tori have the same holonomy. -/
theorem holonomy_eq_of_represents (hT : T.IsTorusCusped) {z : T.Tet → ℂ}
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (he : ∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) {L L' : T.CuspLoop}
    {μ : C(Circle, M)} (hL : L.Represents μ) (hL' : L'.Represents μ) :
    L.holonomy z = L'.holonomy z :=
  Checks.PeripheralHolonomy.holonomy_eq_of_represents hT hz he hL hL'

/-- The completeness equations of the source, on every triangulation with torus cusps: shapes are
complete exactly when they solve the edge equations and have holonomy `1` along normal loops whose
classes `g` generate the fundamental group of each cusp torus, such as two for each torus. -/
theorem isCompleteShape_iff_generators (hT : T.IsTorusCusped) {z : T.Tet → ℂ}
    {ι : T.Cusp → Type*} (L : ∀ h, ι h → T.CuspLoop) (x : ∀ h, T.cuspTorus h)
    (g : ∀ h, ι h → FundamentalGroup (T.cuspTorus h) (x h))
    (hL : ∀ h i, ∃ μ : C(Circle, T.cuspTorus h), FundamentalGroup.RepresentsLoop (g h i) μ ∧
      (L h i).Represents ((⟨Subtype.val, continuous_subtype_val⟩ : C(T.cuspTorus h, M)).comp μ))
    (hg : ∀ h, Subgroup.closure (Set.range (g h)) = ⊤) :
    T.IsCompleteShape z ↔ (∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
      (∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) ∧
        ∀ h i, (L h i).holonomy z = 1 :=
  Checks.CompletenessEquations.isCompleteShape_iff_generators hT L x g hL hg

/-- Neumann's theorem: every peripheral simple closed curve of an ideal triangulation with torus
cusps has a flattening. -/
theorem exists_isCombinatorialFlattening_of_isPeripheralCurve (hT : T.IsTorusCusped)
    {L : T.CuspLoop} (hL : L.IsPeripheralCurve) : ∃ f, T.IsCombinatorialFlattening L f :=
  ComplementaryLemmas.PeripheralFlattening.exists_isCombinatorialFlattening hT hL

/-! ### One cusp -/

theorem eqvGen_step {x y : T.Tet × Fin 4} (h : T.VertexStep x y) :
    Relation.EqvGen T.VertexStep x y :=
  .rel _ _ h

/-- The figure-eight triangulation has one cusp, a torus. -/
theorem isOneCusped_figureEight : figureEight.IsOneCusped := by
  refine ⟨isOrientedIdeal_figureEight, ⟨(false, 0), ?_⟩, card_edges_figureEight,
    isOrientedIdeal_figureEight.not_hasReversedEdge⟩
  have r : ∀ (f : Fin 4) (a : Fin 4), a ≠ f →
      Relation.EqvGen figureEight.VertexStep (false, a) (true, figureEightPerm f a) := fun f a h =>
    .rel _ _ ⟨f, rfl, h, rfl⟩
  have t2 := r 2 0 (by decide)
  have t1 := r 1 0 (by decide)
  have f3 := t2.trans _ _ _ (r 0 3 (by decide)).symm
  have f1 := t1.trans _ _ _ (r 0 1 (by decide)).symm
  have t3 := f1.trans _ _ _ (r 2 1 (by decide))
  have t0 := f3.trans _ _ _ (r 1 3 (by decide))
  have f2 := t3.trans _ _ _ (r 0 2 (by decide)).symm
  rintro ⟨b, c⟩
  cases b <;> fin_cases c
  exacts [.refl _, f1, f2, f3, t0, t1, t2, t3]

/-- The doubled tetrahedron is not one-cusped. -/
theorem not_isOneCusped_doubled : ¬doubled.IsOneCusped := fun h =>
  not_isOrientedIdeal_doubled h.1

/-- A gluing with one vertex and as many edges as tetrahedra that does not respect the orientations
is not one-cusped. -/
theorem not_isOneCusped_forcedAngle : ¬ForcedAngle.gluing.IsOneCusped ∧
    (∃ x, ∀ y, Relation.EqvGen ForcedAngle.gluing.VertexStep x y) ∧
      Fintype.card ForcedAngle.gluing.Edge = Fintype.card ForcedAngle.gluing.Tet := by
  refine ⟨fun h => absurd (h.1.2 1) (by decide +kernel), ⟨(true, 0), ?_⟩, ?_⟩
  · have r : ∀ (f : Fin 4) (a : Fin 4), a ≠ (ForcedAngle.side (f, false)).2 →
        Relation.EqvGen ForcedAngle.gluing.VertexStep ((ForcedAngle.side (f, false)).1, a)
          ((ForcedAngle.side (f, true)).1, ForcedAngle.perm f a) := fun f a h =>
      .rel _ _ ⟨f, rfl, h, rfl⟩
    have f0 : Relation.EqvGen ForcedAngle.gluing.VertexStep (true, 0) (false, 0) :=
      r 0 0 (by decide)
    have t1 : Relation.EqvGen ForcedAngle.gluing.VertexStep (true, 0) (true, 1) :=
      r 2 0 (by decide)
    have t2 : Relation.EqvGen ForcedAngle.gluing.VertexStep (true, 0) (true, 2) :=
      (r 2 2 (by decide)).symm
    have f3 : Relation.EqvGen ForcedAngle.gluing.VertexStep (true, 0) (false, 3) :=
      t1.trans _ _ _ (r 0 1 (by decide))
    have f1 : Relation.EqvGen ForcedAngle.gluing.VertexStep (true, 0) (false, 1) :=
      f0.trans _ _ _ (r 3 0 (by decide))
    have f2 : Relation.EqvGen ForcedAngle.gluing.VertexStep (true, 0) (false, 2) :=
      t2.trans _ _ _ (r 1 2 (by decide))
    have t3 : Relation.EqvGen ForcedAngle.gluing.VertexStep (true, 0) (true, 3) :=
      f1.trans _ _ _ (r 1 3 (by decide)).symm
    rintro ⟨b, c⟩
    cases b <;> fin_cases c
    exacts [f0, f1, f2, f3, .refl _, t1, t2, t3]
  · classical
    have h : (univ : Finset ForcedAngle.gluing.Edge) =
        {ForcedAngle.gluing.edge false (ForcedAngle.rep true),
          ForcedAngle.gluing.edge false (ForcedAngle.rep false)} := by
      ext x; rcases ForcedAngle.edge_cases x with rfl | rfl <;> simp
    rw [← Finset.card_univ, h, Finset.card_pair ForcedAngle.edge_rep_ne]
    rfl

/-- The six edges of the tetrahedron of the Gieseking manifold are glued to one edge. -/
theorem edge_nonorientable (s : TetEdge) :
    IndexExamples.nonorientable.edge 0 s = IndexExamples.nonorientable.edge 0 ⟨{1, 2}, rfl⟩ := by
  set T := IndexExamples.nonorientable
  have st : ∀ (f : Fin 2) (s s' : TetEdge), (T.side (f, false)).2 ∉ s.1 →
      s'.1 = s.1.image (T.perm f) → T.edge 0 s = T.edge 0 s' := fun f s s' hs he =>
    Quot.sound ⟨f, Subsingleton.elim _ _, hs, Subsingleton.elim _ _, he⟩
  have e01 : T.edge 0 ⟨{0, 1}, rfl⟩ = T.edge 0 ⟨{1, 2}, rfl⟩ := st 1 _ _ (by decide) (by decide)
  have e02 : T.edge 0 ⟨{0, 2}, rfl⟩ = T.edge 0 ⟨{1, 2}, rfl⟩ := st 0 _ _ (by decide) (by decide)
  have e03 : T.edge 0 ⟨{0, 3}, rfl⟩ = T.edge 0 ⟨{0, 2}, rfl⟩ := st 1 _ _ (by decide) (by decide)
  have f03 : T.edge 0 ⟨{0, 3}, rfl⟩ = T.edge 0 ⟨{2, 3}, rfl⟩ := st 0 _ _ (by decide) (by decide)
  have e23 : T.edge 0 ⟨{2, 3}, rfl⟩ = T.edge 0 ⟨{1, 3}, rfl⟩ := st 0 _ _ (by decide) (by decide)
  have hs : s.1 = {0, 1} ∨ s.1 = {0, 2} ∨ s.1 = {0, 3} ∨ s.1 = {1, 2} ∨ s.1 = {1, 3} ∨
      s.1 = {2, 3} := by revert s; decide +kernel
  obtain ⟨s, hs'⟩ := s
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [e01, e02, e03.trans e02, rfl, e23.symm.trans (f03.symm.trans (e03.trans e02)),
    f03.symm.trans (e03.trans e02)]

/-- The Gieseking manifold, whose cusp is a Klein bottle, is refused: it has one vertex, as many
edges as tetrahedra and no reversed edge, but is not oriented. -/
theorem not_isOneCusped_nonorientable : ¬IndexExamples.nonorientable.IsOneCusped ∧
    (∃ x, ∀ y, Relation.EqvGen IndexExamples.nonorientable.VertexStep x y) ∧
      Fintype.card IndexExamples.nonorientable.Edge =
        Fintype.card IndexExamples.nonorientable.Tet ∧
      ¬IndexExamples.nonorientable.HasReversedEdge := by
  set T := IndexExamples.nonorientable
  refine ⟨fun h => absurd (h.1.2 0) (by decide +kernel), ⟨((0 : Fin 1), 0), ?_⟩, ?_, ?_⟩
  · have a2 : Relation.EqvGen T.VertexStep ((0 : Fin 1), 0) ((0 : Fin 1), 2) :=
      .rel _ _ ⟨0, rfl, by decide, rfl⟩
    have a1 : Relation.EqvGen T.VertexStep ((0 : Fin 1), 0) ((0 : Fin 1), 1) :=
      a2.trans _ _ _ (.rel _ _ ⟨0, rfl, by decide, rfl⟩)
    have a3 : Relation.EqvGen T.VertexStep ((0 : Fin 1), 0) ((0 : Fin 1), 3) :=
      (Relation.EqvGen.rel _ _ ⟨1, rfl, by decide, rfl⟩).symm
    rintro ⟨t, c⟩
    fin_cases t; fin_cases c
    exacts [.refl _, a1, a2, a3]
  · refine le_antisymm ?_ (Fintype.card_pos_iff.2 ⟨T.edge 0 ⟨{1, 2}, rfl⟩⟩)
    refine Fintype.card_le_one_iff.2 fun x y => ?_
    induction x using Quot.ind with
    | _ x =>
      induction y using Quot.ind with
      | _ y =>
        obtain ⟨t, s⟩ := x; obtain ⟨t', s'⟩ := y
        obtain rfl : t = 0 := Subsingleton.elim _ _
        obtain rfl : t' = 0 := Subsingleton.elim _ _
        exact (edge_nonorientable s).trans (edge_nonorientable s').symm
  · rintro ⟨t, b, c, hbc, h⟩
    let col : T.Tet × Fin 4 × Fin 4 → ℕ := fun x =>
      ![![0, 0, 0, 1], ![1, 0, 1, 1], ![1, 0, 0, 1], ![0, 0, 0, 0]] x.2.1 x.2.2
    have hc : ∀ x y, T.DirectedEdgeStep x y → col x = col y := by
      rintro ⟨t, b, c⟩ y ⟨f, -, hb, hc, rfl⟩
      revert hb hc
      obtain rfl : t = 0 := Subsingleton.elim _ _
      fin_cases f <;> fin_cases b <;> fin_cases c <;> decide
    have := congrArg (Quot.lift col hc) (Quot.eqvGen_sound h)
    simp only [col] at this
    revert this hbc
    fin_cases b <;> fin_cases c <;> simp +decide

/-- A spherical cusp is refused, though the gluing is oriented and has one vertex. -/
theorem not_isOneCusped_sphereCusp : ¬SphereCusp.gluing.IsOneCusped ∧
    SphereCusp.gluing.IsOrientedIdeal ∧
      ∃ x, ∀ y, Relation.EqvGen SphereCusp.gluing.VertexStep x y := by
  refine ⟨fun h => SphereCusp.card_edge_ne h.2.2.1, ⟨fun _ _ => trivial, by decide +kernel⟩,
    ⟨((), 0), ?_⟩⟩
  have r : ∀ a : Fin 4, a ≠ 2 → Relation.EqvGen SphereCusp.gluing.VertexStep ((), a)
      ((), SphereCusp.perm 1 a) := fun a h => .rel _ _ ⟨1, rfl, h, rfl⟩
  have a1 : Relation.EqvGen SphereCusp.gluing.VertexStep ((), 0) ((), 1) := r 0 (by decide)
  have a2 := a1.trans _ _ _ (r 1 (by decide))
  have a3 : Relation.EqvGen SphereCusp.gluing.VertexStep ((), 0) ((), 3) :=
    (r 3 (by decide)).symm
  rintro ⟨⟨⟩, c⟩
  fin_cases c
  exacts [.refl _, a1, a2, a3]

/-- Two components are refused, and so is the empty gluing, though both are oriented with as many
edges as tetrahedra. -/
theorem not_isOneCusped_disconnected :
    (¬TwoCopies.gluing.IsOneCusped ∧ TwoCopies.gluing.IsOrientedIdeal ∧
      Fintype.card TwoCopies.gluing.Edge = Fintype.card TwoCopies.gluing.Tet) ∧
    ¬EmptyGluing.gluing.IsOneCusped :=
  ⟨⟨fun h => TwoCopies.not_connected h.2.1,
    ⟨fun _ _ => trivial, fun f => isOrientedIdeal_figureEight.2 f.2⟩, TwoCopies.card_edge⟩,
    fun h => (h.2.1.choose.1).elim⟩

/-- The glued space is a manifold at the edges by orientedness alone: leaving out the clause on
reversed edges changes nothing. -/
theorem isOneCusped_iff_counts :
    T.IsOneCusped ↔ T.IsOrientedIdeal ∧ (∃ x, ∀ y, Relation.EqvGen T.VertexStep x y) ∧
      Fintype.card T.Edge = Fintype.card T.Tet :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, h.1.not_hasReversedEdge⟩⟩

/-- The count of edges and tetrahedra recognises the torus: one-cusped triangulations are those
with torus cusps and a single cusp. -/
theorem isOneCusped_iff_isTorusCusped :
    T.IsOneCusped ↔ T.IsTorusCusped ∧ ∃ h, ∀ h' : T.Cusp, h' = h := by
  classical
  refine ⟨fun ⟨ho, ⟨x, hx⟩, hcard, _⟩ => ?_, fun ⟨hT, ⟨c, hc⟩⟩ => ?_⟩
  · have h1 : ∀ h : T.Cusp, h = T.cuspAt x.1 x.2 := fun h => by
      obtain ⟨y, rfl⟩ := Quot.exists_rep h
      exact (Quot.eqvGen_sound (hx y)).symm
    refine ⟨⟨ho, fun h => ?_⟩, _, h1⟩
    rw [Finset.filter_true_of_mem fun v _ => (h1 _).trans (h1 h).symm,
      Finset.filter_true_of_mem fun y _ => (h1 _).trans (h1 h).symm, Finset.card_univ,
      Finset.card_univ, card_cuspVertex ho, hcard, Fintype.card_prod, Fintype.card_fin]
    ring
  · obtain ⟨x, rfl⟩ := Quot.exists_rep c
    exact ⟨hT.1, ⟨x, fun y => (Quot.eqvGen_exact (hc (Quot.mk _ y))).symm⟩,
      hT.card_edge_eq_card_tet, hT.1.not_hasReversedEdge⟩

/-- In a one-cusped triangulation no edge is glued to itself reversed: the two ends of each edge
are different vertices of the cusp, and the cusp has twice as many vertices as there are edges. -/
theorem edgeEnds_of_isOneCusped (h : T.IsOneCusped) :
    (∀ v : T.CuspVertex, CuspVertex.opposite T v ≠ v) ∧
      Nat.card T.CuspVertex = 2 * Nat.card T.Edge := by
  classical
  exact ⟨CuspVertex.opposite_ne h.1, by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_cuspVertex h.1]⟩

/-! ### Gluings that are not oriented -/

/-- The two steps around a vertex of a cusp sphere. -/
@[reducible] def doubledLoop : doubled.CuspLoop where
  n := 1
  step := ![(false, 1), (true, Equiv.swap 2 3)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- A step on the doubled tetrahedron goes to the other tetrahedron, at the same vertex. -/
theorem doubled_next (L : doubled.CuspLoop) (i : Fin (L.n + 1)) :
    (L.step (i + 1)).1 = (!(L.step i).1) ∧ (L.step (i + 1)).2 2 = (L.step i).2 3 ∧
      (L.step (i + 1)).2 0 = (L.step i).2 0 := by
  have h := L.tet_step_succ i
  have h' := L.vertex_step_succ i
  have e : ∀ (t : Bool) (b : Fin 4),
      doubled.neighbourSide t b = (!t, b) ∧
        doubled.gluingPerm t b = 1 := by decide +kernel
  rw [(e _ _).1, Prod.mk.injEq] at h
  rw [(e _ _).2] at h'
  exact ⟨h.1, h.2, h'⟩

/-- Each edge of the doubled tetrahedron lies once in each tetrahedron. -/
theorem edgeCount_doubled (s : TetEdge) (t : Bool) (j : Fin 3) :
    doubled.edgeCount (doubled.edge false s) t j =
      if s.parameterIndex = j then 1 else 0 :=
  edgeCount_edges_doubled s t j

/-- A flattening needs as many edges as tetrahedra: the doubled tetrahedron has none. -/
theorem not_isCombinatorialFlattening_doubled (f : Bool → Fin 3 → ℤ) :
    ¬doubled.IsCombinatorialFlattening doubledLoop f := fun h => not_isOrientedIdeal_doubled h.1

/-- A loop of one step on a gluing that does not respect the orientations. -/
@[reducible] def forcedLoop : ForcedAngle.gluing.CuspLoop where
  n := 0
  step := ![(false, Equiv.swap 0 3)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- Where the signs of the loops have no meaning there are no flattenings. -/
theorem not_isCombinatorialFlattening_forcedAngle (L : ForcedAngle.gluing.CuspLoop)
    (f : Bool → Fin 3 → ℤ) : ¬ForcedAngle.gluing.IsCombinatorialFlattening L f :=
  fun h => absurd (h.1.2 1) (by decide +kernel)

/-- Integers with the right sums at the tetrahedra, the edges and a loop do exist there. -/
theorem sums_forcedAngle :
    (∀ _ : Bool, ∑ j, (![1, 0, 0] : Fin 3 → ℤ) j = 1) ∧
      (∀ e, ∑ t, ∑ j, (ForcedAngle.gluing.edgeCount e t j : ℤ) * ![1, 0, 0] j = 2) ∧
      ∑ t, ∑ j, forcedLoop.cornerCount t j * ![1, 0, 0] j = 0 := by
  refine ⟨by decide, fun e => ?_, ?_⟩
  · rcases ForcedAngle.edge_cases e with rfl | rfl <;>
      simp [ForcedAngle.edgeCount_rep, Fin.sum_univ_three]
  · simp +decide [CuspLoop.cornerCount, Fin.sum_univ_three]

/-- A loop of one step on the cusp of the Gieseking manifold. -/
@[reducible] def nonorientableLoop : IndexExamples.nonorientable.CuspLoop where
  n := 0
  step := ![((0 : Fin 1), Equiv.swap 0 1)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The Gieseking manifold, an ideal triangulation without an orientation, has no flattenings. -/
theorem not_isCombinatorialFlattening_nonorientable (L : IndexExamples.nonorientable.CuspLoop)
    (f : Fin 1 → Fin 3 → ℤ) : ¬IndexExamples.nonorientable.IsCombinatorialFlattening L f :=
  fun h => absurd (h.1.2 0) (by decide +kernel)

/-- Yet the integers `0`, `1`, `0` have the right sums at its tetrahedron, its edge and a loop. -/
theorem sums_nonorientable :
    ∑ j, (![0, 1, 0] : Fin 3 → ℤ) j = 1 ∧
      (∀ e, ∑ t, ∑ j, (IndexExamples.nonorientable.edgeCount e t j : ℤ) * ![0, 1, 0] j = 2) ∧
      ∑ t, ∑ j, nonorientableLoop.cornerCount t j * ![0, 1, 0] j = 0 := by
  refine ⟨by decide, fun e => ?_, ?_⟩
  · have hc : ∀ j, IndexExamples.nonorientable.edgeCount e (0 : Fin 1) j = 2 := fun j => by
      have h : ∀ t s, IndexExamples.nonorientable.edge t s = e := fun t s => by
        induction e using Quot.ind with
        | _ x =>
          obtain ⟨t', s'⟩ := x
          obtain rfl : t = 0 := Subsingleton.elim _ _
          obtain rfl : t' = 0 := Subsingleton.elim _ _
          exact (edge_nonorientable s).trans (edge_nonorientable s').symm
      simp only [edgeCount, h, true_and]
      revert j
      decide +kernel
    simp [hc, Fin.sum_univ_three]
  · simp +decide [CuspLoop.cornerCount, Fin.sum_univ_three]

end TuraevViro.GluedTetrahedra.CuspLoopSanity

end
