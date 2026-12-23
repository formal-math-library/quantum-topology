/-
Tests of ideal triangulations with shapes and of strong flattenings.
-/
import Canon.FiniteTypeFoundations.ComplexVolume.Sanity
import Canon.Hyperbolic.Manifold.Sanity
import Canon.KnotResurgence.GeometricShape
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.Renumber
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CompleteShape
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Holonomy
import Canon.Lemmas.FurtherNotions.RegularGluing.Structure
import Canon.Lemmas.FurtherNotions.ShapedTriangulation.RegularFlattening
import Canon.Lemmas.FurtherNotions.ShapedTriangulation.StraightenedSign
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Volume
import Canon.Lemmas.SpineCalculus.OneLoop.CuspPotential
import Canon.Lemmas.ThreeDIndex.OctahedralKnot.Gluing
import Canon.Models.FurtherNotions.SisterGluing
import Canon.Models.FurtherNotions.StrongPotentials
import Canon.FurtherNotions.ShapedTriangulation
import Canon.QuantumHyperbolic.DTriangulation
import Canon.Topology.Triangulation.OrderedGluing.Sanity
import Canon.TuraevViro.IdealTriangulation.Sanity

/-!
# Tests of ideal triangulations with shapes and of strong flattenings

* `isStrongFlattening_figureEight_iff`, `isStrongFlattening_sister_iff`: all strong flattenings of
  the regular tetrahedra of the figure-eight knot complement and of its sister, on whose faces no
  orders of the vertices agree.
* `isStrongFlattening_lens_iff`: all those of a flat tetrahedron of a lens space, where the parities
  along a path that is in no link of a vertex matter.
* `isStrongFlattening_turn`: renumbering the vertices by even permutations changes nothing.
* `isCompleteShape`: shapes with a strong flattening solve the gluing and completeness equations.
* `isStrongFlattening_iff`, `isNormalPath_iff`: on ordered gluings these are the strong flattenings
  and the closed normal paths defined there.
* `sum_extendedRogers_figureEight`, `sum_extendedRogers_renumbered`: sums of values of the extended
  Rogers dilogarithm, and why they are the complex volume only up to multiples of `π²/6`.
* `two_le_sum_edgeCount`, `sum_log_edgeParameters`: no edge has valence one, and positive shapes
  solve the gluing equations additively, with the sum `2πi` around each edge.
* `sum_blochWigner`, `isGeometricShape`: for the holonomy of a hyperbolic structure the volume of
  the manifold from the shapes, which are those of its complete structure.
* `of_development`, `exists_shapedTriangulation`, `exists_shapedTriangulation_sister`: geometric
  triangulations by positive tetrahedra, one of a hyperbolic link complement and one of the sister
  of the figure-eight knot complement.
* `tri_ne`: a triangulation numbered by one orientation is not numbered by the other one.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping
open TuraevViro.IdealTriangulationSanity FlattenedBloch UpperHalfSpace
open FurtherTheory.QuadType FurtherNotions.StraightenedSign
open TuraevViro.GluedTetrahedra.FigureEightCusp (ω ω_ne edgeParameters_ω)
open TuraevViro.GluedTetrahedra.FigureEightQuads (shift shift_spec quad)
open scoped Real Manifold

namespace FurtherNotions.ShapedTriangulationSanity

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N} {z : T.Tet → ℂ}

/-! ### Strong flattenings -/

/-- A normal loop in the link of a vertex is a closed normal path. -/
theorem isNormalPath_step (L : T.CuspLoop) : IsNormalPath T L.step :=
  L.tet_step_succ

/-- The path around the axis of an octahedron that is cut into four tetrahedra there. -/
theorem isNormalPath_axis : IsNormalPath FundamentalShadowLink.OneComponent.triangulation (m := 3)
    fun k => ((false, k), Equiv.swap 1 3 * Equiv.swap 2 3) := by
  unfold IsNormalPath neighbourSide
  decide +kernel

/-- A passage that leaves the lens space by the face `0` comes in by the face `1`, so a path that
enters by the face `2` is not closed after it. -/
theorem not_isNormalPath : ¬ IsNormalPath lens (m := 0) fun _ => ((),
    FigureEightCusp.ofValues ![1, 3, 2, 0] ![3, 0, 2, 1] (by decide) (by decide)) := by
  unfold IsNormalPath neighbourSide
  decide +kernel

/-- The log-parameters are logarithms of the shape parameters up to the signs of their parities. -/
theorem exp_logParam (F : Flattening) (j : Fin 3) :
    Complex.exp (F.logParam j) = (-1 : ℂ) ^ (F.parity j).val * edgeParameters F.z.1 j := by
  rw [FlattenedBlochSanity.exp_logParam]
  congr 1
  fin_cases j <;> simp [edgeParameters]

/-- A power of `-1` with even exponent. -/
theorem prod_neg_one_pow {ι : Type*} [Fintype ι] {x : ι → ZMod 2} (h : ∑ i, x i = 0) :
    ∏ i, (-1 : ℂ) ^ (x i).val = 1 := by
  rw [Finset.prod_pow_eq_pow_sum]
  refine Even.neg_one_pow ?_
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  simpa using h

/-- Shapes with a strong flattening solve the completeness equations. -/
theorem holonomy_eq_one {F : T.Tet → Flattening} (h : IsStrongFlattening T z F)
    (L : T.CuspLoop) : L.holonomy z = 1 := by
  obtain ⟨-, hz, -, hL, hγ⟩ := h
  have hz' : ∀ t, z t ≠ 0 ∧ z t ≠ 1 := fun t => hz t ▸ ⟨(F t).z.2.1, (F t).z.2.2⟩
  have h1 := hL L
  rw [sum_cornerCount L fun t => (F t).logParam] at h1
  rw [SpineCalculus.OneLoop.holonomy_eq_prod_edgeParameters hz' L]
  have h2 : ∀ i, edgeParameters (z (L.step i).1) (leadingEdge (L.step i).2).parameterIndex ^
      (-(Equiv.Perm.sign (L.step i).2 : ℤ)) =
        (-1 : ℂ) ^ ((F (L.step i).1).parity (leadingEdge (L.step i).2).parameterIndex).val *
          Complex.exp (-((Equiv.Perm.sign (L.step i).2 : ℤ) : ℂ) *
            (F (L.step i).1).logParam (leadingEdge (L.step i).2).parameterIndex) := fun i => by
    have h3 := exp_logParam (F (L.step i).1) (leadingEdge (L.step i).2).parameterIndex
    rw [hz] at h3
    have hc : ∀ n : ℕ, (-1 : ℂ) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign (L.step i).2) with hs | hs <;> rw [hs]
    · rw [Units.val_one, zpow_neg_one, Int.cast_one, neg_one_mul, Complex.exp_neg, h3, mul_inv,
        ← mul_assoc, ← inv_pow, inv_neg, inv_one, hc, one_mul]
    · rw [Units.val_neg, Units.val_one, neg_neg, zpow_one, Int.cast_neg, Int.cast_one, neg_neg,
        one_mul, h3, ← mul_assoc, hc, one_mul]
  rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_mul_distrib, ← Complex.exp_sum, h1,
    Complex.exp_zero, mul_one]
  exact prod_neg_one_pow (hγ L.n L.step (isNormalPath_step L))

/-- **Shapes with a strong flattening are complete**: they solve the gluing equations too. -/
theorem isCompleteShape {F : T.Tet → Flattening} (h : IsStrongFlattening T z F) :
    T.IsCompleteShape z := by
  refine ⟨h.1, fun t => h.2.1 t ▸ ⟨(F t).z.2.1, (F t).z.2.2⟩, fun e => ?_, holonomy_eq_one h⟩
  obtain ⟨L, hL⟩ := exists_edgeLoop h.1 e
  simpa only [CuspLoop.holonomy, hL, zpow_natCast] using holonomy_eq_one h L

/-- The parities are those by which the log-parameters miss logarithms of the shape parameters. -/
theorem parity_eq_of_logParam_eq {F G : Flattening} {i j : Fin 3} (h : G.logParam i = F.logParam j)
    (hz : edgeParameters G.z.1 i = edgeParameters F.z.1 j) : G.parity i = F.parity j := by
  have h1 := (exp_logParam G i).symm.trans ((congrArg Complex.exp h).trans (exp_logParam F j))
  rw [hz] at h1
  have h2 := mul_right_cancel₀ (edgeParameters_ne F.z.2 j).1 h1
  have h3 : ∀ x y : ZMod 2, x ≠ y → (-1 : ℂ) ^ x.val ≠ (-1 : ℂ) ^ y.val := by
    intro x y hxy
    rcases FlattenedBlochSanity.two_cases x with rfl | rfl <;>
      rcases FlattenedBlochSanity.two_cases y with rfl | rfl <;>
        first | exact absurd rfl hxy | norm_num [ZMod.val_one]
  exact by_contra fun h => h3 _ _ h h2

/-- **The numbering is no part of the notion.** -/
theorem isStrongFlattening_turn {z : T.Tet → ℂ} {F G : T.Tet → Flattening} {k : T.Tet → Fin 3}
    (h : IsStrongFlattening T z F) (hz : ∀ t, (G t).z.1 = edgeParameters (z t) (k t))
    (hw : ∀ t j, (G t).logParam j = (F t).logParam (j + k t)) :
    IsStrongFlattening (T.relabel 1 fun t => shift (k t)) (fun t => edgeParameters (z t) (k t))
      G := by
  obtain ⟨ho, hF, he, hL, hγ⟩ := h
  refine ⟨isOrientedIdeal_relabel (fun t => (shift_spec (k t)).1) ho, hz, fun e' => ?_,
    fun L' => ?_, fun m γ' hγ' => ?_⟩
  · obtain ⟨e, rfl⟩ := (T.relabelEdge 1 _).surjective e'
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (he e)
    simp only [edgeCount_turn, hw]
    exact Equiv.sum_comp (Equiv.addRight (k t)) fun j =>
      (T.edgeCount e t j : ℂ) * (F t).logParam j
  · obtain ⟨L, rfl⟩ := exists_relabel_eq L'
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (hL L)
    simp only [cornerCount_turn, hw]
    exact Equiv.sum_comp (Equiv.addRight (k t)) fun j => (L.cornerCount t j : ℂ) * (F t).logParam j
  · have hp : ∀ t j, (G t).parity j = (F t).parity (j + k t) := fun t j =>
      parity_eq_of_logParam_eq (hw t j) (by
        rw [hz, hF, edgeParameters_turn (hF t ▸ ⟨(F t).z.2.1, (F t).z.2.2⟩)])
    have hi : ∀ (k : Fin 3) (s : Equiv.Perm (Fin 4)), (leadingEdge s).parameterIndex + k =
        (leadingEdge ((shift k)⁻¹ * s)).parameterIndex := by decide +kernel
    refine Eq.trans (Finset.sum_congr rfl fun i _ => (hp _ _).trans (by rw [hi]))
      (hγ m (fun i => ((γ' i).1, (shift (k (γ' i).1))⁻¹ * (γ' i).2)) fun i => ?_)
    have h1 := (hγ' i).trans (by
      simpa using neighbourSide_relabel (T := T) (e := 1) (σ := fun t => shift (k t)) (γ' i).1
        ((shift (k (γ' i).1))⁻¹ ((γ' i).2 3)))
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    dsimp only at h2 h3 ⊢
    rw [← h2] at h3
    refine Prod.ext h2 ?_
    rw [Equiv.Perm.mul_apply, h3]
    simp

/-- Flattenings whose log-parameters are integer multiples `c` of one number are strong when `c` and
the parities are differences of the values of functions at two sides. -/
theorem isStrongFlattening_of_multiples (hT : T.IsOrientedIdeal) {F : T.Tet → Flattening}
    (hz : ∀ t, (F t).z.1 = z t) {c : T.Tet → Fin 3 → ℤ} {u : ℂ}
    (hc : ∀ t j, (F t).logParam j = c t j * u) {φ : T.Tet × Fin 4 × Fin 4 → ℤ}
    (hφ : ∀ s : T.Tet × Equiv.Perm (Fin 4), φ (nextSide T s) = φ (s.1, s.2 0, s.2 2) -
      (Equiv.Perm.sign s.2 : ℤ) * c s.1 (leadingEdge s.2).parameterIndex)
    {ψ : T.Tet × Fin 4 → ZMod 2}
    (hψ : ∀ s : T.Tet × Equiv.Perm (Fin 4), ψ (T.neighbourSide s.1 (s.2 3)) =
      ψ (s.1, s.2 2) + (F s.1).parity (leadingEdge s.2).parameterIndex) :
    IsStrongFlattening T z F :=
  isStrongFlattening_of_potentials hT hz (φ := fun x => φ x * u) (fun s => by
    rw [hφ, hc]
    push_cast
    ring) hψ

/-- The equations of a strong flattening by regular tetrahedra, in integers. -/
theorem sum_regular_eq_zero {p q : T.Tet → ℤ} {n : T.Tet → Fin 3 → ℤ}
    (h : ∑ t, ∑ j, (n t j : ℂ) * (regular (p t) (q t)).logParam j = 0) :
    ∑ t, ∑ j, n t j * ![1 + 3 * p t, 1 + 3 * q t, -2 - 3 * p t - 3 * q t] j = 0 := by
  simp only [logParam_regular, ← mul_assoc, ← Finset.sum_mul] at h
  have h' := (mul_eq_zero.1 h).resolve_right (div_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero) three_ne_zero)
  exact_mod_cast h'

open FigureEightCusp FigureEightQuads in
/-- **The figure-eight knot complement.**  The strong flattenings of its two regular tetrahedra. -/
theorem isStrongFlattening_figureEight_iff (F : Bool → Flattening) :
    IsStrongFlattening IdealExamples.figureEight (fun _ => ω) F ↔
      ∃ k : ℤ, F false = regular k (-1 - 2 * k) ∧ F true = regular (-1 - 2 * k) k := by
  constructor
  · rintro ⟨-, hz, he, hL, -⟩
    obtain ⟨p, q, rfl⟩ : ∃ p q : Bool → ℤ, F = fun t => regular (p t) (q t) :=
      ⟨fun t => (F t).p, fun t => (F t).q, funext fun t => eq_regular (hz t)⟩
    have h₁ := sum_regular_eq_zero (T := IdealExamples.figureEight) (p := p) (q := q)
      (n := shortLoop.cornerCount) (hL shortLoop)
    have h₂ := sum_regular_eq_zero (T := IdealExamples.figureEight) (p := p) (q := q)
      (n := eightLoop.cornerCount) (hL eightLoop)
    have h₃ := sum_regular_eq_zero (T := IdealExamples.figureEight) (p := p) (q := q)
      (n := fun t j => (IdealExamples.figureEight.edgeCount
        (IdealExamples.figureEight.edge false ⟨{0, 1}, rfl⟩) t j : ℤ))
      (by simpa using he (IdealExamples.figureEight.edge false ⟨{0, 1}, rfl⟩))
    have h₄ : ∀ t j, eightLoop.cornerCount t j =
        if t then ![2, 2, 0] j else ![0, -2, -2] j := by
      simp only [CuspLoop.cornerCount]
      intro t j
      cases t <;> fin_cases j <;> simp +decide
    simp [cornerCount_shortLoop, edgeCount_figureEight, h₄, Fin.sum_univ_three] at h₁ h₂ h₃
    refine ⟨p false, congrArg (regular _) ?_, congrArg₂ regular ?_ ?_⟩ <;> omega
  · rintro ⟨k, h₀, h₁⟩
    refine isStrongFlattening_of_multiples isOrientedIdeal_figureEight
      (c := fun t => if t then ![-2, 1, 1] else ![1, -2, 1])
      (u := (1 + 3 * k) * (π * Complex.I / 3))
      (φ := fun x => if x.1 then
        ![![0, -1, -2, 0], ![-1, 0, 0, -2], ![-3, -1, 0, -2], ![-1, -3, -2, 0]] x.2.1 x.2.2
        else ![![0, 0, -1, -2], ![-1, 0, -3, -2], ![-1, -2, 0, 0], ![-3, -2, -1, 0]] x.2.1 x.2.2)
      (ψ := fun x => if x.1 then ![1, 1, (k : ZMod 2), k] x.2
        else ![0, (k : ZMod 2) + 1, 0, k + 1] x.2)
      (fun t => ?_) (fun t j => ?_) ?_ ?_
    · cases t
      · rw [h₀]; rfl
      · rw [h₁]; rfl
    · cases t <;> simp only [h₀, h₁, logParam_regular] <;> fin_cases j <;> simp <;> ring
    · unfold nextSide neighbourSide gluingPerm
      decide +kernel
    · have h : ∀ k : ZMod 2, ∀ s : Bool × Equiv.Perm (Fin 4),
          (fun x : Bool × Fin 4 => if x.1 then ![1, 1, k, k] x.2 else ![0, k + 1, 0, k + 1] x.2)
            (IdealExamples.figureEight.neighbourSide s.1 (s.2 3)) =
          (if s.1 then ![1, 1, k, k] (s.2 2) else ![0, k + 1, 0, k + 1] (s.2 2)) +
            (if s.1 then ![1, k, k] else ![k, 1, k]) (leadingEdge s.2).parameterIndex := by
        unfold neighbourSide
        decide +kernel
      have hp : ∀ t, (F t).parity = if t then ![1, (k : ZMod 2), k] else ![(k : ZMod 2), 1, k] := by
        have h2 : ∀ x : ZMod 2, ![x, -1 - 2 * x, x + (-1 - 2 * x) + 1] = ![x, 1, x] ∧
            ![-1 - 2 * x, x, -1 - 2 * x + x + 1] = ![1, x, x] := by decide
        rintro (_ | _)
        · simpa [h₀, regular, Flattening.parity] using (h2 k).1
        · simpa [h₁, regular, Flattening.parity] using (h2 k).2
      exact fun s => (h k s).trans (by rw [hp])

open FigureEightCusp in
/-- A loop through four truncation triangles of the sister. -/
@[reducible] def fourLoop : figureEightSister.CuspLoop where
  n := 3
  step := ![(false, 1), (true, ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide)),
    (false, ofValues ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide)), (true, Equiv.swap 2 3)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

open FigureEightCusp in
/-- Another one. -/
@[reducible] def fourLoop' : figureEightSister.CuspLoop where
  n := 3
  step := ![(false, Equiv.swap 1 2),
    (true, ofValues ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)), (false, Equiv.swap 0 3),
    (true, ofValues ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- **The sister of the figure-eight knot complement**, on whose faces no orders of the vertices
agree.  The strong flattenings of its two regular tetrahedra. -/
theorem isStrongFlattening_sister_iff (F : Bool → Flattening) :
    IsStrongFlattening figureEightSister (fun _ => ω) F ↔ ∃ k : ℤ, F = fun _ => regular k k := by
  constructor
  · rintro ⟨-, hz, he, hL, -⟩
    obtain ⟨p, q, rfl⟩ : ∃ p q : Bool → ℤ, F = fun t => regular (p t) (q t) :=
      ⟨fun t => (F t).p, fun t => (F t).q, funext fun t => eq_regular (hz t)⟩
    have h₁ := sum_regular_eq_zero (T := figureEightSister) (p := p) (q := q)
      (n := fourLoop.cornerCount) (hL fourLoop)
    have h₂ := sum_regular_eq_zero (T := figureEightSister) (p := p) (q := q)
      (n := fourLoop'.cornerCount) (hL fourLoop')
    have h₃ := fun e => sum_regular_eq_zero (T := figureEightSister) (p := p) (q := q)
      (n := fun t j => (figureEightSister.edgeCount e t j : ℤ)) (by simpa using he e)
    have h₄ : ∀ t j, fourLoop.cornerCount t j = if t then ![1, 0, 1] j else ![-1, 0, -1] j := by
      simp only [CuspLoop.cornerCount]
      intro t j
      cases t <;> fin_cases j <;> simp +decide
    have h₅ : ∀ t j, fourLoop'.cornerCount t j = if t then ![-2, 0, 0] j else ![0, 2, 0] j := by
      simp only [CuspLoop.cornerCount]
      intro t j
      cases t <;> fin_cases j <;> simp +decide
    simp [h₄, h₅, Fin.sum_univ_three] at h₁ h₂
    have h₆ := h₃ (figureEightSister.edge false ⟨{0, 1}, rfl⟩)
    have h₇ : ∀ t, p t = p false ∧ q t = p false := by
      rcases Sister.edgeCount_eq (figureEightSister.edge false ⟨{0, 1}, rfl⟩) with h | h <;>
        simp [h, Fin.sum_univ_three] at h₆ <;> rintro (_ | _) <;> omega
    exact ⟨p false, funext fun t => congrArg₂ regular (h₇ t).1 (h₇ t).2⟩
  · rintro ⟨k, rfl⟩
    refine isStrongFlattening_of_multiples Sister.isOrientedIdeal
      (c := fun _ => ![1, 1, -2]) (u := (1 + 3 * k) * (π * Complex.I / 3))
      (φ := fun x => ![![0, 0, 2, 1], ![-1, 0, 0, 1], ![1, 0, 0, -1], ![1, 2, 0, 0]] x.2.1 x.2.2)
      (ψ := fun x => if x.1 then ![1, (k : ZMod 2), k, 1] x.2
        else ![0, (k : ZMod 2) + 1, k + 1, 0] x.2)
      (fun _ => rfl) (fun t j => ?_) ?_ ?_
    · simp only [logParam_regular]
      fin_cases j <;> simp
      all_goals ring
    · unfold nextSide neighbourSide gluingPerm
      decide +kernel
    · have h : ∀ k : ZMod 2, ∀ s : Bool × Equiv.Perm (Fin 4),
          (fun x : Bool × Fin 4 => if x.1 then ![1, k, k, 1] x.2 else ![0, k + 1, k + 1, 0] x.2)
            (figureEightSister.neighbourSide s.1 (s.2 3)) =
          (if s.1 then ![1, k, k, 1] (s.2 2) else ![0, k + 1, k + 1, 0] (s.2 2)) +
            ![k, k, k + k + 1] (leadingEdge s.2).parameterIndex := by
        unfold neighbourSide
        decide +kernel
      exact fun s => h k s

/-- The core of the lens space: the path that leaves the tetrahedron by the face `0` comes in by the
face `1` and is closed. -/
theorem isNormalPath_core : IsNormalPath lens (m := 0)
    fun _ => ((),
      FigureEightCusp.ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide)) := by
  unfold IsNormalPath neighbourSide
  decide +kernel

/-- The two edges of the lens space: one of the four tetrahedron edges `01`, `12`, `23`, `03`, and
one of the other two. -/
theorem edgeCount_lens (x : Unit × TetEdge) : lens.edgeCount (lens.edge x.1 x.2) () =
    if x.2.parameterIndex = 1 then ![0, 2, 0] else ![2, 0, 2] := by
  funext j
  simp only [edgeCount, fun s => edge_eq_iff_of_isChain lens
    [((), ⟨{0, 2}, rfl⟩), ((), ⟨{1, 3}, rfl⟩)]
    [((), ⟨{0, 1}, rfl⟩), ((), ⟨{1, 2}, rfl⟩), ((), ⟨{2, 3}, rfl⟩), ((), ⟨{0, 3}, rfl⟩)]
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel) ((), s) x]
  revert x j
  decide +kernel

/-- **A lens space.**  One flat tetrahedron of shape `2` with a parity condition that no edge and no
vertex shows. -/
theorem isStrongFlattening_lens_iff (F : Unit → Flattening) :
    IsStrongFlattening lens (fun _ => 2) F ↔ ∃ k : ℤ, F = fun _ => flat (2 * k) 1 := by
  have hπ : (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  constructor
  · rintro ⟨-, hz, he, -, hγ⟩
    obtain ⟨p, q, rfl⟩ : ∃ p q : ℤ, F = fun _ => flat p q :=
      ⟨(F ()).p, (F ()).q, funext fun t => eq_flat (hz t)⟩
    have h₁ := he (lens.edge () ⟨{0, 2}, rfl⟩)
    have h₂ := hγ 0 _ isNormalPath_core
    have h₃ : lens.edgeCount (lens.edge () ⟨{0, 2}, rfl⟩) () = ![0, 2, 0] :=
      edgeCount_lens ((), ⟨{0, 2}, rfl⟩)
    have h₄ : (leadingEdge (FigureEightCusp.ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide)
      (by decide))).parameterIndex = 0 := by decide +kernel
    rw [Fin.sum_univ_one] at h₂
    dsimp only at h₂
    rw [h₄] at h₂
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd p 2).1 h₂
    simp [h₃, Fin.sum_univ_three, logParam_flat, hπ, sub_eq_zero] at h₁
    exact ⟨k, funext fun _ => congrArg (flat _) (by exact_mod_cast h₁)⟩
  · rintro ⟨k, rfl⟩
    refine isStrongFlattening_of_multiples isOrientedIdeal_lens
      (c := fun _ => ![1, 0, -1]) (u := Complex.log 2 + 2 * k * (π * Complex.I))
      (φ := fun x => ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]] x.2.1 x.2.2)
      (ψ := fun x => ![0, 1, 0, 1] x.2)
      (fun _ => rfl) (fun t j => ?_) ?_ ?_
    · rw [logParam_flat]
      fin_cases j <;> simp
      all_goals ring
    · unfold nextSide neighbourSide gluingPerm
      decide +kernel
    · have h : ∀ s : Unit × Equiv.Perm (Fin 4),
          (fun x : Unit × Fin 4 => (![0, 1, 0, 1] x.2 : ZMod 2)) (lens.neighbourSide s.1 (s.2 3)) =
            ![0, 1, 0, 1] (s.2 2) + ![0, 1, 0] (leadingEdge s.2).parameterIndex := by
        unfold neighbourSide
        decide +kernel
      have hp : (flat (2 * k) 1).parity = ![0, 1, 0] := by
        have h2 : ∀ x : ZMod 2, ![2 * x, 1, 2 * x + 1 + 1] = ![0, 1, 0] := by decide
        simpa [flat, Flattening.parity] using h2 k
      exact fun s => (h s).trans (by rw [hp])

theorem extendedRogers_regular (p q : ℤ) : FiniteTypeFoundations.extendedRogers (regular p q) =
    QuotientAddGroup.mk ((2 * p - 2 * q - 1) * (π : ℂ) ^ 2 / 12 +
      Complex.I * (Hyperbolic.figureEightVolume 0 / 2 : ℝ)) := by
  have h : regular p q = ⟨FiniteTypeFoundations.ComplexVolumeSanity.sixth, p, q⟩ := by
    simp only [regular, FiniteTypeFoundations.ComplexVolumeSanity.sixth, ω_eq_exp]
  rw [h, FiniteTypeFoundations.ComplexVolumeSanity.extendedRogers_sixth]

/-- The sum of a strong flattening of the figure-eight knot complement is `i` times its volume, up
to `π²/6`. -/
theorem sum_extendedRogers_figureEight {F : Bool → Flattening}
    (h : IsStrongFlattening IdealExamples.figureEight (fun _ => ω) F) :
    ∑ t, FiniteTypeFoundations.extendedRogers (F t) =
      QuotientAddGroup.mk (Complex.I * (Hyperbolic.figureEightVolume 0 : ℝ) - (π : ℂ) ^ 2 / 6) := by
  obtain ⟨k, h₀, h₁⟩ := (isStrongFlattening_figureEight_iff F).1 h
  rw [Fintype.sum_bool, h₀, h₁, extendedRogers_regular, extendedRogers_regular,
    ← QuotientAddGroup.mk_add]
  congr 1
  push_cast
  ring

/-- **Why only modulo `π²/6`.**  With the vertices of one of the two tetrahedra numbered otherwise,
the figure-eight knot complement has strong flattenings whose sums differ by `π²/2`. -/
theorem sum_extendedRogers_renumbered (k : ℤ) :
    ∃ F, IsStrongFlattening (quad fun t => if t then 1 else 0) (fun _ => ω) F ∧
      ∑ t, FiniteTypeFoundations.extendedRogers (F t) = QuotientAddGroup.mk
        (Complex.I * (Hyperbolic.figureEightVolume 0 : ℝ) + k * ((π : ℂ) ^ 2 / 2)) := by
  refine ⟨fun t => if t then regular k k else regular k (-1 - 2 * k), ?_, ?_⟩
  · have h := isStrongFlattening_turn (k := fun t : Bool => if t then 1 else 0)
      (G := fun t => if t then regular k k else regular k (-1 - 2 * k))
      ((isStrongFlattening_figureEight_iff
        fun t => if t then regular (-1 - 2 * k) k else regular k (-1 - 2 * k)).2 ⟨k, rfl, rfl⟩)
      (fun t => by cases t <;> exact ((edgeParameters_ω _).1).symm)
      (fun t j => by
        cases t <;> fin_cases j <;> simp [logParam_regular] <;> ring)
    simpa only [(edgeParameters_ω _).1] using h
  · rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [extendedRogers_regular, extendedRogers_regular, ← QuotientAddGroup.mk_add]
    congr 1
    push_cast
    ring

/-! ### Ordered gluings -/

variable {K : OrderedGluing} {e : T.Tet ≃ Fin K.numTet} {τ : T.Tet → Equiv.Perm (Fin 4)}

/-- **The closed normal paths of an ordered gluing** are those in the other sense. -/
theorem isNormalPath_iff (h : IsNumbering T K e τ) {m : ℕ}
    (γ : Fin (m + 1) → T.Tet × Equiv.Perm (Fin 4)) :
    IsNormalPath T γ ↔ K.IsNormalPath fun k =>
      (e (γ k).1, (τ (γ k).1).symm ((γ k).2 2), (τ (γ k).1).symm ((γ k).2 3)) :=
  isNormalPath_iff_ordered h γ

/-- **The strong flattenings of an ordered gluing** are those in the other sense, where the
log-parameters are the same up to the signs of the tetrahedra. -/
theorem isStrongFlattening_iff (hT : T.IsOrientedIdeal) (h : IsNumbering T K e τ)
    {F : Fin K.numTet → Flattening} {G : T.Tet → Flattening}
    (hw : ∀ t a b, a ≠ b → (G t).logParam (pairIndex (τ t a) (τ t b)) =
      -((Equiv.Perm.sign (τ t) : ℤ) : ℂ) * (F (e t)).edgeParam a b)
    (hp : ∀ t a b, a ≠ b → (G t).parity (pairIndex (τ t a) (τ t b)) = (F (e t)).edgeParity a b) :
    IsStrongFlattening T (fun t => (G t).z.1) G ↔
      FlattenedBloch.IsStrongFlattening K (fun k => -(Equiv.Perm.sign (τ (e.symm k)) : ℤ)) F :=
  isStrongFlattening_iff_ordered hT h hw hp

/-- The numbers of the ordered gluing of the figure-eight knot complement. -/
theorem isNumbering_figureEight : IsNumbering IdealExamples.figureEight
    OrderedGluingSanity.figureEight finTwoEquiv.symm fun t => if t then Equiv.swap 0 2 else
      FigureEightCusp.ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide) := by
  unfold IsNumbering neighbourSide gluingPerm
  decide +kernel

/-! ### Triangulations of hyperbolic manifolds -/

/-- **Developed triangulations.**  When tetrahedra with the shapes `z`, all with positive imaginary
part, develop to a positively oriented structure, they are a triangulation with these shapes for the
holonomy of the structure. -/
theorem of_development {hT : T.IsOrientedIdeal} {F : FittedDecoration T z}
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (InteriorSpace T)]
    [IsManifold (𝓡 3) 1 (InteriorSpace T)]
    {o : Manifold.Orientation (𝓡 3) (InteriorSpace T)}
    {S : Hyperbolic.CompleteStructure (InteriorSpace T)}
    {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hD : IsDevelopment hT.1 F S G) (hS : S.IsPositive o) :
    ∃ (x : InteriorSpace T) (ρ : FundamentalGroup (InteriorSpace T) x →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.IsHolonomy ρ ∧ ∃ K : ShapedTriangulation o ρ,
        (⟨K.space, K.topologicalSpace, K.tri, K.homeo, K.shape⟩ :
          Σ' (N : Type _) (_ : TopologicalSpace N) (T' : GluedTetrahedra N)
            (_ : ↥(⋃ h, T'.cuspTorus h)ᶜ ≃ₜ InteriorSpace T), T'.Tet → ℂ) =
              ⟨N, inferInstance, T, Homeomorph.refl _, z⟩ :=
  let ⟨x, σ, hσ, hdev⟩ := hD.exists_hasDevelopingHolonomy hT.2
  ⟨x, _, hσ, ⟨N, T, hT, Homeomorph.refl _, StraightenedSign.exists_hasLocalSign hD hS, z,
    (hD.isCompleteShape hT).2.2.1, σ, hdev, rfl⟩, rfl⟩

open scoped ContDiff in
open FundamentalShadowLink.OneComponent in
/-- **A hyperbolic link complement**, with the holonomy of its hyperbolic structure. -/
theorem exists_shapedTriangulation :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (InteriorSpace triangulation))
      (_ : IsManifold (𝓡 3) ∞ (InteriorSpace triangulation))
      (o : Manifold.Orientation (𝓡 3) (InteriorSpace triangulation))
      (S : Hyperbolic.CompleteStructure (InteriorSpace triangulation)) (x : _)
      (ρ : FundamentalGroup (InteriorSpace triangulation) x →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.IsPositive o ∧ S.volume < ⊤ ∧ S.IsHolonomy ρ ∧ ∃ K : ShapedTriangulation.{0, 0} o ρ,
        K.tri.IsCompleteShape K.shape ∧ Fintype.card K.tri.Tet = 8 ∧
          ∀ t, K.shape t = (1 + Complex.I) / 2 := by
  obtain ⟨F, S, G, hvol, hD, -⟩ := exists_development
  have hS : S.IsOriented := fun g hg => hD.group_le hg
  obtain ⟨_, _, o, ho⟩ := S.exists_isPositive hS
  obtain ⟨x, ρ, hρ, ⟨N, T, h₀, φ, h₁, z, h₂, h₃⟩, h⟩ :=
    of_development (hT := isOrientedIdeal) hD ho
  cases h
  exact ⟨_, inferInstance, o, S, x, ρ, ho, hvol, hρ, ⟨_, triangulation, h₀, _, h₁, _, h₂, h₃⟩,
    hD.isCompleteShape isOrientedIdeal, rfl, fun _ => rfl⟩

/-- Regular tetrahedra, six around each edge, triangulate a hyperbolic manifold. -/
theorem exists_of_isRegular {N : Type} [TopologicalSpace N] {T : GluedTetrahedra N}
    (h : RegularGluing.IsRegular T) {t₀ : T.Tet}
    (hc : ∀ t, t = t₀ ∨ t = (T.neighbourSide t₀ 0).1) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (InteriorSpace T))
      (_ : IsManifold (𝓡 3) 1 (InteriorSpace T))
      (o : Manifold.Orientation (𝓡 3) (InteriorSpace T))
      (S : Hyperbolic.CompleteStructure (InteriorSpace T)) (x : _)
      (ρ : FundamentalGroup (InteriorSpace T) x →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.IsPositive o ∧ S.volume < ⊤ ∧ S.IsHolonomy ρ ∧ ∃ K : ShapedTriangulation.{0, 0} o ρ,
        (⟨K.space, K.topologicalSpace, K.tri, K.homeo, K.shape⟩ :
          Σ' (N : Type) (_ : TopologicalSpace N) (T' : GluedTetrahedra N)
            (_ : ↥(⋃ h, T'.cuspTorus h)ᶜ ≃ₜ InteriorSpace T), T'.Tet → ℂ) =
              ⟨N, inferInstance, T, Homeomorph.refl _, fun _ => ω⟩ := by
  obtain ⟨S, G, hvol, hD⟩ := h.exists_isDevelopment t₀ fun t => by
    obtain rfl | rfl := hc t
    · exact ⟨_, .refl⟩
    · exact ⟨_, .step .refl 0⟩
  obtain ⟨_, _, o, ho⟩ := S.exists_isPositive fun g hg => hD.group_le hg
  obtain ⟨x, ρ, hρ, hK⟩ := of_development (hT := h.oriented) hD ho
  exact ⟨_, inferInstance, o, S, x, ρ, ho, hvol, hρ, hK⟩

/-- **The sister of the figure-eight knot complement**, m003, is triangulated by two regular
tetrahedra, and no orders of their vertices agree on all faces. -/
theorem exists_shapedTriangulation_sister :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (InteriorSpace figureEightSister))
      (_ : IsManifold (𝓡 3) 1 (InteriorSpace figureEightSister))
      (o : Manifold.Orientation (𝓡 3) (InteriorSpace figureEightSister))
      (S : Hyperbolic.CompleteStructure (InteriorSpace figureEightSister)) (x : _)
      (ρ : FundamentalGroup (InteriorSpace figureEightSister) x →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.IsPositive o ∧ S.volume < ⊤ ∧ S.IsHolonomy ρ ∧ ∃ K : ShapedTriangulation.{0, 0} o ρ,
        Fintype.card K.tri.Tet = 2 ∧ (∀ t, K.shape t = ω) ∧
          ∀ r, ¬ QuantumHyperbolic.IsBranching K.tri r := by
  obtain ⟨h₀, h₁, o, S, x, ρ, ho, hv, hρ, ⟨N, T, h₂, φ, h₃, z, h₄, h₅⟩, h⟩ :=
    exists_of_isRegular Sister.isRegular (t₀ := false) (by decide)
  cases h
  refine ⟨h₀, h₁, o, S, x, ρ, ho, hv, hρ, ⟨_, figureEightSister, h₂, _, h₃, _, h₄, h₅⟩, rfl,
    fun _ => rfl, fun r hr => ?_⟩
  obtain ⟨f, b, c, hb, hc, h6, h7⟩ := Sister.not_ordered r
  exact h7.asymm ((hr f b c hb hc).2 h6)

/-- Each pair of opposite edges of a tetrahedron lies on edges of the triangulation twice in all. -/
theorem sum_edgeCount_eq_two (t : T.Tet) (j : Fin 3) : ∑ e, T.edgeCount e t j = 2 := by
  classical
  calc ∑ e, T.edgeCount e t j
      = (Finset.univ.filter fun s : TetEdge => s.parameterIndex = j).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := T.edge t) (t := Finset.univ) fun _ _ => by simp]
        exact Finset.sum_congr rfl fun e _ => congrArg Finset.card (by ext s; simp [and_comm])
    _ = 2 := by revert j; decide +kernel

/-- Every edge of the triangulation has an edge of a tetrahedron on it. -/
theorem exists_edgeCount_pos (e : T.Edge) : ∃ t j, 0 < T.edgeCount e t j := by
  classical
  obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep e
  exact ⟨t, s.parameterIndex, Finset.card_pos.2
    ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩⟩⟩

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : Hyperbolic.CompleteStructure M}
  {x y : M} {ρ : FundamentalGroup M x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  {ρ' : FundamentalGroup M y →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- The largest barycentric coordinate of a point of a glued space. -/
theorem exists_continuous_norm {N : Type v} [TopologicalSpace N] (T : GluedTetrahedra N) :
    ∃ f : N → ℝ, Continuous f ∧ ∀ t (p : TuraevViro.truncatedTetrahedron (T.ideal t)),
      f (T.homeo (Quot.mk _ ⟨t, p⟩)) = ‖(p : Fin 4 → ℝ)‖ := by
  let g : GluedSpace T.side T.perm T.ideal → ℝ :=
    Quot.lift (fun p => ‖(p.2 : Fin 4 → ℝ)‖) fun p q ⟨f, _, _, _, h⟩ => by
      rw [h]
      exact le_antisymm
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => by
          simpa using norm_le_pi_norm ((p.2 : Fin 4 → ℝ) ∘ (T.perm f).symm) (T.perm f b))
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b =>
          norm_le_pi_norm (p.2 : Fin 4 → ℝ) _)
  have hg : Continuous g := continuous_quot_lift _
    (continuous_sigma fun t => continuous_norm.comp continuous_subtype_val)
  exact ⟨fun y => g (T.homeo.symm y), hg.comp T.homeo.symm.continuous,
    fun t p => congrArg g (T.homeo.symm_apply_apply _)⟩

/-- **The manifold is not compact**: it lacks the points of the truncation triangles. -/
theorem not_compactSpace (K : ShapedTriangulation.{u, v} o ρ) : ¬ CompactSpace M := by
  intro hM
  obtain ⟨f, hf, hfp⟩ := exists_continuous_norm K.tri
  obtain ⟨t⟩ : Nonempty K.tri.Tet := by
    obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (K.tri.homeo.symm (K.homeo.symm x))
    exact ⟨t⟩
  -- points in the complement of the truncation triangles
  have hlt : ∀ z : ↥(⋃ h, K.tri.cuspTorus h)ᶜ, f z < 2 / 3 := by
    rintro ⟨z, hz⟩
    obtain ⟨p, hp⟩ := Quot.exists_rep (K.tri.homeo.symm z)
    obtain rfl : K.tri.homeo (Quot.mk _ p) = z := by rw [hp, K.tri.homeo.apply_symm_apply]
    rw [hfp, pi_norm_lt_iff (by norm_num)]
    intro a
    rw [Real.norm_of_nonneg (p.2.2.1.1 a)]
    refine lt_of_le_of_ne (p.2.2.2 a (K.isOrientedIdeal.1 _ a)) fun h => hz ?_
    exact Set.mem_iUnion.2 ⟨K.tri.cuspAt p.1 a, p.1, p.2, a, K.isOrientedIdeal.1 _ a, rfl, h, rfl⟩
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn ⟨x, trivial⟩
    (hf.comp (continuous_subtype_val.comp K.homeo.symm.continuous)).continuousOn
  have hm0 : f (K.homeo.symm m) < 2 / 3 := hlt _
  -- a point with a larger coordinate
  have hc : ∀ c : ℝ, 1 / 3 ≤ c → c < 2 / 3 → c ≤ f (K.homeo.symm m) := fun c h1 h2 => by
    have hp : ![c, (1 - c) / 3, (1 - c) / 3, (1 - c) / 3] ∈
        TuraevViro.truncatedTetrahedron (K.tri.ideal t) := by
      refine ⟨⟨fun a => ?_, by simp [Fin.sum_univ_four]; ring⟩, fun a _ => ?_⟩ <;>
        fin_cases a <;> simp <;> linarith
    have hn : ‖![c, (1 - c) / 3, (1 - c) / 3, (1 - c) / 3]‖ < 2 / 3 := by
      rw [pi_norm_lt_iff (by norm_num)]
      intro a
      rw [Real.norm_of_nonneg (hp.1.1 a)]
      fin_cases a <;> simp <;> linarith
    have hz : K.tri.homeo (Quot.mk _ ⟨t, ⟨_, hp⟩⟩) ∈ (⋃ h, K.tri.cuspTorus h)ᶜ := by
      rintro hz
      obtain ⟨h, t', p, a, -, -, ha, he⟩ := Set.mem_iUnion.1 hz
      have := congrArg f he
      rw [hfp, hfp] at this
      exact absurd ((norm_le_pi_norm (p : Fin 4 → ℝ) a).trans_lt (this ▸ hn))
        (by rw [ha]; norm_num)
    have := hm (Set.mem_univ (K.homeo ⟨_, hz⟩))
    simp only [Function.comp_apply, Set.mem_ofPred_eq, K.homeo.symm_apply_apply, hfp] at this
    exact ((le_abs_self _).trans (norm_le_pi_norm ![c, (1 - c) / 3, _, _] 0)).trans this
  have h3 := hc (max (1 / 3) ((f (K.homeo.symm m) + 2 / 3) / 2)) (le_max_left _ _)
    (max_lt (by norm_num) (by linarith))
  linarith [le_max_right (1 / 3) ((f (K.homeo.symm m) + 2 / 3) / 2)]

/-- **No edge has valence one**: its tetrahedron would have the shape parameter `1` there. -/
theorem two_le_sum_edgeCount (K : ShapedTriangulation.{u, v} o ρ) (e : K.tri.Edge) :
    2 ≤ ∑ t, ∑ j, K.tri.edgeCount e t j := by
  classical
  obtain ⟨σ, hσ, -⟩ := K.holonomy
  obtain ⟨t, j, h⟩ := exists_edgeCount_pos e
  by_contra hlt
  have hs : ∑ x : K.tri.Tet × Fin 3, K.tri.edgeCount e x.1 x.2 < 2 := by
    rw [Fintype.sum_prod_type]
    exact not_le.1 hlt
  have h0 : ∀ x ≠ (t, j), K.tri.edgeCount e x.1 x.2 = 0 ∧ K.tri.edgeCount e t j = 1 := by
    intro x hx
    have := Finset.add_le_sum (f := fun x : K.tri.Tet × Fin 3 => K.tri.edgeCount e x.1 x.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x) (Finset.mem_univ (t, j)) hx
    dsimp only at this
    omega
  have h1 : K.tri.edgeCount e t j = 1 := (h0 (t, j + 1) (by simp)).2
  have h2 := K.gluing_equation e
  rw [← Fintype.prod_prod_type' (f := fun t j => edgeParameters (K.shape t) j ^
      K.tri.edgeCount e t j), Finset.prod_eq_single (t, j) (fun x _ hx => by rw [(h0 x hx).1, pow_zero])
      (fun h => absurd (Finset.mem_univ _) h), h1, pow_one] at h2
  exact (edgeParameters_ne (hσ.1 t) j).2 h2

/-- **The additive gluing equations.**  If all shapes have positive imaginary part and there are as
many edges as tetrahedra, the principal logarithms of the three parameters of a tetrahedron add up
to `πi`, and those around an edge to `2πi`. -/
theorem sum_log_edgeParameters (K : ShapedTriangulation.{u, v} o ρ)
    (hK : ∀ t, 0 < (K.shape t).im) (hc : Fintype.card K.tri.Edge = Fintype.card K.tri.Tet) :
    (∀ t, ∑ j, Complex.log (edgeParameters (K.shape t) j) = π * Complex.I) ∧
      ∀ e, ∑ t, ∑ j, (K.tri.edgeCount e t j : ℂ) * Complex.log (edgeParameters (K.shape t) j) =
        2 * π * Complex.I := by
  obtain ⟨σ, hσ, -⟩ := K.holonomy
  have hne := fun t j => (edgeParameters_ne (hσ.1 t) j).1
  have h1 : ∀ t, ∑ j, Complex.log (edgeParameters (K.shape t) j) = π * Complex.I := fun t => by
    rw [Fin.sum_univ_three]
    simpa [edgeParameters] using (PreBlochSanity.log_add_log_add_log (K.shape t)).1 (hK t)
  refine ⟨h1, ?_⟩
  have h2 : ∀ e, ∃ n : ℤ, ∑ t, ∑ j, (K.tri.edgeCount e t j : ℂ) *
      Complex.log (edgeParameters (K.shape t) j) = n * (2 * π * Complex.I) := fun e => by
    refine Complex.exp_eq_one_iff.1 ?_
    rw [← K.gluing_equation e, Complex.exp_sum]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.exp_nat_mul, Complex.exp_log (hne t j)]
  choose n hn using h2
  have him : ∀ t j, 0 < (edgeParameters (K.shape t) j).im := fun t j => by
    have h0 := hK t
    have hz := Complex.normSq_pos.2 (hσ.1 t).1
    have hz' := Complex.normSq_pos.2 (sub_ne_zero.2 (hσ.1 t).2.symm)
    fin_cases j
    · exact h0
    · simpa [edgeParameters, Complex.inv_im] using div_pos h0 hz'
    · simpa [edgeParameters, Complex.inv_im, neg_div] using div_pos h0 hz
  have harg : ∀ t j, 0 < (Complex.log (edgeParameters (K.shape t) j)).im := fun t j => by
    rw [Complex.log_im]
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (him t j).le) fun h => ?_
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    exact (him t j).ne' this
  have hpos : ∀ e, 1 ≤ n e := fun e => by
    have h3 := congrArg Complex.im (hn e)
    have h4 : 0 < (∑ t, ∑ j, (K.tri.edgeCount e t j : ℂ) *
        Complex.log (edgeParameters (K.shape t) j)).im := by
      obtain ⟨t, j, h⟩ := exists_edgeCount_pos e
      have hm : ∀ (k : ℕ) (w : ℂ), ((k : ℂ) * w).im = k * w.im := fun k w => by simp
      simp only [Complex.im_sum, hm]
      refine Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (harg t j).le) ⟨t, Finset.mem_univ _, Finset.sum_pos'
          (fun j _ => mul_nonneg (Nat.cast_nonneg _) (harg t j).le) ⟨j, Finset.mem_univ _,
            mul_pos (Nat.cast_pos.2 h) (harg t j)⟩⟩
    rw [h3] at h4
    have h5 : ((n e : ℂ) * (2 * π * Complex.I)).im = n e * (2 * π) := by simp
    rw [h5] at h4
    have h6 : (0 : ℝ) < n e := pos_of_mul_pos_left h4 (by positivity)
    exact_mod_cast h6
  have hsum : ∑ e, n e = Fintype.card K.tri.Edge := by
    have h3 : ∑ e, (n e : ℂ) * (2 * π * Complex.I) =
        Fintype.card K.tri.Tet * (2 * π * Complex.I) := by
      simp only [← hn]
      rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := (Finset.univ : Finset K.tri.Edge)), ← Finset.sum_mul,
        ← Nat.cast_sum, sum_edgeCount_eq_two]
      simp only [Nat.cast_ofNat, ← Finset.mul_sum, h1]
      simp
      ring
    rw [← Finset.sum_mul] at h3
    have h4 := mul_right_cancel₀ Complex.two_pi_I_ne_zero h3
    rw [hc]
    exact_mod_cast h4
  have h7 : ∀ e, n e = 1 := fun e => by
    have h8 : ∑ e, (n e - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]
      simp
    have := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => sub_nonneg.2 (hpos e)).1 h8 e
      (Finset.mem_univ e)
    omega
  intro e
  rw [hn, h7, Int.cast_one, one_mul]

/-- **The volume of the manifold** is the sum of the values of the Bloch–Wigner dilogarithm at the
shapes. -/
theorem sum_blochWigner (K : ShapedTriangulation.{u, v} o ρ) (hρ : S.IsHolonomy ρ)
    (hS : S.IsPositive o) (hvol : S.volume < ⊤) :
    ∑ t, Complex.blochWigner (K.shape t) = S.volume.toReal :=
  K.sum_blochWigner hρ hS hvol

/-- **The shapes are those of the complete structure** in the sense of `IsGeometricShape`. -/
theorem isGeometricShape (K : ShapedTriangulation.{u, v} o ρ) (hρ : S.IsHolonomy ρ)
    (hS : S.IsPositive o) (hvol : S.volume < ⊤) (hK : K.tri.IsCompleteShape K.shape) :
    K.tri.IsGeometricShape K.shape := by
  obtain ⟨σ, h, hσ⟩ := K.holonomy
  refine ⟨hK, ?_, S.transport K.homeo, K.homeo.symm x, σ, hvol,
    UnorderedGluing.isHolonomy_transport (i := ⟨Subtype.val, continuous_subtype_val⟩)
      (by rw [← hσ] at hρ; exact hρ), h⟩
  rw [sum_blochWigner K hρ hS hvol]
  exact ENNReal.toReal_pos (S.volume_pos).ne' hvol.ne

/-- **The numbering carries the orientation.**  A triangulation numbered by the orientation `o` is
not numbered by `-o`. -/
theorem tri_ne (K : ShapedTriangulation.{u, v} o ρ) (K' : ShapedTriangulation.{u, v} (-o) ρ') :
    (⟨K.space, K.topologicalSpace, K.tri, K.homeo⟩ : Σ' (N : Type v) (_ : TopologicalSpace N)
      (T : GluedTetrahedra N), ↥(⋃ h, T.cuspTorus h)ᶜ ≃ₜ M) ≠
        ⟨K'.space, K'.topologicalSpace, K'.tri, K'.homeo⟩ := by
  obtain ⟨N, T, hT, φ, ho, z, -, -⟩ := K
  obtain ⟨N', T', -, φ', ho', z', -, -⟩ := K'
  intro h
  cases h
  obtain ⟨t, -, -⟩ := exists_interiorPoint_eq hT.1 (φ.symm x)
  obtain ⟨g, hg, h1⟩ := ho t
  obtain ⟨g', hg', h2⟩ := ho' t
  exact absurd (localSign_eq hT.1 hg hg' h1 (hasLocalSign_neg h2)) (by norm_num)

end FurtherNotions.ShapedTriangulationSanity

end
