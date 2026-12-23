/-
Steady pairs of discs at a marked interval and the homotopies between their isotopies.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Joint
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.HalfPlaneDiscs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.ShadowEquivalence

/-!
# Steady pairs of discs

A pair of discs of the surface of a gluing pattern is steady when it stays above the legs, its real
radii run weakly to the right and the first centre is weakly left of the second.  In shadows steady
pairs fill a star-shaped set of coordinates, so isotopies through steady pairs with the same ends
are homotopic.  A disc whose axis runs to the right, joined by a map which moves nothing to the
right, gives steady pairs, as does the motion of two halves at the marked interval.

## Main definitions

* `FactorizationHomology.Bridge.IsAxisRightward`: a disc above the legs whose axis runs to the
  right.
* `FactorizationHomology.Bridge.IsLeftward`: a map above the legs which moves nothing to the right
  and keeps the order from left to right.
* `FactorizationHomology.Bridge.IsSteady`: a steady pair of discs.

## Main results

* `FactorizationHomology.Bridge.homotopic_of_isSteady`.
-/

open Set Canon Canon.GluingPattern Topology Complex CategoryTheory
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

variable {n : ℕ} (Q : Canon.GluingPattern n)

/-- A disc above the legs whose axis runs weakly to the right. -/
def IsAxisRightward (f : PlaneDisc → Q.Surface) : Prop :=
  ∀ a b : PlaneDisc, (a : ℂ).im = 0 → (b : ℂ).im = 0 → (a : ℂ).re ≤ (b : ℂ).re →
    0 < (Q.position (f a)).im ∧ 0 < (Q.position (f b)).im ∧
      (Q.position (f a)).re ≤ (Q.position (f b)).re

/-- A map which keeps the part above the legs, moves none of it to the right and keeps its order
from left to right. -/
def IsLeftward (f : Q.Surface → Q.Surface) : Prop :=
  (∀ x, 0 < (Q.position x).im →
      0 < (Q.position (f x)).im ∧ (Q.position (f x)).re ≤ (Q.position x).re) ∧
    ∀ x y, 0 < (Q.position x).im → 0 < (Q.position y).im →
      (Q.position x).re ≤ (Q.position y).re → (Q.position (f x)).re ≤ (Q.position (f y)).re

/-- A pair of discs above the legs, radii running right, the first centre left of the second. -/
def IsSteady (e : DiscEmbeddings Q.orientation 2) : Prop :=
  (∀ (i : Fin 2) (z : PlaneDisc), (z : ℂ).im = 0 → 0 ≤ (z : ℂ).re →
      0 < (Q.position (e.1 (i, z))).im ∧
        (Q.position (e.centres i)).re ≤ (Q.position (e.1 (i, z))).re) ∧
    (Q.position (e.centres 0)).re ≤ (Q.position (e.centres 1)).re

/-- Vectors pointing weakly to the right. -/
abbrev RightVectors : Set ℂ := {d | 0 ≤ d.re ∧ d ≠ 0}

/-- The coordinates of steady pairs: the first position, the step to the second, two framings. -/
abbrev SteadyCoords : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
  {q | (0 < q.1.1.im ∧ 0 < (q.1.1 + q.1.2).im ∧ q.1.2 ∈ RightVectors) ∧
    q.2.1 ∈ RightVectors ∧ q.2.2 ∈ RightVectors}

theorem starConvex_steadyCoords : StarConvex ℝ (((Complex.I, 1), (1, 1)) : (ℂ × ℂ) × (ℂ × ℂ))
    SteadyCoords := by
  rintro ⟨⟨z, d⟩, w, w'⟩ ⟨⟨hz, hzd, hd⟩, hw, hw'⟩ a b ha hb hab
  have key : ∀ {v : ℂ}, v ∈ RightVectors → a • (1 : ℂ) + b • v ∈ RightVectors := by
    rintro v ⟨hv, hv'⟩
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa [RightVectors] using And.intro hv hv'
    · have : 0 < (a • (1 : ℂ) + b • v).re := by
        simp only [add_re, smul_re, smul_eq_mul, one_re, mul_one]
        nlinarith
      exact ⟨this.le, fun h => this.ne' (by rw [h]; rfl)⟩
  have hpos : ∀ {p q : ℝ}, 0 < p → 0 < q → 0 < a * p + b * q := fun {p q} hp hq => by
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      linarith
    · nlinarith
  refine ⟨⟨?_, ?_, key hd⟩, key hw, key hw'⟩
  · simpa using hpos one_pos hz
  · simpa [mul_add, add_assoc] using hpos one_pos (q := z.im + d.im) (by simpa using hzd)

/-- The framed points of steady coordinates. -/
def steadyPoints : C(SteadyCoords, Q.PointFamily 2) where
  toFun q := ⟨![(Q.unfold q.1.1.1, q.1.2.1), (Q.unfold (q.1.1.1 + q.1.1.2), q.1.2.2)], by
    have h0 := Q.position_unfold_of_im_pos q.2.1.1
    have h1 := Q.position_unfold_of_im_pos q.2.1.2.1
    have hne : q.1.1.1 ≠ q.1.1.1 + q.1.1.2 := fun e => q.2.1.2.2.2 (by linear_combination -e)
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Q.position h) (by simpa [h0, h1] using hne)
    · exact absurd (congrArg Q.position h).symm (by simpa [h0, h1] using hne)
    · rfl,
    fun i => by fin_cases i <;> [exact q.2.2.1.2; exact q.2.2.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h := continuous_subtype_val (p := (· ∈ SteadyCoords))
    fin_cases i
    · exact (Q.continuousOn_unfold.comp_continuous (continuous_fst.comp (continuous_fst.comp h))
        fun q => Q.mem_range_position_of_im_pos q.2.1.1).prodMk
          (continuous_fst.comp (continuous_snd.comp h))
    · exact (Q.continuousOn_unfold.comp_continuous
        ((continuous_fst.comp (continuous_fst.comp h)).add
          (continuous_snd.comp (continuous_fst.comp h)))
        fun q => Q.mem_range_position_of_im_pos q.2.1.2.1).prodMk
          (continuous_snd.comp (continuous_snd.comp h))

variable {Q} in
/-- The coordinates of a steady pair. -/
theorem IsSteady.coords_mem {e : DiscEmbeddings Q.orientation 2} (he : IsSteady Q e) :
    ((Q.position (e.centres 0), Q.position (e.centres 1) - Q.position (e.centres 0)),
      ((Q.shadow 2 e).framing 0, (Q.shadow 2 e).framing 1)) ∈ SteadyCoords := by
  have hc : ∀ i, 0 < (Q.position (e.centres i)).im := fun i =>
    (he.1 i planeDiscCentre (by simp [planeDiscCentre]) (by simp [planeDiscCentre])).1
  have hf : ∀ i, (Q.shadow 2 e).framing i ∈ RightVectors := fun i => by
    refine ⟨?_, (Q.shadow 2 e).2.2 i⟩
    obtain ⟨hi, hle⟩ := he.1 i (Q.familyChordEnd e i)
      (by simp [familyChordEnd, chordEnd])
      (by simpa [familyChordEnd, chordEnd] using (Q.chordLength_pos (f := fun w => e.1 (i, w))
        (e.1.continuous.comp (Continuous.prodMk_right i))).le)
    rw [shadow_framing, develop_eq_position Q hi, develop_eq_position Q (hc i), sub_re]
    linarith
  refine ⟨⟨hc 0, by simpa using hc 1, by simpa using he.2, fun h => ?_⟩, hf 0, hf 1⟩
  exact absurd (e.injective_centres (Q.injective_position (sub_eq_zero.1 h))) (by decide)

theorem steadyPoints_coords {e : DiscEmbeddings Q.orientation 2} (he : IsSteady Q e) :
    steadyPoints Q ⟨_, he.coords_mem⟩ = Q.shadow 2 e := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact Prod.ext (Q.unfold_position _) rfl
  · exact Prod.ext ((congrArg Q.unfold (add_sub_cancel _ _)).trans (Q.unfold_position _)) rfl

/-- Isotopies through steady pairs with the same ends are homotopic. -/
theorem homotopic_of_isSteady {e e' : DiscEmbeddings Q.orientation 2} (p q : Path e e')
    (hp : ∀ t, IsSteady Q (p t)) (hq : ∀ t, IsSteady Q (q t)) : p.Homotopic q := by
  have h₀ : IsSteady Q e := by simpa using hp 0
  have h₁ : IsSteady Q e' := by simpa using hp 1
  have lift : ∀ p : Path e e', (∀ t, IsSteady Q (p t)) →
      ∃ l : Path (⟨_, h₀.coords_mem⟩ : SteadyCoords) ⟨_, h₁.coords_mem⟩,
        ∀ t, steadyPoints Q (l t) = Q.shadow 2 (p t) := by
    intro p hp
    have hf : Continuous fun t => Q.shadow 2 (p t) := (Q.shadow 2).continuous.comp p.continuous
    have hi : ∀ (t : unitInterval) (i : Fin 2), 0 < (Q.position ((p t).centres i)).im := fun t i =>
      ((hp t).1 i planeDiscCentre (by simp [planeDiscCentre]) (by simp [planeDiscCentre])).1
    have hpos : ∀ i, Continuous fun t => Q.position ((p t).centres i) := fun i =>
      continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := Q.position)
        (Q.continuousAt_position fun a => Q.notMem_cocore_of_inHalfPlane
          (c := Q.shadow 2 (p t)) (hi t) i a)
        ((PointFamily.continuous_point i).comp hf).continuousAt
    exact ⟨⟨⟨fun t => ⟨_, (hp t).coords_mem⟩, Continuous.subtype_mk
        (((hpos 0).prodMk ((hpos 1).sub (hpos 0))).prodMk
          (((PointFamily.continuous_framing 0).comp hf).prodMk
            ((PointFamily.continuous_framing 1).comp hf))) _⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩, fun t => steadyPoints_coords Q (hp t)⟩
  obtain ⟨l, hl⟩ := lift p hp
  obtain ⟨m, hm⟩ := lift q hq
  have : ContractibleSpace SteadyCoords :=
    starConvex_steadyCoords.contractibleSpace ⟨_, h₀.coords_mem⟩
  have key : (p.map (Q.shadow 2).continuous).Homotopic (q.map (Q.shadow 2).continuous) := by
    have h := ((SimplyConnectedSpace.paths_homotopic l m).map (steadyPoints Q)).pathCast
      (steadyPoints_coords Q h₀).symm (steadyPoints_coords Q h₁).symm
    convert h using 1
    · exact Path.ext (funext fun t => (hl t).symm)
    · exact Path.ext (funext fun t => (hm t).symm)
  refine Quotient.exact ((FundamentalGroupoid.map (Q.shadow 2)).map_injective
    (X := ⟨e⟩) (Y := ⟨e'⟩) (a₁ := ⟦p⟧) (a₂ := ⟦q⟧) (Quotient.sound key))

end FactorizationHomology.Bridge

end
