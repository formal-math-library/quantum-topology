/-
Tests of framed links and of the integrand of Witten's formal path integral.
-/
import Canon.Geometry.Manifold.ChernSimons.Level
import Canon.Lemmas.Gauge.ChernSimons.HopfLink
import Canon.Lemmas.Gauge.ChernSimons.TorusLines
import Canon.Gauge.ChernSimonsActionAtLevel.Sanity
import Canon.Gauge.HolonomyRepresentation.Sanity

/-!
# Tests for `ChernSimons.FramedLink` and `ChernSimons.FramedLink.IsWittenIntegrand`

* The integrand is unique; on the trivial connection it is the product of the dimensions of
  the representations, whatever the level.
* On the flat torus `ℝ³ / ℤ³` the straight lines in the first direction, with flat bands, are
  framed links of any number of components; a single line also has a band with one full twist.
* The Hopf link of two round circles in `ℝ³`, with radial bands, is a framed link; the second
  circle meets the disc of the first exactly once, in its centre.
* A band run through against the line, and a band too many, make no framed link.
* The empty link and an `SU(2)`-connection with `S(A) = -π / 2`: the integrand at level `1` is
  `-i`, and at level `-1` it is `i`.
* An `SU(3)`-connection with `S = 0` and holonomy `diag(-i, -i, -1)` along the lines: in the
  defining representation the integrand is `-1 - 2i` for one line, not its conjugate, and
  `-3 + 4i` for two.
-/

noncomputable section

namespace ChernSimons.LevelSanity

set_option maxSynthPendingDepth 3

open TorusLines
open MeasureTheory Complex Manifold Set
open scoped Manifold ContDiff Real Matrix.Norms.L2Operator

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {r n : ℕ} {L : FramedLink M r} {d : Fin r → ℕ}
  {ρ : ∀ i, Matrix.specialUnitaryGroup (Fin n) ℂ →* Matrix (Fin (d i)) (Fin (d i)) ℂ}

/-- The integrand at a connection is unique. -/
theorem IsWittenIntegrand.unique {k : ℤ}
    {A : Gauge.Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin n) ℂ)} {w w' : ℂ}
    (h : L.IsWittenIntegrand o k ρ A w) (h' : L.IsWittenIntegrand o k ρ A w') : w = w' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  have : g = g' := funext fun i =>
    Subtype.ext (Gauge.HolonomyRepresentationSanity.hasHolonomyAlong_unique (hg i) (hg' i))
  rw [this]

/-- On the trivial connection the integrand is the product of the dimensions. -/
theorem isWittenIntegrand_trivial (k : ℤ) :
    L.IsWittenIntegrand o k ρ (Gauge.Connection.trivial (𝓡 3) M _) (∏ i, (d i : ℂ)) := by
  refine ⟨fun _ => 1, fun i => Gauge.HolonomyRepresentationSanity.hasHolonomyAlong_trivial
    (L.component i).contMDiff.contMDiffOn, ?_⟩
  rw [Gauge.ChernSimonsActionAtLevelSanity.chernSimonsActionAtLevel_trivial]
  simp

omit [CompactSpace M] [T2Space M] in
/-- The curves are the cores of their bands. -/
theorem core_mem_ribbon (L : FramedLink M r) (i : Fin r) (t : ℝ) :
    (L.component i).toFun t ∈ L.annuli.ribbon :=
  ⟨_, L.core_eq i t⟩

end General

section Torus

/-- The lines with flat bands are framed links, for every number of components. -/
theorem exists_flatLink (r : ℕ) :
    ∃ L : FramedLink T₃ r, L.toLink = lines r ∧ L.annuli = flatAnnuli r :=
  ⟨⟨lines r, flatAnnuli r, rfl, flatAnnuli_core r⟩, rfl, rfl⟩

/-- The second coordinate of the band with one full twist. -/
def twist₁ (p : Fin 1 × Circle × unitInterval × Canon.Skein.TrackInterval) : ℝ :=
  1 / 4 + ((p.2.1 : ℂ).re * ((p.2.2.1 : ℝ) - 1 / 2) / 4 -
    (p.2.1 : ℂ).im * (p.2.2.2 : ℝ) / 8)

/-- The third coordinate of the band with one full twist. -/
def twist₂ (p : Fin 1 × Circle × unitInterval × Canon.Skein.TrackInterval) : ℝ :=
  (p.2.1 : ℂ).im * ((p.2.2.1 : ℝ) - 1 / 2) / 4 + (p.2.1 : ℂ).re * (p.2.2.2 : ℝ) / 8

/-- A rotated point of the box `[-1/2, 1/2] × [-1, 1]` stays near the origin. -/
theorem twist_bound (z : Circle) {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1) :
    |(z : ℂ).re * a / 4 - (z : ℂ).im * b / 8| ≤ 1 / 4 ∧
      |(z : ℂ).im * a / 4 + (z : ℂ).re * b / 8| ≤ 1 / 4 := by
  have hre : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans z.norm_coe.le
  have him : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans z.norm_coe.le
  have p1 := mul_le_mul hre ha (abs_nonneg _) zero_le_one
  have p2 := mul_le_mul him hb (abs_nonneg _) zero_le_one
  have p3 := mul_le_mul him ha (abs_nonneg _) zero_le_one
  have p4 := mul_le_mul hre hb (abs_nonneg _) zero_le_one
  rw [← abs_mul] at p1 p2 p3 p4
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [abs_le.1 p1, abs_le.1 p2, abs_le.1 p3, abs_le.1 p4]

/-- The transverse coordinates of the twisted band are continuous. -/
theorem continuous_twist : Continuous twist₁ ∧ Continuous twist₂ := by
  unfold twist₁ twist₂
  exact ⟨by fun_prop, by fun_prop⟩

/-- The twisted solid band is injective. -/
theorem injective_twist :
    Function.Injective (bandMap twist₁ twist₂ continuous_twist.1 continuous_twist.2) :=
    (fun ⟨i, z, u, v⟩ ⟨j, z', u', v'⟩ h => by
      have e0 : z = z' :=
        (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm.injective (congrFun h 0)
      subst e0
      have hu : |(u : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
      have hu' : |(u' : ℝ) - 1 / 2| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith [u'.2.1], by linarith [u'.2.2]⟩
      obtain ⟨b1, b2⟩ := twist_bound z hu (abs_le.2 v.2)
      obtain ⟨b1', b2'⟩ := twist_bound z hu' (abs_le.2 v'.2)
      have e1 := eq_of_coe_eq (congrFun h 1) (by
        simp only [twist₁]
        rw [abs_lt]
        constructor <;> linarith [abs_le.1 b1, abs_le.1 b1'])
      have e2 := eq_of_coe_eq (congrFun h 2) (by
        simp only [twist₂]
        rw [abs_lt]
        constructor <;> linarith [abs_le.1 b2, abs_le.1 b2'])
      simp only [twist₁, twist₂] at e1 e2
      have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
        rw [← Complex.normSq_apply, Circle.normSq_coe]
      have eu : (u : ℝ) = u' := by
        linear_combination 4 * (z : ℂ).re * e1 + 4 * (z : ℂ).im * e2 - ((u : ℝ) - u') * hz
      have ev : (v : ℝ) = v' := by
        linear_combination -8 * (z : ℂ).im * e1 + 8 * (z : ℂ).re * e2 - ((v : ℝ) - v') * hz
      simp [Subsingleton.elim i j, Subtype.ext eu, Subtype.ext ev])

/-- A line with a band with one full twist: a second framing of the same link. -/
def twistLink : FramedLink T₃ 1 :=
  ⟨lines 1, annuliOfBand twist₁ twist₂ continuous_twist.1 continuous_twist.2 injective_twist,
    rfl, fun i t => bandMap_core (h₁ := continuous_twist.1) (h₂ := continuous_twist.2) i t _
      (by simp [twist₁, mid, Fin.fin_one_eq_zero i])
      (by simp [twist₂, mid])⟩

/-- The two framed lines have the same link and different bands. -/
theorem twistLink_ne :
    twistLink.toLink = lines 1 ∧ twistLink.annuli.ribbon ≠ (flatAnnuli 1).ribbon := by
  refine ⟨rfl, fun h => ?_⟩
  -- at a quarter turn the twisted band points in the third direction
  have hm : twistLink.annuli.toFun
      (Fin.cast twistLink.card_eq.symm 0, Circle.exp (2 * π * (1 / 4)), 1) ∈
      (flatAnnuli 1).ribbon := h ▸ ⟨_, rfl⟩
  obtain ⟨⟨i, z, u⟩, hi⟩ := hm
  have h2 : ((flat₂ (i, z, u, mid) : ℝ) : AddCircle (1 : ℝ)) =
      ((twist₂ (0, Circle.exp (2 * π * (1 / 4)), 1, mid) : ℝ) : AddCircle (1 : ℝ)) :=
    congrFun hi 2
  have e : 2 * π * (1 / 4) = π / 2 := by ring
  rw [e] at h2
  have hval : twist₂ (0, Circle.exp (π / 2), 1, mid) = 1 / 8 := by
    simp [twist₂, mid, Circle.coe_exp]
    norm_num
  rw [hval] at h2
  have := eq_of_coe_eq h2 (by simp [flat₂, mid]; norm_num)
  simp [flat₂, mid] at this

/-- The flat band run through backwards is the same annulus as a set, but it is no framing of
the oriented line. -/
theorem not_exists_reversed :
    ¬ ∃ L : FramedLink T₃ 1, L.toLink = lines 1 ∧ L.annuli = reversedAnnulus := by
  rintro ⟨⟨lk, ann, hc, core⟩, h1, h2⟩
  subst h1
  change ann = reversedAnnulus at h2
  subst h2
  have h : (line 1 0).toFun (-(1 / 4)) = (line 1 0).toFun (1 / 4) :=
    (reversedAnnulus_core (1 / 4)).symm.trans (core 0 (1 / 4))
  have h0 : ((-(1 / 4) : ℝ) : AddCircle (1 : ℝ)) = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
    simpa [line, FlatTorus.proj] using congrFun h 0
  have := eq_of_coe_eq h0 (by norm_num)
  norm_num at this

/-- A band too many makes no framed link. -/
theorem not_exists_extra :
    ¬ ∃ L : FramedLink T₃ 0, L.toLink = lines 0 ∧ L.annuli = flatAnnuli 1 := by
  rintro ⟨L, -, h⟩
  have hn : L.annuli.n = 1 := (congrArg (fun A => A.n) h).trans rfl
  exact absurd (hn.symm.trans L.card_eq) one_ne_zero

/-- **The Hopf link.**  Two round unit circles, each through the centre of the other, with their
radial bands, form a framed link; the second meets the disc of the first exactly once. -/
theorem exists_hopfLink :
    ∃ L : FramedLink E₃ 2, L.toLink = HopfLink.link ∧ L.annuli = HopfLink.annuli ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ((L.component 1).toFun t 2 = 0 ∧
        (L.component 1).toFun t 0 ^ 2 + (L.component 1).toFun t 1 ^ 2 ≤ 1) ↔ t = 1 / 2 :=
  ⟨⟨HopfLink.link, HopfLink.annuli, rfl, HopfLink.annuli_core⟩, rfl, rfl,
    fun _ ht => HopfLink.pierce ht⟩

/-- **The phase.**  For the empty link and a connection with `S(A) = -π / 2` the integrand is
`-i` at level `1` and `i` at level `-1`. -/
theorem isWittenIntegrand_phase :
    (⟨lines 0, flatAnnuli 0, rfl, flatAnnuli_core 0⟩ : FramedLink T₃ 0).IsWittenIntegrand
        (FlatTorus.orientation 3) 1 (d := fun i => i.elim0)
        (fun i => i.elim0) (Gauge.Connection.flatTorusLinear phaseCoeff phaseCoeff_mem) (-I) ∧
      (⟨lines 0, flatAnnuli 0, rfl, flatAnnuli_core 0⟩ : FramedLink T₃ 0).IsWittenIntegrand
        (FlatTorus.orientation 3) (-1) (d := fun i => i.elim0)
        (fun i => i.elim0) (Gauge.Connection.flatTorusLinear phaseCoeff phaseCoeff_mem) I := by
  constructor <;> refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩ <;>
    rw [action_phaseCoeff, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  · rw [show I * ((1 : ℤ) : ℂ) * -((π : ℂ) / 2) = -((π : ℂ) / 2 * I) by push_cast; ring,
      Complex.exp_neg, exp_half_pi, Complex.inv_I]
  · rw [show I * ((-1 : ℤ) : ℂ) * -((π : ℂ) / 2) = (π : ℂ) / 2 * I by push_cast; ring, exp_half_pi]

/-- **The holonomy.**  For the connection with coefficient `(π / 2) diag(-i, -i, 2i)` along the
lines, which has `S = 0`, the integrand is `(-1 - 2i)^r` at every level. -/
theorem isWittenIntegrand_lines (k : ℤ) (r : ℕ) :
    (⟨lines r, flatAnnuli r, rfl, flatAnnuli_core r⟩ : FramedLink T₃ r).IsWittenIntegrand
        (FlatTorus.orientation 3) k (defining r)
      (Gauge.Connection.flatTorusLinear lineCoeff lineCoeff_mem) ((-1 - 2 * I) ^ r) := by
  refine ⟨fun _ => lineHolonomy, fun i => ?_, ?_⟩
  · show (Gauge.Connection.flatTorusLinear lineCoeff lineCoeff_mem).HasHolonomyAlong
      (line r i).toFun (lineHolonomy : Matrix (Fin 3) (Fin 3) ℂ)
    exact hasHolonomyAlong_line lineCoeff lineCoeff_mem r i
  simp [action_lineCoeff, defining, trace_lineHolonomy]

/-- One line: the integrand is `-1 - 2i`, and not its conjugate. -/
theorem one_line (k : ℤ) :
    (⟨lines 1, flatAnnuli 1, rfl, flatAnnuli_core 1⟩ : FramedLink T₃ 1).IsWittenIntegrand
        (FlatTorus.orientation 3) k (defining 1)
        (Gauge.Connection.flatTorusLinear lineCoeff lineCoeff_mem) (-1 - 2 * I) ∧
      ¬ (⟨lines 1, flatAnnuli 1, rfl, flatAnnuli_core 1⟩ : FramedLink T₃ 1).IsWittenIntegrand
        (FlatTorus.orientation 3) k (defining 1)
        (Gauge.Connection.flatTorusLinear lineCoeff lineCoeff_mem) (-1 + 2 * I) := by
  have h := isWittenIntegrand_lines k 1
  rw [pow_one] at h
  refine ⟨h, fun h' => ?_⟩
  have := congrArg Complex.im (IsWittenIntegrand.unique h h')
  norm_num at this

/-- Two lines: the product `-3 + 4i` of the two traces. -/
theorem two_lines (k : ℤ) :
    (⟨lines 2, flatAnnuli 2, rfl, flatAnnuli_core 2⟩ : FramedLink T₃ 2).IsWittenIntegrand
        (FlatTorus.orientation 3) k (defining 2)
      (Gauge.Connection.flatTorusLinear lineCoeff lineCoeff_mem) (-3 + 4 * I) := by
  convert isWittenIntegrand_lines k 2 using 1
  rw [sub_sq, mul_pow, Complex.I_sq]
  ring

end Torus

end ChernSimons.LevelSanity

end
