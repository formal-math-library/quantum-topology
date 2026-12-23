import Canon.BorderedFloer.IntersectionFloer
import Canon.BorderedFloer.DecoratedCurve.Sanity
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.ClassHomology
import Canon.Lemmas.BorderedFloer.CurvePosition.Positions
import Canon.Lemmas.BorderedFloer.DoubleTranslate
import Canon.Lemmas.BorderedFloer.SineFinger
import Canon.Lemmas.FurtherTheory.BorderedFloer.FloerSquare
import Canon.Lemmas.FurtherTheory.CurveFloer.Position
import Canon.Lemmas.FurtherNotions.CurveFloer.DimensionFormula
import Canon.Lemmas.StatementNotions.BorderedFloer.ModelPairs
import Canon.Lemmas.BorderedFloer.PlaneArea
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for intersection Floer homology of curves

The main example pairs the horizontal curve with a copy of it pushed off by the sine, which meets
it twice, both with any local systems.  Two bigons join the crossings and they pass the parameter
`0` differently, so the differential is one plus the transport of the tensor product, it squares
to zero and gives the formula `2 (k₁ k₂ - rk (A₁ ⊗ A₂ + I))` of the source: a local system of
order seven gives none with itself and six with its inverse.  The horizontal and the
vertical curve give the product of the ranks, as the formula of the source asks, and transverse
closed curves cross finitely often.  A line run twice is in pulled tight position with one
crossing, not straight, and a Dehn twist takes the horizontal curve to the diagonal one.  A bigon
is immersed and may overlap itself, as does a band that runs more than once round the puncture.

For all curves the differential squares to zero in every admissible position, and the homology is
the same in all of them, so that it belongs to the homotopy classes.  For curves that are no proper
powers it has the dimension by which the source defines it.
-/

namespace BorderedFloer.IntersectionFloerTest

noncomputable section

open BorderedFloer DecoratedCurveTest PlaneArea StatementNotions Real Set Filter
open BorderedFloer.SineFinger (lobeIntegral)
open scoped ContDiff Topology

/-- The horizontal curve through the centre of the square. -/
def level (t : ℝ) : ℝ × ℝ := (1 / 2 + t, 1 / 2)

/-- The horizontal curve pushed off by the sine. -/
def finger (t : ℝ) : ℝ × ℝ := (1 / 2 + t, 1 / 2 + sin (2 * π * t) / 8)

theorem lensHeight_neg (u : ℝ) : -lensHeight u = (u ^ 2 - 1) / 2 := by
  unfold lensHeight
  ring

theorem hasDerivAt_level (t : ℝ) : HasDerivAt level (1, 0) t :=
  HasDerivAt.prodMk ((hasDerivAt_id t).const_add (1 / 2 : ℝ)) (hasDerivAt_const t (1 / 2 : ℝ))

theorem hasDerivAt_finger (t : ℝ) : HasDerivAt finger (1, cos (2 * π * t) * (π / 4)) t := by
  refine HasDerivAt.prodMk ((hasDerivAt_id t).const_add (1 / 2 : ℝ)) ?_
  refine ((((hasDerivAt_id t).const_mul (2 * π)).sin.div_const 8).const_add _).congr_deriv ?_
  simp; ring

theorem finger_snd_mem (t : ℝ) : (finger t).2 ∈ Ioo (0 : ℝ) 1 := by
  have := abs_le.1 (abs_sin_le_one (2 * π * t))
  constructor <;> simp only [finger] <;> linarith

/-- A point strictly between two rows is no lattice point. -/
theorem ne_latticePoint {x : ℝ × ℝ} (h : x.2 ∈ Ioo (0 : ℝ) 1) (q : ℤ × ℤ) : x ≠ latticePoint q := by
  rintro rfl
  simp only [latticePoint, mem_Ioo] at h
  have h1 : (0 : ℤ) < q.2 := by exact_mod_cast h.1
  have h2 : q.2 < 1 := by exact_mod_cast h.2
  omega

theorem isImmersed_finger : IsImmersedCurve finger :=
  SineFinger.isImmersed_finger

theorem isImmersed_level : IsImmersedCurve level :=
  SineFinger.isImmersed_level

/-- A curve whose abscissa advances at unit speed by one in a period is decorated. -/
def graphCurve (γ : ℝ → ℝ × ℝ) (hγ : IsImmersedCurve γ) (hx : ∀ t, (γ t).1 = 1 / 2 + t)
    (n : ℕ) (hn : 0 < n) (Φ : GL (Fin n) (ZMod 2)) : DecoratedCurve where
  curve := γ
  rank := n
  monodromy := Φ
  rank_pos := hn
  isImmersed := hγ

/-- Such a curve is essential and pulled tight. -/
theorem graphCurve_isPulledTight (γ : ℝ → ℝ × ℝ) (hγ : IsImmersedCurve γ)
    (hx : ∀ t, (γ t).1 = 1 / 2 + t) (n : ℕ) (hn : 0 < n) (Φ : GL (Fin n) (ZMod 2)) :
    (graphCurve γ hγ hx n hn Φ).IsPulledTight := by
  refine ⟨fun c h => ?_, fun γ' _ _ => ?_⟩
  all_goals simp only [graphCurve] at *
  · have h' := congrArg Prod.fst (displacement_eq h)
    simp [hx] at h'
  · have : selfIntersections γ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨h0, h1, h2, p, h⟩
      have h' := congrArg Prod.fst h
      simp [hx, latticePoint] at h'
      have a1 : (-1 : ℝ) < p.1 := by linarith
      have a2 : (p.1 : ℝ) < 0 := by linarith
      have b1 : -1 < p.1 := by exact_mod_cast a1
      have b2 : p.1 < 0 := by exact_mod_cast a2
      omega
    simp [this]

/-- The transvection of the plane over the field with two elements. -/
def transvection : GL (Fin 2) (ZMod 2) :=
  ⟨!![1, 1; 0, 1], !![1, 1; 0, 1], by decide, by decide⟩

/-- The horizontal curve with a transvection as local system. -/
def levelCurve : DecoratedCurve :=
  graphCurve level isImmersed_level (fun _ => rfl) 2 two_pos transvection

/-- The pushed copy with trivial local system. -/
def fingerCurve : DecoratedCurve :=
  graphCurve finger isImmersed_finger (fun _ => rfl) 1 one_pos 1

/-- The two bigons between the crossings of the horizontal curve and its pushed copy: one on each
side, with the parameters `0` to `σ / 2`. -/
theorem finger_isBigon {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsBigon level finger 0 (σ / 2) 0 (σ / 2) :=
  SineFinger.exists_lobe hσ

/-- The crossings are at the half periods. -/
theorem level_eq_finger {s t : ℝ} {p : ℤ × ℤ} (h : level s = finger t + latticePoint p) :
    s = t + p.1 ∧ p.2 = 0 ∧ ∃ k : ℤ, t = k / 2 :=
  SineFinger.level_eq_finger h

/-- The endpoints and weighted areas of a bigon between the two curves. -/
theorem bigon_constraints {s s' t t' : ℝ} (h : IsBigon level finger s s' t t') :
    t' ≠ t ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 → lobeIntegral σ t ≤ lobeIntegral σ t' := by
  obtain ⟨f, φ, ψ, p, hf, -, hψ, h1, -, h3, h4, hdet, hside⟩ := h
  exact SineFinger.bigon_constraints hf hψ h1 h3 h4 hdet hside

/-- Every bigon between the curves is one of the two: it starts at the crossing `0` and ends at
the neighbouring crossing on either side. -/
theorem bigon_classification {s s' t t' : ℝ} {k j : ℤ} (ht : t = k / 2) (ht' : t' = j / 2)
    (h : IsBigon level finger s s' t t') : Even k ∧ (j = k + 1 ∨ j = k - 1) := by
  obtain ⟨f, φ, ψ, p, hf, -, hψ, h1, h2, h3, h4, hdet, hside⟩ := h
  exact (SineFinger.bigon_classification ht ht' hf hψ h1 h2 h3 h4 hdet hside).2

/-- No bigon starts at the other crossing: the disc of either lobe lies on the wrong side. -/
theorem not_isBigon_from_half :
    ¬ IsBigon level finger (1 / 2) 0 (1 / 2) 0 ∧ ¬ IsBigon level finger (1 / 2) 1 (1 / 2) 1 := by
  constructor <;> intro h
  · exact Int.not_even_one (bigon_classification (k := 1) (j := 0) (by norm_num) (by norm_num) h).1
  · exact Int.not_even_one (bigon_classification (k := 1) (j := 2) (by norm_num) (by norm_num) h).1

/-- A bigon does not skip over crossings or return to its first corner. -/
theorem not_isBigon_long :
    ¬ IsBigon level finger 0 (3 / 2) 0 (3 / 2) ∧ ¬ IsBigon level finger 0 0 0 0 := by
  constructor <;> intro h
  · rcases (bigon_classification (k := 0) (j := 3) (by norm_num) (by norm_num) h).2 with e | e <;>
      omega
  · exact (bigon_constraints h).1 rfl

/-- The corners of a bigon are not punctures. -/
theorem isBigon_corner {γ γ' : ℝ → ℝ × ℝ} {s s' t t' : ℝ} (h : IsBigon γ γ' s s' t t')
    (q : ℤ × ℤ) : γ s ≠ latticePoint q ∧ γ s' ≠ latticePoint q := by
  obtain ⟨f, φ, ψ, p, -, -, -, h1, h2, -, -, hdet, hside⟩ := h
  simp only [lensHeight_neg] at hside
  simp only [lensHeight] at hside
  have hl : ∀ u : ℝ, u = 1 ∨ u = -1 → ((u, (u ^ 2 - 1) / 2) : ℝ × ℝ) ∈ lens := fun u hu => by
    rcases hu with rfl | rfl <;> simp [lens, lensHeight]
  constructor
  · rw [← h1, ← (hside (-1) (by norm_num)).1]
    exact (hdet _ (hl _ (Or.inr rfl))).2 q
  · rw [← h2, ← (hside 1 (by norm_num)).1]
    exact (hdet _ (hl _ (Or.inl rfl))).2 q

/-- The ends of a bigon are crossings of the two curves. -/
theorem isBigon_crossing {γ γ' : ℝ → ℝ × ℝ} {s s' t t' : ℝ} (h : IsBigon γ γ' s s' t t') :
    ∃ p, γ s = γ' t + latticePoint p ∧ γ s' = γ' t' + latticePoint p := by
  obtain ⟨f, φ, ψ, p, -, -, -, h1, h2, h3, h4, -, hside⟩ := h
  have hz : ∀ u : ℝ, u = 1 ∨ u = -1 → -lensHeight u = lensHeight u := fun u hu => by
    rcases hu with rfl | rfl <;> simp [lensHeight]
  refine ⟨p, ?_, ?_⟩
  · rw [← h1, ← h3, ← (hside (-1) (by norm_num)).1, hz _ (Or.inr rfl),
      (hside (-1) (by norm_num)).2]
  · rw [← h2, ← h4, ← (hside 1 (by norm_num)).1, hz _ (Or.inl rfl), (hside 1 (by norm_num)).2]

/-- A band round the puncture `0`, thinner than the distance to the next one: the first coordinate
is the angle, in units of `5π/4`. -/
def band (z : ℝ × ℝ) : ℝ × ℝ :=
  ((2 - z.2) / 6 * cos (5 * π / 4 * z.1), (2 - z.2) / 6 * sin (5 * π / 4 * z.1))

/-- **A bigon may overlap itself**: a disc that runs one and a quarter times round the puncture is
immersed, not embedded. -/
theorem band_isBigon :
    IsBigon (fun u => band (u, -lensHeight u)) (fun u => band (u, lensHeight u)) (-1) 1 (-1) 1 := by
  have hf : ContDiff ℝ ∞ band := by unfold band; fun_prop
  refine ⟨band, id, id, 0, hf, contDiff_id, contDiff_id, rfl, rfl, rfl, rfl,
    fun ⟨x, u⟩ hz => ?_, fun u _ => ⟨rfl, by simp [latticePoint]⟩⟩
  have hu : |u| ≤ 1 / 2 := by
    have h : |u| ≤ (1 - x ^ 2) / 2 := hz
    nlinarith [sq_nonneg x]
  obtain ⟨hu₁, hu₂⟩ := abs_le.1 hu
  have h1 := sin_sq_add_cos_sq (5 * π / 4 * x)
  constructor
  · have hd := (hf.differentiable (by simp) (x, u)).hasFDerivAt
    have ha : HasDerivAt (fun x : ℝ => 5 * π / 4 * x) (5 * π / 4) x := by
      simpa using (hasDerivAt_id x).const_mul (5 * π / 4)
    have hx : fderiv ℝ band (x, u) (1, 0) = ((2 - u) / 6 * (-sin (5 * π / 4 * x) * (5 * π / 4)),
        (2 - u) / 6 * (cos (5 * π / 4 * x) * (5 * π / 4))) :=
      (HasFDerivAt.comp_hasDerivAt (l := band) x hd
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x u))).unique
          ((ha.cos.const_mul ((2 - u) / 6)).prodMk (ha.sin.const_mul ((2 - u) / 6)))
    have hb : HasDerivAt (fun u : ℝ => (2 - u) / 6) (-1 / 6) u :=
      ((hasDerivAt_id u).const_sub 2).div_const 6
    have hy : fderiv ℝ band (x, u) (0, 1) =
        (-1 / 6 * cos (5 * π / 4 * x), -1 / 6 * sin (5 * π / 4 * x)) :=
      (HasFDerivAt.comp_hasDerivAt (l := band) u hd
        ((hasDerivAt_const u x).prodMk (hasDerivAt_id u))).unique
          ((hb.mul_const (cos (5 * π / 4 * x))).prodMk (hb.mul_const (sin (5 * π / 4 * x))))
    have h2 : cross (fderiv ℝ band (x, u) (1, 0)) (fderiv ℝ band (x, u) (0, 1)) =
        (2 - u) * π * (5 / 144) := by
      rw [hx, hy, cross]
      linear_combination (2 - u) * π * (5 / 144) * h1
    rw [h2]
    have := mul_pos (show 0 < 2 - u by linarith) pi_pos
    linarith
  · rintro q hq
    have hq₁ : (2 - u) / 6 * cos (5 * π / 4 * x) = q.1 := congrArg Prod.fst hq
    have hq₂ : (2 - u) / 6 * sin (5 * π / 4 * x) = q.2 := congrArg Prod.snd hq
    have h3 : ((2 - u) / 6) ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
      rw [← hq₁, ← hq₂]
      linear_combination -((2 - u) / 6) ^ 2 * h1
    have h4 : (0 : ℤ) < q.1 ^ 2 + q.2 ^ 2 := by
      exact_mod_cast (by rw [← h3]; nlinarith : (0 : ℝ) < q.1 ^ 2 + q.2 ^ 2)
    have h5 : q.1 ^ 2 + q.2 ^ 2 < (1 : ℤ) := by
      exact_mod_cast (by rw [← h3]; nlinarith : (q.1 : ℝ) ^ 2 + q.2 ^ 2 < 1)
    omega

/-- A map that runs round a circle a nonzero number of times passes every point. -/
private theorem surjective_of_winding {φ : ℝ → ℝ} (hφ : Continuous φ) {e : ℤ} (he : e ≠ 0)
    (h : ∀ x, φ (x + 1) = φ x + e) (t : ℝ) : ∃ x, φ x = t := by
  have hper : Function.Periodic (fun x => φ x - e * x) 1 := fun x => by
    simp only [h]
    ring
  have hn : ∀ n : ℤ, φ n = φ 0 + n * e := fun n => by
    have h1 := hper.int_mul n 0
    simp only [mul_one, zero_add, mul_zero, sub_zero] at h1
    linarith
  have he' : (e : ℝ) ≠ 0 := Int.cast_ne_zero.2 he
  set s : ℝ := (t - φ 0) / e with hs
  have hse : s * e = t - φ 0 := div_mul_cancel₀ _ he'
  rcases lt_or_gt_of_ne he' with h0 | h0
  · refine mem_range_of_exists_le_of_exists_ge hφ ⟨⌈s⌉, ?_⟩ ⟨⌊s⌋, ?_⟩
    · rw [hn]; nlinarith [Int.le_ceil s]
    · rw [hn]; nlinarith [Int.floor_le s]
  · refine mem_range_of_exists_le_of_exists_ge hφ ⟨⌊s⌋, ?_⟩ ⟨⌈s⌉, ?_⟩
    · rw [hn]; nlinarith [Int.floor_le s]
    · rw [hn]; nlinarith [Int.le_ceil s]

/-- A curve that comes to rest is no side of an immersed annulus: on the sides, too, the map is an
immersion. -/
theorem deriv_ne_zero_of_boundsImmersedAnnulus {γ γ' : ℝ → ℝ × ℝ}
    (h : BoundsImmersedAnnulus γ γ') :
    (∀ t, DifferentiableAt ℝ γ t → deriv γ t ≠ 0) ∧
      ∀ t, DifferentiableAt ℝ γ' t → deriv γ' t ≠ 0 := by
  obtain ⟨f, φ, ψ, p, q, e, e', hf, hφ, hψ, he, he', hper, himm, hside⟩ := h
  have key : ∀ (g : ℝ → ℝ × ℝ) (χ : ℝ → ℝ) (c : ℝ × ℝ) (k : ℤ) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      ContDiff ℝ ∞ χ → k ≠ 0 → (∀ x, χ (x + 1) = χ x + k) → (∀ x, f (x, u) = g (χ x) + c) →
      ∀ t, DifferentiableAt ℝ g t → deriv g t ≠ 0 := by
    intro g χ c k u hu hχ hk hχ1 hg t ht h0
    obtain ⟨x, rfl⟩ := surjective_of_winding hχ.continuous hk hχ1 t
    have hl : HasDerivAt (fun x : ℝ => (x, u)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x u)
    have h1 : HasDerivAt (fun x => f (x, u)) (fderiv ℝ f (x, u) (1, 0)) x :=
      HasFDerivAt.comp_hasDerivAt x (hf.differentiable (by simp) (x, u)).hasFDerivAt hl
    have h3 : HasDerivAt (fun x => f (x, u)) (deriv χ x • deriv g (χ x)) x := by
      rw [show (fun x => f (x, u)) = fun x => g (χ x) + c from funext hg]
      exact (ht.hasDerivAt.scomp x (hχ.differentiable (by simp) x).hasDerivAt).add_const c
    have h5 := h1.unique h3
    rw [h0, smul_zero] at h5
    refine (himm x u hu).1 ?_
    rw [h5]
    simp [cross]
  exact ⟨key γ φ 0 e 0 (by norm_num) hφ he (fun x => (hper x 0).2.1) fun x => by
      rw [(hside x).1, add_zero],
    key γ' ψ _ e' 1 (by norm_num) hψ he' (fun x => (hper x 0).2.2) fun x => (hside x).2⟩

/-- The horizontal curve and its pushed copy cobound no annulus: their parallel lifts meet. -/
theorem finger_not_boundsImmersedAnnulus : ¬ BoundsImmersedAnnulus level finger := by
  rintro ⟨f, φ, ψ, p, q, e, e', hf, -, hψ, he, -, hper, himm, hside⟩
  exact ModelPairs.false_of_annulus hf hψ he hper himm hside

/-- The crossings of the horizontal curve with its pushed copy. -/
theorem finger_intersectionParameters :
    intersectionParameters level finger = {(0, 0), (1 / 2, 1 / 2)} :=
  ModelPairs.crossings_eq

/-- The pushed copy is an admissible position against the horizontal curve. -/
theorem finger_isAdmissiblePair :
    IsAdmissiblePair (fun _ : Fin 1 => levelCurve) fun _ : Fin 1 => fingerCurve := by
  intro _ _
  refine ⟨fun s t p h => ?_, finger_not_boundsImmersedAnnulus⟩
  · obtain ⟨-, -, k, rfl⟩ := level_eq_finger h
    change cross (deriv level s) (deriv finger (k / 2)) ≠ 0
    rw [(hasDerivAt_level s).deriv, (hasDerivAt_finger _).deriv]
    simp [cross, show 2 * π * ((k : ℝ) / 2) = k * π by ring, cos_int_mul_pi, pi_ne_zero]
    exact zpow_ne_zero k (by norm_num)

/-- The horizontal curve with any local system. -/
def levelWith {n : ℕ} (hn : 0 < n) (Φ : GL (Fin n) (ZMod 2)) : DecoratedCurve :=
  graphCurve level isImmersed_level (fun _ => rfl) n hn Φ

/-- The pushed copy with any local system. -/
def fingerWith {n : ℕ} (hn : 0 < n) (Ψ : GL (Fin n) (ZMod 2)) : DecoratedCurve :=
  graphCurve finger isImmersed_finger (fun _ => rfl) n hn Ψ

/-- With any local systems the pushed copy is still admissible. -/
theorem fingerWith_isAdmissiblePair {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (Φ : GL (Fin n) (ZMod 2)) (Ψ : GL (Fin n') (ZMod 2)) :
    IsAdmissiblePair (fun _ : Fin 1 => levelWith hn Φ) fun _ : Fin 1 => fingerWith hn' Ψ :=
  finger_isAdmissiblePair

/-- The horizontal curve is pulled tight with any local system. -/
theorem levelWith_isPulledTight {n : ℕ} (hn : 0 < n) (Φ : GL (Fin n) (ZMod 2)) :
    (levelWith hn Φ).IsPulledTight :=
  graphCurve_isPulledTight _ _ (fun _ => rfl) _ _ _

/-- The pushed copy is pulled tight with any local system. -/
theorem fingerWith_isPulledTight {n : ℕ} (hn : 0 < n) (Ψ : GL (Fin n) (ZMod 2)) :
    (fingerWith hn Ψ).IsPulledTight :=
  graphCurve_isPulledTight _ _ (fun _ => rfl) _ _ _

/-- The horizontal curve and its pushed copy are pulled tight. -/
theorem graphCurves_isPulledTight : levelCurve.IsPulledTight ∧ fingerCurve.IsPulledTight :=
  ⟨graphCurve_isPulledTight _ _ _ _ _ _, graphCurve_isPulledTight _ _ _ _ _ _⟩

/-- A pulled tight curve is a pulled tight position of itself. -/
theorem isImage_self {c : DecoratedCurve} (hc : c.IsPulledTight) : c.IsImage id c :=
  ⟨hc, isTorusLift_id, LinearEquiv.refl _ _, Or.inl ⟨⟨fun _ => c.curve, 0, c.isImmersed.1.1.comp continuous_snd,
    fun _ _ => c.isImmersed.1.2, rfl, fun t => by simp [latticePoint]⟩, fun _ => rfl⟩⟩

/-- One plus the transport once round the circle backwards, on the tensor product of the local
systems of the horizontal curve and of its copy. -/
def transportMatrix {n n' : ℕ} (Φ : GL (Fin n) (ZMod 2)) (Ψ : GL (Fin n') (ZMod 2)) :
    Matrix (Fin n' × Fin n) (Fin n' × Fin n) (ZMod 2) :=
  fun x y => (if x = y then 1 else 0) +
    ((Ψ⁻¹ : GL (Fin n') (ZMod 2)) : Matrix (Fin n') (Fin n') (ZMod 2)) y.1 x.1 *
      ((Φ⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)) y.2 x.2

theorem finrank_floerHomology {r r' : ℕ} (C : Fin r → DecoratedCurve)
    (C' : Fin r' → DecoratedCurve) (h : IsAdmissiblePair C C') :
    Module.finrank (ZMod 2) (bigonHomology C C' h) = Module.finrank (ZMod 2)
      (LinearMap.ker (floerDifferential C C' h) ⧸
        (LinearMap.range (floerDifferential C C' h)).submoduleOf
          (LinearMap.ker (floerDifferential C C' h))) := rfl

/-- Law. For the pair with any local systems the differential squares to zero, and the homology
has twice the dimension of the tensors that the transport round the circle fixes. -/
theorem fingerWith_floerHomology {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (Φ : GL (Fin n) (ZMod 2)) (Ψ : GL (Fin n') (ZMod 2)) :
    floerDifferential _ _ (fingerWith_isAdmissiblePair hn hn' Φ Ψ) ∘ₗ
        floerDifferential _ _ (fingerWith_isAdmissiblePair hn hn' Φ Ψ) = 0 ∧
      Module.finrank (ZMod 2) (floerHomology _ _ (fingerWith_isAdmissiblePair hn hn' Φ Ψ)
        (fun _ => isImage_self (levelWith_isPulledTight hn Φ))
        fun _ => isImage_self (fingerWith_isPulledTight hn' Ψ)) =
        2 * Module.finrank (ZMod 2) (LinearMap.ker (transportMatrix Φ Ψ).vecMulLinear) := by
  let w : ℤ × ℤ → Matrix (Fin n' × Fin n) (Fin n' × Fin n) (ZMod 2) := fun k x y =>
    (Ψ ^ k.2).val y.1 x.1 * (Φ ^ k.1).val y.2 x.2
  have hw : transportMatrix Φ Ψ = w (0, 0) + w (-1, -1) := by
    ext x y
    rw [Matrix.add_apply]
    simp [transportMatrix, w, Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  rw [hw]
  exact ModelPairs.finrank_homology finger_intersectionParameters (B := IsBigon level finger)
    (fun _ _ _ _ => Iff.rfl) w _ (fun _ _ _ => rfl) rfl

open scoped Kronecker in
/-- Value. The printed formula `2 (k₁ k₂ - rk (A₁ ⊗ A₂ + I))` for two parallel curves that run in
the same direction, with any local systems. -/
theorem parallel_floerHomology_eq_formula {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (Φ : GL (Fin n) (ZMod 2)) (Ψ : GL (Fin n') (ZMod 2)) :
    Module.finrank (ZMod 2) (floerHomology _ _ (fingerWith_isAdmissiblePair hn hn' Φ Ψ)
        (fun _ => isImage_self (levelWith_isPulledTight hn Φ))
        fun _ => isImage_self (fingerWith_isPulledTight hn' Ψ)) =
      2 * (n * n' - ((Φ : Matrix (Fin n) (Fin n) (ZMod 2)) ⊗ₖ
        (Ψ : Matrix (Fin n') (Fin n') (ZMod 2)) + 1).rank) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [(fingerWith_floerHomology hn hn' Φ Ψ).2]
  refine congrArg (2 * ·) ?_
  let K := (Φ : Matrix (Fin n) (Fin n) (ZMod 2)) ⊗ₖ (Ψ : Matrix (Fin n') (Fin n') (ZMod 2))
  let K' := (Φ⁻¹ : GL (Fin n) (ZMod 2)).1 ⊗ₖ (Ψ⁻¹ : GL (Fin n') (ZMod 2)).1
  have hK : K' * K = 1 := by
    simp only [K, K', ← Matrix.mul_kronecker_mul, Units.inv_mul, Matrix.one_kronecker_one]
  have hT : transportMatrix Φ Ψ =
      (((K' + 1).submatrix (Equiv.prodComm (Fin n') (Fin n)) (Equiv.prodComm _ _))).transpose := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [transportMatrix, K', Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> simp_all [mul_comm, add_comm]
  have hrank : (K' + 1).rank = (K + 1).rank := by
    rw [show K' + 1 = K' * (K + 1) by rw [Matrix.mul_add, hK, Matrix.mul_one, add_comm]]
    exact Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_right_inverse hK)
  have hker := (transportMatrix Φ Ψ).vecMulLinear.finrank_range_add_finrank_ker
  rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Matrix.mulVecLin_transpose, hT, Matrix.rank_transpose, Matrix.rank_submatrix, hrank] at hker
  rw [hT, mul_comm n n', ← hker, Nat.add_sub_cancel_left]

open scoped Kronecker in
/-- Value. The same whatever the two curves are positions of: for the horizontal curve and a copy
that a finger move has pushed across it, with any local systems, the formula of the source gives
`2 (k₁ k₂ - rk (A₁ ⊗ A₂ + I))`. -/
theorem parallel_floerHomology :
    ∀ (c c' c₀ c₀' : DecoratedCurve) (K K' : ℝ × ℝ → ℝ × ℝ),
      c.curve = (fun t => (1 / 2 + t, 1 / 2)) →
      c'.curve = (fun t => (1 / 2 + t, 1 / 2 + sin (2 * π * t) / 8)) →
      ∀ (h : IsAdmissiblePair (fun _ : Fin 1 => c) fun _ : Fin 1 => c')
        (hc : ∀ _ : Fin 1, c₀.IsImage K c) (hc' : ∀ _ : Fin 1, c₀'.IsImage K' c'),
        Module.finrank (ZMod 2) (floerHomology _ _ h hc hc') =
          2 * (c.rank * c'.rank - (c.monodromy.val ⊗ₖ c'.monodromy.val + 1).rank) := by
  rintro ⟨γ, n, Φ, hn, hi⟩ ⟨γ', n', Ψ, hn', hi'⟩ c₀ c₀' K K' rfl rfl h hc hc'
  exact parallel_floerHomology_eq_formula hn hn' Φ Ψ

/-- A matrix of rank three of order seven. -/
def sevenCycle : GL (Fin 3) (ZMod 2) :=
  ⟨!![0, 0, 1; 1, 0, 1; 0, 1, 0], !![1, 1, 0; 0, 0, 1; 1, 0, 0], by decide, by decide⟩

/-- The local system of the example has order seven, so it is no involution. -/
theorem sevenCycle_order : sevenCycle ^ 7 = 1 ∧ sevenCycle ≠ sevenCycle⁻¹ := by
  constructor <;> decide +kernel

/-- The finite dimension of a space over the field with two elements, from the number of its
elements. -/
theorem finrank_ker_of_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (d : ℕ)
    (h : (Finset.univ.filter fun v => Matrix.vecMul v A = 0).card = 2 ^ d) :
    Module.finrank (ZMod 2) (LinearMap.ker A.vecMulLinear) = d := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker A.vecMulLinear)
  rw [ZMod.card, Fintype.card_subtype] at hc
  simp only [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hc
  exact Nat.pow_right_injective le_rfl (hc.symm.trans (by convert h))

/-- Value. The transvection against the trivial system gives dimension two, twice the fixed
vectors, not four. -/
theorem finger_floerHomology :
    Module.finrank (ZMod 2)
      (floerHomology (fun _ : Fin 1 => levelCurve) (fun _ : Fin 1 => fingerCurve)
        finger_isAdmissiblePair (fun _ => isImage_self graphCurves_isPulledTight.1)
        fun _ => isImage_self graphCurves_isPulledTight.2) = 2 :=
  (fingerWith_floerHomology two_pos one_pos transvection 1).2.trans (congrArg (2 * ·)
    (finrank_ker_of_card (transportMatrix transvection (1 : GL (Fin 1) (ZMod 2))) 1
      (by decide +kernel)))

/-- Value. Two parallel curves of one direction with the same local system of order seven have no
homology, as `A ⊗ A` fixes nothing, and with inverse local systems dimension six, twice what
`A ⊗ A⁻¹` fixes. -/
theorem sevenCycle_floerHomology :
    Module.finrank (ZMod 2) (floerHomology _ _
        (fingerWith_isAdmissiblePair three_pos three_pos sevenCycle sevenCycle)
        (fun _ => isImage_self (levelWith_isPulledTight three_pos sevenCycle))
        fun _ => isImage_self (fingerWith_isPulledTight three_pos sevenCycle)) = 0 ∧
      Module.finrank (ZMod 2) (floerHomology _ _
        (fingerWith_isAdmissiblePair three_pos three_pos sevenCycle sevenCycle⁻¹)
        (fun _ => isImage_self (levelWith_isPulledTight three_pos sevenCycle))
        fun _ => isImage_self (fingerWith_isPulledTight three_pos sevenCycle⁻¹)) = 6 :=
  ⟨(fingerWith_floerHomology three_pos three_pos sevenCycle sevenCycle).2.trans (congrArg (2 * ·)
      (finrank_ker_of_card (transportMatrix sevenCycle sevenCycle) 0 (by decide +kernel))),
    (fingerWith_floerHomology three_pos three_pos sevenCycle sevenCycle⁻¹).2.trans
      (congrArg (2 * ·)
        (finrank_ker_of_card (transportMatrix sevenCycle sevenCycle⁻¹) 3 (by decide +kernel)))⟩

/-- The horizontal curve a third of the way up. -/
def lowLevel (t : ℝ) : ℝ × ℝ := (1 / 2 + t, 1 / 3)

theorem isImmersed_lowLevel : IsImmersedCurve lowLevel := by
  refine ⟨⟨by unfold lowLevel; fun_prop,
    ⟨(1, 0), fun t => by simp [lowLevel, latticePoint]; ring⟩,
    fun t p => ne_latticePoint (by norm_num [lowLevel]) p⟩, by unfold lowLevel; fun_prop, fun t => ?_⟩
  rw [show deriv lowLevel t = (1, 0) from
    (HasDerivAt.prodMk ((hasDerivAt_id t).const_add (1 / 2 : ℝ))
      (hasDerivAt_const t (1 / 3 : ℝ))).deriv]
  simp

/-- Two horizontal curves at different heights cobound an embedded annulus. -/
theorem boundsImmersedAnnulus_parallel : BoundsImmersedAnnulus lowLevel level := by
  refine ⟨fun z => (1 / 2 + z.1, 1 / 3 + z.2 / 6), id, id, 0, (1, 0), 1, 1, by fun_prop,
    contDiff_id, contDiff_id, one_ne_zero, one_ne_zero,
    fun x u => ⟨by simp [latticePoint]; ring, by simp, by simp⟩, fun x u hu => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · have hD : HasFDerivAt (fun z : ℝ × ℝ => (1 / 2 + z.1, 1 / 3 + z.2 / 6))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((6 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
        (x, u) := by
      refine (hasFDerivAt_fst.const_add _).prodMk ?_
      simpa [div_eq_mul_inv, mul_comm] using
        ((hasFDerivAt_snd (p := (x, u))).const_smul ((6 : ℝ)⁻¹)).const_add (1 / 3 : ℝ)
    rw [hD.fderiv]
    simp [cross]
  · exact ne_latticePoint ⟨by simp; linarith [hu.1], by simp; linarith [hu.2]⟩
  · simp [lowLevel]
  · simp [level, latticePoint]; norm_num

/-- A curve and a parallel one that runs twice round cobound an annulus whose side covers the
first curve twice. -/
theorem boundsImmersedAnnulus_doubled :
    BoundsImmersedAnnulus lowLevel fun t => level (2 * t) := by
  refine ⟨fun z => (1 / 2 + 2 * z.1, 1 / 3 + z.2 / 6), fun x => 2 * x, id, 0, (2, 0), 2, 1,
    by fun_prop, by fun_prop, contDiff_id, two_ne_zero, one_ne_zero,
    fun x u => ⟨by simp [latticePoint]; ring, by push_cast; ring, by simp⟩,
    fun x u hu => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · have hD : HasFDerivAt (fun z : ℝ × ℝ => (1 / 2 + 2 * z.1, 1 / 3 + z.2 / 6))
        (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((6 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, u) := by
      refine ((hasFDerivAt_fst.const_mul (2 : ℝ)).const_add _).prodMk ?_
      simpa [div_eq_mul_inv, mul_comm] using
        ((hasFDerivAt_snd (p := (x, u))).const_smul ((6 : ℝ)⁻¹)).const_add (1 / 3 : ℝ)
    rw [hD.fderiv]
    simp [cross]
  · exact ne_latticePoint ⟨by simp; linarith [hu.1], by simp; linarith [hu.2]⟩
  · simp [lowLevel]
  · simp [level, latticePoint]; norm_num

/-- A parallel copy apart from the curve is not admissible. -/
theorem parallel_not_isAdmissiblePair :
    ¬ IsAdmissiblePair
      (fun _ : Fin 1 => graphCurve lowLevel isImmersed_lowLevel (fun _ => rfl) 1 one_pos 1)
      (fun _ : Fin 1 => graphCurve level isImmersed_level (fun _ => rfl) 1 one_pos 1) := fun h =>
  (h 0 0).2 boundsImmersedAnnulus_parallel

/-- Horizontal curves apart from each other are not admissible, whatever their local systems. -/
theorem apart_not_isAdmissiblePair :
    ∀ c c' : DecoratedCurve, c.curve = lowLevel → c'.curve = level →
      ¬ IsAdmissiblePair (fun _ : Fin 1 => c) (fun _ : Fin 1 => c') := fun _ _ hc hc' h =>
  (h 0 0).2 (hc ▸ hc' ▸ boundsImmersedAnnulus_parallel)

/-- A curve is not in admissible position with itself: it does not cross itself transversely. -/
theorem self_not_isAdmissiblePair :
    ¬ IsAdmissiblePair (fun _ : Fin 1 => levelCurve) (fun _ : Fin 1 => levelCurve) := fun h => by
  have := (h 0 0).1 0 0 0 (by simp [latticePoint])
  exact this (by simp [cross, mul_comm])

theorem straight_fst (t : ℝ) :
    straight (1, 0) t = (1 / 2 + t, 1 / 2) ∧ straight (0, 1) t = (1 / 2, 1 / 2 + t) := by
  simp [straight, latticePoint]

theorem hasDerivAt_straight (p : ℤ × ℤ) (t : ℝ) :
    HasDerivAt (straight p) (latticePoint p) t := by
  have h := ((hasDerivAt_id t).smul_const (latticePoint p)).const_add ((1 / 2, 1 / 2) : ℝ × ℝ)
  rwa [one_smul] at h

/-- The horizontal and the vertical curve are admissible and meet once. -/
theorem horizontal_vertical_isAdmissiblePair :
    IsAdmissiblePair (fun _ : Fin 1 => horizontal) (fun _ : Fin 1 => vertical) ∧
      intersectionParameters horizontal.curve vertical.curve = {(0, 0)} := by
  have heq : intersectionParameters (straight (1, 0)) (straight (0, 1)) = {(0, 0)} := by
    ext ⟨s, t⟩
    simp only [intersectionParameters, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq, mem_Ico,
      (straight_fst _).1, (straight_fst _).2]
    constructor
    · rintro ⟨⟨s0, s1⟩, ⟨t0, t1⟩, ⟨a, b⟩, h1⟩
      simp [latticePoint] at h1
      obtain ⟨h1, h2⟩ := h1
      have ha1 : (-1 : ℝ) < a := by linarith
      have ha2 : (a : ℝ) < 1 := by linarith
      have hb1 : (-1 : ℝ) < b := by linarith
      have hb2 : (b : ℝ) < 1 := by linarith
      have a1 : -1 < a := by exact_mod_cast ha1
      have a2 : a < 1 := by exact_mod_cast ha2
      have b1 : -1 < b := by exact_mod_cast hb1
      have b2 : b < 1 := by exact_mod_cast hb2
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      simp at h1 h2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by norm_num, by norm_num, 0, by simp [latticePoint]⟩
  refine ⟨fun _ _ => ⟨fun s t p _ => ?_, ?_⟩, heq⟩
  · change cross (deriv (straight (1, 0)) s) (deriv (straight (0, 1)) t) ≠ 0
    simp [(hasDerivAt_straight _ _).deriv, cross, latticePoint]
  · rintro ⟨f, φ, ψ, p, q, e, e', -, -, -, he, -, hper, -, hside⟩
    change ∀ x, f (x, 0) = straight (1, 0) (φ x) ∧ f (x, 1) = straight (0, 1) (ψ x) + latticePoint p
      at hside
    obtain ⟨h1, hφ, -⟩ := hper 0 0
    obtain ⟨h2, -, -⟩ := hper 0 1
    rw [(hside _).1, (hside _).1, hφ] at h1
    rw [(hside _).2, (hside _).2] at h2
    simp [straight, latticePoint, Prod.ext_iff] at h1 h2
    rw [h2.1] at h1
    exact he (by exact_mod_cast (by linarith [h1] : (e : ℝ) = 0))

/-- Value. Whatever the curves are positions of and whatever their local systems are, the
horizontal and the vertical curve have homology of dimension the product of the ranks: the formula
`k₁ k₂ #(γ₁ ∩ γ₂)` of the source for curves that cobound no annulus. -/
theorem crossing_floerHomology :
    ∀ (c c' c₀ c₀' : DecoratedCurve) (K K' : ℝ × ℝ → ℝ × ℝ),
      c.curve = (fun t => (1 / 2 + t, 1 / 2)) → c'.curve = (fun t => (1 / 2, 1 / 2 + t)) →
      ∀ (h : IsAdmissiblePair (fun _ : Fin 1 => c) fun _ : Fin 1 => c')
        (hc : ∀ _ : Fin 1, c₀.IsImage K c) (hc' : ∀ _ : Fin 1, c₀'.IsImage K' c'),
        Module.finrank (ZMod 2) (floerHomology _ _ h hc hc') = c.rank * c'.rank := by
  rintro ⟨γ, n, Φ, hn, hi⟩ ⟨γ', m, Ψ, hm, hi'⟩ c₀ c₀' K K' rfl rfl h hc hc'
  let C : Fin 1 → DecoratedCurve := fun _ => ⟨level, n, Φ, hn, hi⟩
  let C' : Fin 1 → DecoratedCurve := fun _ => ⟨ModelPairs.upright, m, Ψ, hm, hi'⟩
  have hX : ∀ x, x ∈ intersectionParameters level ModelPairs.upright ↔ x = (0, 0) := fun x =>
    ModelPairs.mem_crossing_iff
  let eB : Fin n × Fin m ≃ FloerBasis C C' :=
    { toFun := fun x => ⟨(0, 0), ⟨(0, 0), (hX _).2 rfl⟩, x.2, x.1⟩
      invFun := fun x => (x.2.2.2, x.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, ⟨x, hx⟩, y⟩ => by
        obtain rfl : i = (0, 0) := Subsingleton.elim _ _
        obtain rfl := (hX x).1 hx
        rfl }
  have : Finite (FloerBasis C C') := Finite.of_equiv _ eB
  refine (finrank_floerHomology C C' h).trans
    ((ModelPairs.finrank_homology_of_eq_zero (B := FloerBasis C C') ?_).trans ?_)
  · have hM : (fun i : Fin 1 × Fin 1 => bigonMatrix (C i.1) (C' i.2)) = 0 := funext fun i =>
      Matrix.ext fun x y => finsum_eq_zero_of_forall_eq_zero fun k =>
        if_neg fun ⟨f, φ, ψ, p, hf, hφ, _, _, _, _, _, hdet, hside⟩ =>
          ModelPairs.false_of_lens hf hφ hdet hside
    simp only [floerDifferential, hM]
    ext v x
    simp
  · rw [← Nat.card_congr eB, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- Value. Two curves that meet once and cobound no annulus have homology of dimension the product
of the ranks, whatever the automorphisms: the formula `k₁ k₂ #(γ₁ ∩ γ₂)` of the source. -/
theorem transverse_floerHomology {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (Φ : GL (Fin n) (ZMod 2))
    (Ψ : GL (Fin m) (ZMod 2))
    (hA : IsAdmissiblePair (fun _ : Fin 1 => straightCurve (1, 0) (Or.inl rfl) n hn Φ)
      fun _ : Fin 1 => straightCurve (0, 1) (Or.inr rfl) m hm Ψ) :
    Module.finrank (ZMod 2) (floerHomology _ _ hA
      (fun _ => isImage_self (straightCurve_isPulledTight _ _ _ _ _))
      fun _ => isImage_self (straightCurve_isPulledTight _ _ _ _ _)) = m * n :=
  (crossing_floerHomology _ _ _ _ id id (funext fun t => (straight_fst t).1)
    (funext fun t => (straight_fst t).2) hA _ _).trans (mul_comm _ _)

/-- The horizontal and the vertical curve are pulled tight. -/
theorem horizontal_vertical_isPulledTight : horizontal.IsPulledTight ∧ vertical.IsPulledTight :=
  ⟨straightCurve_isPulledTight _ _ _ _ _, straightCurve_isPulledTight _ _ _ _ _⟩

/-- The horizontal and the vertical curve have homology of dimension one, as the three-sphere
has. -/
theorem horizontal_vertical_floerHomology :
    Module.finrank (ZMod 2)
      (floerHomology (fun _ : Fin 1 => horizontal) (fun _ : Fin 1 => vertical)
        horizontal_vertical_isAdmissiblePair.1 (fun _ => isImage_self horizontal_vertical_isPulledTight.1)
        fun _ => isImage_self horizontal_vertical_isPulledTight.2) = 1 :=
  (transverse_floerHomology one_pos one_pos 1 1 horizontal_vertical_isAdmissiblePair.1).trans
    (mul_one 1)

/-- Two components of an admissible pair are admissible by themselves. -/
theorem component_isAdmissiblePair {r r' : ℕ} {C : Fin r → DecoratedCurve}
    {C' : Fin r' → DecoratedCurve} (h : IsAdmissiblePair C C') (a : Fin r) (b : Fin r') :
    IsAdmissiblePair (fun _ : Fin 1 => C a) fun _ : Fin 1 => C' b :=
  fun _ _ => h a b

open Classical in
/-- Law. The homology of collections is the sum over all pairs of their components. -/
theorem floerHomology_collections {r r' : ℕ} (C : Fin r → DecoratedCurve)
    (C' : Fin r' → DecoratedCurve) (h : IsAdmissiblePair C C') :
    Module.finrank (ZMod 2) (bigonHomology C C' h) =
      ∑ i : Fin r × Fin r', Module.finrank (ZMod 2)
        (bigonHomology (fun _ : Fin 1 => C i.1) (fun _ : Fin 1 => C' i.2)
          (component_isAdmissiblePair h i.1 i.2)) := by
  let hI : ∀ i : Fin r × Fin r', Fintype (intersectionParameters (C i.1).curve (C' i.2).curve) :=
    fun i => (finite_intersectionParameters (C i.1).isImmersed (C' i.2).isImmersed
      (h i.1 i.2).1).fintype
  rw [CurveFloer.finrank_floerHomology C C' h]
  refine Finset.sum_congr rfl fun i _ => ?_
  let _ : ∀ _ : Fin 1 × Fin 1, Fintype (intersectionParameters (C i.1).curve (C' i.2).curve) :=
    fun _ => hI i
  rw [CurveFloer.finrank_floerHomology (fun _ : Fin 1 => C i.1) (fun _ : Fin 1 => C' i.2)
    (component_isAdmissiblePair h i.1 i.2)]
  simp

/-- Two horizontal copies against the vertical curve are admissible. -/
theorem two_horizontal_vertical_isAdmissiblePair :
    IsAdmissiblePair (fun _ : Fin 2 => horizontal) fun _ : Fin 1 => vertical :=
  fun _ d => horizontal_vertical_isAdmissiblePair.1 0 d

/-- Value. A collection of two horizontal curves has twice the homology of one against the
vertical curve: every component of one collection meets every component of the other. -/
theorem two_horizontal_vertical_floerHomology :
    ∀ c c' : DecoratedCurve, c.curve = (fun t => (1 / 2 + t, 1 / 2)) →
      c'.curve = (fun t => (1 / 2, 1 / 2 + t)) →
      ∀ h : IsAdmissiblePair (fun _ : Fin 2 => c) (fun _ : Fin 1 => c'),
        Module.finrank (ZMod 2) (bigonHomology _ _ h) = 2 * (c'.rank * c.rank) := by
  rintro ⟨γ, n, Φ, hn, hi⟩ ⟨γ', m, Ψ, hm, hi'⟩ rfl rfl h
  rw [floerHomology_collections _ _ h]
  have e1 : (fun t : ℝ => ((1 / 2 + t, 1 / 2) : ℝ × ℝ)) = straight (1, 0) :=
    funext fun t => (straight_fst t).1.symm
  have e2 : (fun t : ℝ => ((1 / 2, 1 / 2 + t) : ℝ × ℝ)) = straight (0, 1) :=
    funext fun t => (straight_fst t).2.symm
  revert hi hi' h
  rw [e1, e2]
  intro hi hi' h
  refine (Finset.sum_congr rfl fun i _ => transverse_floerHomology hn hm Φ Ψ
    (component_isAdmissiblePair h i.1 i.2)).trans (by simp)

/-- With rank two local systems the horizontal and vertical curves are still admissible. -/
theorem transverse_rank_two_isAdmissiblePair :
    IsAdmissiblePair (fun _ : Fin 1 => straightCurve (1, 0) (Or.inl rfl) 2 two_pos transvection)
      fun _ : Fin 1 => straightCurve (0, 1) (Or.inr rfl) 2 two_pos transvection :=
  horizontal_vertical_isAdmissiblePair.1

/-- Value. Rank two against rank two on curves that meet once: dimension four. -/
theorem transverse_rank_two_floerHomology :
    Module.finrank (ZMod 2)
      (floerHomology (fun _ : Fin 1 => straightCurve (1, 0) (Or.inl rfl) 2 two_pos transvection)
        (fun _ : Fin 1 => straightCurve (0, 1) (Or.inr rfl) 2 two_pos transvection)
        transverse_rank_two_isAdmissiblePair (fun _ => isImage_self (straightCurve_isPulledTight _ _ _ _ _))
        fun _ => isImage_self (straightCurve_isPulledTight _ _ _ _ _)) = 4 :=
  transverse_floerHomology two_pos two_pos transvection transvection
    transverse_rank_two_isAdmissiblePair

/-- Minus the identity is a lift of the elliptic involution. -/
theorem isTorusLift_neg : IsTorusLift fun w : ℝ × ℝ => -w :=
  ⟨(Homeomorph.neg (ℝ × ℝ)).isHomeomorph, AddEquiv.neg (ℤ × ℤ), 0,
    by simp [latticePoint, Prod.ext_iff],
    fun x q => by simp [latticePoint, Prod.ext_iff]; constructor <;> ring⟩

/-- The exchange of the coordinates is a lift of a homeomorphism reversing the orientation. -/
theorem isTorusLift_swap : IsTorusLift (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
  ⟨(Homeomorph.prodComm ℝ ℝ).isHomeomorph, AddEquiv.prodComm, 0,
    by simp [latticePoint, Prod.ext_iff], fun x q => by simp [latticePoint, Prod.ext_iff]⟩

/-- Rounding the coordinates down commutes with the lattice and is no lift of a homeomorphism. -/
theorem not_isTorusLift_floor :
    ¬ IsTorusLift fun w : ℝ × ℝ => latticePoint (⌊w.1⌋, ⌊w.2⌋) := fun h => by
  have := congrArg Prod.fst (h.1.injective (a₁ := (0, 0)) (a₂ := (1 / 2, 0)) (by norm_num))
  norm_num at this

/-- Link. A change of parametrisation is a lift of a homeomorphism of the punctured torus. -/
theorem isTorusLift_of_isTorusChange :
    ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → IsTorusLift H := by
  rintro H ⟨h0, a, b, c, d, hdet, hadd⟩
  refine ⟨H.isHomeomorph,
    { toFun := fun q => (a * q.1 + b * q.2, c * q.1 + d * q.2)
      invFun := fun q => (d * q.1 - b * q.2, a * q.2 - c * q.1)
      left_inv := fun q => Prod.ext (by linear_combination q.1 * hdet)
        (by linear_combination q.2 * hdet)
      right_inv := fun q => Prod.ext (by linear_combination q.1 * hdet)
        (by linear_combination q.2 * hdet)
      map_add' := fun q q' => by ext <;> simp <;> ring }, 0,
    by simp [h0, latticePoint, Prod.ext_iff], fun x q => hadd x q.1 q.2⟩

/-- The image of a curve: the horizontal curve goes to itself under the identity, to itself
reversed under minus the identity, to the vertical curve under the exchange of the axes, and
never to the vertical curve under the identity. -/
theorem isImage_examples :
    horizontal.IsImage id horizontal ∧ horizontal.IsImage (fun w => -w) horizontal ∧
      horizontal.IsImage Prod.swap vertical ∧ ¬ horizontal.IsImage id vertical := by
  have hrefl : ∀ γ, IsClosedCurve γ → ∀ (γ' : ℝ → ℝ × ℝ) (p : ℤ × ℤ),
      (∀ t, γ t = γ' t + latticePoint p) → IsFreelyHomotopic γ γ' := fun γ hγ γ' p h =>
    ⟨fun _ => γ, p, hγ.1.comp continuous_snd, fun _ _ => hγ.2, rfl, h⟩
  have hrev : IsClosedCurve fun t => straight (1, 0) (-t) := by
    obtain ⟨h1, ⟨p, h2⟩, h3⟩ := (straight_isImmersed (1, 0) (Or.inl rfl)).1
    refine ⟨h1.comp continuous_neg, ⟨-p, fun t => ?_⟩, fun t => h3 (-t)⟩
    have := h2 (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring] at this
    simp only
    rw [this]
    simp [latticePoint, add_assoc]
  have hH : horizontal.IsPulledTight := straightCurve_isPulledTight _ _ _ _ _
  have hV : vertical.IsPulledTight := straightCurve_isPulledTight _ _ _ _ _
  refine ⟨⟨hH, isTorusLift_id, LinearEquiv.refl _ _, Or.inl ⟨hrefl _ horizontal.isImmersed.1 _ 0
      fun t => by simp [latticePoint], fun v => rfl⟩⟩,
    ⟨hH, isTorusLift_neg, LinearEquiv.refl _ _, Or.inr ⟨?_, fun v => ?_⟩⟩,
    ⟨hV, isTorusLift_swap, LinearEquiv.refl _ _, Or.inl ⟨?_, fun v => rfl⟩⟩, ?_⟩
  · refine hrefl _ ⟨?_, ?_, ?_⟩ _ (-1, -1) fun t => ?_
    · exact (horizontal.isImmersed.1.1).neg
    · exact ⟨(-1, 0), fun t => by
        simp [horizontal, straightCurve, straight, latticePoint]; ring⟩
    · intro t p h
      refine horizontal.isImmersed.1.2.2 t (-p) ?_
      rw [← neg_neg (horizontal.curve t)]
      simp only at h
      rw [h]
      simp [latticePoint]
    · simp [horizontal, straightCurve, straight, latticePoint]
      constructor <;> ring
  · show Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) v =
      Matrix.mulVec (((1 : GL (Fin 1) (ZMod 2))⁻¹ : GL (Fin 1) (ZMod 2)) :
        Matrix (Fin 1) (Fin 1) (ZMod 2)) v
    rw [inv_one, Units.val_one]
  · have hv : ∀ t, Prod.swap (horizontal.curve t) = vertical.curve t := fun t => by
      simp [horizontal, vertical, straightCurve, straight, latticePoint]
    refine hrefl _ ?_ _ 0 fun t => by simp [hv, latticePoint]
    simp only [hv]
    exact vertical.isImmersed.1
  · rintro ⟨-, -, e, ⟨h, -⟩ | ⟨h, -⟩⟩ <;>
      (have h' := congrArg Prod.fst (displacement_eq h)
       simp [horizontal, vertical, straightCurve, straight, latticePoint] at h')

/-- **A Dehn twist**: it takes the horizontal curve to the diagonal one, and the inverse twist does
not. -/
theorem twist_isImage :
    ∀ (h : IsImmersedCurve fun t : ℝ => ((1 / 2 + t, 1 / 2) : ℝ × ℝ))
      (h' : IsImmersedCurve fun t : ℝ => ((1 / 2 + t, 1 + t) : ℝ × ℝ)),
      DecoratedCurve.IsImage (fun w => (w.1, w.2 + w.1)) ⟨_, 1, 1, one_pos, h⟩
          ⟨_, 1, 1, one_pos, h'⟩ ∧
        ¬ DecoratedCurve.IsImage (fun w => (w.1, w.2 - w.1)) ⟨_, 1, 1, one_pos, h⟩
          ⟨_, 1, 1, one_pos, h'⟩ := by
  refine fun h h' => ⟨⟨graphCurve_isPulledTight _ h' (fun _ => rfl) 1 one_pos 1, ?_,
    LinearEquiv.refl _ _, Or.inl ⟨⟨fun _ t => (1 / 2 + t, 1 + t), 0, h'.1.1.comp continuous_snd,
      fun _ _ => h'.1.2, funext fun t => Prod.ext rfl ?_, fun t => ?_⟩, fun v => rfl⟩⟩, ?_⟩
  · refine isTorusLift_of_isTorusChange ⟨⟨fun w => (w.1, w.2 + w.1), fun w => (w.1, w.2 - w.1),
      fun w => by simp, fun w => by simp⟩, by fun_prop, by fun_prop⟩ ⟨by simp, 1, 0, 1, 1, by simp,
        fun w a b => ?_⟩
    refine Prod.ext ?_ ?_ <;> simp [latticePoint]
    ring
  · ring
  · simp [latticePoint]
  · rintro ⟨-, -, e, ⟨h1, -⟩ | ⟨h1, -⟩⟩
    · have h2 := congrArg Prod.snd (displacement_eq h1)
      norm_num at h2
    · have h2 := congrArg Prod.fst (displacement_eq h1)
      norm_num at h2

/-- A kinked curve, though homotopic to the horizontal one, is a pulled tight position of no
curve. -/
theorem kinked_not_isImage :
    ∀ c c' : DecoratedCurve,
      c'.curve = (fun t => (t - sin (2 * π * t) / 4, 1 / 2 + cos (2 * π * t) / 8)) →
        ¬ c.IsImage id c' := by
  rintro c c' hc' ⟨hmin, -⟩
  have hk : c'.curve = kinkedCurve.curve := hc'
  refine kinkedCurve_not_isPulledTight ?_
  simpa only [DecoratedCurve.IsPulledTight, hk] using hmin

/-- A homotopy inside the row between two lattice lines, the abscissa kept. -/
theorem isFreelyHomotopic_of_row {γ γ' : ℝ → ℝ × ℝ} (h : IsClosedCurve γ) (h' : IsClosedCurve γ')
    (hx : ∀ t, (γ t).1 = (γ' t).1) (hy : ∀ t, (γ t).2 ∈ Ioo (0 : ℝ) 1)
    (hy' : ∀ t, (γ' t).2 ∈ Ioo (0 : ℝ) 1) {d : ℤ}
    (hd : ∀ t, γ (t + 1) = γ t + latticePoint (d, 0))
    (hd' : ∀ t, γ' (t + 1) = γ' t + latticePoint (d, 0)) : IsFreelyHomotopic γ γ' := by
  have hc := h.1
  have hc' := h'.1
  refine ⟨fun u t => (1 - u) • γ t + u • γ' t, 0, by fun_prop, fun u hu => ⟨⟨(d, 0), fun t => ?_⟩,
    fun t q => ne_latticePoint ?_ q⟩, funext fun t => by simp, fun t => by simp [latticePoint]⟩
  · simp only [hd, hd', smul_add]
    rw [show ((1 - u) • γ t + (1 - u) • latticePoint (d, 0)) +
        (u • γ' t + u • latticePoint (d, 0)) = (1 - u) • γ t + u • γ' t +
          ((1 - u) • latticePoint (d, 0) + u • latticePoint (d, 0)) by abel, ← add_smul]
    simp
  · have := (convex_Ioo (0 : ℝ) 1) (hy t) (hy' t) (show (0 : ℝ) ≤ 1 - u by linarith [hu.2]) hu.1
      (sub_add_cancel 1 u)
    simpa using this

/-- The horizontal curve run twice. -/
def doubledLevel (t : ℝ) : ℝ × ℝ := (1 / 2 + 2 * t, 1 / 2)

/-- The horizontal curve run twice with the two strands crossing once. -/
def doubledSine (t : ℝ) : ℝ × ℝ := (1 / 2 + 2 * t, 1 / 2 + sin (2 * π * t) / 8)

theorem doubledSine_add (t : ℝ) : doubledSine (t + 1) = doubledSine t + latticePoint (2, 0) := by
  simp [doubledSine, latticePoint, mul_add, sin_add_two_pi]
  ring

theorem doubledLevel_add (t : ℝ) :
    doubledLevel (t + 1) = doubledLevel t + latticePoint (2, 0) := by
  simp [doubledLevel, latticePoint]
  ring

theorem isImmersed_doubledSine : IsImmersedCurve doubledSine := by
  refine ⟨⟨by unfold doubledSine; fun_prop, ⟨(2, 0), doubledSine_add⟩,
    fun t p => ne_latticePoint (x := doubledSine t) (finger_snd_mem t) p⟩,
    by unfold doubledSine; fun_prop, fun t => ?_⟩
  have hx : HasDerivAt (fun x : ℝ => 1 / 2 + 2 * x) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (1 / 2 : ℝ)
  have hy : HasDerivAt (fun x : ℝ => (finger x).2) (cos (2 * π * t) * (π / 4)) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_finger t)
  have hd : HasDerivAt doubledSine (2, cos (2 * π * t) * (π / 4)) t := hx.prodMk hy
  rw [hd.deriv]
  simp

/-- It meets itself at one pair of parameters only. -/
theorem doubledSine_selfIntersections : selfIntersections doubledSine ⊆ {(0, 1 / 2)} := by
  rintro ⟨a, b⟩ ⟨(h0 : 0 ≤ a), (hab : a < b), (hb : b < 1), ⟨i, j⟩, h⟩
  simp only [doubledSine, latticePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
  obtain ⟨h1, h2⟩ := h
  have i1 : -2 < i := by exact_mod_cast (by linarith : (-2 : ℝ) < i)
  have i2 : i < 0 := by exact_mod_cast (by linarith : (i : ℝ) < 0)
  obtain rfl : i = -1 := by omega
  obtain rfl : b = a + 1 / 2 := by push_cast at h1; linarith
  have s1 := abs_le.1 (abs_sin_le_one (2 * π * a))
  rw [show 2 * π * (a + 1 / 2) = 2 * π * a + π by ring, sin_add_pi] at h2
  have j1 : -1 < j := by exact_mod_cast (by linarith : (-1 : ℝ) < j)
  have j2 : j < 1 := by exact_mod_cast (by linarith : (j : ℝ) < 1)
  obtain rfl : j = 0 := by omega
  have ha : 2 * π * a < π := by nlinarith [pi_pos]
  have hz : 2 * π * a = 0 := (sin_eq_zero_iff_of_lt_of_lt (by nlinarith [pi_pos]) ha).1
    (by push_cast at h2; linarith)
  have : a = 0 := by simpa [pi_ne_zero] using hz
  subst this
  norm_num

/-- Periodic curves have pulled tight positions too: the line run twice with one crossing is one,
since a curve that runs twice meets itself. -/
theorem periodic_isImage :
    ∀ c : DecoratedCurve, c.curve = doubledSine → c.IsImage id c ∧ c.IsProperPower := by
  intro c hc
  refine ⟨⟨⟨fun x h => ?_, fun γ' hγ' h => ?_⟩, isTorusLift_id, LinearEquiv.refl _ _, Or.inl
    ⟨⟨fun _ => c.curve, 0, c.isImmersed.1.1.comp continuous_snd, fun _ _ => c.isImmersed.1.2, rfl,
      fun t => by simp [latticePoint]⟩, fun v => rfl⟩⟩,
    level, 2, le_rfl, isImmersed_level, ?_⟩
  · rw [hc] at h
    have h' := congrArg Prod.fst (displacement_eq h)
    simp [doubledSine] at h'
  · obtain ⟨q, hq⟩ := hγ'.1.2.1
    rw [hc] at h
    have h' := displacement_eq h
    rw [← zero_add (1 : ℝ), doubledSine_add, hq, add_sub_cancel_left, add_sub_cancel_left] at h'
    have hne : (selfIntersections γ').Nonempty :=
      selfIntersections_nonempty_of_double hγ'.1.1 fun t => (hq t).trans (by rw [h'])
    rw [hc]
    calc (selfIntersections doubledSine).encard
        ≤ ({(0, 1 / 2)} : Set (ℝ × ℝ)).encard := encard_le_encard doubledSine_selfIntersections
      _ = 1 := encard_singleton _
      _ ≤ (selfIntersections γ').encard := one_le_encard_iff_nonempty.2 hne
  · rw [hc]
    refine isFreelyHomotopic_of_row isImmersed_doubledSine.1
      ⟨by unfold level; fun_prop, ⟨(2, 0), fun t => ?_⟩, fun t p => ne_latticePoint ?_ p⟩
      (fun t => by simp [doubledSine, level]) (fun t => finger_snd_mem t)
      (fun t => by norm_num [level]) doubledSine_add fun t => ?_
    · simp [level, latticePoint]; ring
    · norm_num [level]
    · simp [level, latticePoint]; ring

/-- The straight line run twice meets itself along its whole length, so it is a pulled tight
position of no curve. -/
theorem doubled_not_isImage :
    ∀ c c' : DecoratedCurve, c'.curve = doubledLevel → ¬ c.IsImage id c' := by
  rintro c c' hc' ⟨⟨-, hmin⟩, -⟩
  have hclosed : IsClosedCurve doubledLevel := ⟨by unfold doubledLevel; fun_prop,
    ⟨(2, 0), doubledLevel_add⟩, fun t p => ne_latticePoint (by norm_num [doubledLevel]) p⟩
  have h := hmin doubledSine isImmersed_doubledSine (hc' ▸ isFreelyHomotopic_of_row hclosed
    isImmersed_doubledSine.1 (fun _ => rfl) (fun t => by norm_num [doubledLevel])
    (fun t => finger_snd_mem t) doubledLevel_add doubledSine_add)
  rw [hc'] at h
  have hinf : (selfIntersections doubledLevel).Infinite := by
    refine Set.infinite_of_injOn_mapsTo (f := fun a : ℝ => (a, a + 1 / 2))
      (fun a _ b _ e => congrArg Prod.fst e) (fun a ha => ?_) (Ioo_infinite (show (0 : ℝ) < 1 / 2 by norm_num))
    refine ⟨ha.1.le, by simp, by linarith [ha.2], (-1, 0), ?_⟩
    simp [doubledLevel, latticePoint]
    ring
  rw [hinf.encard_eq] at h
  exact absurd (top_unique h) (encard_ne_top_iff.2
    ((Set.finite_singleton _).subset doubledSine_selfIntersections))

/-- A pulled tight position is one up to homotopy only: the pushed copy, though no straight line,
is a pulled tight position of the horizontal curve, with the same local system. -/
theorem finger_isImage :
    ∀ (n : ℕ) (hn : 0 < n) (Φ : GL (Fin n) (ZMod 2)),
      (levelWith hn Φ).IsImage id (fingerWith hn Φ) := fun n hn Φ =>
  ⟨graphCurve_isPulledTight _ _ _ _ _ _, isTorusLift_id, LinearEquiv.refl _ _, Or.inl
    ⟨isFreelyHomotopic_of_row isImmersed_level.1 isImmersed_finger.1 (fun _ => rfl)
      (fun t => by norm_num [levelWith, graphCurve, level]) (fun t => finger_snd_mem t)
      (d := 1) (fun t => by simp [levelWith, graphCurve, level, latticePoint]; ring)
      (fun t => by simp [fingerWith, graphCurve, finger, latticePoint, mul_add, sin_add_two_pi]; ring),
    fun v => rfl⟩⟩

/-- Value. Minus the identity reverses the horizontal curve, so it carries the local system of
order seven to its inverse. -/
theorem seven_reversed_isImage :
    ∀ hi : IsImmersedCurve fun t : ℝ => ((1 / 2 + t, 1 / 2) : ℝ × ℝ),
      DecoratedCurve.IsImage (fun w => -w) ⟨_, 3, sevenCycle, three_pos, hi⟩
        ⟨_, 3, sevenCycle⁻¹, three_pos, hi⟩ := fun hi => by
  refine ⟨graphCurve_isPulledTight level hi (fun _ => rfl) 3 three_pos sevenCycle⁻¹, isTorusLift_neg,
    LinearEquiv.refl _ _, Or.inr ⟨⟨fun _ t => -level t, (-1, -1), by unfold level; fun_prop,
      fun _ _ => ⟨⟨(-1, 0), fun t => ?_⟩, fun t q e => ?_⟩, rfl, fun t => ?_⟩, fun v => ?_⟩⟩
  · simp [level, latticePoint]; ring
  · refine isImmersed_level.1.2.2 t (-q) ?_
    rw [← neg_neg (level t), show -level t = latticePoint q from e]
    simp [latticePoint]
  · simp [level, latticePoint]
    constructor <;> ring
  · simp only [LinearEquiv.refl_apply, inv_inv]

/-- The local system matters: with a matrix of order seven the horizontal curve is no image of the
same curve with the inverse matrix, as the two are not conjugate. -/
theorem seven_not_isImage_inverse :
    ∀ hi : IsImmersedCurve fun t : ℝ => ((1 / 2 + t, 1 / 2) : ℝ × ℝ),
      ¬ DecoratedCurve.IsImage id ⟨_, 3, sevenCycle, three_pos, hi⟩
        ⟨_, 3, sevenCycle⁻¹, three_pos, hi⟩ := by
  have key : ∀ e : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2),
      ¬ ∀ v, e (sevenCycle.val.mulVec v) = (sevenCycle⁻¹).val.mulVec (e v) := fun e h => by
    have hf : ∀ v : Fin 3 → ZMod 2, sevenCycle.val.mulVec (sevenCycle.val.mulVec
        (sevenCycle.val.mulVec v)) + sevenCycle.val.mulVec v + v = 0 := by
      decide +kernel
    obtain ⟨v, hv⟩ := e.surjective ![1, 0, 0]
    have := congrArg e (hf v)
    rw [map_add, map_add, map_zero, h, h, h, hv] at this
    revert this
    decide +kernel
  rintro hi ⟨-, -, e, ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact key e h
  · have h' := congrArg Prod.fst (displacement_eq h)
    simp at h'
    linarith

/-- A map of the plane that is no lift of a homeomorphism of the punctured torus gives no image:
neither a translation that moves the puncture, nor the doubling. -/
theorem not_torus_map_not_isImage :
    ∀ c c' : DecoratedCurve, ¬ c.IsImage (fun w => w + ((1 / 2 : ℝ), (0 : ℝ))) c' ∧
      ¬ c.IsImage (fun w => w + w) c' := by
  refine fun c c' => ⟨?_, ?_⟩
  · rintro ⟨-, ⟨-, A, p, h0, -⟩, -⟩
    simp [latticePoint, Prod.ext_iff] at h0
    have h2 : (2 * p.1 : ℤ) = 1 := by exact_mod_cast (by linarith [h0.1] : (2 : ℝ) * p.1 = 1)
    omega
  · rintro ⟨-, ⟨-, A, p, h0, hA⟩, -⟩
    obtain ⟨q, hq⟩ := A.surjective (1, 0)
    have h := hA 0 q
    simp only [add_zero] at h0
    simp [hq, latticePoint, Prod.ext_iff] at h
    simp [latticePoint, Prod.ext_iff] at h0
    have h2 : (2 * q.1 : ℤ) = 1 := by
      exact_mod_cast (by linarith [h.1, h0.1] : (2 : ℝ) * q.1 = 1)
    omega

/-- A map that folds the torus over itself is no homeomorphism and gives no image, although it keeps
the lattice and commutes with it. -/
theorem fold_not_isImage :
    ∀ c c' : DecoratedCurve,
      ¬ c.IsImage (fun w => (w.1 + Real.sin (2 * Real.pi * w.1) / 4, w.2)) c' := by
  rintro c c' ⟨-, ⟨hK, -⟩, -⟩
  have h : ((1 / 4, 0) : ℝ × ℝ) = (1 / 2, 0) := hK.injective (by
    have h1 : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
    have h2 : 2 * Real.pi * (1 / 2) = Real.pi := by ring
    simp only [h1, h2, Real.sin_pi_div_two, Real.sin_pi]
    norm_num)
  norm_num [Prod.ext_iff] at h

/-- The horizontal curve two thirds of the way up. -/
def highLevel (t : ℝ) : ℝ × ℝ := (1 / 2 + t, 2 / 3)

/-- Horizontal curves at different heights cross transversely: they do not meet. -/
theorem horizontals_isTransverse :
    IsTransverse lowLevel highLevel ∧ IsTransverse highLevel lowLevel := by
  constructor <;> intro s t p h <;> exfalso <;>
    (have h2 := congrArg Prod.snd h
     simp [lowLevel, highLevel, latticePoint] at h2
     have h3 : (3 * p.2 : ℤ) = 1 ∨ (3 * p.2 : ℤ) = -1 := by
       first
         | exact Or.inl (by exact_mod_cast (by linarith : (3 : ℝ) * p.2 = 1))
         | exact Or.inr (by exact_mod_cast (by linarith : (3 : ℝ) * p.2 = -1))
     omega)

/-- A diffeomorphism of the plane with a square about the lattice point `0`. -/
def squash (z : ℝ × ℝ) : ℝ × ℝ := (arctan z.1 / π, arctan z.2 / π)

/-- The lower side of a lens about the puncture. -/
def aroundLow (u : ℝ) : ℝ × ℝ := squash (u, -lensHeight u)

/-- The upper side of a lens about the puncture. -/
def aroundHigh (u : ℝ) : ℝ × ℝ := squash (u, lensHeight u)

/-- A bigon does not cover the puncture: the loop of the two sides winds round it. -/
theorem puncture_not_isBigon : ¬ IsBigon aroundLow aroundHigh (-1) 1 (-1) 1 := by
  rintro ⟨f, φ, ψ, p, hf, -, -, h1, h2, h3, h4, hdet, hside⟩
  have hq : π / 4 / π = 1 / 4 := by field_simp
  have hlow : aroundLow (-1) = (-(1 / 4), 0) ∧ aroundLow 1 = (1 / 4, 0) ∧
      aroundHigh (-1) = (-(1 / 4), 0) ∧ aroundHigh 1 = (1 / 4, 0) := by
    simp [aroundLow, aroundHigh, squash, lensHeight, neg_div, hq]
  have hp : latticePoint p = 0 := by
    have e := hside (-1) (by norm_num)
    rw [h1, h3, hlow.1, hlow.2.2.1] at e
    rw [show -lensHeight (-1) = lensHeight (-1) by norm_num [lensHeight]] at e
    exact left_eq_add.1 (e.1.symm.trans e.2)
  let toC : ℝ × ℝ → ℂ := fun x => (x.1 : ℂ) + (x.2 : ℂ) * Complex.I
  let g : ℝ × ℝ → ℂ := fun z => toC (f (z.1, z.2 * lensHeight z.1))
  have hg : ContDiff ℝ 2 g := by
    have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.2 le_top)
    have hF : ContDiff ℝ 2 fun z : ℝ × ℝ => f (z.1, z.2 * lensHeight z.1) :=
      hf2.comp (by unfold lensHeight; fun_prop)
    exact (Complex.ofRealCLM.contDiff.comp hF.fst).add
      ((Complex.ofRealCLM.contDiff.comp hF.snd).mul contDiff_const)
  have hne : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g z ≠ 0 := fun ⟨u, v⟩ ⟨hu, hv⟩ h0 => by
    have hw : 0 ≤ lensHeight u := by unfold lensHeight; nlinarith [hu.1, hu.2]
    have hmem : ((u, v * lensHeight u) : ℝ × ℝ) ∈ lens := by
      simp only [lens, mem_ofPred_eq, abs_le]
      constructor <;> nlinarith [hv.1, hv.2]
    refine (hdet _ hmem).2 0 ?_
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp [g, toC] at hre him
    simpa [latticePoint, Prod.ext_iff] using And.intro hre him
  have hbot : ∀ u ∈ Icc (-1 : ℝ) 1, g (u, -1) = toC (aroundLow (φ u)) := fun u hu => by
    simp [g, ← (hside u hu).1]
  have htop : ∀ u ∈ Icc (-1 : ℝ) 1, g (u, 1) = toC (aroundHigh (ψ u)) := fun u hu => by
    have e := (hside u hu).2
    rw [hp, add_zero] at e
    simp [g, e]
  have hcuts : ∀ x, Complex.I * toC (aroundLow x) ∈ Complex.slitPlane ∧
      -Complex.I * toC (aroundHigh x) ∈ Complex.slitPlane := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · have : 0 < arctan (1 / 2) / π := div_pos (arctan_pos.2 (by norm_num)) pi_pos
      constructor <;> left <;> simpa [toC, aroundLow, aroundHigh, squash, lensHeight, neg_div,
        -Complex.ofReal_arctan] using this
    · have : arctan x / π ≠ 0 := div_ne_zero (arctan_eq_zero_iff.not.2 hx) pi_ne_zero
      constructor <;> right <;> simpa [toC, aroundLow, aroundHigh, squash, -Complex.ofReal_arctan]
        using this
  have hline : ∀ (v u : ℝ), HasDerivAt (fun x => g (x, v)) (fderiv ℝ g (u, v) (1, 0)) u :=
    fun v u => (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt u
      (HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u v))
  have hint : ∀ (c : ℂ) (v : ℝ), c ≠ 0 → v ∈ Icc (-1 : ℝ) 1 →
      (∀ u ∈ Icc (-1 : ℝ) 1, c * g (u, v) ∈ Complex.slitPlane) →
      (∫ u in (-1 : ℝ)..1, fderiv ℝ g (u, v) (1, 0) / g (u, v)) =
        Complex.log (c * g (1, v)) - Complex.log (c * g (-1, v)) := fun c v hc hv h => by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => Complex.log (c * g (u, v)))
      (fun u hu => ?_) ?_
    · rw [uIcc_of_le (by norm_num)] at hu
      have h := ((hline v u).const_mul c).clog_real (h u hu)
      rwa [mul_div_mul_left _ _ hc] at h
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num)]
      exact ((((hg.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).continuous.comp
        (by fun_prop)).continuousOn).div (hg.continuous.comp (by fun_prop)).continuousOn
        fun u hu => hne (u, v) ⟨hu, hv⟩
  have hends : ∀ u v : ℝ, u = 1 ∨ u = -1 → fderiv ℝ g (u, v) (0, 1) = 0 := fun u v hu => by
    have e := (hg.differentiable (by norm_num) (u, v)).hasFDerivAt.comp_hasDerivAt v
      (HasDerivAt.prodMk (hasDerivAt_const v u) (hasDerivAt_id v))
    refine e.unique ((hasDerivAt_const v (g (u, v))).congr_of_eventuallyEq (.of_forall fun y => ?_))
    rcases hu with rfl | rfl <;> simp [g, lensHeight]
  have h := log_boundary_integral_eq_zero hg (by norm_num : (-1 : ℝ) ≤ 1)
    (by norm_num : (-1 : ℝ) ≤ 1) hne
  rw [hint (-Complex.I) 1 (by simp) (by norm_num) fun u hu => htop u hu ▸ (hcuts _).2,
    hint Complex.I (-1) Complex.I_ne_zero (by norm_num) fun u hu => hbot u hu ▸ (hcuts _).1] at h
  simp only [hends 1 _ (Or.inl rfl), hends (-1) _ (Or.inr rfl), zero_div,
    intervalIntegral.integral_zero, sub_zero, htop 1 (by norm_num), htop (-1) (by norm_num),
    hbot 1 (by norm_num), hbot (-1) (by norm_num), h1, h2, h3, h4, hlow] at h
  have him := congrArg Complex.im h
  simp [toC, Complex.log_im] at him
  rw [show Complex.I * (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) * Complex.I by push_cast; ring, ← mul_neg,
    Complex.arg_real_mul _ (by norm_num), Complex.arg_real_mul _ (by norm_num), Complex.arg_I,
    Complex.arg_neg_I] at him
  linarith [pi_pos]

/-- Law. Transverse closed curves cross finitely often, so an admissible position has finitely
many crossings and the complex a finite basis. -/
theorem finite_of_isTransverse {γ γ' : ℝ → ℝ × ℝ} (h : IsImmersedCurve γ)
    (h' : IsImmersedCurve γ') (ht : IsTransverse γ γ') :
    (intersectionParameters γ γ').Finite := by
  exact (finite_crossings_of_transverse h h' ht).subset fun _ ⟨hs, ht, hp⟩ =>
    ⟨Ico_subset_Icc_self hs, Ico_subset_Icc_self ht, hp⟩

/-! ### All positions -/

open PuncturedTorus in
/-- Two pulled tight positions of the image of one curve are positions of each other. -/
theorem isImage_id_of_isImage {K : ℝ × ℝ → ℝ × ℝ} {c₀ c d : DecoratedCurve}
    (hc : c₀.IsImage K c) (hd : c₀.IsImage K d) : c.IsImage id d := by
  obtain ⟨-, -, e, he⟩ := hc
  obtain ⟨ht, -, e', he'⟩ := hd
  have hinv : ∀ v, (∀ u, e (c₀.monodromy.val.mulVec u) = (c.monodromy⁻¹).val.mulVec (e u)) →
      ∃ u, v = e (c₀.monodromy.val.mulVec u) ∧ c.monodromy.val.mulVec v = e u := fun v he => by
    obtain ⟨u, hu⟩ := e.surjective (c.monodromy.val.mulVec v)
    exact ⟨u, by simp [he, hu], hu.symm⟩
  refine ⟨ht, isTorusLift_id, e.symm.trans e', ?_⟩
  rcases he with ⟨h, he⟩ | ⟨h, he⟩ <;> rcases he' with ⟨h', he'⟩ | ⟨h', he'⟩ <;>
    have hh := isFreelyHomotopic_trans (isFreelyHomotopic_symm h) h'
  · refine Or.inl ⟨hh, fun v => ?_⟩
    obtain ⟨u, rfl⟩ := e.surjective v
    simp [← he, he']
  · refine Or.inr ⟨hh, fun v => ?_⟩
    obtain ⟨u, rfl⟩ := e.surjective v
    simp [← he, he']
  · refine Or.inr ⟨by simpa using isFreelyHomotopic_reverse hh, fun v => ?_⟩
    obtain ⟨u, rfl, hu⟩ := hinv v he
    simp [hu, he']
  · refine Or.inl ⟨by simpa using isFreelyHomotopic_reverse hh, fun v => ?_⟩
    obtain ⟨u, rfl, hu⟩ := hinv v he
    simp [hu, he']

variable {r r' : ℕ} {C C₀ D : Fin r → DecoratedCurve} {C' C₀' D' : Fin r' → DecoratedCurve}
  {K K' : ℝ × ℝ → ℝ × ℝ}

/-- Law. In every admissible position of pulled tight curves finitely many bigons start at each
crossing, so no sum in the differential is infinite, and the differential squares to zero. -/
theorem floerDifferential_sq (h : IsAdmissiblePair C C') (hC : ∀ c, (C₀ c).IsImage K (C c))
    (hC' : ∀ d, (C₀' d).IsImage K' (C' d)) :
    (∀ c d (x : ℝ × ℝ), {y : ℝ × ℝ | IsBigon (C c).curve (C' d).curve x.1 y.1 x.2 y.2}.Finite) ∧
      floerDifferential C C' h ∘ₗ floerDifferential C C' h = 0 :=
  ⟨fun c d x => FurtherTheory.CurveFloer.finite_isBigon (hC c).1 (hC' d).1 (h c d).1 x,
    FurtherTheory.CurveFloer.floerDifferential_comp_self (fun c => (hC c).1) (fun d => (hC' d).1) h⟩

/-- Law. The Floer homology belongs to the two collections and the maps of the torus: it is the same
for all admissible positions of their images. -/
theorem nonempty_floerHomology_iso (h : IsAdmissiblePair C C') (h' : IsAdmissiblePair D D')
    (hC : ∀ c, (C₀ c).IsImage K (C c)) (hC' : ∀ d, (C₀' d).IsImage K' (C' d))
    (hD : ∀ c, (C₀ c).IsImage K (D c)) (hD' : ∀ d, (C₀' d).IsImage K' (D' d)) :
    Nonempty (floerHomology C C' h hC hC' ≅ floerHomology D D' h' hD hD') := by
  obtain ⟨e⟩ := FurtherTheory.CurveFloer.nonempty_floerHomology_equiv_of_isImage
    (fun c => isImage_self (hC c).1) (fun d => isImage_self (hC' d).1)
    (fun c => isImage_id_of_isImage (hC c) (hD c))
    (fun d => isImage_id_of_isImage (hC' d) (hD' d)) h h'
  exact ⟨e.toModuleIso⟩

/-- Law. Two collections of curves that are no proper powers have one Floer homology up to
isomorphism: they have admissible positions, and it does not matter which. -/
theorem exists_floerHomology (hC₀ : ∀ c, ¬ (C₀ c).IsProperPower)
    (hC₀' : ∀ d, ¬ (C₀' d).IsProperPower) :
    ∃ V : ModuleCat (ZMod 2),
      (∃ (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve) (h : IsAdmissiblePair C C')
        (hC : ∀ c, (C₀ c).IsImage id (C c)) (hC' : ∀ d, (C₀' d).IsImage id (C' d)),
        floerHomology C C' h hC hC' = V) ∧
      ∀ (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve) (h : IsAdmissiblePair C C')
        (hC : ∀ c, (C₀ c).IsImage id (C c)) (hC' : ∀ d, (C₀' d).IsImage id (C' d)),
        Nonempty (floerHomology C C' h hC hC' ≅ V) := by
  obtain ⟨D, D', hD, hD', h, -⟩ := CurvePosition.exists_positions C₀ C₀' isTorusLift_id
    (fun d => (C₀' d).isImmersed.1) hC₀ fun d _ hW =>
      CurvePosition.isPrimitive_of_not_isProperPower (hC₀' d) hW
  exact ⟨_, ⟨D, D', h, hD, hD', rfl⟩, fun C C' h' hC hC' =>
    nonempty_floerHomology_iso h' h hC hC' hD hD'⟩

/-- The geometric intersection number: the least number of crossings of two immersed curves in the
given homotopy classes that cross transversely. -/
def geometricIntersection (γ γ' : ℝ → ℝ × ℝ) : ℕ :=
  sInf {n | ∃ δ δ' : ℝ → ℝ × ℝ, IsImmersedCurve δ ∧ IsImmersedCurve δ' ∧ IsFreelyHomotopic γ δ ∧
    IsFreelyHomotopic γ' δ' ∧ IsTransverse δ δ' ∧ (intersectionParameters δ δ').ncard = n}

open Classical Kronecker in
/-- The number `k₁ k₂ #(γ₁ ∩ γ₂) + 2 n (k₁ k₂ - rk (A₁ ⊗ A₂ + I))` of the source for two curves that
are not periodic: `n` is one for homotopic curves and zero otherwise, and a reversed curve has the
inverse automorphism. -/
def sourceDimension (c c' : DecoratedCurve) : ℕ :=
  c.rank * c'.rank * geometricIntersection c.curve c'.curve +
    if IsFreelyHomotopic c.curve c'.curve then
      2 * (c.rank * c'.rank - (c.monodromy.val ⊗ₖ c'.monodromy.val + 1).rank)
    else if IsFreelyHomotopic c.curve fun t => c'.curve (-t) then
      2 * (c.rank * c'.rank - (c.monodromy.val ⊗ₖ (c'.monodromy⁻¹).val + 1).rank)
    else 0

/-- Law. The Floer homology of curves that are no proper powers has the dimension by which the
source defines it, summed over the pairs of components, in every admissible position. -/
theorem finrank_floerHomology_eq_sourceDimension (h : IsAdmissiblePair C C')
    (hC : ∀ c, (C₀ c).IsImage K (C c)) (hC' : ∀ d, (C₀' d).IsImage K' (C' d))
    (hp : ∀ c, ¬ (C c).IsProperPower) (hp' : ∀ d, ¬ (C' d).IsProperPower) :
    Module.finrank (ZMod 2) (floerHomology C C' h hC hC') =
      ∑ c, ∑ d, sourceDimension (C c) (C' d) := by
  refine (FurtherNotions.CurveFloer.finrank_bigonHomology_eq_sum C C' h).trans
    (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_)
  obtain ⟨N, hN, h₁, h₂, h₃⟩ := FurtherNotions.CurveFloer.exists_finrank_bigonHomology (hC c).1
    (hC' d).1 (hp c) (hp' d) fun _ _ => h c d
  have e : geometricIntersection (C c).curve (C' d).curve = N := hN.csInf_eq
  rw [sourceDimension, e]
  split_ifs with k k'
  · exact h₁ k
  · exact h₂ k'
  · exact h₃ k k'

end

end BorderedFloer.IntersectionFloerTest
