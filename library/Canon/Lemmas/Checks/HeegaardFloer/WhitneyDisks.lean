/-
Whitney disks exist exactly between homotopic paths in the two subsets.
-/
import Canon.Lemmas.HeegaardFloer.WhitneyPath

/-!
# Whitney disks and pairs of homotopic paths

Ozsváth and Szabó compare two points `x`, `y` of `T_α ∩ T_β` by a path from `x` to `y` in `T_α`
and one in `T_β`: the class `ε(x, y)` of their difference has to vanish for a Whitney disk from
`x` to `y` to exist.  For plain homotopy classes this is an equivalence: a Whitney disk is the
same as a homotopy with fixed ends between two such paths.

## Main results

* `Checks.WhitneyDisks.exists_isWhitneyDisk_iff`: a Whitney disk from `x` to `y` exists exactly
  when the two points are joined by a path in the first subset and a path in the second one that
  are homotopic with fixed ends.
* `Checks.WhitneyDisks.isWhitneyDisk_comp_halfTurn_iff`: the disks of Manolescu, Ozsváth and Sarkar,
  which start at `i` and end at `-i`, are the same ones turned by half a turn.
-/

open Metric Set

open scoped unitInterval

noncomputable section

namespace Checks.WhitneyDisks

open HeegaardFloer HeegaardFloer.WhitneyPath

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}

/-- There is a Whitney disk from `x` to `y` exactly when `x` and `y` are joined by a path in the
first subset and by a path in the second subset that are homotopic with fixed ends. -/
theorem exists_isWhitneyDisk_iff :
    (∃ u, IsWhitneyDisk Tα Tβ x y u) ↔
      ∃ a b : Path x y, (∀ t, a t ∈ Tα) ∧ (∀ t, b t ∈ Tβ) ∧ a.Homotopic b := by
  constructor
  · rintro ⟨u, hu⟩
    have h0 : ∀ s : I, u (strip (0, s)) = x := fun s => hu.1 _ (coe_strip_zero s)
    have h1 : ∀ s : I, u (strip (1, s)) = y := fun s => hu.2.1 _ (coe_strip_one s)
    refine ⟨⟨⟨fun t => u (strip (t, 1)), by fun_prop⟩, h0 1, h1 1⟩,
      ⟨⟨fun t => u (strip (t, 0)), by fun_prop⟩, h0 0, h1 0⟩,
      fun t => hu.2.2.1 _ (norm_strip_right t) (re_strip_right t),
      fun t => hu.2.2.2 _ (norm_strip_left t) (re_strip_left t),
      ⟨{ toFun := fun p => u (strip (p.2, unitInterval.symm p.1))
         continuous_toFun := by fun_prop
         map_zero_left := fun t => by simp
         map_one_left := fun t => by simp
         prop' := ?_ }⟩⟩
    rintro s t (rfl | ht)
    · simp [h0]
    · obtain rfl : t = 1 := ht
      simp [h1]
  · rintro ⟨a, b, ha, hb, ⟨F⟩⟩
    have hx : x ∈ Tα ∩ Tβ := ⟨a.source ▸ ha 0, b.source ▸ hb 0⟩
    have hy : y ∈ Tα ∩ Tβ := ⟨a.target ▸ ha 1, b.target ▸ hb 1⟩
    let f : C(I, C(I, X)) := (⟨fun p : I × I => F (unitInterval.symm p.2, p.1), by fun_prop⟩ :
      C(I × I, X)).curry
    let γ : Path (constArc x hx) (constArc y hy) :=
      { toFun := fun t => ⟨f t, by
          simpa [f] using hb t, by simpa [f] using ha t⟩
        continuous_toFun := Continuous.subtype_mk f.continuous _
        source' := Subtype.ext (ContinuousMap.ext fun s => by simp [f, constArc])
        target' := Subtype.ext (ContinuousMap.ext fun s => by simp [f, constArc]) }
    exact ⟨_, isWhitneyDisk_toDiskMap γ⟩

/-- Half a turn of the closed disk. -/
def halfTurn : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨-z, by simpa using mem_closedBall_zero_iff.1 z.2⟩, by fun_prop⟩

/-- Half a turn maps `z` to `-z`. -/
theorem coe_halfTurn (z : closedBall (0 : ℂ) 1) : (halfTurn z : ℂ) = -z := rfl

/-- Two half turns are the identity. -/
theorem halfTurn_halfTurn (z : closedBall (0 : ℂ) 1) : halfTurn (halfTurn z) = z :=
  Subtype.ext (neg_neg (z : ℂ))

/-- Turned by half a turn, the Whitney disks from `x` to `y` are the maps of the disk that send `i`
to `x` and `-i` to `y`, the boundary points with negative real part into the first subset and
those with positive real part into the second one. -/
theorem isWhitneyDisk_comp_halfTurn_iff {u : C(closedBall (0 : ℂ) 1, X)} (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) :
    IsWhitneyDisk Tα Tβ x y (u.comp halfTurn) ↔
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.I → u z = x) ∧
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -Complex.I → u z = y) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re < 0 → u z ∈ Tα) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 < (z : ℂ).re → u z ∈ Tβ := by
  have hturn : ∀ z, (u.comp halfTurn) (halfTurn z) = u z := fun z =>
    congrArg u (halfTurn_halfTurn z)
  -- a boundary point with real part zero is one of the two corners
  have hcorner : (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.I → u z = x) →
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -Complex.I → u z = y) →
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re = 0 → u z ∈ Tα ∩ Tβ := by
    intro h1 h2 z hz hre
    have him : (z : ℂ).im = 1 ∨ (z : ℂ).im = -1 :=
      (abs_eq zero_le_one).1 ((Complex.abs_im_eq_norm.2 hre).trans hz)
    rcases him with h | h
    · exact h1 z (Complex.ext (by simpa using hre) (by simpa using h)) ▸ hx
    · exact h2 z (Complex.ext (by simpa using hre) (by simpa using h)) ▸ hy
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
    · exact (hturn z).symm.trans (h1 _ (by rw [coe_halfTurn, hz]))
    · exact (hturn z).symm.trans (h2 _ (by rw [coe_halfTurn, hz, neg_neg]))
    · exact hturn z ▸ h3 _ (by rwa [coe_halfTurn, norm_neg]) (by
        rw [coe_halfTurn, Complex.neg_re]; linarith)
    · exact hturn z ▸ h4 _ (by rwa [coe_halfTurn, norm_neg]) (by
        rw [coe_halfTurn, Complex.neg_re]; linarith)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun z hz => h1 _ (by rw [coe_halfTurn, hz, neg_neg]),
      fun z hz => h2 _ (by rw [coe_halfTurn, hz]), fun z hz hre => ?_, fun z hz hre => ?_⟩
    · rcases hre.lt_or_eq with h | h
      · exact h3 _ (by rwa [coe_halfTurn, norm_neg]) (by
          rw [coe_halfTurn, Complex.neg_re]; linarith)
      · exact (hcorner h1 h2 _ (by rwa [coe_halfTurn, norm_neg]) (by
          rw [coe_halfTurn, Complex.neg_re]; linarith)).1
    · rcases hre.lt_or_eq with h | h
      · exact h4 _ (by rwa [coe_halfTurn, norm_neg]) (by
          rw [coe_halfTurn, Complex.neg_re]; linarith)
      · exact (hcorner h1 h2 _ (by rwa [coe_halfTurn, norm_neg]) (by
          rw [coe_halfTurn, Complex.neg_re]; linarith)).2

end Checks.WhitneyDisks
