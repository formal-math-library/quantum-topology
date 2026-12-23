/-
The signed count of the broken pairs whose juxtaposition covers the surface once.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedSeries
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs

/-!
# The signed degeneration count of a generator

For a system of orientations of two families of circles and a path, a pair of discs of index one
has the product of their signs.  The signed count of a generator `x` adds up the pairs from `x` and
back whose juxtaposition has multiplicity one off the circles; modulo two it is the degeneration
parity.  When the signs of the pairs over the other classes of index two cancel, the square of the
matrix of signed series is diagonal with these counts.

## Main definitions

* `FarFloer.Signs.Degeneration.discSign`, `pairSign`: the signs of discs and of pairs.
* `FarFloer.Signs.Degeneration.signedFull α β o J x`: the signed count.
* `FarFloer.Signs.Degeneration.signedMatrix`: the matrix of signed series.
* `FarFloer.Signs.Degeneration.HasSignedPairs`: cancelling signs off the full classes.

## Main results

* `FarFloer.Signs.Degeneration.signedMatrix_mul_self`: the square is diagonal.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer
open FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FarFloer.Signs.Degeneration

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {α β : Fin d → Circle → S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  (o : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β)))
  (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))

/-- The sign of a disc of index one. -/
def discSign {x y : Gen α β} (t : Disc α β J x y) : ℤ :=
  o.diskSign (x := x) (y := y) J t.1.1 t.2.1

/-- The sign of a pair of discs of index one. -/
def pairSign {x z : Gen α β} {χ : Cls α β x z} (t : PairsOver α β J χ) : ℤ :=
  o.diskSign (x := x) (y := t.1) J t.2.1.1 t.2.2.2.1.1 *
    o.diskSign (x := t.1) (y := z) J t.2.2.1.1 t.2.2.2.2.1

variable (α β)

/-- **The signed degeneration count**: the sum of the signs of the pairs from `x` and back that
cover the surface once. -/
def signedFull (x : Gen α β) : ℤ :=
  ∑ᶠ t : FullPairs α β J x, pairSign o J t.2

/-- The matrix of the signed series of the discs of index one. -/
def signedMatrix (w : Fin l → S) : Matrix (Gen α β) (Gen α β) (MvPowerSeries (Fin l) ℤ) :=
  Matrix.of fun x y =>
    signedSeries (fun t : Disc α β J x y => exponent α β w t.1.1) (discSign o J)

/-- The signs of the pairs cancel over every class of index two other than those that cover the
surface once from a generator to itself. -/
def HasSignedPairs : Prop :=
  ∀ (x z : Gen α β) (χ : Cls α β x z), IsMaslovIndex (range ∘ α) (range ∘ β) χ 2 →
    ¬ (x = z ∧ IsFull α β χ) → ∑ᶠ t : PairsOver α β J χ, pairSign o J t = 0

variable {α β o J}

/-- The composable pairs over a class have the signs of the pairs over it. -/
theorem finsum_glue_eq {x z : Gen α β} (χ : Cls α β x z) :
    ∑ᶠ t : {t : Composable α β J x z // glue t = χ}, discSign o J t.1.2.1 * discSign o J t.1.2.2 =
      ∑ᶠ t : PairsOver α β J χ, pairSign o J t :=
  finsum_eq_of_bijective (pairsOverEquiv χ) (pairsOverEquiv χ).bijective fun _ => rfl

/-- The composable pairs that cover the surface once have the signed count of the generator. -/
theorem finsum_full_eq_signedFull (x : Gen α β) :
    ∑ᶠ t : {t : Composable α β J x x // IsFull α β (glue t)},
        discSign o J t.1.2.1 * discSign o J t.1.2.2 = signedFull α β o J x :=
  finsum_eq_of_bijective (fullPairsEquiv x) (fullPairsEquiv x).bijective fun _ => rfl

variable (hα : CurveFamily.IsCurveFamily α)
  (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β) {w : Fin l → S}

include hα hβ hαβ in
/-- **The square of the matrix of signed series is diagonal** with the signed counts. -/
theorem signedMatrix_mul_self [Fintype (Gen α β)] [DecidableEq (Gen α β)]
    (h : SquareInputs α β w J) (hs : HasSignedPairs α β o J) :
    signedMatrix α β o J w * signedMatrix α β o J w = Matrix.diagonal fun x =>
      MvPowerSeries.monomial (ones l) (signedFull α β o J x) := by
  classical
  have hzero : ∀ {x z : Gen α β} (χ : Cls α β x z), ¬ (x = z ∧ IsFull α β χ) →
      ∑ᶠ t : {t : Composable α β J x z // glue t = χ},
        discSign o J t.1.2.1 * discSign o J t.1.2.2 = 0 := by
    intro x z χ hχ
    by_cases h2 : IsMaslovIndex (range ∘ α) (range ∘ β) χ 2
    · rw [finsum_glue_eq]
      exact hs x z χ h2 hχ
    · have : IsEmpty {t : Composable α β J x z // glue t = χ} := ⟨fun ⟨t, ht⟩ => h2 (ht ▸
        (isMaslovIndex_juxtapose hα hβ hαβ x.2 t.1.2 z.2 t.2.1.1.2 t.2.2.1.2 2).2 rfl)⟩
      exact finsum_of_isEmpty _
  refine Matrix.ext fun x z => ?_
  have hfin := finite_composite (fun y => h.finite x y) fun y => h.finite y z
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [signedMatrix, Matrix.of_apply]
  rw [sum_signedSeries_mul_signedSeries (fun _ => discSign o J) (fun _ => discSign o J)
    (fun y => h.finite x y) fun y => h.finite y z]
  by_cases hxz : x = z
  · subst hxz
    rw [if_pos rfl, signedSeries_eq_monomial_of_fibres glue (exponent α β w) (IsFull α β)
      (exponent_glue h) (fun c hc => exponent_of_isFull h.off hc) hfin
      fun c hc => hzero c fun hh => hc hh.2, finsum_full_eq_signedFull]
  · rw [if_neg hxz]
    exact signedSeries_eq_zero_of_fibres glue (exponent α β w) (exponent_glue h) hfin fun c =>
      hzero c fun hc => hxz hc.1

end FarFloer.Signs.Degeneration
