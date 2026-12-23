/-
Tests for the integrals over the faces in the bulk.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.FaceIntegral.Angle
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.FaceIntegral

/-!
# Tests for the integrals over faces in the bulk

* two points joined by an edge: the edge has integral one, and the rest of the form is left;
* three points of the interval: the angle of their relative positions gives `2π`.
-/

namespace FieldTheoryResults.BVBFV.FaceIntegralSanity

open _root_.BVBFV BulkFaceExample Finset Supplements Manifold.IntervalForms QuantisationTheory.BVBFV
open _root_.BVBFV.IntervalModel
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

variable {n k m : ℕ} {P : PolarisedManifold n}

/-- The integral over a face in terms of the numbers of points. -/
theorem faceIntegral_eq {s : Finset (Fin k)} {j r : ℕ} (hj : s.card = j + 2) (hr : sᶜ.card = r)
    (θ : (Fin k → P.M) → (Fin m → P.N) → HomForm (ConfigurationVector n k m)) :
    faceIntegral θ s = -(-1) ^ ((n + 1) * (j + 1 + {p ∈ sᶜ ×ˢ s | p.1 < p.2}.card)) *
      configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
        (fibreValue (finSumEquivOfFinset hj hr) θ x y w : ℂ) := by
  subst hr
  obtain rfl : j = s.card - 2 := by omega
  have h : 2 ≤ s.card := by omega
  rw [faceIntegral, dif_pos h, show s.card - 2 + 1 = s.card - 1 by omega]

/-- **Two points joined by an edge**: a form `η` that is normalised on small spheres has integral
one over the directions from the first to the second point, up to a sign.  What remains of the
product of `η` and `ψ` is the integral of `ψ` over the configurations without the second point. -/
theorem faceIntegral_edgeProduct {η : P.PairForm n} (hη : IsSmoothOnTwoPoints P η)
    (hη1 : ∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → IsNormalisedAt η x) {a : Fin k} {b : Fin (k + 1)}
    (hab : b.succAbove a < b) (ψ : (Fin k → P.M) → (Fin m → P.N) →
      ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→L[ℝ] ℝ) :
    faceIntegral (edgeProduct η (b.succAbove a) b ψ) {b.succAbove a, b} =
      -(-1) ^ ((n + 1) * (b + 1)) * configurationIntegral P.orientation P.boundaryOrientation
        fun x y w => (ψ x y w : ℂ) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by have := a.2; omega⟩
  have hs : ({b.succAbove a, b} : Finset (Fin (r + 2))).card = 0 + 2 := card_pair hab.ne
  have hr : ({b.succAbove a, b} : Finset (Fin (r + 2)))ᶜ.card = r := by
    rw [card_compl, hs, Fintype.card_fin]; omega
  have h := configurationIntegral_edgeProduct hη hη1 hab hs hr ψ
  simp only [faceIntegral_eq hs hr, fibreValue, zero_add, pow_one] at h ⊢
  rw [h, ← mul_assoc]
  refine congrArg (· * _) ?_
  rw [show 1 + _ = (a : ℕ) + b from (add_comm _ _).trans (card_inversions_pair hab), neg_mul,
    ← pow_add]
  refine congrArg Neg.neg (neg_one_pow_congr ?_)
  have h4 : (n + 1) * (a + b) + (n + 1) * (a + 1) = (n + 1) * (b + 1) + 2 * (a * (n + 1)) := by
    ring
  rw [h4]
  simp [Nat.even_add]

/-- **Three points of the interval**, with either orientation: over the face where all three come
together `dφ ∧ dx₀`, for the angle `φ` of the vector `(x₁ - x₀, x₂ - x₀)`, has the integral `-2π`
times that of `dt`. -/
theorem faceIntegral_angleForm {o : Manifold.Orientation (𝓡∂ (0 + 1)) (interval ∅).M}
    {o' : Manifold.Orientation (𝓡 0) (interval ∅).N} (h : o'.IsBoundary (interval ∅).incl o) :
    faceIntegral (P := orientedInterval h) (m := 0) (fun x _ => angleForm x) univ =
      (-2 * Real.pi * Manifold.integral (𝓡∂ (0 + 1)) o dt : ℝ) := by
  have hs : (univ : Finset (Fin 3)).card = 1 + 2 := rfl
  have hr : (univ : Finset (Fin 3))ᶜ.card = 0 := rfl
  have he : ∀ i, finSumEquivOfFinset hs hr (Sum.inl (![0, 1, 2] i)) = i := fun i => by
    rw [finSumEquivOfFinset_inl, ← orderEmbOfFin_unique hs (fun i => mem_univ i) strictMono_id]
    fin_cases i <;> rfl
  have h1 := (configurationIntegral_congr (oM := (orientedInterval h).orientation)
    (oN := (orientedInterval h).boundaryOrientation) (k := 0 + 1) (m := 0)
    (F := fun x y w => (fibreValue (finSumEquivOfFinset hs hr) (fun x _ => angleForm x) x y w : ℂ))
    (F' := fun x y w => (2 * Real.pi : ℝ) * ((dt (x 0) fun i => (w i).1 0 : ℝ) : ℂ))
    fun x y _ _ hx w => by
      have h2 := fibreIntegral_faceLimit_angleForm (h := h) (b := 1) (c := 2) (ε := 1) he
        (fun u => rfl) (fun u v => (one_mul _).symm) (hx 0) y w
      refine (congrArg Complex.ofReal ((congrArg₂ (· * ·) ((pow_two _).trans
        (chartSign_mul_self (orientedInterval h) (x 0))) h2).trans ?_)).trans
          (Complex.ofReal_mul _ _)
      rw [one_mul, mul_one]).2
  refine (faceIntegral_eq hs hr _).trans ((congrArg (_ * ·) h1).trans ?_)
  rw [configurationIntegral_const_mul, configurationIntegral_dt,
    show {p ∈ (univ : Finset (Fin 3))ᶜ ×ˢ (univ : Finset (Fin 3)) | p.1 < p.2}.card = 0 from rfl]
  push_cast
  ring

end

end FieldTheoryResults.BVBFV.FaceIntegralSanity
