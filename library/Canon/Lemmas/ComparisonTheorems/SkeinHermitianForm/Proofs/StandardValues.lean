/-
The SO(3) invariant of the results of surgery on the trivial links with framing zero.
-/
import Canon.Bordism.SphereTimesCircle
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.SurgeryValue
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.WRT.OddLevelStabilizer
import Canon.Lemmas.WRT.SurgeryTransport

/-!
# The `SO(3)` invariant of connected sums of copies of `S² × S¹`

Surgery on the trivial link with `k` components and framing `0` gives a connected sum of `k` copies
of `S² × S¹`.  Its invariant without a link in it is `D ^ (k - 1)`, for either global dimension `D`.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.isSurgeryValue_of_isSurgery_unlink`: this value.
* `ComparisonTheorems.SkeinHermitianForm.isSurgeryValue_sphereTimesCircle`: the value `1` of `S² × S¹`.
-/

open scoped Manifold ContDiff
open Metric WRT

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

variable {p : ℕ} {A : ℂˣ} {D : ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {oM : Manifold.Orientation I M}

open Finset Polynomial in
/-- The unknot with framing `0` coloured by the Kirby colour has the value `D²`. -/
theorem IsGlobalDimension.colouredStabilizer_zero (hD : IsGlobalDimension p A D) :
    colouredStabilizer A (levelColours p) 0 = D ^ 2 := by
  obtain ⟨⟨m, rfl⟩, h3, hA, hD⟩ := hD
  rw [← IsPrimitiveRoot.coe_units_iff] at hA
  obtain ⟨x, hx⟩ : ∃ x, x = -(A : ℂ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -((A⁻¹ : ℂˣ) : ℂ) ^ 2 := ⟨_, rfl⟩
  have hxy : x * y = 1 := by rw [hx, hy, neg_mul_neg, ← mul_pow, A.mul_inv, one_pow]
  -- the sum over the even colours telescopes
  have key (n : ℕ) : (x ^ 2 - y ^ 2) * ((∑ i ∈ range (2 * n),
      if Even i then (Chebyshev.S ℂ i).eval (x + y) ^ 2 else 0) * (x - y) ^ 2 + 2 * n) =
        x ^ (4 * n) - y ^ (4 * n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : x ^ (2 * n) * y ^ (2 * n) = 1 := by rw [← mul_pow, hxy, one_pow]
      rw [mul_add_one, sum_range_succ, sum_range_succ, if_pos (even_two_mul n),
        if_neg (by simp [parity_simps]), Nat.cast_add_one]
      linear_combination ih + (x ^ 2 - y ^ 2) * ((Chebyshev.S ℂ (2 * n : ℕ)).eval (x + y) *
        (x - y) + x ^ (2 * n + 1) - y ^ (2 * n + 1)) * eval_S_mul_sub hxy (2 * n) +
        ((y ^ (4 * n) - x ^ (4 * n)) * (x * y + 1) -
          2 * (x ^ 2 - y ^ 2) * (x ^ (2 * n) * y ^ (2 * n))) * hxy - 2 * (x ^ 2 - y ^ 2) * h1
  have hx1 : x ^ (4 * m + 2) = 1 := by
    rw [hx, Even.neg_pow ⟨2 * m + 1, by ring⟩, ← pow_mul,
      show 2 * (4 * m + 2) = 2 * (2 * m + 1) * 2 by ring, pow_mul, hA.pow_eq_one, one_pow]
  have hy1 : y ^ (4 * m + 2) = 1 := by simpa [mul_pow, hx1] using congrArg (· ^ (4 * m + 2)) hxy
  have hne : x ^ 2 - y ^ 2 ≠ 0 := fun h => by
    have h8 : (A : ℂ) ^ 8 = 1 := by
      rw [show (A : ℂ) ^ 8 = x ^ 4 by rw [hx]; ring]
      linear_combination x ^ 2 * h + (x * y + 1) * hxy
    have hd := (hA.pow_eq_one_iff_dvd 8).1 h8
    obtain rfl : m = 1 := by have := Nat.le_of_dvd (by norm_num) hd; omega
    norm_num at hd
  have hd : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = y - x := by rw [hx, hy]; ring
  have hl : -((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ) = x + y := by simp [hx, hy, sub_eq_add_neg]
  rw [hD, hd, sub_sq_comm, eq_div_iff (pow_ne_zero 2 fun h => hne (by
      linear_combination (x + y) * h)), colouredStabilizer_eq_sum, levelColours,
    if_neg (by simp [parity_simps]), Nat.add_sub_cancel, sum_filter, hl]
  refine mul_left_cancel₀ hne ?_
  simp only [zpow_zero, Units.val_one, mul_one]
  push_cast
  linear_combination key m + y ^ 2 * hx1 - x ^ 2 * hy1 -
    (x ^ (4 * m) - y ^ (4 * m)) * (x * y + 1) * hxy

/-- A surgery diagram of `M` is a diagram of `M` with the empty link in it: all its components are
surgery components. -/
theorem isPairDiagram_empty [IsManifold I ∞ M] [T2Space M] {P : Diagram.PD} {o : P.Orientation}
    {f : P.Component → ℤ} (h : IsSurgeryDiagram P o f M oM) :
    IsPairDiagram P o f (fun _ => true) M oM ∅ := by
  obtain ⟨n, L, ⟨K, Q, comp, par, e, hQ⟩, -, T, hT, φ, g, hg⟩ := h
  exact ⟨n, 0, L, T, e, g, hT, ⟨e.bijective, K, Q, comp, par, hQ⟩,
    fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨φ, hg⟩, by simp [Skein.bandSet]⟩

/-- **Surgery on a trivial link with framing zero.** The result of surgery on the trivial link with
`k` components and framing `0`, without a link in it, has the invariant `D ^ (k - 1)`. -/
theorem isSurgeryValue_of_isSurgery_unlink [IsManifold I ∞ M] [T2Space M]
    (hD : IsGlobalDimension p A D) {k : ℕ}
    (h : Kirby.IsSurgery ⟨(Knot.unlink k).toSphere, fun _ => 0⟩ M oM) :
    IsSurgeryValue p A D M oM ∅ (D ^ ((k : ℤ) - 1)) := by
  classical
  let P : Diagram.PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    Diagram.PD.overOfOdd (fun c => c.elim0), Diagram.PD.overOfOdd_rot _, k⟩
  obtain ⟨o⟩ := P.nonempty_orientation
  obtain ⟨e, he⟩ := Diagram.PD.isFramedDiagramOfSphere_unlink k (fun _ => 0) o
  refine ⟨hD, P, o, fun _ => 0, fun _ => true, isPairDiagram_empty ⟨k, _, he, h⟩, ?_⟩
  have hl : ∀ a b : P.Component, P.linking o a b = 0 := P.linking_of_numCrossings_eq_zero o rfl
  have hP : Fintype.card P.Component = k := (Fintype.card_congr e).trans (Fintype.card_fin k)
  have hc : Fintype.card {a : P.Component // (fun _ => true) a = true} = k := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl), hP]
  have hs : (((framedLinkingMatrix P o fun _ => 0).submatrix
      (Subtype.val : {a : P.Component // (fun _ => true) a = true} → _) Subtype.val).map
        (Int.cast : ℤ → ℝ)).signature = 0 := by
    rw [show ((framedLinkingMatrix P o fun _ => 0).submatrix
      (Subtype.val : {a : P.Component // (fun _ => true) a = true} → _) Subtype.val).map
        (Int.cast : ℤ → ℝ) = Matrix.diagonal fun _ => 0 from ?_, Matrix.signature_diagonal]
    · simp
    · ext a b
      simp [framedLinkingMatrix, hl]
  have hω : (twistedColor A (levelColours p) 0).eval
      (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) = D ^ 2 := by
    rw [← hD.colouredStabilizer_zero, colouredStabilizer]
    simp
  rw [surgeryNumber, hc, hs, LinkPoly.multiBracketAt_of_numCrossings_eq_zero A P rfl]
  simp only [if_true, hl, sub_zero, hω, Finset.prod_const, Finset.card_univ, hP, neg_zero,
    zpow_zero, mul_one]
  rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hD.ne_zero]
  congr 1
  push_cast
  ring

/-- The manifold `S² × S¹` without a link in it has the invariant `1`. -/
theorem isSurgeryValue_sphereTimesCircle (hD : IsGlobalDimension p A D)
    {N : BordismB.ClosedOrientedManifold 3} (h : N.IsSphereTimesCircle) :
    IsSurgeryValue p A D N.carrier N.orientation ∅ 1 := by
  obtain ⟨ψ, -⟩ := h
  let φ := (Diffeomorph.prodComm (𝓡 1) (𝓡 2) Circle
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).trans ψ.symm
  have hφ := N.orientation.preserves_comap φ (φ.contMDiff.of_le (by simp)) fun q =>
    (φ.isLocalDiffeomorph q).bijective_mfderiv (by simp)
  have h := isSurgeryValue_of_isSurgery_unlink hD
    ((Kirby.isSurgery_unlink_one_toSphere_zero _).of_homeomorph φ.toHomeomorph φ.contMDiff hφ)
  simpa using h

end ComparisonTheorems.SkeinHermitianForm

end
