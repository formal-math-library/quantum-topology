/-
The SO(3) invariant of a 3-manifold with a framed link, with a chosen global dimension: the two
choices, diffeomorphisms and the opposite orientation.
-/
import Canon.Lemmas.FurtherTheorems.IntegralForm.Reversal
import Canon.Lemmas.WRT.PairDiagramExamples
import Canon.Lemmas.WRT.PairTransport
import Canon.WRT.SkeinHermitianForm.SurgeryValue

/-!
# The `SO(3)` invariant with a chosen global dimension

The two global dimensions of the theory are `1 / η` and `-1 / η`.  With the first one the invariant
`ComparisonTheorems.SkeinHermitianForm.IsSurgeryValue` is the invariant `WRT.IsPairValue`; the second one
changes its sign by the parity of `1 + n + σ`, for a surgery presentation of `n` components and
signature `σ`.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.isGlobalDimension_iff`: the two global dimensions.
* `ComparisonTheorems.SkeinHermitianForm.surgeryNumber_inv_eta`,
  `ComparisonTheorems.SkeinHermitianForm.surgeryNumber_neg`: the numbers of a diagram for the two choices.
* `ComparisonTheorems.SkeinHermitianForm.isSurgeryValue_inv_eta_iff`: the first choice.
* `ComparisonTheorems.SkeinHermitianForm.IsSurgeryValue.of_homeomorph`: diffeomorphisms.
* `ComparisonTheorems.SkeinHermitianForm.IsSurgeryValue.neg`: the opposite orientation.
* `ComparisonTheorems.SkeinHermitianForm.isSurgeryValue_sphere`: the 3-sphere has the value `1 / D`.
-/

open scoped Manifold ContDiff
open Metric WRT FurtherTheorems.IntegralForm

namespace ComparisonTheorems.SkeinHermitianForm

variable {p : ℕ} {A : ℂˣ} {D : ℂ}

/-! ### The two global dimensions -/

/-- The square of `1 / η`. -/
theorem inv_eta_sq (p : ℕ) (A : ℂˣ) :
    (eta p A)⁻¹ ^ 2 = -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 := by
  rw [eta, inv_div, div_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast, neg_one_mul]

/-- **The global dimensions** of the theory are `1 / η` and `-1 / η`. -/
theorem isGlobalDimension_iff :
    IsGlobalDimension p A D ↔ (Odd p ∧ 3 ≤ p ∧ IsPrimitiveRoot A (2 * p)) ∧
      (D = (eta p A)⁻¹ ∨ D = -(eta p A)⁻¹) := by
  rw [IsGlobalDimension, ← inv_eta_sq, sq_eq_sq_iff_eq_or_eq_neg]
  simp only [and_assoc]

/-- A global dimension is not zero. -/
theorem IsGlobalDimension.ne_zero (h : IsGlobalDimension p A D) : D ≠ 0 := by
  have hη := inv_ne_zero (eta_ne_zero_and_kappa_ne_zero h.1 h.2.1 A
    (Or.inl (IsPrimitiveRoot.coe_units_iff.2 h.2.2.1))).1
  rcases (isGlobalDimension_iff.1 h).2 with rfl | rfl
  exacts [hη, neg_ne_zero.2 hη]

/-- A global dimension is real. -/
theorem IsGlobalDimension.conj_eq (h : IsGlobalDimension p A D) : starRingEnd ℂ D = D := by
  have hη : starRingEnd ℂ (eta p A) = eta p A :=
    conj_eta (by have := h.2.1; omega) (IsPrimitiveRoot.coe_units_iff.2 h.2.2.1)
  rcases (isGlobalDimension_iff.1 h).2 with rfl | rfl <;> simp [hη]

/-- The number of a diagram for the global dimension `1 / η`. -/
theorem surgeryNumber_inv_eta (p : ℕ) (A : ℂˣ) (P : Diagram.PD) (o : P.Orientation)
    (f : P.Component → ℤ) (c : P.Component → Bool) :
    surgeryNumber p A (eta p A)⁻¹ P o f c = pairDiagramValue p A P o f c := by
  rw [surgeryNumber, pairDiagramValue, inv_inv, ← kappa, inv_zpow', neg_sub, sub_neg_eq_add,
    add_comm _ (1 : ℤ)]
  norm_cast

/-- The number of a diagram for the opposite global dimension. -/
theorem surgeryNumber_neg (p : ℕ) (A : ℂˣ) (D : ℂ) (P : Diagram.PD) (o : P.Orientation)
    (f : P.Component → ℤ) (c : P.Component → Bool) :
    surgeryNumber p A (-D) P o f c =
      (-1) ^ (1 + (Fintype.card {a // c a = true} : ℤ) +
        (((framedLinkingMatrix P o f).submatrix (Subtype.val : {a // c a = true} → _)
          Subtype.val).map (Int.cast : ℤ → ℝ)).signature) * surgeryNumber p A D P o f c := by
  have h (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1) ^ k := by rw [zpow_neg, ← inv_zpow, inv_neg_one]
  have h' (n k : ℤ) (x w : ℂ) : (-D) ^ (-1 - n) * ((-D)⁻¹ * x) ^ (-k) * w =
      (-1) ^ (1 + n + k) * (D ^ (-1 - n) * (D⁻¹ * x) ^ (-k) * w) := by
    rw [neg_eq_neg_one_mul D, mul_zpow, mul_inv, inv_neg_one, mul_assoc (-1), mul_zpow (-1), h,
      show -1 - n = -(1 + n) by ring, h, zpow_add₀ (by norm_num) (1 + n) k]
    ring
  exact h' _ _ _ _

/-! ### The invariant -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {oM : Manifold.Orientation I M} {K : Skein.FramedLink I M} {z : ℂ}

/-- For the global dimension `1 / η` the invariant is `WRT.IsPairValue`. -/
theorem isSurgeryValue_inv_eta_iff (hp : Odd p) (h3 : 3 ≤ p) (hA : IsPrimitiveRoot A (2 * p)) :
    IsSurgeryValue p A (eta p A)⁻¹ M oM K z ↔ IsPairValue p A M oM K z := by
  simp only [IsSurgeryValue, IsPairValue, surgeryNumber_inv_eta,
    isGlobalDimension_iff.2 ⟨⟨hp, h3, hA⟩, Or.inl rfl⟩, true_and]

/-- The values of the invariant are carried along smooth orientation-preserving homeomorphisms. -/
theorem IsSurgeryValue.of_homeomorph {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
    {oM' : Manifold.Orientation I' M'} {K' : Skein.FramedLink I' M'}
    (h : IsSurgeryValue p A D M oM K z) (φ : M ≃ₜ M') (hφ : ContMDiff I I' ∞ φ)
    (hφo : oM.Preserves oM' φ) (hK : (K' : Set M') = φ '' (K : Set M)) :
    IsSurgeryValue p A D M' oM' K' z := by
  obtain ⟨h, P, o, f, c, hP, hz⟩ := h
  exact ⟨h, P, o, f, c, hP.of_homeomorph φ hφ hφo hK, hz⟩

/-- The number of the mirror image of a diagram is the complex conjugate. -/
theorem surgeryNumber_mirror (h : IsGlobalDimension p A D) (P : Diagram.PD) (o : P.Orientation)
    (f : P.Component → ℤ) (c : P.Component → Bool) :
    surgeryNumber p A D P.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ (fun a => -f a) c =
      starRingEnd ℂ (surgeryNumber p A D P o f c) := by
  have hr : IsPrimitiveRoot (A : ℂ) (2 * p) := IsPrimitiveRoot.coe_units_iff.2 h.2.2.1
  have hM : (((framedLinkingMatrix P.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩
        fun a => -f a).submatrix (Subtype.val : {a // c a = true} → P.Component)
          Subtype.val).map (Int.cast : ℤ → ℝ)) =
      -(((framedLinkingMatrix P o f).submatrix (Subtype.val : {a // c a = true} → _)
        Subtype.val).map (Int.cast : ℤ → ℝ)).transpose := by
    rw [framedLinkingMatrix_mirror]
    ext i j
    exact Int.cast_neg _
  have key := pairDiagramValue_mirror P o h.1 h.2.1 hr f c
  rcases (isGlobalDimension_iff.1 h).2 with rfl | rfl
  · rw [surgeryNumber_inv_eta, ← key]
    exact surgeryNumber_inv_eta _ _ _ _ _ _
  · rw [surgeryNumber_neg, surgeryNumber_inv_eta, map_mul, map_zpow₀, map_neg, map_one, ← key]
    refine (surgeryNumber_neg _ _ _ _ _ _ _).trans (congrArg₂ (· * ·) ?_
      (surgeryNumber_inv_eta _ _ _ _ _ _))
    have h' (n n' k k' : ℤ) (hn : n' = n) (hk : k' = -k) :
        (-1 : ℂ) ^ (1 + n' + k') = (-1) ^ (1 + n + k) := by
      rw [hn, hk, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num) (1 + n), zpow_neg, ← inv_zpow,
        inv_neg_one]
    exact h' _ _ _ _ (congrArg _ (@Fintype.card_congr _ _ (_) (_) (Equiv.refl _)))
      ((congrArg (@Matrix.signature _ (_) (_)) hM).trans (signature_neg_transpose _ _ _ _ _))

/-- **The opposite orientation.**  The invariant of a 3-manifold with the opposite orientation is
the complex conjugate. -/
theorem IsSurgeryValue.neg (h : IsSurgeryValue p A D M oM K z) :
    IsSurgeryValue p A D M (-oM) K (starRingEnd ℂ z) := by
  obtain ⟨h, P, o, f, c, hP, rfl⟩ := h
  exact ⟨h, P.mirror, _, _, c, isPairDiagram_mirror hP, (surgeryNumber_mirror h P o f c).symm⟩

/-- The number of a diagram without components is `1 / D`. -/
theorem surgeryNumber_of_isEmpty (p : ℕ) (A : ℂˣ) (D : ℂ) (P : Diagram.PD) [IsEmpty P.Component]
    (o : P.Orientation) (f : P.Component → ℤ) (c : P.Component → Bool) :
    surgeryNumber p A D P o f c = D⁻¹ := by
  have h0 : P.numCrossings = 0 := by
    by_contra h
    exact isEmptyElim (P.componentOf ((⟨0, by omega⟩ : Fin P.numCrossings), 0))
  have hsig (B : Matrix {a // c a = true} {a // c a = true} ℝ) : B.signature = 0 := by
    unfold Matrix.signature Matrix.posInertia Matrix.negInertia
    rw [Matrix.charpoly, Matrix.det_isEmpty]
    simp
  rw [surgeryNumber, hsig, LinkPoly.multiBracketAt_of_numCrossings_eq_zero A P h0]
  simp

/-- **The 3-sphere** with either orientation has the value `1 / D`. -/
theorem isSurgeryValue_sphere (h : IsGlobalDimension p A D)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsSurgeryValue p A D _ o ∅ D⁻¹ := by
  obtain ⟨P, oP, f, hP, hs⟩ := exists_isPairDiagram_sphere_of_isEmpty
  have h1 : IsSurgeryValue p A D _ (Manifold.sphereOrientation 3) ∅ D⁻¹ :=
    ⟨h, P, oP, f, fun _ => true, hs _, (surgeryNumber_of_isEmpty p A D P oP f _).symm⟩
  rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) o with rfl | rfl
  · exact h1
  · simpa [h.conj_eq] using h1.neg

end ComparisonTheorems.SkeinHermitianForm
