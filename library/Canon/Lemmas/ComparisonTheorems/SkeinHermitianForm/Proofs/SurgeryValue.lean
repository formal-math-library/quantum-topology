/-
The SO(3) invariants of a 3-manifold with a framed link for the two signs of the global dimension.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.SurgeryValue
import Canon.Lemmas.Checks.Proofs.SurgeryInvariant.Pair
import Canon.Lemmas.FurtherTheorems.IntegralForm.SignatureParity

/-!
# The `SO(3)` invariant for the two global dimensions

At an odd index `p ≥ 3` and a primitive `2p`-th root of unity `A` the global dimension `D` is one of
the two numbers `η⁻¹` and `-η⁻¹`.  The number of components and the signature of a surgery
presentation of `M` differ by the first Betti number `b₁ M`, modulo 2.  So the invariant for `D` is
`(D η) ^ (1 + b₁ M)` times the invariant for `η⁻¹`, and it is an invariant as well.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.IsGlobalDimension.isSurgeryValue_iff`: the invariant for `D` and
  that for `η⁻¹`.
* `ComparisonTheorems.SkeinHermitianForm.IsGlobalDimension.exists_isSurgeryValue_iff`: a closed connected
  3-manifold with a framed link in it has exactly one value, and the values are linear in the link.
-/

open scoped Manifold ContDiff
open WRT

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

variable {p : ℕ} {A : ℂˣ} {D : ℂ}

/-- The positive number `√p / |A² - A⁻²|` is a global dimension. -/
theorem isGlobalDimension_sqrt_div_norm (hp : Odd p) (h3 : 3 ≤ p)
    (hA : IsPrimitiveRoot A (2 * p)) :
    IsGlobalDimension p A (√p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ : ℝ) := by
  have hconj : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj]
    exact (IsPrimitiveRoot.coe_units_iff.2 hA).norm'_eq_one (by omega)
  have hn : ((‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ : ℝ) : ℂ) ^ 2 =
      -((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 := by
    rw [← Complex.mul_conj', map_sub, map_pow, map_pow, ← hconj, Complex.conj_conj]
    ring
  refine ⟨hp, h3, hA, ?_⟩
  rw [Complex.ofReal_div, div_pow, hn, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
    Complex.ofReal_natCast, neg_div, div_neg]

/-- The constant `η` is not zero. -/
theorem IsGlobalDimension.eta_ne_zero (hD : IsGlobalDimension p A D) : eta p A ≠ 0 := fun h => by
  rcases (isGlobalDimension_iff.1 hD).2 with h' | h' <;> exact hD.ne_zero (by simpa [h] using h')

/-- A global dimension is `η⁻¹` or `-η⁻¹`. -/
theorem IsGlobalDimension.mul_eta (hD : IsGlobalDimension p A D) :
    D * eta p A = 1 ∨ D * eta p A = -1 := by
  have h := hD.eta_ne_zero
  rcases (isGlobalDimension_iff.1 hD).2 with rfl | rfl
  exacts [.inl (inv_mul_cancel₀ h), .inr (by rw [neg_mul, inv_mul_cancel₀ h])]

/-- The square of a global dimension is `η⁻²`. -/
theorem IsGlobalDimension.mul_eta_sq (hD : IsGlobalDimension p A D) : (D * eta p A) ^ 2 = 1 := by
  rcases hD.mul_eta with h | h <;> simp [h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M] {oM : Manifold.Orientation I M}
  {K : Skein.FramedLink I M} {z : ℂ}

open Classical in
/-- The number of surgery components of a presentation of `M` and the signature of their linking
matrix add up to a number of the parity of the first Betti number of `M`. -/
theorem neg_one_zpow_card_add_signature {P : Diagram.PD} {o : P.Orientation} {f : P.Component → ℤ}
    {c : P.Component → Bool} (h : IsPairDiagram P o f c M oM K) (x : M) :
    (-1 : ℂ) ^ (1 + (Fintype.card {a // c a = true} : ℤ) +
        (((framedLinkingMatrix P o f).submatrix (Subtype.val : {a // c a = true} → _)
          Subtype.val).map (Int.cast : ℤ → ℝ)).signature) =
      (-1) ^ (1 + Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ)) := by
  obtain ⟨k, L, ε, hL, hmat⟩ := FurtherTheorems.IntegralForm.exists_isSurgery_of_isPairDiagram h
  obtain ⟨m, hm⟩ := FurtherTheorems.IntegralForm.even_signature_add_of_isSurgery hL x
  have hsig : (((framedLinkingMatrix P o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature =
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature := by
    simp only [Matrix.signature]
    rw [Matrix.posInertia_map_intCast_eq_of_equiv ε ((framedLinkingMatrix P o f).submatrix
        Subtype.val Subtype.val) _ hmat, Matrix.negInertia_map_intCast_eq_of_equiv ε
        ((framedLinkingMatrix P o f).submatrix Subtype.val Subtype.val) _ hmat]
  rw [hsig, Fintype.card_congr ε, Fintype.card_fin, ← zpow_natCast, ← mul_inv_eq_one₀
    (zpow_ne_zero _ (by norm_num)), ← zpow_neg, ← zpow_add₀ (by norm_num)]
  exact Even.neg_one_zpow ⟨m - Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ), by
    push_cast; omega⟩

/-- **The invariants for the two global dimensions.** The invariant of `M` with a link for the
global dimension `D` is `(D η) ^ (1 + b₁ M)` times the invariant for `η⁻¹`. -/
theorem IsGlobalDimension.isSurgeryValue_iff (hD : IsGlobalDimension p A D) (x : M) :
    IsSurgeryValue p A D M oM K z ↔ ∃ y, IsPairValue p A M oM K y ∧
      z = (D * eta p A) ^ (1 + Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ)) * y := by
  classical
  have h0 := hD.eta_ne_zero
  obtain ⟨⟨hp, h3, hA⟩, rfl | rfl⟩ := isGlobalDimension_iff.1 hD
  · simp [isSurgeryValue_inv_eta_iff hp h3 hA, h0]
  · have key {P : Diagram.PD} {o : P.Orientation} {f : P.Component → ℤ} {c : P.Component → Bool}
        (h : IsPairDiagram P o f c M oM K) : surgeryNumber p A (-(eta p A)⁻¹) P o f c =
          (-(eta p A)⁻¹ * eta p A) ^
            (1 + Module.finrank ℝ (Additive (FundamentalGroup M x) →+ ℝ)) *
              pairDiagramValue p A P o f c := by
      rw [surgeryNumber_neg, surgeryNumber_inv_eta, neg_mul, inv_mul_cancel₀ h0,
        ← neg_one_zpow_card_add_signature h x]
    constructor
    · rintro ⟨-, P, o, f, c, h, rfl⟩
      exact ⟨_, ⟨P, o, f, c, h, rfl⟩, key h⟩
    · rintro ⟨_, ⟨P, o, f, c, h, rfl⟩, rfl⟩
      exact ⟨hD, P, o, f, c, h, (key h).symm⟩

/-- **The invariant of pairs** for either global dimension. A closed connected oriented 3-manifold
with a framed link in it has exactly one value, and the values are those of a linear functional on
the Kauffman bracket skein module of the manifold at `A`. -/
theorem IsGlobalDimension.exists_isSurgeryValue_iff {N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier] (hD : IsGlobalDimension p A D) :
    ∃ Φ : Skein.SkeinModule N.orientation ℂ A →ₗ[ℂ] ℂ,
      ∀ (K : Skein.FramedLink (𝓡 3) N.carrier) (z : ℂ),
        IsSurgeryValue p A D N.carrier N.orientation K z ↔
          z = Φ (Skein.SkeinModule.mk N.orientation ℂ A K) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty N.carrier)
  obtain ⟨Φ, hΦ⟩ := Checks.SurgeryInvariant.exists_isPairValue_iff (M := N) hD.2.1
    (IsPrimitiveRoot.coe_units_iff.2 hD.2.2.1)
  refine ⟨(D * eta p A) ^ (1 + Module.finrank ℝ (Additive (FundamentalGroup N.carrier x) →+ ℝ)) • Φ,
    fun K z => ?_⟩
  simp [hD.isSurgeryValue_iff x, hΦ]

/-- A closed connected oriented 3-manifold with a framed link in it has exactly one invariant. -/
theorem IsGlobalDimension.existsUnique_isSurgeryValue {N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier] (hD : IsGlobalDimension p A D)
    (K : Skein.FramedLink (𝓡 3) N.carrier) :
    ∃! z, IsSurgeryValue p A D N.carrier N.orientation K z := by
  obtain ⟨Φ, hΦ⟩ := hD.exists_isSurgeryValue_iff (N := N)
  exact ⟨_, (hΦ K _).2 rfl, fun z hz => (hΦ K z).1 hz⟩

end ComparisonTheorems.SkeinHermitianForm

end
