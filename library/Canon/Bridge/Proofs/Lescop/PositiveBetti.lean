/-
Lescop's invariant with positive first Betti number from the Alexander polynomial.
-/
import Canon.Bridge.Proofs.Lescop.ClosedLine
import Canon.Bridge.Proofs.Lescop.DiagonalFamily
import Canon.Bridge.Proofs.Lescop.KernelPresentation
import Canon.Bridge.Proofs.Lescop.SurgeryGroupOrder
import Canon.Bridge.Proofs.Lescop.WellDefined
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.Casson.GammaUnits
import Canon.Lemmas.Inertia.DetSign
import Canon.Lemmas.Lescop.CycleRowsLine
import Canon.Lemmas.Lescop.ExpSeriesLine
import Canon.Lemmas.Lescop.LeadingCofactor
import Canon.Lemmas.Manifold3.FreeFirstHomology

/-!
# Lescop's invariant with positive first Betti number

On a presentation whose linking matrix kills the vector of ones the Alexander polynomial of the
manifold gives the numerator of the link on the diagonal, and that gives the surgery sum.  So with
one for the first Betti number the invariant is `|Δ(1)| (Γ(Δ) / 2 - 1 / 12)`, with two or more it
is `Δ(1)` up to sign, and with three or more it is not negative.

## Main results

* `Lescop.eq_gamma_of_finrank_eq_one`, `Lescop.abs_eq_abs_augmentation`,
  `Lescop.nonneg_of_three_le_finrank`.
-/

noncomputable section

open AddMonoidAlgebra
open scoped Manifold Matrix
open Metric Finset

namespace Lescop

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A Laurent polynomial as a sum along the line, with its exponents as multiples of one. -/
theorem laurentLine_eq_mapDomain (p : AddMonoidAlgebra ℤ ℤ) :
    laurentLine p = mapDomain (fun t : ℤ => (t : ℚ) • fun _ : Fin 1 => (1 : ℚ)) p := by
  rw [laurentLine, mapDomainRingHom_apply]
  exact congrArg (fun g => mapDomain g p) (funext fun t => funext fun _ => by simp [constExponent])

variable {k : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 (k + 2)}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (k + 2)}
  {v : Fin (k + 2) → ℝ → EuclideanSpace ℝ (Fin 3)}
  {hv : ∀ c, Canon.IsFraming (L₀.toPeriodOne.curve c) (v c)} {N : ℕ}
  {w : List (Fin (N + 1 - 1) × Bool)} {g : Fin (N + 1) → Fin (k + 2)}
  {Δ : AddMonoidAlgebra ℤ ℤ} {x : ℚ}

/-- The value of the formula when the order of the closed manifold along the line times
`(t - 1) ^ (k + 2)` is the minor: one for the first Betti number. -/
theorem ofFormulaValue_eq_gamma (hE : L.toLink.linkingMatrix L.framing *ᵥ 1 = 0)
    (hrank : k + 1 ≤ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).rank)
    (hiso : L.toLink.IsotopicB L₀.toSphere)
    (hlab : Canon.BraidGroup.IsLabelledClosure (Canon.BraidGroup.ofWord w)
      ⟨L₀.toPeriodOne, v, hv⟩ g)
    (hΔ : Associated ((single 1 1 - 1) ^ (k + 2) * Δ)
      ((single 1 1 - 1) * (Alexander.multiMatrix (Braid.artinRelator w)
        (FreeGroup.lift fun _ => Multiplicative.ofAdd (-1 : ℤ))).adjugate
          (Fin.last N) (Fin.last N)))
    (hx : IsFormulaValue L x) :
    IsLescopInvariant.ofFormulaValue L x = |Δ.coeff.sum fun _ c => (c : ℚ)| *
      (Casson.IsWalkerInvariant.gamma Δ / 2 - 1 / 12) := by
  obtain ⟨fc, hfc⟩ := L₀.toPeriodOne.exists_isAlexanderConwayFunction (Nat.succ_ne_zero (k + 1))
  obtain ⟨-, p, -, -, rfl⟩ := hfc.1
  obtain ⟨S, σ, hp⟩ := hfc.exists_line_eq_pow_bracket_mul hlab (by simp) hΔ
  obtain ⟨e, l, a, F, he, hrow, hlast, hneg, hrk, hline, rfl⟩ :=
    exists_diagonal_family hE hiso hfc hx
  have hD : e.det ≠ 0 := det_ne_zero_of_card_le_rank_consMatrix he hrow hlast
    (by rw [Fintype.card_fin, ← hrk]; exact hrank)
  have h : mapDomain (lineExponent fun _ => (1 : ℚ)) (F.poly univ) * bracket (fun _ => 1) =
      single (constExponent S) (σ : ℤ) *
        mapDomain (fun t : ℤ => (t : ℚ) • fun _ => (1 : ℚ)) Δ * bracket (fun _ => 1) ^ (k + 1) := by
    rw [hline, hp, map_zsmul, map_mul, map_mul, map_pow, lineHom_lineBracket, lineHom_castHom,
      laurentLine_eq_mapDomain, show lineHom (single S 1) = single (constExponent S) 1 from by
        rw [lineHom, mapDomainRingHom_apply, mapDomain_single],
      smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, smul_single,
      smul_eq_mul, mul_one, pow_succ]
    ring
  obtain ⟨hsum, hlead⟩ := F.formulaSum_eq_gamma he hrow hlast hD h
  have hσ : |((σ : ℤ) : ℚ)| = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have habs : |(e.det : ℚ)| = |Δ.coeff.sum fun _ c => (c : ℚ)| := by
    have := congrArg abs hlead
    simpa [abs_mul, hσ] using this
  have hsign : (e.det : ℚ) =
      (-1) ^ (e.map (Int.cast : ℤ → ℝ)).negInertia * |(e.det : ℚ)| := by
    conv_lhs => rw [Matrix.det_eq_neg_one_pow_negInertia_mul_natAbs he]
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  rw [IsLescopInvariant.ofFormulaValue, hneg, hsum, ← habs, ← mul_assoc]
  congr 1
  conv_lhs => rw [hsign]
  rw [← mul_assoc, ← mul_pow]
  simp

/-- The value of the formula when the order of the closed manifold along the line times
`(t - 1) ^ (k + 4)` is the minor: two or more for the first Betti number. -/
theorem abs_ofFormulaValue_eq_abs_augmentation (hE : L.toLink.linkingMatrix L.framing *ᵥ 1 = 0)
    (hiso : L.toLink.IsotopicB L₀.toSphere)
    (hlab : Canon.BraidGroup.IsLabelledClosure (Canon.BraidGroup.ofWord w)
      ⟨L₀.toPeriodOne, v, hv⟩ g)
    (hΔ : Associated ((single 1 1 - 1) ^ (k + 2 + 2) * Δ)
      ((single 1 1 - 1) * (Alexander.multiMatrix (Braid.artinRelator w)
        (FreeGroup.lift fun _ => Multiplicative.ofAdd (-1 : ℤ))).adjugate
          (Fin.last N) (Fin.last N)))
    (hx : IsFormulaValue L x) :
    |IsLescopInvariant.ofFormulaValue L x| = |Δ.coeff.sum fun _ c => (c : ℚ)| := by
  obtain ⟨fc, hfc⟩ := L₀.toPeriodOne.exists_isAlexanderConwayFunction (Nat.succ_ne_zero (k + 1))
  obtain ⟨-, p, -, -, rfl⟩ := hfc.1
  obtain ⟨S, σ, hp⟩ := hfc.exists_line_eq_pow_bracket_mul hlab (by simp) hΔ
  obtain ⟨e, l, a, F, he, hrow, hlast, -, -, hline, rfl⟩ :=
    exists_diagonal_family hE hiso hfc hx
  have h : mapDomain (lineExponent fun _ => (1 : ℚ)) (F.poly univ) * bracket (fun _ => 1) =
      single (constExponent S) (σ : ℤ) *
        mapDomain (fun t : ℤ => (t : ℚ) • fun _ => (1 : ℚ)) Δ * bracket (fun _ => 1) ^ (k + 3) := by
    rw [hline, hp, map_zsmul, map_mul, map_mul, map_pow, lineHom_lineBracket, lineHom_castHom,
      laurentLine_eq_mapDomain, show lineHom (single S 1) = single (constExponent S) 1 from by
        rw [lineHom, mapDomainRingHom_apply, mapDomain_single],
      smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, smul_single,
      smul_eq_mul, mul_one, show k + 3 = k + 2 + 1 from rfl, pow_succ]
    ring
  have hσ : |((σ : ℤ) : ℚ)| = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rw [IsLescopInvariant.ofFormulaValue, F.formulaSum_eq_mul_augmentation he hrow hlast h]
  simp [abs_mul, hσ]

/-- The value of the formula when the moments of the minor vanish up to `k + 2` and the next has
the sign of `(-1) ^ (N + k + 1 + b₋)`: not negative. -/
theorem ofFormulaValue_nonneg (hE : L.toLink.linkingMatrix L.framing *ᵥ 1 = 0)
    (hiso : L.toLink.IsotopicB L₀.toSphere)
    (hlab : Canon.BraidGroup.IsLabelledClosure (Canon.BraidGroup.ofWord w)
      ⟨L₀.toPeriodOne, v, hv⟩ g)
    (hlow : ∀ j < k + 3, MvPolynomial.eval 1 (component j (mapDomain
      (fun t : ℤ => (t : ℚ) • fun _ : Fin 1 => (1 : ℚ))
        ((Alexander.multiMatrix (Braid.artinRelator w)
          (FreeGroup.lift fun _ => Multiplicative.ofAdd (-1 : ℤ))).adjugate
            (Fin.last N) (Fin.last N)))) = 0)
    (hnonneg : 0 ≤ (-1 : ℚ) ^ (N + (k + 1) +
        ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) *
      MvPolynomial.eval 1 (component (k + 3) (mapDomain
        (fun t : ℤ => (t : ℚ) • fun _ : Fin 1 => (1 : ℚ))
          ((Alexander.multiMatrix (Braid.artinRelator w)
            (FreeGroup.lift fun _ => Multiplicative.ofAdd (-1 : ℤ))).adjugate
              (Fin.last N) (Fin.last N)))))
    (hx : IsFormulaValue L x) :
    0 ≤ IsLescopInvariant.ofFormulaValue L x := by
  obtain ⟨fc, hfc⟩ := L₀.toPeriodOne.exists_isAlexanderConwayFunction (Nat.succ_ne_zero (k + 1))
  obtain ⟨-, p, -, -, rfl⟩ := hfc.1
  obtain ⟨s, hp⟩ := hfc.exists_mapDomain_mul_eq_adjugate hlab fun _ => 1
  simp only [Int.cast_one, mul_one, if_neg (show L₀.toPeriodOne.numComponents ≠ 1 by simp)] at hp
  obtain ⟨e, l, a, F, he, hrow, hlast, -, -, hline, rfl⟩ :=
    exists_diagonal_family hE hiso hfc hx
  set A := mapDomain (fun t : ℤ => (t : ℚ) • fun _ : Fin 1 => (1 : ℚ))
    ((Alexander.multiMatrix (Braid.artinRelator w)
      (FreeGroup.lift fun _ => Multiplicative.ofAdd (-1 : ℤ))).adjugate (Fin.last N) (Fin.last N))
  have h : mapDomain (lineExponent fun _ => (1 : ℚ)) (F.poly univ) * bracket (fun _ => 1) =
      single (constExponent s) ((-1 : ℤ) ^ N) * A := by
    have h1 := congrArg lineHom hp
    rw [map_mul, map_zsmul, map_mul, lineHom_lineBracket, lineHom_castHom,
      laurentLine_eq_mapDomain, show lineHom (single s 1) = single (constExponent s) 1 from by
        rw [lineHom, mapDomainRingHom_apply, mapDomain_single],
      ← smul_mul_assoc, smul_single, smul_eq_mul, mul_one] at h1
    rw [hline]
    exact h1
  have hcomp : ∀ j ≤ k + 3, MvPolynomial.eval 1 (component j
      (single (constExponent s) ((-1 : ℤ) ^ N) * A)) =
        (-1 : ℚ) ^ N * MvPolynomial.eval 1 (component j A) := fun j hj => by
    rw [component_mul, map_sum, Finset.sum_eq_single 0 (fun i hi hi0 => by
      rw [map_mul, hlow (j - i) (by have := Finset.mem_range.1 hi; omega), mul_zero])
        (by simp)]
    rw [Nat.sub_zero, map_mul, component_single]
    simp
  obtain ⟨-, hsum⟩ := F.det_eq_zero_and_formulaSum_eq he hrow hlast fun j hj => by
    rw [h, hcomp j hj.le, hlow j hj, mul_zero]
  rw [IsLescopInvariant.ofFormulaValue, hsum, h, hcomp _ le_rfl]
  rw [pow_add, pow_add] at hnonneg
  linarith

/-! ### The manifold -/

variable {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] (x₀ : M.carrier)
  {D : AddMonoidAlgebra ℤ (Manifold3.FreeFirstHomology M.carrier x₀)}
  (hD : Manifold3.IsAlexanderPolynomial x₀ D) {z : ℚ} (hz : IsLescopInvariant M z)

include hz in
/-- The invariant is read on any presentation. -/
theorem eq_ofFormulaValue {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 n}
    (hL : Kirby.IsSurgery L M.carrier M.orientation) :
    ∃ x, IsFormulaValue L x ∧ z = IsLescopInvariant.ofFormulaValue L x := by
  obtain ⟨x, hx⟩ := (wellDefined.1 n L).exists
  exact ⟨x, hx, ((wellDefined.2.2 M ‹_›).1).unique hz ⟨n, L, x, hL, hx, rfl⟩⟩

include hD hz in
/-- **One for the first Betti number.**  The invariant is `|Δ(1)| (Γ(Δ) / 2 - 1 / 12)`. -/
theorem eq_gamma_of_finrank_eq_one
    (hb : Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀) = 1)
    (ψ₀ : Manifold3.FreeFirstHomology M.carrier x₀ ≃+ ℤ) :
    z = |D.coeff.sum fun _ c => (c : ℚ)| *
      (Casson.IsWalkerInvariant.gamma (mapDomain ψ₀ D) / 2 - 1 / 12) := by
  obtain ⟨k, L, hL, hE⟩ :=
    exists_isSurgery_linkingMatrix_mulVec_one_eq_zero M x₀ (le_of_eq hb.symm)
  obtain ⟨N, w, L₀, v, hv, g, f, π, ψ, hiso, hlab, hw, -, hπ, hker, hψ, hrk⟩ :=
    exists_surgeryGroup hL x₀ hE
  have hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i' := fun i i' h => by
    rw [← hw.label_slot i, hw.label_eq_of_sameCycle h, hw.label_slot i']
  have hall : ∀ p, ∃ i, (Braid.strandPerm w).SameCycle (f i) p :=
    fun p => ⟨g p, hw.sameCycle_slot p⟩
  obtain ⟨x, hx, rfl⟩ := eq_ofFormulaValue hz hL
  have hbij : Function.Bijective ψ := by
    have h1 : ∀ a, ψ a = ψ₀ a * ψ (ψ₀.symm 1) := fun a => by
      conv_lhs => rw [← ψ₀.symm_apply_apply a, ← mul_one (ψ₀ a), ← smul_eq_mul, map_zsmul,
        map_zsmul, smul_eq_mul]
    have h0 := hψ 0
    rw [h1] at h0
    refine ⟨fun a b hab => ψ₀.injective ?_, fun c => ⟨-(c • (Manifold3.deckClass M.carrier x₀
      (π (FreeGroup.of 0))).toAdd), by rw [map_neg, map_zsmul, hψ 0]; simp⟩⟩
    rw [h1, h1 b] at hab
    refine mul_right_cancel₀ (fun h => ?_) hab
    rw [h, mul_zero] at h0
    exact absurd h0 (by decide)
  let α := AddEquiv.ofBijective ψ hbij
  let φ := (AddMonoidHom.toMultiplicative α.toAddMonoidHom).comp
    (Manifold3.deckClass M.carrier x₀)
  have hφ : Function.Surjective φ := fun c => by
    obtain ⟨y, hy⟩ := Manifold3.deckClass_surjective (x₀ := x₀)
      (Multiplicative.ofAdd (α.symm c.toAdd))
    exact ⟨y, by simp [φ, hy]⟩
  have hΔ := (Alexander.isOrder_multiModule_congr (ψ := Manifold3.deckClass M.carrier x₀)
    (hψ := Manifold3.deckClass_surjective) (ψ' := φ) (hψ' := hφ) (MulEquiv.refl _) α
    (fun y => rfl) D).2 hD
  have h := associated_order_mul_eq_adjugate_of_forall_eq (k := k + 1) hf hall hπ hker hφ
    (e := -1) (by decide) (fun i => congrArg Multiplicative.ofAdd (hψ (f i))) hΔ
  rw [show φ.comp π = FreeGroup.lift fun _ => Multiplicative.ofAdd (-1 : ℤ) from
    FreeGroup.ext_hom _ _ fun p => by
      rw [FreeGroup.lift_apply_of]
      exact congrArg Multiplicative.ofAdd (hψ p)] at h
  rw [ofFormulaValue_eq_gamma hE (by omega) hiso hlab h hx]
  change |(mapDomain α D).coeff.sum fun _ c => (c : ℚ)| *
    (Casson.IsWalkerInvariant.gamma (mapDomain α D) / 2 - 1 / 12) = _
  rw [AddMonoidAlgebra.coeff_sum_cast_mapDomain,
    Casson.IsWalkerInvariant.gamma_mapDomain_eq_of_addEquiv α ψ₀]

include hD hz in
/-- **Two or more for the first Betti number.**  The invariant is `± Δ(1)`. -/
theorem abs_eq_abs_augmentation
    (hb : 2 ≤ Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀)) :
    |z| = |D.coeff.sum fun _ c => (c : ℚ)| := by
  obtain ⟨k, L, hL, hE⟩ :=
    exists_isSurgery_linkingMatrix_mulVec_one_eq_zero M x₀ (le_of_lt hb)
  obtain ⟨N, w, L₀, v, hv, g, f, π, ψ, hiso, hlab, hw, -, hπ, hker, hψ, hrk⟩ :=
    exists_surgeryGroup hL x₀ hE
  have hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i' := fun i i' h => by
    rw [← hw.label_slot i, hw.label_eq_of_sameCycle h, hw.label_slot i']
  have hall : ∀ p, ∃ i, (Braid.strandPerm w).SameCycle (f i) p :=
    fun p => ⟨g p, hw.sameCycle_slot p⟩
  obtain ⟨x, hx, rfl⟩ := eq_ofFormulaValue hz hL
  have : Group.FG (FundamentalGroup M.carrier x₀) := Group.fg_of_surjective hπ
  obtain ⟨_, _⟩ := Manifold3.free_finite_freeFirstHomology (X := M.carrier) (x₀ := x₀)
  have h := associated_line_order_mul_eq_adjugate hb hf hall hπ hker
    Manifold3.deckClass_surjective ψ (e := -1) (by decide) hψ hD
  rw [abs_ofFormulaValue_eq_abs_augmentation hE hiso hlab h hx, mapDomainRingHom_apply,
    AddMonoidAlgebra.coeff_sum_cast_mapDomain]

include hz in
/-- **Three or more for the first Betti number.**  The invariant is not negative. -/
theorem nonneg_of_three_le_finrank
    (hb : 3 ≤ Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀)) : 0 ≤ z := by
  obtain ⟨k, L, hL, hE⟩ :=
    exists_isSurgery_linkingMatrix_mulVec_one_eq_zero M x₀ (by omega)
  obtain ⟨N, w, L₀, v, hv, g, f, π, ψ, hiso, hlab, hw, hlast, hπ, hker, hψ, hrk⟩ :=
    exists_surgeryGroup hL x₀ hE
  obtain ⟨x, hx, rfl⟩ := eq_ofFormulaValue hz hL
  have hE1 : (L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ) *ᵥ 1 = 0 := by
    funext i
    have := congrArg (Int.cast : ℤ → ℝ) (congrFun hE i)
    simpa [Matrix.mulVec, dotProduct] using this
  obtain ⟨h1, h2⟩ := hw.coeff_adjugate_sign
    ((Knot.Link.linkingMatrix_isSymm _ _).map _) hE1 hlast (by simp; omega)
  simp only [Fintype.card_fin, coeff_expSeries_adjugate_colourChar_one] at h1 h2
  refine ofFormulaValue_nonneg hE hiso hlab (fun j hj => ?_) ?_ hx
  · have := h1 j hj
    exact_mod_cast this
  · have h3 : (k + 2 - 1) = k + 1 := rfl
    rw [h3, show k + 2 + 1 = k + 3 from rfl] at h2
    exact_mod_cast h2

end Lescop

end
