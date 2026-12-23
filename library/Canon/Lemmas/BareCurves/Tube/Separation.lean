/-
Functions of links with power series as values that tell the closed idempotents apart.
-/
import Canon.Lemmas.BareCurves.LinkValue
import Canon.Lemmas.BareCurves.Tube.Count
import Canon.Lemmas.BareCurves.Value.UnknotValue
import Canon.Lemmas.FurtherProofs.SkeinCount.LinkingValues
import Mathlib.LinearAlgebra.Lagrange

/-!
# Functions of links that tell the closed idempotents apart

## Main results

* `BareCurves.exists_linearMap_idempotentClosure`: functionals with parallel strands, dual to the
  closed idempotents.
* `BareCurves.exists_separating`: finitely many functions of framed links in the thickened annulus
  determine the coefficients of the closure of a braid.
-/

open LowDimensionalTopology.OoguriVafa Homfly SkeinCount
open scoped LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

section Field

variable {K : Type} [Field K] {s v : Kˣ} {k : ℕ}

/-- The values of the closed idempotents do not vanish for a large framing variable. -/
theorem eval₂_hookContent_ne_zero (hs : ∀ m : ℤ, m ≠ 0 → s ^ m ≠ 1) {μ : YoungDiagram}
    (hμ : μ.card ≤ k) : LaurentPolynomial.eval₂ (RingHom.id K) (s ^ k) (hookContent s μ) ≠ 0 := by
  rw [eval₂_hookContent]
  refine Finset.prod_ne_zero_iff.2 fun c hc => div_ne_zero ?_ (TorusKnot.bracket_ne_zero hs ?_)
  · have h1 := YoungDiagram.fst_lt_card_of_mem ((YoungDiagram.mem_cells _).1 hc)
    have h2 := TorusKnot.bracket_ne_zero hs (by omega : (k : ℤ) + (c.2 - c.1) ≠ 0)
    rw [TorusKnot.bracket, zpow_neg] at h2 ⊢
    rwa [zpow_one, ← zpow_natCast, ← zpow_add]
  · have h1 := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hc)
    have h2 := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hc)
    unfold YoungDiagram.hookLength
    omega

/-- The powers of the variable `s` are not `1`. -/
theorem zpow_ne_one_of_transcendental (hs : Transcendental ℤ (s : K)) {m : ℤ} (hm : m ≠ 0) :
    s ^ m ≠ 1 := fun h => by
  obtain ⟨j, hj, hj'⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, h⟩)
  refine hs.pow hj ?_
  rw [← Units.val_pow_eq_pow_val, hj', Units.val_one]
  exact isAlgebraic_one

/-- The framing variable is not a sign. -/
theorem sq_ne_one_of_transcendental (hs : Transcendental ℤ (s : K)) (hv : v⁻¹ = s ^ (k + 1)) :
    (v : K) ^ 2 ≠ 1 := fun h =>
  zpow_ne_one_of_transcendental hs (m := 2 * (k + 1)) (by omega) (by
    have h1 : v ^ 2 = 1 := Units.ext (by simpa using h)
    have h2 : (v⁻¹) ^ 2 = 1 := by rw [inv_pow, h1, inv_one]
    rw [hv, ← pow_mul] at h2
    exact_mod_cast (mul_comm (k + 1) 2) ▸ h2)

/-- The factor of a parallel circle determines the diagram. -/
theorem circleEigen_injective (hs : Transcendental ℤ (s : K)) :
    Function.Injective (circleEigen 1 v s) := fun μ ν h => by
  refine HeckeAlgebraB.ContentRep.shapeSum_injective (injective_eval₂_sq hs) ?_
  simpa [circleEigen, sub_inv_ne_zero hs] using h

/-- **Combinations of functionals that tell the closed idempotents apart.**  One more parallel
circle multiplies the coefficients. -/
theorem exists_coeff_idempotentClosure [Algebra ℚ K] (hs : Transcendental ℤ (s : K))
    (hv : v⁻¹ = s ^ (k + 1)) {n : ℕ} (hn : n ≤ k)
    {g : ℕ → ClosedSkein Annulus.region 1 v ((s : K) - ((s⁻¹ : Kˣ) : K)) →ₗ[K] K}
    (hg0 : ∀ j, g j (ClosedSkein.mk 1 v _ (ClosedLink.empty Annulus.region)) = circleValue v s ^ j)
    (hg : ∀ (m j : ℕ) (β : Braid.BraidGroup (m + 1)), g j (Annulus.braidClosure 1 v _ β) =
      skeinTrace 1 v s (m + j + 1) (SkeinAlgebra.ofBraid _ _
        (SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β *
          linkingBraid m j))) :
    ∃ (m : ℕ) (A : YoungDiagram → ℕ → K),
      ∀ W : YoungDiagram → ClosedSkein Annulus.region 1 v ((s : K) - ((s⁻¹ : Kˣ) : K)),
        (∀ μ, Annulus.IsIdempotentClosure 1 v s μ (W μ)) → ∀ (c : YoungDiagram → K) μ, μ.card = n →
          ∀ i, ∑ j ∈ Finset.range m, A μ j *
            g (j + i) (∑ᶠ ν ∈ {ν : YoungDiagram | ν.card = n}, c ν • W ν) =
              circleEigen 1 v s μ ^ i * c μ := by
  classical
  have hv2 := sq_ne_one_of_transcendental hs hv
  have h1 {μ W} (hW : Annulus.IsIdempotentClosure 1 v s μ W) (j : ℕ) :=
    linkingFunctional_idempotentClosure hs hv2 hg0 hg hW j
  let P := YoungDiagram.ofCard n
  have hP (μ : YoungDiagram) : μ ∈ P ↔ μ.card = n := YoungDiagram.mem_ofCard
  have := algebraRat.charZero K
  have hω : Set.InjOn (circleEigen 1 v s) (P : Set YoungDiagram) := (circleEigen_injective hs).injOn
  refine ⟨P.card, fun μ j => (LaurentPolynomial.eval₂ (RingHom.id K) v⁻¹ (hookContent s μ))⁻¹ *
    (Lagrange.basis P (circleEigen 1 v s) μ).coeff j, fun W hW c μ hμ i => ?_⟩
  have h2 (j : ℕ) : g j (∑ᶠ ν ∈ {ν : YoungDiagram | ν.card = n}, c ν • W ν) = ∑ ν ∈ P, c ν *
      (LaurentPolynomial.eval₂ (RingHom.id K) v⁻¹ (hookContent s ν) * circleEigen 1 v s ν ^ j) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (YoungDiagram.finite_setOf_card n), map_sum]
    exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, h1 (hW ν), smul_eq_mul]
  have h3 (ν : YoungDiagram) := (Polynomial.eval_eq_sum_range' (n := P.card)
    (p := Lagrange.basis P (circleEigen 1 v s) μ) (by
      rw [Lagrange.natDegree_basis hω ((hP μ).2 hμ)]
      have := Finset.card_pos.2 ⟨μ, (hP μ).2 hμ⟩
      omega) (circleEigen 1 v s ν)).symm
  have h4 (ν : YoungDiagram) (x y : K) : ∑ j ∈ Finset.range P.card,
      x * (Lagrange.basis P (circleEigen 1 v s) μ).coeff j *
        (c ν * (y * circleEigen 1 v s ν ^ (j + i))) = x * y * (circleEigen 1 v s ν ^ i * c ν) *
          (Lagrange.basis P (circleEigen 1 v s) μ).eval (circleEigen 1 v s ν) := by
    rw [← h3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [h4]
  rw [Finset.sum_eq_single_of_mem μ ((hP μ).2 hμ) fun ν hν h => by
    rw [Lagrange.eval_basis_of_ne h.symm hν, mul_zero], Lagrange.eval_basis_self hω ((hP μ).2 hμ),
    inv_mul_cancel₀ (hv ▸ eval₂_hookContent_ne_zero
      (fun m hm => zpow_ne_one_of_transcendental hs hm) (by omega)), one_mul, mul_one]

/-- **Functionals that tell the closed idempotents apart.** -/
theorem exists_linearMap_idempotentClosure [Algebra ℚ K] (hs : Transcendental ℤ (s : K))
    {S : Subring K} (hv : v⁻¹ = s ^ (k + 1)) (hsS : (s : K) ∈ S) (hsS' : ((s⁻¹ : Kˣ) : K) ∈ S) :
    ∃ (g : ℕ → ClosedSkein Annulus.region 1 v ((s : K) - ((s⁻¹ : Kˣ) : K)) →ₗ[K] K) (m : ℕ)
      (A : YoungDiagram → ℕ → K), (∀ j L, g j (ClosedSkein.mk 1 v _ L) ∈ S) ∧
      ∀ W : YoungDiagram → ClosedSkein Annulus.region 1 v ((s : K) - ((s⁻¹ : Kˣ) : K)),
        (∀ μ, Annulus.IsIdempotentClosure 1 v s μ (W μ)) → ∀ (c : YoungDiagram → K) μ, μ.card = k →
          ∑ j ∈ Finset.range m, A μ j *
            g j (∑ᶠ ν ∈ {ν : YoungDiagram | ν.card = k}, c ν • W ν) = c μ := by
  have hpow {u : Kˣ} (hu : (u : K) ∈ S) (n : ℕ) : ((u ^ n : Kˣ) : K) ∈ S := by
    rw [Units.val_pow_eq_pow_val]
    exact pow_mem hu n
  have hvS : (v : K) ∈ S := by
    rw [← inv_inv v, hv, ← inv_pow]
    exact hpow hsS' _
  -- the value of the circle
  obtain ⟨δ, hδ⟩ := sub_dvd_pow_sub_pow (⟨s, hsS⟩ : S) ⟨((s⁻¹ : Kˣ) : K), hsS'⟩ (k + 1)
  obtain ⟨g, hgS, hg0, hg⟩ := exists_linkingFunctional_mem (x := 1) (v := v) (s := s) (S := S)
    (z := (s : K) - ((s⁻¹ : Kˣ) : K)) (by simp) (by simp) hvS (hv ▸ hpow hsS _)
    (sub_mem hsS hsS') δ.2 (isUnit_iff_ne_zero.2 (by simpa using sub_inv_ne_zero hs)) (by
      refine (congrArg Subtype.val hδ).symm.trans ?_
      rw [hv, ← inv_inv v, hv]
      simp) (by simp) (sq_ne_one_of_transcendental hs hv)
  obtain ⟨m, A, hA⟩ := exists_coeff_idempotentClosure hs hv le_rfl hg0 hg
  exact ⟨g, m, A, hgS, fun W hW c μ hμ => by simpa using hA W hW c μ hμ 0⟩

end Field

/-- The series `s` is transcendental. -/
theorem transcendental_halfPowerSeries {K : Type*} [Field K] {ψ : ℚ⟦X⟧ →+* K}
    (hψ : Function.Injective ψ) : Transcendental ℤ (ψ (halfPowerSeries ℚ)) := by
  intro h
  have h1 : ψ (halfPowerSeries ℚ) - (ψ (halfPowerSeries ℚ))⁻¹ = ψ PowerSeries.X := by
    rw [← halfPowerSeries_sub_inv ℚ, map_sub, map_units_inv]
  obtain ⟨p, hp, h2⟩ := h1 ▸ h.sub h.inv
  refine hp (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    (Polynomial.coe_injective _ (hψ ?_)))
  rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_map, Polynomial.hom_eval₂,
    Polynomial.map_zero, Polynomial.coe_zero, map_zero, ← h2, Polynomial.aeval_def]
  exact congrArg (fun f => p.eval₂ f _) (RingHom.ext_int _ _)

/-- Linear maps carry functions of links with the relations of the skein to such functions. -/
theorem IsSkeinValue.linearMap_comp {F : Set ℂ} {ι R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {part : EuclideanSpace ℝ (Fin 3) → ι} {a : ι → Rˣ}
    {z : R} {Φ : ClosedLink F → V} (h : IsSkeinValue part a z Φ) (f : V →ₗ[R] W) :
    IsSkeinValue part a z fun L => f (Φ L) where
  isotopic D D' hD := congrArg f (h.isotopic D D' hD)
  crossing φ Tp Tm Tz h0 h1 h2 h3 h4 h5 := by
    rw [← map_sub, h.crossing φ Tp Tm Tz h0 h1 h2 h3 h4 h5, map_smul]
  curl φ T T' h0 h1 h2 h3 := by
    rw [h.curl φ T T' h0 h1 h2 h3, Units.smul_def, Units.smul_def, map_smul]
  circle φ T T' h0 h1 h2 h3 := by
    rw [← map_smul, h.circle φ T T' h0 h1 h2 h3, map_smul]

/-- A separating family over a field that contains the power series. -/
theorem exists_separating_map {K : Type} [Field K] {ψ : ℚ⟦X⟧ →+* K} (hψ : Function.Injective ψ)
    (k : ℕ) : ∃ (m : ℕ) (a : Kˣ) (g : Fin m → ClosedLink Annulus.region → K)
      (A : YoungDiagram → Fin m → K), (∃ b : ℚ⟦X⟧ˣ, ψ b = a) ∧
      (∀ j, IsSkeinValue (fun _ => ()) (fun _ => a) (ψ PowerSeries.X) (g j)) ∧
      (∀ j D, ∃ b : ℚ⟦X⟧, ψ b = g j D) ∧
      ∀ χ, IsBraidCharacter k χ → ∀ μ : YoungDiagram, μ.card = k → ∀ (β : Braid.BraidGroup k) D,
        Quot.mk _ D = Annulus.closureClass β → ∑ j, A μ j * g j D = ψ (χ β μ) := by
  let _ := (ψ.comp PowerSeries.C).toAlgebra
  let s := Units.map (ψ : ℚ⟦X⟧ →* K) (halfPowerSeries ℚ)
  obtain ⟨g, m, A, hg, hA⟩ := exists_linearMap_idempotentClosure (s := s) (v := (s ^ (k + 1))⁻¹)
    (S := ψ.range) (k := k) (transcendental_halfPowerSeries hψ) (inv_inv _) ⟨_, rfl⟩ ⟨_, rfl⟩
  have hz : (s : K) - ((s⁻¹ : Kˣ) : K) = ψ PowerSeries.X := by
    rw [← halfPowerSeries_sub_inv ℚ, map_sub]
    rfl
  refine ⟨m, s ^ (k + 1), fun j D => g j (ClosedSkein.mk 1 _ _ D), fun μ j => A μ j,
    ⟨halfPowerSeries ℚ ^ (k + 1), ?_⟩, fun j => ?_, fun j D => hg j D, fun χ hχ μ hμ β D hD => ?_⟩
  · rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow]
    rfl
  · have h := (isSkeinValue_mk Annulus.region (s ^ (k + 1))⁻¹
      ((s : K) - ((s⁻¹ : Kˣ) : K))).linearMap_comp (g j)
    rw [inv_inv] at h
    rwa [← hz]
  · choose W hW using Annulus.exists_isIdempotentClosure 1 (s ^ (k + 1))⁻¹ s
      (admissible_and_injective_eval₂ (transcendental_halfPowerSeries hψ)).1
    have h : Annulus.braidClosure 1 (s ^ (k + 1))⁻¹ ((s : K) - ((s⁻¹ : Kˣ) : K)) β =
        ClosedSkein.mk 1 (s ^ (k + 1))⁻¹ _ D := by
      rw [Annulus.braidClosure, ← hD]
      rfl
    rw [← hA W hW (fun μ => ψ (χ β μ)) μ hμ, Finset.sum_range, ← hχ K ψ _ s rfl W hW β, h]

/-- **A separating family** of functions of links with power series as values. -/
theorem exists_separating (k : ℕ) : ∃ (m : ℕ) (a : ℚ⸨X⸩ˣ)
    (g : Fin m → ClosedLink Annulus.region → ℚ⸨X⸩) (A : YoungDiagram → Fin m → ℚ⸨X⸩),
      (∃ b : ℚ⟦X⟧ˣ, (b : ℚ⸨X⸩) = a) ∧
      (∀ j, IsSkeinValue (fun _ => ()) (fun _ => a) (HahnSeries.single 1 1) (g j)) ∧
      (∀ j D, ∃ b : ℚ⟦X⟧, (b : ℚ⸨X⸩) = g j D) ∧
      ∀ χ, IsBraidCharacter k χ → ∀ μ : YoungDiagram, μ.card = k → ∀ (β : Braid.BraidGroup k) D,
        Quot.mk _ D = Annulus.closureClass β → ∑ j, A μ j * g j D = (χ β μ : ℚ⟦X⟧) := by
  rw [← HahnSeries.ofPowerSeries_X]
  exact exists_separating_map HahnSeries.ofPowerSeries_injective k

end BareCurves
