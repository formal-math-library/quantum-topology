/-
The spaces of the SO(3) theory over rings of coefficients.
-/
import Canon.Lemmas.Checks.WRT.Proofs.ColouredGraphs
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.Idempotents
import Canon.FurtherNotions.GilmerMasbaum.OddColours

/-!
# The spaces of the `SO(3)` theory over rings of coefficients

The universal construction gives the space `V_p` of a surface with coloured points over every ring
`R` of numbers that contains `O_p`.  It is the module over `R` that the vectors of the 3-manifolds
span in the complex space: the Jones–Wenzl idempotents have coefficients in `O_p`, so a combination
over `R` that vanishes in the complex space vanishes over `R`.

## Main results

* `Checks.CoefficientRings.exists_linearEquiv_span`: the space over `R`.
* `Checks.CoefficientRings.exists_linearEquiv_localizedForm`: the space over `O_p[1/p]`.
* `Checks.CoefficientRings.exists_linearEquiv_rationalForm`: the space over the field of fractions.
-/

noncomputable section

open BordismB Function Set GilmerMasbaum FurtherNotions.PointAction TemperleyLiebB WRT
open Checks.ColouredGraphs FurtherTheorems.GraphLikeBasis
open FurtherTheorems.IntegralForm (lifts)
open WRT.PointStateSpace (mk mkLinear mkLinear_single)
open FurtherNotions.GilmerMasbaum (localizedForm localizedRing)

namespace Checks.CoefficientRings

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S} {R : Type} [CommRing R]
  [Algebra R ℂ]

/-- A combination over `R`, read over the complex numbers. -/
def complexify : (PointFilling P →₀ R) →ₗ[R] PointFilling P →₀ ℂ :=
  Finsupp.mapRange.linearMap (Algebra.linearMap R ℂ)

@[simp]
theorem complexify_single (F : PointFilling P) (r : R) :
    complexify (Finsupp.single F r) = Finsupp.single F (algebraMap R ℂ r) :=
  Finsupp.mapRange_single (hf := map_zero _)

/-- The invariant `θ_p` cannot tell a combination over `R` from zero exactly if this holds over the
complex numbers. -/
theorem mem_pointKernel_iff {x : PointFilling P →₀ R} :
    x ∈ pointKernel p A P R ↔ complexify x ∈ pointKernel p A P := by
  have h (z : PointFilling P → ℂ) : Finsupp.linearCombination R z x =
      Finsupp.linearCombination ℂ z (complexify x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single F r => simp [Algebra.smul_def]
  simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker, h]

/-- Relations between two 3-manifolds which `θ_p` cannot tell from zero hold over `R`. -/
theorem smul_mk_eq {d : R} {F G : PointFilling P}
    (h : algebraMap R ℂ d • rawMk p A F = rawMk p A G) : d • mk p A F R = mk p A G R := by
  refine (Submodule.Quotient.eq (pointKernel p A P R ⊔ turnbackSpan P R)
    (x := d • Finsupp.single F 1) (y := Finsupp.single G 1)).2
      (Submodule.mem_sup_left (mem_pointKernel_iff.2 ?_))
  refine (Submodule.Quotient.mk_eq_zero (pointKernel p A P)).1
    (show toRaw p A P (complexify _) = 0 from ?_)
  rw [map_sub, Finsupp.smul_single, complexify_single, complexify_single, map_sub, toRaw_single,
    toRaw_single, map_one, one_smul, smul_eq_mul, mul_one, h, sub_self]

/-- The vector of a turnback over `R` is zero. -/
theorem mk_eq_zero_of_hasTurnback {F : PointFilling P} (h : F.HasTurnback) : mk p A F R = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_sup_right (Finsupp.single_mem_supported R 1 h))

variable (hp : p.Prime) (hodd : Odd p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
include hp hodd hA

/-- The Jones–Wenzl idempotents have coefficients in `O_p`. -/
theorem repr_jonesWenzl_mem {c : ℕ} (hc : c + 2 ≤ p) (D : Diagram c c) :
    (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) c).repr (jonesWenzl ℂ _ c) D ∈
      integralRing p A := by
  obtain ⟨d, hd, hu⟩ := exists_loopValue hp hodd hA rfl
  rw [← mapCoeff_jonesWenzl (integralRing p A).subtype hd fun j hj => hu j (by omega)]
  exact SetLike.coe_mem ((TL.basis _ d c).repr (jonesWenzl _ d c) D)

/-- A 3-manifold with straight strands put in has the same vector over `R`. -/
theorem mk_eq_of_isInsertion {F G : PointFilling P} (h : F.IsInsertion (fun _ => Diagram.id _) G) :
    mk p A G R = mk p A F R := by
  have hp3 := FurtherTheorems.IntegralForm.three_le_of_odd_prime hp hodd
  rw [← one_smul R (mk p A G R)]
  refine smul_mk_eq ?_
  rw [map_one, one_smul, rawMk_eq_diagramMap hp3 hodd hA h]
  simp only [Diagram.toMatching_id]
  exact LinearMap.congr_fun (diagramMap_id (B := P) (c := P.colour) hp3 hA rfl
    (loopValue_ne_zero hp3 hodd hA)) (rawMk p A F)

variable (hR : (integralRing p A : Set ℂ) ⊆ range (algebraMap R ℂ))
include hR

/-- A 3-manifold with other diagrams put in has the vector zero over `R`. -/
theorem mk_eq_zero_of_isInsertion {F G : PointFilling P}
    {D : ∀ i, Diagram (P.colour i) (P.colour i)} (hD : D ≠ fun _ => Diagram.id _)
    (h : F.IsInsertion D G) : mk p A G R = 0 := by
  have hp3 := FurtherTheorems.IntegralForm.three_le_of_odd_prime hp hodd
  have hδ := loopValue_ne_zero hp3 hodd hA
  obtain ⟨d, hd, hu⟩ := exists_loopValue hp hodd hA rfl
  obtain ⟨e, he⟩ := (by simpa using hu 1 (by omega) : IsUnit d).exists_left_inv
  obtain ⟨d', hd'⟩ := hR d.2
  obtain ⟨e', he'⟩ := hR e.2
  obtain ⟨T, hT, hGT⟩ : ∃ T : PointFilling P, T.HasTurnback ∧
      (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • rawMk p A G = rawMk p A T := by
    obtain ⟨i, k, k', r, hk, hr, hc⟩ := exists_capCupAt_comp_eq (B := P) (c := P.colour) hp3 hA rfl
      hδ (D := fun i => Diagram.toMatching (D i)) fun hD' => hD (funext fun i =>
        Diagram.toMatching.injective ((congrFun hD' i).trans Diagram.toMatching_id.symm))
    obtain ⟨T, ⟨ε, hε, hT⟩, hGT⟩ :=
      (exists_capCupAt (B := P) (c := P.colour) hp3 hA rfl hδ hodd hk r hr).1 G
    have hG := rawMk_eq_diagramMap hp3 hodd hA h
    exact ⟨T, ⟨i, k, k', ε, hk, hε, hT⟩, (congrArg _ hG).trans
      ((LinearMap.congr_fun hc (rawMk p A F)).symm.trans ((congrArg _ hG.symm).trans hGT))⟩
  have h1 : d' • mk p A G R = mk p A T R := smul_mk_eq (by rw [hd', hd, hGT])
  have h2 : (e' * d') • mk p A G R = mk p A G R := smul_mk_eq (by
    rw [map_mul, hd', he', ← Subring.coe_mul, he, Subring.coe_one, one_smul])
  rw [← h2, mul_smul, h1, mk_eq_zero_of_hasTurnback hT, smul_zero]

variable (hP : ∀ i, P.colour i + 2 ≤ p)
include hP

/-- The Jones–Wenzl idempotents can be put in over `R`. -/
theorem exists_lift (F : PointFilling P) : ∃ x : PointFilling P →₀ R,
    F.IsExpansion A (complexify x) ∧
      Finsupp.single F 1 - x ∈ pointKernel p A P R ⊔ turnbackSpan P R := by
  obtain ⟨_, G, hG, -⟩ := exists_isExpansion A F
  choose w hw using fun (i : Fin P.count) (D : Diagram (P.colour i) (P.colour i)) =>
    hR (repr_jonesWenzl_mem hp hodd hA (hP i) D)
  refine ⟨∑ D, Finsupp.single (G D) (∏ i, w i (D i)), ⟨G, hG, by simp [hw]⟩, ?_⟩
  let q : (PointFilling P →₀ R) →ₗ[R] PointStateSpace p A P R :=
    (pointKernel p A P R ⊔ turnbackSpan P R).mkQ
  have hq (H : PointFilling P) (r : R) : q (Finsupp.single H r) = r • mk p A H R := by
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul, mul_one]
    rfl
  refine (Submodule.Quotient.mk_eq_zero _).1 (show q _ = 0 from ?_)
  rw [map_sub, map_sum, hq, one_smul, sub_eq_zero, eq_comm]
  simp only [hq]
  refine (Finset.sum_eq_single (fun _ => Diagram.id _) (fun D _ hD => ?_) fun h =>
    absurd (Finset.mem_univ _) h).trans (Eq.trans (smul_mk_eq ?_)
      (mk_eq_of_isInsertion hp hodd hA (hG _)))
  · rw [mk_eq_zero_of_isInsertion hp hodd hA hR hD (hG D), smul_zero]
  · rw [map_prod, Finset.prod_eq_one fun i _ => (hw i _).trans (eps_jonesWenzl _ _), one_smul]

/-- **A combination over `R` that vanishes in the complex space vanishes over `R`.** -/
theorem mem_sup_iff {x : PointFilling P →₀ R} : x ∈ pointKernel p A P R ⊔ turnbackSpan P R ↔
    mkLinear p A P (complexify x) = 0 := by
  have h : ∀ y ∈ pointKernel p A P R ⊔ turnbackSpan P R, mkLinear p A P (complexify y) = 0 := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.add_mem_sup (mem_pointKernel_iff.1 ha)
      ((Finsupp.mem_supported ℂ _).2 (subset_trans
        (Finset.coe_subset.2 (Finsupp.support_mapRange (hf := map_zero _)))
        ((Finsupp.mem_supported R _).1 hb))))
  refine ⟨h x, fun hx => ?_⟩
  choose E hE hE' using exists_lift (R := R) hp hodd hA hR hP
  let e : (PointFilling P →₀ R) →ₗ[R] PointFilling P →₀ R := Finsupp.linearCombination R E
  have h1 (y : PointFilling P →₀ R) : y - e y ∈ pointKernel p A P R ⊔ turnbackSpan P R := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => exact map_add e y z ▸ add_sub_add_comm y z _ _ ▸ add_mem hy hz
    | single F r =>
      have h := Submodule.smul_mem _ r (hE' F)
      rwa [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one,
        ← Finsupp.linearCombination_single R r F] at h
  have h2 (y : PointFilling P →₀ R) : complexify (e y) ∈ lifts p A P := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz =>
      rw [map_add, map_add]
      exact add_mem hy hz
    | single F r =>
      rw [Finsupp.linearCombination_single, map_smul, ← algebraMap_smul ℂ r]
      exact Submodule.smul_mem _ _
        (mem_lifts (FurtherTheorems.IntegralForm.three_le_of_odd_prime hp hodd) hodd hA (hE F) hP)
  have h3 := h _ (h1 x)
  rw [map_sub, map_sub, hx, zero_sub, neg_eq_zero,
    ← FurtherTheorems.IntegralForm.mem_pointKernel_iff hp hodd hA hP (h2 x)] at h3
  rw [← sub_add_cancel x (e x)]
  exact add_mem (h1 x) (Submodule.mem_sup_left (mem_pointKernel_iff.2 h3))

/-- **The space over a ring of coefficients** is the module over this ring that the vectors of the
3-manifolds span in the complex space. -/
theorem exists_linearEquiv_span [Module R (PointStateSpace p A P)]
    [IsScalarTower R ℂ (PointStateSpace p A P)] :
    ∃ e : PointStateSpace p A P R ≃ₗ[R] Submodule.span R (range (mk p A (P := P))),
      ∀ F, (e (mk p A F R) : PointStateSpace p A P) = mk p A F := by
  let φ : (PointFilling P →₀ R) →ₗ[R] PointStateSpace p A P :=
    Finsupp.linearCombination R (mk p A (P := P))
  have hφ (x : PointFilling P →₀ R) : φ x = mkLinear p A P (complexify x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single F r =>
      rw [complexify_single, mkLinear_single, algebraMap_smul]
      exact Finsupp.linearCombination_single R r F
  have hker : pointKernel p A P R ⊔ turnbackSpan P R = LinearMap.ker φ := Submodule.ext fun x => by
    rw [mem_sup_iff hp hodd hA hR hP, LinearMap.mem_ker, hφ]
  refine ⟨(Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivRange.trans
    (LinearEquiv.ofEq _ _ (Finsupp.range_linearCombination R))), fun F => ?_⟩
  exact (Finsupp.linearCombination_single R 1 F).trans (one_smul R _)

omit hR

/-- **The space over `O_p[1/p]`.** -/
theorem exists_linearEquiv_localizedForm :
    ∃ e : PointStateSpace p A P (localizedRing p A) ≃ₗ[localizedRing p A] localizedForm p A P,
      ∀ F, (e (mk p A F (localizedRing p A)) : PointStateSpace p A P) = mk p A F :=
  exists_linearEquiv_span hp hodd hA
    (fun x hx => ⟨⟨x, Subring.subset_closure (Or.inr hx)⟩, rfl⟩) hP

/-- **The space over the field of fractions of `O_p`.** -/
theorem exists_linearEquiv_rationalForm :
    ∃ e : PointStateSpace p A P (coefficientField p A) ≃ₗ[coefficientField p A]
        PointStateSpace.rationalForm p A P,
      ∀ F, (e (mk p A F (coefficientField p A)) : PointStateSpace p A P) = mk p A F :=
  exists_linearEquiv_span hp hodd hA (fun x hx => ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩) hP

end Checks.CoefficientRings
