/-
Pairs of closed braids and the sum over the partitions.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.ColouredKnot
import Canon.Lemmas.BareCurves.Tube.Count
import Canon.Lemmas.BareCurves.Value.Character
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.Satellite.TubeUnique
import Canon.Lemmas.FurtherProofs.SkeinCount.CompletedSeries
import Canon.Lemmas.FurtherProofs.SkeinCount.Weights

/-!
# The sum over the partitions

The count of the curves in the standard tube is a combination of pairs of closed braids.  If the
first braids are put along a framed knot, it becomes the sum over the partitions `μ` of the coloured
invariants of the knot with the closed idempotents, up to a high power of `z`.

## Main result

* `BareCurves.exists_sum_sub_mem_orderSubgroup`
-/

open Set SkeinCount
open Braid (BraidGroup)
open LowDimensionalTopology.OoguriVafa (evenRoot halfPowerSeries)
open Homfly hiding thickening
open scoped LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

/-- Series in `z` as coefficients of the skein. -/
private def scalar : ℚ⸨X⸩ →+* Scalars where
  toFun x := x.map ((LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ) : ℚ →ₙ+* LaurentPolynomial ℚ)
  map_one' := by
    ext n : 2
    rw [HahnSeries.map_coeff, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs
    exacts [map_one LaurentPolynomial.C, map_zero LaurentPolynomial.C]
  map_mul' _ _ := HahnSeries.map_mul _
  map_zero' := by ext : 2; simp
  map_add' _ _ := by ext : 2; simp

/-- The coefficients of a series in `z`. -/
private theorem coeff_scalar (x : ℚ⸨X⸩) (n : ℤ) :
    (scalar x).coeff n = LaurentPolynomial.C (x.coeff n) := rfl

private theorem scalar_single (n : ℤ) (r : ℚ) :
    scalar (HahnSeries.single n r) = HahnSeries.single n (LaurentPolynomial.C r) := by
  ext m : 2
  rw [coeff_scalar]
  obtain rfl | h := eq_or_ne m n
  · rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
  · rw [HahnSeries.coeff_single_of_ne h, HahnSeries.coeff_single_of_ne h, map_zero]

/-- The variable `s` is a series in `z`. -/
private theorem rootVar_eq : rootVar =
    Units.map (scalar.comp (HahnSeries.ofPowerSeries ℤ ℚ)).toMonoidHom (halfPowerSeries ℚ) := by
  have h1 : (evenRoot ℚ).map LaurentPolynomial.C = evenRoot (LaurentPolynomial ℚ) := by
    rw [evenRoot, ← PowerSeries.rescale_map, PowerSeries.map_expand]
    congr 2
    ext n : 1
    rw [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, PowerSeries.binomialSeries_coeff,
      smul_eq_mul, mul_one, Algebra.smul_def, mul_one]
    rfl
  have h2 (f : ℚ⟦X⟧) : scalar f = HahnSeries.ofPowerSeries ℤ _ (f.map LaurentPolynomial.C) := by
    ext n : 2
    rw [coeff_scalar, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs
    · exact map_zero _
    · rfl
  refine Units.ext (.trans ?_ (h2 _).symm)
  refine congrArg (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℚ)) ?_
  show evenRoot _ + _ = (evenRoot ℚ + _).map _
  rw [map_add, h1]
  simp

/-- **The sum over the partitions.**  A combination `w` of pairs of closed braids with the
coefficients `Ψ`, where the first braids are put along the framed knot `L₁`, is the sum of the
coloured invariants `H μ` of the knot with the closed idempotents `W μ`, up to a high power of
`z`. -/
theorem exists_sum_sub_mem_orderSubgroup {L₁ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {T : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : IsTubularFamily L₁ T)
    {Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩} (hΨ : ∀ μ : YoungDiagram, Ψ μ μ = 1 ∧
      ∀ ν : YoungDiagram, μ.card = ν.card → μ ≠ ν → Ψ μ ν = 0) (k : ℕ) (M : ℤ)
    {W : YoungDiagram → CountSkein Annulus.region} {H : YoungDiagram → Scalars}
    (hW : ∀ μ, Homfly.Annulus.IsIdempotentClosure 1 framingVar⁻¹ rootVar μ (W μ))
    (hH : ∀ μ, IsColouredInvariant (rootVar ^ M)⁻¹ rootVar L₁ μ (H μ)) :
    ∃ c : ℤ, ∀ (N : ℤ) (h : BraidGroup k → Scalars),
      (∀ β, ClosedSkein.pushMap hT.isEmbeddingFamily 1 (rootVar ^ M)⁻¹ (↑rootVar - ↑rootVar⁻¹)
        (fun _ => Homfly.Annulus.braidClosure 1 (rootVar ^ M)⁻¹ _ β) =
          h β • ClosedSkein.mk 1 (rootVar ^ M)⁻¹ _ (ClosedLink.empty univ)) →
      ∀ w : ℤ × BraidGroup k × BraidGroup k →₀ ℚ, (∀ χ, IsBraidCharacter k χ →
        ∀ μ ν : YoungDiagram, μ.card = k → ν.card = k →
          ∀ m < N + c, (pairCoeff χ w μ ν - Ψ μ ν).coeff m = 0) →
        (w.sum fun p q => (HahnSeries.single (-p.1) (LaurentPolynomial.C q) * h p.2.1 : Scalars) •
            Homfly.Annulus.braidClosure 1 framingVar⁻¹ _ p.2.2) -
          ∑ᶠ μ ∈ {μ : YoungDiagram | μ.card = k}, H μ • W μ ∈ orderSubgroup Annulus.region N := by
  classical
  obtain ⟨χ, hχ⟩ := exists_character k
  set s := (YoungDiagram.finite_setOf_card k).toFinset with hs
  have hsk {μ} (hμ : μ ∈ s) : μ.card = k := by simpa [hs] using hμ
  choose b hb using fun p : YoungDiagram × YoungDiagram => exists_mem_orderSubgroup (H p.1 • W p.2)
  obtain ⟨c, hc⟩ := ((s ×ˢ s).image fun p => -b p).exists_le
  refine ⟨c, fun N h hh w hw => ?_⟩
  have h1 (β) : Annulus.braidClosure 1 framingVar⁻¹ _ β = ∑ ν ∈ s, scalar (χ β ν) • W ν := by
    rw [hχ Scalars _ framingVar⁻¹ rootVar rootVar_eq W hW β, finsum_mem_eq_finite_toFinset_sum]
    rfl
  have h2 (β) : h β = ∑ μ ∈ s, scalar (χ β μ) * H μ := by
    choose E hE V hV e using hH
    let v := (rootVar ^ M)⁻¹
    let P := planeValue (F := univ) 1 v isUnit_rootVar_sub_inv ∘ₗ
      (ClosedSkein.pushMap hT.isEmbeddingFamily 1 v _).toLinearMap (fun _ => 0) 0
    have hP (X) (r : Scalars) (h : ClosedSkein.pushMap hT.isEmbeddingFamily 1 v _ (fun _ => X) =
        r • ClosedSkein.mk 1 v _ (ClosedLink.empty univ)) : P X = r := by
      have h3 : Function.update (fun _ => 0) 0 X = fun _ : Fin 1 => X :=
        funext fun i => by rw [Subsingleton.elim i 0, Function.update_self]
      rw [LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, h3, h, map_smul, planeValue_empty,
        smul_eq_mul, mul_one]
    rw [← hP _ _ (hh β), hχ Scalars _ v rootVar rootVar_eq V hV β,
      finsum_mem_eq_finite_toFinset_sum _ (YoungDiagram.finite_setOf_card k), map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have h4 := hT.pushMap_eq (hE μ) 1 v ((rootVar : Scalars) - (rootVar⁻¹ : Scalarsˣ))
    rw [map_smul, hP (V μ) (H μ) (by rw [h4, e])]
    rfl
  have h3 : (w.sum fun p q => (HahnSeries.single (-p.1) (LaurentPolynomial.C q) * h p.2.1 :
      Scalars) • Annulus.braidClosure 1 framingVar⁻¹ _ p.2.2) =
        ∑ μ ∈ s, ∑ ν ∈ s, scalar (pairCoeff χ w μ ν) • H μ • W ν := by
    simp only [pairCoeff, Finsupp.sum, map_sum, Finset.sum_smul]
    simp_rw [Finset.sum_comm (t := w.support)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h1, h2, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_smul, smul_smul, map_mul, PowerSeries.coe_mul, map_mul, scalar_single, mul_assoc,
      mul_right_comm (scalar _), ← mul_assoc]
  have h4 : ∑ᶠ μ ∈ {μ : YoungDiagram | μ.card = k}, H μ • W μ =
      ∑ μ ∈ s, ∑ ν ∈ s, scalar (Ψ μ ν) • H μ • W ν := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (YoungDiagram.finite_setOf_card k)]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [Finset.sum_eq_single μ (fun ν hν hμν => ?_) fun h => (h hμ).elim, (hΨ μ).1, map_one,
      one_smul]
    rw [(hΨ μ).2 ν ((hsk hμ).trans (hsk hν).symm) hμν.symm, map_zero, zero_smul]
  rw [h3, h4, ← Finset.sum_sub_distrib]
  refine sum_mem fun μ hμ => ?_
  rw [← Finset.sum_sub_distrib]
  refine sum_mem fun ν hν => ?_
  rw [← sub_smul, ← map_sub]
  refine orderSubgroup_antitone _ ?_ (smul_mem_orderSubgroup (M := N + c) (fun n hn =>
    (congrArg LaurentPolynomial.C (hw χ hχ μ ν (hsk hμ) (hsk hν) n hn)).trans (map_zero _))
    (hb (μ, ν)))
  have := hc _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product hμ hν))
  omega

end BareCurves
