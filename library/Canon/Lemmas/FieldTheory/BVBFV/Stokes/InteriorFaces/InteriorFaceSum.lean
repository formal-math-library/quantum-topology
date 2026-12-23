/-
The sum of the faces in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SingleEdge
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Vanishing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.MasterFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StratumIntegrable

/-!
# The faces in the interior vanish

The faces at an interior collapse are integrals over the configurations with the point of collapse
as a vertex; for all graphs together their integrands vanish, by the master equation and as the
hidden faces do.

## Main results

* `BVBFV.sum_hbarMonomial_configurationIntegral_eq_zero`: integrals of a vanishing combination.
* `BVBFV.sum_graphFaceValue_eq_zero`: the faces where given points meet vanish.
* `BVBFV.interiorFaceSum_eq_zero`: **the faces in the interior vanish.**
* `BVBFV.interiorFaceSum_eq_zero_of_beyondTwo`: they do if those of more than two vertices do in
  total.

This file contains lemmas and auxiliary definitions only.
-/

open Function MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Combination

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N} {k m : ℕ}

/-- Integrals of a combination in powers of `ħ` that vanishes at distinct points with interior
bulk points vanish in the same combination. -/
theorem sum_hbarMonomial_configurationIntegral_eq_zero {J : Type*} (S : Finset J) (a : J → ℂ)
    (E : J → ℤ) (F : J → (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)
    (hF : ∀ i ∈ S, IsConfigurationIntegrable oM oN (F i))
    (h : ∀ x y, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      ∀ w, ∑ i ∈ S, hbarMonomial (a i * F i x y w) (E i) = 0) :
    ∑ i ∈ S, hbarMonomial (a i * configurationIntegral oM oN (F i)) (E i) = 0 := by
  classical
  have hcoeff : ∀ (b : J → ℂ) (e : ℤ),
      (∑ i ∈ S, hbarMonomial (b i) (E i)).coeff e = ∑ i ∈ S.filter (fun i => E i = e), b i :=
    fun b e => by
      simp [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, Finsupp.single_apply,
        Finset.sum_filter]
  refine LaurentPolynomial.ext fun e => ?_
  rw [hcoeff]
  simp only [← configurationIntegral_mul_left]
  rw [← (configurationIntegral_finsetSum _ _ fun i hi =>
      (hF i (Finset.mem_filter.1 hi).1).mul_left (a i)).2,
    (configurationIntegral_congr (F' := fun _ _ _ => (0 : ℂ)) fun x y hx hy hxi w => by
      have := congrArg (fun p => p.coeff e) (h x y hx hy hxi w)
      exact ((hcoeff (fun i => a i * F i x y w) e).symm.trans this).trans (by simp)).2]
  simp [configurationIntegral, configurationIntegrand]

end Combination

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}

open Classical in
/-- **The faces where given points meet in the interior vanish**, for all graphs together, by the
classical master equation and if the hidden faces of this number of vertices do. -/
theorem sum_graphFaceValue_eq_zero (hG : IsStokesGaugeData P G) (hcme : V.SatisfiesCME) {K : ℕ}
    (l : List (G.variables ι).Point) (T : InteriorStratum K)
    (hhidden : ∀ (w : List (ι ⊕ ι)) (x : P.M), (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        hiddenFaceTotal V G (T.1.card - 2) w x v = 0) :
    ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
        graphFaceValue Γ (Sum.inr T)) (graphExponent Γ + 1) = 0 := by
  set κ : ℂ := (((((configurationDimension n K (boundaryCount G l) : ℤ) +
    (G.variables ι).listDegree l).negOnePow : ℤˣ) : ℤ) : ℂ)
  set a₀ : ℂ := (-1) ^ (n + 1) * Complex.I *
    (Complex.I ^ K * ∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) * κ
  set b₀ : ℤ := 1 - K - ∑ b, ((blockAt G l b).2.length : ℤ)
  have h := sum_hbarMonomial_configurationIntegral_eq_zero (oM := P.orientation)
    (oN := P.boundaryOrientation)
    ((Finset.univ : Finset (Fin K → V.Monomial)).sigma fun τ =>
      Finset.univ.filter (IsGraph V G τ l))
    (fun z => ((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G z.1 l z.2 *
      (signValue (graphSign z.2) : ℂ))
    (fun z => (edgeCount V G z.1 l z.2 : ℤ))
    (fun z x' y w => (interiorClusterFace T.points P.orientation
      (valueList G (graphPointFactors z.2)) x' y w : ℂ))
    (fun z hz => isStratumFaceIntegrable hG.incl_eq hG.smooth_eta
      (isRegular_graphPointFactors hG (Finset.mem_filter.1 (Finset.mem_sigma.1 hz).2).2)
      (Sum.inr T))
    fun x' y hx hy hint w => by
      rw [Finset.sum_sigma]
      refine Eq.trans (Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Γ _ => ?_)
        (sum_interiorClusterFace_eq_zero T.points hG hhidden
          (fun q i => sum_singleEdge_eq_zero hG.smooth_eta hcme (hint 0) i) hx hy hint w)
      rw [Complex.ofReal_mul, mul_assoc]
  rw [Finset.sum_sigma] at h
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Γ _ => ?_)
    ((Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ (hbarMonomial a₀ b₀)).symm).trans
      ((Finset.mul_sum _ _ _).symm.trans (by rw [h, mul_zero])))
  rw [hbarMonomial_mul]
  refine congrArg₂ hbarMonomial ?_ (by simp only [b₀, graphExponent]; ring)
  simp only [graphFaceValue, stratumFace, graphConstant, a₀, κ, signValue, Complex.ofReal_one,
    one_mul, Units.val_mul, Int.cast_mul, Complex.ofReal_intCast]
  ring

open Classical in
/-- **The faces in the interior vanish**, by the classical master equation, if the hidden faces of
two vertices do, and for all graphs together those where more vertices meet. -/
theorem interiorFaceSum_eq_zero_of_beyondTwo (hG : IsStokesGaugeData P G) (hcme : V.SatisfiesCME)
    (htwo : ∀ (w : List (ι ⊕ ι)) (x : P.M), (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))), hiddenFaceTotal V G 0 w x v = 0)
    (K : ℕ) (l : List (G.variables ι).Point)
    (hmany : ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
        ∑ T : InteriorStratum K with 3 ≤ T.1.card, graphFaceValue Γ (Sum.inr T))
        (graphExponent Γ + 1) = 0) :
    interiorFaceSum V K l = 0 := by
  have htwo' : ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
        ∑ T : InteriorStratum K with ¬ 3 ≤ T.1.card, graphFaceValue Γ (Sum.inr T))
        (graphExponent Γ + 1) = 0 := by
    simp only [Finset.mul_sum, hbarMonomial_sum]
    rw [Finset.sum_congr rfl fun τ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun T hT => sum_graphFaceValue_eq_zero hG hcme l T ?_
    rw [show T.1.card - 2 = 0 by have := (Finset.mem_filter.1 hT).2; omega]
    exact htwo
  rw [interiorFaceSum]
  have hsplit : ∀ (τ : Fin K → V.Monomial)
      (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
        ∑ T : InteriorStratum K, graphFaceValue Γ (Sum.inr T)) (graphExponent Γ + 1) =
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
        ∑ T : InteriorStratum K with 3 ≤ T.1.card, graphFaceValue Γ (Sum.inr T))
        (graphExponent Γ + 1) +
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
        ∑ T : InteriorStratum K with ¬ 3 ≤ T.1.card, graphFaceValue Γ (Sum.inr T))
        (graphExponent Γ + 1) := fun τ Γ => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun T : InteriorStratum K => 3 ≤ T.1.card)]
    simp [hbarMonomial, mul_add, add_mul]
  simp only [hsplit, Finset.sum_add_distrib, hmany, htwo', add_zero, smul_zero]

open Classical in
/-- **The faces in the interior vanish**, by the classical master equation and as the hidden
faces do. -/
theorem interiorFaceSum_eq_zero (hG : IsStokesGaugeData P G) (hcme : V.SatisfiesCME)
    (hhidden : HiddenFacesVanish V G) (K : ℕ) (l : List (G.variables ι).Point) :
    interiorFaceSum V K l = 0 := by
  rw [interiorFaceSum]
  simp only [Finset.mul_sum, hbarMonomial_sum]
  rw [Finset.sum_congr rfl fun τ _ => Finset.sum_comm, Finset.sum_comm,
    Finset.sum_eq_zero fun T _ => sum_graphFaceValue_eq_zero hG hcme l T (hhidden _), smul_zero]

end BVBFV
