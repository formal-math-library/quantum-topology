/-
The master operator on the state as a sum of faces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphFaceSum
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.TotalDifferential

/-!
# The master operator by faces

By Stokes' formula a coefficient of `(ħ² Δ + Ω) ψ` is the sum of the faces of the graphs at the
boundary and in the interior, the coefficient of `Ω_pert ψ`, and the graphs with two new residual
coordinates at one bulk vertex.

* `BVBFV.graphFaceValue`: the value of a stratum of a graph.
* `BVBFV.boundaryFaceSum`, `BVBFV.interiorFaceSum`: the two sums of faces.
* `BVBFV.graphFaceValue_of_degree_ne`: a graph of another degree has no faces.
* `BVBFV.coeff_masterOperator_feynmanState`: the decomposition.

This file contains lemmas and auxiliary definitions only.
-/

open Function Filter
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point}

/-- A stratum of a graph in Stokes' formula for its integrand: the integral of the face with the
sign of the differential. -/
def graphFaceValue (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (T : Stratum k (boundaryCount G l)) : ℂ :=
  (((graphSign Γ * ((configurationDimension n k (boundaryCount G l) : ℤ) +
      (G.variables ι).listDegree l).negOnePow : ℤˣ) : ℤ) : ℂ) *
    stratumFace G (graphPointFactors Γ) T fun _ => 1

/-- A product of another degree has no face. -/
theorem stratumFace_of_degree_ne {m : ℕ} {S : List (PointFactor n k m P.M P.N)}
    (hne : (S.map PointFactor.degree).sum + 1 ≠ k * (n + 1) + m * n) (T : Stratum k m)
    (f : (Fin k → P.M) × (Fin m → P.N) → ℝ) : stratumFace G S T f = 0 := by
  have hzero : ∀ x y (d : ℕ), (S.map PointFactor.degree).sum ≠ d →
      ∀ w : Fin d → ConfigurationVector n k m, wedgeValue (valueList G S x y) w = 0 :=
    fun x y d hd w => wedgeValue_of_degreeSum_ne
      (by rw [valueList, degreeSum_map]; exact hd) w
  have hlim : ∀ {d : ℕ} (x : ℝ → Fin k → P.M) (y : ℝ → Fin m → P.N)
      (w : ℝ → Fin d → ConfigurationVector n k m), (S.map PointFactor.degree).sum ≠ d →
      limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun t => wedgeValue (valueList G S (x t) (y t))
        (w t)) = 0 := fun x y w hd => by
    simp only [fun t => hzero (x t) (y t) _ hd (w t)]
    exact tendsto_const_nhds.limUnder_eq
  rcases T with T | T
  · have hk : k = T.1.1.card - 1 + 1 + (T.1.1ᶜ).card := by
      simpa using (Fintype.card_congr T.bulk).symm
    have hm : m = T.1.2.card + (T.1.2ᶜ).card := by simp
    have h1 : k * (n + 1) = (T.1.1.card - 1 + 1 + (T.1.1ᶜ).card) * (n + 1) :=
      congrArg (· * (n + 1)) hk
    have h2 : m * n = (T.1.2.card + (T.1.2ᶜ).card) * n := congrArg (· * n) hm
    have hd : (S.map PointFactor.degree).sum ≠
        (T.1.1ᶜ).card * (n + 1) + ((T.1.2ᶜ).card + 1) * n +
          ((T.1.1.card - 1) * (n + 1) + T.1.2.card * n) := fun e =>
      hne (by rw [e, h1, h2]; ring)
    have hF : ∀ x' y' w, boundaryClusterFace G T.bulk T.side P.boundaryOrientation
        (valueList G S) x' y' w = 0 := fun x' y' w =>
      mul_eq_zero_of_right _ (MeasureTheory.integral_eq_zero_of_ae
        (Eventually.of_forall fun u => hlim _ _ _ hd))
    simp only [stratumFace, hF]
    simp [configurationIntegral, configurationIntegrand]
  · have hk : k = T.1.card - 2 + 2 + (T.1ᶜ).card := by
      simpa using (Fintype.card_congr T.points).symm
    have h1 : k * (n + 1) = (T.1.card - 2 + 2 + (T.1ᶜ).card) * (n + 1) :=
      congrArg (· * (n + 1)) hk
    have hd : (S.map PointFactor.degree).sum ≠
        ((T.1ᶜ).card + 1) * (n + 1) + m * n + ((T.1.card - 2) * (n + 1) + 1 * n) := fun e =>
      hne (by rw [e, h1]; ring)
    have hF : ∀ x' y w, interiorClusterFace T.points P.orientation (valueList G S) x' y w = 0 :=
      fun x' y w => mul_eq_zero_of_right _ (sub_eq_zero_of_eq
        ((MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun u => hlim _ _ _ hd)).trans
          (MeasureTheory.integral_eq_zero_of_ae
            (Eventually.of_forall fun u => hlim _ _ _ hd)).symm))
    simp only [stratumFace, hF]
    simp [configurationIntegral, configurationIntegrand]

/-- A graph whose integrand has another degree has no faces. -/
theorem graphFaceValue_of_degree_ne
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hne : slotDegreeSum Γ (graphSlots V G τ l Γ) + 1 ≠
      k * (n + 1) + boundaryCount G l * n) (T : Stratum k (boundaryCount G l)) :
    graphFaceValue Γ T = 0 := by
  rw [graphFaceValue, stratumFace_of_degree_ne (by rwa [sum_degree_graphPointFactors]) T, mul_zero]

/-- The differential of an integrand of another degree vanishes. -/
theorem differentialIntegrand_of_degree_ne
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hne : slotDegreeSum Γ (graphSlots V G τ l Γ) + 1 ≠
      k * (n + 1) + boundaryCount G l * n) :
    differentialIntegrand Γ = fun _ _ _ => 0 := by
  funext x y w
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [differentialTerm, wedgeValue_of_degreeSum_ne, Complex.ofReal_zero, mul_zero]
  intro h
  apply hne
  rw [← h]
  have hlen : i.1 < ((graphSlots V G τ l Γ).map (slotHom Γ x y)).length := by simp
  rw [List.set_eq_take_append_cons_drop, if_pos hlen, degreeSum_append, degreeSum,
    ← List.map_take, ← List.map_drop]
  have hs : ∀ L : List (GraphSlot V G τ l),
      degreeSum (L.map (slotHom Γ x y)) = slotDegreeSum Γ L := fun L =>
    degreeSum_map L (slotDegree Γ) fun s => slotFormAt Γ x y s
  rw [hs, hs, slotDifferentialHom]
  conv_lhs =>
    rw [← List.take_append_drop i.1 (graphSlots V G τ l Γ),
      List.drop_eq_getElem_cons (show i.1 < (graphSlots V G τ l Γ).length from i.2)]
  simp only [slotDegreeSum, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    List.get_eq_getElem]
  ring

variable (V) in
open Classical in
/-- The faces at the boundary of the graphs with `K` vertices on a list, with the constants and
powers of `ħ` of the de Rham operator. -/
def boundaryFaceSum (K : ℕ) (l : List (G.variables ι).Point) : LaurentPolynomial ℂ :=
  (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
        ∑ T : BoundaryStratum K (boundaryCount G l), graphFaceValue Γ (Sum.inl T))
        (graphExponent Γ + 1)

variable (V) in
open Classical in
/-- The faces in the interior of the graphs with `K` vertices on a list, with the constants and
powers of `ħ` of the de Rham operator. -/
def interiorFaceSum (K : ℕ) (l : List (G.variables ι).Point) : LaurentPolynomial ℂ :=
  (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
        ∑ T : InteriorStratum K, graphFaceValue Γ (Sum.inr T))
        (graphExponent Γ + 1)

open Classical in
/-- **The master operator on the state by faces**, given Stokes' formula for the graphs whose
integrand has one degree less than the configurations. -/
theorem coeff_masterOperator_feynmanState [Fintype ι] (hG : IsStokesGaugeData P G)
    (K : ℕ) (l : List (G.variables ι).Point)
    (hclosed : ∀ a : Fin l.length,
      Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) = 0)
    (hstokes : ∀ (τ : Fin K → V.Monomial)
      (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length), IsGraph V G τ l Γ →
      slotDegreeSum Γ (graphSlots V G τ l Γ) + 1 = K * (n + 1) + boundaryCount G l * n →
      configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ) =
        ∑ T : Stratum K (boundaryCount G l), graphFaceValue Γ T) :
    PowerSeries.coeff K (masterOperator V G P.boundaryOrientation
        (feynmanState V G P.orientation P.boundaryOrientation) l) =
      boundaryFaceSum V K l + interiorFaceSum V K l +
        (K.factorial : ℂ)⁻¹ • (∑ r, hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 2 *
          loopRemainder V l P.orientation P.boundaryOrientation K r) +
        PowerSeries.coeff K (perturbativeBoundaryOperator V G P.boundaryOrientation
          (feynmanState V G P.orientation P.boundaryOrientation) l) := by
  have hfaces : ∀ (τ : Fin K → V.Monomial), ∀ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ) =
        (∑ T : BoundaryStratum K (boundaryCount G l), graphFaceValue Γ (Sum.inl T)) +
          ∑ T : InteriorStratum K, graphFaceValue Γ (Sum.inr T) := fun τ Γ hΓ => by
    by_cases hdeg :
        slotDegreeSum Γ (graphSlots V G τ l Γ) + 1 = K * (n + 1) + boundaryCount G l * n
    · rw [hstokes τ Γ (Finset.mem_filter.mp hΓ).2 hdeg, Fintype.sum_sum_type]
    · rw [differentialIntegrand_of_degree_ne hdeg,
        Finset.sum_eq_zero fun T _ => graphFaceValue_of_degree_ne hdeg _,
        Finset.sum_eq_zero fun T _ => graphFaceValue_of_degree_ne hdeg _, add_zero]
      simp [configurationIntegral, configurationIntegrand]
  simp only [masterOperator, boundaryOperator, Pi.add_apply, map_add]
  have hA : ∀ τ : Fin K → V.Monomial,
      ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ))
          (graphExponent Γ + 1) =
      (∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ T : BoundaryStratum K (boundaryCount G l), graphFaceValue Γ (Sum.inl T))
          (graphExponent Γ + 1)) +
        ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
          hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
            ∑ T : InteriorStratum K, graphFaceValue Γ (Sum.inr T))
            (graphExponent Γ + 1) := fun τ => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Γ hΓ => ?_
    rw [hfaces τ Γ hΓ, mul_add]
    simp [hbarMonomial, map_add, add_mul]
  rw [← add_assoc, coeff_laplacian_add_deRham_feynmanState hG K l hclosed, boundaryFaceSum,
    interiorFaceSum, Finset.sum_congr rfl fun τ _ => hA τ, Finset.sum_add_distrib, smul_add,
    smul_add]

end BVBFV
