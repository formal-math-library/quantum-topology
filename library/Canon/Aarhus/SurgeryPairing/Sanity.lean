/-
Tests for the pairings of the rational surgery formula.
-/
import Canon.Aarhus.SurgeryPairing
import Canon.Aarhus.LensPairing.Sanity
import Canon.Aarhus.SeriesPairing.Sanity
import Canon.Jacobi.InnerProduct.Sanity
import Canon.Knot.IntFramed.Sanity
import Canon.Knot.KeyChain.Sanity
import Canon.Kontsevich.FramedLink.Sanity
import Canon.Kontsevich.UnknotOpen.Sanity
import Canon.Lemmas.Aarhus.KernelPairing
import Canon.Lemmas.Aarhus.SeifertHomology
import Canon.Lemmas.Aarhus.SeriesPairing
import Canon.Lemmas.Aarhus.SeriesPairingValues
import Canon.Lemmas.Aarhus.SurgeryPairing
import Canon.Lemmas.Aarhus.SurgeryIntegral
import Canon.Lemmas.FurtherTheory.KeyChainDunk
import Canon.Lemmas.FurtherTheory.KeyChainInvariants
import Canon.Lemmas.Jacobi.GaussianParts.Perturbation
import Canon.Lemmas.Jacobi.CompletedDiffOpStrut
import Canon.Lemmas.Jacobi.FullWheels
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumUnknot
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.Kirby.LensFourSign
import Canon.Lemmas.Kirby.SurgeryDeterminant
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Manifold3.KeyChainSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.SlamDunk.Step
import Canon.NumberTheory.ArithmeticFunction.DedekindSum

/-!
# Tests for the pairings of the rational surgery formula

* `σ Z(K⁰)` is the series with the integral as symmetrisation, an invariant of the knot without
  term of degree one; it is `Ω` for the unknot, not `1`.
* The unknot gives the kernel pairing of a lens space times `exp (-θ/48pq)`; both pairings begin
  with `1` and have in degree one the theta graph with the coefficients of the formula.
* The Seifert pairing with one exceptional fibre agrees in degree one with the lens space, and
  its degree two shows the division by `⟨Ω, Ω⟩`.
* The first homology has order `|e₀| ∏ p_i`, and the space is a rational homology sphere exactly
  when the Euler number `e₀` is not zero.
* A fibre of order one does not change the Seifert pairing, and with integral coefficients the
  space is the surgery on the framed key chain, with its orientation.
* The operator on the argument is that of the wheeled integral: it takes the strut, the `σ` of the
  isolated chord, to the strut minus `θ/24`, and the integral of the series of an unknot is the
  one of p. 10.
* The pairing is the library's formal Gaussian integral; for every series without struts it is
  `exp (-θ/48pq)` times the pairing with the kernel, and so `exp (-θ/48pq)` without a knot term.
* Surgeries on key chains exist, are determined with their orientation by the invariants, and are
  Seifert fibred with the given multiplicities and, as `Manifold3.SeifertFibration.HasInvariants`
  reads them, with the given invariants; the orbit invariants may be taken with `0 < q_i < p_i`.
  With at most two fibres they are lens spaces: the 3-sphere, and `L(4, 1)` with one of its two
  orientations.
* With Euler number zero the fundamental group maps onto an infinite cyclic group, so that the
  3-sphere is none of these.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Aarhus

namespace SurgeryPairingSanity

open Jacobi Jacobi.GaussianParts GradedCompletion
open FurtherTheory.KeyChain

/-- The series is the one whose symmetrisation is the integral of the knot with framing zero. -/
theorem knotOpenIntegral_eq_map_of_symmetrization
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    {x : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk)}
    (hx : completedSymmetrization ℂ x =
      ofCompletedChordSpace ℂ (Kontsevich.framedLinkIntegral ⟨K, fun _ => 0⟩)) :
    knotOpenIntegral K = GradedCompletion.map (FullOpenSpace.ofOpenAlgHom ℂ)
      (fun _ _ h => FullOpenSpace.ofOpen_mem_degreePart h) x := by
  rw [knotOpenIntegral, ← hx]
  exact congrArg _ ((LinearEquiv.ofBijective (completedSymmetrization ℂ)
    (completedSymmetrization_bijective ℂ)).symm_apply_apply x)

/-- Isotopic knots have the same series. -/
theorem knotOpenIntegral_eq_of_isotopic {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : knotOpenIntegral K = knotOpenIntegral K' := by
  rw [knotOpenIntegral, knotOpenIntegral,
    Kontsevich.FramedLinkSanity.framedLinkIntegral_eq_of_isotopic
      ⟨K, fun _ => 0⟩ ⟨K', fun _ => 0⟩ h rfl]

/-- The unknot has the wheels element as integral. -/
theorem knotOpenIntegral_unknot {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsUnknot) : knotOpenIntegral K = FullOpenSpace.wheels ℂ := by
  have h : Kontsevich.framedLinkIntegral ⟨K, fun _ => 0⟩ =
      Kontsevich.finalFramedIntegral Kontsevich.hump 0 :=
    Kontsevich.FramedLinkSanity.framedLinkIntegral_eq_finalFramedIntegral _
      (hK.trans Kontsevich.Invariance.unknot_isotopic_hump)
      Kontsevich.Invariance.isMorse_hump
  rw [knotOpenIntegral, h]
  change GradedCompletion.map _ _ Kontsevich.unknotOpenIntegral = _
  rw [Kontsevich.UnknotOpenSanity.unknotOpenIntegral_eq_wheelsElement]
  exact FullOpenSpace.map_ofOpenAlgHom_wheelsElement ℂ

/-- The framing is zero: the series of a knot has no term of degree one, so no strut. -/
theorem component_one_knotOpenIntegral (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    component (FullOpenSpace.degreePart ℂ) 1 (knotOpenIntegral K) = 0 := by
  have hbij := symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
    (κ := fun _ => SiteKind.asterisk) (κ' := fun _ => SiteKind.circle) ⟨Or.inl rfl, rfl⟩
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
  obtain ⟨x, hx⟩ := (completedSymmetrization_bijective ℂ).2
    (ofCompletedChordSpace ℂ (Kontsevich.framedLinkIntegral ⟨K, fun _ => 0⟩))
  have h1 := congrArg (component _ 1) hx
  rw [completedSymmetrization, component_mapL] at h1
  have h0 : component _ 1 x = 0 := by
    refine hbij.1 (h1.trans ?_)
    rw [map_zero, component_apply]
    simp [ofCompletedChordSpace, Kontsevich.FramedLinkSanity.framedLinkIntegral_apply_one]
  rw [knotOpenIntegral_eq_map_of_symmetrization K hx]
  exact (GradedCompletion.component_map _ _ 1 x).trans (by rw [h0, map_zero])

/-- The integral is `exp (-θ / 48pq)` times the pairing with the kernel `Ω⁻¹ Ω_{x/p} exp (-q x²/2p)`
that p. 11 shows for one fibre, for every series without struts. -/
theorem surgeryPairing_eq_thetaExp_mul_kernel
    {D : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}
    (hD : ∀ e, atColour ℂ (0 : Colour 1) (component _ e D) ∈ strutFreePart ℂ 1) {p : ℕ} {q : ℤ}
    (hq : q ≠ 0) :
    surgeryPairing (fullSeries D) p q = thetaExp (-1 / (48 * p * q)) * seriesPairing (fullSeries D)
      (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
        strutExponential (-(q : ℂ) / (2 * p))) := by
  rw [surgeryPairing]
  exact seriesPairing_inverseWheels_mul_scaledWheels hD hq

/-- For the unknot, whose series is `Ω`, this is the integral of p. 10. -/
theorem surgeryPairing_wheels {p : ℕ} {q : ℤ} (hq : q ≠ 0) :
    surgeryPairing (FullOpenSpace.wheels ℂ) p q = thetaExp (-1 / (48 * p * q)) *
      seriesPairing (FullOpenSpace.wheels ℂ) (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) *
        scaledWheels p * strutExponential (-(q : ℂ) / (2 * p))) := by
  rw [← FullOpenSpace.map_ofOpenAlgHom_wheelsElement ℂ]
  exact surgeryPairing_eq_thetaExp_mul_kernel (fun e => strutlessPart_le_strutFreePart _ _
    (atColour_mem_strutlessPart 0 (OpenSpace.component_wheelsElement_mem_wheelsSpan ℂ e))) hq

/-- The operator of the wheeled integral on the strut, the `σ` of the isolated chord: the strut
minus `θ / 24`, as on p. 47. -/
theorem wheeledOperator_strut :
    FullOpenSpace.completedDiffOp ℂ ⟨GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ),
        FullOpenSpace.exp_neg_wheelSeries_mem_strutlessSeries ℂ⟩
        (FullOpenSpace.Completed.diagram ℂ OpenGraph.strut 1 (by simp)) =
      FullOpenSpace.Completed.diagram ℂ OpenGraph.strut 1 (by simp) +
        (-1 / 24 : ℂ) • FullOpenSpace.Completed.diagram ℂ OpenGraph.theta 1 (by simp) := by
  have h0 : component (FullOpenSpace.degreePart ℂ) 0
      (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ)) = 1 := component_zero_exp _
  have h1 : component (FullOpenSpace.degreePart ℂ) 1
      (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ)) = 0 := by
    rw [component_one_exp, map_neg, FullOpenSpace.component_wheelSeries, modifiedBernoulli_one,
      map_zero, zero_smul, neg_zero]
  have h2 : component (FullOpenSpace.degreePart ℂ) 2
      (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ)) =
      (-1 / 48 : ℂ) • FullOpenSpace.wheel ℂ 2 := by
    rw [component_two_exp (by rw [map_neg, FullOpenSpace.component_wheelSeries,
      modifiedBernoulli_zero, map_zero, zero_smul, neg_zero]), map_neg, map_neg,
      FullOpenSpace.component_wheelSeries, FullOpenSpace.component_wheelSeries,
      modifiedBernoulli_one, modifiedBernoulli_two, map_zero, zero_smul, neg_zero, zero_mul,
      smul_zero, add_zero, ← neg_smul]
    congr 1
    norm_num
  have h := FullOpenSpace.completedDiffOp_strut
    ⟨GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ),
      FullOpenSpace.exp_neg_wheelSeries_mem_strutlessSeries ℂ⟩ (-1 / 48 : ℂ) h0 h1 h2
    (FullOpenSpace.component_exp_neg_wheelSeries_mem ℂ)
  rw [h, show (2 : ℂ) * (-1 / 48) = -1 / 24 by norm_num]

/-- The integral of the series of an unknot, `C = σ Z(K⁰)`, is the value of p. 10. -/
theorem surgeryPairing_knotOpenIntegral_unknot
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsUnknot) {p : ℕ} {q : ℤ}
    (hq : q ≠ 0) : surgeryPairing (knotOpenIntegral K) p q = thetaExp (-1 / (48 * p * q)) *
      seriesPairing (FullOpenSpace.wheels ℂ) (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) *
        scaledWheels p * strutExponential (-(q : ℂ) / (2 * p))) := by
  rw [knotOpenIntegral_unknot hK, surgeryPairing_wheels hq]

/-- Degree one of the integral for the unknot with coefficient `p / q`: the strut gluing a wheel
and the scalar of `Ω_{x/q}`. -/
theorem component_one_surgeryPairing (p : ℕ) {q : ℤ} (hq : q ≠ 0) :
    component (Space.degreePart ℂ) 1 (surgeryPairing (FullOpenSpace.wheels ℂ) p q) =
      (-((q : ℂ) ^ 2 + 1) / (48 * p * q)) • Diagram.theta.cls ℂ := by
  rw [surgeryPairing_wheels hq, component_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  dsimp only
  rw [← neg_one_smul ℂ (FullOpenSpace.wheelSeries ℂ), component_one_wheelsKernelPairing,
    component_zero_wheelsKernelPairing,
    LensPairingSanity.component_thetaExp, LensPairingSanity.component_thetaExp]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, one_mul, zero_add,
    pow_one, Nat.factorial_one, mul_one, ← add_smul]
  congr 1
  have hq' : (q : ℂ) ≠ 0 := Int.cast_ne_zero.2 hq
  rcases eq_or_ne (p : ℂ) 0 with hp | hp
  · simp [hp]
  · field_simp
    ring

/-- The pairing of a Seifert fibred space begins with `1`. -/
theorem component_zero_seifertPairing {n : ℕ} (p : Fin n → ℕ) (e : ℚ) :
    component (Space.degreePart ℂ) 0 (seifertPairing p e) = 1 := by
  have hp : component (FullOpenSpace.degreePart ℂ) 0 (∏ i, scaledWheels (p i)) = 1 :=
    Finset.prod_induction _ (fun X => component (FullOpenSpace.degreePart ℂ) 0 X = 1)
      (fun X Y hX hY => by rw [component_zero_mul, hX, hY, one_mul]) component_zero_one
      fun i _ => by
        rw [component_scaledWheels, pow_zero, one_smul, FullOpenSpace.component_zero_wheels]
  rw [seifertPairing, component_zero_mul, component_inverse_wheelsPairing.1, one_mul,
    component_seriesPairing (component_seifertWheels_mem _ p) (component_strutExponential_mem _),
    show 2 * 0 + 1 = 1 from rfl, Finset.sum_range_one, component_zero_mul, component_zero_exp, hp,
    one_mul, strutExponential, component_zero_exp, LensPairingSanity.innerProduct_one_one]
  exact Space.vertexProj_of_mem ℂ 0 (Space.one_mem_trivalentPart ℂ)

/-- Degree one of the pairing of a Seifert fibred space. -/
theorem component_one_seifertPairing {n : ℕ} (p : Fin n → ℕ) (e : ℚ) :
    component (Space.degreePart ℂ) 1 (seifertPairing p e) =
      (-(2 - (n : ℂ) + ∑ i, (p i : ℂ)⁻¹ ^ 2) / (48 * e)) • Diagram.theta.cls ℂ := by
  obtain ⟨g1, g2⟩ := component_two_seifertWheels (2 - (n : ℂ)) p
  have hE : component (FullOpenSpace.degreePart ℂ) 1 (strutExponential (-1 / (2 * (e : ℂ)))) =
      (-1 / (2 * (e : ℂ))) •
        FullOpenSpace.cls ℂ SmallDiagram.strut.graph := by
    rw [strutExponential, component_one_exp, component_ofHomogeneous_self]
  obtain ⟨hI0, hI1, -⟩ := component_inverse_wheelsPairing
  rw [seifertPairing, component_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hI0, hI1, zero_mul, add_zero, one_mul,
    component_seriesPairing (component_seifertWheels_mem _ p) (component_strutExponential_mem _),
    show (((0, 0 + 1) : ℕ × ℕ)).2 = 1 from rfl, show 2 * 1 + 1 = 3 from rfl, hE,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, g1, g2]
  simp only [map_zero, LinearMap.zero_apply, map_smul, LinearMap.smul_apply, zero_add]
  have h0 : FullOpenSpace.innerProduct ℂ
      (component (FullOpenSpace.degreePart ℂ) 0
        (GradedCompletion.exp ((2 - (n : ℂ)) • FullOpenSpace.wheelSeries ℂ) *
          ∏ i, scaledWheels (p i)))
      (FullOpenSpace.cls ℂ SmallDiagram.strut.graph) = 0 := by
    rw [component_zero_mul, component_zero_exp, one_mul]
    have hp : component (FullOpenSpace.degreePart ℂ) 0 (∏ i, scaledWheels (p i)) = 1 :=
      Finset.prod_induction _ (fun X => component (FullOpenSpace.degreePart ℂ) 0 X = 1)
        (fun X Y hX hY => by rw [component_zero_mul, hX, hY, one_mul]) component_zero_one
        fun i _ => by
          rw [component_scaledWheels, pow_zero, one_smul, FullOpenSpace.component_zero_wheels]
    rw [hp, FullOpenSpace.one_def, ← FullOpenSpace.cls_fin]
    exact InnerProductSanity.innerProduct_cls_cls_eq_zero ℂ _ _ (by decide)
  have hθ : Space.vertexProj ℂ Empty (2 * 1) (Diagram.theta.cls ℂ) = Diagram.theta.cls ℂ :=
    Space.vertexProj_of_mem ℂ _ (Space.cls_mem_trivalentPart ℂ Diagram.theta)
  rw [innerProduct_wheel_two_strut, map_smul, hθ, h0]
  simp only [map_zero, smul_zero, zero_add, smul_smul]
  congr 1
  ring

/-- The division by `⟨Ω, Ω⟩` is seen in degree two: the part of degree two that does not
depend on `e` is `-1/1152` times the necklace. -/
theorem component_two_seifertPairing_sub {n : ℕ} (p : Fin n → ℕ) :
    component (Space.degreePart ℂ) 2 (seifertPairing p 1) -
        (4 : ℂ) • component (Space.degreePart ℂ) 2 (seifertPairing p 2) =
      (1 / 384 : ℂ) • Diagram.necklace.cls ℂ := by
  obtain ⟨hI0, hI1, hI2⟩ := component_inverse_wheelsPairing
  obtain ⟨X, hX⟩ : ∃ X, ∀ c : ℂ, component (Space.degreePart ℂ) 2
      (seriesPairing (GradedCompletion.exp ((2 - (n : ℂ)) • FullOpenSpace.wheelSeries ℂ) *
        ∏ i, scaledWheels (p i)) (strutExponential c)) = (c * c) • X := by
    refine ⟨∑ i ∈ Finset.range (2 * 2 + 1), Space.vertexProj ℂ Empty (2 * 2)
      (FullOpenSpace.innerProduct ℂ (component (FullOpenSpace.degreePart ℂ) i
        (GradedCompletion.exp ((2 - (n : ℂ)) • FullOpenSpace.wheelSeries ℂ) *
          ∏ i, scaledWheels (p i)))
        ((2⁻¹ : ℂ) •
          (FullOpenSpace.cls ℂ SmallDiagram.strut.graph *
            FullOpenSpace.cls ℂ SmallDiagram.strut.graph))), fun c => ?_⟩
    rw [component_seriesPairing (component_seifertWheels_mem _ p)
      (component_strutExponential_mem _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [strutExponential, component_two_exp (by rw [component_ofHomogeneous, if_neg zero_ne_one]),
      component_ofHomogeneous_self, component_ofHomogeneous, if_neg (by norm_num), zero_add,
      smul_mul_smul_comm, smul_comm, map_smul, map_smul, map_inv₀, map_ofNat]
  have hS : ∀ e : ℚ, component (Space.degreePart ℂ) 2 (seifertPairing p e) =
      ((-1 / (2 * (e : ℂ))) * (-1 / (2 * (e : ℂ)))) • X +
        (-1 / 1152 : ℂ) • Diagram.necklace.cls ℂ := fun e => by
    have h0 := component_zero_seifertPairing p e
    rw [seifertPairing, component_zero_mul, hI0, one_mul] at h0
    rw [seifertPairing, component_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [zero_add, Nat.reduceAdd, hI0, hI1, hI2, h0, hX, one_mul, zero_mul, mul_one, zero_add]
  rw [hS, hS, smul_add, smul_smul, smul_smul, add_sub_add_comm, ← sub_smul, ← sub_smul]
  norm_num

/-- A non-example: the series of the unknot is not `1`. -/
theorem knotOpenIntegral_unknot_ne_one {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsUnknot) : knotOpenIntegral K ≠ 1 := by
  intro h
  rw [knotOpenIntegral_unknot hK] at h
  have h2 := congrArg (component (FullOpenSpace.degreePart ℂ) 2) h
  rw [FullOpenSpace.component_two_wheels, component_one, if_neg two_ne_zero] at h2
  have h3 := congrArg (FullOpenSpace.innerProduct ℂ (FullOpenSpace.wheel ℂ 2)) h2
  rw [map_zero, map_smul, LensPairingSanity.innerProduct_wheel_two, smul_smul, smul_eq_zero] at h3
  exact h3.elim (by norm_num) (cls_necklace_ne_zero ℂ)

/-- For wheels with `d` spokes in all and `s` struts only `d = 2 s` gives a pairing, the closed
part of the operator of the struts. -/
theorem innerProduct_wheelsPart_strut_pow {d : ℕ} {x : FullOpenSpace ℂ}
    (hx : x ∈ FullOpenSpace.wheelsPart ℂ d) (s : ℕ) :
    FullOpenSpace.innerProduct ℂ x (FullOpenSpace.of ℂ 0 2 OpenGraph.strut ^ s) =
      if d = 2 * s then FullOpenSpace.closedPart ℂ
        (FullOpenSpace.diffOp ℂ (FullOpenSpace.of ℂ 0 2 OpenGraph.strut ^ s) x) else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [← FullOpenSpace.cls_fin, ← GaussianParts.cls_strutEnds,
      GaussianParts.closedPart_diffOp_cls _ _ hD]
    split_ifs with h
    · rfl
    · rw [GaussianParts.innerProduct_cls]
      refine Finset.sum_eq_zero fun φ _ => absurd (Fintype.card_congr φ) fun e => h ?_
      simpa [mul_comm] using e
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
    split_ifs <;> simp
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_ite, smul_zero]

/-- The formal Gaussian integral of a scaled wheels element, `⟨Ω_{x/m}, exp (c x²)⟩`, is
`exp (c θ/24m²)`. -/
theorem seriesPairing_scaledWheels_strutExponential (m : ℕ) (c : ℂ) :
    seriesPairing (scaledWheels m) (strutExponential c) = thetaExp (c / (24 * (m : ℂ) ^ 2)) := by
  have hW : ∀ d, component (FullOpenSpace.degreePart ℂ) d (scaledWheels m) ∈
      FullOpenSpace.wheelsPart ℂ d := fun d => by
    rw [component_scaledWheels]
    exact Submodule.smul_mem _ _ (FullOpenSpace.component_wheels_mem ℂ d)
  refine ext fun n => ?_
  have hterm : ∀ i, FullOpenSpace.innerProduct ℂ
      (component (FullOpenSpace.degreePart ℂ) i (scaledWheels m))
      (component (FullOpenSpace.degreePart ℂ) n (strutExponential c)) =
      if i = 2 * n then ((m : ℂ)⁻¹ ^ i * (c ^ n / (n.factorial : ℂ))) •
        ((1 / 24 : ℂ) • Diagram.theta.cls ℂ) ^ n else 0 := fun i => by
    rw [component_strutExponential, component_scaledWheels]
    simp only [map_smul, LinearMap.smul_apply]
    rw [innerProduct_wheelsPart_strut_pow (FullOpenSpace.component_wheels_mem ℂ i),
      smul_smul]
    split_ifs with h
    · subst h
      rw [FullOpenSpace.diffOp_strut_pow_component_wheels, FullOpenSpace.closedPart_ofSpace,
        mul_comm]
    · rw [smul_zero]
  rw [component_seriesPairing hW (component_strutExponential_mem c),
    LensPairingSanity.component_thetaExp]
  simp only [hterm]
  rw [Finset.sum_eq_single (2 * n)]
  · rw [if_pos rfl, smul_pow, map_smul, map_smul, smul_smul, Space.vertexProj_of_mem ℂ (2 * n)]
    · congr 1
      simp [div_pow, mul_pow, pow_mul]
      ring
    · clear hterm
      induction n with
      | zero => simpa using Space.one_mem_trivalentPart ℂ
      | succ n ih =>
        rw [pow_succ, show 2 * (n + 1) = 2 * n + 2 by ring]
        exact Space.mul_mem_trivalentPart ℂ ih (Space.cls_mem_trivalentPart ℂ Diagram.theta)
  · exact fun i _ h => by rw [if_neg h, map_zero]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

/-- The empty graph does not meet graphs of positive degree with as many legs as vertices. -/
theorem innerProduct_one_of_mem_leggyPart {d : ℕ} {y : FullOpenSpace ℂ} (hy : y ∈ leggyPart d)
    (hd : 0 < d) : FullOpenSpace.innerProduct ℂ 1 y = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, m, D, h2, hle, rfl⟩ := hy
    rw [FullOpenSpace.one_def, ← FullOpenSpace.cls_fin, ← FullOpenSpace.cls_fin]
    exact InnerProductSanity.innerProduct_cls_cls_eq_zero ℂ _ _ (by simp; omega)
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

/-- Without a term of the knot the pairing with the kernel is `1`, as the empty graph meets only
itself. -/
theorem kernelPairing_one (p : ℕ) (c : ℂ) :
    seriesPairing 1 (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
      strutExponential c) = 1 := by
  refine ext fun n => ?_
  have h1 : ∀ d, component (FullOpenSpace.degreePart ℂ) d (1 : FullOpenSpace.Completed ℂ) ∈
      FullOpenSpace.wheelsPart ℂ d := fun d => by
    rw [component_one]
    split_ifs with h
    · subst h; exact SetLike.GradedOne.one_mem
    · exact Submodule.zero_mem _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [component_seriesPairing h1 (component_surgeryKernel_mem p _),
      component_zero_mul, component_zero_mul, component_zero_exp, component_scaledWheels, pow_zero,
      one_smul, strutExponential, component_zero_exp, FullOpenSpace.component_zero_wheels, one_mul,
      one_mul]
    simp [LensPairingSanity.innerProduct_one_one]
    exact Space.vertexProj_of_mem ℂ 0 (Space.one_mem_trivalentPart ℂ)
  · rw [component_seriesPairing h1 (component_surgeryKernel_mem p _),
      component_one, if_neg hn.ne']
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = 0
    · subst hi
      rw [component_one, if_pos rfl]
      rw [innerProduct_one_of_mem_leggyPart (component_surgeryKernel_mem p _ n) hn, map_zero]
    · simp [hi]

/-- The integral of `Ω_{x/q} exp (p x²/2q)` alone is `exp (-θ/48pq)`. -/
theorem surgeryPairing_one (p : ℕ) {q : ℤ} (hq : q ≠ 0) :
    surgeryPairing 1 p q = thetaExp (-1 / (48 * p * q)) := by
  have h := surgeryPairing_eq_thetaExp_mul_kernel
    (D := (1 : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))))
    (fun e => by
      rw [component_one]
      split_ifs with he
      · rw [map_one]
        subst he
        simpa using strutlessPart_le_strutFreePart _ _ (atColour_mem_strutlessPart (0 : Colour 1)
          (SetLike.GradedOne.one_mem : (1 : OpenSpace ℂ) ∈ OpenSpace.wheelsSpan ℂ 0))
      · rw [map_zero]
        exact Submodule.zero_mem _) (p := p) hq
  rw [show fullSeries 1 = 1 from map_one _] at h
  rw [h, kernelPairing_one, mul_one]

/-- The pairing that defines the integral is the library's formal Gaussian integral of one
variable: for a series `P` without struts the integral of `P ⊔ exp (p x²/2q)` is the pairing of `P`
with `exp (-q x²/2p)`. -/
theorem gaussianIntegral_eq_seriesPairing
    {P : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}
    (hP : ∀ e, atColour ℂ (0 : Colour 1) (component _ e P) ∈ strutFreePart ℂ 1) {p : ℕ} {q : ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    gaussianIntegral (Matrix.of fun _ _ : Colour 1 => (p : ℂ) / q)
        (quadraticExp (Matrix.of fun _ _ : Colour 1 => (p : ℂ) / q) *
          GradedCompletion.map (atColour ℂ (0 : Colour 1)) (atColour_mem_degreePart 0) P) =
      seriesPairing (fullSeries P) (strutExponential (-(q : ℂ) / (2 * p))) := by
  classical
  set Λ : Matrix (Colour 1) (Colour 1) ℂ := Matrix.of fun _ _ => (p : ℂ) / q with hΛ
  have hinv : Λ⁻¹ = Matrix.of fun _ _ => (q : ℂ) / p := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    obtain rfl : i = j := Subsingleton.elim _ _
    have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
    have : (q : ℂ) ≠ 0 := Int.cast_ne_zero.2 hq
    simp [hΛ, Matrix.mul_apply]
    field_simp
  have hone : ∀ i, component (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)) i 1 ∈
      OpenSpace.wheelsSpan ℂ i := fun i => by
    rw [component_one]
    split_ifs with h
    · subst h
      exact SetLike.GradedOne.one_mem
    · exact Submodule.zero_mem _
  refine GradedCompletion.ext fun n => ?_
  have hs := component_seriesPairing_strutExponential hP hone (-(q : ℂ) / (2 * p)) n
  rw [show fullSeries 1 = 1 from map_one _, one_mul, map_one] at hs
  rw [hs]
  conv_lhs => rw [component_apply]
  simp only [gaussianIntegral, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [gaussianPerturbation, component_glueSeries, Finset.sum_eq_single 0
    (fun i _ hi => by rw [component_one, if_neg hi, zero_mul, map_zero, map_zero])
    (fun h => absurd (Finset.mem_range.mpr (by omega)) h), component_zero_one, one_mul,
    ← mul_assoc, quadraticExp_neg_mul, one_mul, GradedCompletion.component_map]
  refine congrArg _ ?_
  rw [← recolourHom_atColour (fun _ : Colour 1 => (0 : Colour 2)) (0 : Colour 1),
    strutPairing_recolourHom, hinv]
  congr 2
  ext i j
  simp [surgeryWeights]
  ring

/-- The pairing of the unknot begins with `1`, so that one may divide by it. -/
theorem component_zero_surgeryPairing (p : ℕ) {q : ℤ} (hq : q ≠ 0) :
    component (Space.degreePart ℂ) 0 (surgeryPairing (FullOpenSpace.wheels ℂ) p q) = 1 := by
  rw [surgeryPairing_wheels hq, component_zero_mul, ← neg_one_smul ℂ (FullOpenSpace.wheelSeries ℂ),
    component_zero_wheelsKernelPairing,
    LensPairingSanity.component_thetaExp]
  simp

/-- The coefficient is seen: different `q` give different integrals for the unknot. -/
theorem surgeryPairing_injective {p : ℕ} (hp : 1 ≤ p) {q q' : ℤ} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (h : surgeryPairing (FullOpenSpace.wheels ℂ) p q =
      surgeryPairing (FullOpenSpace.wheels ℂ) p q') : q = q' := by
  have h1 := congrArg (component (Space.degreePart ℂ) 1) h
  rw [component_one_surgeryPairing p hq, component_one_surgeryPairing p hq'] at h1
  have h2 := smul_left_injective ℂ (cls_theta_ne_zero ℂ) h1
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hc : (q : ℂ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hc' : (q' : ℂ) ≠ 0 := Int.cast_ne_zero.2 hq'
  field_simp at h2
  have h3 : ((q - q') * (q * q' - 1) : ℂ) = 0 := by linear_combination -h2
  have h4 : (q - q') * (q * q' - 1) = 0 := by exact_mod_cast h3
  rcases mul_eq_zero.1 h4 with h5 | h5
  · omega
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one' (show q * q' = 1 by omega) with ⟨a, b⟩ | ⟨a, b⟩ <;>
      omega

/-- With one exceptional fibre of order `2` and `e = -3/2` the formula gives in degree one the
value `exp (-s(-2, 3) θ / 4)` of a lens space of order `3`. -/
theorem component_one_seifertPairing_lens :
    component (Space.degreePart ℂ) 1 (seifertPairing ![2] (-3 / 2) *
        thetaExp ((3 / 2 + 3 * (-1) - 12 * (dedekindSum 3 2 : ℂ)) / 48)) =
      component (Space.degreePart ℂ) 1
        (lensPairing 3 * thetaExp (-(dedekindSum (-2) 3 : ℂ) / 4)) := by
  have hs : dedekindSum 3 2 = 0 ∧ dedekindSum (-2) 3 = 1 / 18 := by
    constructor <;>
      norm_num [dedekindSum, Int.sawtooth, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
  rw [component_mul, component_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Finset.sum_singleton, component_one_seifertPairing, component_zero_seifertPairing,
    (LensPairingSanity.component_zero_one 3).1, (LensPairingSanity.component_zero_one 3).2,
    LensPairingSanity.component_thetaExp, LensPairingSanity.component_thetaExp,
    LensPairingSanity.component_thetaExp, LensPairingSanity.component_thetaExp, hs.1, hs.2]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, add_zero,
    mul_one, one_smul]
  simp
  norm_num
  module

/-- A fibre of order one is no exceptional fibre: it does not change the pairing. -/
theorem seifertPairing_cons_one {n : ℕ} (p : Fin n → ℕ) (e : ℚ) :
    seifertPairing (Fin.cons 1 p) e = seifertPairing p e := by
  have h1 : scaledWheels 1 = GradedCompletion.exp (FullOpenSpace.wheelSeries ℂ) := by
    rw [← FullOpenSpace.wheels]
    refine ext fun d => ?_
    rw [component_scaledWheels, Nat.cast_one, inv_one, one_pow, one_smul]
  have hw : component (FullOpenSpace.degreePart ℂ) 0 (FullOpenSpace.wheelSeries ℂ) = 0 := by
    rw [FullOpenSpace.component_wheelSeries, modifiedBernoulli_zero, map_zero, zero_smul]
  rw [seifertPairing, seifertPairing, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, h1, ← mul_assoc]
  rw [← GradedCompletion.exp_add ?_ ?_ (Commute.all _ _)]
  · congr 4
    push_cast
    module
  all_goals first
    | exact hw
    | rw [map_smul, hw, smul_zero]

/-- With integral coefficients the space is, with its orientation, the surgery on the key chain
with these framings. -/
theorem isSurgery_keyChain {n : ℕ} {b : ℤ} {p : Fin n → ℕ}
    {M : BordismB.ClosedOrientedManifold 3} (h : IsSeifertSurgery b p (fun _ => 1) M) :
    Kirby.IsSurgery (Knot.IntFramedLink.toSphere
      ⟨Knot.keyChain n, (Fin.cons (-b) fun i => (p i : ℤ) : Fin (n + 1) → ℤ)⟩)
      M.carrier M.orientation := by
  obtain ⟨-, T, hT, hM⟩ := h
  exact hM.isSurgery_toSphere hT (Fin.cases rfl fun _ => rfl)

/-- Surgeries on key chains exist for positive `p i` prime to `q i`. -/
theorem exists_isSeifertSurgery {n : ℕ} (b : ℤ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ i, 1 ≤ p i) (h : ∀ i, IsCoprime (p i : ℤ) (q i)) : ∃ M, IsSeifertSurgery b p q M := by
  obtain ⟨T, M, hT, hM⟩ := Manifold3.KeyChainSurgery.exists_closed_surgery_keyChain n
    (P := Fin.cons (-b) fun i => (p i : ℤ)) (Q := Fin.cons 1 q)
    (Fin.cases (by simpa using isCoprime_one_right) fun i => by simpa using h i)
  exact ⟨M, fun i => ⟨hp i, h i⟩, T, hT, hM⟩

/-- The invariants determine the space with its orientation: the tube of the key chain does not
matter. -/
theorem exists_diffeomorph_of_isSeifertSurgery {n : ℕ} {b : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ}
    {M N : BordismB.ClosedOrientedManifold 3} (hM : IsSeifertSurgery b p q M)
    (hN : IsSeifertSurgery b p q N) :
    ∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ := by
  obtain ⟨-, T, hT, hM⟩ := hM
  obtain ⟨-, T', hT', hN⟩ := hN
  exact hM.exists_diffeomorph (hN.of_isZeroFramed_sphere hT' hT hM.2.1)

/-- They are Seifert fibred over the sphere: the exceptional fibres are those with `p_i ≠ 1`, and
`p_i` is their multiplicity. -/
theorem exists_seifertFibration {n : ℕ} {b : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ}
    {M : BordismB.ClosedOrientedManifold 3} (h : IsSeifertSurgery b p q M) :
    ∃ (r : ℕ) (S : Manifold3.SeifertFibration M.carrier) (V : Fin (r + 1) → S.FibredTube)
      (e : Fin r ≃ {i : Fin n // p i ≠ 1}),
      S.IsTubeSystem V ∧ Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧
        ∀ j : Fin r, (V j.succ).α = p (e j) :=
  IsSurgeryOn.exists_seifertFibration (fun i => (h.1 i).1) (fun i => (h.1 i).2) h.2

/-- **The invariants are those of the Seifert fibration**: with each torus oriented as the boundary
of its tube, the Seifert invariants of the oriented space are `(b; (p₁, q₁), …, (p_n, q_n))` over
the sphere. -/
theorem exists_hasInvariants {n : ℕ} {b : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ}
    {M : BordismB.ClosedOrientedManifold 3} (hp : ∀ i, 2 ≤ p i) (h : IsSeifertSurgery b p q M) :
    ∃ S : Manifold3.SeifertFibration M.carrier, S.HasInvariants M.orientation
      ⟨b, true, 0, Finset.univ.val.map fun i => (p i, q i)⟩ := by
  obtain ⟨-, T, hT, hM⟩ := h
  exact FurtherTheory.KeyChainInvariants.exists_hasInvariants_keyChain hp hT hM

/-- A fibre of order one is no exceptional fibre: it only changes `b`. -/
theorem isSeifertSurgery_iff_of_eq_one {n : ℕ} {b : ℤ} {p : Fin (n + 1) → ℕ} {q : Fin (n + 1) → ℤ}
    {M : BordismB.ClosedOrientedManifold 3} {i : Fin (n + 1)} (hi : p i = 1) :
    IsSeifertSurgery b p q M ↔
      IsSeifertSurgery (b + q i) (p ∘ i.succAbove) (q ∘ i.succAbove) M := by
  have hrange : (∀ j, 1 ≤ p j ∧ IsCoprime (p j : ℤ) (q j)) ↔
      ∀ j, 1 ≤ p (i.succAbove j) ∧ IsCoprime (p (i.succAbove j) : ℤ) (q (i.succAbove j)) := by
    rw [Fin.forall_iff_succAbove i, and_iff_right ⟨hi.ge, by simp [hi, isCoprime_one_left]⟩]
  refine and_congr_right_iff.2 (fun h => ?_) |>.trans (and_congr_left' hrange)
  refine (isSurgeryOn_keyChain_succAbove_iff (fun j => (h j).2) i).trans ?_
  rw [hi, Nat.cast_one, mul_one, ← neg_add']
  rfl

/-- Adding a multiple of `p_i` to `q_i` only changes `b`. -/
theorem isSeifertSurgery_update_iff {n : ℕ} {b k : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ}
    {M : BordismB.ClosedOrientedManifold 3} (i : Fin n) :
    IsSeifertSurgery b p (Function.update q i (q i + k * p i)) M ↔
      IsSeifertSurgery (b + k) p q M := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have hu : ∀ j, Function.update q i (q i + k * p i) (i.succAbove j) = q (i.succAbove j) :=
    fun j => Function.update_of_ne (Fin.succAbove_ne i j) _ _
  have hrange : (∀ j, 1 ≤ p j ∧ IsCoprime (p j : ℤ) (Function.update q i (q i + k * p i) j)) ↔
      ∀ j, 1 ≤ p j ∧ IsCoprime (p j : ℤ) (q j) := by
    rw [Fin.forall_iff_succAbove i, Fin.forall_iff_succAbove i, Function.update_self,
      IsCoprime.add_mul_right_right_iff]
    simp only [hu]
  refine (and_congr_right_iff.2 fun h => ?_).trans (and_congr_left' hrange)
  refine (isSurgeryOn_keyChain_succAbove_iff (fun j => (h j).2) i).trans <|
    Iff.trans ?_ (isSurgeryOn_keyChain_succAbove_iff (fun j => (hrange.1 h j).2) i).symm
  rw [Function.update_self, show Function.update q i (q i + k * p i) ∘ i.succAbove =
      q ∘ i.succAbove from funext hu, show -b * (p i : ℤ) - (q i + k * p i) =
      -(b + k) * p i - q i by ring]

/-- The orbit invariants may be taken with `0 < q_i < p_i`, without changing the Euler number
`b + ∑ q_i / p_i`. -/
theorem exists_isSeifertSurgery_range {M : BordismB.ClosedOrientedManifold 3} :
    ∀ {n : ℕ} {b : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ}, IsSeifertSurgery b p q M →
      ∃ (r : ℕ) (b' : ℤ) (p' : Fin r → ℕ) (q' : Fin r → ℤ), (∀ i, 0 < q' i ∧ q' i < p' i) ∧
        (b' : ℚ) + ∑ i, (q' i : ℚ) / p' i = b + ∑ i, (q i : ℚ) / p i ∧
        IsSeifertSurgery b' p' q' M
  | n, b, p, q, h => by
    classical
    by_cases h1 : ∃ i, p i = 1
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
      obtain ⟨r, b', p', q', hr, he, h'⟩ :=
        exists_isSeifertSurgery_range ((isSeifertSurgery_iff_of_eq_one hi).1 h)
      refine ⟨r, b', p', q', hr, he.trans ?_, h'⟩
      rw [Fin.sum_univ_succAbove _ i, hi]
      push_cast
      simp [add_assoc]
    · have hp : ∀ i, 1 < p i := fun i => lt_of_le_of_ne (h.1 i).1 fun e => h1 ⟨i, e.symm⟩
      have hS : ∀ S : Finset (Fin n), IsSeifertSurgery (b + ∑ i ∈ S, q i / p i) p
          (fun i => if i ∈ S then q i % p i else q i) M := fun S => by
        induction S using Finset.induction_on with
        | empty => simpa using h
        | insert i S hi ih =>
          rw [Finset.sum_insert hi, add_left_comm, add_comm]
          refine (isSeifertSurgery_update_iff i).1 ?_
          convert ih using 1
          funext j
          rcases eq_or_ne j i with rfl | hj
          · simp [hi, mul_comm, Int.emod_add_mul_ediv]
          · simp [hj]
      refine ⟨n, _, p, _, fun i => ?_, ?_, hS Finset.univ⟩
      · have hpi : (0 : ℤ) < p i := by have := hp i; omega
        simp only [Finset.mem_univ, if_true]
        refine ⟨lt_of_le_of_ne (Int.emod_nonneg _ hpi.ne') fun e => ?_, Int.emod_lt_of_pos _ hpi⟩
        have := (h.1 i).2.isUnit_of_dvd' dvd_rfl (Int.dvd_of_emod_eq_zero e.symm)
        rcases Int.isUnit_iff.1 this with h2 | h2 <;> have := hp i <;> omega
      · push_cast
        rw [add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpi : (p i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hp i; omega)
        have := congrArg (Int.cast (R := ℚ)) (Int.emod_add_mul_ediv (q i) (p i))
        push_cast at this
        simp only [Finset.mem_univ, if_true]
        field_simp
        linarith

/-- With `b = -1` and one fibre `(1, 1)`, so with Euler number zero, the fundamental group maps
non-trivially to the integers. -/
theorem exists_monoidHom_of_euler_eq_zero {M : BordismB.ClosedOrientedManifold 3}
    (h : IsSeifertSurgery (-1) ![1] ![1] M) (x : M.carrier) :
    ∃ ψ : FundamentalGroup M.carrier x →* Multiplicative ℤ, ψ ≠ 1 := by
  obtain ⟨-, T, hT, hM⟩ := h
  refine ((hM.isSurgery_toSphere hT
    (Fin.cases rfl fun i => by fin_cases i; rfl)).det_linkingMatrix_eq_zero_iff_exists_monoidHom
      x).1 ?_
  rw [Matrix.det_fin_two]
  simp only [Knot.IntFramedLink.Sanity.linkingMatrix_toSphere]
  have h10 := Knot.LinkingNumberSanity.linkingNumber_symm (Knot.keyChain 1) (0 : Fin 2) 1
  have h01 : (Knot.keyChain 1).linkingNumber 0 1 = 1 :=
    Knot.KeyChainSanity.linkingNumber_keyChain_succ 1 0
  simp [← h10, h01]

/-- With `e₀ = b + ∑ 1/p_i` the surgery on the key chain with all `q_i = 1` has a linking matrix
of absolute determinant `|e₀| ∏ p_i`, the order of its first homology. -/
theorem abs_det_linkingMatrix_keyChain {n : ℕ} (b : ℤ) {p : Fin n → ℕ} (hp : ∀ i, 1 ≤ p i) :
    |(((Knot.keyChain n).toSphere.linkingMatrix
      (Fin.cons (-b) fun i => (p i : ℤ))).det : ℝ)| =
      |(b : ℝ) + ∑ i, 1 / (p i : ℝ)| * ∏ i, (p i : ℝ) := by
  rw [Knot.KeyChainSanity.det_linkingMatrix_keyChain _ _
    fun i => Int.natCast_ne_zero.2 (by have := hp i; omega)]
  push_cast
  rw [abs_mul, abs_of_nonneg (a := ∏ i, (p i : ℝ))
      (Finset.prod_nonneg fun i _ => Nat.cast_nonneg (p i)),
    show -(b : ℝ) - ∑ i, 1 / (p i : ℝ) = -((b : ℝ) + ∑ i, 1 / (p i : ℝ)) by ring, abs_neg]

/-- The first homology is infinite, so the fundamental group maps onto an infinite cyclic group,
exactly when the Euler number `b + ∑ 1/p_i` is zero. -/
theorem exists_monoidHom_iff_euler_eq_zero {n : ℕ} {b : ℤ} {p : Fin n → ℕ}
    {M : BordismB.ClosedOrientedManifold 3} (h : IsSeifertSurgery b p (fun _ => 1) M)
    (x : M.carrier) :
    (∃ ψ : FundamentalGroup M.carrier x →* Multiplicative ℤ, ψ ≠ 1) ↔
      (b : ℝ) + ∑ i, 1 / (p i : ℝ) = 0 := by
  rw [← (isSurgery_keyChain h).det_linkingMatrix_eq_zero_iff_exists_monoidHom x]
  refine Iff.trans ?_ abs_eq_zero
  have hd := abs_det_linkingMatrix_keyChain b fun i => (h.1 i).1
  have hne : ∏ i, (p i : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (by have := (h.1 i).1; omega)
  rw [← (mul_left_inj' hne), zero_mul, ← hd, abs_eq_zero, Int.cast_eq_zero]
  rfl

/-- A non-example: the 3-sphere is not the surgery with `b = -1` and one fibre `(1, 1)`. -/
theorem not_isSeifertSurgery_sphere :
    ¬ IsSeifertSurgery (-1) ![1] ![1] ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.sphereOrientation 3⟩ := by
  intro h
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_of_euler_eq_zero h (Classical.arbitrary _)
  exact hψ (MonoidHom.ext fun a => by rw [Subsingleton.elim a 1, map_one, MonoidHom.one_apply])

/-- The order of the first homology is `|e₀| ∏ p_i` for the Euler number `e₀ = b + ∑ q_i/p_i`,
read as `0` when it is infinite. -/
theorem firstHomologyOrder_of_isSeifertSurgery {n : ℕ} {b : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ}
    {M : BordismB.ClosedOrientedManifold 3} (h : IsSeifertSurgery b p q M) :
    (Manifold3.firstHomologyOrder M.carrier : ℚ) =
      |(b : ℚ) + ∑ i, (q i : ℚ) / (p i : ℚ)| * ∏ i, (p i : ℚ) := by
  obtain ⟨hpq, T, hT, hM⟩ := h
  rw [hM.firstHomologyOrder_of_star (Knot.KeyChainSanity.linkingNumber_keyChain_succ n)
    (fun i j => Knot.KeyChainSanity.linkingNumber_keyChain_keys n) hT
    (fun i => Int.natCast_ne_zero.2 (by have := (hpq i).1; omega))]
  push_cast
  simp only [Nat.abs_cast]
  rw [← abs_neg]
  congr 1
  · congr 1
    ring

/-- They are rational homology spheres exactly when the Euler number is not zero. -/
theorem isRationalHomologySphere_iff_of_isSeifertSurgery {n : ℕ} {b : ℤ} {p : Fin n → ℕ}
    {q : Fin n → ℤ} {M : BordismB.ClosedOrientedManifold 3} (h : IsSeifertSurgery b p q M) :
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ↔
      (b : ℚ) + ∑ i, (q i : ℚ) / (p i : ℚ) ≠ 0 := by
  have hp : ∏ i, (p i : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (by have := (h.1 i).1; omega)
  have h1 := firstHomologyOrder_of_isSeifertSurgery h
  obtain ⟨-, T, -, hM⟩ := h
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hM.pathConnectedSpace
  rw [FloerTheory.SurgeryChain.isRationalHomologySphere_iff_det_ne_zero hM, ← Int.natAbs_ne_zero,
    ← hM.firstHomologyOrder_eq_natAbs_det, ← Nat.cast_ne_zero (R := ℚ), h1,
    mul_ne_zero_iff_right hp, abs_ne_zero]

/-- With at most two fibres and Euler number `e₀ ≠ 0` they are lens spaces, of order
`|e₀| ∏ p_i`. -/
theorem exists_homeomorph_lensSpace {n : ℕ} (hn : n ≤ 2) {b : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ}
    {M : BordismB.ClosedOrientedManifold 3} (h : IsSeifertSurgery b p q M)
    (he : (b : ℚ) + ∑ i, (q i : ℚ) / (p i : ℚ) ≠ 0) :
    ∃ (r : ℕ) (s : ℤ), IsCoprime (r : ℤ) s ∧
      (r : ℚ) = |(b : ℚ) + ∑ i, (q i : ℚ) / (p i : ℚ)| * ∏ i, (p i : ℚ) ∧
      Nonempty (M.carrier ≃ₜ Manifold3.LensSpace r s) := by
  obtain ⟨r, s, hrs, hr, T, hT, hM⟩ :=
    IsSurgeryOn.exists_unknot_of_le_two hn (fun i => (h.1 i).1) (fun i => (h.1 i).2) h.2
  rw [Int.cast_neg, ← neg_add', abs_neg] at hr
  have hp : ∏ i, (p i : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (by have := (h.1 i).1; omega)
  have hr0 : r ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero, abs_zero] at hr
    exact mul_ne_zero (abs_ne_zero.2 he) hp hr.symm
  refine ⟨r.natAbs, s, ?_, ?_,
    (Manifold3.TorusKnotSurgery.nonempty_homeomorph_lensSpace_and_card_of_unknot hr0 hM hT).1⟩
  · rwa [Int.natCast_natAbs, IsCoprime.abs_left_iff]
  · rw [← hr, Nat.cast_natAbs, Int.cast_abs]

/-- The 3-sphere, fibred with exceptional fibres of orders two and three. -/
theorem isSeifertSurgery_sphere : IsSeifertSurgery (-1) ![2, 3] ![1, 2]
    ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩ := by
  have hpq : ∀ i : Fin 2, 1 ≤ ![2, 3] i ∧ IsCoprime ((![2, 3] i : ℕ) : ℤ) (![1, 2] i) :=
    Fin.forall_fin_two.2 ⟨⟨by simp, isCoprime_one_right⟩, by simp, ⟨1, -1, by simp⟩⟩
  refine ⟨hpq, isSurgeryOn_keyChain_sphere le_rfl (fun i => (hpq i).1) (fun i => (hpq i).2) ?_⟩
  simp [Fin.sum_univ_two, Fin.prod_univ_two]
  norm_num

section Lens

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The orientation: the lens space `L(4, 1)`, oriented by the 3-sphere that covers it, is the
space without exceptional fibres for `b = 4` and not for `b = -4`. -/
theorem isSeifertSurgery_lens_iff {b : ℤ} {p : Fin 0 → ℕ} {q : Fin 0 → ℤ} :
    IsSeifertSurgery b p q ⟨Manifold3.SphereQuotient Quaternion.quarterSubgroup,
      Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup⟩ ↔ b = 4 := by
  have h4 : IsSeifertSurgery 4 p q ⟨Manifold3.SphereQuotient Quaternion.quarterSubgroup,
      Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup⟩ := by
    refine ⟨fun i => i.elim0, ?_⟩
    change IsSurgeryOn _ _ _ _
    rw [keyChain_zero]
    convert isSurgeryOn_unknot_quarter using 1 <;> funext i <;> fin_cases i <;> rfl
  refine ⟨fun h => ?_, fun e => e ▸ h4⟩
  have hb := (firstHomologyOrder_of_isSeifertSurgery h).symm.trans
    (firstHomologyOrder_of_isSeifertSurgery h4)
  have hK : ∀ {c : ℤ}, IsSeifertSurgery c p q
      ⟨Manifold3.SphereQuotient Quaternion.quarterSubgroup,
        Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup⟩ →
      Kirby.IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => -c⟩
        (Manifold3.SphereQuotient Quaternion.quarterSubgroup)
        (Manifold3.SphereQuotient.orientation Quaternion.quarterSubgroup) := fun {c} hc => by
    obtain rfl : q = fun _ => 1 := Subsingleton.elim _ _
    convert isSurgery_keyChain hc using 1
    rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere, ← keyChain_zero]
    refine congrArg (Knot.IntFramedLink.mk _) (funext fun i => ?_)
    fin_cases i
    rfl
  have hb4 : |b| = 4 := Int.cast_injective (α := ℚ) (by simpa using hb)
  rcases (abs_eq (by norm_num)).1 hb4 with hb | rfl
  · exact hb
  · exact absurd (hK h) (Kirby.not_isSurgery_four_of_isSurgery_neg_four (hK h4))

end Lens

end SurgeryPairingSanity

end Aarhus

end
