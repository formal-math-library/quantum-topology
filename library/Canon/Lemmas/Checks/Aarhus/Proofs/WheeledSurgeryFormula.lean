/-
The rational surgery formula is false for the wheeled integral of the knot.
-/
import Canon.Aarhus.Proofs.RationalSurgery.PrintedPairing
import Canon.Knot.ConnectedSum.Witnesses.AlexanderPolynomial
import Canon.Kontsevich.LoopExpansion.Proofs.LowLoops
import Canon.Lemmas.Aarhus.KernelPairing
import Canon.Lemmas.Checks.Aarhus.Proofs.PrintedLensFactor
import Canon.Lemmas.FurtherTheory.LMOVSeries
import Canon.Lemmas.MelvinMorton.KnotCoefficients
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullMove.GroupLike
import Canon.Lemmas.StatementNotions.LoopExpansion.AnyPosition
import Canon.Published2.WheeledKontsevich

/-!
# The surgery formula with the wheeled integral of the knot

The pairing in the rational surgery formula takes the series of the knot itself, `σ Z(K⁰)`.  The
formula fails if that series is wheeled first, for the knot and the unknot alike.  Two pairings
against kernels that differ in the wheel with two spokes differ in degree two by the weight of the
Alexander polynomial, and this weight is not the same for the trefoil as for the unknot.

## Main results

* `Checks.WheeledSurgeryFormula.component_seriesPairing_of_eq_add`: how the pairing of a knot with
  a series changes, up to degree two, with the wheel in the series.
* `Checks.WheeledSurgeryFormula.not_forall_mul_seriesPairing_eq`: the surgery formula with the
  wheeled integrals is false.
-/

open Aarhus Jacobi GradedCompletion
open Published2.WheeledKontsevich (wheeledIntegral)
open SkeinStructure.LoopExpansion (eulerFiltration)
open scoped Manifold

noncomputable section

namespace Checks.WheeledSurgeryFormula

/-- Open diagrams with `p` more vertices than legs, glued with a term of degree `j` that has at
least as many legs as vertices, have at least `2 j + p` vertices. -/
theorem vertexProj_innerProduct_ofOpen_eq_zero {p j n : ℕ} {x : OpenSpace ℂ}
    (hx : x ∈ eulerFiltration ℂ (fun _ : Unit => SiteKind.asterisk) p) {y : FullOpenSpace ℂ}
    (hy : y ∈ leggyPart j) (h : 2 * n < 2 * j + p) :
    Space.vertexProj ℂ Empty (2 * n)
      (FullOpenSpace.innerProduct ℂ (FullOpenSpace.ofOpen ℂ x) y) = 0 := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, hC, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, m, D, hd, hle, rfl⟩ := hy
      rw [FullOpenSpace.ofOpen_of, ← FullOpenSpace.cls_fin]
      exact vertexProj_innerProduct_cls_eq_zero C.graph D (by
        simp only [Fintype.card_fin]
        omega)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, map_smul, ha, smul_zero]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- A term of degree `e` glued with a term of degree `j` has at least `e - j` vertices. -/
theorem vertexProj_innerProduct_eq_zero_of_degree {e j n : ℕ} {x : FullOpenSpace ℂ}
    (hx : x ∈ FullOpenSpace.degreePart ℂ e) {y : FullOpenSpace ℂ} (hy : y ∈ leggyPart j)
    (h : n + j < e) :
    Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ x y) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, C, hC, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a', m, D, hd, hle, rfl⟩ := hy
      rw [← FullOpenSpace.cls_fin, ← FullOpenSpace.cls_fin]
      exact vertexProj_innerProduct_cls_eq_zero C D (by
        simp only [Fintype.card_fin]
        omega)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, map_smul, ha, smul_zero]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- Two loops in a connected open diagram are two more vertices than legs. -/
theorem loopComponent_two_mem (x : OpenSpace ℂ) :
    loopComponent ℂ 2 x ∈ eulerFiltration ℂ (fun _ : Unit => SiteKind.asterisk) 2 := by
  classical
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | hsmul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | hof D =>
    rw [loopComponent_of]
    split_ifs with h
    · exact SkeinStructure.LoopExpansion.of_mem_eulerFiltration (by have := h.2; omega)
    · exact Submodule.zero_mem _

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {A : LaurentPolynomial ℤ}

/-- The series of a knot has no trees, and in degree two it is a multiple of the wheel with two
spokes, given by the Alexander polynomial, up to diagrams with two loops. -/
theorem component_openIntegral
    (hA : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) :
    (∀ d, component _ d (Kontsevich.openIntegral K) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.asterisk) 0) ∧
    component _ 0 (Kontsevich.openIntegral K) = 1 ∧
    ∃ r ∈ eulerFiltration ℂ (fun _ : Unit => SiteKind.asterisk) 2,
      component _ 2 (Kontsevich.openIntegral K) = (-(1 / 2 : ℂ) * ((PowerSeries.coeff 2
        (MelvinMorton.hDivExpHalfSub * LaurentPolynomial.expExpansion 1 A) : ℚ) : ℂ)) •
          wheel ℂ 2 + r := by
  obtain ⟨K', hiso, hK⟩ := K.exists_isotopic_isMorse
  have hA' := (Alexander.isNormalizedAlexanderPolynomial_toSphere_congr hiso).1 hA
  have hG0 := Kontsevich.finalFramedIntegral_apply_zero K' 0
  have hG := Kontsevich.isComulSquare_finalFramedIntegral hK 0
  have hG1 := SkeinStructure.LoopExpansion.finalFramedIntegral_zero_apply_one K'
  obtain ⟨h0, hsum, hzero, c, hc0, hc, hodd, hw⟩ :=
    Kontsevich.LoopExpansion.oneLoop_symmetrizationInverse hG0 hG hG1
  rw [Kontsevich.LoopExpansion.mk_conwayWeight_eq_alexander hK hA'] at hc
  rw [Kontsevich.openIntegral_congr hiso, SkeinStructure.openIntegral_eq K' hK]
  refine ⟨fun d => ?_, h0, ?_⟩
  · obtain ⟨x, hx, hxy⟩ := SkeinStructure.LoopExpansion.mem_map_symmetrizationAt_eulerFiltration
      (SkeinStructure.LoopExpansion.ofChordSpace_mem_eulerFiltration_zero hG0 hG hG1 d)
    have := (symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
      (κ := fun _ : Unit => SiteKind.asterisk) (κ' := fun _ : Unit => SiteKind.circle)
      ⟨Or.inl rfl, rfl⟩ (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (fun t ht => absurd (Subsingleton.elim t ()) ht)).1
      (hxy.trans (Kontsevich.symmetrizationAt_component_symmetrizationInverse _ d).symm)
    exact this ▸ hx
  · set g := Kontsevich.symmetrizationInverse
      (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0))
    set X := GradedCompletion.log g
    have hX0 : component _ 0 X = 0 := by
      rw [hsum 0, Finset.sum_range_one, hzero, map_zero]
    have hX1 : component _ 1 X = 0 := by
      rw [hsum 1, Finset.sum_range_succ, Finset.sum_range_one, hzero, map_zero, hw 1,
        hodd 1 odd_one, mul_zero, zero_smul, add_zero]
    have hX2 : component _ 2 X = (-(1 / 2 : ℂ) * PowerSeries.coeff 2 c) • wheel ℂ 2 +
        component _ 2 (loopPart ℂ 2 X) := by
      rw [hsum 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hzero,
        map_zero, zero_add, hw 2]
    have hc2 : PowerSeries.coeff 2 c = ((PowerSeries.coeff 2
        (MelvinMorton.hDivExpHalfSub * LaurentPolynomial.expExpansion 1 A) : ℚ) : ℂ) := by
      have h := congrArg (PowerSeries.coeff 2) hc
      rw [FurtherTheory.LMOVSeries.coeff_two_exp_subst hc0, hodd 1 odd_one,
        PowerSeries.coeff_map] at h
      simpa using h
    refine ⟨component _ 2 (loopPart ℂ 2 X), ?_, ?_⟩
    · rw [loopPart, component_mapL]
      exact loopComponent_two_mem _
    · rw [← GradedCompletion.exp_log h0, component_two_exp hX0, hX1, mul_zero, smul_zero, add_zero,
        ← hc2]
      exact hX2

/-- The term of degree `d` of the series of a knot. -/
theorem component_knotOpenIntegral (d : ℕ) : component (FullOpenSpace.degreePart ℂ) d
    (knotOpenIntegral K) = FullOpenSpace.ofOpen ℂ (component _ d (Kontsevich.openIntegral K)) :=
  component_map _ _ d (Kontsevich.openIntegral K)

variable {Y Z : FullOpenSpace.Completed ℂ}

/-- In degree `n` finitely many terms of a knot and of a series with at least as many legs as
vertices contribute to their pairing. -/
theorem component_seriesPairing_knotOpenIntegral
    (hA : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A)
    (hY : ∀ d, component _ d Y ∈ leggyPart d) (n : ℕ) :
    component (Space.degreePart ℂ) n (seriesPairing (knotOpenIntegral K) Y) =
      ∑ e ∈ Finset.range (2 * n + 1), ∑ f ∈ Finset.range (n + 1),
        Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ
          (component (FullOpenSpace.degreePart ℂ) e (knotOpenIntegral K))
          (component (FullOpenSpace.degreePart ℂ) f Y)) := by
  refine component_seriesPairing_eq_sum _ _ n (2 * n) n fun e f h => ?_
  rcases lt_or_ge n f with hf | hf
  · rw [component_knotOpenIntegral]
    exact vertexProj_innerProduct_ofOpen_eq_zero ((component_openIntegral hA).1 e) (hY f) (by omega)
  · exact vertexProj_innerProduct_eq_zero_of_degree (component_mem e _) (hY f) (by omega)

/-- Only the wheel with two spokes sees the term of degree two of a series. -/
theorem vertexProj_innerProduct_wheel_two {e : ℕ} (he : e ≠ 2) {x : FullOpenSpace ℂ}
    (hx : x ∈ FullOpenSpace.degreePart ℂ e) :
    Space.vertexProj ℂ Empty (2 * 2)
      (FullOpenSpace.innerProduct ℂ x (FullOpenSpace.wheel ℂ 2)) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, C, hC, rfl⟩ := hx
    rw [FullOpenSpace.wheel, ← FullOpenSpace.cls_fin, ← FullOpenSpace.cls_fin]
    exact vertexProj_innerProduct_cls_eq_zero C _ (by
      simp only [Fintype.card_fin]
      omega)
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- The pairing of a knot with a series that begins with `1` begins with `1`.  If the series is
changed by a multiple of the wheel with two spokes and further terms, the pairing changes in degree
two by the weight of the Alexander polynomial. -/
theorem component_seriesPairing_of_eq_add
    (hA : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A)
    (hY : ∀ d, component _ d Y ∈ leggyPart d) (hZ : ∀ d, component _ d Z ∈ leggyPart d)
    (hY0 : component (FullOpenSpace.degreePart ℂ) 0 Y = 1)
    (hZ0 : component (FullOpenSpace.degreePart ℂ) 0 Z = 1)
    (h1 : component (FullOpenSpace.degreePart ℂ) 1 Y = component (FullOpenSpace.degreePart ℂ) 1 Z)
    {x : ℂ} (h2 : component (FullOpenSpace.degreePart ℂ) 2 Y =
      component (FullOpenSpace.degreePart ℂ) 2 Z + x • FullOpenSpace.wheel ℂ 2) :
    component (Space.degreePart ℂ) 0 (seriesPairing (knotOpenIntegral K) Y) = 1 ∧
      component (Space.degreePart ℂ) 1 (seriesPairing (knotOpenIntegral K) Y) =
        component (Space.degreePart ℂ) 1 (seriesPairing (knotOpenIntegral K) Z) ∧
      component (Space.degreePart ℂ) 2 (seriesPairing (knotOpenIntegral K) Y) =
        component (Space.degreePart ℂ) 2 (seriesPairing (knotOpenIntegral K) Z) -
          (x * ((PowerSeries.coeff 2
            (MelvinMorton.hDivExpHalfSub * LaurentPolynomial.expExpansion 1 A) : ℚ) : ℂ)) •
              Diagram.necklace.cls ℂ := by
  obtain ⟨-, hK0, r, hr, hK2⟩ := component_openIntegral hA
  simp only [component_seriesPairing_knotOpenIntegral hA hY,
    component_seriesPairing_knotOpenIntegral hA hZ]
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2 * 0 + 1 = 1 from rfl, Finset.sum_range_one, Finset.sum_range_one, hY0,
      component_knotOpenIntegral, hK0, FullOpenSpace.ofOpen_one, innerProduct_one_one]
    exact Space.vertexProj_of_mem ℂ 0 (Space.one_mem_trivalentPart ℂ)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hY0, hZ0, h1]
  · have hsum : ∀ e, ∑ f ∈ Finset.range (2 + 1), Space.vertexProj ℂ Empty (2 * 2)
        (FullOpenSpace.innerProduct ℂ (component (FullOpenSpace.degreePart ℂ) e
          (knotOpenIntegral K)) (component (FullOpenSpace.degreePart ℂ) f Y)) =
        ∑ f ∈ Finset.range (2 + 1), Space.vertexProj ℂ Empty (2 * 2)
          (FullOpenSpace.innerProduct ℂ (component (FullOpenSpace.degreePart ℂ) e
            (knotOpenIntegral K)) (component (FullOpenSpace.degreePart ℂ) f Z)) +
        x • Space.vertexProj ℂ Empty (2 * 2) (FullOpenSpace.innerProduct ℂ
          (component (FullOpenSpace.degreePart ℂ) e (knotOpenIntegral K))
            (FullOpenSpace.wheel ℂ 2)) := fun e => by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hY0, hZ0, h1, h2, map_add, map_smul,
        add_assoc]
    rw [Finset.sum_congr rfl fun e _ => hsum e, Finset.sum_add_distrib, sub_eq_add_neg]
    congr 1
    rw [Finset.sum_eq_single 2
        (fun e _ he => by rw [vertexProj_innerProduct_wheel_two he (component_mem e _), smul_zero])
        (fun h => absurd (Finset.mem_range.2 (by norm_num)) h), component_knotOpenIntegral, hK2,
      map_add, map_add, LinearMap.add_apply, map_add,
      vertexProj_innerProduct_ofOpen_eq_zero hr (wheelsPart_le_leggyPart 2
        (FullOpenSpace.wheel_mem_wheelsPart ℂ 2)) (by norm_num), add_zero, map_smul, map_smul,
      FullOpenSpace.ofOpen_wheel, LinearMap.smul_apply, innerProduct_wheel_two_wheel_two, map_smul,
      map_smul, Space.vertexProj_of_mem ℂ _ necklace_mem_trivalentPart, smul_smul, smul_smul,
      ← neg_smul]
    congr 1
    ring

/-- The weights of degree two of the trefoil and of the unknot. -/
theorem coeff_two_weights :
    PowerSeries.coeff 2 (MelvinMorton.hDivExpHalfSub * LaurentPolynomial.expExpansion 1
        (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1))) =
      PowerSeries.coeff 2 (MelvinMorton.hDivExpHalfSub * LaurentPolynomial.expExpansion 1 1) +
        1 := by
  obtain ⟨h0, h1, h2⟩ := MelvinMorton.coeff_hDivExpHalfSub_low
  rw [map_add, map_sub, map_one, LaurentPolynomial.expExpansion_T_eq_expUnit,
    LaurentPolynomial.expExpansion_T_eq_expUnit, mul_one, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [zero_add, Nat.reduceAdd, h0, h1, h2, map_add, map_sub, PowerSeries.coeff_coe_expUnit,
    PowerSeries.coeff_one]
  norm_num [h2]

/-- **The surgery formula is false for the wheeled integrals of the knot and the unknot.**  It fails
for the surgery with `p = q = 1` along the trefoil. -/
theorem not_forall_mul_seriesPairing_eq :
    ¬ ∀ (K U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
      (M : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ) (z : Space.Completed ℂ),
      U.IsUnknot → 1 ≤ p → q ≠ 0 → IsCoprime (p : ℤ) q → T.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation →
        IsValue M z →
          z * seriesPairing (wheeledIntegral ⟨U, fun _ => 0⟩)
              (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
                strutExponential (-(q : ℂ) / (2 * p))) =
            seriesPairing (wheeledIntegral ⟨K, fun _ => 0⟩)
                (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
                  strutExponential (-(q : ℂ) / (2 * p))) *
              (lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4)) := fun h => by
  have hc : IsCoprime ((1 : ℕ) : ℤ) 1 := isCoprime_one_right
  obtain ⟨T, M, hT, hM, -, z, hz⟩ :=
    integral_rationalSurgery_proved.1 Knot.rightTrefoil 1 1 le_rfl hc
  have hU : Knot.unknot.IsUnknot := Knot.Link.IsotopicB.refl _
  obtain ⟨-, h1⟩ := mul_seriesPairing_kernel_eq Knot.rightTrefoil Knot.unknot T M 1 1 z hU le_rfl
    one_ne_zero hc hT hM hz
  have h2 := h Knot.rightTrefoil Knot.unknot T M 1 1 z hU le_rfl one_ne_zero hc hT hM hz
  set c : ℂ := -((1 : ℤ) : ℂ) / (2 * ((1 : ℕ) : ℂ))
  set ℓ := lensPairing 1 * thetaExp (-(dedekindSum 1 1 : ℂ) / 4)
  have hℓ : IsUnit ℓ := (PrintedLensFactor.isUnit_lensPairing 1).mul (isUnit_thetaExp _)
  set Y := GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels 1 * strutExponential c
  set Z := GradedCompletion.exp ((-2 : ℂ) • FullOpenSpace.wheelSeries ℂ) * scaledWheels 1 *
    strutExponential c
  have hwh : ∀ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      seriesPairing (wheeledIntegral ⟨K, fun _ => 0⟩) Y =
        seriesPairing (knotOpenIntegral K) Z := fun K => by
    have hw0 : component (FullOpenSpace.degreePart ℂ) 0 (-FullOpenSpace.wheelSeries ℂ) = 0 := by
      rw [map_neg, FullOpenSpace.component_zero_wheelSeries, neg_zero]
    refine (seriesPairing_completedDiffOp_of_strutless (knotOpenIntegral_mem_strutlessSeries K)
      ⟨_, FullOpenSpace.exp_neg_wheelSeries_mem_strutlessSeries ℂ⟩
      (FullOpenSpace.component_exp_neg_wheelSeries_mem ℂ)
      (fun i => by simpa using component_seifertWheels_mem (-1) ![1] i) c).trans ?_
    rw [← mul_assoc, ← exp_add hw0 hw0 (Commute.refl _), ← neg_add, ← two_smul ℂ, ← neg_smul]
  rw [hwh, hwh] at h2
  have hK : Alexander.IsNormalizedAlexanderPolynomial Knot.rightTrefoil.toSphere.complement
      (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1)) :=
    ⟨(Knot.isAlexanderPolynomial_rightTrefoil_iff _).2 Alexander.associated_T_sub_one_add_T_neg,
      Alexander.isConwayNormalized_T_sub_one_add_T_neg⟩
  have hU1 : Alexander.IsNormalizedAlexanderPolynomial Knot.unknot.toSphere.complement 1 :=
    (Alexander.isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff 1).2 rfl
  obtain ⟨y0, y1, y2⟩ := component_wheelsKernel (-1) 1 c
  obtain ⟨z0, z1, z2⟩ := component_wheelsKernel (-2) 1 c
  have hY := component_wheelsKernel_mem (-1) 1 c
  have hZ := component_wheelsKernel_mem (-2) 1 c
  rw [neg_one_smul] at y0 y1 y2
  simp only [neg_one_smul] at hY
  have hYZ : component (FullOpenSpace.degreePart ℂ) 2 Y =
      component (FullOpenSpace.degreePart ℂ) 2 Z + (1 / 48 : ℂ) • FullOpenSpace.wheel ℂ 2 := by
    rw [y2, z2, add_assoc, ← add_smul]
    norm_num
  have hZZ : component (FullOpenSpace.degreePart ℂ) 2 Z =
      component (FullOpenSpace.degreePart ℂ) 2 Z + (0 : ℂ) • FullOpenSpace.wheel ℂ 2 := by simp
  obtain ⟨a0, a1, a2⟩ := component_seriesPairing_of_eq_add hK hY hZ y0 z0 (y1.trans z1.symm) hYZ
  obtain ⟨b0, -, -⟩ := component_seriesPairing_of_eq_add hK hZ hZ z0 z0 rfl hZZ
  obtain ⟨a0', a1', a2'⟩ :=
    component_seriesPairing_of_eq_add hU1 hY hZ y0 z0 (y1.trans z1.symm) hYZ
  obtain ⟨b0', -, -⟩ := component_seriesPairing_of_eq_add hU1 hZ hZ z0 z0 rfl hZZ
  set aK := seriesPairing (knotOpenIntegral Knot.rightTrefoil) Y
  set bK := seriesPairing (knotOpenIntegral Knot.rightTrefoil) Z
  set aU := seriesPairing (knotOpenIntegral Knot.unknot) Y
  set bU := seriesPairing (knotOpenIntegral Knot.unknot) Z
  have key : aK * bU = bK * aU := hℓ.mul_left_cancel (by
    linear_combination aU * h2 - bU * h1)
  have h3 := congrArg (component (Space.degreePart ℂ) 2) key
  simp only [component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, zero_add, Nat.reduceAdd, a0, a0', b0, b0', a1, a1', a2, a2', one_mul,
    mul_one, coeff_two_weights] at h3
  have hN : (1 / 48 : ℂ) • Diagram.necklace.cls ℂ = 0 := by
    push_cast at h3
    rw [mul_add, mul_one, add_smul] at h3
    rw [← sub_eq_zero.2 h3.symm]
    abel
  exact cls_necklace_ne_zero ℂ ((smul_eq_zero.1 hN).resolve_left (by norm_num))

end Checks.WheeledSurgeryFormula

end
