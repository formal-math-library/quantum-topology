/-
Tests of the Blanchfield pairing of a knot and of its infinite cyclic covering.
-/
import Canon.Knot.BlanchfieldPairing
import Canon.Knot.SphereSeifertMatrix.Sanity
import Canon.Lemmas.Alexander.Blanchfield.Nonsingular
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Lemmas.Knot.Blanchfield.BlanchfieldValue
import Canon.Lemmas.Knot.Blanchfield.Covering
import Canon.Lemmas.Knot.Blanchfield.SeifertMatrix
import Canon.Lemmas.Knot.Blanchfield.SurfaceIsometry
import Canon.Lemmas.Knot.GreatCircleCover
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TorusShiftModel

/-!
# Tests for the Blanchfield pairing of a knot

The covering of the complement of the great circle `x₂ = x₃ = 0` by the angle of the last two
coordinates is the covering of the linking number, with the up shift as the deck transformation
of a positive meridian and not the down shift; for every knot the covering determines this
transformation.  For such a covering every pair of classes has exactly one value, which is linear
in the first class, conjugate linear in the second, conjugated when the classes are exchanged and
nondegenerate; a Seifert matrix gives the values, and for the left trefoil they are not all zero.
On the great circle's covering:

* an arc that crosses a triangle at height `m` once, with the arc and the two edge vectors a
  positive frame, has intersection polynomial `T⁻ᵐ`;
* a loop through the middle of a triangle pairs with the edge of the triangle to the class of `1`;
* the fraction of a polynomial and a multiplier is unchanged when the first is multiplied by the
  conjugate of a factor and the second by the factor.

The data of tori stacked along a line over the complement, with the shift by one, give the class
of `1 / (T⁻¹ - 1)`, different from zero and from its negative; this class is not the value of the
pair of the loop and the edge on the great circle's covering.
-/

namespace Knot.BlanchfieldPairingTests

open scoped Manifold ContDiff
open GreatCircleCover
open CategoryTheory Simplicial Opposite AlgebraicTopology LaurentPolynomial Metric Real

noncomputable section

theorem isLinkingNumberCovering_greatCircle :
    IsLinkingNumberCovering SphereTube.greatCircle coverMap deck := by
  refine ⟨⟨AddCircle.isCoveringMap_pullback_fst turnMap, AddCircle.pullback_fst_surjective turnMap,
    pathConnectedSpace_cover, AddCircle.pullback_fst_eq_iff turnMap,
    fun _ _ h => AddCircle.eq_zero_of_pullbackShift_zpow_apply_eq one_ne_zero turnMap h⟩,
    lift_knot_end⟩

/-- A meridian of a positive tube lifts to a path ending one covering transformation further. -/
theorem lift_meridian {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {E : Type} [TopologicalSpace E] {p : E → K.complement} {t : E ≃ₜ E}
    (hp : IsLinkingNumberCovering K p t) (T : Tube K)
    (hT : 0 < Tube.frameDet (fun x => (T 0 x : EuclideanSpace ℝ (Fin 4))) (0, 0))
    (γ : ℝ → E) (hγ : Continuous γ)
    (hγm : ∀ s : ℝ, (p (γ s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (s * Complex.I))) :
    γ (2 * π) = t (γ 0) := by
  have h := hp.2 (T.meridianPair 0) (fun s => Tube.meridianPair_zero T 0 s) γ hγ hγm
  rw [Tube.sphereLinkingNumber_meridianPair_of_frameDet_pos T 0 hT, zpow_one] at h
  exact h

/-- The deck transformation of a negative meridian is not admitted. -/
theorem not_isLinkingNumberCovering_symm :
    ¬IsLinkingNumberCovering SphereTube.greatCircle coverMap deck.symm := by
  intro h
  obtain ⟨L, γ, hL, hγ, hp, h1⟩ := exists_lift_meridian
  have hfwd := lift_knot_end L hL γ hγ hp
  have hbwd := h.2 L hL γ hγ hp
  rw [h1, zpow_one] at hfwd hbwd
  refine deck_sq_apply_ne (γ 0) ?_
  have h4 : deck.symm (γ 0) = deck (γ 0) := hbwd.symm.trans hfwd
  rw [zpow_two, Homeomorph.mul_apply, ← h4, Homeomorph.apply_symm_apply]

/-- **The transformation is determined by the covering.** -/
theorem eq_of_isLinkingNumberCovering {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {E : Type} [TopologicalSpace E] {p : E → K.complement} {t t' : E ≃ₜ E}
    (h : IsLinkingNumberCovering K p t) (h' : IsLinkingNumberCovering K p t') : t' = t := by
  obtain ⟨T, -, hT, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere
    K isOpen_univ (Set.subset_univ _)
  have hframe := (Tube.preservesOrientation_sphere_iff T).1 hT 0 (0, 0)
  have hmem : ∀ s : ℝ, T 0 (0, Complex.exp (s * Complex.I)) ∈ K.complement := fun s =>
    (Link.mem_complement _ _).2 fun i u hu => T.apply_notMem_range 0 0
      (Complex.exp_ne_zero (s * Complex.I)) ⟨u, by rw [← hu, Fin.fin_one_eq_zero i]⟩
  let m : C(ℝ, K.complement) :=
    ⟨fun s => ⟨T 0 (0, Complex.exp (s * Complex.I)), hmem s⟩,
      Continuous.subtype_mk ((T.contMDiff 0).continuous.comp (by fun_prop)) _⟩
  obtain ⟨hcov, hsurj, hconn, horbit, hfree⟩ := h.1
  obtain ⟨e, he⟩ := hsurj (m 0)
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible _
  obtain ⟨γ, ⟨-, hγ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts m 0 e he
  have hγs : ∀ s : ℝ, (p (γ s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (s * Complex.I)) := fun s => congrArg Subtype.val (congrFun hγ s)
  have h1 := lift_meridian h T hframe γ γ.continuous hγs
  have h2 := lift_meridian h' T hframe γ γ.continuous hγs
  have hover : ∀ x, p (t' x) = p x := fun x =>
    ((h'.1.2.2.2.1 x (t' x)).2 ⟨1, by rw [zpow_one]⟩).symm
  obtain ⟨n, hn⟩ := hcov.exists_zpow_eq_of_comp_eq horbit t'.continuous hover
  have h3 : (t ^ (n - 1)) (t (γ 0)) = t (γ 0) := by
    rw [← Homeomorph.mul_apply, ← zpow_add_one, sub_add_cancel, ← congrFun hn (γ 0), ← h2, ← h1]
  have h4 := hfree _ _ h3
  ext x
  rw [congrFun hn x, show n = 1 by omega, zpow_one]

variable {E : Type} [TopologicalSpace E]

/-- Two simplices which are linear in the coordinates of `g` at a point have the velocities of
those coordinates. -/
theorem fderiv_simplexInCoordinates {m : ℕ} (p : E → EuclideanSpace ℝ (Fin 4))
    (σ : C(stdSimplex ℝ (Fin (m + 1)), E)) (g : (Fin m → ℝ) → EuclideanSpace ℝ (Fin 4))
    (hg : ∀ (x : stdSimplex ℝ (Fin (m + 1))), p (σ x) = g (Fin.tail x.1))
    (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) (hx' : ∑ i, x i < 1) :
    fderiv ℝ (simplexInCoordinates p ((TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋m⦌)).symm σ)) x =
      fderiv ℝ g x :=
  fderiv_eq_of_eqOn_openSimplex (fun y hy hy' => by
    rw [simplexInCoordinates, dif_pos (cons_mem_stdSimplex hy hy'), Equiv.apply_symm_apply, hg]
    simp) hx hx'

/-- The arc meets only the translate by `-m` of the triangle at height `m`, in the centres. -/
theorem translateMeetings_crossing (m : ℤ) :
    translateMeetings deck ((TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌)).symm crossingArc)
        ((TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋2⦌)).symm (crossingTriangle m)) =
      {(-m, edgeCentre, triangleCentre)} := by
  ext ⟨k, x, y⟩
  simp only [translateMeetings, Set.mem_ofPred_eq, Equiv.apply_symm_apply, Set.mem_singleton_iff,
    Prod.mk.injEq]
  exact crossingArc_eq_translate_iff m k x y

theorem crossingDet_crossing (m : ℤ) :
    crossingDet coverVec ((TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌)).symm crossingArc)
        ((TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋2⦌)).symm (crossingTriangle m))
        edgeCentre triangleCentre = π / 32 := by
  have hte : Fin.tail edgeCentre.1 = fun _ => 1 / 2 := rfl
  have htt : Fin.tail triangleCentre.1 = fun _ => 1 / 3 := rfl
  rw [crossingDet, fderiv_simplexInCoordinates _ _ _ coverVec_crossingArc _ (by simp [hte])
      (by norm_num [hte]),
    fderiv_simplexInCoordinates _ _ _ (coverVec_crossingTriangle m) _ (by simp [htt])
      (by norm_num [htt, Fin.sum_univ_two]),
    Equiv.apply_symm_apply, coverVec_crossingArc, hte, htt, fderiv_arcCoord,
    fderiv_triangleCoord.1, fderiv_triangleCoord.2, Matrix.det_succ_row_zero]
  simp [arcCoord, Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  ring

/-- **One positive crossing.**  The arc through `(0, 0, 1, 0)` crosses the triangle at height `m`
once, positively, in its translate by `t⁻ᵐ`: the intersection polynomial is `T⁻ᵐ`. -/
theorem intersectionPolynomial_crossing (m : ℤ) :
    intersectionPolynomial coverVec deck
        (Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌)).symm crossingArc) 1)
        (Finsupp.single
          ((TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋2⦌)).symm (crossingTriangle m)) 1) =
      T (-m) := by
  rw [intersectionPolynomial, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), translateMeetings_crossing, finsum_mem_singleton,
    crossingDet_crossing, sign_pos (by positivity)]
  simp

/-- **Multiplicities multiply.**  Twice the arc and minus three times the triangle cross `-6`
times. -/
theorem intersectionPolynomial_crossing_smul :
    intersectionPolynomial coverVec deck
        (Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌)).symm crossingArc) 2)
        (Finsupp.single
          ((TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋2⦌)).symm (crossingTriangle 0)) (-3)) =
      C (-6 : ℤ) := by
  rw [intersectionPolynomial, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), translateMeetings_crossing, finsum_mem_singleton,
    crossingDet_crossing, sign_pos (by positivity)]
  simp

theorem translateMeetings_returnSimplex :
    translateMeetings deck returnSimplex triangleSimplex = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  have h := congrArg Subtype.val hz
  simp only [returnSimplex, triangleSimplex, Equiv.apply_symm_apply] at h
  rw [deck_zpow_apply] at h
  have hpt := congrArg Prod.fst h
  exact coverVec_returnArc_ne z.2.1 0 z.2.2
    (congrArg (fun q : SphereTube.greatCircle.complement => (q.1 : EuclideanSpace ℝ (Fin 4))) hpt)

theorem intersectionPolynomial_crossingLoop :
    intersectionPolynomial coverVec deck crossingLoop (Finsupp.single triangleSimplex 1) = 1 := by
  have hne : arcSimplex ≠ returnSimplex := by
    intro h
    have h' := DFunLike.congr_fun
      ((TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌)).symm.injective h) edgeCentre
    exact coverVec_returnArc_ne edgeCentre 0 triangleCentre (by
      rw [← h', coverVec_crossingArc, coverVec_crossingTriangle]
      simp [arcCoord, triangleCoord, edgeCentre, triangleCentre, Fin.tail])
  have hm : intersectionPolynomial coverVec deck (Finsupp.single arcSimplex 1)
      (Finsupp.single triangleSimplex 1) = T (-(0 : ℤ)) := intersectionPolynomial_crossing 0
  rw [intersectionPolynomial, Finsupp.sum_single_index (by simp)] at hm
  classical
  rw [intersectionPolynomial, Finsupp.sum_of_support_subset _
    (s := {arcSimplex, returnSimplex}) (fun σ hσ => by
      rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h | h <;>
        simp [Finset.mem_of_subset Finsupp.support_single_subset h |> Finset.mem_singleton.1])
    _ (fun σ _ => by simp), Finset.sum_pair hne]
  have h1 : crossingLoop arcSimplex = 1 := by simp [crossingLoop, hne]
  have h2 : crossingLoop returnSimplex = 1 := by simp [crossingLoop, hne.symm]
  rw [h1, h2, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    translateMeetings_returnSimplex,
    finsum_mem_empty, add_zero]
  simpa using hm

theorem inGeneralPosition_crossingLoop :
    InGeneralPosition coverVec deck crossingLoop (Finsupp.single triangleSimplex 1) := by
  have hτ : ∀ τ ∈ (Finsupp.single triangleSimplex (1 : ℤ)).support, τ = triangleSimplex :=
    fun τ hτ => Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
  have hσ : ∀ σ ∈ crossingLoop.support, σ = arcSimplex ∨ σ = returnSimplex := fun σ hσ => by
    classical
    rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h | h
    · exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
    · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
  refine ⟨fun σ h => ?_, fun τ h => ?_, fun σ h τ h' => ?_⟩
  · rcases hσ σ h with rfl | rfl
    · simpa [arcSimplex] using isSmoothOnSimplex_crossingArc
    · simpa [returnSimplex] using isSmoothOnSimplex_returnArc
  · rw [hτ τ h]
    simpa [triangleSimplex] using isSmoothOnSimplex_crossingTriangle 0
  · rw [hτ τ h']
    rcases hσ σ h with rfl | rfl
    · rw [arcSimplex, triangleSimplex, translateMeetings_crossing]
      refine ⟨Set.finite_singleton _, ?_⟩
      rintro _ rfl
      exact ⟨fun i => by norm_num [edgeCentre], fun i => by norm_num [triangleCentre],
        (crossingDet_crossing 0).trans_ne (by positivity)⟩
    · rw [translateMeetings_returnSimplex]
      exact ⟨Set.finite_empty, fun z hz => hz.elim⟩

theorem polynomialTranslate_one (β : singularChain Cover 1) :
    polynomialTranslate deck 1 β = β := by
  simp only [polynomialTranslate, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp), one_smul, zpow_zero]
  have h : TopCat.toSSet.map (TopCat.ofHom ((1 : Cover ≃ₜ Cover) : C(Cover, Cover))) =
      𝟙 (TopCat.toSSet.obj (TopCat.of Cover)) := TopCat.toSSet.map_id _
  rw [h]
  exact Finsupp.mapDomain_id

/-- **The variable acts by the forward deck transformation**, on a single simplex. -/
theorem polynomialTranslate_T :
    polynomialTranslate deck (T 1) (Finsupp.single arcSimplex 1) =
      Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of Cover) (op ⦋1⦌)).symm
        ((deck : C(Cover, Cover)).comp crossingArc)) 1 := by
  simp only [polynomialTranslate, T, AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp), one_smul, zpow_one, Finsupp.mapDomain_single]
  rfl

/-- **A value of the pairing.**  A loop that crosses the triangle once positively, in its own
sheet, pairs to the class of `1` with the edge of the triangle. -/
theorem isBlanchfieldValue_crossingLoop :
    IsBlanchfieldValue isLinkingNumberCovering_greatCircle
      (cycleClass ℤ (singularChainComplexB ℤ Cover) 1
        ((singularChainLinearEquivFinsupp ℤ Cover 1).symm crossingLoop))
      (cycleClass ℤ (singularChainComplexB ℤ Cover) 1
        ((singularChainLinearEquivFinsupp ℤ Cover 1).symm edgeLoop))
      (Submodule.Quotient.mk 1) := by
  refine ⟨crossingLoop, edgeLoop, 1, Finsupp.single triangleSimplex 1,
    singularChainBoundary_crossingLoop, rfl, singularChainBoundary_singularChainBoundary 0 _, rfl,
    disjoint_crossingLoop_edgeLoop, one_ne_zero, (polynomialTranslate_one _).symm,
    inGeneralPosition_crossingLoop, ?_⟩
  show _ = pairingFraction (intersectionPolynomial coverVec deck crossingLoop
    (Finsupp.single triangleSimplex 1)) 1
  rw [intersectionPolynomial_crossingLoop, pairingFraction]
  simp

/-- **The multiplier is conjugated.**  Multiplying the intersection polynomial by `f̄` and the
multiplier by `f` does not change the value. -/
theorem pairingFraction_mul (P Δ f : ℤ[T;T⁻¹]) (hf : f ≠ 0) :
    pairingFraction (invert f * P) (f * Δ) = pairingFraction P Δ := by
  have h : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert f) ≠ 0 := by
    simpa using hf
  rw [pairingFraction, pairingFraction, map_mul, map_mul, map_mul, mul_div_mul_left _ _ h]

/-- A polynomial over the multiplier `1` has value zero. -/
theorem pairingFraction_one (P : ℤ[T;T⁻¹]) : pairingFraction P 1 = 0 := by
  rw [pairingFraction, Submodule.Quotient.mk_eq_zero]
  exact ⟨P, by simp⟩

/-- The stacked tori over the complement, read in space. -/
abbrev stackVec (e : TorusShiftModel.Stack) : EuclideanSpace ℝ (Fin 4) :=
  ((TorusShiftModel.toComplement e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4))

open TorusShiftModel in
theorem translateMeetings_lowSimplex :
    translateMeetings shift alphaSimplex lowSimplex = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  simp only [translateMeetings, alphaSimplex, lowSimplex, Set.mem_ofPred_eq,
    Equiv.apply_symm_apply] at hz
  exact alphaArc_eq_translate_low _ _ _ hz

open TorusShiftModel in
theorem translateMeetings_highSimplex :
    translateMeetings shift alphaSimplex highSimplex = {(0, loopMid, highMid)} := by
  ext ⟨k, x, y⟩
  simp only [translateMeetings, alphaSimplex, highSimplex, Set.mem_ofPred_eq,
    Equiv.apply_symm_apply, Set.mem_singleton_iff, Prod.mk.injEq]
  exact alphaArc_eq_translate_high_iff k x y

open TorusShiftModel in
theorem crossingDet_stack_neg :
    crossingDet stackVec alphaSimplex highSimplex loopMid highMid < 0 := by
  have hte : Fin.tail loopMid.1 = fun _ => 1 / 2 := rfl
  have htt : Fin.tail highMid.1 = ![1 / 6, 1 / 3] := rfl
  rw [crossingDet, alphaSimplex, highSimplex,
    fderiv_simplexInCoordinates stackVec alphaArc alphaCoord point_alphaArc _ (by simp [hte])
      (by norm_num [hte]),
    fderiv_simplexInCoordinates stackVec highTriangle highCoord point_highTriangle _
      (by simp [htt, Fin.forall_fin_two]) (by norm_num [htt, Fin.sum_univ_two]),
    Equiv.apply_symm_apply, show stackVec (alphaArc loopMid) = alphaCoord (Fin.tail loopMid.1)
      from point_alphaArc loopMid, hte, htt, fderiv_alphaCoord, fderiv_highCoord.1,
    fderiv_highCoord.2, Matrix.det_succ_row_zero]
  simp [alphaCoord, torusCoord, Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove,
    Matrix.submatrix]
  have h1 : 0 < radius₁ (1 / 3) := by
    refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by norm_num) ?_) two_pos
    linarith [Real.pi_gt_three]
  have h2 := radius₂_pos (1 / 3)
  have hc : 0 < Real.cos (1 / 3) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  field_simp
  nlinarith [pow_pos h1 2, pow_pos h2 2]

open TorusShiftModel in
theorem lowSimplex_ne_highSimplex : lowSimplex ≠ highSimplex := by
  intro h
  have h' := congrArg (translateMeetings shift alphaSimplex) h
  rw [translateMeetings_lowSimplex, translateMeetings_highSimplex] at h'
  exact Set.singleton_ne_empty _ h'.symm

open TorusShiftModel in
/-- The crossing loop meets the annulus once, positively, in its own sheet. -/
theorem intersectionPolynomial_stack :
    intersectionPolynomial stackVec shift alphaLoop annulus = 1 := by
  classical
  have hne := lowSimplex_ne_highSimplex
  rw [intersectionPolynomial, alphaLoop, Finsupp.sum_single_index (by simp),
    Finsupp.sum_of_support_subset _ (s := {lowSimplex, highSimplex}) (fun τ hτ => by
      rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h | h <;>
        simp [Finset.mem_of_subset Finsupp.support_single_subset h |> Finset.mem_singleton.1])
    _ (fun τ _ => by simp), Finset.sum_pair hne, translateMeetings_lowSimplex,
    translateMeetings_highSimplex, finsum_mem_empty, finsum_mem_singleton,
    sign_neg crossingDet_stack_neg]
  simp [annulus, hne]

open TorusShiftModel in
theorem inGeneralPosition_stack : InGeneralPosition stackVec shift alphaLoop annulus := by
  classical
  have hσ : ∀ σ ∈ alphaLoop.support, σ = alphaSimplex := fun σ hσ =>
    Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)
  have hτ : ∀ τ ∈ annulus.support, τ = lowSimplex ∨ τ = highSimplex := fun τ hτ => by
    rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h | h
    · exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
    · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
  refine ⟨fun σ h => ?_, fun τ h => ?_, fun σ h τ h' => ?_⟩
  · rw [hσ σ h]
    simp only [alphaSimplex, Equiv.apply_symm_apply]
    exact isSmoothOnSimplex_coordSimplex _ _ _ _ _ _ contDiff_const contDiff_const (by fun_prop)
  · rcases hτ τ h with rfl | rfl <;> simp only [lowSimplex, highSimplex, Equiv.apply_symm_apply] <;>
      exact isSmoothOnSimplex_coordSimplex _ _ _ _ _ _ (by fun_prop) (by fun_prop) contDiff_const
  · rw [hσ σ h]
    rcases hτ τ h' with rfl | rfl
    · rw [translateMeetings_lowSimplex]
      exact ⟨Set.finite_empty, fun z hz => hz.elim⟩
    · rw [translateMeetings_highSimplex]
      refine ⟨Set.finite_singleton _, ?_⟩
      rintro _ rfl
      exact ⟨fun i => by norm_num [loopMid, edgeCentre],
        fun i => by fin_cases i <;> norm_num [highMid, cons_two],
        crossingDet_stack_neg.ne⟩

open TorusShiftModel in
theorem polynomialTranslate_stack :
    polynomialTranslate shift (T 1 - 1) betaLoop = singularChainBoundary Stack 2 annulus := by
  have hid : Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom
      ((shift ^ (0 : ℤ) : Stack ≃ₜ Stack) : C(Stack, Stack)))).app (op ⦋1⦌)) betaLoop =
      betaLoop := by
    rw [zpow_zero]
    have h : TopCat.toSSet.map (TopCat.ofHom ((1 : Stack ≃ₜ Stack) : C(Stack, Stack))) =
        𝟙 (TopCat.toSSet.obj (TopCat.of Stack)) := TopCat.toSSet.map_id _
    rw [h]
    exact Finsupp.mapDomain_id
  have hco : (T 1 - 1 : ℤ[T;T⁻¹]).coeff = Finsupp.single 1 1 - Finsupp.single 0 1 := by
    simp [T, AddMonoidAlgebra.one_def, -single_eq_C_mul_T]
  rw [polynomialTranslate, hco, Finsupp.sum_sub_index (fun k a b => sub_smul a b _),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_smul, one_smul,
    hid, singularChainBoundary_annulus, zpow_one, betaLoop, betaSimplex, Finsupp.mapDomain_single]
  rfl

open TorusShiftModel in
theorem disjoint_stack :
    ∀ σ ∈ alphaLoop.support, ∀ ρ ∈ betaLoop.support,
      Disjoint (toComplement '' Set.range (TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋1⦌) σ))
        (toComplement '' Set.range (TopCat.toSSetObjEquiv (TopCat.of Stack) (op ⦋1⦌) ρ)) := by
  intro σ hσ ρ hρ
  obtain rfl : σ = alphaSimplex := Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)
  obtain rfl : ρ = betaSimplex := Finset.mem_singleton.1 (Finsupp.support_single_subset hρ)
  simp only [alphaSimplex, betaSimplex, Equiv.apply_symm_apply]
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, h⟩
  have h0 := congrArg (fun q : SphereTube.greatCircle.complement =>
    (q.1 : EuclideanSpace ℝ (Fin 4)) 0) h
  simp [toComplement, point, alphaArc, betaArc, coordSimplex, radius₁, wind] at h0
  linarith [Real.sin_pos_of_pos_of_lt_pi (show (0 : ℝ) < 3⁻¹ by norm_num)
    (by linarith [Real.pi_gt_three])]

/-- The value on the stacked tori. -/
abbrev stackValue : FractionRing ℤ[T;T⁻¹] ⧸
    LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
  Submodule.Quotient.mk (1 / algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert (T 1 - 1)))

theorem invert_T_sub_one_ne_zero : invert (T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 0) h
  simp [T, AddMonoidAlgebra.one_def, -single_eq_C_mul_T] at this

open TorusShiftModel in
/-- **A fraction different from zero.**  The crossing loop meets the annulus, which bounds the
translate less itself of the loop of the torus, once: the data give the class of
`1 / (T⁻¹ - 1)`. -/
theorem pairingFraction_stack :
    pairingFraction (intersectionPolynomial stackVec shift alphaLoop annulus) (T 1 - 1) =
      Submodule.Quotient.mk
        (1 / algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert (T 1 - 1))) := by
  rw [intersectionPolynomial_stack, pairingFraction, map_one]

/-- No nonzero multiple of the value on the stacked tori is zero. -/
theorem zsmul_stackValue_ne_zero {n : ℤ} (hn : n ≠ 0) : n • stackValue ≠ 0 := by
  rw [stackValue, ← Submodule.Quotient.mk_smul, Ne, Submodule.Quotient.mk_eq_zero]
  rintro ⟨f, hf⟩
  rw [Algebra.linearMap_apply, zsmul_eq_mul, mul_one_div,
    eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 invert_T_sub_one_ne_zero),
    ← map_mul,
    ← map_intCast (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))] at hf
  have := congrArg (eval₂ (RingHom.id ℤ) 1) (IsFractionRing.injective _ _ hf)
  simp at this
  exact hn this.symm

/-- The value on the stacked tori is neither zero nor its negative. -/
theorem stackValue_ne_zero_and_ne_neg : stackValue ≠ 0 ∧ stackValue ≠ -stackValue := by
  refine ⟨by simpa using zsmul_stackValue_ne_zero one_ne_zero, fun h => ?_⟩
  refine zsmul_stackValue_ne_zero two_ne_zero ?_
  rw [two_zsmul]
  nth_rw 2 [h]
  exact add_neg_cancel _

/-! ### The value on the homology of the covering of a knot complement -/

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {X : Type}
  [TopologicalSpace X] {p : X → K.complement} {s : X ≃ₜ X}

/-- **The value is well defined.**  Each pair of classes has exactly one value. -/
theorem existsUnique_value (h : IsLinkingNumberCovering K p s) (a b : (s.DeckHomology h.1)) :
    ∃! q, IsBlanchfieldValue h a b q :=
  existsUnique_isBlanchfieldValue h h.isTorsion_deckHomology a b

/-- **Failure.**  The loop through the middle of the triangle and the edge of the triangle have
the value `0`, the class of `1`, so not the class of `1 / (T⁻¹ - 1)`. -/
theorem not_isBlanchfieldValue_crossingLoop :
    ¬IsBlanchfieldValue isLinkingNumberCovering_greatCircle
      (cycleClass ℤ (singularChainComplexB ℤ Cover) 1
        ((singularChainLinearEquivFinsupp ℤ Cover 1).symm crossingLoop))
      (cycleClass ℤ (singularChainComplexB ℤ Cover) 1
        ((singularChainLinearEquivFinsupp ℤ Cover 1).symm edgeLoop))
      stackValue := by
  intro h
  have e := (existsUnique_value isLinkingNumberCovering_greatCircle _ _).unique h
    isBlanchfieldValue_crossingLoop
  exact stackValue_ne_zero_and_ne_neg.1 (e.trans ((Submodule.Quotient.mk_eq_zero _).2
    ⟨1, by simp⟩))

/-- **Sesquilinearity.**  The value is linear in the first class and conjugate linear in the
second. -/
theorem value_sesquilinear (h : IsLinkingNumberCovering K p s) {a a' b : (s.DeckHomology h.1)}
    {q q'} (ha : IsBlanchfieldValue h a b q) (ha' : IsBlanchfieldValue h a' b q')
    (f : ℤ[T;T⁻¹]) :
    IsBlanchfieldValue h (a + a') b (q + q') ∧ IsBlanchfieldValue h (f • a) b (f • q) ∧
      IsBlanchfieldValue h a (f • b) (invert f • q) := by
  have htor := h.isTorsion_deckHomology
  refine ⟨IsBlanchfieldValue.add h htor ha ha', IsBlanchfieldValue.smul h htor ha f, ?_⟩
  obtain ⟨P, Δ, hΔ, hab, hba⟩ := IsBlanchfieldValue.exists_conj h htor a b
  have hswap := IsBlanchfieldValue.smul h htor hba f
  rw [← Knot.pairingFraction_mul] at hswap
  have hΔ' : invert Δ ≠ 0 := (map_ne_zero_iff _ invert.injective).2 hΔ
  have hfb := IsBlanchfieldValue.swap h htor hΔ' hswap
  rwa [map_mul, involutive_invert P, involutive_invert Δ, Knot.pairingFraction_mul,
    ← (existsUnique_value h a b).unique ha hab] at hfb

/-- **Hermitian symmetry.**  If the classes `a`, `b` have the value of `f / ḡ`, then `b`, `a`
have that of `f̄ / g`. -/
theorem value_hermitian (h : IsLinkingNumberCovering K p s) {a b : (s.DeckHomology h.1)}
    {f g : ℤ[T;T⁻¹]} (hg : g ≠ 0) (hv : IsBlanchfieldValue h a b (pairingFraction f g)) :
    IsBlanchfieldValue h b a (pairingFraction (invert f) (invert g)) :=
  IsBlanchfieldValue.swap h h.isTorsion_deckHomology hg hv

/-- **The values of a Seifert matrix** `V` are the classes of `(T - 1) xᵀ (V - T Vᵀ)⁻¹ ȳ`. -/
theorem value_seifertMatrix (h : IsLinkingNumberCovering K p s) {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℤ} (hV : IsSphereSeifertMatrix K V) :
    ∃ φ : V.seifertModule ≃ₗ[ℤ[T;T⁻¹]] (s.DeckHomology h.1), ∀ x y q,
      IsBlanchfieldValue h (φ (Submodule.Quotient.mk x)) (φ (Submodule.Quotient.mk y)) q ↔
        q = V.blanchfieldValue x y :=
  h.exists_seifertModule_equiv_isBlanchfieldValue hV

/-- **Nondegeneracy.**  Only the zero class has the value zero with every class. -/
theorem eq_zero_of_forall_value_zero (h : IsLinkingNumberCovering K p s) {b : (s.DeckHomology h.1)}
    (hb : ∀ a, IsBlanchfieldValue h a b 0) : b = 0 := by
  obtain ⟨Bl, hBl⟩ := exists_sesquilinear_blanchfieldValue h h.isTorsion_deckHomology
  obtain ⟨n, V, hV⟩ := exists_isSphereSeifertMatrix_of_knot K
  obtain ⟨φ, hφ⟩ := h.exists_seifertModule_equiv_isBlanchfieldValue hV
  refine (Alexander.bijective_of_eq_blanchfieldValue hV.isUnit_det_sub_transpose φ Bl
    fun x y => (hφ y x _).1 ((hBl _ _ _).2 rfl)).injective ?_
  rw [map_zero]
  exact LinearMap.ext fun a => ((hBl b a 0).1 (hb a)).symm

/-- **Example.**  On the infinite cyclic covering of the left trefoil some pair of classes has a
value different from zero. -/
theorem exists_value_ne_zero_leftTrefoil :
    ∃ (X : Type) (_ : TopologicalSpace X) (p : X → leftTrefoil.toSphere.complement) (s : X ≃ₜ X)
      (h : IsLinkingNumberCovering leftTrefoil.toSphere p s)
      (a b : (s.DeckHomology h.1)) (q : FractionRing ℤ[T;T⁻¹] ⧸
        LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))),
      IsBlanchfieldValue h a b q ∧ q ≠ 0 := by
  obtain ⟨X, _, p, s, h⟩ := exists_isLinkingNumberCovering leftTrefoil.toSphere
  refine ⟨X, inferInstance, p, s, h, ?_⟩
  by_contra hne
  push Not at hne
  have hzero : ∀ b : (s.DeckHomology h.1), b = 0 := fun b =>
    eq_zero_of_forall_value_zero h fun a => by
      obtain ⟨q, hq, -⟩ := existsUnique_value h a b
      rwa [hne a b q hq] at hq
  obtain ⟨n, V, hV⟩ := exists_isSphereSeifertMatrix_of_knot leftTrefoil.toSphere
  obtain ⟨φ, -⟩ := value_seifertMatrix h hV
  -- the relations fill the module, so their determinant is a unit
  have hM : IsUnit ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
    intro y
    obtain ⟨x, hx⟩ : y ∈ LinearMap.range
        (Matrix.mulVecLin ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C)) :=
      (Submodule.Quotient.mk_eq_zero _).1 (φ.injective ((hzero _).trans (map_zero φ).symm))
    exact ⟨x, hx⟩
  -- but it vanishes at `T = 4` modulo `13`
  obtain ⟨u, hu⟩ : ∃ u : (ZMod 13)ˣ, (u : ZMod 13) = 2 ∧ ((u⁻¹ : (ZMod 13)ˣ) : ZMod 13) = 7 :=
    ⟨⟨2, 7, by decide, by decide⟩, rfl, rfl⟩
  have h2 := congrArg (eval₂ (Int.castRingHom (ZMod 13)) u) hV.det_seifert_leftTrefoil.1
  rw [RingHom.map_det] at h2
  have h4 := hM.map (eval₂ (Int.castRingHom (ZMod 13)) (u * u))
  rw [RingHom.map_det] at h4
  have hrel : (eval₂ (Int.castRingHom (ZMod 13)) u).mapMatrix
        ((T 1 : ℤ[T;T⁻¹]) • V.map C - (T (-1) : ℤ[T;T⁻¹]) • V.transpose.map C) =
      (7 : ZMod 13) • (eval₂ (Int.castRingHom (ZMod 13)) (u * u)).mapMatrix
        ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C) := by
    ext i j
    simp [hu.1, hu.2, mul_sub, ← mul_assoc]
    rw [show (7 : ZMod 13) * (V i j : ZMod 13) * 2 * 2 = (7 * 2 * 2 : ZMod 13) * (V i j : ZMod 13)
      by ring, show (7 * 2 * 2 : ZMod 13) = 2 from rfl]
    ring
  simp only [hrel, Matrix.det_smul, map_add, map_sub, map_one, eval₂_T] at h2
  rw [show ((u ^ (2 : ℤ) : (ZMod 13)ˣ) : ZMod 13) - 1 +
    ((u ^ (-2 : ℤ) : (ZMod 13)ˣ) : ZMod 13) = 0 by
      simp [hu.1, hu.2, zpow_neg]; rfl] at h2
  simp only [map_sub] at h4
  have h70 : (7 : ZMod 13) ≠ 0 := by decide
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rcases mul_eq_zero.1 h2 with h7 | h0
  · exact pow_ne_zero _ h70 h7
  · exact h4.ne_zero h0

end

end Knot.BlanchfieldPairingTests
