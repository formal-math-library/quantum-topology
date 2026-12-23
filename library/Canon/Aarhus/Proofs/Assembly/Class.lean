import Canon.Aarhus.Integral
import Canon.Aarhus.Proofs.FramingLift
import Canon.Aarhus.Proofs.Gaussianity.Main
import Canon.Aarhus.Proofs.IntegralTruncated
import Canon.Aarhus.Proofs.Truncation
import Canon.Lemmas.Inertia.Nondegenerate
import Canon.Lemmas.Jacobi.GlueLegCount
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts

/-!
# The formal Gaussian integral and the classes of Le, Murakami and Ohtsuki

When the closure of a string link `T` is, on the reduced chord diagrams, the final integral of the
Morse link `L`, and `σ Ž(T)` is Gaussian, then `[ι_n Ž(L)]` is `det(-Λ)^n` times the class of the
prenormalised integral. With the two unknots, `Ω_n(L)` is `|det Λ|^n` times the class of the
Århus integral.

## Main results

* `Aarhus.neg_one_pow_negInertia_mul_det`: the sign of a determinant.
* `Aarhus.component_zero_preIntegral`: the term of degree zero.
* `Aarhus.iotaClass_modifiedIntegral_eq_sum`, `Aarhus.iotaClass_modifiedIntegral_eq`: the class of
  `Ž(L)`.
* `Aarhus.omega_eq_smul`: the class `Ω_n(L)`.
-/

open scoped Manifold

noncomputable section

namespace Jacobi

variable {K : Type} [Field K] [CharZero K] {p : ℕ}

/-- The empty diagram pairs to the empty graph. -/
theorem strutPairing_empty (A : Matrix (Colour p) (Colour p) K) : strutPairing A 1 = 1 := by
  have h1 : (1 : TangleSpace K (colourKinds p)) =
      TangleSpace.of K (colourKinds p) (TangleDiagram.empty (Colour p)) := rfl
  rw [h1, strutPairing, TangleSpace.lift_of]
  unfold glueThroughStruts
  have : IsEmpty (TangleDiagram.empty (Colour p)).L := (inferInstance : IsEmpty Empty)
  have : IsEmpty (TangleDiagram.empty (Colour p)).V := (inferInstance : IsEmpty Empty)
  have hc : Fintype.card (TangleDiagram.empty (Colour p)).L / 2 = 0 := by
    simp [Fintype.card_eq_zero]
  have hK : IsEmpty (Fin (Fintype.card (TangleDiagram.empty (Colour p)).L / 2)) := by
    rw [hc]; infer_instance
  let e₀ : Fin (Fintype.card (TangleDiagram.empty (Colour p)).L / 2) × Bool ≃
      (TangleDiagram.empty (Colour p)).L := Equiv.equivOfIsEmpty _ _
  rw [LinearMap.smul_apply, LinearMap.sum_apply,
    Fintype.sum_eq_single e₀ fun e he => absurd (Equiv.ext fun x => isEmptyElim x) he,
    LinearMap.smul_apply, LinearMap.comp_apply, Space.relabelLegs_cls, joinEnds,
    LinearMap.comp_apply, Space.contract_cls,
    Diagram.glueLoops_eq_zero_of_glueProper fun l => isEmptyElim l, pow_zero, one_smul,
    Space.relabelLegs_cls]
  have hs : ((-2 : K)⁻¹ ^ (Fintype.card (TangleDiagram.empty (Colour p)).L / 2) /
      (Fintype.card (TangleDiagram.empty (Colour p)).L / 2).factorial) = 1 := by simp
  rw [Finset.prod_of_isEmpty, one_smul, hs, one_smul, Space.one_def, Diagram.cls_eq_of _ (Equiv.equivOfIsEmpty _ (Fin 0)),
    Diagram.cls_fin]
  exact congrArg _ (Diagram.eq_of_isEmpty _ _)

/-- A series whose perturbation begins with the empty diagram has an integral that begins with the
empty graph. -/
theorem component_zero_gaussianIntegral {Λ : Matrix (Colour p) (Colour p) K}
    {G : GradedCompletion (TangleSpace.degreePart K (colourKinds p))}
    (h : GradedCompletion.component _ 0 (gaussianPerturbation Λ G) = 1) :
    GradedCompletion.component _ 0 (gaussianIntegral Λ G) = 1 := by
  refine (PowerSeries.coeff_mk 0 fun n => Space.vertexProj K Empty (2 * n)
    (∑ d ∈ Finset.range (4 * n + 1),
      strutPairing Λ⁻¹ (GradedCompletion.component _ d (gaussianPerturbation Λ G)))).trans ?_
  rw [Finset.sum_range_one, h, strutPairing_empty, mul_zero,
    Space.vertexProj_of_mem K _ (Space.one_mem_trivalentPart K)]

end Jacobi

namespace Aarhus

open Jacobi

/-- The determinant of a symmetric integer matrix has the sign `(-1) ^ σ₋`. -/
theorem neg_one_pow_negInertia_mul_det {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hA : A.IsSymm) (hdet : A.det ≠ 0) :
    (-1) ^ (A.map (Int.cast : ℤ → ℝ)).negInertia * A.det = A.det.natAbs := by
  have hB : (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map,
      hA.eq]
  have hc : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) A).symm
  have hne : ∀ i, hB.eigenvalues i ≠ 0 := fun i h0 => hdet (Int.cast_injective (α := ℝ) (by
    rw [← hc, hB.det_eq_prod_eigenvalues, Int.cast_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])))
  have habs : (-1 : ℝ) ^ (A.map (Int.cast : ℤ → ℝ)).negInertia * (A.det : ℝ) =
      |(A.det : ℝ)| := by
    rw [Matrix.negInertia_eq_card_of_isHermitian hB, Fintype.card_subtype, ← hc,
      hB.det_eq_prod_eigenvalues, Finset.abs_prod, ← Finset.prod_const, Finset.prod_filter,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h
    · simp [abs_of_neg h]
    · simp [abs_of_pos (lt_of_le_of_ne (not_lt.1 h) (Ne.symm (hne i)))]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, habs, Int.cast_natCast,
    Nat.cast_natAbs, Int.cast_abs]

variable {m : ℕ}

/-- The Århus integrals of all string links begin with the empty graph. -/
theorem component_zero_preIntegral (T : TangleB m 0)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    GradedCompletion.component _ 0 (preIntegral T L) = 1 :=
  component_zero_gaussianIntegral
    (component_zero_gaussianPerturbation_symmetrizedIntegral T L.framing (matrixOf L))

/-- The integrals of the framed unknots begin with the empty graph. -/
theorem component_zero_unknotIntegral (ε : ℤ) :
    GradedCompletion.component _ 0 (unknotIntegral ε) = 1 :=
  component_zero_gaussianIntegral
    (component_zero_gaussianPerturbation_symmetrizedIntegral straightStrand _ _)

/-- The integrals of the framed unknots are units. -/
theorem isUnit_unknotIntegral (ε : ℤ) : IsUnit (unknotIntegral ε) :=
  GradedCompletion.isUnit_of_component_zero_eq_one _ (component_zero_unknotIntegral ε)

/-- The class of the modified integral is the sum of the values of the terms of the symmetrised
integral. -/
theorem iotaClass_modifiedIntegral_eq_sum {T : TangleB m 0}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.toLink.IsMorse)
    (h : IsReducedClosure T L.toLink) (n : ℕ) :
    LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral L) =
      ∑ d ∈ Finset.range (n * (m + 1) + 1),
        closedValue ℂ m n (GradedCompletion.component _ d (symmetrizedIntegral T L.framing)) := by
  rw [LMO.omega.iotaClass, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← jMap_checkedStringLinkIntegral hL h n d, neg_mul, symmetrizedIntegral,
    GradedCompletion.component_mk]
  exact congrArg (fun y => Space.Truncated.mk ℂ n (LMO.jMap ℂ (fun _ : Fin m =>
    SiteKind.interval) (-(2 * n : ℂ)) n (fun _ => Or.inl rfl) y))
    ((pbwEquiv m).apply_symm_apply _).symm

/-- **The class of the modified integral.** It is `det(-Λ)^n` times the class of the
prenormalised integral. -/
theorem iotaClass_modifiedIntegral_eq {T : TangleB m 0}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.toLink.IsMorse)
    (h : IsReducedClosure T L.toLink)
    (hG : IsGaussian (matrixOf L) (symmetrizedIntegral T L.framing))
    (hdet : IsUnit (matrixOf L).det) (n : ℕ) :
    LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral L) =
      (-matrixOf L).det ^ n • Space.Completed.toTruncated ℂ n (preIntegral T L) := by
  rw [iotaClass_modifiedIntegral_eq_sum hL h, sum_closedValue_eq_integral hG hdet n, preIntegral,
    Space.Completed.toTruncated_apply]

/-- The linking matrix of the framed unknot drawn as the hump. -/
theorem matrixOf_unknot (ε : ℤ) :
    matrixOf (LMO.omega.unknot ε) = Matrix.of fun _ _ => (ε : ℂ) := by
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp [matrixOf, Knot.IntFramedLink.toSphere, LMO.omega.unknot]

/-- The inverse of a multiple by a scalar of square one. -/
theorem inverse_smul_of_mul_self {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {c : R}
    (hc : c * c = 1) {u : A} (hu : IsUnit u) : Ring.inverse (c • u) = c • Ring.inverse u := by
  have h1 : c • u * (c • Ring.inverse u) = 1 := by
    rw [smul_mul_smul_comm, hc, one_smul, Ring.mul_inverse_cancel _ hu]
  have h := (Ring.inverse_mul_eq_iff_eq_mul (c • u) 1 (c • Ring.inverse u)
    (IsUnit.of_mul_eq_one _ h1)).2 h1.symm
  rwa [mul_one] at h

variable {T : TangleB m 0} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- **The elements `Ω_n` and the Århus integral.** `Ω_n(L)` is `|det Λ|^n` times the class of the
Århus integral. -/
theorem omega_eq_smul (hL : L.toLink.IsMorse) (h : IsReducedClosure T L.toLink)
    (hG : IsGaussian (matrixOf L) (symmetrizedIntegral T L.framing))
    (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0)
    (hU : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      IsReducedClosure straightStrand (LMO.omega.unknot ε).toLink ∧
        IsGaussian (matrixOf (LMO.omega.unknot ε))
          (symmetrizedIntegral straightStrand (LMO.omega.unknot ε).framing)) (n : ℕ) :
    LMO.omega n L =
      ((L.toSphere.toLink.linkingMatrix L.framing).det.natAbs : ℂ) ^ n •
        Space.Completed.toTruncated ℂ n (integral T L) := by
  set A := L.toSphere.toLink.linkingMatrix L.framing with hA
  have hsymm : A.IsSymm := Knot.Link.linkingMatrix_isSymm _ _
  have hk : (A.map (Int.cast : ℤ → ℝ)).posInertia + (A.map (Int.cast : ℤ → ℝ)).negInertia = m :=
    (Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero hsymm hdet).trans
      (Fintype.card_fin m)
  have hunknot : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      Ring.inverse (LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral (LMO.omega.unknot ε))) =
        (-(ε : ℂ)) ^ n •
          Space.Completed.toTruncated ℂ n (Ring.inverse (unknotIntegral ε)) := fun ε hε => by
    have hp : preIntegral straightStrand (LMO.omega.unknot ε) = unknotIntegral ε := by
      unfold preIntegral unknotIntegral
      rw [matrixOf_unknot]
      rfl
    have hd : (-matrixOf (LMO.omega.unknot ε)).det = -(ε : ℂ) := by
      simp [matrixOf_unknot, Matrix.det_unique]
    have hsq : (-(ε : ℂ)) ^ n * (-(ε : ℂ)) ^ n = 1 := by
      rw [← mul_pow]
      rcases hε with rfl | rfl <;> norm_num
    rw [iotaClass_modifiedIntegral_eq (Kontsevich.Invariance.isMorse_hump : (LMO.omega.unknot ε).toLink.IsMorse) (hU ε hε).1 (hU ε hε).2
      (by rcases hε with rfl | rfl <;> simp [matrixOf_unknot, Matrix.det_unique]) n, hd,
      hp, inverse_smul_of_mul_self hsq ((isUnit_unknotIntegral ε).map _),
      ← Space.Completed.toTruncated_inverse ℂ n (isUnit_unknotIntegral ε)]
  have hD : (-matrixOf L).det = (-1) ^ m * (A.det : ℂ) := by
    rw [Matrix.det_neg, Fintype.card_fin]
    exact congrArg _ (RingHom.map_det (Int.castRingHom ℂ) A).symm
  have habs : (A.det.natAbs : ℂ) =
      (-1) ^ (A.map (Int.cast : ℤ → ℝ)).negInertia * (A.det : ℂ) := by
    rw [← Int.cast_natCast, ← neg_one_pow_negInertia_mul_det hsymm hdet]
    push_cast
    rfl
  rw [LMO.omega, integral, ← hA, hunknot 1 (Or.inl rfl), hunknot (-1) (Or.inr rfl),
    iotaClass_modifiedIntegral_eq hL h hG
      (by
        rw [isUnit_iff_ne_zero, matrixOf, ← Int.cast_det]
        exact Int.cast_ne_zero.2 hdet) n, hD, map_mul, map_mul, map_pow, map_pow, smul_pow,
    smul_pow, smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  rw [habs]
  simp only [Int.cast_one, Int.cast_neg, neg_neg, one_pow, mul_one, ← pow_mul, mul_pow]
  rw [← mul_assoc, ← pow_add]
  congr 1
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, m = a + b ∧
      (A.map (Int.cast : ℤ → ℝ)).posInertia = a ∧ (A.map (Int.cast : ℤ → ℝ)).negInertia = b :=
    ⟨_, _, hk.symm, rfl, rfl⟩
  rw [ha, hb, show n * a + (a + b) * n = (a * n + a * n) + b * n by ring, pow_add, pow_add,
    ← mul_pow (-1 : ℂ) (-1 : ℂ)]
  simp

end Aarhus

end
