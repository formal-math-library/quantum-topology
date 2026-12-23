/-
The value of the Århus integral of a surgery on a tree of meridians.
-/
import Canon.Aarhus.Proofs.Assembly.Invariance
import Canon.Aarhus.Proofs.RationalSurgery.TreeClosure
import Canon.Aarhus.Proofs.RationalSurgery.UnknotChain
import Canon.Aarhus.Proofs.ReducedClosure
import Canon.Lemmas.Tangle.Closure.Existence

/-!
# The value of a tree of meridians

Surgery on a link with the series of a tree with invertible matrix `Λ` has the value
`⟨Ω,Ω⟩⁻¹ exp ((3 σ - tr Λ) θ / 48)` times the pairing of `∏ Ω_v ^ (2 - deg v)` with `Λ⁻¹`, for
the signature `σ` of `Λ`. This is the computation of Bar-Natan and Lawrence for a key chain
whose keys are expanded into chains of Hopf links.

## Main definitions and results

* `Aarhus.treeValue`: the value.
* `Aarhus.omega_eq_smul_tree`: the elements `Ω_n` of a tree.
* `Aarhus.eq_treeValue`: the value of the Århus integral.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts Kontsevich Matrix GradedCompletion

variable {N : ℕ}

/-- The image of the series of a tree under the wheeling maps at all colours. -/
def wheeledTree (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ) :
    GradedCompletion (TangleSpace.degreePart ℂ (colourKinds (N + 1))) :=
  GradedCompletion.mk _ fun d =>
    ⟨wheelingOver ℂ (colourKinds (N + 1)) (List.finRange (N + 1)) (fun _ _ => Or.inl rfl)
        (component _ d (openTreeSeries par a)),
      wheelingOver_mem_degreePart ℂ _ _ _ (component_mem d _)⟩

/-- The value of a tree. -/
def treeValue (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ) :
    Space.Completed ℂ :=
  Ring.inverse (wheelsPairing ℂ 1) *
    thetaExp ((3 * (((treeMatrix par a).map (Int.cast : ℤ → ℝ)).posInertia -
        ((treeMatrix par a).map (Int.cast : ℤ → ℝ)).negInertia : ℂ) - ∑ i, (a i : ℂ)) / 48) *
      pairingSeries (complexTree par a)⁻¹ (signedWheels (treePos N) (treeNeg par))

/-- The complex matrix of a tree with non-zero determinant is invertible. -/
theorem isUnit_det_complexTree (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ)
    (h : (treeMatrix par a).det ≠ 0) : IsUnit (complexTree par a).det := by
  rw [show complexTree par a = (Int.castRingHom ℂ).mapMatrix (treeMatrix par a) from rfl,
    ← RingHom.map_det]
  exact isUnit_iff_ne_zero.2 (by simpa using h)

/-- **The Gaussian integral of a tree.** -/
theorem gaussianIntegral_wheeledTree (par : (j : Fin N) → Fin (j.val + 1))
    (a : Fin (N + 1) → ℤ) (h : (treeMatrix par a).det ≠ 0) :
    IsGaussian (complexTree par a) (wheeledTree par a) ∧
      gaussianIntegral (complexTree par a) (wheeledTree par a) =
        Ring.inverse (wheelsPairing ℂ 1) ^ (N + 2) * thetaExp (-(∑ i, (a i : ℂ)) / 48) *
          pairingSeries (complexTree par a)⁻¹ (signedWheels (treePos N) (treeNeg par)) := by
  have hsymm : (complexTree par a).IsSymm := (treeMatrix_isSymm par a).map _
  obtain ⟨hG, hI⟩ := gaussianIntegral_wheelingOver_forest hsymm (isUnit_det_complexTree par a h)
    (fun u v w hv hw h h' => treeMatrix_forest par a u v w hv hw
      (fun e => h (by simp [e])) fun e => h' (by simp [e]))
    (treePos N) (treeNeg par) (W := wheeledTree par a) fun d => component_mk _ d
  refine ⟨hG, ?_⟩
  have htr : ∑ u, complexTree par a u u = ∑ i, (a i : ℂ) :=
    Finset.sum_congr rfl fun u _ => congrArg (Int.cast : ℤ → ℂ) (treeMatrix_apply_self par a u)
  have hpr : (∏ u, ∏ v ∈ Finset.Iio u, wheelsPairing ℂ (complexTree par a u v)) =
      wheelsPairing ℂ 1 ^ N :=
    (prod_treeMatrix_neighbours par a (fun x => wheelsPairing ℂ (x : ℂ))
      (by simp [wheelsPairing_zero_eq_one])).trans (by simp)
  rw [htr, hpr] at hI
  rw [show (treePos N).length = N + 1 + (N + 1) by simp [treePos],
    show (treeNeg par).length = N + N by simp [treeNeg]] at hI
  set s : ℂ := (∑ i, (a i : ℂ)) / 48
  set X := gaussianIntegral (complexTree par a) (wheeledTree par a)
  set P := wheelsPairing ℂ 1
  set R := pairingSeries (complexTree par a)⁻¹ (signedWheels (treePos N) (treeNeg par))
  have hP : P * Ring.inverse P = 1 := Ring.mul_inverse_cancel _ (isUnit_wheelsPairing 1)
  have hT : thetaExp s * thetaExp (-s) = 1 := by rw [← thetaExp_add, add_neg_cancel, thetaExp_zero]
  rw [show -(∑ i, (a i : ℂ)) / 48 = -s from neg_div _ _]
  have hpow : ∀ k : ℕ, P ^ k * Ring.inverse P ^ k = 1 := fun k => by rw [← mul_pow, hP, one_pow]
  calc X = X * (thetaExp s * thetaExp (-s)) *
        (P ^ (N + 1 + (N + 1) + N) * Ring.inverse P ^ (N + 1 + (N + 1) + N)) := by
        rw [hT, hpow, mul_one, mul_one]
    _ = (X * (P ^ (N + 1 + (N + 1)) * (thetaExp s * P ^ N))) * thetaExp (-s) *
        Ring.inverse P ^ (N + N + (N + 2)) := by
        rw [show N + 1 + (N + 1) + N = N + N + (N + 2) by omega,
          show P ^ (N + N + (N + 2)) = P ^ (N + 1 + (N + 1)) * P ^ N by rw [← pow_add]; congr 1; omega]
        ring
    _ = (P ^ (N + N) * R) * thetaExp (-s) *
        (Ring.inverse P ^ (N + N) * Ring.inverse P ^ (N + 2)) := by rw [hI, pow_add _ (N + N)]
    _ = (P ^ (N + N) * Ring.inverse P ^ (N + N)) *
        (Ring.inverse P ^ (N + 2) * thetaExp (-s) * R) := by ring
    _ = _ := by rw [hpow, one_mul]

variable {H₀ : ChordDiagram.Space.Completed ℂ 2}
  (hH : ∀ d, (wheeledSymmetrization ℂ 2 (doubledColours ℂ (halfStrutPower ℂ d)),
    (ChordDiagram.Space.Completed.connectedSum 0 (framedIntegral.expTheta (1 / 2))
      (ChordDiagram.Space.Completed.connectedSum 1 (framedIntegral.expTheta (1 / 2)) H₀) d :
        ChordDiagram.Space ℂ 2)) ∈ closurePairs 2)

include hH in
/-- **The elements `Ω_n` of a tree.** -/
theorem omega_eq_smul_tree (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (N + 1))
    (hL : framedLinkIntegral L =
      treeSeries (ChordDiagram.Space.Completed.connectedSum 0
        (Ring.inverse (finalFramedIntegral hump 0)) H₀) par a (finalFramedIntegral hump 0))
    (hmat : L.toSphere.toLink.linkingMatrix L.framing = treeMatrix par a)
    (hdet : (treeMatrix par a).det ≠ 0) (n : ℕ) :
    LMO.omega n L = ((treeMatrix par a).det.natAbs : ℂ) ^ n •
      Space.Completed.toTruncated ℂ n (treeValue par a) := by
  set A := treeMatrix par a with hA
  set P := wheelsPairing ℂ 1
  have hsymm : A.IsSymm := treeMatrix_isSymm par a
  set σp := (A.map (Int.cast : ℤ → ℝ)).posInertia
  set σn := (A.map (Int.cast : ℤ → ℝ)).negInertia
  have hk : σp + σn = N + 1 :=
    (Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero hsymm hdet).trans
      (Fintype.card_fin _)
  have hunknot : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      Ring.inverse (LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral (LMO.omega.unknot ε))) =
        (-(ε : ℂ)) ^ n •
          Space.Completed.toTruncated ℂ n (P * thetaExp ((ε : ℂ) / 16)) := fun ε hε => by
    have hu' : IsUnit (complexChain fun _ : Fin 1 => ε).det := by
      rcases hε with rfl | rfl <;> simp [Matrix.det_unique, Matrix.chain]
    have hu := isUnit_chainValue_unknot (isUnit_wheelsPairing 1) wheelsPairing_neg hε
    have hc : ClosesLikeChain (fun _ : Fin 1 => ε) (LMO.omega.unknot ε) :=
      closesLikeChain_unknot _ (fun a L h => closesLikeChain_of_framedLinkIntegral_eq hH a L h) ε
    have hd : (-complexChain fun _ : Fin 1 => ε).det = -(ε : ℂ) := by
      simp [Matrix.det_unique, Matrix.chain]
    have hsq : (-(ε : ℂ)) ^ n * (-(ε : ℂ)) ^ n = 1 := by
      rw [← mul_pow]
      rcases hε with rfl | rfl <;> norm_num
    rw [iotaClass_modifiedIntegral_of_closesLikeChain hc (gaussianIntegral_wheeledChain _ hu').1
        hu' n, hd, (gaussianIntegral_wheeledChain _ hu').2,
      inverse_smul_of_mul_self hsq (hu.map _), ← Space.Completed.toTruncated_inverse ℂ n hu,
      chainValue_unknot (isUnit_wheelsPairing 1) wheelsPairing_neg hε,
      inverse_unknot (isUnit_wheelsPairing 1), neg_div, neg_neg]
  obtain ⟨hG, hI⟩ := gaussianIntegral_wheeledTree par a hdet
  have hclass : LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral L) =
      (-complexTree par a).det ^ n •
        Space.Completed.toTruncated ℂ n (gaussianIntegral (complexTree par a) (wheeledTree par a)) := by
    rw [Space.Completed.toTruncated_apply,
      ← sum_closedValue_eq_integral hG (isUnit_det_complexTree par a hdet) n,
      LMO.omega.iotaClass, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [show component _ d (wheeledTree par a) = _ from component_mk _ d, LMO.iota,
      ← jMap_modifiedIntegral_of_treeSeries hH par a L hL (-2 * (n : ℂ)) n d, neg_mul]
    rfl
  have hval : (P * thetaExp (((1 : ℤ) : ℂ) / 16)) ^ σp *
      (P * thetaExp (((-1 : ℤ) : ℂ) / 16)) ^ σn *
      gaussianIntegral (complexTree par a) (wheeledTree par a) = treeValue par a := by
    rw [hI, treeValue, mul_pow, mul_pow, thetaExp_pow, thetaExp_pow]
    have hu : P ^ (σp + σn) * Ring.inverse P ^ (N + 2) = Ring.inverse P := by
      rw [hk, pow_succ _ (N + 1), ← mul_assoc, ← mul_pow,
        Ring.mul_inverse_cancel _ (isUnit_wheelsPairing 1), one_pow, one_mul]
    have ht : thetaExp ((σp : ℂ) * (((1 : ℤ) : ℂ) / 16)) *
        thetaExp ((σn : ℂ) * (((-1 : ℤ) : ℂ) / 16)) * thetaExp (-(∑ i, (a i : ℂ)) / 48) =
        thetaExp ((3 * ((σp : ℂ) - σn) - ∑ i, (a i : ℂ)) / 48) := by
      rw [← thetaExp_add, ← thetaExp_add]
      congr 1
      push_cast
      ring
    calc _ = (P ^ (σp + σn) * Ring.inverse P ^ (N + 2)) *
          (thetaExp ((σp : ℂ) * (((1 : ℤ) : ℂ) / 16)) *
            thetaExp ((σn : ℂ) * (((-1 : ℤ) : ℂ) / 16)) * thetaExp (-(∑ i, (a i : ℂ)) / 48)) *
          pairingSeries (complexTree par a)⁻¹ (signedWheels (treePos N) (treeNeg par)) := by
          rw [pow_add]; ring
      _ = _ := by rw [hu, ht]
  have hD : (-complexTree par a).det = (-1) ^ (N + 1) * (A.det : ℂ) := by
    rw [Matrix.det_neg, Fintype.card_fin]
    exact congrArg _ (RingHom.map_det (Int.castRingHom ℂ) A).symm
  have habs : (A.det.natAbs : ℂ) = (-1) ^ σn * (A.det : ℂ) := by
    rw [← Int.cast_natCast, ← neg_one_pow_negInertia_mul_det hsymm hdet]
    push_cast
    rfl
  rw [LMO.omega, hmat, hunknot 1 (Or.inl rfl), hunknot (-1) (Or.inr rfl), hclass, ← hval]
  simp only [map_mul, map_pow]
  rw [smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, hD, habs]
  congr 1
  simp only [Int.cast_one, Int.cast_neg, neg_neg, one_pow, mul_one, ← pow_mul, mul_pow]
  rw [← mul_assoc, ← pow_add]
  congr 1
  obtain ⟨b, c, e, hb, hc⟩ : ∃ b c, N + 1 = b + c ∧ σp = b ∧ σn = c :=
    ⟨_, _, hk.symm, rfl, rfl⟩
  rw [show (A.map (Int.cast : ℤ → ℝ)).posInertia = b from hb, hc, e,
    show n * b + (b + c) * n = (b * n + b * n) + c * n by ring, pow_add, pow_add,
    ← mul_pow (-1 : ℂ) (-1 : ℂ)]
  simp

include hH in
/-- **The value of a surgery on a tree.** -/
theorem eq_treeValue (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (N + 1))
    (M : BordismB.ClosedOrientedManifold 3) (z : Space.Completed ℂ)
    (hL : framedLinkIntegral L = treeSeries (ChordDiagram.Space.Completed.connectedSum 0
        (Ring.inverse (finalFramedIntegral hump 0)) H₀) par a (finalFramedIntegral hump 0))
    (hmat : L.toSphere.toLink.linkingMatrix L.framing = treeMatrix par a)
    (hdet : (treeMatrix par a).det ≠ 0)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) (hz : IsValue M z) :
    z = treeValue par a := by
  have hC : ∀ {k : ℕ} {S : TangleB k 0} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k},
      S.IsMorse → S.ClosesTo K → IsReducedClosure S K := isReducedClosure_of_closesTo
  obtain ⟨D, hD, hDm⟩ := L.toLink.exists_isotopic_isMorse
  set L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (N + 1) := ⟨D, L.framing⟩
  have hmat' : L'.toSphere.toLink.linkingMatrix L'.framing = treeMatrix par a :=
    (linkingMatrix_eq_of_isotopicB hD).trans hmat
  have hdet' : (L'.toSphere.toLink.linkingMatrix L'.framing).det ≠ 0 := hmat'.symm ▸ hdet
  have hω := omega_eq_smul_tree hH par a L'
    ((framedLinkIntegral_eq_finalFramedIntegral L' (Knot.Link.IsotopicB.refl _) hDm).trans
      ((framedLinkIntegral_eq_finalFramedIntegral L hD hDm).symm.trans hL)) hmat' hdet
  obtain ⟨S, hS₀, hSL⟩ := TangleB.exists_isMorse_closesTo L'.toLink
  obtain ⟨m, K, U, hK, hKM, hU', hUK, rfl⟩ := hz
  rw [integral_eq_of_homeomorphPreserves hC hK hdet' hKM (isSurgery_of_isotopicB hD hM) hU' hUK
    hS₀ hSL ⟨Homeomorph.refl _, Manifold.Orientation.homeomorphPreserves_id M.orientation⟩]
  refine GradedCompletion.ext fun n => ?_
  have h := (omega_eq_smul (L := L') hDm (hC hS₀ hSL) (isGaussian_of_closesTo hC hS₀ hSL)
    hdet' (fun ε _ => straightStrand_spec hC ε) n).symm.trans (hω n)
  rw [hmat'] at h
  have h' := congrArg (LMO.omegaSeries.topPart ℂ n)
    (smul_right_injective _ (pow_ne_zero n (Nat.cast_ne_zero.2 (by omega :
      (treeMatrix par a).det.natAbs ≠ 0))) h)
  rwa [LMO.omegaSeries.topPart_toTruncated, LMO.omegaSeries.topPart_toTruncated] at h'

end Aarhus

end
