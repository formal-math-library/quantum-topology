/-
The reduction of the truncated quantum group to the small quantum group of sl₂.
-/
import Canon.Bridge.Proofs.HenningsSmall.SmallElements
import Canon.Lemmas.HenningsSmall.Gadgets

/-!
# `U_q(sl₂) / (E^ℓ, F^ℓ)` as a crossing reduction of `u_ζ(sl₂)`

The lifts at crossings are `Θ₋` and `Θ₊`, those at kinks are `K⁻¹` times their Drinfeld elements.
Their images followed by Cartan factors are `R_ζ`, the flip of its inverse, the inverse of the
ribbon element and the ribbon element.

## Main definitions

* `QuantumGroup.SmallSlTwo.crossingReduction`: the reduction.

## Main results

* `QuantumGroup.SmallSlTwo.crossingReduction_crossing`,
  `QuantumGroup.SmallSlTwo.crossingReduction_curl`: its elements at crossings and kinks.
-/

noncomputable section

open TensorProduct HenningsSmall Matrix Coalgebra

universe u

namespace UqSl2

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ} [IsSmallRoot q ℓ]

/-- The twist of a pair is the conjugation by the matrix of a crossing. -/
theorem pairMap_pairTwist (hℓ : 2 ≤ ℓ) {ι : Type} [Fintype ι] [DecidableEq ι] {p r : ι}
    (h : p ≠ r) (c : ℤ) (z : TruncU q ℓ ⊗[k] TruncU q ℓ) :
    pairMap k p r (pairTwist q ℓ hℓ c z) =
      (TruncU.cartanGrading q ℓ hℓ).conjLinear (crossMatrix p r c) (pairMap k p r z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b =>
    induction a using TruncU.induction_on_hom with
    | zero => simp
    | add y z hy hz => simp only [add_tmul, map_add, hy, hz]
    | hom d a ha =>
    induction b using TruncU.induction_on_hom with
    | zero => simp
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | hom e b hb =>
    set D := TruncU.cartanGrading q ℓ hℓ
    have hKz : ∀ (t : ι) (n : ℤ), bead k t (D.Kz n) = D.KzVec (Pi.single t n) := fun t n => by
      rw [bead, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
        CartanGrading.KzVec]
      refine congrArg _ (funext fun x => ?_)
      rcases eq_or_ne x t with rfl | hx
      · simp
      · simp [hx, D.Kz_zero]
    have hp : (fun x => -(d * crossMatrix p r c x p)) = Pi.single r (-(c * d)) := by
      funext x
      rcases eq_or_ne x r with rfl | hx
      · simp [crossMatrix, h, h.symm, mul_comm]
      · simp [crossMatrix, hx, Ne.symm hx, h.symm]
    have hr : (fun x => -(e * crossMatrix p r c x r)) = Pi.single p (-(c * e)) := by
      funext x
      rcases eq_or_ne x p with rfl | hx
      · simp [crossMatrix, h, h.symm, mul_comm]
      · simp [crossMatrix, hx, Ne.symm hx, h]
    rw [pairTwist_tmul hℓ c ha hb, map_smul, pairMap_tmul, pairMap_tmul,
      D.conjLinear_mul (isSymm_crossMatrix p r c), D.conjLinear_bead _ (TruncU.mem_piece.mpr ha),
      D.conjLinear_bead _ (TruncU.mem_piece.mpr hb), hp, hr, ← hKz, ← hKz,
      show crossMatrix p r c p p = 0 by simp [crossMatrix, h.symm],
      show crossMatrix p r c r r = 0 by simp [crossMatrix, h]]
    simp only [mul_zero, neg_zero, qp_zero, one_smul, map_mul]
    have hswap : bead k r (D.Kz (-(c * d))) * bead k r b =
        (q : k) ^ (-(2 * c * d * e)) • (bead k r b * bead k r (D.Kz (-(c * d)))) := by
      rw [← map_mul, ← map_mul, ← map_smul,
        show D.Kz (-(c * d)) * b = _ from hb.K_zpow_mul hℓ (-(c * d))]
      congr 3
      ring
    have hc : ∀ x : TruncU q ℓ, bead k r (D.Kz (-(c * d))) * bead k p x =
        bead k p x * bead k r (D.Kz (-(c * d))) := fun x => (commute_bead h.symm _ _).eq
    rw [mul_assoc (bead k p a) (bead k r (D.Kz (-(c * d)))), ← mul_assoc (bead k r (D.Kz _)),
      hswap, smul_mul_assoc, mul_assoc (bead k r b), hc, mul_smul_comm]
    congr 1
    rw [mul_assoc (bead k p a) (bead k p _), ← mul_assoc (bead k p _) (bead k r b),
      (commute_bead h _ b).eq]
    simp only [mul_assoc]
    rfl

/-- The coproduct along a pair of indices. -/
theorem coprodList_pair {ι : Type} [DecidableEq ι] (p r : ι) (a : TruncU q ℓ) :
    coprodList k (TruncU q ℓ) [p, r] a = pairMap k p r (comul (R := k) a) := by
  rw [coprodList_cons a, coprodList_singleton, ← (ℛ k a).eq, map_sum]
  simp

omit [IsSmallRoot q ℓ] in
/-- Exchanging the factors exchanges the indices. -/
theorem pairMap_comm {B : Type*} [Semiring B] [Bialgebra k B] {ι : Type} [DecidableEq ι] {p r : ι}
    (h : p ≠ r) (z : B ⊗[k] B) :
    pairMap k p r (TensorProduct.comm k _ _ z) = pairMap k r p z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simpa using (commute_bead h b a).eq
  | add u v hu hv => simp only [map_add, hu, hv]

namespace TruncU

variable (q ℓ) in
/-- The lift at a crossing. -/
def crossingLift (hℓ : 2 ≤ ℓ) (o : Bool) : TruncU q ℓ ⊗[k] TruncU q ℓ :=
  if o then thetaNeg q ℓ else thetaPos q ℓ hℓ

/-- The lift at a crossing intertwines the twisted coproduct with the opposite one. -/
theorem crossingLift_mul_twist_comul (hℓ : 2 ≤ ℓ) (o : Bool) (x : TruncU q ℓ) :
    crossingLift q ℓ hℓ o * pairTwist q ℓ hℓ (sgn o) (comul (R := k) x) =
      TensorProduct.comm k _ _ (comul (R := k) x) * crossingLift q ℓ hℓ o := by
  cases o
  · exact thetaPos_mul_twist_comul hℓ x
  · exact thetaNeg_mul_twist_comul hℓ x

/-- The lift at a crossing has degree zero. -/
theorem crossingLift_mem_homPairs (hℓ : 2 ≤ ℓ) (o : Bool) :
    crossingLift q ℓ hℓ o ∈ homPairs q ℓ 0 := by
  cases o
  · rw [show crossingLift q ℓ hℓ false = thetaPos q ℓ hℓ from rfl, thetaPos_eq_sum]
    refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
    exact tmul_mem_homPairs_of_eq (((isHom_gen .E).pow n).mul (isHom_kUnit_zpow _))
      (((isHom_gen .F).pow n).mul (isHom_kUnit_zpow _)) (by simp [genDeg])
  · rw [show crossingLift q ℓ hℓ true = thetaNeg q ℓ from rfl, thetaNeg_eq_sum]
    refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
    exact tmul_mem_homPairs_of_eq ((isHom_gen .F).pow n) ((isHom_gen .E).pow n)
      (by simp [genDeg])

variable (q ℓ) in
/-- The lift at a kink. -/
def kinkLift (hℓ : 2 ≤ ℓ) (o : Bool) : TruncU q ℓ :=
  toTrunc q ℓ (gen .Kinv) * Hopf.drinfeldElement k (crossingLift q ℓ hℓ (!o))

end TruncU

end UqSl2

namespace QuantumGroup.SmallSlTwo

attribute [local instance] isSmallRoot

open UqSl2

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)] [NeZero ℓ]

/-- The map from the truncated quantum group. -/
def ofTrunc : TruncU ζ ℓ →ₐ[k] SmallSlTwo ζ ℓ := (ofQuotient ζ ℓ).comp (truncToSmall ζ ℓ)

/-- The idempotent of a weight in `u_ζ(sl₂)`. -/
def smallWeightIdem (h : ZMod ℓ) : SmallSlTwo ζ ℓ := ofQuotient ζ ℓ (weightIdem ζ h)

omit hodd hζ [NeZero ℓ] in
/-- The two exponentials agree. -/
theorem qz_eq_rootExp (h : ZMod ℓ) : qz ζ h = rootExp ζ h := by
  simp [qz, HenningsSmall.qp, rootExp]

/-- The image of a two-tensor with a Cartan factor, under the map from the quotient. -/
theorem map_ofQuotient_mul_weightPair (z : TruncU ζ ℓ ⊗[k] TruncU ζ ℓ) (s : ℤ) :
    Algebra.TensorProduct.map (ofTrunc ζ ℓ) (ofTrunc ζ ℓ) z *
        ∑ g, ∑ h, qz ζ ((s : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ * g * h) •
          (smallWeightIdem ζ ℓ g ⊗ₜ[k] smallWeightIdem ζ ℓ h) =
      Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ)
        (Algebra.TensorProduct.map (truncToSmall ζ ℓ) (truncToSmall ζ ℓ) z *
          weightPair ζ ℓ s) := by
  rw [map_mul]
  congr 1
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [ofTrunc]
    | add u v hu hv => simp only [map_add, hu, hv]
  · simp [weightPair, smallWeightIdem, qz_eq_rootExp]

variable (hℓ : 2 ≤ ℓ)

/-- The reduction of the truncated quantum group to `u_ζ(sl₂)`. -/
def crossingReduction :
    CrossingReduction (TruncU.cartanGrading ζ ℓ hℓ) (SmallSlTwo ζ ℓ) ℓ where
  red := ofTrunc ζ ℓ
  π := smallWeightIdem ζ ℓ
  odd := hodd.out
  q_pow := by
    rw [zpow_natCast]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, hζ.out.pow_eq_one, Units.val_one])
  π_mul g h := by
    rw [smallWeightIdem, smallWeightIdem, ← map_mul, weightIdem_mul_weightIdem hζ.out]
    split_ifs with e
    · rw [e]
    · exact map_zero _
  π_sum := by simp [smallWeightIdem, ← map_sum, sum_weightIdem hζ.out]
  red_Kz n := by
    show ofQuotient ζ ℓ (truncToSmall ζ ℓ _) = _
    rw [← mul_one (truncToSmall ζ ℓ _), ← sum_weightIdem hζ.out, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [show truncToSmall ζ ℓ ((TruncU.cartanGrading ζ ℓ hℓ).Kz n) * weightIdem ζ h = _ from
      TruncU.truncToSmall_kUnit_zpow_mul_weightIdem hζ.out.pow_eq_one n h, map_smul,
      qz_eq_rootExp, smallWeightIdem]
  π_mul_red h d a ha := by
    show smallWeightIdem ζ ℓ h * ofQuotient ζ ℓ (truncToSmall ζ ℓ a) =
      ofQuotient ζ ℓ (truncToSmall ζ ℓ a) * smallWeightIdem ζ ℓ _
    rw [smallWeightIdem, smallWeightIdem, ← map_mul, ← map_mul,
      TruncU.truncToSmall_mul_weightIdem hℓ hζ.out.pow_eq_one (TruncU.mem_piece.mp ha),
      sub_add_cancel]
  comul_red a := by
    show comul (R := k) (ofQuotient ζ ℓ (truncToSmall ζ ℓ a)) = _
    rw [comul_ofQuotient, ← TruncU.map_truncToSmall_comul]
    generalize comul (R := k) a = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [ofTrunc]
    | add u v hu hv => simp only [map_add, hu, hv]
  counit_red a := by
    show counit (R := k) ((equivQuotient ζ ℓ).symm (truncToSmall ζ ℓ a)) = _
    rw [CoalgHomClass.counit_comp_apply, TruncU.counit_truncToSmall]
  comul_mem d a ha := TruncU.comul_mem_homPairs hℓ (TruncU.mem_piece.mp ha)
  comul_Kz n := (TruncU.isGroupLikeElem_kUnit_zpow n).comul_eq_tmul_self
  counit_Kz n := (TruncU.isGroupLikeElem_kUnit_zpow n).counit_eq_one
  comul_π g := by
    rw [smallWeightIdem, comul_ofQuotient, comul_weightIdem hζ.out, map_sum]
    simp [smallWeightIdem]
  antipode_conj a := TruncU.sum_right_mul_conj_antipode_left a
  θ := TruncU.crossingLift ζ ℓ hℓ
  crossing o := Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ)
    (Algebra.TensorProduct.map (truncToSmall ζ ℓ) (truncToSmall ζ ℓ)
      (TruncU.crossingLift ζ ℓ hℓ o) * weightPair ζ ℓ (-sgn o))
  θ_intertwines o ι _ _ p r h a := by
    rw [coprodList_pair, coprodList_pair, ← pairMap_comm h, ← pairMap_pairTwist hℓ h,
      ← pairMap_mul h, ← pairMap_mul h, TruncU.crossingLift_mul_twist_comul]
  crossing_eq o := by
    rw [← map_ofQuotient_mul_weightPair]
    simp only [Int.cast_neg]
  κ := TruncU.kinkLift ζ ℓ hℓ
  curl o := ofQuotient ζ ℓ (toSmall ζ ℓ (gen .Kinv) * Hopf.drinfeldElement k
    (Algebra.TensorProduct.map (truncToSmall ζ ℓ) (truncToSmall ζ ℓ)
      (TruncU.crossingLift ζ ℓ hℓ (!o)) * weightPair ζ ℓ (sgn o)))
  κ_intertwines o d a ha := by
    have hc : sgn (!o) = -sgn o := by cases o <;> rfl
    have h := TruncU.kink_intertwines hℓ (TruncU.crossingLift_mem_homPairs hℓ (!o))
      (TruncU.crossingLift_mul_twist_comul hℓ (!o)) a
    rw [TruncU.selfTwist_of_isHom _ (TruncU.mem_piece.mp ha), mul_smul_comm] at h
    rw [TruncU.kinkLift, ← h, hc, HenningsSmall.qp, Units.val_zpow_eq_zpow_val]
    show _ • (_ * (_ * ((TruncU.kUnit ζ ℓ ^ _ : (TruncU ζ ℓ)ˣ) : TruncU ζ ℓ))) = _
    congr 2
    · ring
    · congr 3; ring
  curl_eq o := by
    rw [drinfeldElement_map_mul_weightPair hℓ hζ.out (TruncU.crossingLift_mem_homPairs hℓ (!o)),
      ← mul_assoc, ← TruncU.truncToSmall_toTrunc, ← map_mul, map_mul (ofQuotient ζ ℓ)]
    show ofQuotient ζ ℓ (truncToSmall ζ ℓ _) * _ = _
    congr 1
    simp [smallWeightIdem, qz_eq_rootExp]

/-- The elements at crossings are `R_ζ` and the flip of its inverse. -/
theorem crossingReduction_crossing :
    (crossingReduction ζ ℓ hℓ).crossing true = rMatrix ζ ℓ ∧
      (crossingReduction ζ ℓ hℓ).crossing false =
        Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ) (UqSl2.rMatrix ζ ℓ) := by
  constructor
  · exact (rMatrix_eq_thetaNeg ζ ℓ).symm
  · rw [rMatrix_eq_thetaPos hℓ hζ.out hodd.out]
    rfl

/-- The elements at kinks are the inverse of the ribbon element and the ribbon element. -/
theorem crossingReduction_curl :
    ribbonElement ζ ℓ * (crossingReduction ζ ℓ hℓ).curl true = 1 ∧
      (crossingReduction ζ ℓ hℓ).curl false = ribbonElement ζ ℓ := by
  have hS : ∀ a : SmallU ζ ℓ, HopfAlgebra.antipode k (ofQuotient ζ ℓ a) =
      ofQuotient ζ ℓ (HopfAlgebra.antipode k a) := fun a =>
    (Hopf.bialgHom_antipode ((equivQuotient ζ ℓ).symm : SmallU ζ ℓ →ₐc[k] SmallSlTwo ζ ℓ) a).symm
  constructor
  · have hv : toSmall ζ ℓ (gen .Kinv) * Hopf.drinfeldElement k (UqSl2.rMatrix ζ ℓ) =
        ribbonV ζ ℓ := by
      rw [ribbonV, drinfeldU, Hopf.drinfeldElement_eq]
      congr 1
      induction UqSl2.rMatrix ζ ℓ using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    show _ * ofQuotient ζ ℓ (_ * Hopf.drinfeldElement k (_ * weightPair ζ ℓ (sgn true))) = 1
    rw [show TruncU.crossingLift ζ ℓ hℓ (!true) = thetaPos ζ ℓ hℓ from rfl,
      show sgn true = 1 from rfl, ← rMatrix_eq_thetaPos hℓ hζ.out hodd.out, hv]
    exact ribbonElement_mul_ofQuotient_ribbonV ζ ℓ
  · show ofQuotient ζ ℓ (_ * Hopf.drinfeldElement k (_ * weightPair ζ ℓ (sgn false))) = _
    rw [map_mul, ← Hopf.drinfeldElement_map (A := SmallU ζ ℓ) (ofQuotient ζ ℓ) hS, ofQuotient_gen,
      ribbonElement]
    exact congrArg (fun R => K ζ ℓ ^ (ℓ - 1) * Hopf.drinfeldElement k R)
      (rMatrix_eq_thetaNeg ζ ℓ).symm

/-- The balancing element is the image of `K`. -/
theorem balancingElement_eq_red :
    Hopf.balancingElement k (rMatrix ζ ℓ) (ribbonElement ζ ℓ) =
      (crossingReduction ζ ℓ hℓ).red ((TruncU.cartanGrading ζ ℓ hℓ).Kz 1) := by
  rw [balancingElement_eq]
  show _ = ofQuotient ζ ℓ
    (truncToSmall ζ ℓ ((TruncU.kUnit ζ ℓ ^ (1 : ℤ) : (TruncU ζ ℓ)ˣ) : TruncU ζ ℓ))
  rw [zpow_one, TruncU.kUnit_val, TruncU.truncToSmall_toTrunc, ofQuotient_gen]
  rfl

end QuantumGroup.SmallSlTwo

end
