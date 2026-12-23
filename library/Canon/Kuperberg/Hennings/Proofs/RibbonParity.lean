/-
A ribbon element of the double of the group of order two for which the Hennings invariant of real
projective space is no value of Kuperberg's invariant.
-/
import Canon.Bridge.Proofs.Hennings.LinkValueExists
import Canon.Bridge.Proofs.Kuperberg.ObjectInvolutory
import Canon.Hennings.Proofs
import Canon.Kuperberg.Hennings.Proofs
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.Hennings.Bracket
import Canon.Lemmas.Hennings.Commutative
import Canon.Lemmas.Hennings.Proofs.TypedFramedValue
import Canon.Lemmas.Hopf.DoubleDistinguished
import Canon.Lemmas.Hopf.DoubleIntegral
import Canon.Lemmas.Hopf.DoubleKauffmanRadford
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Hopf.GroupSum
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.FurtherProofs.IntegralGamma.Meridian
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.Antipode

/-!
# Kuperberg's invariant and Hennings's invariant of the double can differ

For a commutative group `G` the double of `k[G]` is commutative, and for a group-like involution
`c` the product `u c` of the Drinfeld element with `c` is a ribbon element with balancing element
`c`. For `G` of order two and `c = χ ⊗ g`, both non-trivial, the Hennings invariant of real
projective space is `-2`, whereas Kuperberg's invariant for `k[G]` is `2` for every framing. So the
two invariants are not equal for every ribbon element.

## Main results

* `FieldTheoryResults.Kuperberg.exists_isRibbonElement_isFramedValue_iff_isValue_iff`.
-/

open scoped Manifold ContDiff TensorProduct
open Hopf Hopf.DrinfeldDouble Manifold3 Metric

namespace FieldTheoryResults.Kuperberg

section GroupDouble

variable {k G : Type*} [Field k] [CommGroup G] [Fintype G] [DecidableEq G]

omit [CommGroup G] [Fintype G] [DecidableEq G] in
/-- Forms on a group algebra multiply value by value on the group elements. -/
theorem dual_mul_single (f f' : Hopf.Dual k (MonoidAlgebra k G)) (x : G) :
    (f * f') (MonoidAlgebra.single x 1) =
      f (MonoidAlgebra.single x 1) * f' (MonoidAlgebra.single x 1) := by
  rw [Hopf.Dual.mul_apply_eq_dualDistrib, MonoidAlgebra.comul_single]
  simp

omit [DecidableEq G] in
/-- The double of the algebra of a finite commutative group is commutative. -/
theorem groupDouble_mul_comm (a b : DrinfeldDouble k (MonoidAlgebra k G)) : a * b = b * a := by
  have hll : ∀ f f' : Hopf.Dual k (MonoidAlgebra k G),
      inl k _ f * inl k _ f' = inl k _ f' * inl k _ f := fun f f' => by
    rw [inl_mul_inl, inl_mul_inl]
    refine congrArg _ (dual_ext_single fun x => ?_)
    rw [dual_mul_single, dual_mul_single, mul_comm]
  have hrl : ∀ (f : Hopf.Dual k (MonoidAlgebra k G)) (h : MonoidAlgebra k G),
      inr k _ h * inl k _ f = inl k _ f * inr k _ h := fun f h => by
    induction h using MonoidAlgebra.induction_on with
    | of x =>
      rw [MonoidAlgebra.of_apply, inr_mul_inl_of_isGroupLikeElem k (MonoidAlgebra k G)
        (MonoidAlgebra.isGroupLikeElem_single_one x)]
      refine congrArg (fun t => inl k _ t * inr k _ (MonoidAlgebra.single x 1))
        (dual_ext_single fun g => ?_)
      rw [MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one, translate_single_apply_single]
      congr 2
      simp [mul_comm]
    | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
    | smul r p hp => rw [map_smul, smul_mul_assoc, mul_smul_comm, hp]
  refine induction_inl_mul_inr k (MonoidAlgebra k G) (p := fun z => z * b = b * z) ?_ ?_ ?_ a
  · rw [zero_mul, mul_zero]
  · intro x y hx hy
    rw [add_mul, mul_add, hx, hy]
  intro f h
  refine induction_inl_mul_inr k (MonoidAlgebra k G)
    (p := fun z => inl k _ f * inr k _ h * z = z * (inl k _ f * inr k _ h)) ?_ ?_ ?_ b
  · rw [zero_mul, mul_zero]
  · intro x y hx hy
    rw [add_mul, mul_add, hx, hy]
  intro f' h'
  simp only [mul_assoc]
  rw [← mul_assoc (inr k _ h), hrl, ← mul_assoc (inr k _ h'), hrl, mul_assoc, mul_assoc,
    inr_mul_inr, inr_mul_inr, mul_comm h h', ← mul_assoc, ← mul_assoc, hll]

/-- In the double of the algebra of a commutative group the product of the Drinfeld element with
a group-like involution is a ribbon element. -/
theorem isRibbonElement_drinfeldElement_mul {c : DrinfeldDouble k (MonoidAlgebra k G)}
    (hc : IsGroupLikeElem k c) (hcc : c * c = 1) :
    IsRibbonElement k (rMatrix k (MonoidAlgebra k G))
      (drinfeldElement k (rMatrix k (MonoidAlgebra k G)) * c) := by
  have hu := isRibbonElement_drinfeldElement_rMatrix_group k G
  have hcomm : ∀ x y : DrinfeldDouble k (MonoidAlgebra k G) ⊗[k]
      DrinfeldDouble k (MonoidAlgebra k G), x * y = y * x := fun x y => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [add_mul, mul_add, hp, hq]
    | tmul p q =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add r s hr hs => rw [add_mul, mul_add, hr, hs]
      | tmul r s =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          groupDouble_mul_comm p r, groupDouble_mul_comm q s]
  have hS : HopfAlgebra.antipode k c = c := by
    calc HopfAlgebra.antipode k c = HopfAlgebra.antipode k c * c * c := by
          rw [mul_assoc, hcc, mul_one]
      _ = c := by rw [hc.antipode_mul_cancel, one_mul]
  refine hu.toIsUniversalRMatrix.isRibbonElement_of_antipode_eq
    (hu.isUnit_ribbon.mul ⟨⟨c, c, hcc, hcc⟩, rfl⟩) (fun x => groupDouble_mul_comm _ x) ?_ ?_
  · rw [Bialgebra.comul_mul, hc.comul_eq_tmul_self, mul_assoc, hcomm (c ⊗ₜ[k] c), ← mul_assoc,
      hu.comul_mul, Algebra.TensorProduct.tmul_mul_tmul]
  · rw [HopfAlgebra.antipode_mul_antidistrib, hS, hu.antipode_eq, groupDouble_mul_comm]

/-- Its balancing element is the involution. -/
theorem balancingElement_drinfeldElement_mul {c : DrinfeldDouble k (MonoidAlgebra k G)}
    (hc : IsGroupLikeElem k c) (hcc : c * c = 1) :
    balancingElement k (rMatrix k (MonoidAlgebra k G))
      (drinfeldElement k (rMatrix k (MonoidAlgebra k G)) * c) = c := by
  rw [balancingElement]
  set u := drinfeldElement k (rMatrix k (MonoidAlgebra k G))
  set w := Ring.inverse (u * c)
  calc u * w = c * (c * (u * w)) := by rw [← mul_assoc, hcc, one_mul]
    _ = c * (u * c * w) := by rw [← mul_assoc c u, groupDouble_mul_comm c u]
    _ = c := by
      rw [Ring.mul_inverse_cancel _ (isRibbonElement_drinfeldElement_mul hc hcc).isUnit_ribbon,
        mul_one]

/-- For a group of exponent two the Drinfeld element of the double squares to the unit. -/
theorem drinfeldElement_mul_self (h2 : ∀ x : G, x * x = 1) :
    drinfeldElement k (rMatrix k (MonoidAlgebra k G)) *
      drinfeldElement k (rMatrix k (MonoidAlgebra k G)) = 1 := by
  have key : ∀ x y : G,
      inl k _ (groupForm k G x⁻¹) * inr k (MonoidAlgebra k G) (MonoidAlgebra.single x 1) *
        (inl k _ (groupForm k G y⁻¹) * inr k (MonoidAlgebra k G) (MonoidAlgebra.single y 1)) =
      if x = y then inl k _ (groupForm k G x⁻¹) else 0 := fun x y => by
    rw [mul_assoc, ← mul_assoc (inr k _ _),
      groupDouble_mul_comm (inr k _ _) (inl k _ _), mul_assoc, inr_mul_inr, ← mul_assoc,
      inl_mul_inl, MonoidAlgebra.single_mul_single, one_mul]
    split_ifs with h
    · subst h
      have : groupForm k G x⁻¹ * groupForm k G x⁻¹ = groupForm k G x⁻¹ :=
        dual_ext_single fun g => by
          rw [dual_mul_single, groupForm_single]
          simp
      rw [this, h2, ← MonoidAlgebra.one_def, inr_one, mul_one]
    · have : groupForm k G x⁻¹ * groupForm k G y⁻¹ = 0 := dual_ext_single fun g => by
        rw [dual_mul_single, groupForm_single, groupForm_single]
        by_cases hg : g = x⁻¹
        · subst hg
          simp [h]
        · simp [hg]
      rw [this, map_zero, zero_mul]
  rw [drinfeldElement_rMatrix_group, Finset.sum_mul_sum]
  simp only [key, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← map_sum]
  have : ∑ x : G, groupForm k G x⁻¹ = 1 := dual_ext_single fun g => by
    rw [Hopf.Dual.one_apply, MonoidAlgebra.counit_single, ← Hopf.Dual.linearEquiv_apply,
      map_sum, LinearMap.sum_apply]
    simp only [Hopf.Dual.linearEquiv_apply, groupForm_single]
    rw [Fintype.sum_eq_single g⁻¹ fun x hx => if_neg fun h => hx (by rw [h, inv_inv]),
      if_pos (inv_inv g).symm]
    simp
  rw [this, inl_one]

end GroupDouble

section Bracket

variable {k H ι : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Fintype ι]

/-- In a commutative Hopf algebra the power of the balancing element of a knot diagram can be
moved into the linear form. -/
theorem bracket_knot_eq_bracket_one (lam : H →ₗ[k] k) (G : Hˣ) (s t : ι → H) {m : ℕ}
    (pos : Fin m → Bool) (W : Fin 1 → ℤ) (code : Fin 1 → List (Fin m × Bool × ℤ)) :
    Hennings.bracket lam G s t pos W code =
      Hennings.bracket (lam ∘ₗ LinearMap.mulLeft k ↑(G ^ (1 - W 0))) 1 s t pos W code := by
  have hpow : ∀ (h : ℤ) (x : H), Hennings.antipodePow k G h x =
      Hennings.antipodePow k (1 : Hˣ) h x := fun h x => by
    simp only [Hennings.antipodePow]
    rw [mul_comm (↑(G ^ (h / 2)) : H), mul_assoc, ← Units.val_mul, ← zpow_add]
    simp
  have hword : ∀ f (l : List (Fin m × Bool × ℤ)), Hennings.word k G s t pos f l =
      Hennings.word k (1 : Hˣ) s t pos f l := fun f l => by
    simp only [Hennings.word]
    exact congrArg List.prod (List.map_congr_left fun p _ => by simp [Hennings.bead, hpow])
  simp only [Hennings.bracket, Fin.prod_univ_one, hword, one_zpow, Units.val_one, one_mul,
    LinearMap.comp_apply, LinearMap.mulLeft_apply]

end Bracket

section Sign

variable {k : Type*} [Field k]

/-- The units of the integers are `1` and `-1`. -/
theorem units_univ : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide

/-- The integral of the double of the group of order two at the unit, at `χ ⊗ g` and at the
product of the Drinfeld element with it. -/
theorem pairingForm_sign_values (χ : MonoidAlgebra k ℤˣ →ₐ[k] k)
    (hχ : χ (MonoidAlgebra.single (-1) 1) = -1) :
    let lam₀ := pairingForm k (MonoidAlgebra k ℤˣ) (coeffOne k ℤˣ) (groupSum k ℤˣ)
    let c := inl k _ ((Hopf.Dual.linearEquiv k _).symm χ.toLinearMap) *
      inr k (MonoidAlgebra k ℤˣ) (MonoidAlgebra.single (-1) 1)
    lam₀ 1 = 2 ∧ lam₀ c = 0 ∧
      lam₀ (drinfeldElement k (rMatrix k (MonoidAlgebra k ℤˣ)) * c) = -1 := by
  intro lam₀ c
  have hform : ∀ (f : Hopf.Dual k (MonoidAlgebra k ℤˣ)) (y : ℤˣ),
      lam₀ (inl k _ f * inr k _ (MonoidAlgebra.single y 1)) =
        (f (MonoidAlgebra.single 1 1) + f (MonoidAlgebra.single (-1) 1)) *
          if y = 1 then 1 else 0 := fun f y => by
    rw [pairingForm_inl_mul_inr, coeffOne_single]
    congr 1
    rw [groupSum, ← Hopf.Dual.linearEquiv_apply, map_sum, units_univ,
      Finset.sum_pair (by decide)]
    simp [Hopf.Dual.linearEquiv_apply]
  refine ⟨?_, ?_, ?_⟩
  · have h := hform 1 1
    rw [← MonoidAlgebra.one_def, inl_one, inr_one, one_mul] at h
    rw [h]
    norm_num [Hopf.Dual.one_apply]
  · rw [hform, if_neg (by decide), mul_zero]
  · rw [drinfeldElement_rMatrix_group, Finset.sum_mul, map_sum, units_univ,
      Finset.sum_pair (by decide)]
    have hmul : ∀ g : ℤˣ, inl k _ (groupForm k ℤˣ g⁻¹) *
        inr k (MonoidAlgebra k ℤˣ) (MonoidAlgebra.single g 1) * c =
        inl k _ (groupForm k ℤˣ g⁻¹ * (Hopf.Dual.linearEquiv k _).symm χ.toLinearMap) *
          inr k (MonoidAlgebra k ℤˣ) (MonoidAlgebra.single (g * -1) 1) := fun g => by
      rw [mul_assoc, ← mul_assoc (inr k _ _), groupDouble_mul_comm (inr k _ _) (inl k _ _),
        mul_assoc, inr_mul_inr, ← mul_assoc, inl_mul_inl, MonoidAlgebra.single_mul_single,
        one_mul]
    rw [hmul, hmul, hform, hform, dual_mul_single, dual_mul_single, dual_mul_single,
      dual_mul_single, groupForm_single, groupForm_single, groupForm_single, groupForm_single]
    simp [hχ, Hopf.Dual.linearEquiv_symm_apply]

/-- The antipode of the algebra of the group of order two is the identity, of trace two. -/
theorem trace_antipode_units :
    LinearMap.trace k (MonoidAlgebra k ℤˣ) (HopfAlgebra.antipode k) = 2 := by
  have h : (HopfAlgebra.antipode k : MonoidAlgebra k ℤˣ →ₗ[k] MonoidAlgebra k ℤˣ) =
      LinearMap.id := (MonoidAlgebra.basis ℤˣ k).ext fun g => by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one,
      Int.units_inv_eq_self, LinearMap.id_apply]
  rw [h, LinearMap.trace_id, Module.finrank_eq_card_basis (MonoidAlgebra.basis ℤˣ k)]
  simp

end Sign

section ProjectiveSpace

variable {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M]

omit [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] in
/-- Real projective space is connected. -/
theorem connectedSpace_of_homeomorph (hM : Nonempty (M ≃ₜ LensSpace 2 1)) : ConnectedSpace M :=
  have : ConnectedSpace (LensSpace 2 1) :=
    ComplexSphere.connectedSpace_of_isQuotientMap (f := LensSpace.mk 2 1) isQuotientMap_quotient_mk'
  hM.some.symm.surjective.connectedSpace hM.some.symm.continuous

/-- For the group of order two Kuperberg's invariant of real projective space is `2` for every
framing. -/
theorem isFramedValue_iff_eq_two {k : Type} [Field k] (h2 : (2 : k) ≠ 0)
    (hM : Nonempty (M ≃ₜ LensSpace 2 1)) {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} (hF : Manifold.IsFraming o F)
    (Q : _root_.Kuperberg.Integrals (fgObject k (MonoidAlgebra k ℤˣ)).X) (z : k) :
    Q.IsFramedValue k o F z ↔ z = 2 := by
  have := connectedSpace_of_homeomorph hM
  have hS : IsInvolutory k (MonoidAlgebra k ℤˣ) := isInvolutory_groupAlgebra
  have hd : (Module.finrank k (MonoidAlgebra k ℤˣ) : k) ≠ 0 := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis ℤˣ k)]
    simpa using h2
  obtain ⟨F₀, -, h₀⟩ :=
    FurtherProofs.KuperbergFramed.exists_isFramedValue_trace_antipode Q I M o hM
  rw [trace_antipode_units] at h₀
  have huniq : ∀ z, Q.IsFramedValue k o F z → z = 2 := fun z hz =>
    (hz.isValue hS hd).eq (h₀.isValue hS hd)
  refine ⟨huniq z, ?_⟩
  rintro rfl
  obtain ⟨z, hz, -⟩ :=
    AdditionalLemmas.Hennings.existsUnique_isFramedValue smul_id_tensorUnit_bijective Q.typed hF
  exact huniq z hz ▸ hz

/-- Real projective space, with either orientation, is surgery on the great circle with framing
`-2`. -/
theorem isSurgery_neg_two (hM : Nonempty (M ≃ₜ LensSpace 2 1)) (o : Manifold.Orientation I M) :
    Kirby.IsSurgery ⟨Knot.SphereTube.greatCircle, fun _ => -2⟩ M o := by
  obtain ⟨Y, _, _, _, _, _, o', Φ, hΦ⟩ := Skein.OtherBridge.exists_euclidean_model (I := I) (M := M)
    (by simp) o
  obtain ⟨π, hπ, ho⟩ :=
    FurtherProofs.KuperbergFramed.ProjectiveSpace.exists_projection_preserves o' two_pos
      (by decide) (Φ.symm.toHomeomorph.trans hM.some)
  have e : (coordSphere : _ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = complexCoordinates :=
    funext fun x => Subtype.ext rfl
  have h := FarFloer.LensSpace.isOrientedDehnSurgery_tube_zero (q := 1) (o := o')
    ⟨two_pos, π, e ▸ hπ, ho⟩
  have h' := h.neg_coefficients (p' := fun _ => -2) (q' := fun _ => 1) fun i => .inr <| by
    fin_cases i
    exact ⟨rfl, rfl⟩
  exact (h'.isSurgery_sphere ((Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl)).of_diffeomorphic
    ⟨Φ.symm, hΦ.diffeomorph_symm⟩

end ProjectiveSpace

/-- **The two invariants differ for some ribbon element.** Over a field in which `2` is not zero the
double of the algebra of the group of order two has a ribbon element `v` whose balancing element is
`β ⊗ b`, for the character `β` and the element `b` of the group which are not trivial. There are
right integrals `λ` on the double with `λ(v) λ(v⁻¹) = 1`. Kuperberg's invariant of real projective
space is `2` for every framing, whereas its Hennings invariant is `-2`, for each of these `λ`. Both
hold for either orientation. -/
theorem exists_isRibbonElement_isFramedValue_iff_isValue_iff {k : Type} [Field k]
    (h2 : (2 : k) ≠ 0) :
    ∃ (v : DrinfeldDouble k (MonoidAlgebra k ℤˣ)) (β : Hopf.Dual k (MonoidAlgebra k ℤˣ))
      (b : MonoidAlgebra k ℤˣ),
      IsRibbonElement k (rMatrix k (MonoidAlgebra k ℤˣ)) v ∧
      balancingElement k (rMatrix k (MonoidAlgebra k ℤˣ)) v = β ⊗ₜ[k] b ∧
      IsGroupLikeElem k β ∧ β ≠ 1 ∧ IsGroupLikeElem k b ∧ b ≠ 1 ∧
      (∃ lam : DrinfeldDouble k (MonoidAlgebra k ℤˣ) →ₗ[k] k,
        IsRightIntegralOn k lam ∧ lam v * lam (Ring.inverse v) = 1) ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M],
        Nonempty (M ≃ₜ LensSpace 2 1) → ∀ o : Manifold.Orientation (𝓡∂ 3) M,
          (∀ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) p,
            Manifold.IsFraming o F →
              ∀ (Q : _root_.Kuperberg.Integrals (fgObject k (MonoidAlgebra k ℤˣ)).X) (z : k),
                Q.IsFramedValue k o F z ↔ z = 2) ∧
          ∀ lam : DrinfeldDouble k (MonoidAlgebra k ℤˣ) →ₗ[k] k,
            IsRightIntegralOn k lam → lam v * lam (Ring.inverse v) = 1 →
            ∀ G : (DrinfeldDouble k (MonoidAlgebra k ℤˣ))ˣ,
              (G : DrinfeldDouble k (MonoidAlgebra k ℤˣ)) =
                balancingElement k (rMatrix k (MonoidAlgebra k ℤˣ)) v →
              ∀ (ι : Type) [Fintype ι] (s t : ι → DrinfeldDouble k (MonoidAlgebra k ℤˣ)),
                rMatrix k (MonoidAlgebra k ℤˣ) = ∑ j, s j ⊗ₜ[k] t j →
                ∀ z : k, Hennings.IsValue lam G s t v M o z ↔ z = -2 := by
  classical
  let χ : MonoidAlgebra k ℤˣ →ₐ[k] k := MonoidAlgebra.lift k k ℤˣ
    ((Int.castRingHom k).toMonoidHom.comp (Units.coeHom ℤ))
  have hχ : χ (MonoidAlgebra.single (-1) 1) = -1 := by simp [χ]
  let β := (Hopf.Dual.linearEquiv k _).symm χ.toLinearMap
  let c := inl k _ β * inr k (MonoidAlgebra k ℤˣ) (MonoidAlgebra.single (-1) 1)
  let u := drinfeldElement k (rMatrix k (MonoidAlgebra k ℤˣ))
  let lam₀ := pairingForm k (MonoidAlgebra k ℤˣ) (coeffOne k ℤˣ) (groupSum k ℤˣ)
  obtain ⟨h1, hc0, hv0⟩ := pairingForm_sign_values χ hχ
  change lam₀ 1 = 2 at h1
  change lam₀ c = 0 at hc0
  change lam₀ (u * c) = -1 at hv0
  have hβ : IsGroupLikeElem k β := Hopf.Dual.isGroupLikeElem_of_algHom χ
  have hb : IsGroupLikeElem k (MonoidAlgebra.single (-1 : ℤˣ) (1 : k)) :=
    MonoidAlgebra.isGroupLikeElem_single_one _
  have hc : IsGroupLikeElem k c := (isGroupLikeElem_inl_iff.2 hβ).mul (isGroupLikeElem_inr_iff.2 hb)
  have hcc : c * c = 1 := by
    have hχ2 : β * β = 1 := dual_ext_single fun g => by
      rw [dual_mul_single, Hopf.Dual.one_apply, MonoidAlgebra.counit_single]
      rcases Int.units_eq_one_or g with rfl | rfl <;>
        simp [β, χ, Hopf.Dual.linearEquiv_symm_apply]
    rw [mul_assoc, ← mul_assoc (inr k _ _), groupDouble_mul_comm (inr k _ _) (inl k _ _),
      mul_assoc, inr_mul_inr, ← mul_assoc, inl_mul_inl, hχ2, inl_one, one_mul,
      MonoidAlgebra.single_mul_single]
    simp [← MonoidAlgebra.one_def, inr_one]
  have huu : u * u = 1 := drinfeldElement_mul_self Int.units_mul_self
  have hv := isRibbonElement_drinfeldElement_mul hc hcc
  have hvv : u * c * (u * c) = 1 := by
    rw [mul_assoc, ← mul_assoc c, groupDouble_mul_comm c u, mul_assoc, hcc, mul_one, huu]
  have hinv : Ring.inverse (u * c) = u * c := by
    rw [← one_mul (Ring.inverse (u * c)), ← hvv, mul_assoc,
      Ring.mul_inverse_cancel _ hv.isUnit_ribbon, mul_one]
  have hlam₀ : IsRightIntegralOn k lam₀ :=
    isRightIntegralOn_pairingForm isRightIntegralOn_coeffOne isLeftIntegral_groupSum
  have hex : ∃ lam : DrinfeldDouble k (MonoidAlgebra k ℤˣ) →ₗ[k] k,
      IsRightIntegralOn k lam ∧ lam (u * c) * lam (Ring.inverse (u * c)) = 1 :=
    ⟨lam₀, hlam₀, by rw [hinv, hv0]; norm_num⟩
  refine ⟨u * c, β, MonoidAlgebra.single (-1) 1, hv,
    (balancingElement_drinfeldElement_mul hc hcc).trans (inl_mul_inr k _ _ _), hβ, ?_, hb, ?_, hex,
    fun M _ _ _ _ _ _ hM o => ⟨fun F hF Q z => isFramedValue_iff_eq_two h2 hM hF Q z, ?_⟩⟩
  · intro h
    have h' := congrArg
      (fun f : Hopf.Dual k (MonoidAlgebra k ℤˣ) => f (MonoidAlgebra.single (-1) 1)) h
    simp only [β, Hopf.Dual.linearEquiv_symm_apply, AlgHom.toLinearMap_apply, hχ,
      Hopf.Dual.one_apply, MonoidAlgebra.counit_single, CommSemiring.counit_apply] at h'
    exact h2 (by linear_combination -h')
  · intro h
    have h' := congrArg (coeffOne k ℤˣ) h
    rw [coeffOne_single, MonoidAlgebra.one_def, coeffOne_single, if_neg (by decide),
      if_pos rfl] at h'
    exact zero_ne_one h'
  intro lam hlam hnorm G hG ι _ s t hR
  have := connectedSpace_of_homeomorph hM
  have := ChartedSpace.secondCountableTopology_of_compactSpace (𝓡∂ 3) M
  have hGc : (G : DrinfeldDouble k (MonoidAlgebra k ℤˣ)) = c :=
    hG.trans (balancingElement_drinfeldElement_mul hc hcc)
  have hL := isSurgery_neg_two hM o
  have hne : ∀ {μ : DrinfeldDouble k (MonoidAlgebra k ℤˣ) →ₗ[k] k},
      μ (u * c) * μ (Ring.inverse (u * c)) = 1 → μ (u * c) * μ (Ring.inverse (u * c)) ≠ 0 :=
    fun h => by
      rw [h]
      exact one_ne_zero
  -- some integral has a Hennings value which is not zero
  obtain ⟨rev, hT⟩ := _root_.Kuperberg.exists_isFramedValue_and_isValue_drinfeldDouble_proved
  obtain ⟨-, ⟨Q⟩, h3⟩ := hT k (MonoidAlgebra k ℤˣ)
  obtain ⟨G', β', b', hG', hβ', hb', -, h4⟩ := h3 (u * c) hv
  obtain rfl : G' = G := Units.ext (hG'.trans hG.symm)
  obtain ⟨μ, hμ, hμ1, h5⟩ := h4 hex
  obtain ⟨F, hF, z₁, n, hK, hH⟩ := h5 ι s t hR M (bif rev then -o else o) o (by
    cases rev
    · exact o.preservesAt_id
    · exact Manifold.Orientation.neg_reverses_iff.2 o.preservesAt_id)
  have h0 : ¬ Hennings.IsValue μ G' s t (u * c) M o 0 := fun h => by
    have hβb : β' b' ≠ 0 := fun h' => one_ne_zero (α := k) <| by
      rw [← Hopf.Dual.apply_one_of_isGroupLikeElem hβ', ← hb'.mul_antipode_cancel,
        Hopf.Dual.apply_mul_of_isGroupLikeElem hβ', h', zero_mul]
    refine mul_ne_zero (zpow_ne_zero n hβb) ?_ ((hH 0).1 h).symm
    rw [(isFramedValue_iff_eq_two h2 hM hF Q z₁).1 (hK Q)]
    exact h2
  -- so the rotation number of a diagram of the great circle with framing `-2` is odd
  obtain ⟨z₂, hz₂⟩ := Hennings.exists_isLinkValue
    (L := ⟨Knot.SphereTube.greatCircle, fun _ : Fin 1 => -2⟩) (s := s) (t := t) (G := G')
    (by rw [← hR]; exact hv) (by rw [← hR]; exact hG) hμ (hne hμ1)
  obtain ⟨hfin, hv', hG'', ⟨K, D, b, m, pos, W, code, hKL, hD, hfr, hread, hz⟩, -, -⟩ := id hz₂
  let _ : CommRing (DrinfeldDouble k (MonoidAlgebra k ℤˣ)) :=
    { (inferInstance : Ring (DrinfeldDouble k (MonoidAlgebra k ℤˣ))) with
      mul_comm := groupDouble_mul_comm }
  have hu := isRibbonElement_drinfeldElement_rMatrix_group k ℤˣ
  have hiu : Ring.inverse (drinfeldElement k (rMatrix k (MonoidAlgebra k ℤˣ))) ^ 2 = 1 := by
    have h : Ring.inverse u = u := by
      rw [← one_mul (Ring.inverse u), ← huu, mul_assoc,
        Ring.mul_inverse_cancel _ hu.isUnit_ribbon, mul_one]
    rw [pow_two]
    exact (congrArg₂ (· * ·) h h).trans huu
  have hbr : ∀ ν : DrinfeldDouble k (MonoidAlgebra k ℤˣ) →ₗ[k] k,
      Hennings.bracket ν G' s t pos W code =
        ν ((G' ^ (1 - W 0) : (DrinfeldDouble k (MonoidAlgebra k ℤˣ))ˣ) :
          DrinfeldDouble k (MonoidAlgebra k ℤˣ)) := fun ν => by
    rw [bracket_knot_eq_bracket_one, hread.bracket_knot_of_comm s t _
      (hR ▸ hu.toIsUniversalRMatrix) (by rw [← hR]; exact hu.antipode_eq), ← hR, hfr 0]
    simp [hiu]
  have hex₀ : ∀ {ν : DrinfeldDouble k (MonoidAlgebra k ℤˣ) →ₗ[k] k}, IsRightIntegralOn k ν →
      ∃ a : k, ν = a • lam₀ := fun hν =>
    hlam₀.exists_eq_smul (fun h => h2 (by rw [← h1, h, LinearMap.zero_apply])) hν
  have hone : ((G' ^ (1 - W 0) : (DrinfeldDouble k (MonoidAlgebra k ℤˣ))ˣ) :
      DrinfeldDouble k (MonoidAlgebra k ℤˣ)) = 1 := by
    have hG2 : G' ^ (2 : ℤ) = 1 := Units.ext (by
      rw [zpow_two, Units.val_mul, hGc, hcc, Units.val_one])
    rcases Int.even_or_odd' (1 - W 0) with ⟨r, hr | hr⟩
    · rw [hr, zpow_mul, hG2, one_zpow, Units.val_one]
    · obtain ⟨a, rfl⟩ := hex₀ hμ
      have hac : (a • lam₀) c = 0 := by rw [LinearMap.smul_apply, hc0, smul_zero]
      refine absurd ⟨1, _, hL, ?_⟩ h0
      rwa [hz, hbr, hr, zpow_add, zpow_mul, hG2, one_zpow, one_mul, zpow_one, hGc, hac,
        mul_zero] at hz₂
  have hval : Hennings.IsValue lam G' s t (u * c) M o (-2) := by
    obtain ⟨a, rfl⟩ := hex₀ hlam
    have ha : a ≠ 0 := fun h => hne hnorm (by simp [h])
    refine ⟨1, _, hL, hfin, hv', hG'', ⟨K, D, b, m, pos, W, code, hKL, hD, hfr, hread, ?_⟩, hlam,
      hne hnorm⟩
    rw [hbr, hone, Hennings.posInertia_linkingMatrix_fin_one,
      Hennings.negInertia_linkingMatrix_fin_one, hinv]
    simp [h1, hv0, ha]
  obtain ⟨G₂, hG₂, -, ⟨z₀, -, hz₀⟩, -⟩ :=
    Hennings.existsUnique_isValue_and_eq_of_homeomorphPreserves_proved k _ _ (u * c) hv s t hR lam
      hlam (fun h => hne hnorm (by simp [h])) (hne hnorm) M o
  obtain rfl : G' = G₂ := Units.ext (hG.trans hG₂.symm)
  exact fun z => ⟨fun h => (hz₀ z h).trans (hz₀ _ hval).symm, fun h => h ▸ hval⟩

end FieldTheoryResults.Kuperberg
