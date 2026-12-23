/-
The vector fields on the space of formal coordinate systems are a completed tensor product.
-/
import Canon.Lemmas.ComplementaryLemmas.FormalCoordinate.Torsor

/-!
# The topology of the vector fields on the space of formal coordinate systems

The space of formal coordinate systems of the affine line has infinite dimension.  Its vector fields
have a topology in which those that kill finitely many functions form the neighbourhoods of zero.
The vector fields of the derivations of `k⟦t⟧`, with functions as coefficients, are dense, and they
have the topology of the formal power series.

## Main results

All names are in `ComplementaryLemmas.FormalCoordinate`.

* `exists_lineCombination_eq`: density.
* `mem_range_lTensor_of_forall_eq_zero`: the topology of the derivations of `k⟦t⟧`.
* `exists_lieChange_eq_of_forall`: the topology of the Lie algebra of the group of changes of
  coordinate.
-/

noncomputable section

universe u

open HopfAlgebra PowerSeries TensorProduct

namespace ComplementaryLemmas.FormalCoordinate

section Ring

variable {k : Type u} [CommRing k]

/-- A vector field kills a given function if it kills enough coefficients of the universal
coordinate system. -/
theorem exists_forall_derivation_eq_zero (f : LineRing k) :
    ∃ N, ∀ D : Derivation k (LineRing k) (LineRing k),
      (∀ n < N, D (coeff n (frame k)) = 0) → D f = 0 := by
  let B : Subalgebra k (LineRing k) :=
    { carrier := {f | ∃ N, ∀ D : Derivation k (LineRing k) (LineRing k),
        (∀ n < N, D (coeff n (frame k)) = 0) → D f = 0}
      mul_mem' := by
        rintro a b ⟨M, hM⟩ ⟨N, hN⟩
        refine ⟨max M N, fun D hD ↦ ?_⟩
        rw [D.leibniz, hM D fun n hn ↦ hD n (lt_max_of_lt_left hn),
          hN D fun n hn ↦ hD n (lt_max_of_lt_right hn), smul_zero, smul_zero, add_zero]
      add_mem' := by
        rintro a b ⟨M, hM⟩ ⟨N, hN⟩
        refine ⟨max M N, fun D hD ↦ ?_⟩
        rw [map_add, hM D fun n hn ↦ hD n (lt_max_of_lt_left hn),
          hN D fun n hn ↦ hD n (lt_max_of_lt_right hn), add_zero]
      algebraMap_mem' c := ⟨0, fun D _ ↦ D.map_algebraMap c⟩ }
  have hB : ∀ n, coeff n (frame k) ∈ B := fun n ↦ ⟨n + 1, fun D hD ↦ hD n n.lt_succ_self⟩
  obtain ⟨u, hu⟩ : IsUnit (coeff 1 (frame k)) := by
    rw [coeff_succ_frame]
    exact (isUnit_coordinate_zero k).map
      (Algebra.TensorProduct.includeRight : ChangeRing k →ₐ[k] LineRing k)
  have hinv : (↑u⁻¹ : LineRing k) ∈ B := ⟨2, fun D hD ↦ by
    rw [D.leibniz_of_mul_eq_one u.inv_mul, hu, hD 1 one_lt_two, smul_zero]⟩
  let x : PowerSeries B := mk fun n ↦ ⟨coeff n (frame k), hB n⟩
  have hx : IsUnit (coeff 1 x) := .of_mul_eq_one ⟨↑u⁻¹, hinv⟩ (Subtype.ext (by simp [x, ← hu]))
  let φ : LineRing k →ₐ[k] B := lineLift x hx
  have h : B.val.comp φ = AlgHom.id k (LineRing k) :=
    lineHom_ext fun n ↦ by simp [φ, lineLift_coeff_frame, x]
  have hf : f ∈ B := by
    have hf := DFunLike.congr_fun h f
    rw [AlgHom.id_apply] at hf
    exact hf ▸ (φ f).2
  exact hf

/-- The vector field of a series that vanishes to some order kills the first coefficients of the
universal coordinate system. -/
theorem vectorField_coeff_frame_eq_zero_iff {N : ℕ} (f : (LineRing k)⟦X⟧) :
    (∀ n < N, vectorField k f (coeff n (frame k)) = 0) ↔ ∀ n < N, coeff n f = 0 := by
  have h : ∀ n, vectorField k f (coeff n (frame k)) =
      coeff n (f * d⁄dX (LineRing k) (frame k)) := fun n ↦ by
    rw [← onCoefficients_vectorField_frame, coeff_onCoefficients]
  simp only [h, ← X_pow_dvd_iff]
  exact (isUnit_derivative_frame k).dvd_mul_right

/-- The value of a vector field at a coefficient of the universal coordinate system. -/
theorem derivation_coeff_frame (D : Derivation k (LineRing k) (LineRing k)) (n : ℕ) :
    D (coeff n (frame k)) = ∑ i ∈ Finset.antidiagonal n,
      coeff i.1 ((vectorField k).symm D) * coeff i.2 (d⁄dX (LineRing k) (frame k)) := by
  rw [← coeff_mul, ← onCoefficients_vectorField_frame, coeff_onCoefficients,
    LinearEquiv.apply_symm_apply]

end Ring

section Field

variable {k : Type u} [Field k]

/-- Let a subspace `U` of `V` contain the common kernel of finitely many linear forms.  Then the
tensors in `A ⊗ V` that these forms kill lie in `A ⊗ U`. -/
theorem mem_range_lTensor_of_forms {A V : Type*} [AddCommGroup A] [Module k A] [AddCommGroup V]
    [Module k V] (c : ℕ → V →ₗ[k] k) {U : Submodule k V} {N : ℕ}
    (hU : ∀ v, (∀ n < N, c n v = 0) → v ∈ U) {x : A ⊗[k] V}
    (hx : ∀ n < N, TensorProduct.rid k A ((c n).lTensor A x) = 0) :
    x ∈ LinearMap.range (U.subtype.lTensor A) := by
  let e : V →ₗ[k] (Fin N → k) := LinearMap.pi fun n ↦ c n
  have he : LinearMap.ker e ≤ U := fun v hv ↦ hU v fun n hn ↦ congrFun hv ⟨n, hn⟩
  have h : x ∈ LinearMap.range ((LinearMap.ker e).subtype.lTensor A) := by
    rw [← LinearMap.exact_iff.1 (Module.Flat.lTensor_exact A
      (LinearMap.exact_subtype_ker_map e)), LinearMap.mem_ker]
    refine (TensorProduct.piScalarRight k k A (Fin N)).injective (funext fun n ↦ ?_)
    rw [map_zero, Pi.zero_apply, ← hx n n.2]
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | tmul h ξ => simp [e]
  obtain ⟨y, rfl⟩ := h
  exact ⟨(Submodule.inclusion he).lTensor A y, (LinearMap.lTensor_comp_apply ..).symm⟩

variable (k) in
/-- The coefficients of a vector field on the formal disc. -/
def fieldCoefficient (n : ℕ) : Derivation k k⟦X⟧ k⟦X⟧ →ₗ[k] k where
  toFun v := coeff n (v X)
  map_add' v w := by simp
  map_smul' c v := by simp

variable (k) in
/-- The combinations of the vector fields of the derivations of `k⟦t⟧`. -/
def lineCombination :
    LineRing k ⊗[k] Derivation k k⟦X⟧ k⟦X⟧ →ₗ[LineRing k] Derivation k (LineRing k) (LineRing k) :=
  (lineAction k : Derivation k k⟦X⟧ k⟦X⟧ →ₗ[k] _).liftBaseChange (LineRing k)

/-- The coefficients of the series of a combination. -/
theorem coeff_symm_lineCombination (x : LineRing k ⊗[k] Derivation k k⟦X⟧ k⟦X⟧) (n : ℕ) :
    coeff n ((vectorField k).symm (lineCombination k x)) =
      -TensorProduct.rid k (LineRing k) ((fieldCoefficient k n).lTensor _ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | tmul a v =>
    have h : (vectorField k).symm (lineAction k v) = (-(v X)).map (algebraMap k (LineRing k)) :=
      (vectorField k).symm_apply_apply _
    rw [lineCombination, LinearMap.liftBaseChange_tmul, map_smul, LieHom.coe_toLinearMap, h]
    rw [coeff_smul, coeff_map, map_neg, map_neg]
    exact (mul_neg a _).trans
      (congrArg Neg.neg ((mul_comm a _).trans (Algebra.smul_def (coeff n (v X)) a).symm))

/-- **The combinations of the vector fields of the derivations of `k⟦t⟧` are dense**: each vector
field agrees with one of them on given finitely many functions. -/
theorem exists_lineCombination_eq (D : Derivation k (LineRing k) (LineRing k))
    (s : Finset (LineRing k)) : ∃ x, ∀ f ∈ s, lineCombination k x f = D f := by
  choose N hN using fun f : LineRing k ↦ exists_forall_derivation_eq_zero f
  let M := s.sup N
  let y := (vectorField k).symm D
  let x : LineRing k ⊗[k] Derivation k k⟦X⟧ k⟦X⟧ :=
    ∑ n ∈ Finset.range M, (-coeff n y) ⊗ₜ ((X ^ n : k⟦X⟧) • d⁄dX k)
  have hx : ∀ n < M, coeff n ((vectorField k).symm (lineCombination k x)) = coeff n y := by
    intro n hn
    rw [coeff_symm_lineCombination]
    simp [x, fieldCoefficient, coeff_X_pow, hn]
  refine ⟨x, fun f hf ↦ sub_eq_zero.1 ?_⟩
  rw [← Derivation.sub_apply]
  refine hN f _ fun n hn ↦ ?_
  rw [Derivation.sub_apply, derivation_coeff_frame, derivation_coeff_frame, sub_eq_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hx i.1 (((Finset.mem_antidiagonal.1 hi).symm ▸ Nat.le_add_right _ _ : i.1 ≤ n).trans_lt
    (hn.trans_le (Finset.le_sup hf)))]

/-- **The topology of the derivations of `k⟦t⟧`**: a combination of their vector fields that kills
the first coefficients of the universal coordinate system is one of derivations that vanish to high
order. -/
theorem mem_range_lTensor_of_forall_eq_zero {U : Submodule k (Derivation k k⟦X⟧ k⟦X⟧)} {N : ℕ}
    (hU : ∀ v : Derivation k k⟦X⟧ k⟦X⟧, (∀ n < N, coeff n (v X) = 0) → v ∈ U)
    {x : LineRing k ⊗[k] Derivation k k⟦X⟧ k⟦X⟧}
    (hx : ∀ n < N, lineCombination k x (coeff n (frame k)) = 0) :
    x ∈ LinearMap.range (U.subtype.lTensor (LineRing k)) := by
  refine mem_range_lTensor_of_forms (fieldCoefficient k) hU fun n hn ↦ neg_eq_zero.1 ?_
  rw [← coeff_symm_lineCombination]
  refine (vectorField_coeff_frame_eq_zero_iff _).1 ?_ n hn
  rwa [LinearEquiv.apply_symm_apply]

variable (k) in
/-- The standard coordinate `t` of the line at the origin, as a point of the space of coordinate
systems. -/
def standardFrame : LineRing k →ₐ[k] k :=
  Algebra.TensorProduct.lift (Polynomial.aeval 0) (Bialgebra.counitAlgHom k (ChangeRing k))
    fun _ _ ↦ Commute.all _ _

/-- A tangent vector of the group is the value of its vector field at the standard coordinate. -/
theorem standardFrame_vectorField (ξ : PointDerivation k (ChangeRing k)) (f : ChangeRing k) :
    standardFrame k (GroupSchemeAction.vectorField (isAlgebraCoaction_lineComodule k) ξ (1 ⊗ₜ f)) =
      PointDerivation.toForm k _ ξ f := by
  have h := (RightComodule.isAlgebraCoaction_trivialAlgebra (k := k) (H := ChangeRing k)
    (A := Polynomial k)).relTensorAlgHom_one_tmul (fun _ ↦ rfl)
      (isAlgebraCoaction_regular k (ChangeRing k))
        (isTorsor_regular k (ChangeRing k)).isInvariantOver f
  have key : ∀ z : ChangeRing k ⊗[k] ChangeRing k, standardFrame k (TensorProduct.rid k _
      ((PointDerivation.toForm k _ ξ).lTensor _ (((Algebra.TensorProduct.includeRight :
        ChangeRing k →ₐ[k] LineRing k).toLinearMap).rTensor _ z))) = PointDerivation.toForm k _ ξ
          (TensorProduct.lid k _ (Coalgebra.counit.rTensor _ z)) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [standardFrame, mul_comm]
  refine (congrArg (fun z ↦ standardFrame k (TensorProduct.rid k _
    ((PointDerivation.toForm k _ ξ).lTensor _ z))) h).trans ((key _).trans ?_)
  change PointDerivation.toForm k _ ξ
    (TensorProduct.lid k _ (Coalgebra.counit.rTensor _ (Coalgebra.comul f))) = _
  rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- Different tangent vectors of the group give different derivations of `k⟦t⟧`. -/
theorem lieChange_injective : Function.Injective (lieChange k) := fun ξ η h ↦
  PointDerivation.ext fun f ↦ by
    rw [← standardFrame_vectorField, ← standardFrame_vectorField, ← lineAction_lieChange, h,
      lineAction_lieChange]

/-- **The topology of the Lie algebra of the group**: a derivation of `k⟦t⟧` that vanishes to high
order is a tangent vector of the group that kills given functions. -/
theorem exists_lieChange_eq_of_forall (T : Finset (ChangeRing k)) :
    ∃ N, ∀ v : Derivation k k⟦X⟧ k⟦X⟧, (∀ n < N, coeff n (v X) = 0) →
      ∃ ξ, lieChange k ξ = v ∧ ∀ f ∈ T, PointDerivation.toForm k _ ξ f = 0 := by
  choose N hN using fun f : ChangeRing k ↦ exists_forall_derivation_eq_zero (1 ⊗ₜ f : LineRing k)
  refine ⟨T.sup N + 1, fun v hv ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := (exists_lieChange_eq_iff v).2 <| by
    rw [← coeff_zero_eq_constantCoeff_apply, hv 0 (Nat.succ_pos _)]
  refine ⟨ξ, hξ, fun f hf ↦ ?_⟩
  rw [← standardFrame_vectorField, ← lineAction_lieChange, hξ, hN f _ fun n hn ↦ ?_, map_zero]
  refine (vectorField_coeff_frame_eq_zero_iff (N := N f) _).2 (fun m hm ↦ ?_) n hn
  rw [coeff_map, map_neg, hv m (hm.trans_le ((Finset.le_sup hf).trans (Nat.le_succ _))), neg_zero,
    map_zero]

end Field

end ComplementaryLemmas.FormalCoordinate
