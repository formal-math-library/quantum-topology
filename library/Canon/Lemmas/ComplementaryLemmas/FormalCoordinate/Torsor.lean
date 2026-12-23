/-
The formal coordinate systems on the affine line as a torsor.
-/
import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Canon.Lemmas.ComplementaryLemmas.FormalCoordinate.Line
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction

/-!
# The torsor of formal coordinate systems on the affine line

The changes `φ` of a formal coordinate act on the formal coordinate systems `x(t)` of the affine
line by `x(t) ↦ x(φ(t))`.  This makes the space of coordinate systems a torsor over the line.  Its
tangent bundle is trivialised by the Lie algebra of derivations of `k⟦t⟧`, which contains the Lie
algebra of the group as the derivations that vanish at the origin, and on those the two actions
agree.

## Main results

All names are in `ComplementaryLemmas.FormalCoordinate`.

* `isTorsor_lineComodule`: the torsor.
* `map_coaction_frame`: the action sends `x(t)` to `x(φ(t))`.
* `lieChange`, `exists_lieChange_eq_iff`: the Lie algebra of the group.
* `lineAction_lieChange`: the action of the derivations extends the derivative of the action of the
  group.
-/

noncomputable section

universe u

open HopfAlgebra PowerSeries TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

namespace ComplementaryLemmas.FormalCoordinate

variable (k : Type u) [Field k]

/-- A change `φ` of the formal coordinate sends the coordinate system `x(t)` to `x(φ(t))`. -/
def lineComodule : RightComodule k (ChangeRing k) (LineRing k) :=
  (RightComodule.isAlgebraCoaction_trivialAlgebra (k := k) (H := ChangeRing k)
    (A := Polynomial k)).relTensor (fun _ ↦ rfl) (isAlgebraCoaction_regular k (ChangeRing k))
      (isTorsor_regular k (ChangeRing k)).isInvariantOver

/-- The action is by maps of algebras. -/
theorem isAlgebraCoaction_lineComodule : (lineComodule k).IsAlgebraCoaction :=
  (RightComodule.isAlgebraCoaction_trivialAlgebra (k := k) (H := ChangeRing k)
    (A := Polynomial k)).isAlgebraCoaction_relTensor _ _ _

/-- **The coordinate systems of the line are a torsor** under the changes of coordinate. -/
theorem isTorsor_lineComodule : (isAlgebraCoaction_lineComodule k).IsTorsor (Polynomial k) :=
  (isTorsor_regular k (ChangeRing k)).baseChange (Polynomial k)

section Substitution

variable (A : Type u) [CommRing A] [Algebra k A]

/-- The universal change of coordinate as a series over a tensor product. -/
def pairSeries : (A ⊗[k] ChangeRing k)⟦X⟧ :=
  (series k).map (includeRight : ChangeRing k →ₐ[k] A ⊗[k] ChangeRing k).toRingHom

/-- The universal change of coordinate may be substituted. -/
theorem hasSubst_pairSeries : HasSubst (pairSeries k A) :=
  HasSubst.of_constantCoeff_zero' (by simp [pairSeries, series])

/-- The map that sends a series `x(t)` over `A` to `x(φ(t))`, with `φ` the universal change of
coordinate. -/
def substPair : A⟦X⟧ →+* (A ⊗[k] ChangeRing k)⟦X⟧ :=
  (substAlgHom (R := A ⊗[k] ChangeRing k) (hasSubst_pairSeries k A)).toRingHom.comp
    (PowerSeries.map (includeLeft : A →ₐ[k] A ⊗[k] ChangeRing k).toRingHom)

/-- The map is a substitution. -/
theorem substPair_apply (x : A⟦X⟧) : substPair k A x =
    (x.map (includeLeft : A →ₐ[k] A ⊗[k] ChangeRing k).toRingHom).subst (pairSeries k A) := by
  rw [← coe_substAlgHom (hasSubst_pairSeries k A)]
  rfl

end Substitution

/-- **The coaction sends the universal coordinate system `x(t)` to `x(φ(t))`**, with `φ` the
universal change of coordinate. -/
theorem map_coaction_frame :
    (frame k).map (isAlgebraCoaction_lineComodule k).algHom.toRingHom =
      substPair k (LineRing k) (frame k) := by
  let j : ChangeRing k ⊗[k] ChangeRing k →ₐ[k] LineRing k ⊗[k] ChangeRing k :=
    Algebra.TensorProduct.map includeRight (AlgHom.id k _)
  have hX : (isAlgebraCoaction_lineComodule k).algHom (Polynomial.X ⊗ₜ 1) =
      (Polynomial.X ⊗ₜ 1) ⊗ₜ 1 :=
    RightComodule.IsAlgebraCoaction.relTensorAlgHom_tmul_one _ _ _ _ _
  have hj : (isAlgebraCoaction_lineComodule k).algHom.comp includeRight =
      j.comp (Bialgebra.comulAlgHom k (ChangeRing k)) := AlgHom.ext fun a ↦
    RightComodule.IsAlgebraCoaction.relTensorAlgHom_one_tmul _ _ _ _ _
  have hmap : ∀ {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
      (f : ChangeRing k →ₐ[k] A) (g : A →ₐ[k] B),
      ((series k).map f.toRingHom).map g.toRingHom = (series k).map (g.comp f).toRingHom :=
    fun f g ↦ PowerSeries.ext fun n ↦ by simp
  have hs : HasSubst ((series k).map
      (includeRight : ChangeRing k →ₐ[k] ChangeRing k ⊗[k] ChangeRing k).toRingHom) :=
    HasSubst.of_constantCoeff_zero' (by simp [series])
  rw [substPair_apply, frame, map_add, map_add, map_C, map_C, hmap, hj, ← hmap, map_comul_series,
    subst_add (hasSubst_pairSeries k _), subst_C]
  refine congrArg₂ (· + ·) (congrArg _ hX) ((map_subst hs _).trans (congrArg₂ subst ?_ ?_))
  · exact (hmap _ _).trans (congrArg (fun f ↦ (series k).map (AlgHom.toRingHom f))
      (AlgHom.ext fun a ↦ by simp [j]))
  · exact (hmap _ _).trans ((congrArg (fun f ↦ (series k).map (AlgHom.toRingHom f))
      (AlgHom.ext fun a ↦ by simp [j])).trans (hmap _ _).symm)

variable {k}

/-- The series `f` of a tangent vector `t + ε f(t)` of the group of changes of coordinate. -/
def tangentSeries (ξ : PointDerivation k (ChangeRing k)) : k⟦X⟧ :=
  mk fun n ↦ PointDerivation.toForm k _ ξ (coeff n (series k))

section Second

variable {A H : Type u} [CommRing A] [Algebra k A] [CommRing H] [HopfAlgebra k H]

variable (A) in
/-- A tangent vector applied to the second of two factors. -/
def onSecond (ξ : PointDerivation k H) : A ⊗[k] H →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap ∘ₗ (PointDerivation.toForm k _ ξ).lTensor A

variable (k A H) in
/-- The second of two factors at the unit. -/
def atOne : A ⊗[k] H →ₐ[k] A :=
  (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.counitAlgHom k H))

/-- The Leibniz rule at the unit. -/
theorem onSecond_mul (ξ : PointDerivation k H) (z w : A ⊗[k] H) :
    onSecond A ξ (z * w) = atOne k A H z * onSecond A ξ w + atOne k A H w * onSecond A ξ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, mul_add, hx, hy]; ring
  | tmul a f =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, add_mul, hx, hy]; ring
    | tmul b g =>
      simp only [onSecond, atOne, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, PointDerivation.toForm_mul,
        TensorProduct.rid_tmul, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_tmul, Bialgebra.counitAlgHom_apply,
        Algebra.smul_def, map_add, map_mul]
      ring

end Second

section FirstOrder

variable {A : Type u} [CommRing A] [Algebra k A]

/-- A series is found back at the unit of the group. -/
theorem atOne_coeff_substPair (x : A⟦X⟧) (n : ℕ) :
    atOne k A _ (coeff n (substPair k A x)) = coeff n x := by
  have hφ : (pairSeries k A).map (atOne k A (ChangeRing k)).toRingHom = X := by
    have h : (atOne k A (ChangeRing k)).comp includeRight =
        (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k (ChangeRing k)) :=
      AlgHom.ext fun a ↦ by simp [atOne, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
    have h' := congrArg (PowerSeries.map (Algebra.ofId k A).toRingHom) (map_counit_series (k := k))
    rw [map_X] at h'
    refine Eq.trans ?_ h'
    ext n
    exact DFunLike.congr_fun h (coeff n (series k))
  have h : (substPair k A x).map (atOne k A (ChangeRing k)).toRingHom = x := by
    rw [substPair_apply]
    refine (map_subst (hasSubst_pairSeries k A) _).trans ?_
    refine (congrArg₂ subst hφ (PowerSeries.ext fun n ↦ ?_)).trans (X_subst x)
    simp [atOne]
  exact congrArg (coeff n) h

/-- Constants are kept. -/
theorem substPair_C (c : A) : substPair k A (C c) = C (c ⊗ₜ 1) := by
  rw [substPair_apply, map_C, subst_C]
  rfl

/-- The first order part of the map `x(t) ↦ x(φ(t))` at the unit of the group. -/
def firstOrder (ξ : PointDerivation k (ChangeRing k)) : Derivation A A⟦X⟧ A⟦X⟧ :=
  Derivation.mk'
    { toFun x := mk fun n ↦ onSecond _ ξ (coeff n (substPair k A x))
      map_add' x y := by ext n; simp
      map_smul' c x := by
        ext n
        rw [smul_eq_C_mul, map_mul, substPair_C, coeff_mk, coeff_C_mul, onSecond_mul]
        simp [atOne, onSecond, PointDerivation.toForm_one] }
    fun x y ↦ by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, map_mul, coeff_mul, map_sum,
        onSecond_mul, atOne_coeff_substPair, smul_eq_mul, map_add, Finset.sum_add_distrib]
      rw [← Finset.Nat.sum_antidiagonal_swap
        (f := fun i ↦ coeff i.1 y * onSecond A ξ (coeff i.2 (substPair k A x)))]
      rfl

end FirstOrder

/-- To first order `x(t)` is moved by `f(t) x'(t)`, for the tangent vector `t + ε f(t)`. -/
theorem firstOrder_apply {A : Type u} [CommRing A] [Algebra k A]
    (ξ : PointDerivation k (ChangeRing k)) (x : A⟦X⟧) :
    firstOrder ξ x = (tangentSeries ξ).map (algebraMap k A) * d⁄dX A x := by
  rw [derivation_powerSeries_apply, mul_comm]
  congr 1
  ext n
  have h : substPair k A X = pairSeries k A := by
    rw [substPair_apply, map_X, subst_X (hasSubst_pairSeries k A)]
  simp [firstOrder, h, pairSeries, onSecond, tangentSeries, Algebra.algebraMap_eq_smul_one]

/-- **The derivative of the action of the changes of coordinate**: the tangent vector `t + ε f(t)`
moves the coordinate system `x(t)` by `f(t) x'(t)`. -/
theorem vectorField_lineComodule (ξ : PointDerivation k (ChangeRing k)) :
    GroupSchemeAction.vectorField (isAlgebraCoaction_lineComodule k) ξ =
      vectorField k ((tangentSeries ξ).map (algebraMap k (LineRing k))) := by
  refine derivation_ext fun n ↦ ?_
  rw [← coeff_onCoefficients (vectorField k _), onCoefficients_vectorField_frame,
    ← firstOrder_apply]
  refine (congrArg (fun x ↦ onSecond _ ξ (coeff n x)) (map_coaction_frame k)).trans ?_
  simp [firstOrder]

/-- Different derivations of `k⟦t⟧` give different vector fields. -/
theorem lineAction_injective : Function.Injective (lineAction k) := fun v w h ↦ by
  have : Nontrivial (LineRing k) :=
    (lineLift (k := k) (X : k⟦X⟧) (by simp)).toRingHom.domain_nontrivial
  have h1 := (vectorField k).injective h
  have h2 : v X = w X := by
    refine neg_injective (PowerSeries.ext fun n ↦ (algebraMap k (LineRing k)).injective ?_)
    simpa only [coeff_map] using congrArg (coeff n) h1
  exact Derivation.ext fun f ↦ by
    rw [derivation_powerSeries_apply v, derivation_powerSeries_apply w, h2]

/-- The derivation of `k⟦t⟧` given by a tangent vector acts as that vector does. -/
theorem lineAction_neg_tangentSeries (ξ : PointDerivation k (ChangeRing k)) :
    lineAction k (-tangentSeries ξ • d⁄dX k) =
      GroupSchemeAction.vectorField (isAlgebraCoaction_lineComodule k) ξ := by
  rw [vectorField_lineComodule]
  change vectorField k ((-(-tangentSeries ξ • d⁄dX k X)).map _) = _
  rw [derivative_X, smul_eq_mul, mul_one, neg_neg]

variable (k) in
/-- **The Lie algebra of the group of changes of coordinate** in the derivations of `k⟦t⟧`. -/
def lieChange : PointDerivation k (ChangeRing k) →ₗ⁅k⁆ Derivation k k⟦X⟧ k⟦X⟧ where
  toFun ξ := -tangentSeries ξ • d⁄dX k
  map_add' ξ η := lineAction_injective <| by
    rw [map_add, lineAction_neg_tangentSeries, lineAction_neg_tangentSeries,
      lineAction_neg_tangentSeries, map_add]
  map_smul' c ξ := lineAction_injective <| by
    rw [RingHom.id_apply, lineAction_neg_tangentSeries, map_smul (lineAction k) c,
      lineAction_neg_tangentSeries, map_smul]
  map_lie' {ξ η} := lineAction_injective <| by
    rw [LieHom.map_lie, lineAction_neg_tangentSeries, lineAction_neg_tangentSeries,
      lineAction_neg_tangentSeries, LieHom.map_lie]

variable (k) in
/-- The action of the derivations extends the derivative of the action of the group. -/
theorem lineAction_lieChange (ξ : PointDerivation k (ChangeRing k)) :
    lineAction k (lieChange k ξ) =
      GroupSchemeAction.vectorField (isAlgebraCoaction_lineComodule k) ξ :=
  lineAction_neg_tangentSeries ξ

/-- Every series without constant term is that of a tangent vector. -/
theorem exists_tangentSeries_eq {f : k⟦X⟧} (hf : constantCoeff f = 0) :
    ∃ ξ : PointDerivation k (ChangeRing k), tangentSeries ξ = f := by
  let φ : ChangeRing k →ₐ[k] TrivSqZeroExt k k :=
    lift (fun n ↦ TrivSqZeroExt.inl (coeff (n + 1) X) + TrivSqZeroExt.inr (coeff (n + 1) f))
      (by rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]; simp)
  have hφ : (TrivSqZeroExt.fstHom k k k).comp φ = Bialgebra.counitAlgHom k (ChangeRing k) := by
    refine algHom_ext fun n ↦ ?_
    have h := congrArg (coeff (n + 1)) (map_counit_series (k := k))
    rw [coeff_map, series, coeff_succ_X_mul, coeff_mk] at h
    simpa [φ] using h.symm
  have hfst : ∀ a, (φ a).fst = Coalgebra.counit a := fun a ↦ DFunLike.congr_fun hφ a
  refine ⟨.mk (TrivSqZeroExt.sndHom k k ∘ₗ φ.toLinearMap) fun a b ↦ ?_, PowerSeries.ext fun n ↦ ?_⟩
  · change (φ (a * b)).snd = _ * (φ b).snd + (φ a).snd * _
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    rfl
  · rw [tangentSeries, coeff_mk, PointDerivation.toForm_mk, LinearMap.comp_apply]
    cases n with
    | zero =>
      rw [series, coeff_zero_X_mul, map_zero, map_zero, coeff_zero_eq_constantCoeff_apply, hf]
    | succ n =>
      rw [series, coeff_succ_X_mul, coeff_mk, AlgHom.toLinearMap_apply, lift_coordinate]
      simp

/-- The Lie algebra of the group of changes of coordinate is that of the vector fields on the formal
disc that vanish at the origin. -/
theorem exists_lieChange_eq_iff (v : Derivation k k⟦X⟧ k⟦X⟧) :
    (∃ ξ, lieChange k ξ = v) ↔ constantCoeff (v X) = 0 := by
  constructor
  · rintro ⟨ξ, rfl⟩
    change constantCoeff (-tangentSeries ξ * d⁄dX k X) = 0
    simp [tangentSeries, series]
  · intro h
    obtain ⟨ξ, hξ⟩ := exists_tangentSeries_eq (f := -v X) (by rw [map_neg, h, neg_zero])
    refine ⟨ξ, Derivation.ext fun f ↦ ?_⟩
    change -tangentSeries ξ * d⁄dX k f = v f
    rw [hξ, neg_neg, derivation_powerSeries_apply v f, mul_comm]

end ComplementaryLemmas.FormalCoordinate
