/-
The group of changes of a formal coordinate and its action on vector fields.
-/
import Canon.Lemmas.ComplementaryLemmas.FormalCoordinate.Torsor
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction.Derivations
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The group of changes of a formal coordinate

A change `φ` of the formal coordinate acts on the functions on the formal disc, the power series, by
`f(t) ↦ f(φ⁻¹(t))`, and so on the derivations of the power series, the vector fields on the disc.
-/

noncomputable section

universe u

open HopfAlgebra PowerSeries TensorProduct WithConv

namespace ComplementaryLemmas.FormalCoordinate

variable {k : Type u} [Field k]

/-- Over an infinite field a function on the group of changes of coordinate that vanishes at all
points is zero. -/
theorem eq_zero_of_forall_apply_eq_zero [Infinite k] (f : ChangeRing k)
    (hf : ∀ x : ChangeRing k →ₐ[k] k, x f = 0) : f = 0 := by
  let L := Localization.Away (MvPolynomial.X 0 : MvPolynomial ℕ k)
  let i : MvPolynomial ℕ k →ₐ[k] ChangeRing k := IsScalarTower.toAlgHom k (MvPolynomial ℕ k) L
  obtain ⟨⟨p, m⟩, hp⟩ :=
    IsLocalization.surj (S := L) (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial ℕ k)) f
  change f * i m = i p at hp
  have hm : IsUnit (i m) := IsLocalization.map_units L m
  have hq : MvPolynomial.X 0 * p = 0 := MvPolynomial.funext fun c ↦ by
    rw [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases hc : c 0 = 0
    · rw [hc, zero_mul]
    · have h : (lift (k := k) c (isUnit_iff_ne_zero.2 hc)).comp i = MvPolynomial.aeval c :=
        MvPolynomial.algHom_ext fun n ↦
          (lift_coordinate c (isUnit_iff_ne_zero.2 hc) n).trans (MvPolynomial.aeval_X c n).symm
      have h' := DFunLike.congr_fun h p
      rw [AlgHom.comp_apply, ← hp, map_mul, hf, zero_mul] at h'
      rw [← MvPolynomial.aeval_eq_eval, ← h', mul_zero]
  rw [(mul_eq_zero_iff_left (MvPolynomial.X_ne_zero 0)).1 hq, map_zero] at hp
  exact hm.mul_left_eq_zero.1 hp

/-- The series of a change of coordinate. -/
def pointSeries (x : WithConv (ChangeRing k →ₐ[k] k)) : k⟦X⟧ :=
  (series k).map x.ofConv.toRingHom

/-- The series has no constant term. -/
theorem hasSubst_pointSeries (x : WithConv (ChangeRing k →ₐ[k] k)) : HasSubst (pointSeries x) :=
  HasSubst.of_constantCoeff_zero' (by simp [pointSeries, series])

/-- The series of the unit. -/
theorem pointSeries_one : pointSeries (1 : WithConv (ChangeRing k →ₐ[k] k)) = X :=
  map_counit_series

/-- The series of a product. -/
theorem pointSeries_mul (x y : WithConv (ChangeRing k →ₐ[k] k)) :
    pointSeries (x * y) = (pointSeries x).subst (pointSeries y) :=
  congrArg (fun f : (CoordSubstMonoid k)ˣ ↦ f.val.toPowerSeries)
    (map_mul (universalPoint k).pointsEquiv x y)

variable (k) in
/-- The changes `φ` of the coordinate act on the power series by `f(t) ↦ f(φ⁻¹(t))`. -/
def substitution : WithConv (ChangeRing k →ₐ[k] k) →* (k⟦X⟧ ≃ₐ[k] k⟦X⟧) :=
  (AlgEquiv.algHomUnitsEquiv k k⟦X⟧).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun x := substAlgHom (hasSubst_pointSeries x⁻¹)
      map_one' := AlgHom.ext fun f ↦ by
        rw [coe_substAlgHom, inv_one, pointSeries_one, X_subst, AlgHom.one_apply]
      map_mul' x y := AlgHom.ext fun f ↦ by
        rw [coe_substAlgHom, mul_inv_rev, pointSeries_mul, AlgHom.mul_apply, coe_substAlgHom,
          coe_substAlgHom, subst_comp_subst_apply (hasSubst_pointSeries _)
            (hasSubst_pointSeries _)] }

/-- The values of the action. -/
theorem substitution_apply (x : WithConv (ChangeRing k →ₐ[k] k)) (f : k⟦X⟧) :
    substitution k x f = f.subst (pointSeries x⁻¹) :=
  congrFun (coe_substAlgHom (hasSubst_pointSeries x⁻¹)) f

/-- The series of a change of coordinate with constants in the functions on the coordinate
systems. -/
def constantSeries (x : WithConv (ChangeRing k →ₐ[k] k)) : (LineRing k)⟦X⟧ :=
  (pointSeries x).map (algebraMap k (LineRing k))

/-- The series may be substituted. -/
theorem hasSubst_constantSeries (x : WithConv (ChangeRing k →ₐ[k] k)) :
    HasSubst (constantSeries x) :=
  HasSubst.of_constantCoeff_zero' (by simp [constantSeries, pointSeries, series])

/-- A change `φ` of the coordinate sends the universal coordinate system `x(t)` to `x(φ(t))`. -/
theorem map_automorphisms_frame (x : WithConv (ChangeRing k →ₐ[k] k)) :
    (frame k).map (GroupSchemeAction.automorphisms (isAlgebraCoaction_lineComodule k) x :
      LineRing k →+* LineRing k) = (frame k).subst (constantSeries x) := by
  let ev : LineRing k ⊗[k] ChangeRing k →ₐ[k] LineRing k :=
    (Algebra.TensorProduct.rid k k (LineRing k)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (LineRing k)) x.ofConv)
  have h := congrArg (PowerSeries.map ev.toRingHom) (map_coaction_frame k)
  rw [substPair_apply] at h
  have h' := map_subst (hasSubst_pairSeries k (LineRing k)) (h := ev.toRingHom)
    ((frame k).map (Algebra.TensorProduct.includeLeft :
      LineRing k →ₐ[k] LineRing k ⊗[k] ChangeRing k).toRingHom)
  refine Eq.trans ?_ (h.trans (h'.trans (congrArg₂ subst ?_ ?_)))
  · rfl
  · ext n
    change ev (coeff n (pairSeries k (LineRing k))) = _
    simp [ev, pairSeries, constantSeries, pointSeries, Algebra.algebraMap_eq_smul_one]
  · ext n
    simp [ev]

/-- A derivation of the coefficients commutes with the substitution of a series with constant
coefficients. -/
theorem onCoefficients_subst {A : Type u} [CommRing A] [Algebra k A] (D : Derivation k A A)
    {g : k⟦X⟧} (hg : HasSubst (g.map (algebraMap k A))) (f : A⟦X⟧) :
    onCoefficients D (f.subst (g.map (algebraMap k A))) =
      (onCoefficients D f).subst (g.map (algebraMap k A)) := by
  ext n
  rw [coeff_onCoefficients, coeff_subst' hg, coeff_subst' hg]
  refine ((D : A →ₗ[k] A).toAddMonoidHom.map_finsum (coeff_subst_finite' hg f n)).trans
    (finsum_congr fun d ↦ ?_)
  rw [← map_pow, coeff_map, coeff_onCoefficients]
  simp [mul_comm]

/-- The action on the vector fields of the disc: `v(t)` goes to `(φ' v)(φ⁻¹(t))`. -/
theorem derivationRepresentation_substitution_X (x : WithConv (ChangeRing k →ₐ[k] k))
    (v : Derivation k k⟦X⟧ k⟦X⟧) : derivationRepresentation (substitution k) x v X =
      (d⁄dX k (pointSeries x) * v X).subst (pointSeries x⁻¹) := by
  have h : (substitution k x).symm X = pointSeries x :=
    (DFunLike.congr_fun (map_inv (substitution k) x).symm X).trans <| by
      rw [substitution_apply, inv_inv, subst_X (hasSubst_pointSeries x)]
  rw [derivationRepresentation_apply, h, derivation_powerSeries_apply, substitution_apply]

/-- **The vector fields of the derivations of `k⟦t⟧` are equivariant** under the changes of
coordinate. -/
theorem lineAction_derivationRepresentation (x : WithConv (ChangeRing k →ₐ[k] k))
    (v : Derivation k k⟦X⟧ k⟦X⟧) :
    lineAction k (derivationRepresentation (substitution k) x v) =
      derivationRepresentation (GroupSchemeAction.automorphisms (isAlgebraCoaction_lineComodule k))
        x (lineAction k v) := by
  let σ := GroupSchemeAction.automorphisms (isAlgebraCoaction_lineComodule k)
  let ι : k⟦X⟧ →+* (LineRing k)⟦X⟧ := PowerSeries.map (algebraMap k (LineRing k))
  let τ : (LineRing k)⟦X⟧ →+* (LineRing k)⟦X⟧ := PowerSeries.map (σ x : LineRing k →+* LineRing k)
  have hx := hasSubst_constantSeries x
  have hx' := hasSubst_constantSeries x⁻¹
  have hι : ∀ (f : k⟦X⟧) (y : WithConv (ChangeRing k →ₐ[k] k)),
      ι (f.subst (pointSeries y)) = (ι f).subst (constantSeries y) := fun f y ↦
    map_subst (hasSubst_pointSeries y) f
  have hτι : ∀ f, τ (ι f) = ι f := fun f ↦ by
    ext n
    exact (σ x).commutes (coeff n f)
  have hτ : ∀ f : (LineRing k)⟦X⟧,
      τ (f.subst (constantSeries x⁻¹)) = (τ f).subst (constantSeries x⁻¹) := fun f ↦
    (map_subst hx' f).trans (congrArg (fun g ↦ subst g (τ f)) (hτι _))
  have hd : ∀ (f : (LineRing k)⟦X⟧), τ (d⁄dX _ f) = d⁄dX _ (τ f) := fun f ↦ by
    ext n
    simp [τ, coeff_derivative]
  have hdι : ι (d⁄dX k (pointSeries x)) = d⁄dX _ (constantSeries x) := by
    ext n
    rw [coeff_derivative, coeff_map, constantSeries, coeff_map, coeff_derivative, map_mul, map_add,
      map_natCast, map_one]
  have hX : (constantSeries x).subst (constantSeries x⁻¹) = X :=
    (hι (pointSeries x) x⁻¹).symm.trans <| by
      rw [← pointSeries_mul, mul_inv_cancel, pointSeries_one]
      exact map_X _
  have key : onCoefficients (lineAction k (derivationRepresentation (substitution k) x v))
      (frame k) = onCoefficients (derivationRepresentation σ x (lineAction k v)) (frame k) := by
    have h : onCoefficients (derivationRepresentation σ x (lineAction k v)) (frame k) =
        τ (onCoefficients (lineAction k v)
          ((frame k).map (σ x⁻¹ : LineRing k →+* LineRing k))) := by
      ext n
      rfl
    rw [h, map_automorphisms_frame, constantSeries, onCoefficients_subst _ hx',
      ← constantSeries, hτ, onCoefficients_lineAction_frame, onCoefficients_lineAction_frame,
      map_mul, hd, hτι, map_automorphisms_frame, derivative_subst hx, subst_mul hx',
      subst_mul hx', subst_comp_subst_apply hx hx', hX, X_subst,
      derivationRepresentation_substitution_X, map_neg, hι, map_mul, hdι, subst_mul hx', map_neg,
      ← coe_substAlgHom hx', map_neg]
    ring
  exact derivation_ext fun n ↦ by simpa only [coeff_onCoefficients] using congrArg (coeff n) key

end ComplementaryLemmas.FormalCoordinate
