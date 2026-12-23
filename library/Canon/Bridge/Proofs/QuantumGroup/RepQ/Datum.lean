/-
The data of `Rep_q^fd(G)` as data of the category of integral representations of a root datum.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Other.Proofs.QuantumGroup.IntegralRepresentation
import Canon.Other.Proofs.QuantumGroup.RootDatum.Reductive
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Data of `Rep_q^fd(G)` in the two parts of the library

Let `G` be a reductive datum and `D` data of a ribbon structure over `ℤ[T, T⁻¹]` with `q = T ^ d`.
On index types `J` for the simple roots and `X` for the weights, `G` is a reductive root datum
of the other part of the library.  There the denominator is positive: for negative `d` the form changes its
sign and the scalars change by the automorphism `T ↦ T⁻¹`.

## Main definitions

* `QuantumGroup.ReductiveDatum.otherCartan`, `QuantumGroup.ReductiveDatum.otherRootDatum`
* `QuantumGroup.RibbonDatum.otherDenom`, `QuantumGroup.RibbonDatum.otherForm`
* `QuantumGroup.RibbonDatum.scalarFlip`: the automorphism of the scalars.
-/

open scoped LaurentPolynomial

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

namespace ReductiveDatum

variable (G : ReductiveDatum I Λ) {J X : Type*} [AddCommGroup X] (eI : J ≃ I) (eX : X ≃+ Λ)

/-- The Cartan datum of `G` in the other part of the library, on the index type `J`. -/
@[simps]
def otherCartan : Canon.CartanDatum J where
  a i j := G.cartan.cartan (eI i) (eI j)
  d i := G.cartan.d (eI i)
  d_pos _ := G.cartan.d_pos _
  a_self _ := G.cartan.cartan_diag _
  a_nonpos _ _ h := G.cartan.cartan_nonpos _ _ fun h' => h (eI.injective h')
  symmetrizable _ _ := G.cartan.symm _ _

/-- The root datum of `G` in the other part of the library, with roots indexed by `J` and weights in `X`. -/
@[simps]
def otherRootDatum : Canon.RootDatum (G.otherCartan eI) X where
  root i := eX.symm (G.root (eI i))
  coroot i := ((G.coroot (eI i)).comp eX.toAddMonoidHom).toIntLinearMap
  coroot_root i j := by
    show G.coroot (eI i) (eX (eX.symm (G.root (eI j)))) = G.cartan.cartan (eI i) (eI j)
    rw [eX.apply_symm_apply, G.coroot_root]

/-- The root datum of the other part of the library is reductive. -/
theorem isReductive_otherRootDatum : (G.otherRootDatum eI eX).IsReductive where
  finiteType := by
    obtain ⟨_, hpos⟩ := G.cartan.isFiniteType_toOther G.isFiniteType
    refine ⟨Finite.of_equiv I eI.symm, fun x hx => ?_⟩
    have h : ∀ u v : J →₀ ℤ, (G.otherCartan eI).form u v =
        G.cartan.toOther.form (u.mapDomain eI) (v.mapDomain eI) := fun u v => by
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u u' h h' => simp [Finsupp.mapDomain_add, h, h']
      | single i m =>
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add v v' h h' => simp [Finsupp.mapDomain_add, h, h']
        | single j n => simp [Canon.CartanDatum.dot]
    rw [h x x]
    exact hpos _ fun h0 => hx (Finsupp.mapDomain_injective eI.injective
      (h0.trans Finsupp.mapDomain_zero.symm))
  free := Module.Free.of_equiv eX.symm.toIntLinearEquiv
  finite := Module.Finite.equiv eX.symm.toIntLinearEquiv

end ReductiveDatum

namespace RibbonDatum

variable {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)
  {J X : Type*} [AddCommGroup X] (eI : J ≃ I) (eX : X ≃+ Λ)

/-- The positive denominator. -/
def otherDenom : ℕ :=
  D.denom.natAbs

/-- The form with the sign for which the denominator is positive. -/
def otherForm : X →ₗ[ℤ] X →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => D.denom.sign * D.form (eX x) (eX y))
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring)

@[simp]
theorem otherForm_apply (x y : X) :
    D.otherForm eX x y = D.denom.sign * D.form (eX x) (eX y) :=
  rfl

/-- The form of the other part of the library is a braiding form. -/
theorem isBraidingForm_otherForm :
    (G.otherRootDatum eI eX).IsBraidingForm D.otherDenom (D.otherForm eX) where
  pos := Int.natAbs_pos.2 D.denom_ne_zero
  symm x y := by rw [otherForm_apply, otherForm_apply, D.form_symm]
  root_left i x := by
    show D.denom.sign * D.form (eX (eX.symm (G.root (eI i)))) (eX x) =
      (D.denom.natAbs : ℤ) * (G.cartan.d (eI i) * G.coroot (eI i) (eX x))
    rw [eX.apply_symm_apply, D.form_symm, D.form_root, ← mul_assoc, Int.sign_mul_self,
      ReductiveDatum.rootPairing, AddMonoidHom.smul_apply, smul_eq_mul]

/-- The form of the other part of the library has no kernel when that of the data has none. -/
theorem otherForm_injective (hB : ∀ x : Λ, (∀ y : Λ, D.form x y = 0) → x = 0) :
    Function.Injective (D.otherForm eX) := by
  rw [injective_iff_map_eq_zero]
  refine fun x hx => eX.injective ((hB _ fun y => ?_).trans eX.map_zero.symm)
  have h := LinearMap.congr_fun hx (eX.symm y)
  rw [otherForm_apply, eX.apply_symm_apply, LinearMap.zero_apply] at h
  exact (mul_eq_zero.1 h).resolve_left fun h' => D.denom_ne_zero (Int.sign_eq_zero_iff_zero.1 h')

/-- The automorphism of the scalars that makes the denominator positive. -/
def scalarFlip : ℤ[T;T⁻¹] ≃+* ℤ[T;T⁻¹] :=
  if 0 < D.denom then RingEquiv.refl _ else (LaurentPolynomial.invert (R := ℤ)).toRingEquiv

/-- The automorphism of the scalars is its own inverse. -/
theorem scalarFlip_scalarFlip (c : ℤ[T;T⁻¹]) : D.scalarFlip (D.scalarFlip c) = c := by
  rw [scalarFlip]
  split_ifs
  · rfl
  · exact LaurentPolynomial.involutive_invert c

theorem scalarFlip_T (n : ℤ) :
    D.scalarFlip (LaurentPolynomial.T n) = LaurentPolynomial.T (D.denom.sign * n) := by
  rw [scalarFlip]
  split_ifs with h
  · rw [Int.sign_eq_one_of_pos h, one_mul]; rfl
  · rw [Int.sign_eq_neg_one_of_neg (lt_of_le_of_ne (not_lt.1 h) D.denom_ne_zero), neg_one_mul]
    exact LaurentPolynomial.invert_T n

/-- The flip of a power of the root of `q`. -/
theorem map_scalarFlip_qRoot_zpow (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (n : ℤ) :
    Units.map (D.scalarFlip : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (D.qRoot ^ n) =
      Canon.rootVariable ^ (D.denom.sign * n) := by
  have hT : ∀ (u : ℤ[T;T⁻¹]ˣ), (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 →
      ∀ m : ℤ, ((u ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T m := fun u hu m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, Units.val_mul, ih, hu, ← LaurentPolynomial.T_add]
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul, ih, LaurentPolynomial.T_sub]
      congr 1
      rw [← mul_one ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]), ← LaurentPolynomial.T_zero,
        ← add_neg_cancel (1 : ℤ), LaurentPolynomial.T_add, ← mul_assoc, ← hu, Units.inv_mul,
        one_mul]
  refine Units.ext ?_
  rw [hT Canon.rootVariable (IsUnit.unit_spec _)]
  show D.scalarFlip ((D.qRoot ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = _
  rw [hT _ hD, scalarFlip_T]

/-- The flip of `q` is the parameter of the other part of the library. -/
theorem map_scalarFlip_q (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    Units.map (D.scalarFlip : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) q =
      Canon.rootVariable ^ D.otherDenom := by
  have h := D.map_scalarFlip_qRoot_zpow hD D.denom
  rw [Int.sign_mul_self, zpow_natCast, D.qRoot_zpow] at h
  exact h

end RibbonDatum

end QuantumGroup

end
