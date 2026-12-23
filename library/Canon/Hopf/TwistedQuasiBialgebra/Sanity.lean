/-
Tests for the twist of a quasi-bialgebra.
-/
import Canon.Hopf.TwistedQuasiBialgebra
import Canon.Lemmas.Hopf.OrderTwoTwist
import Canon.Lemmas.Hopf.PermTwist
import Canon.Lemmas.Hopf.FormalTwist
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Canon.Hopf.QuasiBialgebra.Sanity

/-!
# Tests for twists of a quasi-bialgebra
-/

namespace Hopf

namespace AdicQuasiBialgebraTwistSanity

open scoped TensorProduct

open AdicAlgebra

universe u v

variable {k : Type u} [CommRing k] {I : Ideal k} {H : Type v} [Ring H] [Algebra k H]

section General

variable {Q : AdicQuasiBialgebra I H} {J : (completion I (H ⊗[k] H))ˣ}
  {Δ' : H →ₐ[k] completion I (H ⊗[k] H)} {Φ' : completion I ((H ⊗[k] H) ⊗[k] H)}

/-- Twisting by `1` changes nothing: the twist of `Q` by `1` has the comultiplication and the
associator of `Q`. -/
theorem isTwistedBy_one_iff (Q : AdicQuasiBialgebra I H)
    (Δ' : H →ₐ[k] completion I (H ⊗[k] H)) (Φ' : completion I ((H ⊗[k] H) ⊗[k] H)) :
    Q.IsTwistedBy 1 Δ' Φ' ↔ Δ' = Q.comul ∧ Φ' = Q.associator.val := by
  constructor
  · intro h
    refine ⟨AlgHom.ext fun x => ?_, ?_⟩
    · rw [h.comul]
      simp only [inv_one, Units.val_one, one_mul, mul_one]
    · rw [h.associator]
      simp only [map_one, inv_one, Units.val_one, one_mul, mul_one]
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp only [Units.val_one, map_one], by simp only [Units.val_one, map_one],
      fun x => by simp only [inv_one, Units.val_one, one_mul, mul_one],
      by simp only [map_one, inv_one, Units.val_one, one_mul, mul_one]⟩

/-- The comultiplication and the associator of the twisted quasi-bialgebra are determined by
the quasi-bialgebra and the twist. -/
theorem IsTwistedBy.unique {Δ'' : H →ₐ[k] completion I (H ⊗[k] H)}
    {Φ'' : completion I ((H ⊗[k] H) ⊗[k] H)} (h : Q.IsTwistedBy J Δ' Φ')
    (h' : Q.IsTwistedBy J Δ'' Φ'') : Δ' = Δ'' ∧ Φ' = Φ'' :=
  ⟨AlgHom.ext fun x => (h.comul x).trans (h'.comul x).symm, h.associator.trans h'.associator.symm⟩

/-- Every invertible element of `H ⊗̂ H` that is normalised on both sides is a twist: the
twisted comultiplication and associator exist. -/
theorem exists_isTwistedBy (Q : AdicQuasiBialgebra I H) (J : (completion I (H ⊗[k] H))ˣ)
    (hl : map I ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map Q.counit (AlgHom.id k H))) J.val = 1)
    (hr : map I ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit)) J.val = 1) :
    ∃ Δ' Φ', Q.IsTwistedBy J Δ' Φ' :=
  ⟨conjHom Q.comul J, _, hl, hr, fun _ => rfl, rfl⟩

/-- The twist intertwines the two comultiplications: `J Δ'(x) = Δ(x) J`. -/
theorem IsTwistedBy.mul_comul (h : Q.IsTwistedBy J Δ' Φ') (x : H) :
    J.val * Δ' x = Q.comul x * J.val := by
  rw [h.comul, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

/-- The twisted comultiplication is the comultiplication of `Q` exactly when the twist commutes
with all `Δ(x)`. -/
theorem IsTwistedBy.comul_eq_iff_commute (h : Q.IsTwistedBy J Δ' Φ') :
    Δ' = Q.comul ↔ ∀ x : H, Commute J.val (Q.comul x) := by
  constructor
  · intro e x
    have h' := IsTwistedBy.mul_comul h x
    rwa [e] at h'
  · intro hc
    refine AlgHom.ext fun x => ?_
    rw [h.comul, mul_assoc, ← (hc x).eq, ← mul_assoc, Units.inv_mul, one_mul]

/-- The twisted comultiplication satisfies the left counit law of `Q`: `(ε ⊗̂ id)(Δ' x) = x`. -/
theorem IsTwistedBy.counit_comul (h : Q.IsTwistedBy J Δ' Φ') (x : H) :
    map I ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map Q.counit (AlgHom.id k H))) (Δ' x) = of I H x := by
  rw [h.comul, map_mul, map_mul, h.counit_left, map_units_inv_eq_one _ J h.counit_left,
    Q.counit_comul, one_mul, mul_one]

/-- The twisted comultiplication satisfies the right counit law of `Q`:
`(id ⊗̂ ε)(Δ' x) = x`. -/
theorem IsTwistedBy.comul_counit (h : Q.IsTwistedBy J Δ' Φ') (x : H) :
    map I ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit)) (Δ' x) = of I H x := by
  rw [h.comul, map_mul, map_mul, h.counit_right, map_units_inv_eq_one _ J h.counit_right,
    Q.comul_counit, one_mul, mul_one]

/-- The twisted associator is invertible. -/
theorem IsTwistedBy.isUnit_associator (h : Q.IsTwistedBy J Δ' Φ') : IsUnit Φ' := by
  rw [h.associator]
  exact ((((Units.isUnit _).mul (Units.isUnit _)).mul Q.associator.isUnit).mul
    (J.isUnit.map (comulLeft I Q.comul))).mul (J.isUnit.map (tensorOne I H))

/-- The twisted comultiplication is the conjugate of the comultiplication by the twist, as an
algebra map. -/
theorem IsTwistedBy.comul_eq (h : Q.IsTwistedBy J Δ' Φ') : Δ' = conjHom Q.comul J :=
  AlgHom.ext h.comul

/-- The twisted comultiplication is coassociative up to conjugation by the twisted
associator: `(id ⊗̂ Δ')(Δ' x) Φ' = Φ' (Δ' ⊗̂ id)(Δ' x)`. -/
theorem IsTwistedBy.comul_associator (h : Q.IsTwistedBy J Δ' Φ') (x : H) :
    comulRight I H Δ' (Δ' x) * Φ' = Φ' * comulLeft I Δ' (Δ' x) := by
  obtain rfl := IsTwistedBy.comul_eq h
  have hΦ : Φ' = ((Units.map (oneTensor I H).toMonoidHom J)⁻¹ *
      (Units.map (comulRight I H Q.comul).toMonoidHom J)⁻¹ * Q.associator *
      Units.map (comulLeft I Q.comul).toMonoidHom J *
      Units.map (tensorOne I H).toMonoidHom J : (completion I ((H ⊗[k] H) ⊗[k] H))ˣ).val :=
    h.associator
  have hR : comulRight I H (conjHom Q.comul J) (conjHom Q.comul J x) =
      (Units.map (oneTensor I H).toMonoidHom J)⁻¹.val *
        ((Units.map (comulRight I H Q.comul).toMonoidHom J)⁻¹.val *
          comulRight I H Q.comul (Q.comul x) *
          (Units.map (comulRight I H Q.comul).toMonoidHom J).val) *
        (Units.map (oneTensor I H).toMonoidHom J).val := by
    rw [comulRight_conjHom]
    simp only [conjHom_apply]
    simp only [map_mul]
    rfl
  have hL : comulLeft I (conjHom Q.comul J) (conjHom Q.comul J x) =
      (Units.map (tensorOne I H).toMonoidHom J)⁻¹.val *
        ((Units.map (comulLeft I Q.comul).toMonoidHom J)⁻¹.val *
          comulLeft I Q.comul (Q.comul x) *
          (Units.map (comulLeft I Q.comul).toMonoidHom J).val) *
        (Units.map (tensorOne I H).toMonoidHom J).val := by
    rw [comulLeft_conjHom]
    simp only [conjHom_apply]
    simp only [map_mul]
    rfl
  subst hΦ
  exact (congrArg (· * _) hR).trans ((twist_comul_associator_aux
    (Units.map (oneTensor I H).toMonoidHom J) (Units.map (comulLeft I Q.comul).toMonoidHom J)
    (Units.map (comulRight I H Q.comul).toMonoidHom J)
    (Units.map (tensorOne I H).toMonoidHom J) Q.associator (Q.comul_associator x)).trans
    (congrArg (_ * ·) hL.symm))

/-- The twisted associator measures the failure of the twist to be a cocycle:
`(id ⊗̂ Δ)(J) (1 ⊗̂ J) Φ' = Φ (Δ ⊗̂ id)(J) (J ⊗̂ 1)`. -/
theorem IsTwistedBy.mul_associator (h : Q.IsTwistedBy J Δ' Φ') :
    comulRight I H Q.comul J.val * oneTensor I H J.val * Φ' =
      Q.associator.val * comulLeft I Q.comul J.val * tensorOne I H J.val := by
  have e₁ : comulRight I H Q.comul J.val =
      (Units.map (comulRight I H Q.comul).toMonoidHom J).val := rfl
  have e₂ : oneTensor I H J.val = (Units.map (oneTensor I H).toMonoidHom J).val := rfl
  rw [h.associator, e₁, e₂]
  simp only [mul_assoc, Units.mul_inv_cancel_left]

/-- Twisting a quasi-bialgebra with associator `1`, such as a bialgebra: the twisted associator
is `1` exactly when the twist is a cocycle, `(id ⊗̂ Δ)(J) (1 ⊗̂ J) = (Δ ⊗̂ id)(J) (J ⊗̂ 1)`. -/
theorem IsTwistedBy.associator_eq_one_iff (h : Q.IsTwistedBy J Δ' Φ') (hQ : Q.associator = 1) :
    Φ' = 1 ↔ comulRight I H Q.comul J.val * oneTensor I H J.val =
      comulLeft I Q.comul J.val * tensorOne I H J.val := by
  have h' := IsTwistedBy.mul_associator h
  rw [hQ, Units.val_one, one_mul] at h'
  constructor
  · intro e
    rwa [e, mul_one] at h'
  · intro e
    have hu : IsUnit (comulRight I H Q.comul J.val * oneTensor I H J.val) :=
      (J.isUnit.map (comulRight I H Q.comul)).mul (J.isUnit.map (oneTensor I H))
    exact hu.mul_left_cancel (h'.trans (e.symm.trans (mul_one _).symm))

/-- The twisted associator as an invertible element. -/
theorem IsTwistedBy.associator_eq (h : Q.IsTwistedBy J Δ' Φ') {Q' : AdicQuasiBialgebra I H}
    (hΦ : Q'.associator.val = Φ') :
    Q'.associator = (Units.map (oneTensor I H).toMonoidHom J)⁻¹ *
      (Units.map (comulRight I H Q.comul).toMonoidHom J)⁻¹ * Q.associator *
      Units.map (comulLeft I Q.comul).toMonoidHom J * Units.map (tensorOne I H).toMonoidHom J :=
  Units.ext (hΦ.trans h.associator)

/-- Twisting back: when the twisted comultiplication and associator are those of a
quasi-bialgebra `Q'` with the counit of `Q`, the inverse `J⁻¹` is a twist for `Q'`, and it
twists `Q'` back to the comultiplication and the associator of `Q`. -/
theorem IsTwistedBy.symm (h : Q.IsTwistedBy J Δ' Φ') {Q' : AdicQuasiBialgebra I H}
    (hΔ : Q'.comul = Δ') (hε : Q'.counit = Q.counit) (hΦ : Q'.associator.val = Φ') :
    Q'.IsTwistedBy J⁻¹ Q.comul Q.associator.val where
  counit_left := by
    rw [hε]
    exact map_units_inv_eq_one _ J h.counit_left
  counit_right := by
    rw [hε]
    exact map_units_inv_eq_one _ J h.counit_right
  comul x := by
    rw [hΔ, h.comul, inv_inv, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc,
      Units.mul_inv, mul_one]
  associator := by
    have hΔ' : Q'.comul = conjHom Q.comul J := hΔ.trans (IsTwistedBy.comul_eq h)
    rw [hΔ']
    refine congrArg Units.val (?_ : Q.associator =
      (Units.map (oneTensor I H).toMonoidHom J⁻¹)⁻¹ *
        (Units.map (comulRight I H (conjHom Q.comul J)).toMonoidHom J⁻¹)⁻¹ * Q'.associator *
        Units.map (comulLeft I (conjHom Q.comul J)).toMonoidHom J⁻¹ *
        Units.map (tensorOne I H).toMonoidHom J⁻¹)
    simp only [units_map_comulRight_conjHom, units_map_comulLeft_conjHom,
      IsTwistedBy.associator_eq h hΦ, map_inv]
    group

/-- Twisting twice is twisting by the product: when the twist of `Q` by `J` is a
quasi-bialgebra `Q'` with the counit of `Q`, the twist of `Q'` by `K` is the twist of `Q` by
`J * K`. -/
theorem IsTwistedBy.trans (h : Q.IsTwistedBy J Δ' Φ') {Q' : AdicQuasiBialgebra I H}
    (hΔ : Q'.comul = Δ') (hε : Q'.counit = Q.counit) (hΦ : Q'.associator.val = Φ')
    {K : (completion I (H ⊗[k] H))ˣ} {Δ'' : H →ₐ[k] completion I (H ⊗[k] H)}
    {Φ'' : completion I ((H ⊗[k] H) ⊗[k] H)} (h' : Q'.IsTwistedBy K Δ'' Φ'') :
    Q.IsTwistedBy (J * K) Δ'' Φ'' where
  counit_left := by
    rw [Units.val_mul, map_mul, h.counit_left, ← hε, h'.counit_left, one_mul]
  counit_right := by
    rw [Units.val_mul, map_mul, h.counit_right, ← hε, h'.counit_right, one_mul]
  comul x := by
    rw [h'.comul, hΔ, h.comul, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  associator := by
    have hΔ' : Q'.comul = conjHom Q.comul J := hΔ.trans (IsTwistedBy.comul_eq h)
    rw [h'.associator, hΔ']
    refine congrArg Units.val (?_ :
      (Units.map (oneTensor I H).toMonoidHom K)⁻¹ *
        (Units.map (comulRight I H (conjHom Q.comul J)).toMonoidHom K)⁻¹ * Q'.associator *
        Units.map (comulLeft I (conjHom Q.comul J)).toMonoidHom K *
        Units.map (tensorOne I H).toMonoidHom K =
      (Units.map (oneTensor I H).toMonoidHom (J * K))⁻¹ *
        (Units.map (comulRight I H Q.comul).toMonoidHom (J * K))⁻¹ * Q.associator *
        Units.map (comulLeft I Q.comul).toMonoidHom (J * K) *
        Units.map (tensorOne I H).toMonoidHom (J * K))
    simp only [units_map_comulRight_conjHom, units_map_comulLeft_conjHom,
      IsTwistedBy.associator_eq h hΦ, map_mul]
    group

end General

section Algebraic

variable (I)

/-- A quasi-bialgebra over `k` is determined by the quasi-bialgebra for the completed tensor
product that it gives, when `H ⊗ H` and `(H ⊗ H) ⊗ H` are separated. -/
theorem ofQuasiBialgebra_injective [IsHausdorff I (H ⊗[k] H)]
    [IsHausdorff I ((H ⊗[k] H) ⊗[k] H)] :
    Function.Injective
      (AdicQuasiBialgebra.ofQuasiBialgebra I : QuasiBialgebra k H → AdicQuasiBialgebra I H) := by
  intro Q Q' h
  refine QuasiBialgebra.ext_data (AlgHom.ext fun x => of_injective I _ ?_) ?_
    (Units.ext (of_injective I _ ?_))
  · exact DFunLike.congr_fun (congrArg AdicQuasiBialgebra.comul h) x
  · exact congrArg AdicQuasiBialgebra.counit h
  · exact congrArg (fun Q => Q.associator.val) h

/-- When the tensor powers of `H` are separated and complete, every quasi-bialgebra for the
completed tensor product comes from a quasi-bialgebra over `k`. -/
theorem ofQuasiBialgebra_surjective [IsAdicComplete I H] [IsAdicComplete I (H ⊗[k] H)]
    [IsAdicComplete I ((H ⊗[k] H) ⊗[k] H)] [IsAdicComplete I (((H ⊗[k] H) ⊗[k] H) ⊗[k] H)] :
    Function.Surjective
      (AdicQuasiBialgebra.ofQuasiBialgebra I : QuasiBialgebra k H → AdicQuasiBialgebra I H) := by
  intro Q
  refine ⟨Q.toQuasiBialgebra I ((ofEquiv I (H ⊗[k] H)).symm.toAlgHom.comp Q.comul)
    (Units.map (ofEquiv I ((H ⊗[k] H) ⊗[k] H)).symm.toAlgHom.toMonoidHom Q.associator) ?_ ?_,
    AdicQuasiBialgebra.ofQuasiBialgebra_toQuasiBialgebra I Q _ _ _ _⟩
  · exact AlgHom.ext fun x => ((ofEquiv I (H ⊗[k] H)).apply_symm_apply (Q.comul x)).symm
  · exact Units.ext ((ofEquiv I ((H ⊗[k] H) ⊗[k] H)).apply_symm_apply Q.associator.val).symm

/-- For the algebraic tensor product, the case `I = ⊥`, the quasi-bialgebras for the completed
tensor product are the quasi-bialgebras over `k`. -/
theorem ofQuasiBialgebra_bot_bijective :
    Function.Bijective (AdicQuasiBialgebra.ofQuasiBialgebra (⊥ : Ideal k) :
      QuasiBialgebra k H → AdicQuasiBialgebra (⊥ : Ideal k) H) :=
  ⟨ofQuasiBialgebra_injective ⊥, ofQuasiBialgebra_surjective ⊥⟩

/-- A twist of a quasi-bialgebra over `k` is a twist of the quasi-bialgebra that it gives for
the completed tensor product at every ideal, with the same twisted structure. -/
theorem isTwistedBy_ofQuasiBialgebra {Q₀ Q₀' : QuasiBialgebra k H} {J₀ : (H ⊗[k] H)ˣ}
    (h : Q₀.IsTwistBy J₀ Q₀') :
    (AdicQuasiBialgebra.ofQuasiBialgebra I Q₀).IsTwistedBy
      (Units.map (of I (H ⊗[k] H)).toMonoidHom J₀)
      (AdicQuasiBialgebra.ofQuasiBialgebra I Q₀').comul
      (AdicQuasiBialgebra.ofQuasiBialgebra I Q₀').associator.val where
  counit_left := (map_of I _ J₀.val).trans ((congrArg (of I H) h.1.1).trans (map_one _))
  counit_right := (map_of I _ J₀.val).trans ((congrArg (of I H) h.1.2).trans (map_one _))
  comul x := (congrArg (of I (H ⊗[k] H)) (h.2.2.1 x)).trans
    (by rw [map_mul, map_mul]; rfl)
  associator := (congrArg (fun u => (Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom u).val)
    h.2.2.2).trans (congrArg Units.val (AdicQuasiBialgebra.twistAssociator_of I Q₀ J₀)).symm

/-- When the tensor powers of `H` are separated, as for `I = ⊥`, the twists of a
quasi-bialgebra over `k` are exactly the twists of the quasi-bialgebra that it gives for the
completed tensor product: the notion gives back the twist of a quasi-bialgebra over `k`. -/
theorem isTwistedBy_ofQuasiBialgebra_iff [IsHausdorff I H] [IsHausdorff I (H ⊗[k] H)]
    [IsHausdorff I ((H ⊗[k] H) ⊗[k] H)] (Q₀ Q₀' : QuasiBialgebra k H) (J₀ : (H ⊗[k] H)ˣ) :
    (AdicQuasiBialgebra.ofQuasiBialgebra I Q₀).IsTwistedBy
        (Units.map (of I (H ⊗[k] H)).toMonoidHom J₀)
        (AdicQuasiBialgebra.ofQuasiBialgebra I Q₀').comul
        (AdicQuasiBialgebra.ofQuasiBialgebra I Q₀').associator.val ∧
      Q₀'.counit = Q₀.counit ↔ Q₀.IsTwistBy J₀ Q₀' := by
  refine ⟨fun ⟨h, hε⟩ => ⟨⟨of_injective I H ?_, of_injective I H ?_⟩, hε,
    fun x => of_injective I _ ?_, Units.ext (of_injective I _ ?_)⟩,
    fun h => ⟨isTwistedBy_ofQuasiBialgebra I h, h.2.1⟩⟩
  · exact (map_of I _ J₀.val).symm.trans (h.counit_left.trans (map_one _).symm)
  · exact (map_of I _ J₀.val).symm.trans (h.counit_right.trans (map_one _).symm)
  · exact (h.comul x).trans (by rw [map_mul, map_mul]; rfl)
  · exact h.associator.trans
      (congrArg Units.val (AdicQuasiBialgebra.twistAssociator_of I Q₀ J₀))

end Algebraic

section FunctionAlgebra

variable (I) [Nontrivial k] {M : Type v} [Fintype M] [DecidableEq M] [Monoid M]

/-- The function algebra of a finite monoid with a normalised 3-cocycle, for the completed
tensor product, is given by the quasi-bialgebra over `k` of the same name. -/
theorem ofCocycle_eq (ω : M → M → M → kˣ) (hω) (hn) :
    AdicQuasiBialgebra.ofCocycle I ω hω hn =
      AdicQuasiBialgebra.ofQuasiBialgebra I (QuasiBialgebra.ofCocycle ω hω hn) :=
  rfl

/-- Twists of the function algebra of a finite monoid with cocycle `ω`: the element with the
values `j a b` is a twist exactly when `j 1 a = 1 = j a 1`; the twisted comultiplication is the
comultiplication, and the twisted associator has the values
`ω'(a, b, c) = j(b, c)⁻¹ j(a, bc)⁻¹ ω(a, b, c) j(ab, c) j(a, b)`. -/
theorem isTwistedBy_ofCocycle_iff [IsHausdorff I (M → k)] (ω : M → M → M → kˣ) (hω) (hn)
    (j : M → M → kˣ) (Δ' : (M → k) →ₐ[k] completion I ((M → k) ⊗[k] (M → k)))
    (Φ' : completion I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))) :
    (AdicQuasiBialgebra.ofCocycle I ω hω hn).IsTwistedBy
        (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)) Δ' Φ' ↔
      ((∀ a, j 1 a = 1) ∧ ∀ a, j a 1 = 1) ∧
        Δ' = (AdicQuasiBialgebra.ofCocycle I ω hω hn).comul ∧
        Φ' = of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) (FunAlg.unitThree fun a b c =>
          (j b c)⁻¹ * (j a (b * c))⁻¹ * ω a b c * j (a * b) c * j a b).val := by
  have hc : ∀ x : M → k,
      (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j))⁻¹.val *
          (AdicQuasiBialgebra.ofCocycle I ω hω hn).comul x *
          (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)).val =
        (AdicQuasiBialgebra.ofCocycle I ω hω hn).comul x := fun x => by
    change of I _ (FunAlg.unitTwo j)⁻¹.val * of I _ (FunAlg.comul k (· * ·) x) *
      of I _ (FunAlg.unitTwo j).val = of I _ (FunAlg.comul k (· * ·) x)
    rw [← map_mul, ← map_mul, FunAlg.units_inv_mul_mul]
  have hl : map I ((Algebra.TensorProduct.lid k (M → k)).toAlgHom.comp
      (Algebra.TensorProduct.map (AdicQuasiBialgebra.ofCocycle I ω hω hn).counit
        (AlgHom.id k (M → k))))
      (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)).val = 1 ↔
      ∀ a, j 1 a = 1 := by
    rw [coe_units_map_of, map_of, ← map_one (of I (M → k)), (of_injective I (M → k)).eq_iff]
    refine (FunAlg.lid_map_counit_eq_one_iff 1 _).trans (forall_congr' fun a => ?_)
    rw [FunAlg.evalTwo_unitTwo, Units.val_eq_one]
  have hr : map I ((Algebra.TensorProduct.rid k k (M → k)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (M → k))
        (AdicQuasiBialgebra.ofCocycle I ω hω hn).counit))
      (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)).val = 1 ↔
      ∀ a, j a 1 = 1 := by
    rw [coe_units_map_of, map_of, ← map_one (of I (M → k)), (of_injective I (M → k)).eq_iff]
    refine (FunAlg.rid_map_counit_eq_one_iff 1 _).trans (forall_congr' fun a => ?_)
    rw [FunAlg.evalTwo_unitTwo, Units.val_eq_one]
  constructor
  · intro h
    exact ⟨⟨hl.1 h.counit_left, hr.1 h.counit_right⟩,
      AlgHom.ext fun x => (h.comul x).trans (hc x), h.associator.trans
        (congrArg Units.val (AdicQuasiBialgebra.twistAssociator_ofCocycle I ω hω hn j))⟩
  · rintro ⟨⟨h1, h2⟩, rfl, rfl⟩
    exact ⟨hl.2 h1, hr.2 h2, fun x => (hc x).symm,
      (congrArg Units.val (AdicQuasiBialgebra.twistAssociator_ofCocycle I ω hω hn j)).symm⟩

end FunctionAlgebra

section Complete

variable (I) [IsAdicComplete I H] [IsAdicComplete I (H ⊗[k] H)]
  [IsAdicComplete I ((H ⊗[k] H) ⊗[k] H)] [IsAdicComplete I (((H ⊗[k] H) ⊗[k] H) ⊗[k] H)]

/-- When the tensor powers of `H` are separated and complete, as for `I = ⊥`, the twisted
comultiplication and associator are those of a quasi-bialgebra with the counit of `Q`: the
twist `H^J` is a quasi-bialgebra. -/
theorem exists_adicQuasiBialgebra {Q : AdicQuasiBialgebra I H}
    {J : (completion I (H ⊗[k] H))ˣ} {Δ' : H →ₐ[k] completion I (H ⊗[k] H)}
    {Φ' : completion I ((H ⊗[k] H) ⊗[k] H)} (h : Q.IsTwistedBy J Δ' Φ') :
    ∃ Q' : AdicQuasiBialgebra I H,
      Q'.comul = Δ' ∧ Q'.counit = Q.counit ∧ Q'.associator.val = Φ' := by
  obtain ⟨Q₀, rfl⟩ := ofQuasiBialgebra_surjective I Q
  obtain ⟨J₀, rfl⟩ : ∃ J₀ : (H ⊗[k] H)ˣ, Units.map (of I (H ⊗[k] H)).toMonoidHom J₀ = J :=
    ⟨Units.map (ofEquiv I (H ⊗[k] H)).symm.toAlgHom.toMonoidHom J,
      Units.ext ((ofEquiv I (H ⊗[k] H)).apply_symm_apply J.val)⟩
  have hJ₀ : Q₀.IsTwist J₀ :=
    ⟨of_injective I H ((map_of I _ J₀.val).symm.trans (h.counit_left.trans (map_one _).symm)),
      of_injective I H ((map_of I _ J₀.val).symm.trans (h.counit_right.trans (map_one _).symm))⟩
  obtain ⟨e₁, e₂⟩ := IsTwistedBy.unique
    (isTwistedBy_ofQuasiBialgebra I (QuasiBialgebra.isTwistBy_twist Q₀ J₀ hJ₀)) h
  exact ⟨AdicQuasiBialgebra.ofQuasiBialgebra I (Q₀.twist J₀ hJ₀), e₁, rfl, e₂⟩

end Complete

section GroupAlgebra

open PermTwist

/-- The quasi-bialgebra of a bialgebra for the completed tensor product is given by the
quasi-bialgebra over `k` of the bialgebra. -/
theorem ofBialgebra_eq (I : Ideal k) (H : Type v) [Ring H] [Bialgebra k H] :
    AdicQuasiBialgebra.ofBialgebra I H =
      AdicQuasiBialgebra.ofQuasiBialgebra I (QuasiBialgebra.ofBialgebra k H) :=
  rfl

/-- The group algebra `ℚ[S₃]` of the symmetric group on three letters, for the algebraic
tensor product, has the twist `J = 1 + (σ - 1) ⊗ (τ - 1)` for the transpositions `σ = (0 1)`
and `τ = (1 2)`. -/
theorem exists_isTwistedBy_permTwist :
    ∃ Δ' Φ', (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
      (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).IsTwistedBy
      (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist) Δ' Φ' :=
  exists_isTwistedBy _ _ (map_lid_counit_of_twist ⊥) (map_rid_counit_of_twist ⊥)

/-- This twist changes the comultiplication of the group algebra: the twisted comultiplication
of `σ` is not `σ ⊗ σ`. -/
theorem comul_ne_of_isTwistedBy_permTwist
    {Δ' : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₐ[ℚ] completion (⊥ : Ideal ℚ)
      (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))}
    {Φ' : completion (⊥ : Ideal ℚ) ((MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
      MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))}
    (h : (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
      (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).IsTwistedBy
      (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist) Δ' Φ') :
    Δ' s ≠ (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
      (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).comul s := by
  intro e
  have h' := IsTwistedBy.mul_comul h s
  rw [e] at h'
  exact of_twist_mul_ne h'

/-- This twist is not a cocycle: the twisted associator of the group algebra `ℚ[S₃]` is not
`1`, so the twist of this bialgebra is a quasi-bialgebra that is not a bialgebra. -/
theorem associator_ne_one_of_isTwistedBy_permTwist
    {Δ' : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₐ[ℚ] completion (⊥ : Ideal ℚ)
      (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))}
    {Φ' : completion (⊥ : Ideal ℚ) ((MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
      MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))}
    (h : (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
      (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).IsTwistedBy
      (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist) Δ' Φ') :
    Φ' ≠ 1 :=
  fun e => of_comulRight_twist_mul_ne_of_comulLeft_twist_mul
    ((IsTwistedBy.associator_eq_one_iff h (AdicQuasiBialgebra.ofBialgebra_associator ⊥ _)).1 e)

/-- The direction of the conjugation matters: for this twist the conjugate `J Δ J⁻¹` of the
comultiplication is not the twisted comultiplication `J⁻¹ Δ J`. -/
theorem not_isTwistedBy_permTwist_conjHom_inv
    (Φ' : completion (⊥ : Ideal ℚ) ((MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
      MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ⊗[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) :
    ¬ (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
      (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).IsTwistedBy
      (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist)
      (conjHom (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
        (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).comul
        (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
          MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist)⁻¹) Φ' := by
  intro h
  have h' := IsTwistedBy.mul_comul h s
  rw [conjHom_apply, inv_inv, ← mul_assoc, ← mul_assoc] at h'
  refine of_twist_mul_of_twist_mul_ne ?_
  have h'' := congrArg (· * (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
    MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom twist).val) h'
  simp only [mul_assoc, Units.inv_mul, mul_one] at h''
  rw [← mul_assoc] at h''
  exact h''

/-- A twist has to be normalised on the left: the invertible element `1 ⊗ σ` of
`ℚ[S₃] ⊗ ℚ[S₃]`, with `(id ⊗ ε)(1 ⊗ σ) = 1` and `(ε ⊗ id)(1 ⊗ σ) = σ`, is not a twist. -/
theorem not_isTwistedBy_oneTmul :
    ¬ ∃ Δ' Φ', (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
      (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).IsTwistedBy
      (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom oneTmul) Δ' Φ' :=
  fun ⟨_, _, h⟩ => map_lid_counit_of_oneTmul_ne h.counit_left

/-- A twist has to be normalised on the right: the invertible element `σ ⊗ 1` of
`ℚ[S₃] ⊗ ℚ[S₃]`, with `(ε ⊗ id)(σ ⊗ 1) = 1` and `(id ⊗ ε)(σ ⊗ 1) = σ`, is not a twist. -/
theorem not_isTwistedBy_tmulOne :
    ¬ ∃ Δ' Φ', (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal ℚ)
      (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).IsTwistedBy
      (Units.map (of (⊥ : Ideal ℚ) (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ⊗[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toMonoidHom tmulOne) Δ' Φ' :=
  fun ⟨_, _, h⟩ => map_rid_counit_of_tmulOne_ne h.counit_right

end GroupAlgebra

section OrderTwoTwist

set_option maxSynthPendingDepth 2

/-- A value of the twisted associator. The element `J` of order two of `𝔽₅[S₃] ⊗ 𝔽₅[S₃]`
(`Hopf.OrderTwoTwist.twist`) is a twist of the group algebra `𝔽₅[S₃]`; in the representation
`sign ⊗ V ⊗ sign` of `S₃ × S₃ × S₃`, where `V` is the irreducible representation of dimension two,
the twisted associator is a matrix of order three. Here the order of its four factors matters. -/
theorem map_repThree_of_isTwistedBy_orderTwoTwist
    {Δ' : OrderTwoTwist.GroupAlg →ₐ[ZMod 5] completion (⊥ : Ideal (ZMod 5))
      (OrderTwoTwist.GroupAlg ⊗[ZMod 5] OrderTwoTwist.GroupAlg)}
    {Φ' : completion (⊥ : Ideal (ZMod 5)) ((OrderTwoTwist.GroupAlg ⊗[ZMod 5]
      OrderTwoTwist.GroupAlg) ⊗[ZMod 5] OrderTwoTwist.GroupAlg)}
    (h : (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal (ZMod 5)) OrderTwoTwist.GroupAlg).IsTwistedBy
      (Units.map (of (⊥ : Ideal (ZMod 5)) (OrderTwoTwist.GroupAlg ⊗[ZMod 5]
        OrderTwoTwist.GroupAlg)).toMonoidHom OrderTwoTwist.twist) Δ' Φ') :
    map ⊥ OrderTwoTwist.repThree Φ' = of ⊥ _ !![0, 1; -1, -1] := by
  have e : Φ' = of ⊥ _ OrderTwoTwist.associator.val :=
    h.associator.trans (congrArg Units.val (AdicQuasiBialgebra.twistAssociator_of_algebraicData ⊥
      OrderTwoTwist.baseComul 1 OrderTwoTwist.twist))
  rw [e, map_of, OrderTwoTwist.repThree_associator]

end OrderTwoTwist

section Formal

open FormalTwist

/-- A twist for a completed tensor product. Let `k[g]` be the bialgebra of polynomials in a
group-like element `g`. For `a` in `I`, the element `J = 1 - a • (g - 1) ⊗ (g - 1)` is
invertible in the `I`-adic completion of `k[g] ⊗ k[g]`, with the geometric series as inverse,
and is a twist of `k[g]` for the `I`-adically completed tensor product. -/
theorem exists_isTwistedBy_formalTwist (I : Ideal k) {a : k} (ha : a ∈ I) :
    ∃ (J : (completion I (MonoidAlgebra k (Multiplicative ℕ) ⊗[k]
        MonoidAlgebra k (Multiplicative ℕ)))ˣ) (Δ' : _) (Φ' : _),
      (AdicQuasiBialgebra.ofBialgebra I (MonoidAlgebra k (Multiplicative ℕ))).IsTwistedBy
        J Δ' Φ' ∧
      J.val = of I _ (1 - a • (g k - 1) ⊗ₜ[k] (g k - 1)) := by
  obtain ⟨Δ', Φ', h⟩ := exists_isTwistedBy
    (AdicQuasiBialgebra.ofBialgebra I (MonoidAlgebra k (Multiplicative ℕ))) (twist I ha)
    (map_lid_counit_twist I ha) (map_rid_counit_twist I ha)
  exact ⟨twist I ha, Δ', Φ', h, rfl⟩

/-- The same element is no twist for the algebraic tensor product: over a domain and for
`a ≠ 0`, no invertible element of `k[g] ⊗ k[g]` is `1 - a • (g - 1) ⊗ (g - 1)`. Over `K⟦ℏ⟧` and
for `a = ℏ` the twist exists for the `ℏ`-adically completed tensor product only. -/
theorem not_exists_isTwistedBy_bot_formalTwist [IsDomain k] {a : k} (ha : a ≠ 0) :
    ¬ ∃ (J : (completion (⊥ : Ideal k) (MonoidAlgebra k (Multiplicative ℕ) ⊗[k]
        MonoidAlgebra k (Multiplicative ℕ)))ˣ) (Δ' : _) (Φ' : _),
      (AdicQuasiBialgebra.ofBialgebra (⊥ : Ideal k)
        (MonoidAlgebra k (Multiplicative ℕ))).IsTwistedBy J Δ' Φ' ∧
      J.val = of ⊥ _ (1 - a • (g k - 1) ⊗ₜ[k] (g k - 1)) := by
  rintro ⟨J, -, -, -, hJ⟩
  refine not_isUnit_one_sub_smul_elt k ha ?_
  have h := J.isUnit.map (ofEquiv (⊥ : Ideal k) (MonoidAlgebra k (Multiplicative ℕ) ⊗[k]
    MonoidAlgebra k (Multiplicative ℕ))).symm
  rwa [hJ, ← ofEquiv_apply, AlgEquiv.symm_apply_apply] at h

/-- Twisting does not change the comultiplication of a commutative bialgebra such as `k[g]`:
the twisted comultiplication `J⁻¹ Δ(x) J` is `Δ(x)`. -/
theorem comul_eq_of_isTwistedBy_formalTwist {I : Ideal k}
    {J : (completion I (MonoidAlgebra k (Multiplicative ℕ) ⊗[k]
      MonoidAlgebra k (Multiplicative ℕ)))ˣ}
    {Δ' : MonoidAlgebra k (Multiplicative ℕ) →ₐ[k] completion I
      (MonoidAlgebra k (Multiplicative ℕ) ⊗[k] MonoidAlgebra k (Multiplicative ℕ))}
    {Φ' : completion I ((MonoidAlgebra k (Multiplicative ℕ) ⊗[k]
      MonoidAlgebra k (Multiplicative ℕ)) ⊗[k] MonoidAlgebra k (Multiplicative ℕ))}
    (h : (AdicQuasiBialgebra.ofBialgebra I (MonoidAlgebra k (Multiplicative ℕ))).IsTwistedBy
      J Δ' Φ') :
    Δ' = (AdicQuasiBialgebra.ofBialgebra I (MonoidAlgebra k (Multiplicative ℕ))).comul :=
  (IsTwistedBy.comul_eq_iff_commute h).2 fun x => mul_comm J.val
    ((AdicQuasiBialgebra.ofBialgebra I (MonoidAlgebra k (Multiplicative ℕ))).comul x)

/-- The twist `J = 1 - a • (g - 1) ⊗ (g - 1)` of `k[g]` is not a cocycle when `a²` is not in
`I³`: the twisted associator is not `1`, although the comultiplication is unchanged and
coassociative. -/
theorem associator_ne_one_of_isTwistedBy_formalTwist {I : Ideal k} {a : k} (ha : a ∈ I)
    (h3 : a ^ 2 ∉ I ^ 3)
    {Δ' : MonoidAlgebra k (Multiplicative ℕ) →ₐ[k] completion I
      (MonoidAlgebra k (Multiplicative ℕ) ⊗[k] MonoidAlgebra k (Multiplicative ℕ))}
    {Φ' : completion I ((MonoidAlgebra k (Multiplicative ℕ) ⊗[k]
      MonoidAlgebra k (Multiplicative ℕ)) ⊗[k] MonoidAlgebra k (Multiplicative ℕ))}
    (h : (AdicQuasiBialgebra.ofBialgebra I (MonoidAlgebra k (Multiplicative ℕ))).IsTwistedBy
      (twist I ha) Δ' Φ') :
    Φ' ≠ 1 :=
  fun e => comulRight_twist_mul_ne_comulLeft_twist_mul ha h3
    ((IsTwistedBy.associator_eq_one_iff h (AdicQuasiBialgebra.ofBialgebra_associator I _)).1 e)

/-- The `ℏ`-adic case: over the power series ring `ℚ⟦ℏ⟧`, the bialgebra `ℚ⟦ℏ⟧[g]` has, for the
`ℏ`-adically completed tensor product, the twist `J = 1 - ℏ • (g - 1) ⊗ (g - 1)`; the
twisted associator is not `1`, and `J` is not invertible in the algebraic tensor product. -/
theorem exists_isTwistedBy_powerSeries :
    ∃ (J : (completion (Ideal.span {(PowerSeries.X : PowerSeries ℚ)})
        (MonoidAlgebra (PowerSeries ℚ) (Multiplicative ℕ) ⊗[PowerSeries ℚ]
          MonoidAlgebra (PowerSeries ℚ) (Multiplicative ℕ)))ˣ) (Δ' : _) (Φ' : _),
      (AdicQuasiBialgebra.ofBialgebra (Ideal.span {(PowerSeries.X : PowerSeries ℚ)})
        (MonoidAlgebra (PowerSeries ℚ) (Multiplicative ℕ))).IsTwistedBy J Δ' Φ' ∧
      J.val = of _ _ (1 - (PowerSeries.X : PowerSeries ℚ) •
        (g (PowerSeries ℚ) - 1) ⊗ₜ[PowerSeries ℚ] (g (PowerSeries ℚ) - 1)) ∧
      Φ' ≠ 1 ∧
      ¬ IsUnit (1 - (PowerSeries.X : PowerSeries ℚ) •
        (g (PowerSeries ℚ) - 1) ⊗ₜ[PowerSeries ℚ] (g (PowerSeries ℚ) - 1)) := by
  have ha : (PowerSeries.X : PowerSeries ℚ) ∈ Ideal.span {(PowerSeries.X : PowerSeries ℚ)} :=
    Ideal.mem_span_singleton_self _
  have h3 : (PowerSeries.X : PowerSeries ℚ) ^ 2 ∉
      Ideal.span {(PowerSeries.X : PowerSeries ℚ)} ^ 3 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro h
    have h' := h 2 (by norm_num)
    simp at h'
  obtain ⟨Δ', Φ', h⟩ := exists_isTwistedBy
    (AdicQuasiBialgebra.ofBialgebra (Ideal.span {(PowerSeries.X : PowerSeries ℚ)})
      (MonoidAlgebra (PowerSeries ℚ) (Multiplicative ℕ))) (twist _ ha)
    (map_lid_counit_twist _ ha) (map_rid_counit_twist _ ha)
  exact ⟨twist _ ha, Δ', Φ', h, rfl, associator_ne_one_of_isTwistedBy_formalTwist ha h3 h,
    not_isUnit_one_sub_smul_elt (PowerSeries ℚ) PowerSeries.X_ne_zero⟩

end Formal

end AdicQuasiBialgebraTwistSanity

end Hopf
