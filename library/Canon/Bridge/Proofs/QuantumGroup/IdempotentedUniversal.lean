/-
Maps out of the integral idempotented quantum group from values of the divided powers.
-/
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedPresentation
import Canon.Bridge.Proofs.QuantumGroup.Idempotented

/-!
# Maps out of the integral idempotented quantum group from values of the divided powers

Values of the signed sequences with divided powers in a preadditive category that is linear over
the Laurent polynomials extend to linear maps on the weight spaces of `AU̇` when they satisfy the
relations of the other part of the library. No condition is put on torsion in the groups of morphisms.

## Main statements

* `QuantumGroup.AUdot.exists_linearMap_of_respects`: the maps.
-/

noncomputable section

open CategoryTheory

namespace QuantumGroup

namespace AUdot

/-- Laurent polynomials and the subring `ℤ[q, q⁻¹]` of `ℚ(q)`. -/
def integralLaurentEquiv : LaurentPolynomial ℤ ≃+* Canon.integralLaurent :=
  RingEquiv.ofBijective toIntegralLaurent
    ⟨fun _ _ h => Canon.integralLaurentHom_injective (congrArg Subtype.val h),
      toIntegralLaurent_surjective⟩

/-- A category linear over the Laurent polynomials is linear over `ℤ[q, q⁻¹]`. -/
@[reducible]
def integralLaurentLinear (K : Type*) [Category K] [Preadditive K]
    [Linear (LaurentPolynomial ℤ) K] : Linear Canon.integralLaurent K where
  homModule _ _ := Module.compHom _ integralLaurentEquiv.symm.toRingHom
  smul_comp _ _ _ _ _ _ := Linear.smul_comp ..
  comp_smul _ _ _ _ _ _ := Linear.comp_smul ..

variable {I : Type*} {X : Type*} [AddCommGroup X] (C : CartanDatum I) (α : I → X)
  (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- The weight of a divided letter. -/
theorem seqWeight_replicate (s : Canon.SignedIndex I) (a : ℕ) :
    (C.rootDatum α h hα).seqWeight (List.replicate a s) =
      Udot.wtDiv α [((signedLetter.symm s).1, (signedLetter.symm s).2, a)] := by
  rw [← C.seqWeight_signedPowers α h hα]
  simp

section Family

variable {K : Type*} [Category K] [Preadditive K] (o : X → K)
  (D : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X), lam + Udot.wtDiv α w = mu → (o lam ⟶ o mu))

/-- Values of sequences as values of the divided letters of the other part of the library. -/
abbrev family : (C.rootDatum α h hα).DividedFamily K where
  obj := o
  hom lam mu s a hw := D [((signedLetter.symm s).1, (signedLetter.symm s).2, a)] lam mu
    (by rwa [← seqWeight_replicate C α h hα])

/-- The value of a sequence. -/
theorem family_value
    (hnil : ∀ (lam : X) (hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam),
      D [] lam lam hw = 𝟙 (o lam))
    (happ : ∀ (u v : List (ℤˣ × I × ℕ)) (lam mu nu : X) (hv : lam + Udot.wtDiv α v = mu)
      (hu : mu + Udot.wtDiv α u = nu) (huv : lam + Udot.wtDiv α (u ++ v) = nu),
      D (u ++ v) lam nu huv = D v lam mu hv ≫ D u mu nu hu)
    (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu) :
    (family C α h hα o D).value lam mu (signedPowers w) = D w lam mu hw := by
  have hcongr : ∀ {w w' : List (ℤˣ × I × ℕ)}, w = w' → ∀ (lam mu : X) hw hw',
      D w lam mu hw = D w' lam mu hw' := by rintro w _ rfl lam mu hw hw'; rfl
  induction w generalizing lam mu with
  | nil =>
    obtain rfl : lam = mu := by simpa [Udot.wtDiv] using hw
    rw [signedPowers_nil, Canon.RootDatum.DividedFamily.value_nil, hnil]
  | cons p w ih =>
    obtain ⟨e, i, a⟩ := p
    rw [signedPowers_cons, Canon.RootDatum.DividedFamily.value]
    dsimp only
    generalize_proofs hν
    revert hν
    generalize hdef : mu - (C.rootDatum α h hα).seqWeight
      (List.replicate a (signedLetter (e, i))) = ν
    intro hν
    have hν' : ν = mu - Udot.wtDiv α [(e, i, a)] := by
      rw [← hdef, seqWeight_replicate C α h hα, Equiv.symm_apply_apply]
    have hw₁ : lam + Udot.wtDiv α w = ν := by
      rw [hν', eq_sub_iff_add_eq, ← hw]
      simp [Udot.wtDiv]
      abel
    refine Eq.trans ?_ (happ [(e, i, a)] w lam ν mu hw₁ (by rw [hν', sub_add_cancel])
      (by simpa using hw)).symm
    rw [ih lam ν hw₁]
    exact congrArg _ (hcongr (by simp) _ _ _ _)

end Family

/-- Let `D w : o lam ⟶ o mu` be values for the signed sequences with divided powers, in a
preadditive category linear over the Laurent polynomials, such that `D []` is the identity and
`D (u ++ v)` is `D v` followed by `D u`. Suppose that they satisfy the relations of the other
part of the library. Then there are linear maps on the weight spaces of `AU̇` that send `1_lam` to the
identity, products to composites and the products of divided powers `E_w 1_lam` to `D w`. -/
theorem exists_linearMap_of_respects {K : Type*} [Category K] [Preadditive K]
    [Linear (LaurentPolynomial ℤ) K] (o : X → K)
    (D : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X), lam + Udot.wtDiv α w = mu → (o lam ⟶ o mu))
    (hnil : ∀ (lam : X) (hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam),
      D [] lam lam hw = 𝟙 (o lam))
    (happ : ∀ (u v : List (ℤˣ × I × ℕ)) (lam mu nu : X) (hv : lam + Udot.wtDiv α v = mu)
      (hu : mu + Udot.wtDiv α u = nu) (huv : lam + Udot.wtDiv α (u ++ v) = nu),
      D (u ++ v) lam nu huv = D v lam mu hv ≫ D u mu nu hu)
    (hG : letI := integralLaurentLinear K; (family C α h hα o D).Respects) :
    ∃ γ : ∀ lam mu : X, Hom C α h lam mu →ₗ[LaurentPolynomial ℤ] (o lam ⟶ o mu),
      (∀ lam : X, γ lam lam (one C α h lam) = 𝟙 (o lam)) ∧
      (∀ (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu),
        γ lam nu (comp C α h lam mu nu x y) = γ lam mu y ≫ γ mu nu x) ∧
      ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu),
        γ lam mu (divWord C α h w lam mu hw) = D w lam mu hw := by
  let := integralLaurentLinear K
  have hsmul : ∀ {a b : K} (p : LaurentPolynomial ℤ) (f : a ⟶ b),
      toIntegralLaurent p • f = p • f := fun p f =>
    congrArg (· • f) (integralLaurentEquiv.symm_apply_apply p)
  set R := C.rootDatum α h hα
  let G := family C α h hα o D
  refine ⟨fun lam mu =>
    { toFun := fun x => G.mapForm hG lam mu ((ofOther C α h hα lam mu).symm x)
      map_add' := fun x y => by simp
      map_smul' := fun p x => by rw [ofOther_symm_smul, map_smul, hsmul]; rfl },
    fun lam => ?_, fun lam mu nu x y => ?_, fun w lam mu hw => ?_⟩
  · have h1 : (ofOther C α h hα lam lam).symm (one C α h lam) =
        ⟨R.idempotent lam, R.idempotent_mem_integralForm lam⟩ := by
      rw [AddEquiv.symm_apply_eq, ofOther_idempotent]
    show G.mapForm hG lam lam ((ofOther C α h hα lam lam).symm (one C α h lam)) = _
    rw [h1]
    refine Eq.trans ?_ ((G.mapForm_monomial hG (lam := lam) (mu := lam) []
      (by simp [Canon.RootDatum.lettersWeight])).trans (G.value_nil lam))
    congr 2
    simp [Canon.RootDatum.dividedMonomial, Canon.RootDatum.idempotent]
    rfl
  · show G.mapForm hG lam nu ((ofOther C α h hα lam nu).symm (comp C α h lam mu nu x y)) = _
    rw [show (ofOther C α h hα lam nu).symm (comp C α h lam mu nu x y) =
        R.integralMul lam mu nu ((ofOther C α h hα mu nu).symm x)
          ((ofOther C α h hα lam mu).symm y) by
      rw [AddEquiv.symm_apply_eq, ofOther_mul, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply], G.mapForm_integralMul]
    rfl
  · show G.mapForm hG lam mu ((ofOther C α h hα lam mu).symm (divWord C α h w lam mu hw)) = _
    have hw' : lam + R.seqWeight (Canon.expandDivided (signedPowers w)) = mu := by
      rw [C.seqWeight_signedPowers α h hα, hw]
    rw [show (ofOther C α h hα lam mu).symm (divWord C α h w lam mu hw) =
        ⟨R.dividedMonomial (signedPowers w) hw',
          R.dividedMonomial_mem_integralForm _ _⟩ by
      rw [AddEquiv.symm_apply_eq, ofOther_dividedMonomial], G.mapForm_monomial hG _ hw',
      family_value C α h hα o D hnil happ w lam mu hw]

end AUdot

end QuantumGroup
