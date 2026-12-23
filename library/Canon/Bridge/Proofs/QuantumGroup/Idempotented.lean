/-
The idempotented quantum group and its integral form in the two parts of the library.
-/
import Canon.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Other.Proofs.QuantumGroup.Idempotented
import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Mathlib.Algebra.FreeAlgebra

/-!
# The idempotented quantum group and its integral form in the two parts of the library

For a Cartan datum `C` and simple roots `α` and coroots `h` in an arbitrary abelian group of
weights, pairing to the Cartan matrix, the weight spaces of `U̇` of the two parts of the library are
isomorphic over `ℚ(q)` by an isomorphism that carries products of divided powers to products of
divided powers, products to products and idempotents to idempotents. It restricts to the
integral forms.

## Main definitions

* `QuantumGroup.Udot.ofOther`: the isomorphism of weight spaces.
* `QuantumGroup.AUdot.ofOther`: its restriction to the integral forms.
-/

noncomputable section

namespace QuantumGroup

variable {I : Type*} {X : Type*} [AddCommGroup X]

/-- The free algebra on letters with signs and the algebra of formal combinations of signed
sequences. -/
def freeWordEquiv :
    FreeAlgebra (RatFunc ℚ) (ℤˣ × I) ≃ₐ[RatFunc ℚ] Canon.RootDatum.FreeWord I :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift (RatFunc ℚ) fun s => Canon.RootDatum.word [signedLetter s])
    (MonoidAlgebra.lift (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) (ℤˣ × I))
      (FreeMonoid (Canon.SignedIndex I))
      (FreeMonoid.lift fun s => FreeAlgebra.ι (RatFunc ℚ) (signedLetter.symm s)))
    (MonoidAlgebra.algHom_ext (fun m => by
      induction m using FreeMonoid.inductionOn' with
      | one => simp [MonoidAlgebra.one_def]
      | of_mul s m hm =>
        rw [← one_mul (1 : RatFunc ℚ), ← MonoidAlgebra.single_mul_single, map_mul, map_mul, hm]
        simp [Canon.RootDatum.word]) (Subsingleton.elim _ _))
    (FreeAlgebra.hom_ext (funext fun s => by
      simp [Canon.RootDatum.word]))

/-- A word goes to the word of its signed letters. -/
theorem freeWordEquiv_word (v : List (ℤˣ × I)) :
    freeWordEquiv (UdotOver.word (RatFunc ℚ) v) = Canon.RootDatum.word (v.map signedLetter) := by
  induction v with
  | nil => simp [UdotOver.word]
  | cons s v ih =>
    have h1 : freeWordEquiv (FreeAlgebra.ι (RatFunc ℚ) s) =
        Canon.RootDatum.word [signedLetter s] := by
      simp [freeWordEquiv]
    rw [show UdotOver.word (RatFunc ℚ) (s :: v) =
        FreeAlgebra.ι (RatFunc ℚ) s * UdotOver.word (RatFunc ℚ) v by simp [UdotOver.word],
      map_mul, h1, ih, List.map_cons, ← Canon.RootDatum.word_append, List.singleton_append]

/-- A word of signed letters comes from the word of the letters. -/
theorem freeWordEquiv_symm_word (w : Canon.SignedSequence I) :
    freeWordEquiv.symm (Canon.RootDatum.word w) =
      UdotOver.word (RatFunc ℚ) (w.map signedLetter.symm) := by
  rw [AlgEquiv.symm_apply_eq, freeWordEquiv_word, List.map_map]
  simp

namespace CartanDatum

variable (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- The quantum Serre elements agree. -/
theorem freeWordEquiv_qSerre (e : ℤˣ) (i j : I) :
    freeWordEquiv (qSerre (RatFunc ℚ) (Udot.indeterminate ^ C.d i) (C.serreExp i j)
        (FreeAlgebra.ι (RatFunc ℚ) (e, i)) (FreeAlgebra.ι (RatFunc ℚ) (e, j))) =
      C.toOther.quantumSerre Canon.qVar
        (fun l => Canon.RootDatum.word [signedLetter (e, l)]) i j := by
  have h1 : ∀ s : ℤˣ × I, freeWordEquiv (FreeAlgebra.ι (RatFunc ℚ) s) =
      Canon.RootDatum.word [signedLetter s] := fun s => by
    simpa [UdotOver.word] using freeWordEquiv_word [s]
  simp only [qSerre, Canon.CartanDatum.quantumSerre, map_sum, map_smul, map_mul, map_pow, h1,
    otherQBinom_eq, qVar_eq_indeterminate]
  rfl

/-- The weight of a word of signed letters. -/
theorem seqWeight_map (v : List (ℤˣ × I)) :
    (C.rootDatum α h hα).seqWeight (v.map signedLetter) = UdotOver.wt α v :=
  C.seqWeight_map_signedLetter α h hα v

/-- The relations of `U̇` at a weight in the two parts of the library. -/
theorem isUdotRelation_iff (ν : X) (r : Canon.RootDatum.FreeWord I) :
    (C.rootDatum α h hα).IsUdotRelation ν r ↔
      (∃ i : I, r = freeWordEquiv (FreeAlgebra.ι (RatFunc ℚ) (1, i) *
          FreeAlgebra.ι (RatFunc ℚ) (-1, i) - FreeAlgebra.ι (RatFunc ℚ) (-1, i) *
          FreeAlgebra.ι (RatFunc ℚ) (1, i) - algebraMap (RatFunc ℚ) _
            (qInt (Udot.indeterminate ^ C.d i) (h i ν)))) ∨
      (∃ i j : I, i ≠ j ∧ r = freeWordEquiv (FreeAlgebra.ι (RatFunc ℚ) (1, i) *
          FreeAlgebra.ι (RatFunc ℚ) (-1, j) - FreeAlgebra.ι (RatFunc ℚ) (-1, j) *
          FreeAlgebra.ι (RatFunc ℚ) (1, i))) ∨
      ∃ (e : ℤˣ) (i j : I), i ≠ j ∧ r = freeWordEquiv (qSerre (RatFunc ℚ)
        (Udot.indeterminate ^ C.d i) (C.serreExp i j) (FreeAlgebra.ι (RatFunc ℚ) (e, i))
        (FreeAlgebra.ι (RatFunc ℚ) (e, j))) := by
  have h1 : ∀ s : ℤˣ × I, freeWordEquiv (FreeAlgebra.ι (RatFunc ℚ) s) =
      Canon.RootDatum.word [signedLetter s] := fun s => by
    simpa [UdotOver.word] using freeWordEquiv_word [s]
  simp only [map_sub, map_mul, map_smul, map_one, h1, freeWordEquiv_qSerre C,
    ← Canon.RootDatum.word_append, List.singleton_append, Algebra.algebraMap_eq_smul_one,
    signedLetter_one, signedLetter_neg_one]
  constructor
  · intro hr
    cases hr with
    | commute i j hij => exact Or.inr (Or.inl ⟨i, j, hij, rfl⟩)
    | commutator i =>
      refine Or.inl ⟨i, ?_⟩
      rw [otherQInt_eq, qVar_eq_indeterminate]
      rfl
    | serrePos i j hij => exact Or.inr (Or.inr ⟨1, i, j, hij, by simp⟩)
    | serreNeg i j hij => exact Or.inr (Or.inr ⟨-1, i, j, hij, by simp⟩)
  · rintro (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨e, i, j, hij, rfl⟩)
    · have := Canon.RootDatum.IsUdotRelation.commutator (R := C.rootDatum α h hα) (ν := ν) i
      rwa [otherQInt_eq, qVar_eq_indeterminate] at this
    · exact .commute i j hij
    · rcases Int.units_eq_one_or e with rfl | rfl
      · simpa using Canon.RootDatum.IsUdotRelation.serrePos (R := C.rootDatum α h hα) (ν := ν)
          i j hij
      · simpa using Canon.RootDatum.IsUdotRelation.serreNeg (R := C.rootDatum α h hα) (ν := ν)
          i j hij

/-- An element of the relation ideal of `U̇ 1_λ` is a combination that vanishes on `1_λ`. -/
theorem freeWordEquiv_mem_relationSpan {lam : X} {a : FreeAlgebra (RatFunc ℚ) (ℤˣ × I)}
    (ha : a ∈ UdotOver.relIdeal C α h (RatFunc ℚ) Udot.indeterminate lam) :
    freeWordEquiv a ∈ (C.rootDatum α h hα).relationSpan lam := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    have key : ∀ (v : List (ℤˣ × I)) (r : Canon.RootDatum.FreeWord I),
        (C.rootDatum α h hα).IsUdotRelation (lam + UdotOver.wt α v) r →
        r * freeWordEquiv (UdotOver.word (RatFunc ℚ) v) ∈
          (C.rootDatum α h hα).relationSpan lam := fun v r hr =>
      Submodule.subset_span ⟨[], v.map signedLetter, r, by rwa [seqWeight_map],
        by rw [freeWordEquiv_word]; simp⟩
    rcases hx with ((⟨i, v, rfl⟩ | ⟨i, j, v, hij, rfl⟩) | ⟨e, i, j, v, hij, rfl⟩) | hx
    · rw [map_mul]
      exact key v _ ((isUdotRelation_iff C α h hα _ _).2 (Or.inl ⟨i, rfl⟩))
    · rw [map_mul]
      exact key v _ ((isUdotRelation_iff C α h hα _ _).2 (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))
    · rw [map_mul]
      exact key v _ ((isUdotRelation_iff C α h hα _ _).2 (Or.inr (Or.inr ⟨e, i, j, hij, rfl⟩)))
    · exact absurd hα hx
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul b x _ hx =>
    rw [smul_eq_mul, map_mul]
    induction freeWordEquiv b using MonoidAlgebra.induction_on with
    | of m =>
      simpa [Canon.RootDatum.word] using
        (C.rootDatum α h hα).word_mul_mem_relationSpan (FreeMonoid.toList m) hx
    | add y z hy hz => simpa [add_mul] using add_mem hy hz
    | smul c y hy => simpa using Submodule.smul_mem _ c hy

/-- A combination that vanishes on `1_λ` is in the relation ideal of `U̇ 1_λ`. -/
theorem freeWordEquiv_symm_mem_relIdeal {lam : X} {a : Canon.RootDatum.FreeWord I}
    (ha : a ∈ (C.rootDatum α h hα).relationSpan lam) :
    freeWordEquiv.symm a ∈ UdotOver.relIdeal C α h (RatFunc ℚ) Udot.indeterminate lam := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, r, hr, rfl⟩ := hx
    rw [map_mul, map_mul, freeWordEquiv_symm_word, freeWordEquiv_symm_word, mul_assoc,
      ← smul_eq_mul (UdotOver.word (RatFunc ℚ) _)]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hwt : UdotOver.wt α (v.map signedLetter.symm) =
        (C.rootDatum α h hα).seqWeight v := by
      rw [← seqWeight_map C α h hα, List.map_map]
      simp
    rcases (isUdotRelation_iff C α h hα _ _).1 hr with
      ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨e, i, j, hij, rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨i, _, by rw [AlgEquiv.symm_apply_apply, hwt]⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, j, _, hij, by rw [AlgEquiv.symm_apply_apply]⟩))
    · exact Or.inl (Or.inr ⟨e, i, j, _, hij, by rw [AlgEquiv.symm_apply_apply]⟩)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul, Algebra.smul_def, ← smul_eq_mul]
    exact Submodule.smul_mem _ _ hx

/-- A combination of words of a weight, as a combination of signed sequences between weights. -/
theorem freeWordEquiv_mem_wordSpan {ν lam mu : X} (hν : lam + ν = mu)
    {a : FreeAlgebra (RatFunc ℚ) (ℤˣ × I)} (ha : a ∈ UdotOver.wtSpan α (RatFunc ℚ) ν) :
    freeWordEquiv a ∈ (C.rootDatum α h hα).wordSpan lam mu := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [freeWordEquiv_word]
    exact (C.rootDatum α h hα).word_mem_wordSpan (by rw [seqWeight_map, hv, hν])
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul c x _ hx => simpa using Submodule.smul_mem _ c hx

/-- A combination of signed sequences between weights, as a combination of words of a weight. -/
theorem freeWordEquiv_symm_mem_wtSpan {lam mu : X} {a : Canon.RootDatum.FreeWord I}
    (ha : a ∈ (C.rootDatum α h hα).wordSpan lam mu) :
    freeWordEquiv.symm a ∈ UdotOver.wtSpan α (RatFunc ℚ) (mu - lam) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [freeWordEquiv_symm_word]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    rw [← seqWeight_map C α h hα, List.map_map]
    simp [← hw]
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul c x _ hx => simpa using Submodule.smul_mem _ c hx

end CartanDatum

namespace Udot

variable (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)

open UdotOver (mk)

/-- The class in this library of a combination of signed sequences between two weights. -/
def ofOtherWords (lam mu : X) : (C.rootDatum α h hα).wordSpan lam mu →ₗ[RatFunc ℚ]
    UdotOver.Hom C α h (RatFunc ℚ) indeterminate lam mu :=
  mk C α h (RatFunc ℚ) indeterminate lam mu (mu - lam) (add_sub_cancel lam mu) ∘ₗ
    ((freeWordEquiv.symm.toLinearMap ∘ₗ Submodule.subtype _).codRestrict _
      fun x => C.freeWordEquiv_symm_mem_wtSpan α h hα x.2)

/-- The kernel of the class map is that of the other part of the library. -/
theorem ofOtherWords_eq_zero_iff {lam mu : X} (x : (C.rootDatum α h hα).wordSpan lam mu) :
    ofOtherWords C α h hα lam mu x = 0 ↔ x.1 ∈ (C.rootDatum α h hα).relationSpan lam := by
  simp only [ofOtherWords, LinearMap.comp_apply, UdotOver.mk_eq_zero_iff]
  refine ⟨fun hx => ?_, C.freeWordEquiv_symm_mem_relIdeal α h hα⟩
  have hx' := C.freeWordEquiv_mem_relationSpan α h hα hx
  exact (congrArg (· ∈ _) (freeWordEquiv.apply_symm_apply x.1)).mp hx'

/-- The map from the weight space of `U̇` of the other part of the library. -/
def ofOtherMap (lam mu : X) : (C.rootDatum α h hα).IdempotentedHom lam mu →ₗ[RatFunc ℚ]
    UdotOver.Hom C α h (RatFunc ℚ) indeterminate lam mu :=
  Submodule.liftQ _ (ofOtherWords C α h hα lam mu)
    fun x hx => LinearMap.mem_ker.2 ((ofOtherWords_eq_zero_iff C α h hα x).2 hx)

/-- The value on a class. -/
@[simp]
theorem ofOtherMap_toHom {lam mu : X} (x : (C.rootDatum α h hα).wordSpan lam mu) :
    ofOtherMap C α h hα lam mu ((C.rootDatum α h hα).toHom lam mu x) =
      ofOtherWords C α h hα lam mu x :=
  rfl

/-- The map of weight spaces is bijective. -/
theorem ofOtherMap_bijective (lam mu : X) :
    Function.Bijective (ofOtherMap C α h hα lam mu) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := (C.rootDatum α h hα).toHom_surjective _ _ x
    exact (C.rootDatum α h hα).toHom_eq_zero.2
      ((ofOtherWords_eq_zero_iff C α h hα x).1 hx)
  · obtain ⟨a, rfl⟩ :=
      UdotOver.mk_surjective C α h (RatFunc ℚ) indeterminate lam mu (mu - lam)
        (add_sub_cancel lam mu) y
    refine ⟨(C.rootDatum α h hα).toHom lam mu
      ⟨freeWordEquiv a.1, C.freeWordEquiv_mem_wordSpan α h hα (add_sub_cancel lam mu) a.2⟩, ?_⟩
    rw [ofOtherMap_toHom, ofOtherWords, LinearMap.comp_apply]
    exact congrArg _ (Subtype.ext (freeWordEquiv.symm_apply_apply a.1))

/-- The weight spaces of `U̇` of the two parts of the library are isomorphic. -/
def ofOther (lam mu : X) : (C.rootDatum α h hα).IdempotentedHom lam mu ≃ₗ[RatFunc ℚ]
    UdotOver.Hom C α h (RatFunc ℚ) indeterminate lam mu :=
  LinearEquiv.ofBijective _ (ofOtherMap_bijective C α h hα lam mu)

/-- The class of a combination in `U̇ 1_λ`. -/
theorem coe_ofOther_toHom {lam mu : X} (x : (C.rootDatum α h hα).wordSpan lam mu) :
    (ofOther C α h hα lam mu ((C.rootDatum α h hα).toHom lam mu x)).1 =
      UdotOver.mkFrom C α h (RatFunc ℚ) indeterminate lam (freeWordEquiv.symm x.1) :=
  rfl

/-- The isomorphism takes products to products. -/
theorem ofOther_mul {lam mu nu : X} (x : (C.rootDatum α h hα).IdempotentedHom mu nu)
    (y : (C.rootDatum α h hα).IdempotentedHom lam mu) :
    ofOther C α h hα lam nu ((C.rootDatum α h hα).idempotentedMul lam mu nu x y) =
      UdotOver.comp C α h (RatFunc ℚ) indeterminate lam mu nu (ofOther C α h hα mu nu x)
        (ofOther C α h hα lam mu y) := by
  obtain ⟨a, rfl⟩ := (C.rootDatum α h hα).toHom_surjective _ _ x
  obtain ⟨b, rfl⟩ := (C.rootDatum α h hα).toHom_surjective _ _ y
  rw [Canon.RootDatum.idempotentedMul_toHom]
  refine Subtype.ext ?_
  rw [coe_ofOther_toHom, map_mul, UdotOver.coe_comp]
  exact ((UdotOver.mulFrom_mkFrom C α h (RatFunc ℚ) indeterminate lam mu _ _ _).trans
    (UdotOver.smul_mkFrom C α h (RatFunc ℚ) indeterminate lam _ _)).symm

/-- The products of divided powers in the free algebra. -/
theorem freeWordEquiv_divWordFree (w : List (ℤˣ × I × ℕ)) :
    freeWordEquiv (UdotOver.divWordFree C (RatFunc ℚ) indeterminate w) =
      ((signedPowers w).map fun p =>
        (Canon.qFactorial (Canon.qVar ^ C.toOther.d p.1.index) p.2 : RatFunc ℚ)⁻¹).prod •
        Canon.RootDatum.word (Canon.expandDivided (signedPowers w)) := by
  induction w with
  | nil => simp [UdotOver.divWordFree]
  | cons s w ih =>
    have hp : ∀ n : ℕ, Canon.RootDatum.word [signedLetter (s.1, s.2.1)] ^ n =
        Canon.RootDatum.word (List.replicate n (signedLetter (s.1, s.2.1))) := fun n => by
      induction n with
      | zero => simp
      | succ n hn =>
        rw [pow_succ', hn, List.replicate_succ, ← Canon.RootDatum.word_append,
          List.singleton_append]
    rw [show UdotOver.divWordFree C (RatFunc ℚ) indeterminate (s :: w) =
        dividedPowerB (indeterminate ^ C.d s.2.1) (FreeAlgebra.ι (RatFunc ℚ) (s.1, s.2.1))
          s.2.2 * UdotOver.divWordFree C (RatFunc ℚ) indeterminate w by
      simp [UdotOver.divWordFree]]
    rw [map_mul, ih, dividedPowerB, Ring.inverse_eq_inv', map_smul, map_pow,
      show freeWordEquiv (FreeAlgebra.ι (RatFunc ℚ) (s.1, s.2.1)) =
        Canon.RootDatum.word [signedLetter (s.1, s.2.1)] by
        simpa [UdotOver.word] using freeWordEquiv_word [(s.1, s.2.1)],
      hp, smul_mul_smul_comm, ← Canon.RootDatum.word_append]
    simp [otherQFactorial_eq, qVar_eq_indeterminate]

/-- The isomorphism takes products of divided powers to products of divided powers. -/
theorem ofOther_dividedMonomial (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + wtDiv α w = mu)
    (hw' : lam + (C.rootDatum α h hα).seqWeight (Canon.expandDivided (signedPowers w)) = mu) :
    ofOther C α h hα lam mu ((C.rootDatum α h hα).dividedMonomial (signedPowers w) hw') =
      UdotOver.divWord C α h (RatFunc ℚ) indeterminate w lam mu hw := by
  refine Subtype.ext ?_
  rw [Canon.RootDatum.dividedMonomial, Canon.RootDatum.ofSeq, ← map_smul, coe_ofOther_toHom,
    Submodule.coe_smul, ← freeWordEquiv_divWordFree, AlgEquiv.symm_apply_apply]
  rfl

/-- The isomorphism takes idempotents to idempotents. -/
theorem ofOther_idempotent (lam : X) :
    ofOther C α h hα lam lam ((C.rootDatum α h hα).idempotent lam) =
      UdotOver.one C α h (RatFunc ℚ) indeterminate lam := by
  refine Subtype.ext ?_
  rw [Canon.RootDatum.idempotent, Canon.RootDatum.ofSeq, coe_ofOther_toHom]
  simp [UdotOver.one]

end Udot

namespace AUdot

variable (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- A Laurent polynomial as an element of the subring `ℤ[q, q⁻¹]` of `ℚ(q)`. -/
def toIntegralLaurent : LaurentPolynomial ℤ →+* Canon.integralLaurent :=
  Canon.integralLaurentHom.rangeRestrict

/-- Every element of `ℤ[q, q⁻¹]` is a Laurent polynomial. -/
theorem toIntegralLaurent_surjective : Function.Surjective toIntegralLaurent :=
  Canon.integralLaurentHom.rangeRestrict_surjective

/-- The isomorphism of weight spaces carries the integral form to the integral form. -/
theorem ofOther_mem_iff {lam mu : X} (x : (C.rootDatum α h hα).IdempotentedHom lam mu) :
    x ∈ (C.rootDatum α h hα).integralForm lam mu ↔
      Udot.ofOther C α h hα lam mu x ∈
        AUdotOver.homSubmodule C α h (RatFunc ℚ) Udot.indeterminate lam mu := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, hs, rfl⟩ := hy
      obtain ⟨w, rfl⟩ := signedPowers_surjective s
      refine Submodule.subset_span ⟨w, ?_, Udot.ofOther_dividedMonomial C α h hα w lam mu ?_ hs⟩
      all_goals rwa [← C.seqWeight_signedPowers α h hα]
    | zero => simp
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | smul t a _ ha =>
      obtain ⟨p, rfl⟩ := toIntegralLaurent_surjective t
      rw [Subring.smul_def, map_smul]
      exact Submodule.smul_mem _ p ha
  · intro hx
    obtain ⟨y, hy⟩ : ∃ y, Udot.ofOther C α h hα lam mu x = y := ⟨_, rfl⟩
    rw [hy] at hx
    rw [← LinearEquiv.eq_symm_apply] at hy
    subst hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w, hw, rfl⟩ := hz
      have hw' : lam + (C.rootDatum α h hα).seqWeight
          (Canon.expandDivided (signedPowers w)) = mu := by
        rwa [C.seqWeight_signedPowers α h hα]
      rw [← Udot.ofOther_dividedMonomial C α h hα w lam mu hw hw', LinearEquiv.symm_apply_apply]
      exact (C.rootDatum α h hα).dividedMonomial_mem_integralForm _ _
    | zero => simp
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | smul p a _ ha =>
      rw [AUdotOver.laurent_smul_def, map_smul]
      exact Submodule.smul_mem _ (toIntegralLaurent p) ha

/-- The integral forms of the two parts of the library are isomorphic. -/
def ofOther (lam mu : X) :
    (C.rootDatum α h hα).integralForm lam mu ≃+ AUdot.Hom C α h lam mu where
  toFun x := ⟨Udot.ofOther C α h hα lam mu x.1, (ofOther_mem_iff C α h hα x.1).1 x.2⟩
  invFun y := ⟨(Udot.ofOther C α h hα lam mu).symm y.1,
    (ofOther_mem_iff C α h hα _).2 (by rw [LinearEquiv.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext ((Udot.ofOther C α h hα lam mu).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((Udot.ofOther C α h hα lam mu).apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add (Udot.ofOther C α h hα lam mu) x.1 y.1)

/-- The isomorphism is semilinear over the Laurent polynomials. -/
theorem ofOther_smul {lam mu : X} (p : LaurentPolynomial ℤ)
    (x : (C.rootDatum α h hα).integralForm lam mu) :
    ofOther C α h hα lam mu (toIntegralLaurent p • x) = p • ofOther C α h hα lam mu x :=
  Subtype.ext <| map_smul (Udot.ofOther C α h hα lam mu) (Canon.integralLaurentHom p) x.1

/-- The inverse isomorphism is semilinear over the Laurent polynomials. -/
theorem ofOther_symm_smul {lam mu : X} (p : LaurentPolynomial ℤ) (y : AUdot.Hom C α h lam mu) :
    (ofOther C α h hα lam mu).symm (p • y) =
      toIntegralLaurent p • (ofOther C α h hα lam mu).symm y := by
  rw [AddEquiv.symm_apply_eq, ofOther_smul, AddEquiv.apply_symm_apply]

/-- The isomorphism of integral forms takes products to products. -/
theorem ofOther_mul {lam mu nu : X} (x : (C.rootDatum α h hα).integralForm mu nu)
    (y : (C.rootDatum α h hα).integralForm lam mu) :
    ofOther C α h hα lam nu ((C.rootDatum α h hα).integralMul lam mu nu x y) =
      AUdot.comp C α h lam mu nu (ofOther C α h hα mu nu x) (ofOther C α h hα lam mu y) :=
  Subtype.ext (Udot.ofOther_mul C α h hα x.1 y.1)

/-- The isomorphism of integral forms takes products of divided powers to products of divided
powers. -/
theorem ofOther_dividedMonomial (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + Udot.wtDiv α w = mu)
    (hw' : lam + (C.rootDatum α h hα).seqWeight (Canon.expandDivided (signedPowers w)) = mu) :
    ofOther C α h hα lam mu ⟨(C.rootDatum α h hα).dividedMonomial (signedPowers w) hw',
        (C.rootDatum α h hα).dividedMonomial_mem_integralForm _ _⟩ =
      AUdot.divWord C α h w lam mu hw :=
  Subtype.ext (Udot.ofOther_dividedMonomial C α h hα w lam mu hw hw')

/-- The isomorphism of integral forms takes idempotents to idempotents. -/
theorem ofOther_idempotent (lam : X) :
    ofOther C α h hα lam lam ⟨(C.rootDatum α h hα).idempotent lam,
        (C.rootDatum α h hα).idempotent_mem_integralForm lam⟩ = AUdot.one C α h lam :=
  Subtype.ext (Udot.ofOther_idempotent C α h hα lam)

end AUdot

end QuantumGroup
