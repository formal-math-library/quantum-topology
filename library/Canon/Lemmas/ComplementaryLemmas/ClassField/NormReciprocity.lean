/-
The reciprocity law for the extension of a number field by all roots of unity.
-/
import Canon.Lemmas.ComplementaryLemmas.ClassField.CyclotomicIdele
import Canon.Lemmas.ComplementaryLemmas.ClassField.IdeleCharacter
import Canon.Lemmas.ComplementaryLemmas.ClassField.RootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The reciprocity map of a number field on roots of unity

For a number field `E` the reciprocity map gives an action of the ideles of `E` on the roots of
unity, that is a homomorphism to the finite ideles of `ℚ`. Up to rational numbers it is the inverse
of the norm. The proof uses only that the reciprocity map is continuous, trivial on `E` and sends
uniformisers to Frobenius elements.

* `ComplementaryLemmas.NormReciprocity.cyclotomicReciprocity`: the action on the roots of unity.
* `ComplementaryLemmas.NormReciprocity.mul_cyclotomicReciprocity_mem`: the reciprocity law.
-/

open IsDedekindDomain HeightOneSpectrum NumberField ComplementaryLemmas.AdeleTensor ComplementaryLemmas.IdeleNorm
open ComplementaryLemmas.CyclotomicIdele Rat.HeightOneSpectrum
open scoped WithZero IntermediateField

namespace ComplementaryLemmas.NormReciprocity

/-- The finite ideles of `ℚ` modulo an open subgroup that contains `ℚ` form a finite group. -/
theorem finite_quotient {W : Subgroup (FiniteAdeleRing ℤ ℚ)ˣ}
    (hW : IsOpen (W : Set (FiniteAdeleRing ℤ ℚ)ˣ))
    (hQ : ∀ x : ℚˣ, FiniteAdeleRing.unitEmbedding ℤ ℚ x ∈ W) :
    Finite ((FiniteAdeleRing ℤ ℚ)ˣ ⧸ W) := by
  have := QuotientGroup.discreteTopology hW
  have h : Function.Surjective fun a : integralUnits ℤ ℚ => (a : (FiniteAdeleRing ℤ ℚ)ˣ ⧸ W) := by
    intro c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨x, hx⟩ := exists_valuation_eq_finiteIdele a
    refine ⟨⟨_, inv_mul_mem_integralUnits hx⟩, QuotientGroup.eq.2 ?_⟩
    rw [mul_inv_rev, inv_inv, mul_comm a⁻¹, inv_mul_cancel_right]
    exact hQ x
  have := h.compactSpace (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  exact finite_of_compact_of_discrete

variable {E : Type*} [Field E] [NumberField E]

omit [NumberField E] in
/-- The maximal abelian extension of a field contains all roots of unity. -/
theorem mem_maximalAbelianExtension {N : ℕ} [NeZero N] {ζ : AlgebraicClosure E}
    (hζ : IsPrimitiveRoot ζ N) : ζ ∈ maximalAbelianExtension E (AlgebraicClosure E) := by
  have := hζ.intermediateField_adjoin_isCyclotomicExtension E
  have h : E⟮ζ⟯ ≤ maximalAbelianExtension E (AlgebraicClosure E) :=
    le_iSup_of_le E⟮ζ⟯ <| le_iSup_of_le (IsCyclotomicExtension.finiteDimensional {N} E E⟮ζ⟯) <|
      le_iSup_of_le (IsCyclotomicExtension.isAbelianGalois {N} E E⟮ζ⟯) le_rfl
  exact h (IntermediateField.mem_adjoin_simple_self E ζ)

/-- The maximal abelian extension of a number field has enough roots of unity. -/
instance hasEnoughRootsOfUnity (N : ℕ) [NeZero N] :
    HasEnoughRootsOfUnity (maximalAbelianExtension E (AlgebraicClosure E)) N where
  prim := by
    have : NeZero ((N : ℕ) : AlgebraicClosure E) := NeZero.charZero
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure E) N
    exact ⟨⟨ζ, mem_maximalAbelianExtension hζ⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ⟩
  cyc := rootsOfUnity.isCyclic _ _

/-- The norm of a prime of `ℤ` is the prime number that generates it. -/
theorem absNorm_eq (q : HeightOneSpectrum ℤ) : Ideal.absNorm q.asIdeal = (primesEquiv q : ℕ) := by
  have h1 : ((Rat.IsIntegralClosure.intEquiv ℤ : ℤ ≃+* ℤ) : ℤ →+* ℤ) = RingHom.id ℤ :=
    Subsingleton.elim _ _
  have h2 : Ideal.span {((primesEquiv q : ℕ) : ℤ)} = q.asIdeal :=
    (span_natGenerator q).trans ((congrArg (Ideal.map · q.asIdeal) h1).trans (Ideal.map_id _))
  rw [← h2, Ideal.absNorm_span_singleton]
  simp

variable {n : (AdeleRing (𝓞 E) E)ˣ →* (FiniteAdeleRing ℤ ℚ)ˣ} (hn : IsLocalNorm n)
  (rec : ArtinReciprocityMap E)

/-- The action of the reciprocity map on the roots of unity. -/
noncomputable def cyclotomicReciprocity : (AdeleRing (𝓞 E) E)ˣ →* (FiniteAdeleRing ℤ ℚ)ˣ :=
  ((cyclotomicIdele (maximalAbelianExtension E (AlgebraicClosure E))).comp
    (MulSemiringAction.toRingAut _ _)).comp rec.reciprocity

/-- The action of a uniformiser at `v` on the roots of unity of order prime to `v`. -/
theorem cyclotomicReciprocity_uniformizer {v : HeightOneSpectrum (𝓞 E)}
    {α : (AdeleRing (𝓞 E) E)ˣ} (h₁ : (α : AdeleRing (𝓞 E) E).1 = 1)
    (h₂ : ∀ w, w ≠ v → finitePart w (α : AdeleRing (𝓞 E) E) = 1)
    (h₃ : Valued.v (finitePart v (α : AdeleRing (𝓞 E) E)) = WithZero.exp (-1 : ℤ))
    {q : HeightOneSpectrum ℤ} (hq : ((Ideal.absNorm q.asIdeal : ℕ) : 𝓞 E) ∉ v.asIdeal) :
    (cyclotomicReciprocity rec α : FiniteAdeleRing ℤ ℚ) q = Ideal.absNorm v.asIdeal := by
  refine cyclotomicIdele_apply_eq_natCast q fun k t ht => ?_
  refine RootsOfUnity.reciprocity_apply rec h₁ h₂ h₃ (fun h => hq ?_) ht
  rw [absNorm_eq]
  exact v.isPrime.mem_of_pow_mem k (by exact_mod_cast h)

include hn

/-- The reciprocity law for roots of unity: the value of a homomorphism like the norm and the action
on the roots of unity are inverse to each other modulo `ℚ` and every open subgroup. -/
theorem mul_cyclotomicReciprocity_mem {W : Subgroup (FiniteAdeleRing ℤ ℚ)ˣ}
    (hW : IsOpen (W : Set (FiniteAdeleRing ℤ ℚ)ˣ))
    (hQ : ∀ x : ℚˣ, FiniteAdeleRing.unitEmbedding ℤ ℚ x ∈ W) (α : (AdeleRing (𝓞 E) E)ˣ) :
    n α * cyclotomicReciprocity rec α ∈ W := by
  classical
  have := finite_quotient hW hQ
  obtain ⟨S, hS⟩ := exists_finset_mem hW
  set f : (AdeleRing (𝓞 E) E)ˣ →* (FiniteAdeleRing ℤ ℚ)ˣ ⧸ W :=
    (QuotientGroup.mk' W).comp (n * cyclotomicReciprocity rec) with hf
  have hfW (β) : f β = 1 ↔ n β * cyclotomicReciprocity rec β ∈ W := QuotientGroup.eq_one_iff _
  set T : Finset (HeightOneSpectrum (𝓞 E)) :=
    S.biUnion fun q => (IsLocalNorm.finite_over (E := E) q).toFinset with hT
  have hT' {q} (hq : q ∈ S) {v} (hv : v ∉ T) :
      ((Ideal.absNorm q.asIdeal : ℕ) : 𝓞 E) ∉ v.asIdeal := fun h =>
    hv (Finset.mem_biUnion.2 ⟨q, hq, Set.Finite.mem_toFinset _ |>.2 h⟩)
  obtain ⟨S', hS'⟩ : ∃ S' : Finset (HeightOneSpectrum (𝓞 E)), ∀ β : (AdeleRing (𝓞 E) E)ˣ,
      (β : AdeleRing (𝓞 E) E).1 = 1 →
      (∀ v, Valued.v (finitePart v (β : AdeleRing (𝓞 E) E)) = 1) →
      (∀ v ∈ S', finitePart v (β : AdeleRing (𝓞 E) E) = 1) → cyclotomicReciprocity rec β ∈ W := by
    let j : (FiniteAdeleRing (𝓞 E) E)ˣ →* (AdeleRing (𝓞 E) E)ˣ :=
      Units.map (MonoidHom.inr (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E))
    have hj : Continuous j := Continuous.units_map _ (Continuous.prodMk_right 1)
    obtain ⟨S', hS'⟩ := exists_finset_mem (U := W.comap ((cyclotomicReciprocity rec).comp j))
      (hW.preimage (((continuous_cyclotomicIdele _ E).comp rec.continuous_reciprocity).comp hj))
    refine ⟨S', fun β h₁ h₂ h₃ => ?_⟩
    have hβ : j (Units.map (MonoidHom.snd (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E)) β) = β :=
      Units.ext (Prod.ext h₁.symm rfl)
    rw [← hβ]
    exact hS' _ h₂ h₃
  rw [← hfW]
  refine IdeleCharacter.eq_one f (M := Nat.card ((FiniteAdeleRing ℤ ℚ)ˣ ⧸ W)) Nat.card_pos.ne'
    (fun c => pow_card_eq_one') (fun x => ?_) T (fun v hv β h₁ h₂ h₃ => ?_) (T ∪ S')
    (fun β h₁ h₂ h₃ => ?_) α
  · rw [hfW, hn.principal, cyclotomicReciprocity, MonoidHom.comp_apply, rec.reciprocity_principal,
      map_one, mul_one]
    exact hQ _
  · rw [hfW]
    have hv0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)
    set x : ℚˣ := Units.mk0 _ hv0
    set a := n β * cyclotomicReciprocity rec β with ha
    have h4 (q : HeightOneSpectrum ℤ) : algebraMap ℚ (q.adicCompletion ℚ) x =
        ((Ideal.absNorm v.asIdeal : ℕ) : q.adicCompletion ℚ) := map_natCast _ _
    have h5 : (FiniteAdeleRing.unitEmbedding ℤ ℚ x)⁻¹ * a ∈ W := by
      refine hS _ (inv_mul_mem_integralUnits fun q => ?_) fun q hq => ?_
      · rw [← LocalPowers.valued_algebraMap, h4, ha, Units.val_mul, valued_mul_apply,
          hn.valued_uniformizer q h₃ h₂]
        exact (mul_one _).symm.trans (congrArg _ (unitIdele_mem_integralUnits _ q).symm)
      · rw [mul_comm]
        refine map_mul_inv_eq_one (RestrictedProduct.evalRingHom
          (fun q : HeightOneSpectrum ℤ => q.adicCompletion ℚ) q) ?_
        have h6 : (n β : FiniteAdeleRing ℤ ℚ) q = 1 := hn.component q β fun w hw =>
          h₂ w fun h => hT' hq hv (h ▸ hw)
        have h7 := cyclotomicReciprocity_uniformizer rec h₁ h₂ h₃ (hT' hq hv)
        exact (congrArg₂ (· * ·) h6 h7).trans ((one_mul _).trans (h4 q).symm)
    have h6 := mul_mem (hQ x) h5
    rwa [mul_inv_cancel_left] at h6
  · rw [hfW]
    refine mul_mem (hS _ (fun q => hn.valued_eq_one q fun v _ => h₂ v) fun q hq => ?_)
      (hS' β h₁ h₂ fun v hv => h₃ v (Finset.mem_union_right _ hv))
    exact hn.component q β fun v hv =>
      h₃ v (Finset.mem_union_left _ (by_contra fun h => hT' hq h hv))

end ComplementaryLemmas.NormReciprocity
