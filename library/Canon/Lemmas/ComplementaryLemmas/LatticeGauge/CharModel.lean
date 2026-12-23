/-
Operators that satisfy the relations of a lattice gauge theory with characters as labels.
-/
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.Characters
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.LinkChains

/-!
# A lattice gauge theory with characters as labels

Let `A` be a Hopf algebra with universal R-matrix `R`, let `χ I`, for `I` in a commutative group,
be characters with `χ (I + J) = χ I · χ J` whose values on `R` have absolute value one, and let `Γ`
be a ciliated graph with finitely many links.  On the finitely supported functions on the
labellings of the edges with values in `⨂_x A` there are operators `gaugeOp ξ` and `linkOp i I`,
which satisfy the relations between the gauge transformations and the quantum lattice connection.

## Main results

* `ComplementaryLemmas.LatticeGauge.gaugeOp_mul_linkOp`: covariance.
* `ComplementaryLemmas.LatticeGauge.linkOp_mul_linkOp`, `ComplementaryLemmas.LatticeGauge.linkOp_mul_reverse`:
  the products on one edge.
* `ComplementaryLemmas.LatticeGauge.linkOp_exchange_of_before`,
  `ComplementaryLemmas.LatticeGauge.linkOp_exchange_of_apart`: the exchange relations of two links whose
  only common end is the target of both, and of two links without a common end.
* `ComplementaryLemmas.LatticeGauge.gaugeOp_injective`,
  `ComplementaryLemmas.LatticeGauge.linearIndependent_linkOp`: the operators are as independent as
  possible.
-/

open TensorProduct Coalgebra Hopf Hopf.LatticeAlgebra

noncomputable section

namespace ComplementaryLemmas.LatticeGauge

open Combinatorics

variable {A ι S L : Type*} [Ring A] [HopfAlgebra ℂ A] [AddCommGroup ι] [LinearOrder L] [Fintype L]
  (Γ : CiliatedLinkGraph S L) {χ : ι → A →ₐ[ℂ] ℂ} (hχ : ∀ I J, χ (I + J) = charMul (χ I) (χ J))

section Flux

variable [DecidableEq S]

/-- The labels that a labelling of the edges brings to the vertices: an edge brings its label to
its target and the opposite label to its source. -/
def flux : (Edge Γ → ι) →+ S → ι :=
  ∑ e : Edge Γ, (AddMonoidHom.single (fun _ : S => ι) (Γ.target e) -
    AddMonoidHom.single (fun _ : S => ι) (Γ.target (Γ.reverse e))).comp
      (Pi.evalAddMonoidHom (fun _ : Edge Γ => ι) e)

theorem flux_chain (i : L) (I : ι) :
    flux Γ (chain Γ i I) = Pi.single (Γ.target i) I - Pi.single (Γ.target (Γ.reverse i)) I := by
  rw [flux, AddMonoidHom.finsetSum_apply, Finset.sum_eq_single (edgeOf Γ i)]
  · rw [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, chain_apply, Pi.smul_apply,
      Pi.single_eq_same, map_zsmul, linkSign, edgeOf, AddMonoidHom.sub_apply,
      AddMonoidHom.single_apply, AddMonoidHom.single_apply]
    split_ifs
    · rw [one_smul]
    · rw [neg_smul, one_smul, Γ.reverse_reverse, neg_sub]
  · intro e _ he
    rw [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, chain_apply, Pi.smul_apply,
      Pi.single_eq_of_ne he, smul_zero, map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

include hχ in
/-- The local characters of a link are those of the labels that it brings to the vertices. -/
theorem localChar_eq_flux (hΓ : ∀ i, Γ.target (Γ.reverse i) ≠ Γ.target i) (i : L) (I : ι) (z : S) :
    localChar Γ χ i I z = χ (flux Γ (chain Γ i I) z) := by
  rw [flux_chain, localChar]
  split_ifs with h₁ h₂
  · subst h₁
    rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (hΓ i), zero_sub]
    exact AlgHom.toLinearMap_injective (char_neg hχ I).symm
  · subst h₂
    rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h₁, sub_zero]
  · rw [Pi.sub_apply, Pi.single_eq_of_ne h₁, Pi.single_eq_of_ne h₂, sub_zero]
    exact (char_zero hχ).symm

end Flux

section Gauge

variable [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
variable (A S) in
/-- The gauge algebra is not zero. -/
theorem nontrivial_piTensor : Nontrivial (⨂[ℂ] _ : S, A) :=
  (liftCommuting (G := fun _ : S => A) (fun _ => Bialgebra.counitAlgHom ℂ A)
    fun _ _ _ _ _ => mul_comm _ _).toRingHom.domain_nontrivial

/-- Two homomorphisms out of `⨂_x A` that agree on every factor are equal. -/
theorem algHom_ext_single {B : Type*} [Ring B] [Algebra ℂ B] {f g : (⨂[ℂ] _ : S, A) →ₐ[ℂ] B}
    (h : ∀ (z : S) (a : A), f (PiTensorProduct.singleAlgHom z a) =
      g (PiTensorProduct.singleAlgHom z a)) : f = g := by
  have h' := eq_top_of_single_mem (G := fun _ : S => A) (AlgHom.equalizer f g) h
  exact AlgHom.ext fun ξ => (h' ▸ Algebra.mem_top : ξ ∈ AlgHom.equalizer f g)

theorem twistAll_comp (ψ ψ' : S → A →ₐ[ℂ] ℂ) :
    (twistAll ψ).comp (twistAll ψ') = twistAll fun z => charMul (ψ' z) (ψ z) := by
  refine algHom_ext_single fun z a => ?_
  rw [AlgHom.comp_apply, twistAll_single, twistAll_single, twistAll_single, ← charTwist_comp,
    AlgHom.comp_apply]

theorem twistAll_counit :
    twistAll (fun _ : S => Bialgebra.counitAlgHom ℂ A) = AlgHom.id ℂ (⨂[ℂ] _ : S, A) := by
  refine algHom_ext_single fun z a => ?_
  rw [twistAll_single, charTwist_counit]
  rfl

/-- The action of the labellings of the edges on `⨂_x A` by the twists at the vertices. -/
def fluxTwist : Multiplicative (Edge Γ → ι) →* ((⨂[ℂ] _ : S, A) →ₐ[ℂ] ⨂[ℂ] _ : S, A) where
  toFun v := twistAll fun z => χ (flux Γ v.toAdd z)
  map_one' := by
    rw [toAdd_one, map_zero]
    exact (congrArg _ (funext fun _ => char_zero hχ)).trans twistAll_counit
  map_mul' v w := by
    refine .trans ?_ (twistAll_comp _ _).symm
    refine congrArg _ (funext fun z => ?_)
    rw [← hχ, toAdd_mul, add_comm v.toAdd, map_add]
    rfl

theorem fluxTwist_chain (hΓ : ∀ i, Γ.target (Γ.reverse i) ≠ Γ.target i) (i : L) (I : ι) :
    fluxTwist Γ hχ (.ofAdd (chain Γ i I)) = twistAll (localChar Γ χ i I) :=
  congrArg twistAll (funext fun z => (localChar_eq_flux Γ hχ hΓ i I z).symm)

/-- The operator of a gauge transformation. -/
def gaugeOp : (⨂[ℂ] _ : S, A) →ₐ[ℂ] Module.End ℂ ((Edge Γ → ι) →₀ ⨂[ℂ] _ : S, A) :=
  diagOp (fluxTwist Γ hχ)

theorem gaugeOp_injective : Function.Injective (gaugeOp (S := S) Γ hχ) :=
  diagOp_injective _

end Gauge

section Links

variable {R : A ⊗[ℂ] A} (hR : IsUniversalRMatrix ℂ R)
  (h1 : ∀ I J, ‖charPair (χ I) (χ J) R‖ = 1)

/-- The operator of a link with a label. -/
def linkOp (i : L) (I : ι) : Module.End ℂ ((Edge Γ → ι) →₀ ⨂[ℂ] _ : S, A) :=
  shiftOp _ circleChar (chainForm Γ (charForm hχ hR h1)) (chain Γ i I)

/-- On one link the labels add. -/
theorem linkOp_mul_linkOp (i : L) (I J : ι) :
    linkOp Γ hχ hR h1 i I * linkOp Γ hχ hR h1 i J = linkOp Γ hχ hR h1 i (I + J) := by
  rw [linkOp, linkOp, linkOp, shiftOp_mul, chainForm_chain_self, AddChar.map_zero_eq_one, one_smul,
    map_add]

/-- The operators of one link with different labels are linearly independent. -/
theorem linearIndependent_linkOp [Nontrivial (⨂[ℂ] _ : S, A)] (i : L) :
    LinearIndependent ℂ (linkOp Γ hχ hR h1 i) := by
  refine (linearIndependent_shiftOp circleChar _).comp (chain Γ i) fun I J h => ?_
  have h' := congrFun h (edgeOf Γ i)
  rw [chain_apply, chain_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_same, linkSign] at h'
  split_ifs at h'
  · rwa [one_smul, one_smul] at h'
  · rwa [neg_smul, neg_smul, one_smul, one_smul, neg_inj] at h'

theorem linkOp_zero (i : L) : linkOp Γ hχ hR h1 i 0 = 1 := by
  rw [linkOp, map_zero, shiftOp_zero]

theorem linkOp_reverse (i : L) (I : ι) :
    linkOp Γ hχ hR h1 (Γ.reverse i) I = linkOp Γ hχ hR h1 i (-I) := by
  rw [linkOp, linkOp, chain_reverse]

/-- The reversed link is the inverse. -/
theorem linkOp_mul_reverse (i : L) (I : ι) :
    linkOp Γ hχ hR h1 i I * linkOp Γ hχ hR h1 (Γ.reverse i) I = 1 := by
  rw [linkOp_reverse, linkOp_mul_linkOp, add_neg_cancel, linkOp_zero]

/-- The exchange of two links on different edges. -/
theorem linkOp_exchange {i j : L} (h : edgeOf Γ i ≠ edgeOf Γ j) (I J : ι) :
    linkOp Γ hχ hR h1 i I * linkOp Γ hχ hR h1 j J =
      circleChar (linkForm Γ (charForm hχ hR h1) i j I J) •
        (linkOp Γ hχ hR h1 j J * linkOp Γ hχ hR h1 i I) :=
  shiftOp_exchange _ _ (chainForm_chain_comm Γ _ h I J)

end Links

section Relations

variable [Fintype S] [DecidableEq S] (hΓ : ∀ i, Γ.target (Γ.reverse i) ≠ Γ.target i) {R : A ⊗[ℂ] A}
  (hR : IsUniversalRMatrix ℂ R) (h1 : ∀ I J, ‖charPair (χ I) (χ J) R‖ = 1)

include hΓ

/-- Covariance. -/
theorem gaugeOp_mul_linkOp (ξ : ⨂[ℂ] _ : S, A) (i : L) (I : ι) :
    gaugeOp Γ hχ ξ * linkOp Γ hχ hR h1 i I =
      linkOp Γ hχ hR h1 i I * gaugeOp Γ hχ (twistAll (localChar Γ χ i I) ξ) := by
  rw [gaugeOp, linkOp, diagOp_mul_shiftOp, fluxTwist_chain Γ hχ hΓ]

omit [Fintype S] in
/-- The factor of a vertex in the exchange relation is the exchange factor of the labels that the
two links bring there. -/
theorem charPair_localChar (i j : L) (I J : ι) (z : S) :
    charPair (localChar Γ χ i I z) (localChar Γ χ j J z) R =
      circleChar (charForm hχ hR h1 (flux Γ (chain Γ i I) z) (flux Γ (chain Γ j J) z)) := by
  rw [localChar_eq_flux Γ hχ hΓ, localChar_eq_flux Γ hχ hΓ, circleChar_charForm]

omit [Fintype S] in
include hR h1 hχ in
/-- A vertex that is not an end of both links contributes `1` to the exchange relation. -/
theorem charPair_localChar_eq_one {i j : L} {I J : ι} {z : S}
    (h : (z ≠ Γ.target i ∧ z ≠ Γ.target (Γ.reverse i)) ∨
      z ≠ Γ.target j ∧ z ≠ Γ.target (Γ.reverse j)) :
    charPair (localChar Γ χ i I z) (localChar Γ χ j J z) R = 1 := by
  rw [charPair_localChar Γ hχ hΓ hR h1, flux_chain, flux_chain]
  rcases h with h | h
  · rw [Pi.sub_apply, Pi.single_eq_of_ne h.1, Pi.single_eq_of_ne h.2, sub_zero, map_zero,
      AddMonoidHom.zero_apply, AddChar.map_zero_eq_one]
  · rw [Pi.sub_apply _ _ z, Pi.sub_apply _ _ z, Pi.single_eq_of_ne h.1, Pi.single_eq_of_ne h.2,
      sub_zero, map_zero, AddChar.map_zero_eq_one]

/-- The exchange relation of two links that point to one vertex, which is their only common end, if
the first is counted before the second there. -/
theorem linkOp_exchange_of_before {i j : L} (h : Before Γ i j)
    (hss : Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j)) (I J : ι) :
    linkOp Γ hχ hR h1 i I * linkOp Γ hχ hR h1 j J =
      (∏ z, charPair (localChar Γ χ i I z) (localChar Γ χ j J z) R) •
        (linkOp Γ hχ hR h1 j J * linkOp Γ hχ hR h1 i I) := by
  have hst : Γ.target (Γ.reverse i) ≠ Γ.target j := h.1 ▸ hΓ i
  have hts : Γ.target i ≠ Γ.target (Γ.reverse j) := h.1 ▸ (hΓ j).symm
  have he : edgeOf Γ i ≠ edgeOf Γ j := by
    rw [Ne, edgeOf_eq_iff]
    rintro (rfl | rfl)
    · exact hss rfl
    · exact hΓ j h.1
  rw [linkOp_exchange Γ hχ hR h1 he, linkForm_of_before Γ _ h hss hst hts,
    Finset.prod_eq_single (Γ.target i), charPair_localChar Γ hχ hΓ hR h1, flux_chain, flux_chain,
    Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (hΓ i).symm, h.1,
    Pi.single_eq_same, Pi.single_eq_of_ne (hΓ j).symm, sub_zero, sub_zero]
  · intro z _ hz
    refine charPair_localChar_eq_one Γ hχ hΓ hR h1 ?_
    by_cases hz' : z = Γ.target (Γ.reverse i)
    · exact Or.inr ⟨h.1 ▸ hz, hz' ▸ hss⟩
    · exact Or.inl ⟨hz, hz'⟩
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- The exchange relation of two links without a common end. -/
theorem linkOp_exchange_of_apart {i j : L} (htt : Γ.target i ≠ Γ.target j)
    (hts : Γ.target i ≠ Γ.target (Γ.reverse j)) (hst : Γ.target (Γ.reverse i) ≠ Γ.target j)
    (hss : Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j)) (I J : ι) :
    linkOp Γ hχ hR h1 i I * linkOp Γ hχ hR h1 j J =
      (∏ z, charPair (localChar Γ χ i I z) (localChar Γ χ j J z) R) •
        (linkOp Γ hχ hR h1 j J * linkOp Γ hχ hR h1 i I) := by
  have he : edgeOf Γ i ≠ edgeOf Γ j := by
    rw [Ne, edgeOf_eq_iff]
    rintro (rfl | rfl)
    · exact hss rfl
    · exact hst (by rw [Γ.reverse_reverse])
  rw [linkOp_exchange Γ hχ hR h1 he, linkForm_of_apart Γ _ htt hts hst hss,
    AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, AddChar.map_zero_eq_one,
    Finset.prod_eq_one fun z _ => charPair_localChar_eq_one Γ hχ hΓ hR h1 ?_]
  by_cases h : z = Γ.target i ∨ z = Γ.target (Γ.reverse i)
  · rcases h with rfl | rfl
    · exact Or.inr ⟨htt, hts⟩
    · exact Or.inr ⟨hst, hss⟩
  · exact Or.inl (not_or.1 h)

end Relations

end ComplementaryLemmas.LatticeGauge
