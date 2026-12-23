import Canon.Lemmas.ComplementaryLemmas.Syntomic.CompleteIntersection
import Canon.Lemmas.RingTheory.AffineDimension.BaseChange

/-!
# Base change of syntomic algebras

Local complete intersections stay so under extension of the base field, so syntomic algebras are
stable under base change.

See more: Stacks Project, Tags 00SI and 00SM.
-/

noncomputable section

open TensorProduct

namespace ComplementaryLemmas.Syntomic

/-- Local complete intersections are stable under extension of the base field. -/
theorem isLocalCompleteIntersection_baseChange {k S : Type*} [Field k] [CommRing S] [Algebra k S]
    (K : Type*) [Field K] [Algebra k K] (h : Algebra.IsLocalCompleteIntersection k S) :
    Algebra.IsLocalCompleteIntersection K (K ⊗[k] S) := by
  obtain ⟨s, hs, H⟩ := h
  let i : S →ₐ[k] K ⊗[k] S := Algebra.TensorProduct.includeRight
  refine ⟨i '' s, ?_, ?_⟩
  · rw [← RingHom.coe_coe, ← Ideal.map_span, hs, Ideal.map_top]
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨n, c, r, ⟨e⟩, hc, hd⟩ := H g hg
    let e' : K ⊗[k] Localization.Away g ≃ₐ[K] Localization.Away (i g) :=
      IsLocalization.Away.tensorProductEquivTMulRight k K g (Localization.Away g)
    let P : Algebra.Presentation k (Localization.Away g) (Fin n) (Fin c) :=
      (Algebra.Presentation.naive (v := r)).ofAlgEquiv e
    let Q := P.baseChange K
    have : Nontrivial (Localization.Away g) := not_subsingleton_iff_nontrivial.1 fun _ ↦ by
      rw [ringKrullDim_eq_bot_of_subsingleton] at hd
      exact WithBot.bot_ne_coe hd
    have : Algebra.FinitePresentation k (Localization.Away g) := P.finitePresentation_of_isFinite
    refine ⟨n, c, Q.relation,
      ⟨((Ideal.quotientEquivAlgOfEq K Q.span_range_relation_eq_ker).trans
        (Q.quotientEquiv.restrictScalars K)).trans e'⟩, hc, ?_⟩
    exact (ringKrullDim_eq_of_ringEquiv e'.toRingEquiv).symm.trans
      ((Algebra.FiniteType.ringKrullDim_baseChange k K _).trans hd)

/-- The fibre of a syntomic algebra over a field-valued point is a local complete intersection. -/
theorem isLocalCompleteIntersection_tensorProduct {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (h : Algebra.IsSyntomic R S) (K : Type*) [Field K] [Algebra R K] :
    Algebra.IsLocalCompleteIntersection K (K ⊗[R] S) := by
  let p : Ideal R := RingHom.ker (algebraMap R K)
  have : p.IsPrime := RingHom.ker_isPrime _
  have hp : p.primeCompl ≤ (IsUnit.submonoid K).comap (algebraMap R K) :=
    fun x hx ↦ IsUnit.mk0 _ fun h ↦ hx h
  algebraize [Ideal.ResidueField.lift p (algebraMap R K) le_rfl hp]
  have : IsScalarTower R p.ResidueField K := IsScalarTower.of_algebraMap_eq fun r ↦
    (Ideal.ResidueField.lift_algebraMap p (algebraMap R K) le_rfl hp r).symm
  exact isLocalCompleteIntersection_congr
    (Algebra.TensorProduct.cancelBaseChange R p.ResidueField K K S)
    (isLocalCompleteIntersection_baseChange K (h.isLocalCompleteIntersection_fiber p))

/-- Syntomic algebras are stable under base change. -/
theorem isSyntomic_baseChange {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (h : Algebra.IsSyntomic R S) (T : Type*) [CommRing T] [Algebra R T] :
    Algebra.IsSyntomic T (T ⊗[R] S) where
  flat := have := h.flat; inferInstance
  finitePresentation := have := h.finitePresentation; inferInstance
  isLocalCompleteIntersection_fiber p _ := isLocalCompleteIntersection_congr
    (Algebra.TensorProduct.cancelBaseChange R T p.ResidueField p.ResidueField S).symm
    (isLocalCompleteIntersection_tensorProduct h p.ResidueField)

end ComplementaryLemmas.Syntomic
