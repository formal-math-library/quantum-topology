import Canon.AlgebraicGeometry.Sites.Syntomic
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localisations of local complete intersections

A non-zero quotient of `k[x₁,…,xₙ]` by `c` equations has dimension at least `n - c`. So a non-empty
basic open of a global complete intersection is one again, and local complete intersections and
syntomic algebras are stable under localisation at an element.

See more: Stacks Project, Tags 00SA and 00SM.
-/

noncomputable section

open TensorProduct

namespace ComplementaryLemmas.Syntomic

section Field

variable {k : Type*} [Field k]

/-- A non-zero quotient of `k[x₁,…,xₙ]` by `c` equations has dimension at least `n - c`. -/
theorem natCast_le_ringKrullDim_add {A : Type*} [CommRing A] [Nontrivial A] [Algebra k A] {n c : ℕ}
    (P : Algebra.Presentation k A (Fin n) (Fin c)) :
    (n : WithBot ℕ∞) ≤ ringKrullDim A + c := by
  have hker : P.ker ≠ ⊤ := RingHom.ker_ne_top _
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hker
  have hR : ringKrullDim P.Ring = n := by
    change ringKrullDim (MvPolynomial (Fin n) k) = n
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  have h := Ideal.height_le_ringKrullDim_quotient_add_encard (p := m) (Set.range P.relation)
    (by rw [← SetLike.coe_subset_coe, ← P.span_range_relation_eq_ker] at hle
        exact Ideal.subset_span.trans hle)
  rw [Algebra.FiniteType.height_eq_ringKrullDim_of_isMaximal k m, hR,
    P.span_range_relation_eq_ker, ringKrullDim_eq_of_ringEquiv P.quotientEquiv.toRingEquiv] at h
  have hc : (Set.range P.relation).encard ≤ c := by
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by simp [Set.encard_univ])
  refine h.trans (add_le_add_right (?_ : ((Set.range P.relation).encard : WithBot ℕ∞) ≤ c) _)
  exact_mod_cast hc

/-- A dimension is determined by an upper bound and an equal lower bound, up to a natural number. -/
theorem eq_of_le_of_le_add {x : WithBot ℕ∞} {d c : ℕ} (h₁ : x ≤ d)
    (h₂ : ((d + c : ℕ) : WithBot ℕ∞) ≤ x + c) : x = d := by
  induction x with
  | bot =>
    rw [WithBot.bot_add] at h₂
    exact absurd (le_bot_iff.1 h₂) WithBot.coe_ne_bot
  | coe e =>
    have h₁' : e ≤ d := by exact_mod_cast h₁
    have h₂' : ((d + c : ℕ) : ℕ∞) ≤ e + c := by exact_mod_cast h₂
    lift e to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top d) h₁'
    norm_cast at h₁' h₂' ⊢
    omega

/-- A non-zero localisation of `A` at one element has the dimension of `A` if `A` is a quotient of
`k[x₁,…,xₙ]` by `c` equations and has dimension `n - c`. -/
theorem ringKrullDim_eq_of_away {A : Type*} [CommRing A] [Algebra k A] {n c : ℕ}
    (P : Algebra.Presentation k A (Fin n) (Fin c)) (hc : c ≤ n)
    (hd : ringKrullDim A = (n - c : ℕ)) (g : A) {B : Type*} [CommRing B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [IsLocalization.Away g B] [Nontrivial B] :
    Nonempty (Algebra.Presentation k B (Fin (n + 1)) (Fin (c + 1))) ∧
      ringKrullDim B = (n + 1 - (c + 1) : ℕ) := by
  let Q := ((Algebra.Presentation.localizationAway B g).comp P).reindex
    (finSuccEquiv n |>.trans (Equiv.optionEquivSumPUnit _) |>.trans (Equiv.sumComm _ _))
    (finSuccEquiv c |>.trans (Equiv.optionEquivSumPUnit _) |>.trans (Equiv.sumComm _ _))
  rw [Nat.add_sub_add_right]
  refine ⟨⟨Q⟩, eq_of_le_of_le_add (c := c + 1) ?_ ?_⟩
  · rw [← hd]
    exact Order.krullDim_le_of_strictMono _ (Monotone.strictMono_of_injective
      (fun _ _ h ↦ Ideal.comap_mono h)
      (PrimeSpectrum.localization_comap_injective B (Submonoid.powers g)))
  · rw [← add_assoc, Nat.sub_add_cancel hc]
    exact natCast_le_ringKrullDim_add Q

/-- Local complete intersections are stable under localisation at an element. -/
theorem isLocalCompleteIntersection_away {S : Type*} [CommRing S] [Algebra k S]
    (h : Algebra.IsLocalCompleteIntersection k S) (g : S) {T : Type*} [CommRing T] [Algebra k T]
    [Algebra S T] [IsScalarTower k S T] [IsLocalization.Away g T] :
    Algebra.IsLocalCompleteIntersection k T := by
  obtain ⟨s, hs, H⟩ := h
  refine ⟨{x ∈ algebraMap S T '' s | ¬ IsNilpotent x}, ?_, ?_⟩
  · by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    refine hm.ne_top (top_le_iff.1 ?_)
    rw [← Ideal.map_top (algebraMap S T), ← hs, Ideal.map_span, Ideal.span_le]
    intro x hx
    by_cases hn : IsNilpotent x
    · obtain ⟨N, hN⟩ := hn
      exact hm.isPrime.mem_of_pow_mem N (hN ▸ m.zero_mem)
    · exact hle (Ideal.subset_span ⟨hx, hn⟩)
  · rintro _ ⟨⟨a, ha, rfl⟩, hn⟩
    obtain ⟨n, c, r, ⟨e⟩, hc, hd⟩ := H a ha
    let A := Localization.Away a
    let B := Localization.Away (algebraMap S A g)
    have hB : IsLocalization.Away (a * g) B := IsLocalization.Away.mul' A B a g
    let B' := Localization.Away (algebraMap S T a)
    have hB' : IsLocalization.Away (a * g) B' := IsLocalization.Away.mul T B' g a
    have : Nontrivial B' := by
      refine not_subsingleton_iff_nontrivial.1 fun h ↦ hn ?_
      exact (IsLocalization.subsingleton_iff (S := B')
        (M := Submonoid.powers (algebraMap S T a))).1 h
    let eB : B ≃ₐ[S] B' := IsLocalization.algEquiv (Submonoid.powers (a * g)) B B'
    have : Nontrivial B := eB.toEquiv.nontrivial
    let P : Algebra.Presentation k A (Fin n) (Fin c) :=
      (Algebra.Presentation.naive (v := r)).ofAlgEquiv e
    obtain ⟨⟨Q⟩, hQ⟩ := ringKrullDim_eq_of_away P hc hd (algebraMap S A g) (B := B)
    refine ⟨n + 1, c + 1, Q.relation,
      ⟨((Ideal.quotientEquivAlgOfEq k Q.span_range_relation_eq_ker).trans
        (Q.quotientEquiv.restrictScalars k)).trans (eB.restrictScalars k)⟩, by omega, ?_⟩
    rw [← hQ, ringKrullDim_eq_of_ringEquiv eB.toRingEquiv]

/-- Local complete intersections are stable under isomorphism. -/
theorem isLocalCompleteIntersection_congr {S T : Type*} [CommRing S] [Algebra k S] [CommRing T]
    [Algebra k T] (e : S ≃ₐ[k] T) (h : Algebra.IsLocalCompleteIntersection k S) :
    Algebra.IsLocalCompleteIntersection k T := by
  let := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  have : IsLocalization.Away (1 : S) T :=
    IsLocalization.away_of_isUnit_of_bijective T isUnit_one e.bijective
  exact isLocalCompleteIntersection_away h 1

end Field

/-- Syntomic algebras are stable under localisation at an element. -/
theorem isSyntomic_away {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] (h : Algebra.IsSyntomic R S) (g : S)
    [IsLocalization.Away g T] : Algebra.IsSyntomic R T where
  flat := by
    have := h.flat
    have : Module.Flat S T := IsLocalization.flat T (Submonoid.powers g)
    exact Module.Flat.trans R S T
  finitePresentation := by
    have := h.finitePresentation
    have : Algebra.FinitePresentation S T := IsLocalization.Away.finitePresentation g
    exact Algebra.FinitePresentation.trans R S T
  isLocalCompleteIntersection_fiber p _ := by
    refine isLocalCompleteIntersection_congr
      (IsLocalization.Away.tensorProductEquivTMulRight R p.ResidueField g T).symm ?_
    exact isLocalCompleteIntersection_away (h.isLocalCompleteIntersection_fiber p)
      ((1 : p.ResidueField) ⊗ₜ[R] g)

/-- A ring is syntomic over itself. -/
theorem isSyntomic_self (R : Type*) [CommRing R] : Algebra.IsSyntomic R R where
  flat := inferInstance
  finitePresentation := inferInstance
  isLocalCompleteIntersection_fiber p _ := by
    let k := p.ResidueField
    refine isLocalCompleteIntersection_congr (S := k) (Algebra.TensorProduct.rid R k k).symm
      ⟨{1}, by simp, fun g hg ↦ ?_⟩
    obtain rfl : g = 1 := hg
    let e : k ≃ₐ[k] Localization.Away (1 : k) :=
      IsLocalization.atOne k (Localization.Away (1 : k))
    have h : Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin 0) k)) = ⊥ := by simp
    refine ⟨0, 0, Fin.elim0, ⟨((Ideal.quotientEquivAlgOfEq k h).trans
      (AlgEquiv.quotientBot k _)).trans ((MvPolynomial.isEmptyAlgEquiv k (Fin 0)).trans e)⟩,
      le_rfl, ?_⟩
    rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, ringKrullDim_eq_zero_of_field]
    rfl

/-- An algebra with bijective structure map is syntomic. -/
theorem isSyntomic_of_bijective {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Bijective (algebraMap R S)) : Algebra.IsSyntomic R S :=
  have : IsLocalization.Away (1 : R) S := IsLocalization.away_of_isUnit_of_bijective S isUnit_one h
  isSyntomic_away (isSyntomic_self R) 1

end ComplementaryLemmas.Syntomic
