import Canon.Lemmas.ComplementaryLemmas.Syntomic.BaseChange
import Canon.Lemmas.ComplementaryLemmas.Syntomic.RelativePresentation

/-!
# Composition of syntomic algebras

Syntomic algebras over syntomic algebras are syntomic. The point is the dimension of the fibres: it
adds up near each closed point.

See more: Stacks Project, Tag 00SN.
-/

noncomputable section

open TensorProduct

namespace ComplementaryLemmas.Syntomic

/-- The height of a prime in its fibre is at most the dimension of the fibre. -/
theorem height_map_quotientMk_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R)
    [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p] :
    ((P.map (Ideal.Quotient.mk (p.map (algebraMap R S)))).height : WithBot ℕ∞) ≤
      ringKrullDim (p.Fiber S) := by
  let I := p.map (algebraMap R S)
  have hI : I ≤ P := Ideal.map_le_iff_le_comap.2 (P.over_def p).le
  have hP : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  let x : PrimeSpectrum (S ⧸ I) := ⟨P.map (Ideal.Quotient.mk I), hP⟩
  let y : PrimeSpectrum R := ⟨p, ‹_›⟩
  have hf (z : Set.Iic x) : PrimeSpectrum.comap (algebraMap R S)
      (PrimeSpectrum.comap (Ideal.Quotient.mk I) z.1) = y := by
    refine PrimeSpectrum.ext (le_antisymm (fun r hr ↦ ?_) fun r hr ↦ ?_)
    · refine (P.over_def p).ge ((Ideal.mem_quotient_iff_mem hI).1 (z.2 ?_))
      exact hr
    · change Ideal.Quotient.mk I (algebraMap R S r) ∈ z.1.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hr)]
      exact z.1.asIdeal.zero_mem
  rw [show (P.map (Ideal.Quotient.mk I)).height = Order.height x from x.height_eq_orderHeight,
    Order.height_eq_krullDim_Iic]
  refine (Order.krullDim_le_of_strictMono (fun z ↦ ⟨_, hf z⟩) fun a b hab ↦ ?_).trans_eq
    (Order.krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber R S y))
  exact RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective hab

/-- Near a maximal ideal, an algebra of finite type over a field has at most the dimension of its
local ring. -/
theorem exists_ringKrullDim_away_le (k : Type*) {A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] :
    ∃ f ∉ m, ∀ g, ringKrullDim (Localization.Away (f * g)) ≤ m.height := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hfin := minimalPrimes.finite_of_isNoetherianRing A
  obtain ⟨f, hfm, hf⟩ : ∃ f ∉ m, ∀ P ∈ minimalPrimes A, ¬ P ≤ m → f ∈ P := by
    classical
    by_contra! hc
    let t := hfin.toFinset.filter fun P ↦ ¬ P ≤ m
    obtain ⟨P, hP, hPm⟩ := (‹m.IsMaximal›.isPrime.inf_le' (s := t) (f := id)).1 fun f hf ↦ by
      by_contra hfm
      obtain ⟨P, hP, hPm, hfP⟩ := hc f hfm
      exact hfP ((Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hP, hPm⟩) :
        t.inf id ≤ P) hf)
    exact (Finset.mem_filter.1 hP).2 hPm
  refine ⟨f, hfm, fun g ↦ ?_⟩
  rw [ringKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Q ↦ ?_
  let c := PrimeSpectrum.comap (algebraMap A (Localization.Away (f * g)))
  have hc : StrictMono c := Monotone.strictMono_of_injective (fun _ _ h ↦ Ideal.comap_mono h)
    (PrimeSpectrum.localization_comap_injective _ (Submonoid.powers (f * g)))
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (J := (c Q).asIdeal) bot_le
  have hfP : f ∉ P := fun h ↦ Q.2.ne_top (Ideal.eq_top_of_isUnit_mem _
    ((c Q).asIdeal.mul_mem_right g (hPQ h)) (IsLocalization.Away.algebraMap_isUnit (f * g)))
  have hPm : P ≤ m := not_not.1 fun h ↦ hfP (hf P hP h)
  have := hP.isPrime
  rw [Order.coheight_eq_krullDim_Ici]
  refine (Order.krullDim_le_of_strictMono (β := PrimeSpectrum.zeroLocus (R := A) P)
    (fun z ↦ ⟨c z.1, hPQ.trans (Ideal.comap_mono z.2)⟩) fun a b hab ↦ ?_).trans ?_
  · exact hc hab
  · have : (m.map (Ideal.Quotient.mk P)).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker])
    let x : PrimeSpectrum (A ⧸ P) := ⟨m.map (Ideal.Quotient.mk P), inferInstance⟩
    let y : PrimeSpectrum A := ⟨m, inferInstance⟩
    have hxy : PrimeSpectrum.comap (Ideal.Quotient.mk P) x = y := PrimeSpectrum.ext (by
      change (m.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = m
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.2 hPm])
    rw [← ringKrullDim_quotient,
      ← Algebra.FiniteType.height_eq_ringKrullDim_of_isMaximal k x.asIdeal,
      x.height_eq_orderHeight, show m.height = Order.height y from y.height_eq_orderHeight, ← hxy]
    exact WithBot.coe_le_coe.2 (Order.height_le_height_apply_of_strictMono _
      (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective) x)

/-- An algebra is a local complete intersection if it is a complete intersection near each maximal
ideal. -/
theorem isLocalCompleteIntersection_of_isMaximal {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (H : ∀ m : Ideal A, m.IsMaximal → ∃ g ∉ m, ∃ n c : ℕ, c ≤ n ∧
      Nonempty (Algebra.Presentation k (Localization.Away g) (Fin n) (Fin c)) ∧
      ringKrullDim (Localization.Away g) = (n - c : ℕ)) :
    Algebra.IsLocalCompleteIntersection k A := by
  refine ⟨{g | ∃ n c : ℕ, c ≤ n ∧
    Nonempty (Algebra.Presentation k (Localization.Away g) (Fin n) (Fin c)) ∧
      ringKrullDim (Localization.Away g) = (n - c : ℕ)}, ?_, ?_⟩
  · by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨g, hg, h⟩ := H m hm
    exact hg (hle (Ideal.subset_span h))
  · rintro g ⟨n, c, hc, ⟨P⟩, hd⟩
    exact ⟨n, c, P.relation, ⟨(Ideal.quotientEquivAlgOfEq k P.span_range_relation_eq_ker).trans
      (P.quotientEquiv.restrictScalars k)⟩, hc, hd⟩

/-- Near each prime, a local complete intersection is a complete intersection. -/
theorem exists_presentation_of_isLocalCompleteIntersection {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] (h : Algebra.IsLocalCompleteIntersection k A) (p : Ideal A) [p.IsPrime] :
    ∃ g ∉ p, ∃ n c : ℕ, c ≤ n ∧
      Nonempty (Algebra.Presentation k (Localization.Away g) (Fin n) (Fin c)) ∧
      ringKrullDim (Localization.Away g) = (n - c : ℕ) := by
  obtain ⟨s, hs, H⟩ := h
  obtain ⟨g, hg, hgp⟩ : ∃ g ∈ s, g ∉ p := by
    by_contra! hc
    exact ‹p.IsPrime›.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 hc))
  obtain ⟨n, c, r, ⟨e⟩, hc, hd⟩ := H g hg
  exact ⟨g, hgp, n, c, hc, ⟨(Algebra.Presentation.naive (v := r)).ofAlgEquiv e⟩, hd⟩

/-- A syntomic algebra over a local complete intersection is a local complete intersection. -/
theorem isLocalCompleteIntersection_trans {k B C : Type*} [Field k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] [Algebra B C] [IsScalarTower k B C] [Algebra.FiniteType k B]
    (hB : Algebra.IsLocalCompleteIntersection k B) (hC : Algebra.IsSyntomic B C) :
    Algebra.IsLocalCompleteIntersection k C := by
  have := hC.finitePresentation
  have : Algebra.FiniteType k C := .trans ‹Algebra.FiniteType k B› inferInstance
  refine isLocalCompleteIntersection_of_isMaximal fun m hm ↦ ?_
  let n := m.under B
  obtain ⟨s, hs, n₂, c₂, hc₂, ⟨Q⟩, hd₂⟩ := exists_presentation hC n m
  obtain ⟨b, hb, n₁, c₁, hc₁, ⟨P⟩, hd₁⟩ := exists_presentation_of_isLocalCompleteIntersection hB n
  let C' := Localization.Away s
  let m' : Ideal C' := m.map (algebraMap C C')
  have : IsJacobsonRing C := isJacobsonRing_of_finiteType (A := k)
  have hm' : m'.IsMaximal := IsLocalization.isMaximal_of_isMaximal_disjoint s m hm hs
  have hdisj : Disjoint (Submonoid.powers s : Set C) m :=
    (Ideal.disjoint_powers_iff_notMem _ (Ideal.IsPrime.isRadical inferInstance)).2 hs
  have : m'.LiesOver m :=
    IsLocalization.liesOver_map_of_isPrime_disjoint (Submonoid.powers s) C' hdisj
  have : m'.LiesOver n := .trans m' m n
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : IsNoetherianRing C' := Algebra.FiniteType.isNoetherianRing k C'
  have hheight : (m'.height : WithBot ℕ∞) ≤ ((n₁ - c₁) + (n₂ - c₂) : ℕ) := by
    have hdisj' : Disjoint (Submonoid.powers b : Set B) n :=
      (Ideal.disjoint_powers_iff_notMem _ (Ideal.IsPrime.isRadical inferInstance)).2 hb
    have : (n.map (algebraMap B (Localization.Away b))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers b) _ n inferInstance hdisj'
    refine (WithBot.coe_le_coe.2 (Ideal.height_le_height_add_of_liesOver n m')).trans ?_
    rw [WithBot.coe_add, Nat.cast_add, ← hd₁, ← hd₂,
      ← IsLocalization.height_map_of_disjoint (S := Localization.Away b) (Submonoid.powers b) n
        hdisj']
    exact add_le_add Ideal.height_le_ringKrullDim_of_isPrime (height_map_quotientMk_le n m')
  obtain ⟨f, hf, H⟩ := exists_ringKrullDim_away_le k m'
  let := Algebra.TensorProduct.rightAlgebra (R := B) (A := Localization.Away b) (B := C')
  let E := Localization.Away b ⊗[B] C'
  have : IsLocalization.Away (algebraMap B C' b) E := by
    have := (Algebra.isLocalization_iff_isPushout (R := B) (T := C') (A := Localization.Away b)
      (B := E) (Submonoid.powers b)).2 inferInstance
    rwa [Algebra.algebraMapSubmonoid_powers] at this
  let D := Localization.Away (algebraMap C' E f)
  have : IsLocalization.Away (algebraMap B C' b * f) D := IsLocalization.Away.mul' E D _ _
  let R := ((Algebra.Presentation.localizationAway D (algebraMap C' E f)).comp
    ((Q.baseChange (Localization.Away b)).comp P)).reindex
      (ι' := Fin (n₁ + n₂ + 1)) (σ' := Fin (c₁ + c₂ + 1))
      (Fintype.equivOfCardEq (by simp; omega)) (Fintype.equivOfCardEq (by simp; omega))
  have hbf : algebraMap B C' b * f ∉ m' := fun h ↦ by
    refine hf ((hm'.isPrime.mem_or_mem h).resolve_left fun h ↦ hb ?_)
    exact (m'.over_def n).ge h
  have : Nontrivial D := by
    refine not_subsingleton_iff_nontrivial.1 fun h ↦ hbf ?_
    obtain ⟨N, hN⟩ := (IsLocalization.subsingleton_iff (S := D)
      (M := Submonoid.powers (algebraMap B C' b * f))).1 h
    exact hm'.isPrime.mem_of_pow_mem N ((congrArg (· ∈ m') hN).mpr m'.zero_mem)
  let L := Localization.Away (algebraMap B C' b * f)
  have : IsScalarTower k C' E := .to₁₃₄ k B C' E
  have : IsScalarTower k C' D := .to₁₂₄ k C' E D
  let e : D ≃ₐ[C'] L := IsLocalization.algEquiv (Submonoid.powers (algebraMap B C' b * f)) D L
  have hd : ringKrullDim D = (n₁ + n₂ + 1 - (c₁ + c₂ + 1) : ℕ) := by
    refine eq_of_le_of_le_add (c := c₁ + c₂ + 1) ?_ ?_
    · rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
      have := (H (algebraMap B C' b)).trans hheight
      rw [mul_comm] at this
      refine this.trans_eq (congrArg _ ?_)
      omega
    · rw [Nat.sub_add_cancel (by omega)]
      exact natCast_le_ringKrullDim_add R
  let a := (IsLocalization.Away.sec s (algebraMap B C' b * f)).1
  have ha : Associated (algebraMap C C' a) (algebraMap B C' b * f) :=
    IsLocalization.Away.associated_sec_fst s _
  have : IsLocalization.Away (s * a) L := IsLocalization.Away.mul_of_associated s a _ ha
  let e' : L ≃ₐ[C] Localization.Away (s * a) :=
    IsLocalization.algEquiv (Submonoid.powers (s * a)) L _
  refine ⟨s * a, fun h ↦ hbf ((Ideal.mem_iff_of_associated ha).1 (Ideal.mem_map_of_mem _
    ((hm.isPrime.mem_or_mem h).resolve_left hs))), _, _, by omega,
    ⟨R.ofAlgEquiv ((e.restrictScalars k).trans (e'.restrictScalars k))⟩, ?_⟩
  rw [← hd, ringKrullDim_eq_of_ringEquiv e.toRingEquiv, ringKrullDim_eq_of_ringEquiv e'.toRingEquiv]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- **Syntomic algebras are stable under composition.** -/
theorem isSyntomic_trans {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra A C] [Algebra B C] [IsScalarTower A B C] (hB : Algebra.IsSyntomic A B)
    (hC : Algebra.IsSyntomic B C) : Algebra.IsSyntomic A C where
  flat := have := hB.flat; have := hC.flat; Module.Flat.trans A B C
  finitePresentation := have := hB.finitePresentation; have := hC.finitePresentation; .trans A B C
  isLocalCompleteIntersection_fiber p _ := by
    have := hB.finitePresentation
    exact isLocalCompleteIntersection_congr
      (Algebra.IsPushout.cancelBaseChangeAlg A p.ResidueField B (p.Fiber B) C)
      (isLocalCompleteIntersection_trans (hB.isLocalCompleteIntersection_fiber p)
        (isSyntomic_baseChange hC (p.Fiber B)))

end ComplementaryLemmas.Syntomic
