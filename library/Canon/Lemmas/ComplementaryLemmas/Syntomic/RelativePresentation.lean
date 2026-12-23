import Canon.Lemmas.ComplementaryLemmas.Syntomic.CompleteIntersection
import Canon.Lemmas.ComplementaryLemmas.Syntomic.LiftRelations

/-!
# Syntomic algebras are relative complete intersections

Near each prime `q`, a syntomic algebra `S` over `R` has a presentation with `n` generators and `c`
relations whose fibre through `q` has dimension `n - c`.

See more: Stacks Project, Tag 00SY.
-/

noncomputable section

open TensorProduct MvPolynomial

namespace ComplementaryLemmas.Syntomic

/-- If an element `c` kills the kernel of a surjection `A → S`, then `A` and `S` have the same
localisation at `c`. -/
theorem isLocalization_away_of_surjective {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra S T] [Algebra A T] [IsScalarTower A S T]
    (hf : Function.Surjective (algebraMap A S)) (c : A)
    (hc : ∀ x, algebraMap A S x = 0 → c * x = 0)
    [IsLocalization.Away (algebraMap A S c) T] : IsLocalization.Away c T := by
  refine (isLocalization_iff _ _).2 ⟨?_, fun z ↦ ?_, fun {x y} h ↦ ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow, IsScalarTower.algebraMap_apply A S T]
    exact (IsLocalization.Away.algebraMap_isUnit (algebraMap A S c)).pow n
  · obtain ⟨n, s, hs⟩ := IsLocalization.Away.surj (algebraMap A S c) z
    obtain ⟨a, rfl⟩ := hf s
    refine ⟨(a, ⟨c ^ n, n, rfl⟩), ?_⟩
    rw [map_pow, IsScalarTower.algebraMap_apply A S T, IsScalarTower.algebraMap_apply A S T a, hs]
  · rw [IsScalarTower.algebraMap_apply A S T, IsScalarTower.algebraMap_apply A S T y] at h
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (algebraMap A S c) h
    refine ⟨⟨c ^ (n + 1), n + 1, rfl⟩, sub_eq_zero.1 ?_⟩
    have := hc (c ^ n * (x - y)) (by rw [map_mul, map_pow, map_sub, mul_sub, hn, sub_self])
    rw [← this]
    ring

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- A presentation of a fibre with `n` generators and `c` relations gives, after adding as many
generators as relations, one of a localisation of the algebra. -/
theorem exists_presentation_of_fiber [Module.Flat R S] [Algebra.FinitePresentation R S]
    (p : Ideal R) [p.IsPrime] {n c : ℕ}
    (P : Algebra.Presentation p.ResidueField (p.Fiber S) (Fin n) (Fin c))
    (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    ∃ s ∉ q, ∃ m, Nonempty
      (Algebra.Presentation R (Localization.Away s) (Fin (n + m)) (Fin (c + m))) := by
  obtain ⟨N, M, ⟨Q⟩⟩ := Algebra.Presentation.exists_presentation_fin R S
  let κ := p.ResidueField
  choose r hr s hs using fun i ↦ exists_smul_eq_one_tmul p (P.val i)
  have hr0 (i) : algebraMap R κ (r i) ≠ 0 :=
    fun h ↦ hr i (Ideal.algebraMap_residueField_eq_zero.1 h)
  let A := MvPolynomial (Fin n ⊕ Fin N) R
  let φ : A →ₐ[R] S := aeval (Sum.elim s Q.val)
  have hφX (i) : φ (X i) = Sum.elim s Q.val i := aeval_X _ i
  have hφ : Function.Surjective φ := fun x ↦ by
    obtain ⟨f, rfl⟩ := Q.aeval_val_surjective x
    refine ⟨rename Sum.inr f, ?_⟩
    rw [aeval_rename]
    rfl
  let Φ := Algebra.TensorProduct.map (AlgHom.id κ κ) φ
  have hΦ (a : A) : Φ (1 ⊗ₜ a) = 1 ⊗ₜ φ a := rfl
  choose G hG using fun j ↦ P.aeval_val_surjective ((1 : κ) ⊗ₜ[R] Q.val j)
  let α : MvPolynomial (Fin n) κ →ₐ[κ] κ ⊗[R] A :=
    aeval fun i ↦ (algebraMap R κ (r i))⁻¹ • (1 : κ) ⊗ₜ[R] (X (Sum.inl i) : A)
  have hαX (i) : α (X i) = (algebraMap R κ (r i))⁻¹ • (1 : κ) ⊗ₜ[R] (X (Sum.inl i) : A) :=
    aeval_X _ i
  have hα : Φ.comp α = aeval P.val := by
    refine algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, hαX, map_smul, hΦ, hφX, Sum.elim_inl, ← hs, aeval_X,
      ← algebraMap_smul κ (r i), smul_smul, inv_mul_cancel₀ (hr0 i), one_smul]
  let β : κ ⊗[R] A →ₐ[κ] MvPolynomial (Fin n) κ := Algebra.TensorProduct.lift (Algebra.ofId κ _)
    (aeval (Sum.elim (fun i ↦ r i • X i) G)) fun _ _ ↦ .all _ _
  have hβ (i) : β (1 ⊗ₜ (X i : A)) = Sum.elim (fun i ↦ r i • X i) G i := by
    change Algebra.ofId κ _ 1 * aeval (Sum.elim (fun i ↦ r i • X i) G) (X i) = _
    rw [map_one, one_mul, aeval_X]
  let rel : Fin c ⊕ Fin N → κ ⊗[R] A :=
    Sum.elim (fun t ↦ α (P.relation t)) fun j ↦ (1 : κ) ⊗ₜ[R] (X (Sum.inr j) : A) - α (G j)
  let J : Ideal (κ ⊗[R] A) := Ideal.span (Set.range rel)
  have hJ : J ≤ RingHom.ker Φ := by
    refine Ideal.span_le.2 (Set.range_subset_iff.2 ?_)
    rintro (t | j)
    · change Φ.comp α (P.relation t) = 0
      rw [hα, P.aeval_val_relation]
    · change Φ (_ - α (G j)) = 0
      rw [map_sub, ← AlgHom.comp_apply, hα, hG, hΦ, hφX, Sum.elim_inr, sub_self]
  have hαβ : ((Ideal.Quotient.mkₐ κ J).comp α).comp β = Ideal.Quotient.mkₐ κ J := by
    refine Algebra.TensorProduct.ext (by ext) (algHom_ext ?_)
    rintro (i | j)
    · change Ideal.Quotient.mk J (α (β (1 ⊗ₜ X (Sum.inl i)))) = Ideal.Quotient.mk J _
      rw [hβ, Sum.elim_inl, ← algebraMap_smul κ (r i), map_smul, hαX, smul_smul,
        mul_inv_cancel₀ (hr0 i), one_smul]
      rfl
    · change Ideal.Quotient.mk J (α (β (1 ⊗ₜ X (Sum.inr j)))) =
        Ideal.Quotient.mk J (1 ⊗ₜ X (Sum.inr j))
      rw [hβ, Sum.elim_inr, eq_comm, Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨Sum.inr j, rfl⟩
  have hker : J = RingHom.ker Φ := by
    refine le_antisymm hJ fun z hz ↦ ?_
    have h1 : z - α (β z) ∈ J := Ideal.Quotient.eq.1 (DFunLike.congr_fun hαβ z).symm
    have h2 : β z ∈ Ideal.span (Set.range P.relation) := by
      rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val, ← hα, RingHom.mem_ker]
      have := hJ h1
      rw [RingHom.mem_ker, map_sub, hz, zero_sub, neg_eq_zero] at this
      exact this
    have h3 : α (β z) ∈ J := by
      refine (Ideal.span_le.2 (Set.range_subset_iff.2 fun t ↦ ?_) :
        Ideal.span (Set.range P.relation) ≤ J.comap α) h2
      exact Ideal.subset_span ⟨Sum.inl t, rfl⟩
    simpa using J.add_mem h1 h3
  obtain ⟨F, hF, h, hh, H⟩ := exists_lift_relations φ hφ
    (Algebra.FinitePresentation.ker_fG_of_surjective φ hφ) p q rel hker
  let C := A ⧸ Ideal.span (Set.range F)
  let f : C →ₐ[R] S := Ideal.Quotient.liftₐ _ φ fun a ha ↦
    (Ideal.span_le.2 (Set.range_subset_iff.2 hF) : Ideal.span (Set.range F) ≤ RingHom.ker φ) ha
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R C S := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have hloc : IsLocalization.Away (Ideal.Quotient.mk _ h : C) (Localization.Away (φ h)) := by
    have : IsLocalization.Away (algebraMap C S (Ideal.Quotient.mk _ h)) (Localization.Away (φ h)) :=
      inferInstanceAs (IsLocalization.Away (φ h) (Localization.Away (φ h)))
    refine isLocalization_away_of_surjective (S := S) (fun x ↦ ?_) _ fun x hx ↦ ?_
    · obtain ⟨a, rfl⟩ := hφ x
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact H a hx
  refine ⟨φ h, hh, N + 1, ⟨((Algebra.Presentation.localizationAway (Localization.Away (φ h))
    (Ideal.Quotient.mk _ h : C)).comp (Algebra.Presentation.naive (v := F))).reindex
      (Fintype.equivOfCardEq ?_) (Fintype.equivOfCardEq ?_)⟩⟩ <;> simp <;> omega

/-- Near a prime `q` over `p`, the fibre over `p` of a syntomic algebra has a presentation with `n`
generators and `c` relations, and dimension `n - c`. -/
theorem exists_presentation_fiber (h : Algebra.IsSyntomic R S) (p : Ideal R) [p.IsPrime]
    (q : Ideal S) [q.IsPrime] [q.LiesOver p] : ∃ s ∉ q, ∃ n c : ℕ, c ≤ n ∧
      Nonempty (Algebra.Presentation p.ResidueField (p.Fiber (Localization.Away s))
        (Fin n) (Fin c)) ∧
      ringKrullDim (p.Fiber (Localization.Away s)) = (n - c : ℕ) := by
  let κ := p.ResidueField
  obtain ⟨T, hT, H⟩ := h.isLocalCompleteIntersection_fiber p
  let ψ : κ ⊗[R] S →ₐ[R] q.ResidueField := Algebra.TensorProduct.productMap
    (Ideal.ResidueField.mapₐ p q (Algebra.ofId R S) (q.over_def p)) (IsScalarTower.toAlgHom R S _)
  obtain ⟨g, hg, hψ⟩ : ∃ g ∈ T, ψ g ≠ 0 := by
    by_contra! hc
    have : (⊤ : Ideal (κ ⊗[R] S)) ≤ RingHom.ker ψ := hT ▸ Ideal.span_le.2 hc
    exact one_ne_zero ((map_one ψ).symm.trans (this (Submodule.mem_top (x := 1))))
  obtain ⟨r, hr, s, hs⟩ := exists_smul_eq_one_tmul p g
  obtain ⟨n, c, rel, ⟨e⟩, hc, hd⟩ := H g hg
  have hs' : algebraMap S q.ResidueField s = algebraMap R _ r * ψ g := by
    rw [← Algebra.smul_def, ← map_smul, hs]
    simp [ψ]
  have hr0 : algebraMap R κ r ≠ 0 := fun h ↦ hr (Ideal.algebraMap_residueField_eq_zero.1 h)
  have hr1 : algebraMap R q.ResidueField r ≠ 0 := fun h ↦ hr (by
    rwa [IsScalarTower.algebraMap_apply R S, Ideal.algebraMap_residueField_eq_zero,
      ← Ideal.mem_comap,
      ← Ideal.under_def, ← q.over_def p] at h)
  have hgs : Associated g ((1 : κ) ⊗ₜ[R] s) := by
    refine ⟨(IsUnit.mk0 _ hr0).unit.map (algebraMap κ (κ ⊗[R] S)).toMonoidHom, ?_⟩
    rw [← hs, Algebra.smul_def, mul_comm]
    rfl
  have := IsLocalization.Away.of_associated (S := Localization.Away g) hgs
  let e' : Localization.Away g ≃ₐ[κ] κ ⊗[R] Localization.Away s :=
    ((IsLocalization.algEquiv (Submonoid.powers ((1 : κ) ⊗ₜ[R] s)) (Localization.Away g)
      (Localization.Away ((1 : κ) ⊗ₜ[R] s))).restrictScalars κ).trans
      (IsLocalization.Away.tensorProductEquivTMulRight R κ s (Localization.Away s)).symm
  refine ⟨s, fun h ↦ mul_ne_zero hr1 hψ
    (hs'.symm.trans (Ideal.algebraMap_residueField_eq_zero.2 h)),
    n, c, hc, ⟨(Algebra.Presentation.naive (v := rel)).ofAlgEquiv (e.trans e')⟩, ?_⟩
  rw [← hd, ringKrullDim_eq_of_ringEquiv e'.toRingEquiv]

/-- **Syntomic algebras are relative complete intersections**: near each prime `q` there is a
presentation with `n` generators and `c` relations, and the fibre through `q` has dimension
`n - c`. -/
theorem exists_presentation (h : Algebra.IsSyntomic R S) (p : Ideal R) [p.IsPrime]
    (q : Ideal S) [q.IsPrime] [q.LiesOver p] : ∃ s ∉ q, ∃ n c : ℕ, c ≤ n ∧
      Nonempty (Algebra.Presentation R (Localization.Away s) (Fin n) (Fin c)) ∧
      ringKrullDim (p.Fiber (Localization.Away s)) = (n - c : ℕ) := by
  obtain ⟨s, hs, n, c, hc, ⟨P⟩, hd⟩ := exists_presentation_fiber h p q
  let κ := p.ResidueField
  let S' := Localization.Away s
  have h' : Algebra.IsSyntomic R S' := isSyntomic_away h s
  have := h'.flat
  have := h'.finitePresentation
  have hdisj : Disjoint (Submonoid.powers s : Set S) q :=
    (Ideal.disjoint_powers_iff_notMem _ (Ideal.IsPrime.isRadical ‹_›)).2 hs
  let q' : Ideal S' := q.map (algebraMap S S')
  have : q'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) S' q ‹_› hdisj
  have : q'.LiesOver q :=
    IsLocalization.liesOver_map_of_isPrime_disjoint (Submonoid.powers s) S' hdisj
  have : q'.LiesOver p := .trans q' q p
  obtain ⟨(t : S'), ht, m, ⟨Q⟩⟩ := exists_presentation_of_fiber p P q'
  let a := (IsLocalization.Away.sec s t).1
  have hat : Associated (algebraMap S S' a) t := IsLocalization.Away.associated_sec_fst s t
  have : IsLocalization.Away (s * a) (Localization.Away t) :=
    IsLocalization.Away.mul_of_associated s a t hat
  let e : Localization.Away t ≃ₐ[S] Localization.Away (s * a) :=
    IsLocalization.algEquiv (Submonoid.powers (s * a)) _ _
  refine ⟨s * a, fun hsa ↦ ?_, n + m, c + m, by omega, ⟨Q.ofAlgEquiv (e.restrictScalars R)⟩, ?_⟩
  · exact ht ((Ideal.mem_iff_of_associated hat).1
      (Ideal.mem_map_of_mem _ ((‹q.IsPrime›.mem_or_mem hsa).resolve_left hs)))
  · let e₁ : κ ⊗[R] Localization.Away t ≃ₐ[κ] κ ⊗[R] Localization.Away (s * a) :=
      Algebra.TensorProduct.congr AlgEquiv.refl (e.restrictScalars R)
    let e₂ := IsLocalization.Away.tensorProductEquivTMulRight R κ t (Localization.Away t)
    let ψ : κ ⊗[R] S' →ₐ[R] q'.ResidueField := Algebra.TensorProduct.productMap
      (Ideal.ResidueField.mapₐ p q' (Algebra.ofId R S') (q'.over_def p))
      (IsScalarTower.toAlgHom R S' _)
    have hψ : IsUnit (ψ ((1 : κ) ⊗ₜ[R] t)) := by
      have : ψ ((1 : κ) ⊗ₜ[R] t) = algebraMap S' q'.ResidueField t := by
        change Ideal.ResidueField.mapₐ p q' _ _ 1 * algebraMap S' _ t = _
        rw [map_one, one_mul]
      exact IsUnit.mk0 _ fun h ↦ ht (Ideal.algebraMap_residueField_eq_zero.1 (this.symm.trans h))
    have : Nontrivial (Localization.Away ((1 : κ) ⊗ₜ[R] t)) :=
      (IsLocalization.Away.lift (S := Localization.Away ((1 : κ) ⊗ₜ[R] t)) ((1 : κ) ⊗ₜ[R] t)
        (g := ψ.toRingHom) hψ).domain_nontrivial
    have h2 := (ringKrullDim_eq_of_away P hc hd ((1 : κ) ⊗ₜ[R] t)
      (B := Localization.Away ((1 : κ) ⊗ₜ[R] t))).2
    rw [Nat.add_sub_add_right]
    rw [Nat.add_sub_add_right] at h2
    exact (ringKrullDim_eq_of_ringEquiv e₁.toRingEquiv).symm.trans
      ((ringKrullDim_eq_of_ringEquiv e₂.toRingEquiv).trans h2)

end ComplementaryLemmas.Syntomic
