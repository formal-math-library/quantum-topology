import Canon.Lemmas.AdicSpace.InvariantSectionsChange

/-!
# The curve does not depend on the uniformizers

For two uniformizers `π`, `π'` of `E` and two pseudo-uniformizers `ϖ`, `ϖ'` in `R⁺` the curves
built on the completions of `O_E ⊗ W(R⁺)` are isomorphic over `E`, valuations included: the ideals
`(π ⊗ 1)` are equal, the ideals `(π, [ϖ])` and `(π[ϖ])` keep their radicals, and the Frobenius
automorphisms agree modulo every power of the uniformizer.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology ValuativeRel TensorProduct WittVector

namespace FarguesFontaine

/-- An isomorphism of two valued presheafed spaces over `E`: a map of presheafed spaces that is a
homeomorphism, bijective on sections, compatible with the structure maps and with the valuations
on germs. -/
def AreIsomorphicOver {E : Type} [CommRing E]
    (X X' : AlgebraicGeometry.ValuedPresheafedSpaceOver.{0} E) : Prop :=
  ∃ f : X.toPresheafedSpace ⟶ X'.toPresheafedSpace,
    IsHomeomorph f.base ∧ (∀ W, Function.Bijective (f.c.app W)) ∧
    (∀ e, f.c.app (op ⊤) (X'.structureMap e) = X.structureMap e) ∧
    ∀ (z : X.carrier) (W : Opens X'.carrier) (hz : f.base z ∈ W)
      (a b : X'.presheaf.obj (op W)),
      (X.valuation z).vle
        (TopCat.Presheaf.germ (C := CommRingCat) (X.presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) ((Opens.map f.base).obj W) z hz (f.c.app (op W) a))
        (TopCat.Presheaf.germ (C := CommRingCat) (X.presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) ((Opens.map f.base).obj W) z hz (f.c.app (op W) b)) ↔
      (X'.valuation (f.base z)).vle
        (TopCat.Presheaf.germ (C := CommRingCat) (X'.presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) W (f.base z) hz a)
        (TopCat.Presheaf.germ (C := CommRingCat) (X'.presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) W (f.base z) hz b)

/-- Two finitely generated ideals with one radical define one adic topology. -/
theorem adicTopology_eq_of_radical_eq {A : Type} [CommRing A] {I J : Ideal A} (hI : I.FG)
    (hJ : J.FG) (h : I.radical = J.radical) : I.adicTopology = J.adicTopology := by
  refine TopologicalSpace.ext_nhds fun x => ?_
  obtain ⟨k, hk⟩ :=
    Ideal.exists_pow_le_of_le_radical_of_fg (h ▸ Ideal.le_radical : I ≤ J.radical) hI
  obtain ⟨l, hl⟩ :=
    Ideal.exists_pow_le_of_le_radical_of_fg (h ▸ Ideal.le_radical : J ≤ I.radical) hJ
  refine le_antisymm ((J.hasBasis_nhds_adic x).ge_iff.2 fun n _ => ?_)
    ((I.hasBasis_nhds_adic x).ge_iff.2 fun n _ => ?_)
  · refine Filter.mem_of_superset ((I.hasBasis_nhds_adic x).mem_of_mem (i := k * n) trivial)
      (Set.image_mono ?_)
    rw [pow_mul]
    exact Ideal.pow_right_mono hk n
  · refine Filter.mem_of_superset ((J.hasBasis_nhds_adic x).mem_of_mem (i := l * n) trivial)
      (Set.image_mono ?_)
    rw [pow_mul]
    exact Ideal.pow_right_mono hl n

/-- Ideals with one radical keep one radical after extension along a ring map. -/
theorem radical_map_eq {T A : Type} [CommRing T] [CommRing A] (f : T →+* A) {J J' : Ideal T}
    (h : J.radical = J'.radical) : (J.map f).radical = (J'.map f).radical := by
  apply le_antisymm <;> refine (Ideal.radical_isRadical _).radical_le_iff.2 ?_
  · exact (Ideal.map_mono (h ▸ Ideal.le_radical : J ≤ J'.radical)).trans (Ideal.map_radical_le f)
  · exact (Ideal.map_mono (h ▸ Ideal.le_radical : J' ≤ J.radical)).trans (Ideal.map_radical_le f)

open Spa Spa.LocusAutomorphism in
/-- Quotients of loci in two completions of one ring, cut out by data with the same radicals
downstairs and with automorphisms inducing one map modulo every power, are isomorphic. -/
theorem areIsomorphicOver_completion {T O E : Type} [CommRing T] [CommRing O] [Field E]
    [Algebra O E] [IsFractionRing O E] (j : O →+* T) (σ : T →+* T) (I : Ideal T) :
    ∀ (I' : Ideal T), I = I' → ∀ (hσ : ∀ n, I ^ n ≤ (I ^ n).comap σ)
      (hσ' : ∀ n, I' ^ n ≤ (I' ^ n).comap σ)
      (J J' : Ideal T), J.FG → J'.FG → J.radical = J'.radical →
      ∀ (t t' : T), (Ideal.span {t}).radical = (Ideal.span {t'}).radical →
      ∀ [τ : TopologicalSpace (AdicCompletion I T)] [τ' : TopologicalSpace (AdicCompletion I' T)],
      τ = (J.map (algebraMap T (AdicCompletion I T))).adicTopology →
      τ' = (J'.map (algebraMap T (AdicCompletion I' T))).adicTopology →
      ∀ (P : HuberPair (AdicCompletion I T)) (P' : HuberPair (AdicCompletion I' T)),
      P.plus = ⊤ → P'.plus = ⊤ →
      ∀ (u : AdicCompletion I T) (u' : AdicCompletion I' T),
      u = algebraMap T _ t → u' = algebraMap T _ t' →
      ∀ (g : LocusAutomorphism P u) (g' : LocusAutomorphism P' u'),
      (∀ n y, AdicCompletion.evalₐ I n (g.toRingEquiv y) =
        Ideal.quotientMap (I ^ n) σ (hσ n) (AdicCompletion.evalₐ I n y)) →
      (∀ n y, AdicCompletion.evalₐ I' n (g'.toRingEquiv y) =
        Ideal.quotientMap (I' ^ n) σ (hσ' n) (AdicCompletion.evalₐ I' n y)) →
      ∀ (hι : ∀ a ∈ nonZeroDivisors O,
          u ∈ (Ideal.span {((algebraMap T (AdicCompletion I T)).comp j) a}).radical)
        (hfix : ∀ a, g.toRingEquiv (((algebraMap T (AdicCompletion I T)).comp j) a) =
          ((algebraMap T (AdicCompletion I T)).comp j) a)
        (hι' : ∀ a ∈ nonZeroDivisors O,
          u' ∈ (Ideal.span {((algebraMap T (AdicCompletion I' T)).comp j) a}).radical)
        (hfix' : ∀ a, g'.toRingEquiv (((algebraMap T (AdicCompletion I' T)).comp j) a) =
          ((algebraMap T (AdicCompletion I' T)).comp j) a),
      AreIsomorphicOver (g.space (E := E) _ hι hfix) (g'.space (E := E) _ hι' hfix') := by
  intro I' hI hσ hσ' J J' hJ hJ' hJr t t' ht τ τ' hτ hτ'
  subst hI
  have e : τ' = τ := by
    rw [hτ, hτ']
    exact (adicTopology_eq_of_radical_eq (Ideal.FG.map hJ _) (Ideal.FG.map hJ' _)
      (radical_map_eq _ hJr)).symm
  subst e
  intro P P' hP hP' u u' hu hu' g g' hg hg' hι hfix hι' hfix'
  have eP : P = P' := by
    cases P; cases P'; subst hP; subst hP'; rfl
  subst eP
  have hr : (Ideal.span {u}).radical = (Ideal.span {u'}).radical := by
    have h := radical_map_eq (algebraMap T (AdicCompletion I T)) ht
    rwa [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, ← hu,
      ← hu'] at h
  have he : g.toRingEquiv = g'.toRingEquiv := RingEquiv.ext fun y =>
    AdicCompletion.ext_evalₐ fun n => by rw [hg, hg']
  exact g.exists_iso_of_radical_eq g' hr he _ hι hfix hι' hfix'

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CharP 𝓀[E] p] [Algebra (WittVector p 𝓀[E]) 𝒪[E]]
  {R : Type} [CommRing R] [TopologicalSpace R] [Algebra 𝓀[E] R] (P : HuberPair R)

attribute [local instance] Fintype.ofFinite WittVector.algebraOfAlgebra

/-- Of two pseudo-uniformizers in `R⁺`, each lies in the radical of the other. -/
theorem mem_radical_span_pseudoUniformizer {ϖ ϖ' : P.plus} (h : IsPseudoUniformizer (ϖ : R))
    (h' : IsPseudoUniformizer (ϖ' : R)) : ϖ ∈ (Ideal.span {ϖ'}).radical := by
  obtain ⟨hu', -⟩ := h'
  obtain ⟨u, hu⟩ := hu'
  have := P.isHuberRing.toIsTopologicalRing
  have ht : Filter.Tendsto (fun n : ℕ => (↑u⁻¹ : R) * (ϖ : R) ^ n) Filter.atTop (𝓝 0) := by
    have h0 := (show Filter.Tendsto (fun n : ℕ => (ϖ : R) ^ n) Filter.atTop (𝓝 0) from
      h.2).const_mul (↑u⁻¹ : R)
    rwa [mul_zero] at h0
  obtain ⟨n, hn⟩ := (ht.eventually
    (P.isRingOfIntegralElements.1.mem_nhds P.plus.zero_mem)).exists
  refine ⟨n, Ideal.mem_span_singleton'.2 ⟨⟨_, hn⟩, Subtype.ext ?_⟩⟩
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow, ← hu]
  rw [mul_right_comm, Units.inv_mul, one_mul]

/-- The Frobenius modulo the `n`-th power of the uniformizer. -/
theorem evalₐ_frobenius (π : 𝒪[E]) (hR : IsPerfectoidTateAlgebra 𝓀[E] R) :
    letI := plusAlgebra (E := E) P
    haveI := perfectRing_plus (p := p) P hR
    ∃ h : ∀ n, Ideal.span {π ⊗ₜ[WittVector p 𝓀[E]] (1 : WittVector p P.plus)} ^ n ≤
        (Ideal.span {π ⊗ₜ[WittVector p 𝓀[E]] (1 : WittVector p P.plus)} ^ n).comap
          (Algebra.TensorProduct.map (AlgHom.id (WittVector p 𝓀[E]) 𝒪[E])
            (WittVector.frobeniusAlgHom p (k₀ := 𝓀[E]) (R := P.plus))).toRingHom,
      ∀ n y, AdicCompletion.evalₐ _ n
          (FarguesFontaine.RamifiedWittVector.frobenius p 𝓀[E] 𝒪[E] π P.plus y) =
        Ideal.quotientMap _ _ (h n) (AdicCompletion.evalₐ _ n y) := by
  let := plusAlgebra (E := E) P
  have := perfectRing_plus (p := p) P hR
  refine ⟨fun n => ?_, fun n y => ?_⟩
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
    refine le_of_eq (congrArg (fun z => Ideal.span {z} ^ n) ?_)
    show Algebra.TensorProduct.map _ _ (π ⊗ₜ 1) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  · simp only [FarguesFontaine.RamifiedWittVector.frobenius, RingEquiv.ofRingHom_apply]
    exact AdicCompletion.evalₐ_liftRingHom _ _ _ _ _

omit [CharP 𝓀[E] p] in
/-- Two uniformizers of `E` give one ideal `(π ⊗ 1)`. -/
theorem span_uniformizer_eq {π π' : 𝒪[E]} (hπ : Irreducible π) (hπ' : Irreducible π') :
    letI := plusAlgebra (E := E) P
    Ideal.span {π ⊗ₜ[WittVector p 𝓀[E]] (1 : WittVector p P.plus)} =
      Ideal.span {π' ⊗ₜ[WittVector p 𝓀[E]] (1 : WittVector p P.plus)} := by
  let := plusAlgebra (E := E) P
  let A : 𝒪[E] →+* 𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p P.plus :=
    Algebra.TensorProduct.includeLeftRingHom
  exact le_antisymm
    (Ideal.span_singleton_le_span_singleton.2
      (map_dvd A (IsDiscreteValuationRing.associated_of_irreducible 𝒪[E] hπ' hπ).dvd))
    (Ideal.span_singleton_le_span_singleton.2
      (map_dvd A (IsDiscreteValuationRing.associated_of_irreducible 𝒪[E] hπ hπ').dvd))

omit [CharP 𝓀[E] p] in
/-- The ideals `(π, [ϖ])` and `(π[ϖ])` have one radical for all uniformizers and all
pseudo-uniformizers. -/
theorem radical_downstairs_eq {π π' : 𝒪[E]} (hπ : Irreducible π) (hπ' : Irreducible π')
    {ϖ ϖ' : P.plus} (hϖ : IsPseudoUniformizer (ϖ : R)) (hϖ' : IsPseudoUniformizer (ϖ' : R)) :
    letI := plusAlgebra (E := E) P
    (Ideal.span {π ⊗ₜ[WittVector p 𝓀[E]] (1 : WittVector p P.plus),
        (1 : 𝒪[E]) ⊗ₜ[WittVector p 𝓀[E]] WittVector.teichmuller p ϖ}).radical =
      (Ideal.span {π' ⊗ₜ[WittVector p 𝓀[E]] (1 : WittVector p P.plus),
        (1 : 𝒪[E]) ⊗ₜ[WittVector p 𝓀[E]] WittVector.teichmuller p ϖ'}).radical ∧
    (Ideal.span {π ⊗ₜ[WittVector p 𝓀[E]] (1 : WittVector p P.plus) *
        (1 : 𝒪[E]) ⊗ₜ[WittVector p 𝓀[E]] WittVector.teichmuller p ϖ}).radical =
      (Ideal.span {π' ⊗ₜ[WittVector p 𝓀[E]] (1 : WittVector p P.plus) *
        (1 : 𝒪[E]) ⊗ₜ[WittVector p 𝓀[E]] WittVector.teichmuller p ϖ'}).radical := by
  let := plusAlgebra (E := E) P
  let A : 𝒪[E] →+* 𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p P.plus :=
    Algebra.TensorProduct.includeLeftRingHom
  let B : P.plus →* 𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p P.plus :=
    { toFun := fun x => 1 ⊗ₜ WittVector.teichmuller p x
      map_one' := by rw [map_one]; rfl
      map_mul' := fun x y => by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul] }
  have key : ∀ {a b : 𝒪[E]} {c d : P.plus}, Irreducible a → Irreducible b →
      IsPseudoUniformizer (c : R) → IsPseudoUniformizer (d : R) →
      Ideal.span {A a, B c} ≤ (Ideal.span {A b, B d}).radical ∧
        A a * B c ∈ (Ideal.span {A b * B d}).radical := by
    intro a b c d ha hb hc hd
    obtain ⟨s, hs⟩ :=
      map_dvd A (IsDiscreteValuationRing.associated_of_irreducible 𝒪[E] hb ha).dvd
    obtain ⟨n, hn⟩ := mem_radical_span_pseudoUniformizer P hc hd
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
    have hB : B c ^ n = B r * B d := by rw [← map_pow, ← hr, map_mul]
    refine ⟨Ideal.span_le.2 ?_, n + 1, Ideal.mem_span_singleton'.2
      ⟨s * (A a ^ n * (B r * B c)), ?_⟩⟩
    · rintro _ (rfl | rfl)
      · exact Ideal.le_radical
          (Ideal.mem_of_dvd _ ⟨s, hs⟩ (Ideal.subset_span (Set.mem_insert _ _)))
      · exact ⟨n, hB ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩
    · rw [mul_pow, pow_succ (B c), hB, pow_succ, hs]
      ring
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩ <;>
    refine (Ideal.radical_isRadical _).radical_le_iff.2 ?_
  · exact (key hπ hπ' hϖ hϖ').1
  · exact (key hπ' hπ hϖ' hϖ).1
  · exact (Ideal.span_singleton_le_iff_mem _).2 (key hπ hπ' hϖ hϖ').2
  · exact (Ideal.span_singleton_le_iff_mem _).2 (key hπ' hπ hϖ' hϖ).2

omit [CharP 𝓀[E] p] in
/-- The topology of the curve's ring is extended from the tensor product. -/
theorem curveTopology_eq_map (π : 𝒪[E]) (ϖ : P.plus) :
    letI := plusAlgebra (E := E) P
    curveTopology p P π ϖ = ((Ideal.span {π ⊗ₜ[WittVector p 𝓀[E]] (1 : WittVector p P.plus),
      (1 : 𝒪[E]) ⊗ₜ[WittVector p 𝓀[E]] WittVector.teichmuller p ϖ}).map
        (algebraMap (𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p P.plus)
          (curveRing p P π))).adicTopology := by
  rw [Ideal.map_span, Set.image_pair]
  rfl

/-- Changing the uniformizer and the pseudo-uniformizer changes the curve by an isomorphism. -/
theorem areIsomorphicOver_relativeCurve
    (hW : ∀ w : WittVector p 𝓀[E],
      IsLocalRing.residue 𝒪[E] (algebraMap _ 𝒪[E] w) = WittVector.constantCoeff w)
    {π π' : 𝒪[E]} (hπ : Irreducible π) (hπ' : Irreducible π')
    (hR : IsPerfectoidTateAlgebra 𝓀[E] R) {ϖ ϖ' : P.plus}
    (hϖ : IsPseudoUniformizer (ϖ : R)) (hϖ' : IsPseudoUniformizer (ϖ' : R)) :
    AreIsomorphicOver (relativeCurve P hW hπ hR hϖ) (relativeCurve P hW hπ' hR hϖ') := by
  let := plusAlgebra (E := E) P
  have := perfectRing_plus (p := p) P hR
  obtain ⟨hσ, hev⟩ := evalₐ_frobenius (p := p) P π hR
  obtain ⟨hσ', hev'⟩ := evalₐ_frobenius (p := p) P π' hR
  obtain ⟨hJ, ht⟩ := radical_downstairs_eq (p := p) P hπ hπ' hϖ hϖ'
  exact @areIsomorphicOver_completion (𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p P.plus) 𝒪[E] E _ _ _
    _ _ Algebra.TensorProduct.includeLeftRingHom _ _ _ (span_uniformizer_eq P hπ hπ') hσ hσ'
    _ _ (Submodule.fg_span (Set.toFinite _))
    (Submodule.fg_span (Set.toFinite _)) hJ _ _ ht
    (curveTopology p P π ϖ) (curveTopology p P π' ϖ') (curveTopology_eq_map P π ϖ)
    (curveTopology_eq_map P π' ϖ')
    (curvePair p P π ϖ) (curvePair p P π' ϖ') rfl rfl
    (curvePuncture p P π ϖ) (curvePuncture p P π' ϖ')
    (map_mul (algebraMap (𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p P.plus) (curveRing p P π))
      (π ⊗ₜ 1) (1 ⊗ₜ WittVector.teichmuller p ϖ)).symm
    (map_mul (algebraMap (𝒪[E] ⊗[WittVector p 𝓀[E]] WittVector p P.plus) (curveRing p P π'))
      (π' ⊗ₜ 1) (1 ⊗ₜ WittVector.teichmuller p ϖ')).symm
    (curveFrobenius p P π ϖ hR) (curveFrobenius p P π' ϖ' hR) hev hev'
    (puncture_mem_radical P hπ ϖ)
    (RamifiedWittVector.frobenius_coeffHom p 𝓀[E] 𝒪[E] π P.plus)
    (puncture_mem_radical P hπ' ϖ')
    (RamifiedWittVector.frobenius_coeffHom p 𝓀[E] 𝒪[E] π' P.plus)

end FarguesFontaine
