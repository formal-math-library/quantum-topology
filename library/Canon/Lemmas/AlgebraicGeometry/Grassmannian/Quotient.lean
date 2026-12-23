import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Point
import Mathlib.RingTheory.Grassmannian
import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-!
# Locally presented submodules and projective quotients

A submodule of `A^ι` is locally presented by `d × ι` matrices exactly when its quotient is finite
projective of constant rank `d`, that is when it is a point of `Module.Grassmannian`.
-/

open scoped Matrix

universe u w

namespace Grassmannian

variable {A : Type u} [CommRing A] {ι : Type w} [Fintype ι] {d : ℕ} (N : Submodule A (ι → A))

section Localize

variable (g : A)

/-- The map from `(A_g)^ι` to the localisation of `A^ι ⧸ N`. -/
noncomputable def localizedQuotientMap :
    (ι → Localization.Away g) →ₗ[Localization.Away g] LocalizedModule.Away g ((ι → A) ⧸ N) :=
  haveI := Classical.decEq ι
  Fintype.linearCombination (Localization.Away g) fun i ↦
    LocalizedModule.mkLinearMap (Submonoid.powers g) _ (N.mkQ (Pi.single i 1))

lemma localizedQuotientMap_vectorMap (y : ι → A) :
    localizedQuotientMap N g (vectorMap (Localization.Away g) y) =
      LocalizedModule.mkLinearMap (Submonoid.powers g) _ (N.mkQ y) := by
  classical
  conv_rhs => rw [pi_eq_sum_univ' y]
  simp only [localizedQuotientMap, Fintype.linearCombination_apply, vectorMap_apply,
    algebraMap_smul, map_sum, map_smul]

lemma ker_localizedQuotientMap :
    LinearMap.ker (localizedQuotientMap N g) = extendSubmodule (Localization.Away g) N := by
  apply le_antisymm
  · intro x hx
    obtain ⟨r, y, hy⟩ := exists_vectorMap_eq g x
    have h0 : LocalizedModule.mkLinearMap (Submonoid.powers g) _ (N.mkQ y) = 0 := by
      rw [← localizedQuotientMap_vectorMap, ← hy, map_smul, LinearMap.mem_ker.1 hx, smul_zero]
    obtain ⟨⟨_, s, rfl⟩, hs⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g)
      (LocalizedModule.mkLinearMap (Submonoid.powers g) ((ι → A) ⧸ N))).1 h0
    have hmem : g ^ s • y ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero]
      exact hs
    have hu : IsUnit (algebraMap A (Localization.Away g) (g ^ (s + r))) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit _).pow _
    have := Submodule.smul_mem _ (↑hu.unit⁻¹)
      (vectorMap_mem_extendSubmodule (B := Localization.Away g) hmem)
    rwa [map_smul, ← hy, ← algebraMap_smul (Localization.Away g) (g ^ s), smul_smul _ _ x,
      ← map_mul, ← pow_add, smul_smul, IsUnit.val_inv_mul, one_smul] at this
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, localizedQuotientMap_vectorMap,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hy, map_zero]

lemma localizedQuotientMap_surjective : Function.Surjective (localizedQuotientMap N g) := by
  intro z
  obtain ⟨⟨m, s⟩, hz⟩ := IsLocalizedModule.surj (Submonoid.powers g)
    (LocalizedModule.mkLinearMap (Submonoid.powers g) ((ι → A) ⧸ N)) z
  obtain ⟨y, rfl⟩ := N.mkQ_surjective m
  refine ⟨(↑(IsLocalization.map_units (Localization.Away g) s).unit⁻¹ : Localization.Away g) •
    vectorMap (Localization.Away g) y, ?_⟩
  rw [map_smul, localizedQuotientMap_vectorMap, ← hz, Submonoid.smul_def,
    ← algebraMap_smul (Localization.Away g) (s : A), smul_smul, IsUnit.val_inv_mul, one_smul]

end Localize

/-- The quotient by a presented submodule is, after localisation, free of rank `d`. -/
lemma Presents.nonempty_linearEquiv {g : A} {M : Matrix (Fin d) ι (Localization.Away g)}
    (h : Presents M (extendSubmodule (Localization.Away g) N)) :
    Nonempty (LocalizedModule.Away g ((ι → A) ⧸ N) ≃ₗ[Localization.Away g]
      (Fin d → Localization.Away g)) := by
  obtain ⟨J, hJ⟩ := h.exists_isUnit_minor
  obtain ⟨S, hS⟩ := exists_rightInverse hJ
  have hsurj : Function.Surjective M.mulVecLin := fun v ↦
    ⟨S *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]⟩
  refine ⟨((localizedQuotientMap N g).quotKerEquivOfSurjective
    (localizedQuotientMap_surjective N g)).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ ?_ ≪≫ₗ
    M.mulVecLin.quotKerEquivOfSurjective hsurj⟩
  rw [ker_localizedQuotientMap, h.eq_ker]

variable {N}

/-- A locally presented submodule has finite projective quotient of rank `d`. -/
theorem IsLocallyPresented.quotient_properties (hN : IsLocallyPresented d N) :
    Module.Finite A ((ι → A) ⧸ N) ∧ Module.Projective A ((ι → A) ⧸ N) ∧
      ∀ p, Module.rankAtStalk (R := A) ((ι → A) ⧸ N) p = d := by
  choose g hg M hM using hN
  let e := fun p ↦ ((hM p).nonempty_linearEquiv N).some
  have hspan : Ideal.span (Set.range g) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hg ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  have : Module.FinitePresentation A ((ι → A) ⧸ N) := by
    refine Module.FinitePresentation.of_localizationSpan (Set.range g) hspan fun r ↦ ?_
    obtain ⟨p, hp⟩ := r.2
    have hfp : Module.FinitePresentation (Localization.Away (g p))
        (LocalizedModule.Away (g p) ((ι → A) ⧸ N)) :=
      Module.FinitePresentation.of_equiv (e p).symm
    rw [← hp]
    exact hfp
  have hproj : Module.Projective A ((ι → A) ⧸ N) := by
    rw [← Module.freeLocus_eq_univ_iff, Set.eq_univ_iff_forall]
    intro p
    have : Module.Projective (Localization.Away (g p))
        (LocalizedModule.Away (g p) ((ι → A) ⧸ N)) := .of_equiv (e p).symm
    exact (Module.basicOpen_subset_freeLocus_iff.2 this) (hg p)
  refine ⟨inferInstance, hproj, fun p ↦ ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (Localization.Away (g p)),
      PrimeSpectrum.comap (algebraMap A _) q = p := by
    have : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away (g p)))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (g p)) (g p)]
      exact hg p
    exact this
  have : Nontrivial (Localization.Away (g p)) := q.nontrivial
  rw [← hq, ← Module.rankAtStalk_isBaseChange (IsLocalizedModule.isBaseChange
      (Submonoid.powers (g p)) (Localization.Away (g p))
      (LocalizedModule.mkLinearMap (Submonoid.powers (g p)) ((ι → A) ⧸ N))) q,
    Module.rankAtStalk_eq_of_equiv (e p), Module.rankAtStalk_eq_finrank_of_free,
    Pi.natCast_apply, Nat.cast_id, Module.finrank_fin_fun]

/-- Near a prime where a finite projective quotient has rank `d`, a submodule is presented by a
`d × ι` matrix. -/
theorem exists_presents_of_rankAtStalk_eq [Module.Finite A ((ι → A) ⧸ N)]
    [Module.Projective A ((ι → A) ⧸ N)] (p : PrimeSpectrum A)
    (hd : Module.rankAtStalk (R := A) ((ι → A) ⧸ N) p = d) :
    ∃ g ∉ p.asIdeal, ∃ M : Matrix (Fin d) ι (Localization.Away g),
      Presents M (extendSubmodule (Localization.Away g) N) := by
  have : Module.Free (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl ((ι → A) ⧸ N)) :=
    Module.freeLocus_eq_univ.ge (Set.mem_univ p)
  have : Module.FinitePresentation A ((ι → A) ⧸ N) :=
    Module.finitePresentation_of_projective A _
  obtain ⟨f, hf, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl ((ι → A) ⧸ N))
    (Localization.AtPrime p.asIdeal)
  let L := Localization.Away f
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum L, PrimeSpectrum.comap (algebraMap A L) q = p := by
    have : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A L)) := by
      rw [PrimeSpectrum.localization_away_comap_range L f]
      exact hf
    exact this
  have : Nontrivial L := q.nontrivial
  have : Module.Finite L (LocalizedModule.Away f ((ι → A) ⧸ N)) :=
    .of_surjective _ (localizedQuotientMap_surjective N f)
  have hrk : Module.finrank L (LocalizedModule.Away f ((ι → A) ⧸ N)) = d := by
    have := Module.rankAtStalk_isBaseChange (IsLocalizedModule.isBaseChange
      (Submonoid.powers f) L (LocalizedModule.mkLinearMap (Submonoid.powers f) ((ι → A) ⧸ N))) q
    rw [hq, hd, Module.rankAtStalk_eq_finrank_of_free] at this
    simpa using this
  let b := (Module.finBasisOfFinrankEq L (LocalizedModule.Away f ((ι → A) ⧸ N)) hrk).equivFun
  let ψ : (ι → L) →ₗ[L] (Fin d → L) := b.toLinearMap ∘ₗ localizedQuotientMap N f
  classical
  let M : Matrix (Fin d) ι L := LinearMap.toMatrix' ψ
  have hMψ : M.mulVecLin = ψ := Matrix.toLin'_toMatrix' ψ
  have hker : LinearMap.ker M.mulVecLin = extendSubmodule L N := by
    rw [hMψ, LinearEquiv.ker_comp, ker_localizedQuotientMap]
  obtain ⟨σ, hσ⟩ := ψ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (b.surjective.comp (localizedQuotientMap_surjective N f)))
  have hS : M * LinearMap.toMatrix' σ = 1 := by
    rw [← LinearMap.toMatrix'_comp, hσ, LinearMap.toMatrix'_id]
  obtain ⟨J, hJ⟩ := exists_minor_notMem hS q.asIdeal q.2.ne_top
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj f (M.submatrix id J).det
  have hap : a ∉ p.asIdeal := fun hmem ↦ hJ <| by
    rw [← hq] at hmem
    have hmem' : algebraMap A L a ∈ q.asIdeal := hmem
    rw [← ha] at hmem'
    refine (q.2.mem_or_mem hmem').resolve_right fun h ↦ q.2.ne_top ?_
    exact Ideal.eq_top_of_isUnit_mem _ h ((IsLocalization.Away.algebraMap_isUnit f).pow m)
  refine ⟨f * a, fun h ↦ (p.2.mem_or_mem h).elim hf hap, ?_⟩
  let _ : Algebra L (Localization.Away (f * a)) :=
    (IsLocalization.Away.awayToAwayRight (S := L) f a).toAlgebra
  have : IsScalarTower A L (Localization.Away (f * a)) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (IsLocalization.Away.awayToAwayRight_eq f a c).symm
  refine ⟨M.map (algebraMap L _), ⟨J, ?_⟩, ?_⟩
  · rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have hu : IsUnit (algebraMap A (Localization.Away (f * a)) a) :=
      isUnit_of_dvd_unit (map_dvd _ ⟨f, mul_comm f a⟩)
        (IsLocalization.Away.algebraMap_isUnit (f * a))
    rw [IsScalarTower.algebraMap_apply A L (Localization.Away (f * a)), ← ha, map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  · rw [← extendSubmodule_ker hS, hker, extendSubmodule_extendSubmodule]

/-- A submodule with finite projective quotient of rank `d` is locally presented. -/
theorem isLocallyPresented_of_quotient [Module.Finite A ((ι → A) ⧸ N)]
    [Module.Projective A ((ι → A) ⧸ N)]
    (hd : ∀ p, Module.rankAtStalk (R := A) ((ι → A) ⧸ N) p = d) : IsLocallyPresented d N :=
  fun p ↦ exists_presents_of_rankAtStalk_eq p (hd p)

variable (d) in
/-- The points of Mathlib's Grassmannian of `A^ι` are the locally presented submodules. -/
noncomputable def grassmannianEquiv :
    Module.Grassmannian A (ι → A) d ≃ {N : Submodule A (ι → A) // IsLocallyPresented d N} where
  toFun Q := ⟨Q.toSubmodule,
    @isLocallyPresented_of_quotient _ _ _ _ _ _ Q.finite_quotient Q.projective_quotient
      Q.rankAtStalk_eq⟩
  invFun N :=
    { toSubmodule := N.1
      finite_quotient := N.2.quotient_properties.1
      projective_quotient := N.2.quotient_properties.2.1
      rankAtStalk_eq := N.2.quotient_properties.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

end Grassmannian
