import Canon.ClassicalLanglands.ConstantAlongFibres
import Canon.Lemmas.ClassicalLanglands.ConstantAlongFibres.InverseImage
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Tests for the functions constant along the fibres

The sections are read through the inclusion into all functions, whose image they are. The sheaf is
the inverse image of the functions of the base exactly when the stalk maps are injective, as for flat
maps, and not for the reduced point in a thickened one. On the line over an affine base its global
sections are the polynomials of degree zero.
-/

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

variable {Z S : Scheme.{u}} (q : Z ⟶ S)

/-- A function pulled back from `S` is a section. -/
theorem pulledBackSheaf_appLE_mem_range {W : S.Opens} {V : Z.Opens} (h : V ≤ q ⁻¹ᵁ W)
    (r : Γ(S, W)) :
    q.appLE W V h r ∈ Set.range ((pulledBackInclusion q).hom.app (op V)) :=
  ⟨⟨q.appLE W V h r, fun _ hz => ⟨W, V, le_rfl, h, hz, r,
    ConcreteCategory.congr_hom (Z.presheaf.map_id (op V)) _⟩⟩, rfl⟩

/-- A function pulled back on each member of a cover of `V`, possibly from different functions on
`S`, is a section over `V`. -/
theorem pulledBackSheaf_mem_range_of_cover {ι : Type} (V : Z.Opens) (c : ι → Z.Opens)
    (hc : ∀ z ∈ V, ∃ i, z ∈ c i) (hle : ∀ i, c i ≤ V) (W : ι → S.Opens)
    (hW : ∀ i, c i ≤ q ⁻¹ᵁ W i) (r : ∀ i, Γ(S, W i)) (f : Γ(Z, V))
    (hf : ∀ i, Z.presheaf.map (homOfLE (hle i)).op f = q.appLE (W i) (c i) (hW i) (r i)) :
    f ∈ Set.range ((pulledBackInclusion q).hom.app (op V)) :=
  ⟨⟨f, fun z hz => (hc z hz).elim fun i hi => ⟨W i, c i, hle i, hW i, hi, r i, hf i⟩⟩, rfl⟩

/-- For the identity every function is a section. -/
theorem pulledBackSheaf_id_surjective (V : Z.Opens) :
    Function.Surjective ((pulledBackInclusion (𝟙 Z)).hom.app (op V)) := fun f =>
  ⟨⟨f, fun _ hz => ⟨V, V, le_rfl, le_rfl, hz, f,
    ConcreteCategory.congr_hom ((Z.presheaf.map_id (op V)).trans
      ((Scheme.Hom.appLE_eq_app (𝟙 Z) (U := V)).trans (Scheme.Hom.id_app V)).symm) f⟩⟩, rfl⟩

/-- A section is determined by its function, for every `q`. -/
theorem pulledBackSheaf_inclusion_injective (V : Z.Opens) :
    Function.Injective ((pulledBackInclusion q).hom.app (op V)) :=
  Subtype.val_injective

/-- Stalks: a function is a section exactly when each of its germs is pulled back from a germ of
`S`. -/
theorem pulledBackSheaf_mem_range_iff_germ {V : Z.Opens} (f : Γ(Z, V)) :
    f ∈ Set.range ((pulledBackInclusion q).hom.app (op V)) ↔
      ∀ (z : Z) (hz : z ∈ V), Z.presheaf.germ V z hz f ∈ Set.range (q.stalkMap z) :=
  ⟨fun ⟨g, hg⟩ => hg ▸ (isPulledBack_iff_germ q g.1).1 g.2,
    fun hf => ⟨⟨f, (isPulledBack_iff_germ q f).2 hf⟩, rfl⟩⟩

/-- For a flat map, such as a projection of a product over a field, the sheaf is the inverse image
`q⁻¹O_S`, by pullback of functions. -/
theorem pulledBackSheaf_isIso_of_flat [Flat q] :
    IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} q.base).homEquiv
      S.ringCatSheaf (pulledBackSheaf q)).symm (toPushforwardPulledBack q)) :=
  isIso_mate_toPushforwardPulledBack q (stalkMap_injective_of_flat q)

/-- The sheaf is the inverse image `q⁻¹O_S`, by pullback of functions, only if the stalk maps of `q`
are injective, and then it is. -/
theorem pulledBackSheaf_isIso_iff :
    IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} q.base).homEquiv
      S.ringCatSheaf (pulledBackSheaf q)).symm (toPushforwardPulledBack q)) ↔
      ∀ z, Function.Injective (q.stalkMap z) :=
  ⟨stalkMap_injective_of_isIso_mate q, isIso_mate_toPushforwardPulledBack q⟩

/-- For a map with a section, from an integral scheme, the global sections are the functions of
`S`. -/
theorem pulledBackSheaf_range_top [IsIntegral Z] [Nonempty S] {σ : S ⟶ Z} (hσ : σ ≫ q = 𝟙 S) :
    Set.range ((pulledBackInclusion q).hom.app (op ⊤)) = Set.range q.appTop :=
  Set.ext fun f => ⟨fun ⟨g, hg⟩ => hg ▸ (isPulledBack_iff_of_section q hσ g.1).1 g.2,
    fun hf => ⟨⟨f, (isPulledBack_iff_of_section q hσ f).2 hf⟩, rfl⟩⟩

/-- On the line over an integral affine scheme, the global sections are the polynomials of degree
zero. -/
theorem pulledBackSheaf_line {R : Type u} [CommRing R] [IsDomain R] (f : Polynomial R) :
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv f ∈
        Set.range ((pulledBackInclusion (Spec.map (CommRingCat.ofHom
          (Polynomial.C : R →+* Polynomial R)))).hom.app (op ⊤)) ↔
      f ∈ Set.range Polynomial.C := by
  have hσ : Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff : Polynomial R →+* R)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
    congr 2
    ext r
    exact Polynomial.coeff_C_zero
  rw [pulledBackSheaf_range_top _ hσ]
  have h (r : R) := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) r
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).hom g, ?_⟩
    have := h ((Scheme.ΓSpecIso (CommRingCat.of R)).hom g)
    apply (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv).1
    rw [← hg]
    refine this.trans ?_
    simp
  · rintro ⟨r, rfl⟩
    exact ⟨_, (h r).symm⟩

/-- The thickened point of the dual numbers, over the point. -/
abbrev thickenedPoint :
    Spec (CommRingCat.of (DualNumber ℚ)) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ)))

lemma fst_eq_zero_of_mem (p : PrimeSpectrum (DualNumber ℚ)) {x : DualNumber ℚ}
    (hx : x ∈ p.asIdeal) : x.fst = 0 := by
  by_contra h
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_ne_zero.2 h)))

lemma mem_of_fst_eq_zero (p : PrimeSpectrum (DualNumber ℚ)) {x : DualNumber ℚ}
    (hx : x.fst = 0) : x ∈ p.asIdeal := by
  refine (p.isPrime.mul_mem_iff_mem_or_mem.1 ?_).elim id id
  have : x * x = 0 := by ext <;> simp [hx]
  rw [this]
  exact zero_mem _

lemma subsingleton_dualNumber : Subsingleton (PrimeSpectrum (DualNumber ℚ)) :=
  ⟨fun p p' => PrimeSpectrum.ext <| Ideal.ext fun _ =>
    ⟨fun h => mem_of_fst_eq_zero p' (fst_eq_zero_of_mem p h),
      fun h => mem_of_fst_eq_zero p (fst_eq_zero_of_mem p' h)⟩⟩

/-- The nilpotent function on the thickened point is not a section, so the sheaf is not that of all
functions. -/
theorem pulledBackSheaf_thickenedPoint_not_surjective :
    ¬ Function.Surjective ((pulledBackInclusion thickenedPoint).hom.app (op ⊤)) := by
  intro hs
  have hsub := subsingleton_dualNumber
  obtain ⟨⟨g, hg⟩, rfl : g = _⟩ :=
    hs ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℚ))).inv DualNumber.eps)
  obtain ⟨z⟩ : Nonempty (PrimeSpectrum (DualNumber ℚ)) := inferInstance
  obtain ⟨W, V', hV, hW, hz, r, hr⟩ := hg z trivial
  obtain rfl : V' = ⊤ := top_le_iff.1 fun y _ => hsub.elim z y ▸ hz
  obtain rfl : W = ⊤ := top_le_iff.1 fun y _ =>
    (inferInstance : Subsingleton (PrimeSpectrum ℚ)).elim (thickenedPoint.base z) y ▸ hW hz
  have hr' : (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℚ))).inv DualNumber.eps =
      thickenedPoint.appTop r :=
    ((ConcreteCategory.congr_hom ((Spec (CommRingCat.of (DualNumber ℚ))).presheaf.map_id (op ⊤))
      _).symm.trans hr).trans (congrArg (fun g => g r) (Scheme.Hom.appLE_eq_app thickenedPoint (U := ⊤)))
  have he := congrArg (fun t => (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℚ))).hom t) hr'
  have hn := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ)))) r
  simp only [Iso.inv_hom_id_apply] at he
  have he' : DualNumber.eps =
      algebraMap ℚ (DualNumber ℚ) ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom r) := he.trans hn
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using congrArg TrivSqZeroExt.snd he'

/-- The reduced point, inside the thickened point of the dual numbers. -/
abbrev reducedPoint :
    Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of (DualNumber ℚ)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom)

/-- The nilpotent function of the thickened point vanishes on the reduced point. So here the sheaf is
not the inverse image of the functions of the base. -/
theorem pulledBackSheaf_reducedPoint_not_isIso :
    ¬ IsIso (((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{0} reducedPoint.base).homEquiv
      (Spec (CommRingCat.of (DualNumber ℚ))).ringCatSheaf (pulledBackSheaf reducedPoint)).symm
        (toPushforwardPulledBack reducedPoint)) := by
  rw [pulledBackSheaf_isIso_iff]
  intro h
  obtain ⟨z⟩ : Nonempty (PrimeSpectrum ℚ) := inferInstance
  let S := Spec (CommRingCat.of (DualNumber ℚ))
  let e : Γ(S, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℚ))).inv DualNumber.eps
  have he : reducedPoint.appTop e = 0 :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom)) DualNumber.eps).symm.trans
        (map_zero (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom)
  have h₀ : S.presheaf.germ ⊤ (reducedPoint z) trivial e = S.presheaf.germ ⊤ _ trivial 0 := by
    refine h z ?_
    rw [map_zero, map_zero]
    exact (Scheme.Hom.germ_stalkMap_apply reducedPoint ⊤ z trivial e).trans
      ((congrArg _ he).trans (map_zero _))
  obtain ⟨V, hV, i, j, hij⟩ := S.presheaf.germ_eq _ _ _ _ _ h₀
  obtain rfl : V = ⊤ := top_le_iff.1 fun y _ => subsingleton_dualNumber.elim (reducedPoint z) y ▸ hV
  have h₁ : e = 0 := (ConcreteCategory.congr_hom (S.presheaf.map_id (op ⊤)) e).symm.trans
    (hij.trans (map_zero _))
  have h₂ := congrArg (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℚ))).hom h₁
  simp only [e, Iso.inv_hom_id_apply, map_zero] at h₂
  simpa using congrArg TrivSqZeroExt.snd h₂

end ClassicalLanglands

end
