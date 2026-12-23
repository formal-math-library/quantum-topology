import Canon.AlgebraicGeometry.DeRham.Comparison.Sanity
import Canon.AlgebraicGeometry.EtaleCohomology.LAdic.Sanity
import Canon.AlgebraicGeometry.Variety.GoodReduction
import Canon.Lemmas.ComplementaryLemmas.DeRham.DegreeZero
import Canon.Lemmas.ComplementaryLemmas.DeRham.Existence
import Canon.Lemmas.ComplementaryLemmas.EtaleAction.FieldExtension
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of K)}

/-- An integral model exhibits `f` as its generic fibre: `f = e⁻¹ ≫ pullback.snd`. -/
private lemma IntegralModel.eq_inv_comp_snd (𝒳 : IntegralModel R f) :
    f = 𝒳.genericFiberIso.inv ≫ pullback.snd _ _ := by
  rw [← 𝒳.genericFiberIso_hom_comp, Iso.inv_hom_id_assoc]

/-- A `K`-scheme with an integral model is proper over `K` (the generic fibre of a proper
`R`-scheme is proper). -/
theorem IntegralModel.isProper_of_integralModel (𝒳 : IntegralModel R f) : IsProper f := by
  have := 𝒳.isProper
  rw [𝒳.eq_inv_comp_snd]
  infer_instance

/-- A nonempty `K`-scheme has no empty integral model (the generic fibre maps into `𝒳`). -/
theorem IntegralModel.nonempty_model [Nonempty X] (𝒳 : IntegralModel R f) :
    Nonempty 𝒳.model :=
  ⟨(pullback.fst 𝒳.hom _).base (𝒳.genericFiberIso.inv.base (Classical.arbitrary X))⟩

/-- A `K`-scheme isomorphic to `Spec K` (a `K`-point) has good reduction over any `R`: `Spec R`
is a smooth proper model. -/
theorem hasGoodReduction_of_isIso (R : Type u) [CommRing R] [Algebra R K] [IsIso f] :
    HasGoodReduction R f :=
  ⟨{ model := Spec (.of R)
     hom := 𝟙 _
     isProper := inferInstance
     genericFiberIso := asIso (pullback.snd (𝟙 _) _) ≪≫ (asIso f).symm
     genericFiberIso_hom_comp := by simp }, inferInstance⟩

/-- A `K`-scheme with good reduction is smooth and proper over `K`. -/
theorem HasGoodReduction.smooth_isProper (h : HasGoodReduction R f) : Smooth f ∧ IsProper f := by
  obtain ⟨𝒳, h𝒳⟩ := h
  refine ⟨?_, 𝒳.isProper_of_integralModel⟩
  rw [𝒳.eq_inv_comp_snd]
  infer_instance

/-- Poonen, Definition 3.5.77: over a local ring `R`, good reduction yields a model whose special
fibre `𝒳 ×_R Spec κ` is smooth and proper over the residue field `κ`. -/
theorem HasGoodReduction.exists_smooth_specialFiber [IsLocalRing R] (h : HasGoodReduction R f) :
    ∃ 𝒳 : IntegralModel R f,
      Smooth (pullback.snd 𝒳.hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) ∧
      IsProper (pullback.snd 𝒳.hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) := by
  obtain ⟨𝒳, h𝒳⟩ := h
  have := 𝒳.isProper
  exact ⟨𝒳, inferInstance, inferInstance⟩

/-- `Spec K` (and any `K`-scheme isomorphic to it) has potentially good reduction. -/
theorem hasPotentiallyGoodReduction_of_isIso [IsIso f] : HasPotentiallyGoodReduction R f :=
  ⟨⊥, inferInstance, hasGoodReduction_of_isIso _⟩

/-- Potentially good reduction makes `X` smooth and proper after a FINITE extension `L ⊆ K̄`. -/
theorem HasPotentiallyGoodReduction.exists_finite_smooth (h : HasPotentiallyGoodReduction R f) :
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) ∧
      IsProper (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L)))) := by
  obtain ⟨L, hL, hg⟩ := h
  exact ⟨L, hL, hg.smooth_isProper⟩

namespace DeRhamEtaleCohomology

open Module Opposite ComplementaryLemmas

attribute [local instance] HasDerivedCategory.standard

variable (p : ℕ) [Fact p.Prime]

section General

variable [IsProper f] [Smooth f]

/-- Every proper smooth variety has the cohomologies. -/
theorem nonempty : Nonempty (DeRhamEtaleCohomology p f) := by
  let D := DeRham.deRhamComplex f
  exact ⟨{
    deRhamComplex := D
    deRham := fun m ↦ .of K (D.cohomology m)
    deRhamEquiv := fun m ↦ .refl K _
    hodgeFil := fun m i ↦ D.hodgeFiltration i.toNat m
    map_hodgeFil := fun m i ↦ Submodule.map_id _
    etale := fun m ↦ .of (EtaleAction.galoisRep f p m)
    etaleIso := fun m ↦ Iso.refl _ }⟩

variable {p} (H : DeRhamEtaleCohomology p f)

/-- **The filtered de Rham cohomology depends only on the variety** and not on the choice of the de
Rham complex. -/
theorem exists_linearEquiv (H' : DeRhamEtaleCohomology p f) (m : ℕ) :
    ∃ e : H.deRham m ≃ₗ[K] H'.deRham m, ∀ i,
      (H.hodgeFil m i).map e.toLinearMap = H'.hodgeFil m i := by
  obtain ⟨e, he⟩ := DeRham.exists_linearEquiv H.deRhamComplex H'.deRhamComplex m
  refine ⟨(H.deRhamEquiv m).trans (e.trans (H'.deRhamEquiv m).symm), fun i ↦ ?_⟩
  have h : (H'.hodgeFil m i).map (H'.deRhamEquiv m).toLinearMap =
      ((H.hodgeFil m i).map (H.deRhamEquiv m).toLinearMap).map e.toLinearMap := by
    rw [H.map_hodgeFil, H'.map_hodgeFil, he]
  refine Submodule.map_injective_of_injective (H'.deRhamEquiv m).injective (Eq.trans ?_ h.symm)
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext x
  simp

/-- The étale cohomology with its Galois action depends only on the variety. -/
theorem nonempty_etale_iso (H' : DeRhamEtaleCohomology p f) (m : ℕ) :
    Nonempty (H.etale m ≅ H'.etale m) :=
  ⟨H.etaleIso m ≪≫ (H'.etaleIso m).symm⟩

/-- The Hodge filtration is decreasing. -/
theorem antitone_hodgeFil (m : ℕ) : Antitone (H.hodgeFil m) := fun i j h ↦ by
  rw [← Submodule.map_le_map_iff_of_injective (H.deRhamEquiv m).injective, H.map_hodgeFil,
    H.map_hodgeFil]
  exact H.deRhamComplex.hodgeFiltration_antitone m (Int.toNat_le_toNat h)

/-- The Hodge filtration of `H^m_dR(X)` is everything in degrees `i ≤ 0` and zero in degrees
`i > m`. -/
theorem hodgeFil_range (m : ℕ) (i : ℤ) :
    (i ≤ 0 → H.hodgeFil m i = ⊤) ∧ ((m : ℤ) < i → H.hodgeFil m i = ⊥) := by
  have h := Submodule.map_injective_of_injective (H.deRhamEquiv m).injective
  refine ⟨fun hi ↦ h ?_, fun hi ↦ h ?_⟩
  · rw [H.map_hodgeFil, Int.toNat_of_nonpos hi]
    exact (H.deRhamComplex.hodgeFiltration_zero m).trans (by simp)
  · rw [H.map_hodgeFil, Submodule.map_bot]
    exact DeRham.hodgeFiltration_eq_bot H.deRhamComplex (Int.lt_toNat.2 hi)

/-- The empty variety has no de Rham cohomology. -/
theorem subsingleton_deRham [IsEmpty X] (m : ℕ) : Subsingleton (H.deRham m) :=
  have := H.deRhamComplex.subsingleton_cohomology_of_isEmpty m
  (H.deRhamEquiv m).toEquiv.subsingleton

/-- The empty variety has no étale cohomology. -/
theorem subsingleton_etale [IsEmpty X] (m : ℕ) : Subsingleton (H.etale m) := by
  let Y := Scheme.geometricBaseChange f
  have : IsEmpty Y := ⟨fun x ↦ isEmptyElim (EtaleAction.toBase f x)⟩
  have h (n : ℕᵒᵖ) : IsZero ((Y.etaleCohomologyZModPowModule p m).obj n) := by
    have : Subsingleton ((Y.etaleCohomologyZModPowModule p m).obj n) :=
      AddCommGrpCat.subsingleton_of_isZero
        ((Y.etaleCohomology m).map_isZero (Scheme.isZero_sheaf_of_isEmpty _))
    exact ModuleCat.isZero_of_subsingleton _
  have h' : IsZero (Y.etaleCohomologyEllAdic p m) := by
    rw [IsZero.iff_id_eq_zero]
    exact limit.hom_ext fun n ↦ (h n).eq_of_tgt _ _
  have := ModuleCat.subsingleton_of_isZero h'
  have : Subsingleton (Y.etaleCohomologyEllAdicRat p m) :=
    inferInstanceAs (Subsingleton (TensorProduct ℤ_[p] ℚ_[p] (Y.etaleCohomologyEllAdic p m)))
  exact ((forget _).mapIso (H.etaleIso m)).toEquiv.subsingleton

end General

section FieldExtension

open EtaleAction

variable (K) (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

instance : IsFinite (specStructureMap K L) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)

instance : Etale (specStructureMap K L) :=
  HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)

variable {p} (H : DeRhamEtaleCohomology p (specStructureMap K L))

/-- For a finite separable extension `L` of `K`, the de Rham cohomology of `Spec L` in degree zero
has dimension `[L : K]`. -/
theorem finrank_deRham_zero : finrank K (H.deRham 0) = finrank K L := by
  let := Scheme.sectionsAlgebraOverSpec (specStructureMap K L) ⊤
  have h : CommRingCat.ofHom (algebraMap K Γ(Spec (.of L), ⊤)) ≫ (Scheme.ΓSpecIso (.of L)).hom =
      CommRingCat.ofHom (algebraMap K L) := by
    refine (?_ : ((Scheme.ΓSpecIso (.of K)).inv ≫ (specStructureMap K L).appTop ≫
      (Spec (.of L)).presheaf.map (𝟙 (op ⊤))) ≫ (Scheme.ΓSpecIso (.of L)).hom = _)
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  let e : Γ(Spec (.of L), ⊤) ≃ₐ[K] L :=
    .ofRingEquiv (f := (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv)
      (ConcreteCategory.congr_hom h)
  obtain ⟨e'⟩ := DeRham.nonempty_cohomology_zero_equiv H.deRhamComplex
  exact ((H.deRhamEquiv 0).trans (e'.trans e.toLinearEquiv)).finrank_eq

/-- The Galois group acts on the étale cohomology of `Spec L` in degree zero as on the functions on
the embeddings of `L` into `K̄`. -/
theorem nonempty_etale_zero_iso : Nonempty (H.etale 0 ≅ .of (embeddingRep K L p)) :=
  ⟨H.etaleIso 0 ≪≫ Rep.mkIso (galoisRepEquiv K L p)⟩

/-- The étale cohomology of `Spec L` in degree zero has dimension `[L : K]` too. -/
theorem finrank_etale_zero : finrank ℚ_[p] (H.etale 0) = finrank K L := by
  obtain ⟨e⟩ := nonempty_etale_zero_iso K L H
  rw [(Representation.equivOfIso e).toLinearEquiv.finrank_eq]
  exact (Module.finrank_pi _).trans (AlgHom.card K L (AlgebraicClosure K))

end FieldExtension

end DeRhamEtaleCohomology

section ProjectiveLine

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `ℤ[x, y]` by total degree. -/
noncomputable abbrev projectiveLineGrading : ℕ → Submodule ℤ (MvPolynomial (Fin 2) ℤ) :=
  homogeneousSubmodule (Fin 2) ℤ

/-- The degree-zero part of `ℤ[x, y]` is the constants: `ℤ → ℤ[x, y]₀` is surjective. -/
theorem projectiveLineGrading_algebraMap_surjective :
    Function.Surjective (algebraMap ℤ (projectiveLineGrading 0)) := by
  rintro ⟨p, hp⟩
  have h0 : p.totalDegree = 0 := (totalDegree_zero_iff_isHomogeneous (p := p)).2 hp
  refine ⟨coeff 0 p, Subtype.ext ?_⟩
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  change _ = p
  conv_rhs => rw [h0]
  simp [SetLike.GradeZero.coe_intCast]

/-- `ℤ[x, y]` is of finite type over its degree-zero part. -/
instance : Algebra.FiniteType (projectiveLineGrading 0) (MvPolynomial (Fin 2) ℤ) :=
  have : IsScalarTower ℤ (projectiveLineGrading 0) (MvPolynomial (Fin 2) ℤ) :=
    ⟨fun n x y ↦ by
      change ((n • x : projectiveLineGrading 0) : MvPolynomial (Fin 2) ℤ) * y = n • ((x : _) * y)
      simp [mul_assoc, SetLike.GradeZero.coe_intCast]⟩
  Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _

/-- The structure morphism `ℙ¹_ℤ = Proj ℤ[x, y] ⟶ Spec ℤ`. -/
noncomputable def projectiveLineToSpecInt : Proj projectiveLineGrading ⟶ Spec (.of ℤ) :=
  Proj.toSpecZero projectiveLineGrading ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℤ (projectiveLineGrading 0)))

/-- `ℙ¹_ℤ` is proper over `Spec ℤ`. -/
instance : IsProper projectiveLineToSpecInt := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℤ (projectiveLineGrading 0)))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.Finite.of_surjective _ projectiveLineGrading_algebraMap_surjective
  unfold projectiveLineToSpecInt
  infer_instance

/-- The projective line `ℙ¹_ℚ = ℙ¹_ℤ ×_{Spec ℤ} Spec ℚ` over `ℚ`. -/
noncomputable def projectiveLineRat :
    pullback projectiveLineToSpecInt (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) ⟶
      Spec (.of ℚ) :=
  pullback.snd _ _

/-- `ℙ¹_ℤ = Proj ℤ[x, y]` is an integral model over `ℤ` of its generic fibre, the projective line
`ℙ¹_ℚ`. -/
noncomputable def projectiveLineIntegralModel : IntegralModel ℤ projectiveLineRat where
  model := Proj projectiveLineGrading
  hom := projectiveLineToSpecInt
  isProper := inferInstance
  genericFiberIso := Iso.refl _
  genericFiberIso_hom_comp := by simp [projectiveLineRat]

end ProjectiveLine

end AlgebraicGeometry
