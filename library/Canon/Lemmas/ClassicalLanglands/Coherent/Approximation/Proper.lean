/-
Properness descends to a finitely generated subring.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.Separated
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.SubringDiagram
import Canon.Lemmas.ClassicalLanglands.Coherent.Chow.Existence
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Properness descends

Over the finitely generated subrings of a ring, a separated scheme of finite type whose base
change to the ring is proper becomes proper at some stage. By Chow's lemma it is covered by
finitely many schemes immersed in proper ones; these immersions are closed over the ring, hence
closed at some stage.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace GLCoherent

/-- A Noetherian scheme is covered by finitely many integral closed subschemes. -/
theorem exists_integral_cover (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] :
    ∃ (ι : Type u) (_ : Finite ι) (Z : ι → Scheme.{u}) (z : ∀ k, Z k ⟶ X),
      (∀ k, IsIntegral (Z k)) ∧ (∀ k, IsClosedImmersion (z k)) ∧
        ∀ x : X, ∃ k, x ∈ Set.range (z k) := by
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  let η (k : irreducibleComponents X) : X := (IsIrreducible.genericPoint k.2.1)
  refine ⟨irreducibleComponents X, hfin.to_subtype, fun k => (X.fromSpecResidueField (η k)).image,
    fun k => (X.fromSpecResidueField (η k)).imageι, fun k => ?_, fun k => inferInstance,
    fun x => ?_⟩
  · let g := X.fromSpecResidueField (η k)
    have : QuasiCompact g := inferInstance
    have : IrreducibleSpace g.image := by
      rw [irreducibleSpace_def]
      have h0 := (IrreducibleSpace.isIrreducible_univ _).image g.toImage
        g.toImage.continuous.continuousOn
      rw [Set.image_univ] at h0
      have := h0.closure
      rwa [g.toImage.denseRange.closure_eq] at this
    have : IsReduced g.image := by
      have : ∀ U : X.affineOpens, IsReduced (g.imageι ⁻¹ᵁ U.1).toScheme := fun U => by
        have : IsAffine (g.imageι ⁻¹ᵁ U.1).toScheme := U.2.preimage g.imageι
        have h1 : _root_.IsReduced Γ(g.image, g.imageι ⁻¹ᵁ U.1) :=
          isReduced_of_injective _ (g.toImage_app_injective U)
        have : _root_.IsReduced Γ((g.imageι ⁻¹ᵁ U.1).toScheme, ⊤) :=
          isReduced_of_injective (g.imageι ⁻¹ᵁ U.1).topIso.hom.hom
            (g.imageι ⁻¹ᵁ U.1).topIso.commRingCatIsoToRingEquiv.injective
        exact isReduced_of_isAffine_isReduced _
      have hcov : IsOpenCover fun U : X.affineOpens => g.imageι ⁻¹ᵁ U.1 :=
        X.isBasis_affineOpens.isOpenCover.comap g.imageι.base.hom
      have : ∀ i, IsReduced ((g.image.openCoverOfIsOpenCover _ hcov).X i) := this
      exact IsReduced.of_openCover _ (g.image.openCoverOfIsOpenCover _ hcov)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · obtain ⟨K, hK, hxK⟩ : ∃ K ∈ irreducibleComponents X, x ∈ K :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
        mem_irreducibleComponent⟩
    refine ⟨⟨K, hK⟩, ?_⟩
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField]
    rw [(IsIrreducible.isGenericPoint_genericPoint_closure hK.1).def,
      (isClosed_of_mem_irreducibleComponents K hK).closure_eq]
    exact hxK

set_option backward.isDefEq.respectTransparency false in
/-- A morphism covered by finitely many universally closed ones is universally closed. -/
theorem universallyClosed_of_finite_cover {X S : Scheme.{u}} (f : X ⟶ S) {ι : Type*} [Finite ι]
    (Z : ι → Scheme.{u}) (z : ∀ k, Z k ⟶ X) (hz : ∀ x : X, ∃ k, x ∈ Set.range (z k))
    [∀ k, UniversallyClosed (z k ≫ f)] : UniversallyClosed f := by
  refine ⟨MorphismProperty.universally_mk' _ _ fun {T} t _ => ?_⟩
  intro C hC
  let a (k : ι) : pullback t (z k ≫ f) ⟶ pullback t f :=
    pullback.map _ _ _ _ (𝟙 _) (z k) (𝟙 _) (by simp) (by simp)
  have : pullback.fst t f '' C = ⋃ k, pullback.fst t (z k ≫ f) '' (a k ⁻¹' C) := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, w, hw⟩ := hz (pullback.snd t f x)
      have sq : IsPullback (a k) (pullback.snd t (z k ≫ f)) (pullback.snd t f) (z k) :=
        IsPullback.of_right (by simpa [a] using IsPullback.of_hasPullback t (z k ≫ f))
          (by simp [a]) (IsPullback.of_hasPullback t f)
      obtain ⟨v, rfl⟩ := (range_of_isPullback sq).ge ⟨w, hw⟩
      have : a k ≫ pullback.fst t f = pullback.fst t (z k ≫ f) := by simp [a]
      exact ⟨k, v, hx, (congr($this v)).symm⟩
    · rintro ⟨k, v, hv, rfl⟩
      have : a k ≫ pullback.fst t f = pullback.fst t (z k ≫ f) := by simp [a]
      exact ⟨a k v, hv, congr($this v)⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun k =>
    (pullback.fst t (z k ≫ f)).isClosedMap _ (hC.preimage (a k).continuous)

set_option backward.isDefEq.respectTransparency false in
/-- A separated scheme of finite type over a finitely generated subring of `A` that becomes proper
over `A` becomes proper over a larger finitely generated subring. -/
theorem exists_stage_isProper {A : CommRingCat.{u}} {S : (FGSubalgebra A)ᵒᵖ} {P X : Scheme.{u}}
    (p : P ⟶ (subringDiagram A).obj S) [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    {f : X ⟶ (subringCone A).pt} {ψ : X ⟶ P} (sq : IsPullback f ψ ((subringCone A).π.app S) p)
    [IsProper f] :
    ∃ (T : (FGSubalgebra A)ᵒᵖ) (h : T ⟶ S),
      IsProper (pullback.fst ((subringDiagram A).map h) p) := by
  classical
  have : IsLocallyNoetherian ((subringDiagram A).obj S) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of S.unop.1)))
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have : AlgebraicGeometry.IsNoetherian P := ⟨⟩
  obtain ⟨ι, _, Z, z, hint, hcl, hcov⟩ := exists_integral_cover P
  have : ∀ k, IsSeparated (z k ≫ p) := fun k => inferInstance
  choose Q t Z' π g U hC ht hU hint' hπ hsurj hiso hcomp himm hqc hclosed using fun k =>
    exists_chow (A := S.unop.1) (z k ≫ p) (fun _ _ => True) (fun _ => trivial)
      (fun _ _ _ _ _ _ => trivial)
  -- each immersion is closed over `A`
  have hclA (k : ι) : IsClosed
      (pullback.snd ((subringCone A).π.app S) (t k) ⁻¹' Set.range (g k)) := by
    let v := π k ≫ z k
    let g' : pullback ((subringCone A).π.app S) (v ≫ p) ⟶
        pullback ((subringCone A).π.app S) (t k) :=
      pullback.map _ _ _ _ (𝟙 _) (g k) (𝟙 _) (by simp) (by simp [v, ← hcomp k])
    have sg : IsPullback g' (pullback.snd _ _) (pullback.snd _ _) (g k) :=
      IsPullback.of_right
        (by simpa [g', v, ← hcomp k] using IsPullback.of_hasPullback _ (v ≫ p))
        (by simp [g']) (IsPullback.of_hasPullback _ _)
    have : IsProper (pullback.fst ((subringCone A).π.app S) (v ≫ p)) := by
      have sv : IsPullback (sq.lift (pullback.fst ((subringCone A).π.app S) (v ≫ p)) (pullback.snd ((subringCone A).π.app S) (v ≫ p) ≫ v)
          (by simp [pullback.condition])) (pullback.snd ((subringCone A).π.app S) (v ≫ p)) ψ v :=
        IsPullback.of_right (by simpa using IsPullback.of_hasPullback _ (v ≫ p))
          (by simp) sq
      have : IsProper v := inferInstance
      have : IsProper (sq.lift (pullback.fst ((subringCone A).π.app S) (v ≫ p)) (pullback.snd ((subringCone A).π.app S) (v ≫ p) ≫ v)
          (by simp [pullback.condition])) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sv.flip ‹_›
      rw [← sq.lift_fst (pullback.fst ((subringCone A).π.app S) (v ≫ p)) (pullback.snd ((subringCone A).π.app S) (v ≫ p) ≫ v)
        (by simp [pullback.condition])]
      infer_instance
    have : IsProper (g' ≫ pullback.fst ((subringCone A).π.app S) (t k)) := by
      simpa [g'] using this
    have : IsProper g' := IsProper.of_comp g' (pullback.fst ((subringCone A).π.app S) (t k))
    rw [← range_of_isPullback sg]
    exact g'.isClosedMap.isClosed_range
  have (k : ι) : CompactSpace (Q k) := QuasiCompact.compactSpace_of_compactSpace (t k)
  have (k : ι) : QuasiSeparatedSpace (Q k) := quasiSeparatedSpace_of_quasiSeparated (t k)
  have (k : ι) : CompactSpace (Z' k) :=
    have : QuasiCompact (g k ≫ t k) := inferInstance
    QuasiCompact.compactSpace_of_compactSpace (g k ≫ t k)
  choose T h hT using fun k => exists_stage_isClosedImmersion (subringDiagram A) (subringCone A)
    (isLimitSubringCone A) (π k ≫ z k ≫ p) (t k) (g k) (hcomp k).symm (hclA k)
  have := Fintype.ofFinite ι
  obtain ⟨R, hR⟩ := IsCofiltered.inf_objs_exists (insert S (Finset.univ.image T))
  let r : R ⟶ S := (hR (Finset.mem_insert_self _ _)).some
  refine ⟨R, r, ?_⟩
  let pR := pullback.fst ((subringDiagram A).map r) p
  let a (k : ι) : pullback ((subringDiagram A).map r) (π k ≫ z k ≫ p) ⟶
      pullback ((subringDiagram A).map r) p :=
    pullback.map _ _ _ _ (𝟙 _) (π k ≫ z k) (𝟙 _) (by simp) (by simp)
  have hproper (k : ι) : IsProper (a k ≫ pR) := by
    let hk : R ⟶ T k := (hR (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ k)))).some
    have hr : hk ≫ h k = r := Subsingleton.elim _ _
    let b := pullback.map ((subringDiagram A).map r) (π k ≫ z k ≫ p)
      ((subringDiagram A).map r) (t k) (𝟙 _) (g k) (𝟙 _) (by simp) (by simp [hcomp k])
    have : IsClosedImmersion b := by
      let u₁ : pullback ((subringDiagram A).map r) (π k ≫ z k ≫ p) ⟶
          pullback ((subringDiagram A).map (h k)) (π k ≫ z k ≫ p) :=
        pullback.lift (pullback.fst _ _ ≫ (subringDiagram A).map hk) (pullback.snd _ _)
          (by rw [Category.assoc, ← Functor.map_comp, hr, pullback.condition])
      let u₂ : pullback ((subringDiagram A).map r) (t k) ⟶
          pullback ((subringDiagram A).map (h k)) (t k) :=
        pullback.lift (pullback.fst _ _ ≫ (subringDiagram A).map hk) (pullback.snd _ _)
          (by rw [Category.assoc, ← Functor.map_comp, hr, pullback.condition])
      let b₀ := pullback.map ((subringDiagram A).map (h k)) (π k ≫ z k ≫ p)
        ((subringDiagram A).map (h k)) (t k) (𝟙 _) (g k) (𝟙 _) (by simp) (by simp [hcomp k])
      have s₁ : IsPullback b (pullback.snd _ _) (pullback.snd _ _) (g k) :=
        IsPullback.of_right (by simpa [b, hcomp k] using IsPullback.of_hasPullback _ (π k ≫ z k ≫ p))
          (by simp [b]) (IsPullback.of_hasPullback _ _)
      have s₀ : IsPullback b₀ (pullback.snd _ _) (pullback.snd _ _) (g k) :=
        IsPullback.of_right
          (by simpa [b₀, hcomp k] using IsPullback.of_hasPullback _ (π k ≫ z k ≫ p))
          (by simp [b₀]) (IsPullback.of_hasPullback _ _)
      have s₂ : IsPullback b u₁ u₂ b₀ :=
        IsPullback.of_bot (by simpa [u₁, u₂] using s₁)
          (by apply pullback.hom_ext <;> simp [b, b₀, u₁, u₂]) s₀
      exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
        s₂.flip (hT k)
    have : a k ≫ pR = b ≫ pullback.fst _ (t k) := by simp [a, b, pR]
    rw [this]
    infer_instance
  have hcovR : ∀ x : ↥(pullback ((subringDiagram A).map r) p), ∃ k, x ∈ Set.range (a k) := by
    intro x
    obtain ⟨k, y, hy⟩ := hcov (pullback.snd _ p x)
    obtain ⟨y', rfl⟩ := (hsurj k).surj y
    have sa : IsPullback (a k) (pullback.snd _ _) (pullback.snd ((subringDiagram A).map r) p)
        (π k ≫ z k) :=
      IsPullback.of_right (by simpa [a] using IsPullback.of_hasPullback _ (π k ≫ z k ≫ p))
        (by simp [a]) (IsPullback.of_hasPullback _ _)
    exact ⟨k, (range_of_isPullback sa).ge ⟨y', by simpa using hy⟩⟩
  have (k : ι) : UniversallyClosed (a k ≫ pR) := (hproper k).toUniversallyClosed
  have : UniversallyClosed pR := universallyClosed_of_finite_cover pR _ a hcovR
  exact { }

end GLCoherent
