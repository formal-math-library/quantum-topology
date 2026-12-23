/-
The construction in Chow's lemma.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# The graph closure in Chow's lemma

An integral scheme `Z`, separated over `S`, is covered by open subschemes `U i`, each immersed in
a separated `S`-scheme `P i`, and the immersions factor on a common non-empty open `U₀` through a
map to a proper `S`-scheme `Q`. The closure `Z'` of the graph of `U₀ ⟶ Q` in `Z ×[S] Q` is proper
over `Z`, is `U₀` over `U₀`, and projects to `Q` by an immersion, which is closed if `Z` is proper.
-/

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- The scheme-theoretic image of a reduced scheme under a quasi-compact morphism is reduced. -/
theorem Scheme.Hom.isReduced_image {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsReduced X] :
    IsReduced f.image := by
  have hU (U : Y.affineOpens) : IsReduced (f.imageι ⁻¹ᵁ (U : Y.Opens)).toScheme := by
    have : IsAffine (f.imageι ⁻¹ᵁ (U : Y.Opens)).toScheme := U.2.preimage f.imageι
    have h : _root_.IsReduced Γ(f.image, f.imageι ⁻¹ᵁ (U : Y.Opens)) :=
      isReduced_of_injective (f.toImage.app (f.imageι ⁻¹ᵁ (U : Y.Opens))).hom
        (f.toImage_app_injective U)
    have : _root_.IsReduced Γ((f.imageι ⁻¹ᵁ (U : Y.Opens)).toScheme, ⊤) :=
      isReduced_of_injective (f.imageι ⁻¹ᵁ (U : Y.Opens)).topIso.hom.hom
        (f.imageι ⁻¹ᵁ (U : Y.Opens)).topIso.commRingCatIsoToRingEquiv.injective
    exact isReduced_of_isAffine_isReduced _
  have hcover : TopologicalSpace.IsOpenCover
      fun U : Y.affineOpens => f.imageι ⁻¹ᵁ (U : Y.Opens) :=
    TopologicalSpace.IsOpenCover.comap (iSup_affineOpens_eq_top Y) f.imageι.base.hom
  have (i : (f.image.openCoverOfIsOpenCover _ hcover).I₀) :
      IsReduced ((f.image.openCoverOfIsOpenCover _ hcover).X i) := hU i
  exact IsReduced.of_openCover _ (f.image.openCoverOfIsOpenCover _ hcover)

/-- The scheme-theoretic image of an integral scheme under a quasi-compact morphism is
integral. -/
theorem Scheme.Hom.isIntegral_image {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsIntegral X] :
    IsIntegral f.image := by
  have := f.isReduced_image
  have : Nonempty f.image := .map (fun x => f.toImage x) inferInstance
  have : IrreducibleSpace f.image := by
    have h := (IrreducibleSpace.isIrreducible_univ X).image f.toImage
      f.toImage.continuous.continuousOn
    rw [Set.image_univ] at h
    have hc := h.closure
    rw [f.toImage.denseRange.closure_eq] at hc
    exact { isPreirreducible_univ := hc.isPreirreducible, toNonempty := ‹_› }
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- A map from a reduced scheme factors through a closed immersion as soon as its restriction
along a dominant map does. -/
theorem exists_comp_eq_of_isDominant {X Y V T : Scheme.{u}} [IsReduced X] (k : X ⟶ V) (c : Y ⟶ V)
    [IsClosedImmersion c] (e : T ⟶ X) [IsDominant e] (a : T ⟶ Y) (h : e ≫ k = a ≫ c) :
    ∃ φ : X ⟶ Y, φ ≫ c = k := by
  let r : pullback k c ⟶ X := pullback.fst k c
  have hfac : pullback.lift e a h ≫ r = e := pullback.lift_fst _ _ _
  have : IsDominant (pullback.lift e a h ≫ r) := by rw [hfac]; infer_instance
  have : IsDominant r := IsDominant.of_comp (pullback.lift e a h) r
  have : IsClosedImmersion r := inferInstanceAs (IsClosedImmersion (pullback.fst k c))
  have : Surjective r :=
    surjective_of_isDominant_of_isClosed_range r r.isClosedEmbedding.isClosed_range
  have := isIso_of_isClosedImmersion_of_surjective r
  refine ⟨inv r ≫ pullback.snd k c, ?_⟩
  rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]

namespace Chow

section

variable {S Z Q : Scheme.{u}} {s : Z ⟶ S} {t : Q ⟶ S} {U₀ : Z.Opens} (j : U₀.toScheme ⟶ Q)
  (hj : j ≫ t = U₀.ι ≫ s)

/-- The graph of `j` in `Z ×[S] Q`. -/
noncomputable abbrev graph : U₀.toScheme ⟶ pullback s t := pullback.lift U₀.ι j hj.symm

/-- The closure of the graph of `j`. -/
noncomputable abbrev total : Scheme.{u} := (graph j hj).image

/-- The projection of the closure of the graph to `Z`. -/
noncomputable def proj : total j hj ⟶ Z := (graph j hj).imageι ≫ pullback.fst s t

/-- The projection of the closure of the graph to `Q`. -/
noncomputable def toTarget : total j hj ⟶ Q := (graph j hj).imageι ≫ pullback.snd s t

/-- The graph lands in its closure over the identity of `U₀`. -/
@[reassoc]
theorem toImage_proj : (graph j hj).toImage ≫ proj j hj = U₀.ι := by
  simp only [proj, Scheme.Hom.toImage_imageι_assoc]
  exact pullback.lift_fst _ _ _

/-- The graph lands in its closure over `j`. -/
@[reassoc]
theorem toImage_toTarget : (graph j hj).toImage ≫ toTarget j hj = j := by
  simp only [toTarget, Scheme.Hom.toImage_imageι_assoc]
  exact pullback.lift_snd _ _ _

/-- The two projections agree over the base. -/
@[reassoc]
theorem proj_comp : proj j hj ≫ s = toTarget j hj ≫ t := by
  simp [proj, toTarget, pullback.condition]

/-- The graph of a map on a quasi-compact open is quasi-compact. -/
theorem quasiCompact_graph [QuasiCompact U₀.ι] [IsSeparated t] :
    QuasiCompact (graph j hj) := by
  have : QuasiCompact (graph j hj ≫ pullback.fst s t) := by
    rw [pullback.lift_fst]; infer_instance
  exact QuasiCompact.of_comp _ (pullback.fst s t)

/-- The closure of the graph is proper over `Z`. -/
theorem isProper_proj [IsProper t] : IsProper (proj j hj) := by
  unfold proj; infer_instance

/-- Over `U₀` the closure of the graph is `U₀`. -/
theorem isIso_proj_restrict [IsSeparated s] [IsSeparated t] [QuasiCompact U₀.ι] [IsIntegral Z]
    [Nonempty U₀.toScheme] : IsIso (proj j hj ∣_ U₀) := by
  have := quasiCompact_graph j hj
  have : IsIntegral U₀.toScheme := isIntegral_of_isOpenImmersion U₀.ι
  have := (graph j hj).isIntegral_image
  let A := proj j hj ⁻¹ᵁ U₀
  have hr : Set.range (graph j hj).toImage ⊆ Set.range A.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show proj j hj ((graph j hj).toImage x) ∈ U₀
    rw [← Scheme.Hom.comp_apply, toImage_proj]
    exact x.2
  let e : U₀.toScheme ⟶ A.toScheme := IsOpenImmersion.lift A.ι (graph j hj).toImage hr
  have he : e ≫ A.ι = (graph j hj).toImage := IsOpenImmersion.lift_fac _ _ _
  have hid : e ≫ (proj j hj ∣_ U₀) = 𝟙 _ := by
    rw [← cancel_mono U₀.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, he,
      toImage_proj, Category.id_comp]
  have : IsDominant (e ≫ A.ι) := by rw [he]; infer_instance
  have : IsDominant e := IsDominant.of_comp_of_isOpenImmersion e A.ι
  refine ⟨e, ?_, hid⟩
  have hsep : IsSeparated (A.ι ≫ toTarget j hj ≫ t) := by unfold toTarget; infer_instance
  refine ext_of_isDominant_of_isSeparated (A.ι ≫ toTarget j hj ≫ t) ?_ e ?_
  · simp only [Category.assoc, Category.id_comp]
    rw [← Category.assoc e, he, toImage_toTarget_assoc, hj, morphismRestrict_ι_assoc, proj_comp]
  · rw [← Category.assoc, hid, Category.id_comp, Category.comp_id]

/-- The immersion of an open of `Z` into a separated scheme, extended over `Q`, cuts out its
preimage in the closure of the graph and makes that preimage closed in an open of `Q`. -/
theorem preimage_eq_and_isClosedImmersion [IsSeparated s] [IsSeparated t] [QuasiCompact U₀.ι]
    [IsIntegral Z] [Nonempty U₀.toScheme] {P : Scheme.{u}} (p : P ⟶ S) [IsSeparated p]
    {U : Z.Opens} (hU : U₀ ≤ U) (g : U.toScheme ⟶ P) [IsImmersion g] (hg : g ≫ p = U.ι ≫ s)
    (q : Q ⟶ P) (hq : q ≫ p = t) (hjq : j ≫ q = Z.homOfLE hU ≫ g) :
    proj j hj ⁻¹ᵁ U = toTarget j hj ⁻¹ᵁ (q ⁻¹ᵁ g.coborderRange) ∧
      IsClosedImmersion (toTarget j hj ∣_ (q ⁻¹ᵁ g.coborderRange)) := by
  have := quasiCompact_graph j hj
  have : IsIntegral U₀.toScheme := isIntegral_of_isOpenImmersion U₀.ι
  have := (graph j hj).isIntegral_image
  let R : Q.Opens := q ⁻¹ᵁ g.coborderRange
  let A := proj j hj ⁻¹ᵁ U
  let B := toTarget j hj ⁻¹ᵁ R
  -- the image of `U₀` lies over `U` and over `R`
  have hA : Set.range (graph j hj).toImage ⊆ Set.range A.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show proj j hj ((graph j hj).toImage x) ∈ U
    rw [← Scheme.Hom.comp_apply, toImage_proj]
    exact hU x.2
  let eA : U₀.toScheme ⟶ A.toScheme := IsOpenImmersion.lift A.ι (graph j hj).toImage hA
  have heA : eA ≫ A.ι = (graph j hj).toImage := IsOpenImmersion.lift_fac _ _ _
  have : IsDominant (eA ≫ A.ι) := by rw [heA]; infer_instance
  have : IsDominant eA := IsDominant.of_comp_of_isOpenImmersion eA A.ι
  have hagree : (proj j hj ∣_ U) ≫ g = A.ι ≫ toTarget j hj ≫ q := by
    refine ext_of_isDominant_of_isSeparated p ?_ eA ?_
    · simp only [Category.assoc, hg, hq, morphismRestrict_ι_assoc, proj_comp, A]
    · rw [← Category.assoc eA A.ι, heA, toImage_toTarget_assoc, hjq, ← Category.assoc]
      congr 1
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, heA,
        toImage_proj, Scheme.homOfLE_ι]
  have hAB : A ≤ B := by
    intro x hx
    show q (toTarget j hj x) ∈ g.coborderRange
    have h : g ((proj j hj ∣_ U) ⟨x, hx⟩) = q (toTarget j hj x) :=
      congrArg (fun f : A.toScheme ⟶ P => f ⟨x, hx⟩) hagree
    exact h ▸ subset_coborder ⟨_, rfl⟩
  -- on `B` the projection to `Z` factors through `U`
  let c : U.toScheme ⟶ g.coborderRange.toScheme := g.liftCoborder
  let k : B.toScheme ⟶ g.coborderRange.toScheme :=
    (toTarget j hj ∣_ R) ≫ (q ∣_ g.coborderRange)
  have hk : k ≫ g.coborderRange.ι = B.ι ≫ toTarget j hj ≫ q := by
    simp only [k, Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, R, B]
  have hB : Set.range (graph j hj).toImage ⊆ Set.range B.ι := by
    refine hA.trans ?_
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact SetLike.coe_subset_coe.mpr hAB
  let eB : U₀.toScheme ⟶ B.toScheme := IsOpenImmersion.lift B.ι (graph j hj).toImage hB
  have heB : eB ≫ B.ι = (graph j hj).toImage := IsOpenImmersion.lift_fac _ _ _
  have : IsDominant (eB ≫ B.ι) := by rw [heB]; infer_instance
  have : IsDominant eB := IsDominant.of_comp_of_isOpenImmersion eB B.ι
  have hek : eB ≫ k = Z.homOfLE hU ≫ c := by
    rw [← cancel_mono g.coborderRange.ι, Category.assoc, hk, ← Category.assoc, heB,
      toImage_toTarget_assoc, hjq, Category.assoc, Scheme.Hom.liftCoborder_ι]
  obtain ⟨φ, hφ⟩ := exists_comp_eq_of_isDominant k c eB (Z.homOfLE hU) hek
  have hφU : φ ≫ U.ι = B.ι ≫ proj j hj := by
    refine ext_of_isDominant_of_isSeparated s ?_ eB ?_
    · rw [Category.assoc, ← hg, ← g.liftCoborder_ι, Category.assoc, ← Category.assoc,
        show φ ≫ g.liftCoborder = k from hφ, ← Category.assoc, hk]
      simp only [Category.assoc, hq, proj_comp]
    · rw [← Category.assoc eB B.ι, heB, toImage_proj, ← Category.assoc]
      have : eB ≫ φ = Z.homOfLE hU := by
        rw [← cancel_mono c, Category.assoc, hφ, hek]
      rw [this, Scheme.homOfLE_ι]
  refine ⟨le_antisymm hAB fun x hx => ?_, ?_⟩
  · show proj j hj x ∈ U
    have h : U.ι (φ ⟨x, hx⟩) = proj j hj x :=
      congrArg (fun f : B.toScheme ⟶ Z => f ⟨x, hx⟩) hφU
    rw [← h]
    exact (φ ⟨x, hx⟩).2
  -- `B` is closed in the part of `R` over the closed subscheme `U` of the open
  · show IsClosedImmersion (toTarget j hj ∣_ R)
    let O : (pullback s t).Opens := pullback.snd s t ⁻¹ᵁ R
    let C := pullback c (q ∣_ g.coborderRange)
    let σ₀ : C ⟶ pullback s t :=
      pullback.lift (pullback.fst c (q ∣_ g.coborderRange) ≫ U.ι)
        (pullback.snd c (q ∣_ g.coborderRange) ≫ R.ι) (by
          rw [Category.assoc, Category.assoc, ← hg, ← g.liftCoborder_ι_assoc,
            pullback.condition_assoc, morphismRestrict_ι_assoc, hq])
    have hσ₀ : Set.range σ₀ ⊆ Set.range O.ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      show pullback.snd s t (σ₀ y) ∈ R
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
      exact (pullback.snd c (q ∣_ g.coborderRange) y).2
    let σ : C ⟶ O.toScheme := IsOpenImmersion.lift O.ι σ₀ hσ₀
    have hσ : σ ≫ (pullback.snd s t ∣_ R) = pullback.snd c (q ∣_ g.coborderRange) := by
      rw [← cancel_mono R.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        IsOpenImmersion.lift_fac, pullback.lift_snd]
    have : IsClosedImmersion (σ ≫ (pullback.snd s t ∣_ R)) := by rw [hσ]; infer_instance
    have : IsClosedImmersion σ := IsClosedImmersion.of_comp σ (pullback.snd s t ∣_ R)
    let ψ : B.toScheme ⟶ C := pullback.lift φ (toTarget j hj ∣_ R) hφ
    let ρ : B.toScheme ⟶ O.toScheme := (graph j hj).imageι ∣_ O
    have hρι : ρ ≫ O.ι = B.ι ≫ (graph j hj).imageι := morphismRestrict_ι _ _
    have : IsClosedImmersion ρ := MorphismProperty.of_isPullback
      (P := @IsClosedImmersion) (isPullback_morphismRestrict (graph j hj).imageι O).flip
      inferInstance
    have hψ : ψ ≫ σ = ρ := by
      rw [← cancel_mono O.ι, Category.assoc, IsOpenImmersion.lift_fac, hρι]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hφU, Category.assoc]
        rfl
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, morphismRestrict_ι,
          Category.assoc]
        rfl
    have : IsClosedImmersion (ψ ≫ σ) := by rw [hψ]; infer_instance
    have : IsClosedImmersion ψ := IsClosedImmersion.of_comp ψ σ
    rw [show (toTarget j hj ∣_ R) = ψ ≫ pullback.snd c (q ∣_ g.coborderRange) from
      (pullback.lift_snd _ _ _).symm]
    infer_instance

end

/-- **Chow's construction.** An integral scheme `Z`, separated over `S`, is covered by opens
`U i` with immersions `g i` into separated `S`-schemes `P i`; on a non-empty open `U₀` inside all
of them the immersions come from one map to a proper `S`-scheme `Q`. Then some integral scheme is
proper over `Z`, isomorphic to it over `U₀`, and immersed in `Q` compatibly over `S`; the
immersion is closed if `Z` is proper over `S`. -/
theorem exists_proper_isImmersion {S Z Q : Scheme.{u}} (s : Z ⟶ S) [IsSeparated s] [IsIntegral Z]
    (t : Q ⟶ S) [IsProper t] {ι : Type*} (U : ι → Z.Opens) (hcover : ⨆ i, U i = ⊤)
    (P : ι → Scheme.{u}) (p : ∀ i, P i ⟶ S) [∀ i, IsSeparated (p i)]
    (g : ∀ i, (U i).toScheme ⟶ P i) [∀ i, IsImmersion (g i)]
    (hg : ∀ i, g i ≫ p i = (U i).ι ≫ s) (q : ∀ i, Q ⟶ P i) (hq : ∀ i, q i ≫ p i = t)
    (U₀ : Z.Opens) (hU₀ : ∀ i, U₀ ≤ U i) [Nonempty U₀.toScheme] [QuasiCompact U₀.ι]
    (j : U₀.toScheme ⟶ Q) (hj : j ≫ t = U₀.ι ≫ s)
    (hjq : ∀ i, j ≫ q i = Z.homOfLE (hU₀ i) ≫ g i) :
    ∃ (Z' : Scheme.{u}) (π : Z' ⟶ Z) (h : Z' ⟶ Q), IsIntegral Z' ∧ IsProper π ∧
      π ≫ s = h ≫ t ∧ IsImmersion h ∧ IsIso (π ∣_ U₀) ∧ (IsProper s → IsClosedImmersion h) := by
  have := quasiCompact_graph j hj
  have : IsIntegral U₀.toScheme := isIntegral_of_isOpenImmersion U₀.ι
  let R : ι → Q.Opens := fun i => q i ⁻¹ᵁ (g i).coborderRange
  have hpiece (i : ι) := preimage_eq_and_isClosedImmersion j hj (p i) (hU₀ i) (g i) (hg i)
    (q i) (hq i) (hjq i)
  have htop : toTarget j hj ⁻¹ᵁ (⨆ i, R i) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (hcover.ge (Set.mem_univ (proj j hj x)) : proj j hj x ∈ ⨆ i, U i)
    have hx : x ∈ toTarget j hj ⁻¹ᵁ R i := (hpiece i).1 ▸ hi
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hx⟩
  have himm : IsImmersion (toTarget j hj) := by
    have hclosed : IsClosedImmersion (toTarget j hj ∣_ ⨆ i, R i) := by
      refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
        (fun i => (⨆ i, R i).ι ⁻¹ᵁ R i) ?_ fun i => ?_
      · rw [← Scheme.Hom.preimage_iSup, Scheme.Opens.ι_preimage_self]
      · rw [MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion)
          (morphismRestrictRestrict (toTarget j hj) _ _)]
        rw [show (⨆ i, R i).ι ''ᵁ (⨆ i, R i).ι ⁻¹ᵁ R i = R i by
          rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
          exact inf_eq_right.mpr (le_iSup R i)]
        exact (hpiece i).2
    have : MorphismProperty.RespectsIso @IsImmersion :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : IsImmersion ((toTarget j hj ∣_ ⨆ i, R i) ≫ (⨆ i, R i).ι) := inferInstance
    rwa [morphismRestrict_ι, htop, ← Scheme.topIso_hom,
      MorphismProperty.cancel_left_of_respectsIso (P := @IsImmersion)] at this
  refine ⟨total j hj, proj j hj, toTarget j hj, (graph j hj).isIntegral_image,
    isProper_proj j hj, proj_comp j hj, himm, isIso_proj_restrict j hj, fun hs => ?_⟩
  have := isProper_proj j hj
  have : IsProper (toTarget j hj ≫ t) := by rw [← proj_comp]; infer_instance
  have : IsProper (toTarget j hj) := IsProper.of_comp _ t
  exact IsClosedImmersion.of_isPreimmersion _ (toTarget j hj).isClosedMap.isClosed_range

end Chow

end AlgebraicGeometry
