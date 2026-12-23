/-
Schemes of finite presentation over an affine limit come from a stage: gluing the models.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.Gluing
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.Morphisms

/-!
# Models of schemes over a stage of an affine limit

`HasStageModel D c f` says that `f : X ⟶ c.pt` is the base change of a quasi-compact,
quasi-separated scheme locally of finite presentation over some stage. Models on two opens with
quasi-compact intersection glue, so a quasi-compact quasi-separated `X` has a model as soon as
each of its affine opens has one.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace GLCoherent

set_option backward.isDefEq.respectTransparency false in
/-- Two schemes over `S` with isomorphic opens, cartesian over `S'` on two opens covering `X`,
glue to a scheme over `S` whose base change is `X`. -/
theorem exists_glued_isPullback {X S' S P Q : Scheme.{u}} {f : X ⟶ S'} {π : S' ⟶ S}
    (U V : X.Opens) (hUV : U ⊔ V = ⊤) {p : P ⟶ S} {q : Q ⟶ S} {ψ : U.toScheme ⟶ P}
    {φ : V.toScheme ⟶ Q} [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation q]
    [CompactSpace P] [CompactSpace Q] [QuasiSeparatedSpace P] [QuasiSeparatedSpace Q]
    (sP : IsPullback (U.ι ≫ f) ψ π p) (sQ : IsPullback (V.ι ≫ f) φ π q)
    (WP : P.Opens) (WQ : Q.Opens) (hWP : IsCompact (WP : Set P))
    (eWP : ψ ⁻¹ᵁ WP = U.ι ⁻¹ᵁ V) (eWQ : φ ⁻¹ᵁ WQ = V.ι ⁻¹ᵁ U)
    (e : WP.toScheme ≅ WQ.toScheme) (he : e.hom ≫ WQ.ι ≫ q = WP.ι ≫ p)
    (a : (U ⊓ V : X.Opens).toScheme ⟶ WP.toScheme)
    (haU : a ≫ WP.ι = X.homOfLE inf_le_left ≫ ψ)
    (haV : a ≫ e.hom ≫ WQ.ι = X.homOfLE inf_le_right ≫ φ) :
    ∃ (R : Scheme.{u}) (r : R ⟶ S) (ρ : X ⟶ R), LocallyOfFinitePresentation r ∧
      CompactSpace R ∧ QuasiSeparatedSpace R ∧ IsPullback f ρ π r := by
  have : CompactSpace WP.toScheme := isCompact_iff_compactSpace.mp hWP
  let iP := WP.ι
  let iQ := e.hom ≫ WQ.ι
  have hpq : iP ≫ p = iQ ≫ q := by simp [iP, iQ, he]
  have := isOpenImmersion_pushout_inl iP iQ
  have := isOpenImmersion_pushout_inr iP iQ
  have hrQ : Set.range iQ = (WQ : Set Q) := by
    simp only [iQ, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    rw [Set.range_eq_univ.mpr e.hom.surjective, Set.image_univ, Scheme.Opens.range_ι]
  have hmid : X.homOfLE inf_le_left ≫ ψ ≫ pushout.inl iP iQ =
      X.homOfLE inf_le_right ≫ φ ≫ pushout.inr iP iQ := by
    rw [← reassoc_of% haU, ← reassoc_of% haV, pushout.condition, Category.assoc]
  let gmap (k : Bool) : (cond k U V).toScheme ⟶ pushout iP iQ :=
    match k with
    | true => ψ ≫ pushout.inl iP iQ
    | false => φ ≫ pushout.inr iP iQ
  have hglue (k₁ k₂ : Bool) : pullback.fst (cond k₁ U V).ι (cond k₂ U V).ι ≫ gmap k₁ =
      pullback.snd (cond k₁ U V).ι (cond k₂ U V).ι ≫ gmap k₂ := by
    cases k₁ <;> cases k₂
    · change pullback.fst V.ι V.ι ≫ φ ≫ _ = pullback.snd V.ι V.ι ≫ φ ≫ _
      rw [show pullback.fst V.ι V.ι = pullback.snd V.ι V.ι from
        (cancel_mono V.ι).mp pullback.condition]
    · change pullback.fst V.ι U.ι ≫ φ ≫ _ = pullback.snd V.ι U.ι ≫ ψ ≫ _
      rw [← cancel_epi (isPullback_opens_inf V U).isoPullback.hom,
        IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
      simpa using congr(X.homOfLE (le_of_eq (inf_comm V U)) ≫ $hmid.symm)
    · change pullback.fst U.ι V.ι ≫ ψ ≫ _ = pullback.snd U.ι V.ι ≫ φ ≫ _
      rw [← cancel_epi (isPullback_opens_inf U V).isoPullback.hom,
        IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
      exact hmid
    · change pullback.fst U.ι U.ι ≫ ψ ≫ _ = pullback.snd U.ι U.ι ≫ ψ ≫ _
      rw [show pullback.fst U.ι U.ι = pullback.snd U.ι U.ι from
        (cancel_mono U.ι).mp pullback.condition]
  have hcov : IsOpenCover (fun k : Bool => cond k U V) := by
    rw [IsOpenCover, iSup_bool_eq]; exact hUV
  let ρ : X ⟶ pushout iP iQ := (X.openCoverOfIsOpenCover _ hcov).glueMorphisms gmap hglue
  have hψU : U.ι ≫ ρ = ψ ≫ pushout.inl iP iQ :=
    (X.openCoverOfIsOpenCover _ hcov).ι_glueMorphisms gmap hglue true
  have hψV : V.ι ≫ ρ = φ ≫ pushout.inr iP iQ :=
    (X.openCoverOfIsOpenCover _ hcov).ι_glueMorphisms gmap hglue false
  have preU : ρ ⁻¹ᵁ (pushout.inl iP iQ).opensRange = U := by
    refine le_antisymm (fun x hx => ?_) fun x hx => ⟨ψ ⟨x, hx⟩, (congr($hψU ⟨x, hx⟩)).symm⟩
    by_contra hxU
    have hxV : x ∈ V := (show x ∈ U ⊔ V from hUV ▸ trivial).resolve_left hxU
    have h1 : pushout.inr iP iQ (φ ⟨x, hxV⟩) ∈ Set.range (pushout.inl iP iQ) :=
      (congr($hψV ⟨x, hxV⟩) : ρ x = _) ▸ hx
    rw [pushout_inr_mem_range_inl_iff, hrQ] at h1
    exact hxU (eWQ.le h1)
  have preV : ρ ⁻¹ᵁ (pushout.inr iP iQ).opensRange = V := by
    refine le_antisymm (fun x hx => ?_) fun x hx => ⟨φ ⟨x, hx⟩, (congr($hψV ⟨x, hx⟩)).symm⟩
    by_contra hxV
    have hxU : x ∈ U := (show x ∈ U ⊔ V from hUV ▸ trivial).resolve_right hxV
    obtain ⟨y, hy⟩ := hx
    have h1 : pushout.inl iP iQ (ψ ⟨x, hxU⟩) = pushout.inr iP iQ y :=
      (congr($hψU ⟨x, hxU⟩) : ρ x = _).symm.trans hy.symm
    obtain ⟨z, rfl⟩ := (pushout_inr_mem_range_inl_iff iP iQ y).mp ⟨_, h1⟩
    have h2 : ψ ⟨x, hxU⟩ = iP z := (pushout.inl iP iQ).isOpenEmbedding.injective
      (h1.trans congr($(pushout.condition (f := iP) (g := iQ)) z).symm)
    exact hxV (eWP.le (show ψ ⟨x, hxU⟩ ∈ WP from h2 ▸ z.2))
  have hw : f ≫ π = ρ ≫ pushout.desc p q hpq := by
    refine (X.openCoverOfIsOpenCover _ hcov).hom_ext _ _ fun k => ?_
    cases k
    · change V.ι ≫ f ≫ π = V.ι ≫ ρ ≫ pushout.desc p q hpq
      rw [reassoc_of% hψV, pushout.inr_desc]
      simpa using sQ.w
    · change U.ι ≫ f ≫ π = U.ι ≫ ρ ≫ pushout.desc p q hpq
      rw [reassoc_of% hψU, pushout.inl_desc]
      simpa using sP.w
  refine ⟨_, pushout.desc p q hpq, ρ, locallyOfFinitePresentation_pushout_desc iP iQ p q hpq,
    compactSpace_pushout iP iQ, quasiSeparatedSpace_pushout iP iQ,
    isPullback_of_forall_opens
      (fun k : Bool => cond k (pushout.inl iP iQ).opensRange (pushout.inr iP iQ).opensRange)
      ?_ hw ?_⟩
  · rw [iSup_bool_eq]
    exact Opens.ext (range_pushout_inl_union_inr iP iQ)
  · rintro (_ | _)
    · show IsPullback ((ρ ⁻¹ᵁ (pushout.inr iP iQ).opensRange).ι ≫ f)
        (ρ ∣_ (pushout.inr iP iQ).opensRange) π
        ((pushout.inr iP iQ).opensRange.ι ≫ pushout.desc p q hpq)
      refine sQ.of_iso (X.isoOfEq preV).symm (Iso.refl _) (pushout.inr iP iQ).isoOpensRange
        (Iso.refl _) (by simp) ?_ (by simp) (by simp)
      rw [← cancel_mono (pushout.inr iP iQ).opensRange.ι]
      simp [hψV]
    · show IsPullback ((ρ ⁻¹ᵁ (pushout.inl iP iQ).opensRange).ι ≫ f)
        (ρ ∣_ (pushout.inl iP iQ).opensRange) π
        ((pushout.inl iP iQ).opensRange.ι ≫ pushout.desc p q hpq)
      refine sP.of_iso (X.isoOfEq preU).symm (Iso.refl _) (pushout.inl iP iQ).isoOpensRange
        (Iso.refl _) (by simp) ?_ (by simp) (by simp)
      rw [← cancel_mono (pushout.inl iP iQ).opensRange.ι]
      simp [hψU]

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)

/-- `f : X ⟶ c.pt` is the base change of a quasi-compact, quasi-separated scheme locally of finite
presentation over a stage of the diagram. -/
def HasStageModel {X : Scheme.{u}} (f : X ⟶ c.pt) : Prop :=
  ∃ (i : I) (P : Scheme.{u}) (p : P ⟶ D.obj i) (ψ : X ⟶ P),
    LocallyOfFinitePresentation p ∧ CompactSpace P ∧ QuasiSeparatedSpace P ∧
      IsPullback f ψ (c.π.app i) p

/-- A model at stage `i` of `f : X ⟶ c.pt` together with a model of a quasi-compact open. -/
structure OpenModel {X : Scheme.{u}} (f : X ⟶ c.pt) (W : X.Opens) (i : I) where
  /-- The model. -/
  P : Scheme.{u}
  /-- Its structure map. -/
  p : P ⟶ D.obj i
  /-- The projection to the model. -/
  ψ : X ⟶ P
  /-- The open of the model. -/
  WP : P.Opens
  [locallyOfFinitePresentation : LocallyOfFinitePresentation p]
  [compactSpace : CompactSpace P]
  [quasiSeparatedSpace : QuasiSeparatedSpace P]
  isPullback : IsPullback f ψ (c.π.app i) p
  isCompact : IsCompact (WP : Set P)
  preimage_eq : ψ ⁻¹ᵁ WP = W

variable {D c}

instance {X : Scheme.{u}} {f : X ⟶ c.pt} {W : X.Opens} {i : I} (M : OpenModel D c f W i) :
    LocallyOfFinitePresentation M.p :=
  M.locallyOfFinitePresentation

instance {X : Scheme.{u}} {f : X ⟶ c.pt} {W : X.Opens} {i : I} (M : OpenModel D c f W i) :
    CompactSpace M.P :=
  M.compactSpace

instance {X : Scheme.{u}} {f : X ⟶ c.pt} {W : X.Opens} {i : I} (M : OpenModel D c f W i) :
    QuasiSeparatedSpace M.P :=
  M.quasiSeparatedSpace

/-- The existence of a model does not change along an isomorphism of sources. -/
theorem HasStageModel.of_iso {X Y : Scheme.{u}} {f : X ⟶ c.pt} {g : Y ⟶ c.pt} (e : Y ≅ X)
    (he : e.hom ≫ f = g) (h : HasStageModel D c f) : HasStageModel D c g := by
  obtain ⟨i, P, p, ψ, h1, h2, h3, sq⟩ := h
  exact ⟨i, P, p, e.hom ≫ ψ, h1, h2, h3,
    sq.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [← he]) (by simp) (by simp)
      (by simp)⟩

/-- A model at one stage gives one at every earlier stage, with a map to the first. -/
theorem exists_model_change {i j : I} (h : j ⟶ i) {X P : Scheme.{u}} {f : X ⟶ c.pt} {ψ : X ⟶ P}
    {p : P ⟶ D.obj i} [LocallyOfFinitePresentation p] [CompactSpace P] [QuasiSeparatedSpace P]
    [IsAffineHom (D.map h)] (sq : IsPullback f ψ (c.π.app i) p) :
    ∃ (Q : Scheme.{u}) (q : Q ⟶ D.obj j) (u : Q ⟶ P) (φ : X ⟶ Q),
      LocallyOfFinitePresentation q ∧ CompactSpace Q ∧ QuasiSeparatedSpace Q ∧ IsAffineHom u ∧
        IsPullback q u (D.map h) p ∧ IsPullback f φ (c.π.app j) q ∧ φ ≫ u = ψ := by
  have hu : IsAffineHom (pullback.snd (D.map h) p) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @IsAffineHom) (IsPullback.of_hasPullback (D.map h) p) inferInstance
  exact ⟨_, pullback.fst (D.map h) p, pullback.snd (D.map h) p,
    pullback.lift (f ≫ c.π.app j) ψ (by rw [Category.assoc, c.w, sq.w]),
    inferInstance,
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map h) p),
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (D.map h) p), hu,
    IsPullback.of_hasPullback _ _,
    IsPullback.of_bot (by rw [pullback.lift_snd, c.w]; exact sq) (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback _ _),
    pullback.lift_snd _ _ _⟩

/-- An open model at one stage gives one at every earlier stage. -/
theorem OpenModel.exists_change {X : Scheme.{u}} {f : X ⟶ c.pt} {W : X.Opens} {i j : I}
    (M : OpenModel D c f W i) (h : j ⟶ i) [IsAffineHom (D.map h)] :
    ∃ (N : OpenModel D c f W j) (u : N.P ⟶ M.P) (v : N.WP.toScheme ⟶ M.WP.toScheme),
      N.ψ ≫ u = M.ψ ∧ v ≫ M.WP.ι = N.WP.ι ≫ u ∧
        IsPullback (N.WP.ι ≫ N.p) v (D.map h) (M.WP.ι ≫ M.p) ∧
        IsPullback N.p u (D.map h) M.p := by
  obtain ⟨Q, q, u, φ, _, _, _, _, sQ, sQ', hu⟩ := exists_model_change h M.isPullback
  refine ⟨⟨Q, q, φ, u ⁻¹ᵁ M.WP, sQ', QuasiCompact.isCompact_preimage _ M.WP.isOpen M.isCompact,
    by rw [← Scheme.Hom.comp_preimage, hu, M.preimage_eq]⟩, u, u ∣_ M.WP, hu,
    morphismRestrict_ι _ _, (isPullback_morphismRestrict u M.WP).flip.paste_horiz sQ, sQ⟩

/-- The open of an open model is a model of the open. -/
theorem OpenModel.exists_restrict {X X' : Scheme.{u}} {f : X ⟶ c.pt} {W : X.Opens} {i : I}
    (M : OpenModel D c f W i) (i' : X' ⟶ X) [IsOpenImmersion i'] (hi' : i'.opensRange = W) :
    ∃ a : X' ⟶ M.WP.toScheme, a ≫ M.WP.ι = i' ≫ M.ψ ∧
      IsPullback (i' ≫ f) a (c.π.app i) (M.WP.ι ≫ M.p) := by
  have hr : Set.range (i' ≫ M.ψ) ⊆ Set.range M.WP.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ((hi'.trans M.preimage_eq.symm).le ⟨x, rfl⟩ :)
  exact ⟨IsOpenImmersion.lift M.WP.ι (i' ≫ M.ψ) hr, IsOpenImmersion.lift_fac _ _ _,
    (IsOpenImmersion.isPullback _ i' M.WP.ι M.ψ (IsOpenImmersion.lift_fac _ _ _).symm
      (by simp [M.preimage_eq, hi'])).flip.paste_horiz M.isPullback⟩

variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-compact open of a scheme with a model has, with it, a model at some stage. -/
theorem exists_openModel (hc : IsLimit c) {X : Scheme.{u}} {f : X ⟶ c.pt}
    (hf : HasStageModel D c f) (W : X.Opens) (hW : IsCompact (W : Set X)) :
    ∃ i, Nonempty (OpenModel D c f W i) := by
  obtain ⟨i, P, p, ψ, _, _, _, sq⟩ := hf
  obtain ⟨j, V, hV, hVW⟩ := exists_preimage_eq (baseDiagram D p) (baseCone D c p)
    (isLimitBaseCone D c p hc) (sq.isoPullback.inv ⁻¹ᵁ W)
    (sq.isoPullback.inv.homeomorph.isCompact_preimage.mpr hW)
  have hu : IsAffineHom (pullback.snd (D.map j.hom) p) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @IsAffineHom) (IsPullback.of_hasPullback (D.map j.hom) p) inferInstance
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map j.hom) p)
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.snd (D.map j.hom) p)
  refine ⟨j.left, ⟨⟨_, pullback.fst (D.map j.hom) p,
    pullback.lift (f ≫ c.π.app j.left) ψ (by rw [Category.assoc, c.w, sq.w]), V,
    IsPullback.of_bot (by rw [pullback.lift_snd, c.w]; exact sq) (pullback.lift_fst _ _ _).symm
      (IsPullback.of_hasPullback _ _), hV, ?_⟩⟩⟩
  have heq : pullback.lift (f ≫ c.π.app j.left) ψ (by rw [Category.assoc, c.w, sq.w]) =
      sq.isoPullback.hom ≫ (baseCone D c p).π.app j := by
    apply pullback.hom_ext <;> simp
  rw [heq, Scheme.Hom.comp_preimage, hVW, ← Scheme.Hom.comp_preimage, Iso.hom_inv_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Models on two opens covering `X` with quasi-compact intersection glue to a model of `X`. -/
theorem hasStageModel_of_sup (hc : IsLimit c) {X : Scheme.{u}} (f : X ⟶ c.pt) (U V : X.Opens)
    (hUV : U ⊔ V = ⊤) (hW : IsCompact ((U ⊓ V : X.Opens) : Set X))
    (hU : HasStageModel D c (U.ι ≫ f)) (hV : HasStageModel D c (V.ι ≫ f)) :
    HasStageModel D c f := by
  have rU : (X.homOfLE (inf_le_left : U ⊓ V ≤ U)).opensRange = U.ι ⁻¹ᵁ V := by
    rw [Scheme.opensRange_homOfLE]
    ext ⟨x, hx⟩
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  have rV : (X.homOfLE (inf_le_right : U ⊓ V ≤ V)).opensRange = V.ι ⁻¹ᵁ U := by
    rw [Scheme.opensRange_homOfLE]
    ext ⟨x, hx⟩
    exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  obtain ⟨i₁, ⟨M₁⟩⟩ := exists_openModel hc hU (U.ι ⁻¹ᵁ V)
    (U.ι.isOpenEmbedding.isInducing.isCompact_iff.mpr
      (by rw [Scheme.Hom.coe_preimage, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι,
        Set.inter_comm]; exact hW))
  obtain ⟨i₂, ⟨N₁⟩⟩ := exists_openModel hc hV (V.ι ⁻¹ᵁ U)
    (V.ι.isOpenEmbedding.isInducing.isCompact_iff.mpr
      (by rw [Scheme.Hom.coe_preimage, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι];
          exact hW))
  -- a common stage
  obtain ⟨M, -, -, -, -, -, -⟩ := M₁.exists_change (IsCofiltered.minToLeft i₁ i₂)
  obtain ⟨N, -, -, -, -, -, -⟩ := N₁.exists_change (IsCofiltered.minToRight i₁ i₂)
  obtain ⟨a, ha, sa⟩ := M.exists_restrict (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) rU
  obtain ⟨b, hb, sb⟩ := N.exists_restrict (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) rV
  rw [Scheme.homOfLE_ι_assoc] at sa sb
  have : CompactSpace M.WP.toScheme := isCompact_iff_compactSpace.mp M.isCompact
  have : QuasiSeparatedSpace M.WP.toScheme := quasiSeparatedSpace_of_quasiSeparated M.WP.ι
  -- the identification at a finer stage
  obtain ⟨j, h, g₀, hg₀, hg₀'⟩ := exists_stage_hom D c hc (M.WP.ι ≫ M.p) sa (N.WP.ι ≫ N.p)
    (M.WP.ι ≫ M.p) b (by rw [← sb.w, sa.w])
  obtain ⟨M', uM, vM, hψM, hvM, sM, -⟩ := M.exists_change h
  obtain ⟨N', uN, vN, hψN, hvN, sN, -⟩ := N.exists_change h
  obtain ⟨a', ha', sa'⟩ := M'.exists_restrict (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) rU
  rw [Scheme.homOfLE_ι_assoc] at sa'
  have hab : a' ≫ vM = a := by
    rw [← cancel_mono M.WP.ι, Category.assoc, hvM, reassoc_of% ha', hψM, ha]
  let g : M'.WP.toScheme ⟶ N'.WP.toScheme := sN.lift (M'.WP.ι ≫ M'.p) (sM.isoPullback.hom ≫ g₀)
    (by simp [hg₀, sM.w])
  have hgb : (a' ≫ g) ≫ vN = b := by
    rw [Category.assoc, sN.lift_snd, ← Category.assoc]
    refine Eq.trans ?_ hg₀'
    congr 1
    apply pullback.hom_ext
    · simpa using sa'.w.symm
    · simp [hab]
  have sb' : IsPullback ((U ⊓ V).ι ≫ f) (a' ≫ g) (c.π.app j) (N'.WP.ι ≫ N'.p) :=
    IsPullback.of_bot (by rw [hgb, c.w]; exact sb)
      (by rw [Category.assoc a' g, sN.lift_fst, ← sa'.w]) sN
  have : CompactSpace M'.WP.toScheme := isCompact_iff_compactSpace.mp M'.isCompact
  have : QuasiSeparatedSpace M'.WP.toScheme := quasiSeparatedSpace_of_quasiSeparated M'.WP.ι
  have : CompactSpace N'.WP.toScheme := isCompact_iff_compactSpace.mp N'.isCompact
  have : QuasiSeparatedSpace N'.WP.toScheme := quasiSeparatedSpace_of_quasiSeparated N'.WP.ι
  obtain ⟨b', hb', sb''⟩ := N'.exists_restrict (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) rV
  rw [Scheme.homOfLE_ι_assoc] at sb''
  have hgι : a' ≫ g ≫ N'.WP.ι = X.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ N'.ψ := by
    have : a' ≫ g = b' := by
      refine sN.hom_ext (by rw [← sb'.w, sb''.w]) ?_
      rw [hgb, ← cancel_mono N.WP.ι, hb, Category.assoc, hvN, reassoc_of% hb', hψN]
    rw [reassoc_of% this, hb']
  obtain ⟨l, e, he⟩ := exists_stage_isIso D c hc (M'.WP.ι ≫ M'.p) sa' (N'.WP.ι ≫ N'.p) g
    (sN.lift_fst _ _ _) sb'
  obtain ⟨M'', uM', vM', hψM', hvM', sM', -⟩ := M'.exists_change e
  obtain ⟨N'', uN', vN', hψN', hvN', sN', sN''⟩ := N'.exists_change e
  obtain ⟨a'', ha'', sa''⟩ := M''.exists_restrict (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) rU
  have hab' : a'' ≫ vM' = a' := by
    rw [← cancel_mono M'.WP.ι, Category.assoc, hvM', reassoc_of% ha'', hψM', ha']
  let ε : M''.WP.toScheme ≅ N''.WP.toScheme :=
    sM'.isoPullback ≪≫ @asIso _ _ _ _ _ he ≪≫ sN'.isoPullback.symm
  obtain ⟨R, r, ρ, h1, h2, h3, h4⟩ := exists_glued_isPullback U V hUV M''.isPullback N''.isPullback
    M''.WP N''.WP M''.isCompact M''.preimage_eq N''.preimage_eq ε (by simp [ε]) a'' ha'' (by
      refine sN''.hom_ext ?_ ?_
      · simp [ε, reassoc_of% ha'', ← M''.isPullback.w, ← N''.isPullback.w]
      · simp [ε, ← hvN', reassoc_of% hab', hψN', hgι])
  exact ⟨l, R, r, ρ, h1, h2, h3, h4⟩

/-- A quasi-compact quasi-separated scheme over the limit has a model if all its affine opens
have one. -/
theorem hasStageModel_of_forall_affine (hc : IsLimit c) {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (f : X ⟶ c.pt)
    (h : ∀ U : X.Opens, IsAffineOpen U → HasStageModel D c (U.ι ≫ f)) : HasStageModel D c f := by
  refine HasStageModel.of_iso X.topIso.symm (X := (⊤ : X.Opens).toScheme)
    (f := (⊤ : X.Opens).ι ≫ f) (by simp [← Scheme.topIso_hom]) ?_
  refine compact_open_induction_on (P := fun U => HasStageModel D c (U.ι ≫ f)) ⊤
    isCompact_univ (h ⊥ (isAffineOpen_bot X)) fun S hS U hSU => ?_
  let T : X.Opens := S ⊔ U
  refine hasStageModel_of_sup hc (T.ι ≫ f) (T.ι ⁻¹ᵁ S) (T.ι ⁻¹ᵁ U) ?_ ?_ ?_ ?_
  · rw [← Scheme.Hom.preimage_sup]
    exact Opens.ext (Set.eq_univ_of_forall fun x => x.2)
  · rw [← Scheme.Hom.preimage_inf]
    exact T.ι.isOpenEmbedding.isInducing.isCompact_preimage'
      (hS.inter_of_isOpen U.2.isCompact S.isOpen U.1.isOpen)
      (fun x hx => ⟨⟨x, Or.inl hx.1⟩, rfl⟩)
  · refine HasStageModel.of_iso (f := S.ι ≫ f) (T.ι.isoImage (T.ι ⁻¹ᵁ S) ≪≫ X.isoOfEq
      (?_ : T.ι ''ᵁ T.ι ⁻¹ᵁ S = S)) ?_ hSU
    · rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.mpr le_sup_left
    · simp
  · refine HasStageModel.of_iso (f := U.1.ι ≫ f) (T.ι.isoImage (T.ι ⁻¹ᵁ U.1) ≪≫ X.isoOfEq
      (?_ : T.ι ''ᵁ T.ι ⁻¹ᵁ U.1 = U.1)) ?_ (h U.1 U.2)
    · rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.mpr le_sup_right
    · simp

end GLCoherent
