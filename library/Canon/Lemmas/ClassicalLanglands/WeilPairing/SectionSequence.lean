import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.TwistGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.SectionImage
import Canon.Lemmas.ClassicalLanglands.WeilPairing.SquareMap
import Canon.Lemmas.LanglandsTheory.Tori.ModificationClass

/-!
# Determinants of cohomology and modules supported on a section

Let `i` be a section of the projection `X × S → S` and `L → E → i_* N` a sequence of modules on
`X × S` that is short exact on Čech complexes, `N` being a line bundle on `S`. Then
`D(L) ⊗ N ≅ D(E)`. The isomorphism is given on the generators at resolutions of `L` and `E` that
extend one another, and so it commutes with changes of the base `S`.

## Main definitions

* `AlgebraicGeometry.DetCohomology.SectionResolutions`: resolutions of the three modules.

## Main statements

* `AlgebraicGeometry.DetCohomology.exists_sectionIso`: the isomorphism.
* `AlgebraicGeometry.DetCohomology.sectionIso_baseChange`: it commutes with base change.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {i : S.left ⟶ Total f S} (hi : i ≫ pullback.snd f S.hom = 𝟙 _)
  {L E : (Total f S).Modules} {N : S.left.Modules} {a : L ⟶ E}
  {b : E ⟶ (Scheme.Modules.pushforward i).obj N} (hab : a ≫ b = 0) {V W : S.left.affineOpens}

/-- Resolutions of the modules of a sequence `L → E → i_* N` over an affine open of the base, the
one of `i_* N` given by a generator of the line bundle `N` and the one of `E` extending the two
others. -/
structure SectionResolutions (V : S.left.affineOpens) where
  /-- The resolution of `L`. -/
  outer : Resolution L V
  /-- The resolution of `i_* N`. -/
  inner : Resolution ((Scheme.Modules.pushforward i).obj N) V
  /-- The generator of `N`. -/
  gen : Γ(N, V.1)
  isGenerator : IsGenerator N gen
  frame_eq : inner.toFrame = sectionFrame hi gen
  /-- The extension to `E`. -/
  ext : FrameExtension (ShortComplex.mk a b hab) outer.toFrame inner.toFrame

namespace SectionResolutions

variable {hi hab}

/-- Resolutions restrict to smaller affine opens. -/
def restrict (A : SectionResolutions hi hab V) (h : W.1 ≤ V.1) : SectionResolutions hi hab W where
  outer := A.outer.restrict h
  inner := A.inner.restrict h
  gen := N.res h A.gen
  isGenerator := A.isGenerator.res h
  frame_eq := (congrArg (Frame.restrict · h) A.frame_eq).trans (sectionFrame_restrict hi A.gen h)
  ext := A.ext.restrict h

/-- The generator of `D(L) ⊗ N`. -/
def source (A : SectionResolutions hi hab V) :
    Γ(Scheme.Modules.tensorObj (detCohomology f S L) N, V.1) :=
  tmul (lineGen A.outer) A.gen

theorem isGenerator_source (A : SectionResolutions hi hab V) : IsGenerator _ A.source :=
  (isGenerator_lineGen A.outer).tmul A.isGenerator

/-- The generators of `D(L) ⊗ N` restrict. -/
theorem res_source (A : SectionResolutions hi hab V) (h : W.1 ≤ V.1) :
    Scheme.Modules.res _ h A.source = (A.restrict h).source :=
  (res_tmul h _ _).trans (congrArg (tmul · _) (res_lineGen A.outer h))

variable (hT : ∀ V : S.left.affineOpens, IsShortExact (cechMap V.1 a) (cechMap V.1 b))

/-- The resolution of the middle module. -/
def middle (A : SectionResolutions hi hab V) : Resolution E V :=
  A.ext.resolution hT

/-- The generator of `D(E)`, with the sign of the extension. -/
def target (A : SectionResolutions hi hab V) : Γ(detCohomology f S E, V.1) :=
  extensionSign A.outer.toFrame A.inner.toFrame • lineGen (A.middle hT)

theorem isGenerator_target (A : SectionResolutions hi hab V) : IsGenerator _ (A.target hT) :=
  (isGenerator_lineGen _).smul (.of_mul_eq_one _ (extensionSign_mul_self _ _))

/-- The generators of `D(E)` restrict. -/
theorem res_target (A : SectionResolutions hi hab V) (h : W.1 ≤ V.1) :
    Scheme.Modules.res _ h (A.target hT) = (A.restrict h).target hT := by
  refine (res_smul h _ _).trans (congrArg₂ (· • ·) (resFun_extensionSign _ _ h) ?_)
  exact (res_lineGen _ h).trans (congrArg lineGen (A.ext.resolution_restrict hT h))

/-- The generators of both sides change by the same function. -/
theorem exists_eq_smul (A B : SectionResolutions hi hab V) :
    ∃ c : Γ(S.left, V.1), A.source = c • B.source ∧ A.target hT = c • B.target hT := by
  obtain ⟨r, hr⟩ := (B.isGenerator V.1 le_rfl).2 A.gen
  obtain ⟨r', hr'⟩ := (A.isGenerator V.1 le_rfl).2 B.gen
  simp only [res_self] at hr hr'
  have hu : IsUnit r := .of_mul_eq_one r' ((B.isGenerator V.1 le_rfl).1 (by
    simp only [res_self, one_smul]
    rw [mul_comm, mul_smul, hr, hr']))
  have hd : transition A.inner.res B.inner.res = r :=
    (eq_transition_of_isTransition A.inner.isQuasiIso_self B.inner.isQuasiIso_self (by
      rw [A.frame_eq, B.frame_eq]
      exact isTransition_sectionFrame hi hu hr.symm)).symm
  refine ⟨transition A.outer.res B.outer.res * r, ?_, ?_⟩
  · rw [source, source, lineGen_eq_smul A.outer B.outer, ← hr, smul_tmul_left, tmul_smul_right,
      smul_smul]
  · have h : extensionSign A.outer.toFrame A.inner.toFrame *
        extensionSign B.outer.toFrame B.inner.toFrame *
          transition (A.middle hT).res (B.middle hT).res =
        transition A.outer.res B.outer.res * transition A.inner.res B.inner.res :=
      A.ext.transition_eq B.ext (hT V) A.outer.isQuasiIso_self A.inner.isQuasiIso_self
        B.outer.isQuasiIso_self B.inner.isQuasiIso_self
    have hs := extensionSign_mul_self B.outer.toFrame B.inner.toFrame
    rw [target, target, lineGen_eq_smul (A.middle hT) (B.middle hT), smul_smul, smul_smul]
    refine congrArg (· • _) ?_
    rw [← hd]
    linear_combination extensionSign B.outer.toFrame B.inner.toFrame * h -
      extensionSign A.outer.toFrame A.inner.toFrame *
        transition (A.middle hT).res (B.middle hT).res * hs

end SectionResolutions

variable (hT : ∀ V : S.left.affineOpens, IsShortExact (cechMap V.1 a) (cechMap V.1 b))
  (hL : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution L V))
  (hN : N.IsInvertible)

include hT hL hN in
/-- Near every point of the base there are resolutions of the three modules. -/
theorem exists_sectionResolutions (x : S.left) :
    ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (SectionResolutions hi hab V) := by
  obtain ⟨V, hxV, ⟨c⟩⟩ := hL x
  obtain ⟨O, hxO, e, he⟩ := hN.exists_isGenerator x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ((i ≫ pullback.fst f S.hom) x))
      isOpen_univ
  obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
    (show x ∈ V.1 ⊓ (O ⊓ (i ≫ pullback.fst f S.hom) ⁻¹ᵁ U) from ⟨hxV, hxO, hxU⟩)
  let outer : Resolution L ⟨W, hW⟩ := c.restrict (hle.trans inf_le_left)
  let inner := sectionResolution hi (V := ⟨W, hW⟩) (U := ⟨U, hU⟩)
    (hle.trans (inf_le_right.trans inf_le_right))
    (he.res (hle.trans (inf_le_right.trans inf_le_left)))
  obtain ⟨A⟩ := exists_frameExtension (T := ShortComplex.mk a b hab) (hT ⟨W, hW⟩)
    outer.isQuasiIso_self inner.isQuasiIso_self
  exact ⟨⟨W, hW⟩, hxW, ⟨outer, inner, _, he.res _, rfl, A⟩⟩

include hL hN in
/-- **The determinant of cohomology and a module supported on a section.** For a sequence
`L → E → i_* N` with short exact Čech complexes, `D(L) ⊗ N ≅ D(E)`. -/
theorem exists_sectionIso :
    ∃ θ : Scheme.Modules.tensorObj (detCohomology f S L) N ≅ detCohomology f S E,
      ∀ (V : S.left.affineOpens) (A : SectionResolutions hi hab V),
        θ.hom.app V.1 A.source = A.target hT := by
  obtain ⟨θ, hθ, -⟩ := existsUnique_iso_of_generators
    (V := fun p : Σ V : S.left.affineOpens, SectionResolutions hi hab V => p.1.1)
    (e := fun p => p.2.source) (e' := fun p => p.2.target hT)
    (top_unique fun x _ => by
      obtain ⟨V, hxV, ⟨A⟩⟩ := exists_sectionResolutions hi hab hT hL hN x
      exact Opens.mem_iSup.2 ⟨⟨V, A⟩, hxV⟩)
    (fun p => p.2.isGenerator_source) (fun p => p.2.isGenerator_target hT)
    (fun ⟨V, A⟩ ⟨V', B⟩ x hx => by
      obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens hx
      have h₁ : (⟨W, hW⟩ : S.left.affineOpens).1 ≤ V.1 := hle.trans inf_le_left
      have h₂ : (⟨W, hW⟩ : S.left.affineOpens).1 ≤ V'.1 := hle.trans inf_le_right
      obtain ⟨c, hc, hc'⟩ := (A.restrict h₁).exists_eq_smul hT (B.restrict h₂)
      exact ⟨W, hle, c, hxW, (A.res_source h₁).trans (hc.trans (congrArg _ (B.res_source h₂).symm)),
        (A.res_target hT h₁).trans (hc'.trans (congrArg _ (B.res_target hT h₂).symm))⟩)
  exact ⟨θ, fun V A => hθ ⟨V, A⟩⟩

section BaseChange

variable {S' : Over (Spec (.of k))} (φ : S' ⟶ S) {i' : S'.left ⟶ Total f S'}
  (hi' : i' ≫ pullback.snd f S'.hom = 𝟙 _) (sq : i' ≫ totalMap f φ = φ.left ≫ i)
  {L' E' : (Total f S').Modules} {N' : S'.left.Modules} {a' : L' ⟶ E'}
  {b' : E' ⟶ (Scheme.Modules.pushforward i').obj N'} {hab' : a' ≫ b' = 0}
  (κ : (Scheme.Modules.pullback φ.left).obj N ⟶ N')

/-- The frame of a generator pulls back to the frame of the pulled back generator. -/
theorem sectionFrame_pullback_map {V : S.left.Opens} {V' : S'.left.Opens} (h : V' ≤ φ.left ⁻¹ᵁ V)
    (e : Γ(N, V)) : ((sectionFrame hi e).pullback φ h).map (pushSquareMap κ sq) =
      sectionFrame hi' (κ.app V' (Scheme.Modules.pullbackSectionHom φ.left N h e)) := by
  refine Frame.ext rfl rfl (heq_of_eq (Matrix.ext fun j => j.elim0))
    (heq_of_eq (funext fun _ => funext fun U => ?_)) (heq_of_eq (funext fun j => j.elim0))
  have hU : i' ⁻¹ᵁ box f S' U.1 V' ≤ φ.left ⁻¹ᵁ (i ⁻¹ᵁ box f S U.1 V) := by
    rw [← Scheme.Hom.comp_preimage, ← sq, Scheme.Hom.comp_preimage]
    exact i'.preimage_mono (box_le_preimage_totalMap φ U.1 h)
  refine (res_self _).symm.trans
    ((res_pushSquareMap_app κ sq (box_le_preimage_totalMap φ U.1 h) le_rfl hU _).trans ?_)
  refine (congrArg (κ.app _) (pullbackSection_res N hU (preimage_box_le hi U.1 V) e)).trans ?_
  refine Eq.trans ?_ (res_app κ (preimage_box_le hi' U.1 V') _).symm
  exact congrArg (κ.app _) (res_pullbackSection N h (preimage_box_le hi' U.1 V') e).symm

variable {hi hab}

/-- The resolution of `i_* N` given by a generator pulls back. -/
theorem SectionResolutions.inner_pullback (A : SectionResolutions hi hab V)
    {V' : S'.left.affineOpens} (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) :
    (A.inner.toFrame.pullback φ h).map (pushSquareMap κ sq) =
      sectionFrame hi' (κ.app V'.1 (Scheme.Modules.pullbackSectionHom φ.left N h A.gen)) :=
  A.frame_eq ▸ sectionFrame_pullback_map hi φ hi' sq κ h A.gen

/-- The pullback of the generator of `N` is a generator. -/
theorem SectionResolutions.isGenerator_pullback [IsIso κ] [N.IsQuasicoherent]
    (A : SectionResolutions hi hab V) {V' : S'.left.affineOpens} (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) :
    IsGenerator N' (κ.app V'.1 (Scheme.Modules.pullbackSectionHom φ.left N h A.gen)) :=
  LanglandsTheory.isGenerator_app_of_iso (A.isGenerator.pullbackSection_of_le φ.left ‹_› h) (asIso κ)

variable [(Scheme.Modules.pullback (totalMap f φ)).PreservesZeroMorphisms]
  (uL : (Scheme.Modules.pullback (totalMap f φ)).obj L ≅ L')
  (uE : (Scheme.Modules.pullback (totalMap f φ)).obj E ≅ E')
  (ha : (Scheme.Modules.pullback (totalMap f φ)).map a ≫ uE.hom = uL.hom ≫ a')
  (hb : (Scheme.Modules.pullback (totalMap f φ)).map b ≫ pushSquareMap κ sq = uE.hom ≫ b')

variable (hab hab') in
/-- The map from the pullback of one sequence to another. -/
abbrev sequenceMap : (ShortComplex.mk a b hab).map (Scheme.Modules.pullback (totalMap f φ)) ⟶
    ShortComplex.mk a' b' hab' where
  τ₁ := uL.hom
  τ₂ := uE.hom
  τ₃ := pushSquareMap κ sq
  comm₁₂ := ha.symm
  comm₂₃ := hb.symm

variable (hp : ∀ (V : S.left.affineOpens) (c : Resolution L V) (V' : S'.left.affineOpens)
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1), (c.toFrame.pullback φ h).IsQuasiIso)

/-- Resolutions of the three modules pull back along maps of bases. -/
def SectionResolutions.pullback [IsIso κ] [N.IsQuasicoherent] (A : SectionResolutions hi hab V)
    {V' : S'.left.affineOpens} (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) {U : X.affineOpens}
    (hU : V'.1 ≤ (i' ≫ Limits.pullback.fst f S'.hom) ⁻¹ᵁ U.1) :
    SectionResolutions hi' hab' V' where
  outer := (A.outer.pullback φ (hp V A.outer) V' h).map uL
  inner :=
    { toFrame := (A.inner.toFrame.pullback φ h).map (pushSquareMap κ sq)
      isQuasiIso := A.inner_pullback φ hi' sq κ h ▸
        (sectionResolution hi' hU (A.isGenerator_pullback φ κ h)).isQuasiIso }
  gen := κ.app V'.1 (Scheme.Modules.pullbackSectionHom φ.left N h A.gen)
  isGenerator := A.isGenerator_pullback φ κ h
  frame_eq := A.inner_pullback φ hi' sq κ h
  ext := (A.ext.pullback φ h).map (sequenceMap hab φ sq hab' κ uL uE ha hb)

variable (hT' : ∀ V : S'.left.affineOpens, IsShortExact (cechMap V.1 a') (cechMap V.1 b'))

/-- The resolution of the middle module pulls back. -/
theorem SectionResolutions.middle_pullback [IsIso κ] [N.IsQuasicoherent]
    (A : SectionResolutions hi hab V) {V' : S'.left.affineOpens} (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1)
    {U : X.affineOpens} (hU : V'.1 ≤ (i' ≫ Limits.pullback.fst f S'.hom) ⁻¹ᵁ U.1) :
    ((A.pullback φ hi' sq (hab' := hab') κ uL uE ha hb hp h hU).middle hT').toFrame =
      ((A.middle hT).toFrame.pullback φ h).map uE.hom :=
  ((A.ext.pullback φ h).frame_map (sequenceMap hab φ sq hab' κ uL uE ha hb)).trans
    (congrArg (Frame.map uE.hom) (A.ext.frame_pullback φ h))

variable {θ : Scheme.Modules.tensorObj (detCohomology f S L) N ≅ detCohomology f S E}
  (hθ : ∀ (V : S.left.affineOpens) (A : SectionResolutions hi hab V),
    θ.hom.app V.1 A.source = A.target hT)
  {θ' : Scheme.Modules.tensorObj (detCohomology f S' L') N' ≅ detCohomology f S' E'}
  (hθ' : ∀ (V : S'.left.affineOpens) (A : SectionResolutions hi' hab' V),
    θ'.hom.app V.1 A.source = A.target hT')
  {βL : (Scheme.Modules.pullback φ.left).obj (detCohomology f S L) ⟶ detCohomology f S' L'}
  (hβL : IsDetBaseChangeTo φ L uL.hom βL)
  {βE : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶ detCohomology f S' E'}
  (hβE : IsDetBaseChangeTo φ E uE.hom βE)

include ha hb hp hL hN hθ hθ' hβL hβE in
/-- The isomorphism `D(L) ⊗ N ≅ D(E)` commutes with base change. -/
theorem sectionIso_baseChange [IsIso κ] :
    (Scheme.Modules.pullback φ.left).map θ.hom ≫ βE =
      (tensorPullback φ.left _ _ ≫ tensorMap βL κ) ≫ θ'.hom := by
  have := hN.isQuasicoherent
  have := ((isInvertible_detCohomology hL).tensorObj hN).isQuasicoherent
  refine hom_ext_of_generators
    (V := fun p : Σ (V : S.left.affineOpens) (V' : S'.left.affineOpens) (U : X.affineOpens),
      PLift (V'.1 ≤ φ.left ⁻¹ᵁ V.1 ∧ V'.1 ≤ (i' ≫ Limits.pullback.fst f S'.hom) ⁻¹ᵁ U.1) ×
        SectionResolutions hi hab V => p.2.1.1)
    (e := fun p => Scheme.Modules.pullbackSectionHom φ.left _ p.2.2.2.1.down.1 p.2.2.2.2.source)
    (top_unique fun x _ => ?_)
    (fun p => p.2.2.2.2.isGenerator_source.pullbackSection_of_le φ.left ‹_› p.2.2.2.1.down.1)
    fun ⟨V, V', U, ⟨h, hU⟩, A⟩ => ?_
  · obtain ⟨V, hxV, ⟨A⟩⟩ := exists_sectionResolutions hi hab hT hL hN (φ.left x)
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ ((i' ≫ Limits.pullback.fst f S'.hom) x)) isOpen_univ
    obtain ⟨V', hV', hxV', hle⟩ := Opens.isBasis_iff_nbhd.1 S'.left.isBasis_affineOpens
      (show x ∈ φ.left ⁻¹ᵁ V.1 ⊓ (i' ≫ Limits.pullback.fst f S'.hom) ⁻¹ᵁ U from ⟨hxV, hxU⟩)
    exact Opens.mem_iSup.2 ⟨⟨V, ⟨V', hV'⟩, ⟨U, hU⟩,
      ⟨hle.trans inf_le_left, hle.trans inf_le_right⟩, A⟩, hxV'⟩
  · let A' : SectionResolutions hi' hab' V' := A.pullback φ hi' sq κ uL uE ha hb hp h hU
    have e₁ : (tensorPullback φ.left _ _ ≫ tensorMap βL κ).app V'.1
        (Scheme.Modules.pullbackSectionHom φ.left _ h A.source) = A'.source :=
      (congrArg ((tensorMap βL κ).app V'.1) (tensorPullback_app_pullbackSection h _ _)).trans
        ((ClassicalLanglands.CurveBridge.tensorMap_app_tmul _ _ _ _).trans
          (congrArg (tmul · _) (app_lineGen_of_isDetBaseChangeTo hβL h rfl)))
    have e₂ : βE.app V'.1 (Scheme.Modules.pullbackSectionHom φ.left _ h (lineGen (A.middle hT))) =
        lineGen (A'.middle hT') :=
      app_lineGen_of_isDetBaseChangeTo hβE h
        (A.middle_pullback hT φ hi' sq κ uL uE ha hb hp hT' h hU)
    have e₃ : φ.left.appLE V.1 V'.1 h (extensionSign A.outer.toFrame A.inner.toFrame) =
        extensionSign A'.outer.toFrame A'.inner.toFrame := by
      simp [extensionSign, TwoTerm.Hom.extSign]
      rfl
    refine Eq.trans ?_ ((congrArg (θ'.hom.app V'.1) e₁).trans (hθ' V' A')).symm
    refine (congrArg (βE.app V'.1) ((pullbackSection_naturality θ.hom h A.source).trans
      ((congrArg (Scheme.Modules.pullbackSectionHom φ.left _ h) (hθ V A)).trans
        (pullbackSection_smul _ h _ _)))).trans ?_
    exact (Hom.app_smul βE _ _).trans (congrArg₂ (· • ·) e₃ e₂)

end BaseChange

end AlgebraicGeometry.DetCohomology
