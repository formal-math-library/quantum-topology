import Canon.Lemmas.ClassicalLanglands.Connection.FlatGenerator
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.Connection.SeesawBundle
import Canon.Lemmas.ClassicalLanglands.Connection.StalkTranslation
import Mathlib.RingTheory.Flat.Localization
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# The seesaw theorem from the local rings

Let `A` be proper over a field with only constant functions and `Y` a Noetherian scheme. A line
bundle on `A × Y` which is trivial along a section and over the local ring of every closed point
of `Y` is trivial: it has a generator over a neighbourhood of each closed point, and the generators
agree once normalised along the section, as functions on `A × V` come from `V`.

## Main results

* `ClassicalLanglands.bijective_app_snd`: functions over an affine open of the parameters.
* `ClassicalLanglands.exists_isGenerator_preimage`: a neighbourhood of a point.
* `ClassicalLanglands.nonempty_iso_unit_of_closedPoints`: the theorem.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace DerivedGeometry Limits

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- A module whose pullback along an open immersion is trivial has a generator on its image. -/
theorem exists_isGenerator_opensRange (h : X ⟶ Y) [IsOpenImmersion h] {L : Y.Modules}
    (e : (pullback h).obj L ≅ SheafOfModules.unit X.ringCatSheaf) :
    ∃ z : Γ(L, h.opensRange), IsGenerator L z :=
  exists_isGenerator_of_restrict ((restrictFunctorIsoPullback h.opensRange.ι).app L ≪≫
    (pullbackPullbackIso (show h.isoOpensRange.inv ≫ h = h.opensRange.ι by simp) L).symm ≪≫
    (pullback h.isoOpensRange.inv).mapIso e ≪≫ pullbackUnitIso _)

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] chartAlgebra

variable {k : Type u} [Field k] {A Y : Over (Spec (CommRingCat.of k))} [IsProper A.hom]

/-- Functions on `A × V` come from `V` for an affine open `V` of the parameters. -/
theorem bijective_app_snd (hA : Function.Bijective A.hom.appTop) {V : Y.left.Opens}
    (hV : IsAffineOpen V) : Function.Bijective ((snd A Y).left.app V) := by
  let p := (snd A Y).left
  have H : IsPullback ((p ⁻¹ᵁ V).ι ≫ (fst A Y).left) (p ∣_ V) A.hom (V.ι ≫ Y.hom) :=
    (isPullback_morphismRestrict p V).flip.paste_horiz (IsPullback.of_hasPullback A.hom Y.hom)
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left := quasiSeparatedSpace_of_quasiSeparated A.hom
  have : IsAffine V.toScheme := hV
  have h := bijective_appTop_snd H hA
  have key : (p ∣_ V).appTop = p.app (V.ι ''ᵁ ⊤) ≫
      (A ⊗ Y).left.presheaf.map (eqToHom (image_morphismRestrict_preimage p V ⊤)).op :=
    morphismRestrict_app p V ⊤
  rw [key] at h
  replace h : Function.Bijective
      (((A ⊗ Y).left.presheaf.map (eqToHom (image_morphismRestrict_preimage p V ⊤)).op).hom ∘
        (p.app (V.ι ''ᵁ ⊤)).hom) := h
  have h' : Function.Bijective (p.app (V.ι ''ᵁ ⊤)) :=
    (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso _) _).1 h
  rw [V.ι_image_top] at h'
  exact h'

set_option maxHeartbeats 1000000 in
-- morphisms into products are slow to unify
/-- A line bundle trivial over the local ring at a point is trivial over a neighbourhood. -/
theorem exists_isGenerator_preimage (hA : Function.Bijective A.hom.appTop)
    [IsLocallyNoetherian Y.left] {M : (A ⊗ Y).left.Modules}
    (hM : Scheme.Modules.IsInvertible M) {z : Y.left}
    (htriv : Nonempty ((Scheme.Modules.pullback (A ◁ stalkPoint Y z).left).obj M ≅
      SheafOfModules.unit (A ⊗ _).left.ringCatSheaf)) :
    ∃ W : Y.left.Opens, z ∈ W ∧ ∃ e : Γ(M, (snd A Y).left ⁻¹ᵁ W),
      Scheme.Modules.IsGenerator M e := by
  classical
  have hflatA : Flat A.hom := inferInstance
  obtain ⟨U, hU, hzU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : Y.left.Opens) from trivial)
  let R := chartRing Y U
  let YU := (algSpec (CommRingCat.of k)).obj (op R)
  let j : YU ⟶ Y := affineChart hU
  have : IsOpenImmersion j.left := isOpenImmersion_affineChart hU
  obtain ⟨φ, hφ⟩ := exists_affineChart_factor hU (stalkPoint Y z) fun y => by
    have hy : Y.left.fromSpecStalk z y ∈ {q | q ⤳ z} := by
      rw [← Scheme.range_fromSpecStalk]
      exact ⟨y, rfl⟩
    exact Specializes.mem_open hy U.2 hzU
  have : IsNoetherianRing R :=
    IsLocallyNoetherian.component_noetherian (⟨U, hU⟩ : Y.left.affineOpens)
  have hgerm : CommRingCat.ofHom φ.hom.toRingHom = Y.left.presheaf.germ U z hzU := by
    refine Spec.map_injective ((cancel_mono hU.fromSpec).1 ?_)
    exact (congrArg CommaMorphism.left hφ).trans (hU.fromSpecStalk_eq_fromSpecStalk hzU).symm
  have hφflat : (CommRingCat.ofHom φ.hom.toRingHom).hom.Flat := by
    suffices h : (Y.left.presheaf.germ U z hzU).hom.Flat by
      rw [← hgerm] at h
      exact h
    let := (Y.left.presheaf.germ U z hzU).hom.toAlgebra
    have : IsLocalization.AtPrime (Y.left.presheaf.stalk z) (hU.primeIdealOf ⟨z, hzU⟩).asIdeal :=
      hU.isLocalization_stalk ⟨z, hzU⟩
    exact IsLocalization.flat _ (hU.primeIdealOf ⟨z, hzU⟩).asIdeal.primeCompl
  let f : (A ⊗ YU).left ⟶ Spec (CommRingCat.of R) := (snd A YU).left
  have : IsProper f :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback A.hom YU.hom)
      inferInstance
  have : Flat f :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback A.hom YU.hom) hflatA
  let MU := (Scheme.Modules.pullback (A ◁ j).left).obj M
  have hMU : Scheme.Modules.IsInvertible MU := hM.pullback _
  let g := (A ◁ (algSpec (CommRingCat.of k)).map φ.op).left
  have htrivU : Nonempty ((Scheme.Modules.pullback g).obj MU ≅
      SheafOfModules.unit (A ⊗ (algSpec (CommRingCat.of k)).obj
        (op (stalkRing Y z))).left.ringCatSheaf) := by
    obtain ⟨e⟩ := htriv
    exact ⟨Scheme.Modules.pullbackPullbackIso
      (show g ≫ (A ◁ j).left = (A ◁ stalkPoint Y z).left by
        rw [← hφ, whiskerLeft_comp, Over.comp_left]) M ≪≫ e⟩
  obtain ⟨t, ht⟩ := Scheme.Modules.exists_section_isGenerator_pullback
    (A := CommRingCat.of R) (A' := CommRingCat.of (stalkRing Y z)) (f := f)
    (CommRingCat.ofHom φ.hom.toRingHom) hφflat
    (isPullback_whiskerLeft_left (A := A) ((algSpec (CommRingCat.of k)).map φ.op)) hMU
    (Scheme.Modules.isFlatOverSpec_of_isInvertible f hMU)
    (bijective_baseToSections_snd hA (stalkRing Y z)) htrivU
  -- the section generates over a neighbourhood, as the projection is closed
  let O : Set (A ⊗ YU).left := {y | ∃ V : (A ⊗ YU).left.Opens, y ∈ V ∧
    Scheme.Modules.IsGenerator MU (MU.res (le_top : V ≤ ⊤) t)}
  have hO : IsOpen O := by
    refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
    obtain ⟨V, hy, hV⟩ := hy
    exact ⟨V, fun y' hy' => ⟨V, hy', hV⟩, V.2, hy⟩
  let F : Set YU.left := (snd A YU).left '' Oᶜ
  have hF : IsClosed F := f.isClosedMap _ hO.isClosed_compl
  let W₀ : Y.left.Opens := ⟨j.left '' Fᶜ, j.left.isOpenEmbedding.isOpenMap _ hF.isOpen_compl⟩
  have hzW₀ : z ∈ W₀ := by
    refine ⟨((algSpec (CommRingCat.of k)).map φ.op).left (IsLocalRing.closedPoint (stalkRing Y z)), ?_, ?_⟩
    · rintro ⟨y, hy, hfy⟩
      obtain ⟨y₀, rfl⟩ : y ∈ Set.range g := by
        have H := isPullback_whiskerLeft_left (A := A) ((algSpec (CommRingCat.of k)).map φ.op)
        change y ∈ Set.range (A ◁ (algSpec (CommRingCat.of k)).map φ.op).left
        rw [← H.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          Set.range_eq_univ.2 H.isoPullback.hom.surjective, Set.image_univ,
          Scheme.Pullback.range_fst]
        exact ⟨_, hfy.symm⟩
      exact hy (Scheme.Modules.exists_isGenerator_res_of_pullback hMU g ht y₀)
    · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hφ]
      exact Scheme.fromSpecStalk_closedPoint
  obtain ⟨W, hW, hzW, hWW₀⟩ := exists_isAffineOpen_mem_and_subset hzW₀
  refine ⟨W, hzW, ?_⟩
  -- move to the affine open `W`
  let YW := (algSpec (CommRingCat.of k)).obj (op (chartRing Y W))
  let jW : YW ⟶ Y := affineChart hW
  have : IsOpenImmersion jW.left := isOpenImmersion_affineChart hW
  have hrangeW : ∀ y, jW.left y ∈ W := fun y => hW.range_fromSpec.le ⟨y, rfl⟩
  have hWU : ∀ y, jW.left y ∈ U := fun y => by
    obtain ⟨y', -, hy'⟩ := hWW₀ (hrangeW y)
    exact hy' ▸ hU.range_fromSpec.le ⟨y', rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_affineChart_factor hU jW hWU
  let h := (A ◁ (algSpec (CommRingCat.of k)).map ψ.op).left
  have hgen : Scheme.Modules.IsGenerator ((Scheme.Modules.pullback h).obj MU)
      (Scheme.Modules.pullbackSectionHom h MU
        (show (⊤ : (A ⊗ YW).left.Opens) ≤ h ⁻¹ᵁ ⊤ from le_rfl) t) := by
    refine Scheme.Modules.isGenerator_of_locally fun y => ?_
    obtain ⟨V, hyV, hV⟩ : h y ∈ O := by
      by_contra hy
      obtain ⟨y', hy', he⟩ := hWW₀ (hrangeW ((snd A YW).left y))
      refine hy' ⟨h y, hy, j.left.isOpenEmbedding.injective ?_⟩
      rw [he, show jW.left = ((algSpec (CommRingCat.of k)).map ψ.op).left ≫ j.left by
        rw [← Over.comp_left, hψ], Scheme.Hom.comp_apply,
        ← Scheme.Hom.comp_apply h, show h ≫ (snd A YU).left = (snd A YW).left ≫
          ((algSpec (CommRingCat.of k)).map ψ.op).left from (isPullback_whiskerLeft_left (A := A)
            ((algSpec (CommRingCat.of k)).map ψ.op)).w, Scheme.Hom.comp_apply]
    refine ⟨h ⁻¹ᵁ V, hyV, ?_⟩
    have h' := hV.pullbackSection h hMU.isQuasicoherent
    rw [Scheme.Modules.pullbackSection_res] at h'
    rw [Scheme.Modules.res_pullbackSection]
    exact h'
  obtain ⟨e₁, -⟩ := hgen.exists_iso_unit
  let gW := (A ◁ jW).left
  have hsq := isPullback_whiskerLeft_left (A := A) jW
  have : IsOpenImmersion gW := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq.flip
    inferInstance
  obtain ⟨e, he⟩ := Scheme.Modules.exists_isGenerator_opensRange gW
    ((Scheme.Modules.pullbackPullbackIso
      (show h ≫ (A ◁ j).left = gW by rw [← Over.comp_left, ← whiskerLeft_comp, hψ]) M).symm ≪≫ e₁)
  have hrange : gW.opensRange = (snd A Y).left ⁻¹ᵁ W := by
    refine SetLike.coe_injective ?_
    change Set.range gW = (snd A Y).left ⁻¹' (W : Set Y.left)
    rw [← hW.range_fromSpec]
    change Set.range (A ◁ jW).left = _
    rw [← hsq.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
      Set.range_comp, Set.range_eq_univ.2 hsq.isoPullback.hom.surjective, Set.image_univ,
      Scheme.Pullback.range_fst]
    rfl
  exact hrange ▸ ⟨e, he⟩

variable [CompactSpace Y.left] [IsLocallyNoetherian Y.left]

set_option maxHeartbeats 1000000 in
-- sections of modules on a product are slow to unify
/-- **Seesaw**: a line bundle on `A × Y` trivial along a section and over the local rings of the
closed points of `Y` is trivial. -/
theorem nonempty_iso_unit_of_closedPoints (hA : Function.Bijective A.hom.appTop)
    {M : (A ⊗ Y).left.Modules} (hM : Scheme.Modules.IsInvertible M) (s : Y ⟶ A ⊗ Y)
    (hs : s ≫ snd A Y = 𝟙 Y)
    (hsec : Nonempty ((Scheme.Modules.pullback s.left).obj M ≅
      SheafOfModules.unit Y.left.ringCatSheaf))
    (hloc : ∀ z : Y.left, IsClosed ({z} : Set Y.left) →
      Nonempty ((Scheme.Modules.pullback (A ◁ stalkPoint Y z).left).obj M ≅
        SheafOfModules.unit (A ⊗ _).left.ringCatSheaf)) :
    Nonempty (M ≅ SheafOfModules.unit (A ⊗ Y).left.ringCatSheaf) := by
  classical
  let p := (snd A Y).left
  let σ := s.left
  have hσp : σ ≫ p = 𝟙 _ := show (s ≫ snd A Y).left = (𝟙 Y : Y ⟶ Y).left by rw [hs]
  have hσW : ∀ V : Y.left.Opens, V ≤ σ ⁻¹ᵁ (p ⁻¹ᵁ V) := fun V y hy => by
    change p (σ y) ∈ V
    rw [← Scheme.Hom.comp_apply, hσp]
    exact hy
  have hσb : ∀ (V : Y.left.Opens) (b : Γ(Y.left, V)),
      σ.appLE (p ⁻¹ᵁ V) V (hσW V) (p.app V b) = b := fun V b => by
    rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
    have hid : ∀ (q : Y.left ⟶ Y.left) (_ : q = 𝟙 _) (h : V ≤ q ⁻¹ᵁ V), q.appLE V V h b = b := by
      rintro q rfl h
      simp [Scheme.Hom.appLE]
      exact ConcreteCategory.congr_hom (Y.left.presheaf.map_id (op V)) b
    exact hid _ hσp _
  obtain ⟨ε⟩ := hsec
  let g₀ : Γ((Scheme.Modules.pullback σ).obj M, ⊤) := ε.inv.app ⊤ (1 : Γ(Y.left, ⊤))
  have hg₀ : Scheme.Modules.IsGenerator _ g₀ := Scheme.Modules.isGenerator_of_iso_unit ε
  -- the affine opens over which there is a normalised generator
  let Good : Y.left.Opens → Prop := fun V => ∃ e : Γ(M, p ⁻¹ᵁ V),
    Scheme.Modules.IsGenerator M e ∧ Scheme.Modules.pullbackSectionHom σ M (hσW V) e =
      ((Scheme.Modules.pullback σ).obj M).res le_top g₀
  have hgood : ∀ V : Y.left.Opens, (∃ e : Γ(M, p ⁻¹ᵁ V), Scheme.Modules.IsGenerator M e) →
      Good V := by
    intro V ⟨e, he⟩
    have hu : Scheme.Modules.IsGenerator _ (Scheme.Modules.pullbackSectionHom σ M (hσW V) e) := by
      have h := (he.pullbackSection σ hM.isQuasicoherent).res (hσW V)
      rwa [Scheme.Modules.res_pullbackSection] at h
    obtain ⟨b, hb⟩ := (hu V le_rfl).2 (((Scheme.Modules.pullback σ).obj M).res le_top g₀)
    obtain ⟨a, ha⟩ := ((hg₀.res le_top) V le_rfl).2 (Scheme.Modules.pullbackSectionHom σ M (hσW V) e)
    dsimp only at hb ha
    rw [Scheme.Modules.res_self] at hb ha
    have hab : a * b = 1 := (hu V le_rfl).1 (by
      dsimp only
      rw [Scheme.Modules.res_self, mul_smul, hb, ha, one_smul])
    refine ⟨p.app V b • e,
      he.unit_smul ((IsUnit.of_mul_eq_one_right a hab).map (p.app V).hom), ?_⟩
    rw [Scheme.Modules.pullbackSection_smul, hσb]
    exact hb
  have huniq : ∀ (V : Y.left.Opens), IsAffineOpen V → ∀ e e' : Γ(M, p ⁻¹ᵁ V),
      Scheme.Modules.IsGenerator M e →
        Scheme.Modules.pullbackSectionHom σ M (hσW V) e =
          ((Scheme.Modules.pullback σ).obj M).res le_top g₀ →
        Scheme.Modules.pullbackSectionHom σ M (hσW V) e' =
          ((Scheme.Modules.pullback σ).obj M).res le_top g₀ → e = e' := by
    intro V hV e e' he hn hn'
    obtain ⟨r, hr⟩ := (he _ le_rfl).2 e'
    dsimp only at hr
    rw [Scheme.Modules.res_self] at hr
    obtain ⟨c, rfl⟩ := (bijective_app_snd hA hV).2 r
    rw [← hr, Scheme.Modules.pullbackSection_smul, hσb, hn] at hn'
    have hc : c = 1 := ((hg₀.res le_top) V le_rfl).1 (by
      dsimp only
      rw [Scheme.Modules.res_self, one_smul]
      exact hn')
    rw [← hr, hc, map_one, one_smul]
  -- they cover, as every point specialises to a closed one
  have hcover : ∀ y : Y.left, ∃ V : Y.left.Opens, y ∈ V ∧ Good V := by
    intro y
    obtain ⟨z, hz, hzc⟩ := IsClosed.exists_closed_singleton (isClosed_closure (s := {y}))
      (Set.singleton_nonempty y).closure
    obtain ⟨W, hzW, he⟩ := exists_isGenerator_preimage hA hM (hloc z hzc)
    exact ⟨W, (specializes_iff_mem_closure.2 hz).mem_open W.2 hzW, hgood W he⟩
  choose V hyV e he hen using hcover
  have hres : ∀ (y : Y.left) (V' : Y.left.Opens) (h : V' ≤ V y),
      Scheme.Modules.pullbackSectionHom σ M (hσW V') (M.res (p.preimage_mono h) (e y)) =
        ((Scheme.Modules.pullback σ).obj M).res le_top g₀ := fun y V' h => by
    rw [Scheme.Modules.pullbackSection_res,
      ← Scheme.Modules.res_pullbackSection M (hσW (V y)) h, hen, Scheme.Modules.res_res]
  have hcompat : ∀ y y',
      M.res (inf_le_left : p ⁻¹ᵁ V y ⊓ p ⁻¹ᵁ V y' ≤ _) (e y) =
        M.res (inf_le_right : p ⁻¹ᵁ V y ⊓ p ⁻¹ᵁ V y' ≤ _) (e y') := by
    intro y y'
    let I := {W : Y.left.Opens // IsAffineOpen W ∧ W ≤ V y ⊓ V y'}
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun W : I => p ⁻¹ᵁ W.1)
      (p ⁻¹ᵁ V y ⊓ p ⁻¹ᵁ V y') (fun W => homOfLE (le_inf (p.preimage_mono (W.2.2.trans inf_le_left))
        (p.preimage_mono (W.2.2.trans inf_le_right)))) (fun x hx => ?_) _ _ fun W => ?_
    · obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset
        (show p x ∈ V y ⊓ V y' from hx)
      exact Opens.mem_iSup.2 ⟨⟨W, hW, hWV⟩, hxW⟩
    · change M.res _ (M.res _ _) = M.res _ (M.res _ _)
      rw [Scheme.Modules.res_res, Scheme.Modules.res_res]
      exact huniq W.1 W.2.1 _ _ ((he y).res _) (hres y W.1 (W.2.2.trans inf_le_left))
        (hres y' W.1 (W.2.2.trans inf_le_right))
  obtain ⟨z, hz, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩
    (fun y : Y.left => p ⁻¹ᵁ V y) ⊤ (fun _ => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨p x, hyV (p x)⟩) e hcompat
  have hzgen : Scheme.Modules.IsGenerator M (show Γ(M, ⊤) from z) :=
    Scheme.Modules.isGenerator_of_locally fun x => ⟨p ⁻¹ᵁ V (p x), hyV (p x),
      (show M.res le_top z = e (p x) from hz (p x)) ▸ he (p x)⟩
  obtain ⟨φ, -⟩ := hzgen.exists_iso_unit
  exact ⟨φ⟩

end ClassicalLanglands

end
