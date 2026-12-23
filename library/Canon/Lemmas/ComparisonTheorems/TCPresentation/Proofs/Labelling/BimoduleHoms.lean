import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellFunctorFull

/-!
# Bimodule functors as morphisms of level diagrams

The morphisms between the level diagrams of two finite bimodule categories that are identities over
the two ends are those of bimodule functors, up to icons that are identities over the ends, and
these icons are the bimodule transformations.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.moritaHom`: the morphisms of bimodule functors.
* `ComparisonTheorems.TCPresentation.exists_moritaHom_iso`: every morphism is isomorphic to one of these.
* `ComparisonTheorems.TCPresentation.existsUnique_moritaHom_map`: every icon is that of a transformation.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Canon Canon.LevelCondition

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k]

section Icons

variable {L L' : (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1))}
  {F G : LevelHom L.1 L'.1}

/-- An icon is an identity over the two ends. -/
def IsEndsIcon (u : F ⟶ G) : Prop :=
  ∀ i : Fin 2, (LevelHom.pullbackFunctor (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom).map u ≍
    𝟙 (F.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)

instance : (homString L L').Full where
  map_surjective {F G} e := by
    obtain ⟨η, rfl⟩ := ((moritaCondition k).stringIncl ![L, L']).map_surjective e
    refine ⟨η.app (Fin.zero_le (1 : Fin 2)), congrArg _ (LevelString.hom_ext fun {β γ} h ↦ ?_)⟩
    fin_cases β <;> fin_cases γ
    · exact (LevelString.app_refl _ _).trans (LevelString.app_refl η _).symm
    · rfl
    · exact absurd h (by decide)
    · exact (LevelString.app_refl _ _).trans (LevelString.app_refl η _).symm

instance : (homString L L').Faithful where
  map_injective h :=
    congrArg (fun η : LevelString.Icon _ _ ↦ η.app (Fin.zero_le (1 : Fin 2)))
      (((moritaCondition k).stringIncl ![L, L']).map_injective h)

/-- A morphism of equal strings that is an identity is one at every edge. -/
theorem heq_id_app_of_heq {C : LevelCondition k} {m : ℕ} {P : Type} [Preorder P]
    {V : Fin 2 → C.Obj m P} {s t : C.StringsWith V} {η : s ⟶ t}
    (e : (⟨V, s⟩ : C.StringCat m P (Fin 2)) = ⟨V, t⟩)
    (h : (C.stringIncl V).map η ≍ 𝟙 (⟨V, s⟩ : C.StringCat m P (Fin 2))) {β γ : Fin 2} (hh : β ≤ γ) :
    η.app hh ≍ 𝟙 (s.map hh) := by
  obtain rfl : s = t := eq_of_heq (Sigma.mk.inj e).2
  obtain rfl : η = 𝟙 s := (C.stringIncl V).map_injective
    ((eq_of_heq h).trans ((C.stringIncl V).map_id s).symm)
  rfl

/-- A morphism of equal strings that is an identity at the edge is one. -/
theorem heq_id_of_heq_app {C : LevelCondition k} {m : ℕ} {P : Type} [Preorder P]
    {V : Fin 2 → C.Obj m P} {s t : C.StringsWith V} {η : s ⟶ t}
    (e : (⟨V, s⟩ : C.StringCat m P (Fin 2)) = ⟨V, t⟩)
    (h : η.app (Fin.zero_le (1 : Fin 2)) ≍ 𝟙 (s.map (Fin.zero_le (1 : Fin 2)))) :
    (C.stringIncl V).map η ≍ 𝟙 (⟨V, s⟩ : C.StringCat m P (Fin 2)) := by
  obtain rfl : s = t := eq_of_heq (Sigma.mk.inj e).2
  suffices η = 𝟙 s by
    subst this
    exact heq_of_eq ((C.stringIncl V).map_id s)
  refine LevelString.hom_ext fun {β γ} hh ↦ ?_
  fin_cases β <;> fin_cases γ
  · exact (LevelString.app_refl η _).trans (LevelString.app_refl (𝟙 s) _).symm
  · exact eq_of_heq h
  · exact absurd hh (by decide)
  · exact (LevelString.app_refl η _).trans (LevelString.app_refl (𝟙 s) _).symm

/-- An icon is an identity over the ends if its morphism of strings fixes the ends. -/
theorem isEndsIcon_of_fixesEnds (hFG : ∀ i : Fin 2,
      ((moritaStrings k).restrA 1 (SimplexCategory.δ i) 1).obj ((homString L L').obj F) =
        ((moritaStrings k).restrA 1 (SimplexCategory.δ i) 1).obj ((homString L L').obj G))
    {u : F ⟶ G} (hu : TensorMoritaDiagram.FixesEnds (P := moritaStrings k)
      ((homString L L').map u)) : IsEndsIcon u := fun i ↦
  heq_id_app_of_heq (hFG i) (hu i).1 (Fin.zero_le (1 : Fin 2))

/-- The morphism of strings of an icon that is an identity over the ends fixes the ends. -/
theorem fixesEnds_of_isEndsIcon (hFG : ∀ i : Fin 2,
      ((moritaStrings k).restrA 1 (SimplexCategory.δ i) 1).obj ((homString L L').obj F) =
        ((moritaStrings k).restrA 1 (SimplexCategory.δ i) 1).obj ((homString L L').obj G))
    {u : F ⟶ G} (hu : IsEndsIcon u) :
    TensorMoritaDiagram.FixesEnds (P := moritaStrings k) ((homString L L').map u) := fun i ↦ by
  refine ⟨heq_id_of_heq_app (hFG i) (hu i), ?_⟩
  fin_cases i
  · exact @heq_id_of_isThin _ _ (isThin_stringCat (R := Fin 1)) _ _ _
      ((homString_target F).trans (homString_target G).symm)
  · exact @heq_id_of_isThin _ _ (isThin_stringCat (R := Fin 1)) _ _ _
      ((homString_source F).trans (homString_source G).symm)

end Icons

variable {C D : FiniteTensorCat.{w, w, w + 1} k}
  (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)

/-- The morphisms of level diagrams of bimodule functors and the icons of their transformations. -/
abbrev moritaHom : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier ⥤
    LevelHom M.moritaLevel.1 N.moritaLevel.1 :=
  M.collageMap N ⋙ LevelHom.ofCollageHomFunctor

variable {M N}

section Ends

variable {G : LevelHom M.moritaLevel.1 N.moritaLevel.1}

/-- A string that is an identity over the source is degenerate there. -/
theorem restrA_source_homString (h : G.pullback (ColourMap.id 1) (SimplexCategory.δ 1).toOrderHom ≍
      LevelHom.id (LevelData.ofCollage C.collage)) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj
      ((homString M.moritaLevel N.moritaLevel).obj G) =
        ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj C.moritaObj :=
  have e := (restrictStrings_homString (C := moritaCondition k) (L := M.moritaLevel)
    (L' := N.moritaLevel) G (ColourMap.id 1) (SimplexCategory.δ 1).toOrderHom).trans
      ((homString_congr (C := moritaCondition k) M.moritaLevel_pullback_source
        N.moritaLevel_pullback_source h).trans (homString_id _))
  Eq.trans e (restrB_constString (C := moritaCondition k) (b := 0) (b' := 1)
    (moritaCondition.ofCollage C.collage C.isMoritaDiagram_collage) (SimplexCategory.σ 0)).symm

/-- A string that is an identity over the target is degenerate there. -/
theorem restrA_target_homString (h : G.pullback (ColourMap.id 1) (SimplexCategory.δ 0).toOrderHom ≍
      LevelHom.id (LevelData.ofCollage D.collage)) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj
      ((homString M.moritaLevel N.moritaLevel).obj G) =
        ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj D.moritaObj :=
  have e := (restrictStrings_homString (C := moritaCondition k) (L := M.moritaLevel)
    (L' := N.moritaLevel) G (ColourMap.id 1) (SimplexCategory.δ 0).toOrderHom).trans
      ((homString_congr (C := moritaCondition k) M.moritaLevel_pullback_target
        N.moritaLevel_pullback_target h).trans (homString_id _))
  Eq.trans e (restrB_constString (C := moritaCondition k) (b := 0) (b' := 1)
    (moritaCondition.ofCollage D.collage D.isMoritaDiagram_collage) (SimplexCategory.σ 0)).symm

/-- A morphism of the level diagrams of two bimodule categories that is an identity over the ends is
that of a bimodule functor, up to an icon that is an identity over the ends. -/
theorem exists_moritaHom_iso
    (h₁ : G.pullback (ColourMap.id 1) (SimplexCategory.δ 1).toOrderHom ≍
      LevelHom.id (LevelData.ofCollage C.collage))
    (h₀ : G.pullback (ColourMap.id 1) (SimplexCategory.δ 0).toOrderHom ≍
      LevelHom.id (LevelData.ofCollage D.collage)) :
    ∃ (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
      (u : G ≅ (moritaHom M N).obj F), IsEndsIcon u.hom := by
  have hl := restrA_source_homString h₁
  have hr := restrA_target_homString h₀
  obtain ⟨F, e, he⟩ := FiniteBimoduleCat.exists_moritaFunctor_iso
    ((homString M.moritaLevel N.moritaLevel).obj G) (homString_source G) (homString_target G) hl hr
  refine ⟨F, (homString M.moritaLevel N.moritaLevel).preimageIso e,
    isEndsIcon_of_fixesEnds (fun i ↦ ?_) ?_⟩
  · fin_cases i
    · exact hr.trans (M.moritaFunctor_right N F).symm
    · exact hl.trans (M.moritaFunctor_left N F).symm
  · exact ((homString M.moritaLevel N.moritaLevel).map_preimage e.hom).symm ▸ he

/-- The icons between the morphisms of bimodule functors that are identities over the ends are those
of the transformations. -/
theorem existsUnique_moritaHom_map
    {F F' : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {u : (moritaHom M N).obj F ⟶ (moritaHom M N).obj F'} (hu : IsEndsIcon u) :
    ∃! t : F ⟶ F', (moritaHom M N).map t = u := by
  have h := fixesEnds_of_isEndsIcon (fun i ↦ by
    fin_cases i
    · exact (M.moritaFunctor_right N F).trans (M.moritaFunctor_right N F').symm
    · exact (M.moritaFunctor_left N F).trans (M.moritaFunctor_left N F').symm) hu
  obtain ⟨t, ht⟩ := (FiniteBimoduleCat.moritaFunctor_map_bijective F F').2 ⟨_, h⟩
  have key : ∀ t' : F ⟶ F', (moritaHom M N).map t' = u → t' = t := fun t' ht' ↦
    (FiniteBimoduleCat.moritaFunctor_map_bijective F F').1 (Subtype.ext
      ((congrArg (homString M.moritaLevel N.moritaLevel).map ht').trans
        (congrArg Subtype.val ht).symm))
  exact ⟨t, (homString M.moritaLevel N.moritaLevel).map_injective (congrArg Subtype.val ht), key⟩

end Ends

end ComparisonTheorems.TCPresentation
