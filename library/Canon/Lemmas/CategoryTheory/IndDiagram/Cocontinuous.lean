/-
Right exact functors become cocontinuous on ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.Bilinear
import Canon.Lemmas.CategoryTheory.IndDiagram.Continuous
import Canon.Lemmas.CategoryTheory.IndDiagram.Linear

/-!
# Cocontinuous functors on filtered diagrams

Let `M`, `N` and `P` be essentially small linear categories with finite colimits.

* `CategoryTheory.IndDiagram.isLocallyFinitelyPresentable`: the filtered diagrams in `M` form a
  locally finitely presentable category.
* `CategoryTheory.IndDiagram.isCocontinuousLinear_map`,
  `CategoryTheory.IndDiagram.isCocontinuousBilinear_map₂`: a functor of one or two variables that is
  right exact and linear in each is cocontinuous and linear in each on filtered diagrams.
-/

universe u

namespace CategoryTheory.IndDiagram

open Limits PrTensor TensorCat SharedLemmasB.IndCompletions

section Presentable

variable {M : Type (u + 1)} [Category.{u} M] [EssentiallySmall.{u} M] [HasFiniteColimits M]

omit [EssentiallySmall.{u} M] in
instance hasColimits : HasColimitsOfSize.{u, u} (IndDiagram M) :=
  Adjunction.has_colimits_of_equivalence toInd

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- The filtered diagrams in an essentially small category with finite colimits form a locally
finitely presentable category. -/
instance isLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{u} (IndDiagram M) := by
  have h := isIndCompletion_embed (M := M)
  refine { exists_generator := ⟨(embed (M := M)).essImage, inferInstance, ?_, fun Y => ?_⟩ }
  · rintro X ⟨x, ⟨e⟩⟩
    have : IsCardinalPresentable (embed.obj x) Cardinal.aleph0.{u} := h.isFinitelyPresentable_obj x
    exact isCardinalPresentable_of_iso e _
  · exact ⟨Y.J, inferInstance, (isCardinalFiltered_aleph0_iff Y.J).2 inferInstance, ⟨{
      diag := Y.F ⋙ embed
      ι := Y.cocone.ι
      isColimit := Y.isColimitCocone
      prop_diag_obj := fun j => embed.obj_mem_essImage (Y.F.obj j) }⟩⟩

instance isLocallyPresentable : IsLocallyPresentable.{u} (IndDiagram M) :=
  ⟨_, Cardinal.fact_isRegular_aleph0, inferInstance⟩

end Presentable

section Functors

variable {k : Type u} [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- The objects of `M` are closed under finite colimits among the filtered diagrams. -/
instance preservesFiniteColimits_embed : PreservesFiniteColimits (embed (M := M)) :=
  have : PreservesFiniteColimits (embed ⋙ toInd (M := M)) :=
    preservesFiniteColimits_of_natIso embedCompToInd.symm
  preservesFiniteColimits_of_reflects_of_preserves embed toInd

variable (k M) in
theorem isRightExactLinear_embed : IsRightExactLinear k (embed (M := M)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

variable [EssentiallySmall.{u} M] [HasFiniteColimits M] [HasFiniteColimits N]

/-- A right exact linear functor is cocontinuous and linear on diagrams. -/
theorem isCocontinuousLinear_map {Φ : M ⥤ N} (hΦ : IsRightExactLinear k Φ) :
    IsCocontinuousLinear k (map Φ) := by
  have hI := isIndCompletion_embed (M := M)
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_isCocontinuousLinear hI (isRightExactLinear_embed k M)
    (hΦ.comp (isRightExactLinear_embed k N))
  have := hG.2.2
  obtain ⟨γ, hγ⟩ := (whiskerLeft_bijective hI G (map Φ)).2 (e ≪≫ (embedCompMap Φ).symm).hom
  have := isIso_of_isIso_embed γ (fun X => ⟨isColimitOfPreserves G X.isColimitCocone⟩)
    (fun X => ⟨isColimitMap Φ X⟩) fun m => by
      have : γ.app (embed.obj m) = (e ≪≫ (embedCompMap Φ).symm).hom.app m :=
        NatTrans.congr_app hγ m
      rw [this]
      infer_instance
  exact hG.of_iso (asIso γ)

variable [EssentiallySmall.{u} N] [HasFiniteColimits P]

/-- A functor of two variables that is right exact and linear in each is cocontinuous and linear in
each on diagrams. -/
theorem isCocontinuousBilinear_map₂ {T : M ⥤ N ⥤ P} (hT : IsRightExactBilinear k T) :
    IsCocontinuousBilinear k (map₂ T) := by
  have hI := isIndCompletion_embed (M := M)
  have hJ := isIndCompletion_embed (M := N)
  have hF : IsRightExactBilinear k (T ⋙ (Functor.whiskeringRight N P (IndDiagram P)).obj embed) :=
    ⟨fun m => (hT.1 m).comp (isRightExactLinear_embed k P),
      fun n => (hT.2 n).comp (isRightExactLinear_embed k P)⟩
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_isCocontinuousBilinear hI (isRightExactLinear_embed k M) hJ
    (isRightExactLinear_embed k N) hF
  have h₁ := fun m => (hG.1 m).2.2
  have h₂ := fun n => (hG.2 n).2.2
  obtain ⟨γ, hγ⟩ := (whiskerLeft₂_bijective hI hJ G (map₂ T)).2 (e ≪≫ compEmbedIso T).hom
  have (m : M) : IsIso (γ.app (embed.obj m)) :=
    isIso_of_isIso_embed _ (fun Y => ⟨isColimitOfPreserves (G.obj _) Y.isColimitCocone⟩)
      (fun Y => ⟨isColimitMapRight T _ Y⟩) fun n => by
        have : (γ.app (embed.obj m)).app (embed.obj n) = ((e ≪≫ compEmbedIso T).hom.app m).app n :=
          NatTrans.congr_app (NatTrans.congr_app hγ m) n
        rw [this]
        infer_instance
  have (Y : IndDiagram N) : IsIso (((flipFunctor _ _ _).map γ).app Y) :=
    isIso_of_isIso_embed _ (fun X => ⟨isColimitOfPreserves (G.flip.obj Y) X.isColimitCocone⟩)
      (fun X => ⟨isColimitMapLeft T X Y⟩) fun m =>
        inferInstanceAs (IsIso ((γ.app (embed.obj m)).app Y))
  have (X : IndDiagram M) : IsIso (γ.app X) :=
    have (Y : IndDiagram N) : IsIso ((γ.app X).app Y) :=
      inferInstanceAs (IsIso ((((flipFunctor _ _ _).map γ).app Y).app X))
    NatIso.isIso_of_isIso_app _
  have := NatIso.isIso_of_isIso_app γ
  exact .of_iso (asIso γ) hG

end Functors

end CategoryTheory.IndDiagram
