import Canon.Lemmas.ClassicalLanglands.DerivedTensor.FlatAdjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Annihilated

/-!
# The adjoint of tensoring followed by direct image along a closed embedding

Let `f : X ⟶ Y` be a closed embedding and `T` an `(f⁻¹R, R')`-bimodule on `X` whose tensor
products are annihilated by equations of `X`, as those with the transfer bimodule of a closed
immersion are. Then `N ↦ f_*(T ⊗ N)` is left adjoint to `M ↦ Hom(T, f⁻¹M)`; when `T` is flat from
the right this passes to derived categories.

## Main results

* `ClassicalLanglands.RelativeBimodule.embeddingImage`, `embeddingRestriction`: the two functors.
* `ClassicalLanglands.RelativeBimodule.embeddingAdjunction`: the adjunction.
* `ClassicalLanglands.RelativeBimodule.derivedEmbeddingAdjunction`: on derived categories.
-/

noncomputable section

universe w w' u

open CategoryTheory TopologicalSpace Opposite SheafOfModules Limits

namespace ClassicalLanglands.RelativeBimodule

section Composite

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {A : C ⥤ D} {B : D ⥤ E}
  {P : E ⥤ D} {H : D ⥤ C} (adj : A ⊣ H)
  (e : ∀ N M, (B.obj (A.obj N) ⟶ M) ≃ (A.obj N ⟶ P.obj M))

/-- Homomorphisms out of a composite are natural in the source. -/
private lemma symm_comp_of_natural
    (he : ∀ {N N' : C} {M : E} (a : N ⟶ N') (φ : B.obj (A.obj N') ⟶ M),
      e N M (B.map (A.map a) ≫ φ) = A.map a ≫ e N' M φ)
    {N N' : C} {M : E} (a : N ⟶ N') (g : N' ⟶ (P ⋙ H).obj M) :
    ((e N M).trans (adj.homEquiv N (P.obj M))).symm (a ≫ g) =
      (A ⋙ B).map a ≫ ((e N' M).trans (adj.homEquiv N' (P.obj M))).symm g := by
  rw [Equiv.symm_apply_eq, Equiv.trans_apply, Functor.comp_map, he, adj.homEquiv_naturality_left]
  exact congrArg (a ≫ ·) (((e N' M).trans (adj.homEquiv N' _)).apply_symm_apply g).symm

/-- Homomorphisms out of a composite are natural in the target. -/
private lemma trans_comp_of_natural
    (he : ∀ {N : C} {M M' : E} (h : B.obj (A.obj N) ⟶ M) (b : M ⟶ M'),
      e N M' (h ≫ b) = e N M h ≫ P.map b)
    {N : C} {M M' : E} (h : (A ⋙ B).obj N ⟶ M) (b : M ⟶ M') :
    ((e N M').trans (adj.homEquiv N (P.obj M'))) (h ≫ b) =
      ((e N M).trans (adj.homEquiv N (P.obj M))) h ≫ (P ⋙ H).map b := by
  refine Eq.trans ?_ (adj.homEquiv_naturality_right (e N M h) (P.map b))
  exact congrArg (adj.homEquiv N _) (he h b)

end Composite

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj)

/-- `N ↦ f_*(T ⊗ N)`. -/
abbrev embeddingImage : SheafOfModules.{u} R' ⥤ SheafOfModules.{u} R :=
  T.sheafTensorOnSheaves ⋙ inverseImagePushforward f R

/-- `M ↦ Hom(T, f⁻¹M)`. -/
abbrev embeddingRestriction : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R' :=
  inverseImageModules f R ⋙ T.sheafHom

variable (hf : Topology.IsClosedEmbedding f)

lemma pushforwardRestrict_map {N N' : SheafOfModules.{u} (inverseImageRing f R.obj)} (a : N ⟶ N')
    {M : SheafOfModules.{u} R} (φ : (inverseImagePushforward f R).obj N' ⟶ M) :
    pushforwardRestrict hf ((inverseImagePushforward f R).map a ≫ φ) =
      a ≫ pushforwardRestrict hf φ := by
  have := isIso_inverseImageModulesAdjunction_counit N hf.isInducing
  have := isIso_inverseImageModulesAdjunction_counit N' hf.isInducing
  refine (cancel_epi ((inverseImageModulesAdjunction f R).counit.app N)).1 ?_
  refine (IsIso.hom_inv_id_assoc _ _).trans ?_
  refine ((inverseImageModules f R).map_comp _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ pushforwardRestrict hf φ)
    ((inverseImageModulesAdjunction f R).counit_naturality a))
  exact (congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc _ _).symm).trans (Category.assoc _ _ _).symm

private lemma pushforwardRestrict_comp {N : SheafOfModules.{u} (inverseImageRing f R.obj)}
    {M M' : SheafOfModules.{u} R} (h : (inverseImagePushforward f R).obj N ⟶ M) (b : M ⟶ M') :
    pushforwardRestrict hf (h ≫ b) =
      pushforwardRestrict hf h ≫ (inverseImageModules f R).map b := by
  rw [pushforwardRestrict, Functor.map_comp]
  exact (Category.assoc _ _ _).symm

variable (hT : ∀ N : SheafOfModules.{u} R', IsAnnihilated (T.sheafTensorOnSheaves.obj N))

/-- **`N ↦ f_*(T ⊗ N)` is left adjoint to `M ↦ Hom(T, f⁻¹M)`.** -/
def embeddingAdjunction : T.embeddingImage ⊣ T.embeddingRestriction :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N M => ((hT N).homEquiv M hf).trans
        (T.sheafTensorAdjunction.homEquiv N ((inverseImageModules f R).obj M))
      homEquiv_naturality_left_symm := symm_comp_of_natural T.sheafTensorAdjunction
        (fun N M => (hT N).homEquiv M hf) fun a φ =>
          pushforwardRestrict_map hf (T.sheafTensorOnSheaves.map a) φ
      homEquiv_naturality_right := trans_comp_of_natural T.sheafTensorAdjunction
        (fun N M => (hT N).homEquiv M hf) fun h b => pushforwardRestrict_comp hf h b }

variable {T}

include hf in
/-- With `T` flat from the right, `N ↦ f_*(T ⊗ N)` is exact. -/
theorem IsStalkFlat.preservesFiniteLimits_colimits_embeddingImage (h : T.IsStalkFlat) :
    PreservesFiniteLimits T.embeddingImage ∧ PreservesFiniteColimits T.embeddingImage := by
  have := h.preservesFiniteLimits_sheafTensorOnSheaves
  have := h.preservesFiniteColimits_sheafTensorOnSheaves
  obtain ⟨h₁, h₂⟩ := preservesFiniteLimits_colimits_inverseImagePushforward R hf
  exact ⟨comp_preservesFiniteLimits _ _, comp_preservesFiniteColimits _ _⟩

variable (T) [HasDerivedCategory.{w'} (SheafOfModules.{u} R')]
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [PreservesFiniteLimits T.embeddingImage] [PreservesFiniteColimits T.embeddingImage]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]

/-- The exact functor `N ↦ f_*(T ⊗ N)` on derived categories is left adjoint to the derived
functor of `M ↦ Hom(T, f⁻¹M)`. -/
def derivedEmbeddingAdjunction :
    T.embeddingImage.mapDerivedCategory ⊣
      DerivedCategory.kInjectiveDerived T.embeddingRestriction :=
  (T.embeddingAdjunction hf hT).mapDerivedCategory

end ClassicalLanglands.RelativeBimodule

end
