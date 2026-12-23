/-
Kernels are composed with the identity kernel as a two-sided unit.
-/
import Canon.Lemmas.ComplementaryLemmas.TensorSections
import Canon.Lemmas.ComplementaryLemmas.TwoFiberProduct.Units

/-!
# The composition of kernels

The laws of the compactly supported direct image make the identity kernels `Δ_!Λ` two-sided units of
the composition of kernels. For a map that is an open part of a proper one, they determine the compactly
supported direct image.
-/

universe w u v u₂ v₂

noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory
open CategoryTheory.Functor (fiberProduct fiberProductFst fiberProductSnd fiberProductDiag
  fiberProductProj13)
open AlgebraicGeometry.Perfectoid AlgebraicGeometry.Perfectoid.PerfdData
open AlgebraicGeometry.Perfectoid.PerfdData.CompactifiableKernels
open ComplementaryLemmas.TwoFiberProduct

namespace ComplementaryLemmas.KernelComposition

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {sm : CohomologicalSmoothness C}
  {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory (D X)]
  {T : P.SheafTheory sm D} (K : CompactifiableKernels T) {S : Cᵒᵖ ⥤ Cat.{v, v}}

/-- `Rπ_! Rs_! ≅ id` for a section `s` of `π`. -/
def lowerShriekSection {X Y : Cᵒᵖ ⥤ Cat.{v, v}} {s : X ⟶ Y} {q : Y ⟶ X} (h : s ≫ q = 𝟙 X)
    (hs : K.IsCompactifiable s) (hq : K.IsCompactifiable q) :
    K.lowerShriek s hs ⋙ K.lowerShriek q hq ≅ 𝟭 (D X) :=
  have e {f g : X ⟶ X} (h : f = g) (hf : K.IsCompactifiable f) (hg : K.IsCompactifiable g) :
      K.lowerShriek f hf = K.lowerShriek g hg := by subst h; rfl
  (K.nonempty_lowerShriek_comp s q hs hq).some.symm ≪≫ eqToIso (e h _ (K.isCompactifiable_id X)) ≪≫
    (K.nonempty_lowerShriek_id X).some

/-- `s^* q^* ≅ id` for a section `s` of `q`. -/
def pullbackSection (T : P.SheafTheory sm D) {X Y : Cᵒᵖ ⥤ Cat.{v, v}} {s : X ⟶ Y} {q : Y ⟶ X}
    (h : s ≫ q = 𝟙 X) : T.pullback q ⋙ T.pullback s ≅ 𝟭 (D X) :=
  (T.pullbackComp s q).symm ≪≫ eqToIso (by rw [h]) ≪≫ T.pullbackId X

/-- `Rq_!N ⊗ M ≅ Rq_!(N ⊗ q^*M)`. -/
def tensorLeftPush {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (q : X ⟶ Y) (hq : K.IsCompactifiable q) (N : D X) :
    tensorLeft ((K.lowerShriek q hq).obj N) ≅
      T.pullback q ⋙ tensorLeft N ⋙ K.lowerShriek q hq :=
  (sectRTensor (K.lowerShriek q hq) (𝟭 _) (𝟭 _) N).symm ≪≫
    Functor.isoWhiskerLeft (Prod.sectR N _) (K.nonempty_projection q hq).some.symm ≪≫
    sectRTensor (𝟭 _) (T.pullback q) (K.lowerShriek q hq) N

/-- `Rs_!Λ ⊗ M ≅ Rs_!s^*M`. -/
def tensorLeftLowerShriek {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (s : X ⟶ Y) (hs : K.IsCompactifiable s) :
    tensorLeft ((K.lowerShriek s hs).obj (𝟙_ (D X))) ≅ T.pullback s ⋙ K.lowerShriek s hs :=
  tensorLeftPush K s hs (𝟙_ (D X)) ≪≫ Functor.isoWhiskerLeft (T.pullback s)
    (Functor.isoWhiskerRight (leftUnitorNatIso _) (K.lowerShriek s hs))

/-- The identity kernel is a left unit of the composition. -/
theorem nonempty_id_comp (X Y : (K.IsAdmissible S).FullSubcategory) :
    Nonempty (Prod.sectR (K.id X) (D (fiberProduct X.obj.hom Y.obj.hom)) ⋙ K.comp X X Y ≅ 𝟭 _) := by
  obtain ⟨i⟩ := K.nonempty_pullback_monoidal (fiberProductFst X.obj.hom Y.obj.hom)
  have hsq := isTwoCartesian_unitLeft X.obj.hom Y.obj.hom
  have hΔ : K.IsCompactifiable (fiberProductDiag X.obj.hom) := isCompactifiable_diag X.property
  have hs := (K.isCompactifiable_of_isTwoCartesian hsq).1 hΔ
  obtain ⟨bc⟩ := K.nonempty_baseChange hsq hΔ
  -- `π₁₂^*Δ_!Λ ≅ s_!Λ`
  have θ : (T.pullback (fiberProductFst (fiberProductSnd X.obj.hom X.obj.hom)
      (fiberProductFst X.obj.hom Y.obj.hom))).obj (K.id X) ≅
      (K.lowerShriek _ hs).obj (𝟙_ _) :=
    bc.app (𝟙_ _) ≪≫ (K.lowerShriek _ hs).mapIso (Functor.Monoidal.εIso _).symm
  have hp := isCompactifiable_proj13 (f := X.obj.hom) X.property Y.property
  have e₁ := tensorLeftLowerShriek K (unitLeft X.obj.hom Y.obj.hom) hs
  have h : unitLeft X.obj.hom Y.obj.hom ≫ fiberProductSnd _ _ = 𝟙 _ := by
    simp only [unitLeft, liftOfIso_snd]
  exact ⟨sectRTensor _ _ _ _ ≪≫ Functor.isoWhiskerLeft (T.pullback (fiberProductSnd _ _))
      (Functor.isoWhiskerRight ((curriedTensor _).mapIso θ ≪≫ e₁) (K.lowerShriek _ hp)) ≪≫
    Functor.isoWhiskerRight (pullbackSection T h)
      (K.lowerShriek _ hs ⋙ K.lowerShriek _ hp) ≪≫
    lowerShriekSection K (unitLeft_proj13 _ _) hs hp⟩

/-- `M ⊗ Rs_!Λ ≅ Rs_!s^*M`. -/
def tensorRightLowerShriek {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (s : X ⟶ Y) (hs : K.IsCompactifiable s) :
    tensorRight ((K.lowerShriek s hs).obj (𝟙_ (D X))) ≅ T.pullback s ⋙ K.lowerShriek s hs :=
  (sectLTensor (𝟭 _) (K.lowerShriek s hs) (𝟭 _) (𝟙_ (D X))).symm ≪≫
    Functor.isoWhiskerLeft (Prod.sectL _ (𝟙_ _)) (K.nonempty_projection' s hs).some.symm ≪≫
    sectLTensor (T.pullback s) (𝟭 _) (K.lowerShriek s hs) (𝟙_ (D X)) ≪≫
    Functor.isoWhiskerLeft (T.pullback s)
      (Functor.isoWhiskerRight (rightUnitorNatIso _) (K.lowerShriek s hs))

/-- The identity kernel is a right unit of the composition. -/
theorem nonempty_comp_id (X Y : (K.IsAdmissible S).FullSubcategory) :
    Nonempty (Prod.sectL (D (fiberProduct X.obj.hom Y.obj.hom)) (K.id Y) ⋙ K.comp X Y Y ≅ 𝟭 _) := by
  obtain ⟨i⟩ := K.nonempty_pullback_monoidal (fiberProductSnd X.obj.hom Y.obj.hom)
  have hsq := isTwoCartesian_unitRight X.obj.hom Y.obj.hom
  have hΔ : K.IsCompactifiable (fiberProductDiag Y.obj.hom) := isCompactifiable_diag Y.property
  have hs := (K.isCompactifiable_of_isTwoCartesian hsq).1 hΔ
  obtain ⟨bc⟩ := K.nonempty_baseChange hsq hΔ
  -- `π₂₃^*Δ_!Λ ≅ s_!Λ`
  have θ : (T.pullback (fiberProductSnd (fiberProductSnd X.obj.hom Y.obj.hom)
      (fiberProductFst Y.obj.hom Y.obj.hom))).obj (K.id Y) ≅
      (K.lowerShriek _ hs).obj (𝟙_ _) :=
    bc.app (𝟙_ _) ≪≫ (K.lowerShriek _ hs).mapIso (Functor.Monoidal.εIso _).symm
  have hp := isCompactifiable_proj13 (f := X.obj.hom) Y.property Y.property
  have e₁ := tensorRightLowerShriek K (unitRight X.obj.hom Y.obj.hom) hs
  have h : unitRight X.obj.hom Y.obj.hom ≫ fiberProductFst _ _ = 𝟙 _ := by
    simp only [unitRight, liftOfIso_fst]
  exact ⟨sectLTensor _ _ _ _ ≪≫ Functor.isoWhiskerLeft (T.pullback (fiberProductFst _ _))
      (Functor.isoWhiskerRight ((curriedTensor _).flip.mapIso θ ≪≫ e₁) (K.lowerShriek _ hp)) ≪≫
    Functor.isoWhiskerRight (pullbackSection T h)
      (K.lowerShriek _ hs ⋙ K.lowerShriek _ hp) ≪≫
    lowerShriekSection K (unitRight_proj13 _ _) hs hp⟩

/-- `Rf_! ≅ Rp_* j_!` for an open part `f = p ∘ j` of a proper map `p`. -/
theorem nonempty_lowerShriek_iso {F : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} (p : F ⋙ typeToCat ⟶ Y)
    (hp : K.IsCompactifiable p) (hp' : ∀ (T : C) (t : Y.obj (op T)),
      P.IsProper (Y.fiberProj (Functor.whiskerRight p Cat.objects) t)) (U : Subfunctor F)
    (hU : P.IsOpenSubfunctor U) : Nonempty (K.lowerShriek
      (Functor.whiskerRight U.ι typeToCat ≫ p)
        (K.isCompactifiable_comp (K.isCompactifiable_of_isOpen U hU) hp) ≅
          T.extZero U hU ⋙ T.pushforward p) := by
  obtain ⟨e₁⟩ := K.nonempty_lowerShriek_comp _ p (K.isCompactifiable_of_isOpen U hU) hp
  obtain ⟨e₂⟩ := K.nonempty_lowerShriek_open U hU
  obtain ⟨e₃⟩ := K.nonempty_lowerShriek_proper p hp hp'
  exact ⟨e₁ ≪≫ Functor.isoWhiskerRight e₂ _ ≪≫ Functor.isoWhiskerLeft _ e₃⟩

end ComplementaryLemmas.KernelComposition
