import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Boundary
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Edge

/-!
# From the extension by zero to the direct image

Let `j : U → C` be an open immersion. The extension by zero `j_! F` of an étale sheaf is a subsheaf
of `j_* F` with the same sections over the étale schemes over `U`.

## Main definitions

* `ComplementaryLemmas.extensionByZeroToPush`: the maps `j_! F → j_* F`.
* `ComplementaryLemmas.forgetSupports`: the maps `R^n a_* (j_! F) → R^n (a ∘ j)_* F`.

## Main results

* `ComplementaryLemmas.exists_iso_image_forgetSupports`: if the complement of `U` is finite over `B`, then
  `R¹a_* (j_* F)` is the image of `R¹a_* (j_! F) → R¹(a ∘ j)_* F`.
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {U C : Scheme.{u}} (j : U ⟶ C) [IsOpenImmersion j]

/-- The functor from étale `U`-schemes to étale `C`-schemes is faithful. -/
instance faithful_etaleCompose : j.etaleCompose.Faithful where
  map_injective h := MorphismProperty.Over.Hom.ext (congrArg (fun f => f.left) h)

/-- The functor from étale `U`-schemes to étale `C`-schemes is full. -/
instance full_etaleCompose : j.etaleCompose.Full where
  map_surjective {V W} f := ⟨MorphismProperty.Over.homMk f.left <| by
    rw [← cancel_mono j, Category.assoc]
    exact MorphismProperty.Over.w f, rfl⟩

/-- Étale `U`-schemes are their own base changes along `j`. -/
def composeBaseChangeIso : 𝟭 U.Etale ≅ j.etaleCompose ⋙ j.etaleBaseChange :=
  let adj : j.etaleCompose ⊣ j.etaleBaseChange :=
    MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ j inferInstance trivial
  asIso adj.unit

/-- An étale `C`-scheme over `U` comes from an étale `U`-scheme. -/
theorem exists_iso_etaleCompose {V : C.Etale} (hV : Set.range V.hom ⊆ Set.range j) :
    ∃ W : U.Etale, Nonempty (j.etaleCompose.obj W ≅ V) := by
  have h := IsOpenImmersion.lift_fac j V.hom hV
  have : AlgebraicGeometry.Etale (IsOpenImmersion.lift j V.hom hV) :=
    MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _ j inferInstance
      (by rw [h]; exact V.prop)
  exact ⟨MorphismProperty.Over.mk ⊤ (IsOpenImmersion.lift j V.hom hV) this,
    ⟨MorphismProperty.Over.isoMk (Iso.refl _) ((Category.id_comp _).trans h.symm)⟩⟩

variable {j} in
/-- Other étale `C`-schemes do not map to étale `U`-schemes. -/
theorem isEmpty_costructuredArrow {V : C.Etaleᵒᵖ} (hV : ¬ Set.range V.unop.hom ⊆ Set.range j) :
    IsEmpty (CostructuredArrow j.etaleCompose.op V) :=
  ⟨fun c => hV (by
    rintro _ ⟨x, rfl⟩
    exact ⟨c.left.unop.hom (c.hom.unop.left x),
      congrArg (fun f => f x) (MorphismProperty.Over.w c.hom.unop)⟩)⟩

/-- Presheaves extend by zero along an open immersion. -/
instance hasPointwiseLeftKanExtension_etaleCompose {A : Type*} [Category* A] [HasInitial A]
    (P : U.Etaleᵒᵖ ⥤ A) : j.etaleCompose.op.HasPointwiseLeftKanExtension P := fun V => by
  by_cases hV : Set.range V.unop.hom ⊆ Set.range j
  · obtain ⟨W, ⟨e⟩⟩ := exists_iso_etaleCompose j hV
    rw [← j.etaleCompose.op.hasPointwiseLeftKanExtensionAt_iff_of_iso P e.symm.op]
    have : HasTerminal (CostructuredArrow j.etaleCompose.op (j.etaleCompose.op.obj (op W))) :=
      CostructuredArrow.mkIdTerminal.hasTerminal
    exact @hasColimit_of_domain_hasTerminal _ _ _ _ this _
  · have := isEmpty_costructuredArrow hV
    have := hasColimitsOfShape_of_equivalence (C := A) (equivalenceOfIsEmpty (Discrete PEmpty.{1})
      (CostructuredArrow j.etaleCompose.op V))
    infer_instance

/-- The isomorphism `F ≅ j^* j_* F`. -/
def restrictPushIso (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :
    F.obj ≅ j.etaleCompose.op ⋙ ((etalePush j).obj F).obj :=
  Functor.isoWhiskerRight (NatIso.op (composeBaseChangeIso j).symm) F.obj

/-- The map `j_! F → j_* F` before the sheafification. -/
def lanToPush (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :
    (j.etaleExtensionByZeroPresheaf _).obj F.obj ⟶ ((etalePush j).obj F).obj :=
  ((j.etaleCompose.op.lanAdjunction _).homEquiv _ _).symm (restrictPushIso j F).hom

/-- The natural maps `j_! F → j_* F`. -/
def extensionByZeroToPush : j.etaleExtensionByZero AddCommGrpCat.{u} ⟶ etalePush j where
  app F := ((sheafificationAdjunction _ _).homEquiv _ _).symm (lanToPush j F)
  naturality F G f := by
    refine ((sheafificationAdjunction _ _).homEquiv_naturality_left_symm _ _).symm.trans ?_
    refine Eq.trans ?_ ((sheafificationAdjunction _ _).homEquiv_naturality_right_symm _ _)
    refine congrArg _ ?_
    refine ((j.etaleCompose.op.lanAdjunction _).homEquiv_naturality_left_symm _ _).symm.trans ?_
    refine Eq.trans ?_ ((j.etaleCompose.op.lanAdjunction _).homEquiv_naturality_right_symm _ _)
    refine congrArg _ ?_
    ext W : 2
    exact (f.hom.naturality _).symm

variable {j} in
/-- The map `j_! F → j_* F` before the sheafification is an isomorphism over `U`. -/
theorem isIso_lanToPush_app (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) {V : C.Etale}
    (hV : Set.range V.hom ⊆ Set.range j) : IsIso ((lanToPush j F).app (op V)) := by
  obtain ⟨W, ⟨e⟩⟩ := exists_iso_etaleCompose j hV
  rw [NatTrans.isIso_app_iff_of_iso _ e.op]
  have h := congr_app (((j.etaleCompose.op.lanAdjunction _).homEquiv _ _).apply_symm_apply
    (restrictPushIso j F).hom) (op W)
  rw [Adjunction.homEquiv_unit, Functor.lanAdjunction_unit] at h
  have h1 : IsIso ((j.etaleCompose.op.lanUnit.app F.obj).app (op W)) := inferInstance
  have h2 : IsIso ((restrictPushIso j F).hom.app (op W)) := inferInstance
  rw [← h] at h2
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 h2

/-- The map `j_! F → j_* F` is a monomorphism. -/
instance mono_extensionByZeroToPush_app (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :
    Mono ((extensionByZeroToPush j).app F) := by
  have h (V : C.Etaleᵒᵖ) : Mono ((lanToPush j F).app V) := by
    by_cases hV : Set.range V.unop.hom ⊆ Set.range j
    · have := isIso_lanToPush_app F hV
      infer_instance
    · have : IsEmpty (CostructuredArrow j.etaleCompose.op V) := isEmpty_costructuredArrow hV
      refine IsZero.mono ((IsZero.iff_id_eq_zero _).2 ?_) _
      exact (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit j.etaleCompose.op F.obj
        V).hom_ext fun c => isEmptyElim c
  have : Mono (lanToPush j F) := NatTrans.mono_of_mono_app _
  change Mono (((sheafificationAdjunction C.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _
    ((etalePush j).obj F)).symm (lanToPush j F))
  rw [Adjunction.homEquiv_counit]
  infer_instance

variable {j} in
/-- The map `j_! F → j_* F` is surjective on sections over the étale schemes over `U`. -/
theorem surjective_extensionByZeroToPush (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    {V : C.Etale} (hV : Set.range V.hom ⊆ Set.range j) :
    Function.Surjective (((extensionByZeroToPush j).app F).hom.app (op V)) := by
  have h1 := isIso_lanToPush_app F hV
  have h := congr_app (((sheafificationAdjunction C.smallEtaleTopology AddCommGrpCat.{u}).homEquiv _
    ((etalePush j).obj F)).apply_symm_apply (lanToPush j F)) (op V)
  rw [Adjunction.homEquiv_unit] at h
  rw [← h] at h1
  have h2 := ((ConcreteCategory.isIso_iff_bijective _).1 h1).2
  intro s
  obtain ⟨t, ht⟩ := h2 s
  exact ⟨_, ht⟩

section HigherDirectImage

variable {B Z : Scheme.{u}} (a : C ⟶ B) (c : U ⟶ B) (h : j ≫ a = c)

/-- The natural maps `R^n a_* (j_! F) → R^n c_* F` for `c = a ∘ j`. For proper `a` these are the
maps from the higher direct images with proper support. -/
def forgetSupports (n : ℕ) :
    j.etaleExtensionByZero AddCommGrpCat.{u} ⋙ a.etaleHigherDirectImage n ⟶
      c.etaleHigherDirectImage n :=
  Functor.whiskerRight (extensionByZeroToPush j) _ ≫ higherDirectImageEdge j a c h n

/-- **The image of the cohomology with proper support**: if the complement of `U` in `C` is finite
over `B`, then `R¹a_* (j_* F)` is the image of `R¹a_* (j_! F) → R¹c_* F`. -/
theorem exists_iso_image_forgetSupports (i : Z ⟶ C) [IsClosedImmersion i] [IsFinite (i ≫ a)]
    (hi : (Set.range i)ᶜ ⊆ Set.range j) (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :
    ∃ e : (a.etaleHigherDirectImage 1).obj ((etalePush j).obj F) ≅
        image ((forgetSupports j a c h 1).app F),
      e.hom ≫ image.ι _ = (higherDirectImageEdge j a c h 1).app F := by
  let f := (a.etaleHigherDirectImage 1).map ((extensionByZeroToPush j).app F)
  have : Epi f := epi_etaleHigherDirectImage_one_map (i := i) a _ fun V hV =>
    surjective_extensionByZeroToPush F (hV.subset_compl_right.trans hi)
  have : StrongEpi f := strongEpi_of_epi f
  exact ⟨image.isoStrongEpiMono f ((higherDirectImageEdge j a c h 1).app F) rfl,
    image.isoStrongEpiMono_hom_comp_ι _ _ _⟩

end HigherDirectImage

end ComplementaryLemmas
