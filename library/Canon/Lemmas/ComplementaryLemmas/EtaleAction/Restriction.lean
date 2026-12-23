import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Canon.Lemmas.ComplementaryLemmas.EtaleAction.DerivedMap
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

/-!
# Restriction of étale sheaves along an isomorphism of schemes

An isomorphism `φ : X ⟶ Y` of schemes gives an equivalence `V ↦ (V → X → Y)` of the small étale
sites, hence a restriction functor of étale sheaves.

## Main definitions

* `ComplementaryLemmas.EtaleAction.restrict`: the restriction functor.
* `ComplementaryLemmas.EtaleAction.restrictId`, `ComplementaryLemmas.EtaleAction.restrictComp`: restriction along
  identities and compositions.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

namespace ComplementaryLemmas.EtaleAction

variable {X Y Z : Scheme.{u}}

/-- A sieve on an étale scheme covers if and only if the images of its members cover. -/
theorem mem_smallEtaleTopology_iff {V : X.Etale} (S : Sieve V) : S ∈ X.smallEtaleTopology V ↔
    ∀ x : V.left, ∃ (W : X.Etale) (g : W ⟶ V), S g ∧ x ∈ Set.range g.left := by
  have hS : Sieve.ofArrows (fun a : Σ W : X.Etale, {g : W ⟶ V // S g} ↦ a.1) (fun a ↦ a.2.1) =
      S := by
    refine le_antisymm ((Sieve.generate_le_iff _ _).2 ?_) fun W g hg ↦
      Sieve.ofArrows_mk _ _ (⟨W, ⟨g, hg⟩⟩ : Σ W : X.Etale, {g : W ⟶ V // S g})
    rintro _ _ ⟨a⟩
    exact a.2.2
  have h := ofArrows_mem_smallEtaleTopology_iff
    fun a : Σ W : X.Etale, {g : W ⟶ V // S g} ↦ a.2.1
  rw [hS] at h
  rw [h, Set.eq_univ_iff_forall]
  exact forall_congr' fun x ↦ by
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, a.2.1, a.2.2, ha⟩, fun ⟨W, g, hg, hx⟩ ↦ ⟨⟨W, ⟨g, hg⟩⟩, hx⟩⟩

/-- Restriction along an isomorphism is an equivalence of the étale sites. -/
instance isEquivalence_etaleCompose (φ : X ⟶ Y) [IsIso φ] : φ.etaleCompose.IsEquivalence where
  faithful := ⟨fun h ↦ MorphismProperty.Over.Hom.ext (congrArg (fun k ↦ k.left) h)⟩
  full := ⟨fun {V W} f ↦ ⟨MorphismProperty.Over.homMk f.left ((cancel_mono φ).1
    ((Category.assoc _ _ _).trans (MorphismProperty.Over.w f))) trivial,
      MorphismProperty.Over.Hom.ext rfl⟩⟩
  essSurj := ⟨fun V ↦ ⟨MorphismProperty.Over.mk ⊤ (V.hom ≫ inv φ) inferInstance,
    ⟨MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ V.hom = (V.hom ≫ inv φ) ≫ φ
      simp)⟩⟩⟩

instance isDenseSubsite_etaleCompose (φ : X ⟶ Y) [IsIso φ] :
    φ.etaleCompose.IsDenseSubsite X.smallEtaleTopology Y.smallEtaleTopology where
  functorPushforward_mem_iff {W S} := by
    rw [mem_smallEtaleTopology_iff, mem_smallEtaleTopology_iff]
    refine forall_congr' fun x ↦ ⟨?_, fun ⟨V, g, hg, hx⟩ ↦
      ⟨_, φ.etaleCompose.map g, S.image_mem_functorPushforward _ hg, hx⟩⟩
    rintro ⟨V, _, ⟨V', g, h, hg, rfl⟩, y, hy⟩
    exact ⟨V', g, hg, h.left y, hy⟩

variable (φ : X ⟶ Y) [IsIso φ]

instance hasLimitsOfShape_structuredArrow (W : Y.Etaleᵒᵖ) :
    HasLimitsOfShape (StructuredArrow W φ.etaleCompose.op) AddCommGrpCat.{u} := by
  have : φ.etaleCompose.op.IsRightAdjoint := inferInstance
  have := isRightAdjoint_iff_hasInitial_structuredArrow.1 this
  exact ⟨fun _ ↦ inferInstance⟩

/-- The restriction `φ^*F` of an étale sheaf along an isomorphism `φ`: the sections of `φ^*F` over
`V → X` are those of `F` over `V → X → Y`. -/
abbrev restrict : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⥤
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  φ.etaleCompose.sheafPushforwardContinuous AddCommGrpCat.{u} _ _

instance : (restrict φ).Additive where

/-- The étale site of the identity. -/
def etaleComposeId : (𝟙 X : X ⟶ X).etaleCompose ≅ 𝟭 X.Etale :=
  NatIso.ofComponents (fun V ↦ MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ V.hom = V.hom ≫ 𝟙 _
    simp)) fun f ↦ MorphismProperty.Over.Hom.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The étale sites of a composition. -/
def etaleComposeComp (φ : X ⟶ Y) [IsIso φ] (ψ : Y ⟶ Z) [IsIso ψ] :
    φ.etaleCompose ⋙ ψ.etaleCompose ≅ (φ ≫ ψ).etaleCompose :=
  NatIso.ofComponents (fun V ↦ MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ V.hom ≫ φ ≫ ψ = (V.hom ≫ φ) ≫ ψ
    simp)) fun f ↦ MorphismProperty.Over.Hom.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Restriction along the identity. -/
def restrictId : restrict (𝟙 X) ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' etaleComposeId _ _

/-- Restriction along a composition. -/
def restrictComp (ψ : Y ⟶ Z) [IsIso ψ] : restrict ψ ⋙ restrict φ ≅ restrict (φ ≫ ψ) :=
  Functor.sheafPushforwardContinuousComp' (etaleComposeComp φ ψ) _ _ _ _

end ComplementaryLemmas.EtaleAction
