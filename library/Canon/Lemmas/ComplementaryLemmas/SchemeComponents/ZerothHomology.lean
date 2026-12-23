import Canon.Lemmas.ComplementaryLemmas.SchemeComponents.Product
import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-!
# The rational homology of schemes in degree `0`

The free `ℚ`-vector space on the connected components of a scheme over an algebraically closed
field `k`, with its Künneth formula.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open scoped TensorProduct

namespace ComplementaryLemmas.SchemeComponents

variable {k : Type} [Field k]

/-- `H₀(X, ℚ)`: the free vector space on the connected components of `X`. -/
def homology (X : Over (Spec (.of k))) : ModuleCat.{0} ℚ :=
  (ModuleCat.free ℚ).obj (ConnectedComponents X.left)

/-- The class of a component. -/
def cls {X : Over (Spec (.of k))} (c : ConnectedComponents X.left) : homology X :=
  ModuleCat.freeMk c

/-- `H₀(X, ℚ) → H₀(Y, ℚ)`. -/
def push {X Y : Over (Spec (.of k))} (u : X ⟶ Y) : homology X ⟶ homology Y :=
  (ModuleCat.free ℚ).map (↾map u.left)

@[ext]
lemma hom_ext {X : Over (Spec (.of k))} {V : ModuleCat.{0} ℚ} {f g : homology X ⟶ V}
    (h : ∀ c, f (cls c) = g (cls c)) : f = g :=
  ModuleCat.free_hom_ext h

lemma push_cls {X Y : Over (Spec (.of k))} (u : X ⟶ Y) (c : ConnectedComponents X.left) :
    push u (cls c) = cls (map u.left c) :=
  ModuleCat.free_map_apply _ c

lemma map_map {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) (c : ConnectedComponents X) :
    map g (map f c) = map (f ≫ g) c := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

lemma push_id (X : Over (Spec (.of k))) : push (𝟙 X) = 𝟙 _ := by
  ext c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact push_cls _ _

lemma push_comp {X Y Z : Over (Spec (.of k))} (u : X ⟶ Y) (v : Y ⟶ Z) :
    push (u ≫ v) = push u ≫ push v := by
  ext c
  rw [push_cls, ModuleCat.comp_apply, push_cls, push_cls, map_map]
  rfl

/-- The spectrum of a field has one component. -/
@[implicit_reducible]
def uniqueBase : Unique (ConnectedComponents (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :=
  letI : Unique (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Unique (PrimeSpectrum k))
  { default := ConnectedComponents.mk default
    uniq := fun c => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      exact congrArg ConnectedComponents.mk (Subsingleton.elim x default) }

attribute [local instance] uniqueBase

/-- `H₀(Spec k, ℚ) = ℚ`. -/
def baseIso : homology (𝟙_ (Over (Spec (CommRingCat.of k)))) ≅ 𝟙_ _ :=
  (ModuleCat.free ℚ).mapIso (Equiv.ofUnique _ PUnit).toIso ≪≫
    (Functor.Monoidal.εIso (ModuleCat.free ℚ)).symm

lemma baseIso_hom (c : ConnectedComponents (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    baseIso.hom (cls c) = (1 : ℚ) :=
  (congrArg (Functor.OplaxMonoidal.η (ModuleCat.free ℚ)) (ModuleCat.free_map_apply _ c)).trans
    (ModuleCat.free_η_freeMk ℚ _)

lemma isZero_homology (X : Over (Spec (.of k))) [IsEmpty X.left] : IsZero (homology X) := by
  have : IsEmpty (ConnectedComponents X.left) := ConnectedComponents.surjective_coe.isEmpty
  have : Subsingleton (homology X) :=
    inferInstanceAs (Subsingleton (ConnectedComponents X.left →₀ ℚ))
  exact ModuleCat.isZero_of_subsingleton _

lemma isIso_push_line {L Y : Over (Spec (.of k))} (p : L ⟶ Y)
    (e : L.left ≅ 𝔸(PUnit.{1}; Y.left)) (he : e.hom ≫ 𝔸(PUnit.{1}; Y.left) ↘ Y.left = p.left) :
    IsIso (push p) := by
  have : IsIso (↾map p.left) := (isIso_iff_bijective _).2 (bijective_line p.left e he)
  exact inferInstanceAs (IsIso ((ModuleCat.free ℚ).map _))

lemma nonempty_isColimit_push {X Y Z : Over (Spec (.of k))} (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsColimit (BinaryCofan.mk i j)) :
    Nonempty (IsColimit (BinaryCofan.mk (push i) (push j))) := by
  obtain ⟨hc⟩ := nonempty_isColimit i.left j.left
    (mapIsColimitOfPreservesOfIsColimit (Over.forget _) i j h)
  have : PreservesColimitsOfSize.{0, 0} (ModuleCat.free ℚ) :=
    (ModuleCat.adj ℚ).leftAdjoint_preservesColimits
  exact ⟨mapIsColimitOfPreservesOfIsColimit (ModuleCat.free ℚ) _ _ hc⟩

variable [IsAlgClosed k]

/-- The Künneth formula in degree `0`. -/
def prodIso (X Y : Over (Spec (.of k))) [QuasiCompact X.hom] :
    homology (X ⊗ Y) ≅ homology X ⊗ homology Y :=
  (ModuleCat.free ℚ).mapIso (Equiv.ofBijective _ (bijective_fst_snd X.hom Y.hom)).toIso ≪≫
    (Functor.Monoidal.μIso (ModuleCat.free ℚ) (ConnectedComponents X.left)
      (ConnectedComponents Y.left)).symm

lemma prodIso_hom (X Y : Over (Spec (.of k))) [QuasiCompact X.hom]
    (c : ConnectedComponents (X ⊗ Y).left) :
    (prodIso X Y).hom (cls c) =
      cls (X := X) (map (pullback.fst X.hom Y.hom) c) ⊗ₜ[ℚ]
        cls (X := Y) (map (pullback.snd X.hom Y.hom) c) :=
  (congrArg (Functor.OplaxMonoidal.δ (ModuleCat.free ℚ) (ConnectedComponents X.left)
    (ConnectedComponents Y.left)) (ModuleCat.free_map_apply _ c)).trans (ModuleCat.free_δ_freeMk ℚ
      ((map (pullback.fst X.hom Y.hom) c, map (pullback.snd X.hom Y.hom) c) :
        ConnectedComponents X.left ⊗ ConnectedComponents Y.left))

lemma push_whiskerRight {X Y : Over (Spec (.of k))} (u : X ⟶ Y) (Z : Over (Spec (.of k)))
    [QuasiCompact X.hom] [QuasiCompact Y.hom] :
    push (u ▷ Z) ≫ (prodIso Y Z).hom = (prodIso X Z).hom ≫ push u ▷ _ := by
  ext c
  rw [ModuleCat.comp_apply, push_cls, prodIso_hom, ModuleCat.comp_apply, prodIso_hom,
    ModuleCat.MonoidalCategory.whiskerRight_apply, push_cls, map_map, map_map, map_map,
    Over.whiskerRight_left_fst, Over.whiskerRight_left_snd]

lemma push_leftUnitor (X : Over (Spec (.of k))) [QuasiCompact (𝟙_ (Over (Spec (.of k)))).hom] :
    push (λ_ X).hom = (prodIso (𝟙_ _) X).hom ≫ baseIso.hom ▷ _ ≫ (λ_ _).hom := by
  ext c
  rw [push_cls, ModuleCat.comp_apply, ModuleCat.comp_apply, prodIso_hom,
    ModuleCat.MonoidalCategory.whiskerRight_apply, baseIso_hom, Over.leftUnitor_hom_left]
  exact (one_smul ℚ _).symm

lemma push_rightUnitor (X : Over (Spec (.of k))) [QuasiCompact X.hom] : push (ρ_ X).hom =
    (prodIso X (𝟙_ _)).hom ≫ _ ◁ baseIso.hom ≫ (ρ_ _).hom := by
  ext c
  rw [push_cls, ModuleCat.comp_apply, ModuleCat.comp_apply, prodIso_hom,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, baseIso_hom, Over.rightUnitor_hom_left]
  exact (one_smul ℚ _).symm

lemma push_associator (X Y Z : Over (Spec (.of k))) [QuasiCompact X.hom] [QuasiCompact Y.hom]
    [QuasiCompact (X ⊗ Y).hom] :
    push (α_ X Y Z).hom ≫ (prodIso X (Y ⊗ Z)).hom ≫ _ ◁ (prodIso Y Z).hom =
      (prodIso (X ⊗ Y) Z).hom ≫ (prodIso X Y).hom ▷ _ ≫ (α_ _ _ _).hom := by
  ext c
  rw [ModuleCat.comp_apply, push_cls, ModuleCat.comp_apply, prodIso_hom,
    ModuleCat.MonoidalCategory.whiskerLeft_apply, prodIso_hom, ModuleCat.comp_apply, prodIso_hom,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply, prodIso_hom,
    map_map, map_map, map_map, map_map, map_map]
  have h₁ : map ((α_ X Y Z).hom.left ≫ pullback.fst X.hom (Y ⊗ Z).hom) c =
      map (pullback.fst X.hom Y.hom) (map (pullback.fst (X ⊗ Y).hom Z.hom) c) :=
    (congrArg (map · c) (Over.associator_hom_left_fst X Y Z)).trans (map_map _ _ c).symm
  have h₂ : map ((α_ X Y Z).hom.left ≫ pullback.snd X.hom (Y ⊗ Z).hom ≫
      pullback.fst Y.hom Z.hom) c =
      map (pullback.snd X.hom Y.hom) (map (pullback.fst (X ⊗ Y).hom Z.hom) c) :=
    (congrArg (map · c) (Over.associator_hom_left_snd_fst X Y Z)).trans (map_map _ _ c).symm
  have h₃ : map ((α_ X Y Z).hom.left ≫ pullback.snd X.hom (Y ⊗ Z).hom ≫
      pullback.snd Y.hom Z.hom) c = map (pullback.snd (X ⊗ Y).hom Z.hom) c :=
    congrArg (map · c) (Over.associator_hom_left_snd_snd X Y Z)
  rw [h₁, h₂, h₃]
  rfl

end ComplementaryLemmas.SchemeComponents
