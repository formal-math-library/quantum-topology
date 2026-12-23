import Canon.HigherFusion.Condensation.Proofs.Restriction.MorphismMaps
import Canon.Lemmas.HigherFusion.Condensation.EnrichedNerve

/-!
# Pairs of morphisms along a family of maps over a base

Let an enriched category `C` act on a family `x` over the base, by an identity-preserving and
composition-preserving map from its morphisms to the maps over the base, and let `s i : x i ⟶ y i`
be maps over it. A pair of a morphism of `C` and a map between the members of `y` agrees when the
two composites with the maps `s` are equal. The pairs that agree form an enriched category, with
projections to `C` and to the family `y`.

## Main definitions

* `HigherFusion.Condensation.Pairs φ s`: the category of pairs, with `Pairs.fstFunctor` and
  `Pairs.sndFunctor`.
-/

open CategoryTheory MonoidalCategory Limits

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)} {C : Type u}
  [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]

/-- An associative law applies to three maps into the factors. -/
theorem comp_assoc_tensorHom {V : Type*} [Category V] [MonoidalCategory V]
    {P Q R P' Q' R' S T U : V} {c₁ : P' ⊗ Q' ⟶ S} {c₂ : S ⊗ R' ⟶ T} {c₃ : Q' ⊗ R' ⟶ U}
    {c₄ : P' ⊗ U ⟶ T} (h : (α_ P' Q' R').inv ≫ c₁ ▷ R' ≫ c₂ = P' ◁ c₃ ≫ c₄) {a : P ⟶ P'}
    {b : Q ⟶ Q'} {c : R ⟶ R'} :
    (α_ P Q R).inv ≫ (((a ⊗ₘ b) ≫ c₁) ⊗ₘ c) ≫ c₂ = (a ⊗ₘ ((b ⊗ₘ c) ≫ c₃)) ≫ c₄ := by
  calc (α_ P Q R).inv ≫ (((a ⊗ₘ b) ≫ c₁) ⊗ₘ c) ≫ c₂
      = (α_ P Q R).inv ≫ ((a ⊗ₘ b) ⊗ₘ c) ≫ c₁ ▷ R' ≫ c₂ := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (a ⊗ₘ (b ⊗ₘ c)) ≫ (α_ P' Q' R').inv ≫ c₁ ▷ R' ≫ c₂ := by
        rw [associator_inv_naturality_assoc]
    _ = (a ⊗ₘ (b ⊗ₘ c)) ≫ P' ◁ c₃ ≫ c₄ := by rw [h]
    _ = _ := by rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- An action of an enriched category on a family over the base. -/
structure FamilyAction (C : Type u) [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]
    (x : C → Over B) where
  /-- The maps over the base of the morphisms. -/
  map (i j : C) : enrichedHom i j ⟶ mapsAlongLevels (x i) (x j)
  /-- Identities act as identities. -/
  map_id (i : C) : enrichedId i ≫ map i i = mapsAlongLevels.id (x i) := by cat_disch
  /-- Composites act as composites. -/
  map_comp (i j l : C) : enrichedComp i j l ≫ map i l =
    (map i j ⊗ₘ map j l) ≫ mapsAlongLevels.comp (x i) (x j) (x l) := by cat_disch

variable {x y : C → Over B} (φ : FamilyAction C x) (s : ∀ i, x i ⟶ y i)

/-- The objects of the category of pairs. -/
def Pairs (_φ : FamilyAction C x) (_s : ∀ i, x i ⟶ y i) : Type u := C

/-- The pairs that agree. -/
noncomputable abbrev pairsHom (i j : C) : NUpleSimplicialSpace.{u} n :=
  pullback (φ.map i j ≫ mapsAlongLevels.postcomp (x i) (s j)) (mapsAlongLevels.precomp (s i) (y j))

/-- The identity pair. -/
noncomputable def pairsId (i : C) : 𝟙_ (NUpleSimplicialSpace.{u} n) ⟶ pairsHom φ s i i :=
  pullback.lift (enrichedId i) (mapsAlongLevels.id (y i)) (by
    rw [← Category.assoc, φ.map_id, mapsAlongLevels.id_postcomp])

/-- The composite of two pairs. -/
noncomputable def pairsComp (i j l : C) :
    pairsHom φ s i j ⊗ pairsHom φ s j l ⟶ pairsHom φ s i l :=
  pullback.lift ((pullback.fst _ _ ⊗ₘ pullback.fst _ _) ≫ enrichedComp i j l)
    ((pullback.snd _ _ ⊗ₘ pullback.snd _ _) ≫ mapsAlongLevels.comp (y i) (y j) (y l)) (by
    let M := fun a b : Over B => mapsAlongLevels a b
    let f₁ : pairsHom φ s i j ⟶ _ := pullback.fst _ _
    let g₁ : pairsHom φ s i j ⟶ _ := pullback.snd _ _
    let f₂ : pairsHom φ s j l ⟶ _ := pullback.fst _ _
    let g₂ : pairsHom φ s j l ⟶ _ := pullback.snd _ _
    have h₁ : f₁ ≫ φ.map i j ≫ mapsAlongLevels.postcomp (x i) (s j) =
        g₁ ≫ mapsAlongLevels.precomp (s i) (y j) := pullback.condition
    have h₂ : f₂ ≫ φ.map j l ≫ mapsAlongLevels.postcomp (x j) (s l) =
        g₂ ≫ mapsAlongLevels.precomp (s j) (y l) := pullback.condition
    calc ((f₁ ⊗ₘ f₂) ≫ enrichedComp i j l) ≫ φ.map i l ≫ mapsAlongLevels.postcomp (x i) (s l)
        = ((f₁ ≫ φ.map i j) ⊗ₘ (f₂ ≫ φ.map j l)) ≫
            (mapsAlongLevels (x i) (x j) ◁ mapsAlongLevels.postcomp (x j) (s l)) ≫
              mapsAlongLevels.comp (x i) (x j) (y l) := by
          rw [mapsAlongLevels.whiskerLeft_postcomp_comp, Category.assoc,
            ← Category.assoc (enrichedComp i j l), φ.map_comp, Category.assoc,
            ← tensorHom_comp_tensorHom, Category.assoc]
      _ = ((f₁ ≫ φ.map i j) ⊗ₘ g₂) ≫
            (mapsAlongLevels (x i) (x j) ◁ mapsAlongLevels.precomp (s j) (y l)) ≫
              mapsAlongLevels.comp (x i) (x j) (y l) := by
          rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
            tensorHom_comp_tensorHom_assoc]
          simp only [Category.assoc, h₂]
      _ = ((f₁ ≫ φ.map i j) ⊗ₘ g₂) ≫
            (mapsAlongLevels.postcomp (x i) (s j) ▷ mapsAlongLevels (y j) (y l)) ≫
              mapsAlongLevels.comp (x i) (y j) (y l) := by
          rw [mapsAlongLevels.postcomp_whiskerRight_comp]
      _ = (g₁ ⊗ₘ g₂) ≫
            (mapsAlongLevels.precomp (s i) (y j) ▷ mapsAlongLevels (y j) (y l)) ≫
              mapsAlongLevels.comp (x i) (y j) (y l) := by
          rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
            tensorHom_comp_tensorHom_assoc, Category.assoc, h₁]
      _ = _ := by rw [mapsAlongLevels.precomp_whiskerRight_comp, Category.assoc])

namespace Pairs

/-- The pairs that agree form an enriched category. -/
noncomputable instance enrichedCategory :
    EnrichedCategory (NUpleSimplicialSpace.{u} n) (Pairs φ s) where
  Hom i j := pairsHom φ s i j
  id i := pairsId φ s i
  comp i j l := pairsComp φ s i j l
  id_comp i j := by
    apply pullback.hom_ext
    · simp only [pairsComp, pairsId, Category.assoc, pullback.lift_fst, Category.id_comp]
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, pullback.lift_fst, Category.id_comp,
        tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
      exact (congrArg (_ ≫ ·) (e_id_comp (NUpleSimplicialSpace.{u} n)
        (C := C) i j)).trans (Category.comp_id _)
    · simp only [pairsComp, pairsId, Category.assoc, pullback.lift_snd, Category.id_comp]
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, pullback.lift_snd, Category.id_comp,
        tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
      exact (congrArg (_ ≫ ·) (e_id_comp (NUpleSimplicialSpace.{u} n)
        (C := FamilyOver y) i j)).trans (Category.comp_id _)
  comp_id i j := by
    apply pullback.hom_ext
    · simp only [pairsComp, pairsId, Category.assoc, pullback.lift_fst, Category.id_comp]
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, pullback.lift_fst, Category.id_comp,
        tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc]
      exact (congrArg (_ ≫ ·) (e_comp_id (NUpleSimplicialSpace.{u} n)
        (C := C) i j)).trans (Category.comp_id _)
    · simp only [pairsComp, pairsId, Category.assoc, pullback.lift_snd, Category.id_comp]
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, pullback.lift_snd, Category.id_comp,
        tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc]
      exact (congrArg (_ ≫ ·) (e_comp_id (NUpleSimplicialSpace.{u} n)
        (C := FamilyOver y) i j)).trans (Category.comp_id _)
  assoc i j l m := by
    apply pullback.hom_ext
    · simp only [pairsComp, Category.assoc, pullback.lift_fst]
      rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp,
        Category.id_comp]
      exact comp_assoc_tensorHom (e_assoc (NUpleSimplicialSpace.{u} n) (C := C) i j l m)
    · simp only [pairsComp, Category.assoc, pullback.lift_snd]
      rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp,
        Category.id_comp]
      exact comp_assoc_tensorHom (e_assoc (NUpleSimplicialSpace.{u} n) (C := FamilyOver y) i j l m)

/-- The projection to the category acting. -/
noncomputable def fstFunctor :
    EnrichedFunctor (NUpleSimplicialSpace.{u} n) (Pairs φ s) C where
  obj i := i
  map _ _ := pullback.fst _ _
  map_id _ := pullback.lift_fst _ _ _
  map_comp _ _ _ := pullback.lift_fst _ _ _

/-- The projection to the family of targets. -/
noncomputable def sndFunctor :
    EnrichedFunctor (NUpleSimplicialSpace.{u} n) (Pairs φ s) (FamilyOver y) where
  obj i := i
  map _ _ := pullback.snd _ _
  map_id _ := pullback.lift_snd _ _ _
  map_comp _ _ _ := pullback.lift_snd _ _ _

/-- At every index the pairs that agree are a fibre product of spaces. -/
theorem isPullback_app (i j : C) (k : (MultiSimplex n)ᵒᵖ) :
    IsPullback ((pullback.fst _ _ : pairsHom φ s i j ⟶ _).app k)
      ((pullback.snd _ _ : pairsHom φ s i j ⟶ _).app k)
      ((φ.map i j ≫ mapsAlongLevels.postcomp (x i) (s j)).app k)
      ((mapsAlongLevels.precomp (s i) (y j)).app k) :=
  (IsPullback.of_hasPullback _ _).map ((evaluation _ _).obj k)

end Pairs

end HigherFusion.Condensation
