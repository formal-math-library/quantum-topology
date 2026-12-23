import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedGood

/-!
# Values of mixed maps at simplices

A simplex in a subcomplex gives a value of the maps out of it, and a simplex with a face in the left
part a value of the mixed maps: a simplex of the target with a lift of that face. Both are
isomorphisms when the simplex and the face span the subcomplex and its left part.

## Main definitions

* `HigherFusion.faceValue`, `HigherFusion.mixedValue`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open SSet.Subcomplex (homOfLE range)
open HigherFusion.Condensation (postcomp_precomp)

namespace HigherFusion

variable {K : SSet.{0}} {a b : SimplexCategory} {A B : K.Subcomplex}

/-- The value at a simplex of the subcomplex of the maps out of it. -/
noncomputable def faceValue (X : SimplicialSpace.{0}) (f : SSet.stdSimplex.obj a ⟶ K)
    (hf : range f ≤ A) : mapSpace (discreteSpace (A : SSet.{0})) X ⟶ X.obj (op a) :=
  mapSpace.precomp (discreteSpaceMap (SSet.Subcomplex.lift f hf)) X ≫ (evalStd a X).hom

/-- Values are compatible with restriction. -/
@[reassoc]
theorem precomp_faceValue (X : SimplicialSpace.{0}) (f : SSet.stdSimplex.obj a ⟶ K)
    (hf : range f ≤ A) (h : A ≤ B) :
    mapSpace.precomp (discreteSpaceMap (homOfLE h)) X ≫ faceValue X f hf =
      faceValue X f (hf.trans h) := by
  rw [faceValue, faceValue, ← Category.assoc, ← mapSpace.precomp_comp,
    ← Functor.whiskerRight_comp]
  rfl

/-- Values are compatible with the structure maps. -/
theorem faceValue_map (X : SimplicialSpace.{0}) (f : SSet.stdSimplex.obj a ⟶ K)
    (hf : range f ≤ A) (u : b ⟶ a) (hu : range (SSet.stdSimplex.map u ≫ f) ≤ A) :
    faceValue X f hf ≫ X.map u.op = faceValue X (SSet.stdSimplex.map u ≫ f) hu := by
  rw [faceValue, faceValue, Category.assoc, ← evalStd_naturality, ← Category.assoc,
    ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]
  rfl

/-- Values depend only on the simplex. -/
theorem faceValue_congr (X : SimplicialSpace.{0}) {f f' : SSet.stdSimplex.obj a ⟶ K} (e : f = f')
    (hf : range f ≤ A) : faceValue X f hf = faceValue X f' (e ▸ hf) := by
  subst e
  rfl

/-- Values are compatible with maps of simplicial spaces. -/
@[reassoc]
theorem postcomp_faceValue {X Y : SimplicialSpace.{0}} (F : X ⟶ Y)
    (f : SSet.stdSimplex.obj a ⟶ K) (hf : range f ≤ A) :
    mapSpace.postcomp (discreteSpace (A : SSet.{0})) F ≫ faceValue Y f hf =
      faceValue X f hf ≫ F.app (op a) := by
  rw [faceValue, faceValue, ← Category.assoc, postcomp_precomp, Category.assoc, Category.assoc]
  congr 1

/-- The value at a simplex spanning the subcomplex is an isomorphism. -/
theorem isIso_faceValue (X : SimplicialSpace.{0}) (f : SSet.stdSimplex.obj a ⟶ K) [Mono f]
    (h : range f = A) : IsIso (faceValue X f h.le) := by
  subst h
  have : IsIso (SSet.Subcomplex.lift f (le_refl (range f))) :=
    inferInstanceAs (IsIso (SSet.Subcomplex.toRange f))
  have : IsIso (mapSpace.precomp
      (discreteSpaceMap (SSet.Subcomplex.lift f (le_refl (range f)))) X) :=
    Iso.isIso_hom (mapSpace.isoOfIso (Functor.isoWhiskerRight
      (asIso (SSet.Subcomplex.lift f (le_refl (range f))))
      (Functor.const SimplexCategoryᵒᵖ)).symm X)
  rw [faceValue]
  infer_instance

variable {C₀ C₁ : SimplicialSpace.{0}} (F : C₀ ⟶ C₁) (L : K.Subcomplex)

/-- The value of mixed maps at a simplex with a face in the left part. -/
noncomputable def mixedValue (f : SSet.stdSimplex.obj a ⟶ K) (u : b ⟶ a) (hf : range f ≤ A)
    (hu : range (SSet.stdSimplex.map u ≫ f) ≤ L ⊓ A) :
    mixedMaps F L A ⟶ pullback (F.app (op b)) (C₁.map u.op) :=
  pullback.map _ _ _ _ (faceValue C₀ (SSet.stdSimplex.map u ≫ f) hu) (faceValue C₁ f hf)
    (faceValue C₁ (SSet.stdSimplex.map u ≫ f) hu) (postcomp_faceValue F _ hu)
    ((precomp_faceValue C₁ _ hu _).trans (faceValue_map C₁ f hf u (hu.trans inf_le_right)).symm)

variable (f : SSet.stdSimplex.obj a ⟶ K) (u : b ⟶ a) (hf : range f ≤ A)
  (hu : range (SSet.stdSimplex.map u ≫ f) ≤ L ⊓ A)

@[reassoc (attr := simp)]
theorem mixedValue_fst : mixedValue F L f u hf hu ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ faceValue C₀ (SSet.stdSimplex.map u ≫ f) hu :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem mixedValue_snd : mixedValue F L f u hf hu ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ faceValue C₁ f hf :=
  pullback.lift_snd _ _ _

/-- Values of mixed maps are compatible with restriction. -/
@[reassoc]
theorem mixedRestrict_mixedValue (h : A ≤ B) :
    mixedRestrict F L h ≫ mixedValue F L f u hf hu =
      mixedValue F L f u (hf.trans h) (hu.trans (inf_le_inf_left L h)) :=
  pullback.hom_ext (by simp [precomp_faceValue]) (by simp [precomp_faceValue])

/-- The value at a simplex spanning the subcomplex with the face spanning its left part is an
isomorphism. -/
theorem isIso_mixedValue [Mono f] [Mono u] (h : range f = A)
    (h' : range (SSet.stdSimplex.map u ≫ f) = L ⊓ A) :
    IsIso (mixedValue F L f u h.le h'.le) := by
  have := mono_stdSimplexMap u
  have := isIso_faceValue C₀ (SSet.stdSimplex.map u ≫ f) h'
  have := isIso_faceValue C₁ f h
  have := isIso_faceValue C₁ (SSet.stdSimplex.map u ≫ f) h'
  unfold mixedValue
  infer_instance

/-- With an empty left part mixed maps are maps into the target. -/
theorem isIso_mixedMaps_snd (h : L ⊓ A = ⊥) :
    IsIso (pullback.snd (mapSpace.postcomp (discreteSpace ((L ⊓ A : K.Subcomplex) : SSet.{0})) F)
      (mapSpace.precomp (discreteSpaceMap (homOfLE (inf_le_right : L ⊓ A ≤ A))) C₁)) := by
  have hT : ∀ X : SimplicialSpace.{0},
      Nonempty (IsTerminal (mapSpace (discreteSpace ((L ⊓ A : K.Subcomplex) : SSet.{0})) X)) := by
    intro X
    refine ⟨@IsTerminal.ofUnique _ _ _ fun W ↦ ?_⟩
    have : ∀ T, Unique (((L ⊓ A : K.Subcomplex) : SSet.{0}) ⟶ T) := fun T ↦ by
      rw [h]
      exact
      { default := SSet.Subcomplex.isInitialBot.to T
        uniq := fun _ ↦ SSet.Subcomplex.isInitialBot.hom_ext _ _ }
    exact ((mapSpace.cotensorEquiv W).trans (discreteSpaceAdjunction.homEquiv _ _)).unique
  obtain ⟨t₀⟩ := hT C₀
  obtain ⟨t₁⟩ := hT C₁
  have : IsIso (mapSpace.postcomp (discreteSpace ((L ⊓ A : K.Subcomplex) : SSet.{0})) F) :=
    ⟨t₀.from _, t₀.hom_ext _ _, t₁.hom_ext _ _⟩
  infer_instance

end HigherFusion
