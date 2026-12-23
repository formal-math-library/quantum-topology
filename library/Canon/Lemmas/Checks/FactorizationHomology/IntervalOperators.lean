import Canon.Lemmas.Checks.FactorizationHomology.IntervalDisks

/-!
# The operad of disks embedded in an interval

The disks with an open embedding in an interval `J`, and the embeddings over `J` of their disjoint
unions in one another, are a coloured operad.  Its category of operators, formed as in Lurie,
*Higher Algebra*, Construction 2.1.1.7, is equivalent over pointed finite sets to the one of
`FactorizationHomology.IntervalOp`, in which disks are recorded by their images.

## Main results

* `FactorizationHomology.IntervalOp.isEquivalence_images`: the equivalence.
-/

open FactorizationHomology Set Topology CategoryTheory

universe u

namespace Checks.IntervalDisks

/-- A finite family of disks embedded in `J`. -/
structure DiskFamily (J : Set ℝ) : Type (u + 1) where
  /-- The number of disks. -/
  card : ℕ
  /-- The disks. -/
  disk : Fin card → EmbeddedDisk J

namespace DiskFamily

variable {J : Set ℝ} {X Y Z : DiskFamily.{u} J}

/-- A morphism of the category of operators from `(X_i)` to `(Y_j)`: a map `α` of pointed finite
sets and, for every `j`, an open embedding over `J` in `Y_j` of the disjoint union of the `X_i` with
`α i = j`. -/
structure Hom (X Y : DiskFamily.{u} J) : Type u where
  /-- The map of pointed finite sets. -/
  index : Fin X.card → Option (Fin Y.card)
  /-- The embeddings. -/
  emb (j : Fin Y.card) : (Σ i : {i // index i = some j}, (X.disk i).carrier) → (Y.disk j).carrier
  isOpenEmbedding (j : Fin Y.card) : IsOpenEmbedding (emb j)
  /-- The embeddings are over `J`. -/
  emb_emb (j : Fin Y.card) (p : Σ i : {i // index i = some j}, (X.disk i).carrier) :
    (Y.disk j).emb (emb j p) = (X.disk p.1).emb p.2

/-- A morphism is determined by its map of pointed finite sets. -/
theorem Hom.ext_index {f g : Hom X Y} (h : f.index = g.index) : f = g := by
  obtain ⟨α, a, ha, ha'⟩ := f
  obtain ⟨β, b, hb, hb'⟩ := g
  obtain rfl : α = β := h
  obtain rfl : a = b := funext fun j => eq_of_comp_eq fun p => (ha' j p).trans (hb' j p).symm
  rfl

/-- The family of the images of the disks. -/
def image (X : DiskFamily.{u} J) : IntervalOp.Fam.{u} J :=
  .of fun i => ⟨(X.disk i).image, isDiscLike_image (X.disk i)⟩

/-- The disks with one value under a morphism have disjoint images in its image. -/
theorem Hom.isAdmissible (f : Hom X Y) : IntervalOp.Fam.IsAdmissible X.image Y.image f.index := by
  constructor
  · intro i i' j hi hi' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, hy⟩
    have h := (f.emb_emb j ⟨⟨i', hi'⟩, y⟩).trans
      ((Subtype.ext hy).trans (f.emb_emb j ⟨⟨i, hi⟩, x⟩).symm)
    exact hne (congrArg (fun p => p.1.1)
      ((f.isOpenEmbedding j).injective ((Y.disk j).isOpenEmbedding.injective h))).symm
  · rintro i j hi _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, ⟨f.emb j ⟨⟨i, hi⟩, x⟩, rfl⟩, congrArg Subtype.val (f.emb_emb j ⟨⟨i, hi⟩, x⟩)⟩

/-- Maps over `J` of disks with disjoint images are an open embedding. -/
theorem isOpenEmbedding_of_isAdmissible {α : Fin X.card → Option (Fin Y.card)}
    (h : IntervalOp.Fam.IsAdmissible X.image Y.image α) {j : Fin Y.card}
    {f : (Σ i : {i // α i = some j}, (X.disk i).carrier) → (Y.disk j).carrier}
    (hf : ∀ p, (Y.disk j).emb (f p) = (X.disk p.1).emb p.2) : IsOpenEmbedding f := by
  refine .of_comp f (Y.disk j).isOpenEmbedding ?_
  rw [show (Y.disk j).emb ∘ f = fun p => (X.disk p.1).emb p.2 from funext hf]
  exact isOpenEmbedding_sigma (g := fun i : {i // α i = some j} => (X.disk i).emb)
    (fun i => (X.disk i).isOpenEmbedding) fun i i' hne =>
      (h.1 i.1 i'.1 j i.2 i'.2 fun e => hne (Subtype.ext e)).of_image

/-- Every admissible map of index sets belongs to a morphism. -/
theorem exists_index_eq {α : Fin X.card → Option (Fin Y.card)}
    (h : IntervalOp.Fam.IsAdmissible X.image Y.image α) : ∃ f : Hom X Y, f.index = α := by
  have key (j) (p : Σ i : {i // α i = some j}, (X.disk i).carrier) :
      ∃ y, (Y.disk j).emb y = (X.disk p.1).emb p.2 := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := h.2 p.1.1 j p.1.2 ⟨_, ⟨p.2, rfl⟩, rfl⟩
    exact ⟨y, Subtype.ext hy⟩
  choose f hf using key
  exact ⟨⟨α, f, fun j => isOpenEmbedding_of_isAdmissible h (hf j), hf⟩, rfl⟩

/-- The composite of two morphisms: the embeddings are composed. -/
def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  have h (k) (i : {i // (f.index i).bind g.index = some k}) : (f.index i).isSome :=
    Option.isSome_of_isSome_bind (Option.isSome_iff_exists.2 ⟨k, i.2⟩)
  have h₁ (k) (i : {i // (f.index i).bind g.index = some k}) :
      f.index i = some ((f.index i).get (h k i)) := (Option.some_get _).symm
  have h₂ (k) (i : {i // (f.index i).bind g.index = some k}) :
      g.index ((f.index i).get (h k i)) = some k := by
    have := i.2
    rwa [h₁ k i] at this
  let e (k) (p : Σ i : {i // (f.index i).bind g.index = some k}, (X.disk i).carrier) :
      (Z.disk k).carrier := g.emb k ⟨⟨_, h₂ k p.1⟩, f.emb _ ⟨⟨p.1, h₁ k p.1⟩, p.2⟩⟩
  have he (k) (p) : (Z.disk k).emb (e k p) = (X.disk p.1).emb p.2 :=
    (g.emb_emb k _).trans (f.emb_emb _ _)
  ⟨fun i => (f.index i).bind g.index, e,
    fun _ => isOpenEmbedding_of_isAdmissible (f.isAdmissible.bind g.isAdmissible) (he _), he⟩

/-- The **category of operators** of the operad of disks embedded in `J`. -/
instance : Category.{u} (DiskFamily.{u} J) where
  Hom := Hom
  id X := ⟨some, fun j p => cast (congrArg (fun i => (X.disk i).carrier)
      (Option.some_injective _ p.1.2)) p.2, fun j => isOpenEmbedding_of_isAdmissible
        (IntervalOp.Fam.isAdmissible_some X.image) (by
          rintro ⟨⟨i, hi⟩, x⟩
          obtain rfl := Option.some_injective _ hi
          rfl), by
        rintro j ⟨⟨i, hi⟩, x⟩
        obtain rfl := Option.some_injective _ hi
        rfl⟩
  comp := Hom.comp
  id_comp _ := Hom.ext_index rfl
  comp_id _ := Hom.ext_index (funext fun _ => Option.bind_fun_some _)
  assoc _ _ _ := Hom.ext_index (funext fun _ => Option.bind_assoc _ _ _)

variable (J) in
/-- The functor to pointed finite sets. -/
def toFinPtd : DiskFamily.{u} J ⥤ InfinityCat.FinPtd.{u + 1} where
  obj X := .of X.card
  map f := Hom.index f

variable (J) in
/-- The category of operators as a simplicial set over the nerve of pointed finite sets. -/
def proj : nerve (DiskFamily.{u} J) ⟶ InfinityCat.NFin.{u + 1} where
  app _ := ↾fun X => ((toFinPtd J).mapComposableArrows _).obj X

end DiskFamily

end Checks.IntervalDisks

namespace FactorizationHomology.IntervalOp

open Checks.IntervalDisks

/-- The functor that sends a family of disks embedded in `J` to the family of their images. -/
def images (J : Set ℝ) : DiskFamily.{u} J ⥤ Fam.{u} J where
  obj := DiskFamily.image
  map f := Fam.homMk (DiskFamily.Hom.index f) (DiskFamily.Hom.isAdmissible f)

/-- **The operad of disks embedded in an interval**: taking images is an equivalence, over pointed
finite sets, from the category of operators of the disks embedded in `J`, with the embeddings over
`J` of disjoint unions of disks as operations, to that of `FactorizationHomology.IntervalOp J`. -/
theorem isEquivalence_images (J : Set ℝ) : (images.{u} J).IsEquivalence ∧
    (nerveMap (images J) : nerve (DiskFamily.{u} J) ⟶ (IntervalOp.{u} J).1) ≫ (IntervalOp J).2 =
      DiskFamily.proj J := by
  refine ⟨⟨⟨fun h => DiskFamily.Hom.ext_index (congrArg (fun f => f.down.1) h)⟩, ⟨fun f => ?_⟩,
    ⟨fun U => ?_⟩⟩, rfl⟩
  · obtain ⟨g, hg⟩ := DiskFamily.exists_index_eq f.down.2
    exact ⟨g, Fam.hom_ext hg⟩
  · choose D hD using fun i => exists_image_eq (U.down.2 i).2
    refine ⟨⟨_, D⟩, ⟨eqToIso (ULift.ext _ _ (Sigma.ext rfl (heq_of_eq (funext fun i =>
      Subtype.ext (hD i)))))⟩⟩

end FactorizationHomology.IntervalOp
