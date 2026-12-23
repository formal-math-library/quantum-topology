import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Canon.Lemmas.Manifold.StructuredBaseChange

/-!
# Geometric structures on families of manifolds

Over a site of structured manifolds, a fiberwise geometric structure is a simplicial presheaf on the
site `FEmb_d` of families of `d`-dimensional manifolds. Families also have smooth sets of morphisms:
a point of one, parametrised by `L`, is a fiberwise open embedding out of the product of the source
with `L` whose map of bases does not depend on `L`.

## Main definitions

* `StructuredManifoldSite.GeometricStructure`: the geometric structures, with the local ones and the
  local weak equivalences.
* `StructuredManifoldSite.FEmb.BarPoint`: the points of the smooth sets of morphisms; the category
  enriched in them is `StructuredManifoldSite.FEmbBar`.
* `StructuredManifoldSite.CartesianEmbedding`: the embedding of the cartesian spaces into the site.
-/

open CategoryTheory Limits Opposite SimplicialPresheaf MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite

variable {S : StructuredManifoldSite} {d : ℕ}

variable (S d) in
/-- A fiberwise `d`-dimensional geometric structure: a simplicial presheaf on the site `FEmb_d`.
These are the objects of `Struct_d`, and their morphisms are the natural transformations.

See more: grady-pavlov-extended-field-theories-local p.22 -/
abbrev GeometricStructure : Type 1 := (S.FEmb d)ᵒᵖ ⥤ SSet.{0}

/-- The local objects of the left Bousfield localization of the injective model structure on
`Struct_d` at the Čech nerves of the covering families of `FEmb_d`: the structures that are
injectively fibrant and satisfy descent for every covering family.

See more: grady-pavlov-extended-field-theories-local p.22 -/
def GeometricStructure.IsLocal (Z : S.GeometricStructure d) : Prop :=
  injectiveFibrations _ (terminal.from Z) ∧ IsInfinitySheaf (FEmb.precoverage S d) Z

variable (S d) in
/-- The weak equivalences of that localization, the local equivalences: the maps `f` for which
`Map(f, Z)` is a weak equivalence of simplicial sets for every local `Z`. Mapping spaces are the
simplicial homs, every source being cofibrant in the injective structure.

See more: grady-pavlov-extended-field-theories-local p.22 -/
def GeometricStructure.weakEquivalences : MorphismProperty (S.GeometricStructure d) :=
  fun _ _ f => ∀ Z : S.GeometricStructure d, Z.IsLocal →
    SSet.weakEquivalences (mappingSpacePrecomp f Z)

/-! ### The smooth sets of morphisms of families -/

/-- The morphism `p : M → U` of the site that an object of `FEmb_d` is.

See more: grady-pavlov-extended-field-theories-local p.22 -/
abbrev FEmb.arrow (X : S.FEmb d) : Arrow S.C := X.obj.obj

/-- For families `W → U` and `W' → U'`, the maps `U → U'` and `W × L → W'` give a fiberwise open
embedding from `W × L → U × L` to `W' → U'`, the map of bases being the projection to `U` followed
by `U → U'`. -/
def FEmb.IsPoint {X Y : S.FEmb d} {L : S.C} (base : X.arrow.right ⟶ Y.arrow.right)
    (total : X.arrow.left ⨯ L ⟶ Y.arrow.left) : Prop :=
  ∃ w : total ≫ Y.arrow.hom = prod.map X.arrow.hom (𝟙 L) ≫ prod.fst ≫ base,
    S.openEmbeddingSquare (Arrow.homMk total (prod.fst ≫ base) w :
      Arrow.mk (prod.map X.arrow.hom (𝟙 L)) ⟶ Y.arrow)

namespace FEmb.IsPoint

variable {X Y Z : S.FEmb d} {L L' : S.C} {u : X.arrow.right ⟶ Y.arrow.right}
  {f : X.arrow.left ⨯ L ⟶ Y.arrow.left} {v : Y.arrow.right ⟶ Z.arrow.right}
  {g : Y.arrow.left ⨯ L ⟶ Z.arrow.left}

/-- The property is kept when the parameter space changes. -/
theorem restrict (h : IsPoint u f) (a : L' ⟶ L) : IsPoint u (prod.map (𝟙 _) a ≫ f) := by
  obtain ⟨w, hf⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, w, ← Category.assoc, (isPullback_prodMap X.arrow.hom a).w,
      Category.assoc, prod.map_fst_assoc, Category.id_comp]
  · convert S.openEmbeddingSquare.comp_mem
      (Arrow.homMk' (prod.map (𝟙 X.arrow.left) a) (prod.map (𝟙 X.arrow.right) a)
        (isPullback_prodMap X.arrow.hom a).w) _
      (openEmbeddingSquare_of_isPullback _ (isPullback_prodMap X.arrow.hom a)) hf using 1
    ext
    · rfl
    · change prod.fst ≫ u = prod.map (𝟙 X.arrow.right) a ≫ prod.fst ≫ u
      rw [prod.map_fst_assoc, Category.id_comp]

/-- The property is kept by composition, the parameter being carried along. -/
theorem comp (h : IsPoint u f) (h' : IsPoint v g) :
    IsPoint (u ≫ v) (prod.lift f prod.snd ≫ g) := by
  obtain ⟨w, hf⟩ := h
  obtain ⟨w', hg⟩ := h'
  have hw : prod.lift f prod.snd ≫ prod.map Y.arrow.hom (𝟙 L) =
      prod.map X.arrow.hom (𝟙 L) ≫ prod.map u (𝟙 L) := by
    rw [prod.lift_map, w]
    apply prod.hom_ext
    · rw [prod.lift_fst, Category.assoc, prod.map_fst]
    · rw [prod.lift_snd, Category.assoc, prod.map_snd, prod.map_snd_assoc, Category.id_comp]
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, w', prod.lift_map_assoc, w, prod.lift_fst_assoc]
    simp only [Category.assoc]
  · convert S.openEmbeddingSquare.comp_mem
      (Arrow.homMk' (prod.lift f prod.snd) (prod.map u (𝟙 L)) hw) _
      (openEmbeddingSquare_lift hf prod.snd ?_ ?_) hg using 1
    · ext
      · rfl
      · change prod.fst ≫ u ≫ v = prod.map u (𝟙 L) ≫ prod.fst ≫ v
        rw [prod.map_fst_assoc]
    · exact congrArg (prod.lift f) ((prod.map_snd _ _).trans (Category.comp_id _)).symm
    · exact prod.hom_ext (by rw [prod.lift_fst]; exact prod.map_fst _ _)
        (by rw [prod.lift_snd]; exact (prod.map_snd _ _).trans (Category.comp_id _))

/-- A morphism of families, after the projection of the product with `L`, has the property. -/
theorem of_hom (ψ : X ⟶ Y) (L : S.C) :
    IsPoint ψ.hom.hom.right ((prod.fst : X.arrow.left ⨯ L ⟶ _) ≫ ψ.hom.hom.left) :=
  ⟨by
    rw [Category.assoc, prod.map_fst_assoc]
    exact congrArg (CategoryStruct.comp prod.fst) (Arrow.w ψ.hom.hom),
  S.openEmbeddingSquare.comp_mem
    (Arrow.homMk' (prod.fst : X.arrow.left ⨯ L ⟶ _) prod.fst (isPullback_prodFst X.arrow.hom L).w)
    ψ.hom.hom (openEmbeddingSquare_of_isPullback _ (isPullback_prodFst X.arrow.hom L)) ψ.property⟩

/-- The projection of the product with `L` has the property. -/
theorem prodFst (X : S.FEmb d) (L : S.C) :
    IsPoint (𝟙 _) (prod.fst : X.arrow.left ⨯ L ⟶ X.arrow.left) := by
  have h := of_hom (𝟙 X) L
  rwa [show (𝟙 X : X ⟶ X).hom.hom.left = 𝟙 _ from rfl, Category.comp_id] at h

end FEmb.IsPoint

/-- An `L`-point of the smooth set of morphisms from the family `W → U` to the family `W' → U'`: a
fiberwise open embedding `(f : W × L → W', u : U × L → U')` out of the product of the source with
the identity of `L`, whose map of bases `u` is the projection to `U` followed by a map `U → U'`.

See more: grady-pavlov-extended-field-theories-local p.22
Convention: `L` may be any object of the site; the source takes the cartesian spaces, which lie in the site by its embedding functor. -/
@[ext] structure FEmb.BarPoint (X Y : S.FEmb d) (L : S.C) where
  /-- The map of bases `U → U'`. -/
  base : X.arrow.right ⟶ Y.arrow.right
  /-- The map of total spaces `W × L → W'`. -/
  total : X.arrow.left ⨯ L ⟶ Y.arrow.left
  /-- They give a fiberwise open embedding. -/
  isPoint : FEmb.IsPoint base total

/-- A morphism of families as an `L`-point that does not depend on the parameter. This is the
inclusion of `FEmb_d`, enriched in constant smooth sets, into the enriched category.

See more: grady-pavlov-extended-field-theories-local p.23 -/
def FEmb.toBarPoint {X Y : S.FEmb d} (ψ : X ⟶ Y) (L : S.C) : FEmb.BarPoint X Y L where
  base := ψ.hom.hom.right
  total := prod.fst ≫ ψ.hom.hom.left
  isPoint := .of_hom ψ L

namespace FEmb.BarPoint

variable {X Y Z W : S.FEmb d} {L L' L'' : S.C}

/-- Restriction of an `L`-point along `a : L' → L`. -/
def restrict (a : L' ⟶ L) (φ : BarPoint X Y L) : BarPoint X Y L' where
  base := φ.base
  total := prod.map (𝟙 _) a ≫ φ.total
  isPoint := φ.isPoint.restrict a

/-- The composite of two `L`-points `(u, f)` and `(v, g)`: the point `(v ∘ u, g ∘ (f, pr_L))`. -/
def comp (φ : BarPoint X Y L) (ψ : BarPoint Y Z L) : BarPoint X Z L where
  base := φ.base ≫ ψ.base
  total := prod.lift φ.total prod.snd ≫ ψ.total
  isPoint := φ.isPoint.comp ψ.isPoint

variable (X L) in
/-- The identity `L`-point: the projection of the product to its first factor. -/
def id : BarPoint X X L where
  base := 𝟙 _
  total := prod.fst
  isPoint := .prodFst X L

/-- Restriction along an identity. -/
theorem restrict_id (φ : BarPoint X Y L) : φ.restrict (𝟙 L) = φ :=
  BarPoint.ext rfl (by
    change prod.map (𝟙 _) (𝟙 _) ≫ φ.total = φ.total
    rw [prod.map_id_id, Category.id_comp])

/-- Restriction along a composite. -/
theorem restrict_restrict (b : L'' ⟶ L') (a : L' ⟶ L) (φ : BarPoint X Y L) :
    φ.restrict (b ≫ a) = (φ.restrict a).restrict b :=
  BarPoint.ext rfl (by
    change prod.map (𝟙 _) (b ≫ a) ≫ φ.total = prod.map (𝟙 _) b ≫ prod.map (𝟙 _) a ≫ φ.total
    rw [prod.map_map_assoc, Category.comp_id])

/-- The identity point restricts to the identity point. -/
theorem restrict_idPoint (a : L' ⟶ L) : (id X L).restrict a = id X L' :=
  BarPoint.ext rfl ((prod.map_fst _ _).trans (Category.comp_id _))

/-- Restriction respects composition. -/
theorem restrict_comp (a : L' ⟶ L) (φ : BarPoint X Y L) (ψ : BarPoint Y Z L) :
    (φ.comp ψ).restrict a = (φ.restrict a).comp (ψ.restrict a) :=
  Eq.symm <| BarPoint.ext rfl (by
    change prod.lift (prod.map (𝟙 _) a ≫ φ.total) prod.snd ≫ prod.map (𝟙 _) a ≫ ψ.total =
      prod.map (𝟙 _) a ≫ prod.lift φ.total prod.snd ≫ ψ.total
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply prod.hom_ext
    · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst, Category.assoc,
        prod.lift_fst]
    · rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc, Category.assoc, prod.lift_snd,
        prod.map_snd])

/-- Left unit. -/
theorem id_comp (φ : BarPoint X Y L) : (id X L).comp φ = φ :=
  BarPoint.ext (Category.id_comp _) (by
    change prod.lift prod.fst prod.snd ≫ φ.total = φ.total
    rw [prod.lift_fst_snd, Category.id_comp])

/-- Right unit. -/
theorem comp_id (φ : BarPoint X Y L) : φ.comp (id Y L) = φ :=
  BarPoint.ext (Category.comp_id _) (prod.lift_fst _ _)

/-- Associativity. -/
theorem assoc (φ : BarPoint X Y L) (ψ : BarPoint Y Z L) (χ : BarPoint Z W L) :
    (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) :=
  BarPoint.ext (Category.assoc _ _ _) (by
    change prod.lift (prod.lift φ.total prod.snd ≫ ψ.total) prod.snd ≫ χ.total =
      prod.lift φ.total prod.snd ≫ prod.lift ψ.total prod.snd ≫ χ.total
    rw [← Category.assoc]
    congr 1
    apply prod.hom_ext
    · rw [prod.lift_fst, Category.assoc, prod.lift_fst]
    · rw [prod.lift_snd, Category.assoc, prod.lift_snd, prod.lift_snd])

end FEmb.BarPoint

/-- The presheaf of the points from one family to another. -/
def FEmb.barHom (X Y : S.FEmb d) : S.Cᵒᵖ ⥤ Type where
  obj L := FEmb.BarPoint X Y L.unop
  map a := ↾fun φ => φ.restrict a.unop
  map_id _ := ConcreteCategory.hom_ext _ _ fun φ => φ.restrict_id
  map_comp a b := ConcreteCategory.hom_ext _ _ fun φ => φ.restrict_restrict b.unop a.unop

variable (S d) in
/-- The families of `FEmb_d` as the objects of the enriched category `FEmb_d`-bar. Its covering
families are those of `FEmb_d`. -/
def FEmbBar : Type := S.FEmb d

/-- The families are enriched in the presheaves of points. -/
instance FEmbBar.instEnrichedCategory : EnrichedCategory (S.Cᵒᵖ ⥤ Type) (FEmbBar S d) where
  Hom X Y := FEmb.barHom (S := S) (d := d) X Y
  id X :=
    { app L := ↾fun _ => FEmb.BarPoint.id (S := S) (d := d) X L.unop
      naturality L L' a := by
        ext x
        exact (FEmb.BarPoint.restrict_idPoint a.unop).symm }
  comp X Y Z :=
    { app L := ↾fun p => FEmb.BarPoint.comp (S := S) (d := d) p.1 p.2
      naturality L L' a := by
        ext p
        exact (FEmb.BarPoint.restrict_comp a.unop p.1 p.2).symm }
  id_comp X Y := by
    ext L x
    exact FEmb.BarPoint.id_comp x
  comp_id X Y := by
    ext L x
    exact FEmb.BarPoint.comp_id x
  assoc W X Y Z := by
    ext L x
    exact FEmb.BarPoint.assoc x.1 x.2.1 x.2.2

variable (S) in
/-- The embedding of the cartesian spaces into the site: a functor `Cart ⥤ StMan` that is, up to
isomorphism, the embedding functor of the site on the cartesian spaces, seen as manifolds.
Each of its values reduces to the given cartesian space, up to a natural diffeomorphism.

See more: grady-pavlov-extended-field-theories-local p.8 ; grady-pavlov-extended-field-theories-local p.22
Convention: manifolds are carried by sets of real numbers, so the cartesian spaces lie among them only up to diffeomorphism; the embedding is recorded with the diffeomorphisms, exists and is unique up to isomorphism (proved). -/
structure CartesianEmbedding extends CartesianSpace ⥤ S.C where
  /-- The cartesian spaces as manifolds carried by sets of real numbers. -/
  realise : CartesianSpace ⥤ SmallSmoothManifoldCat
  /-- The functor is the embedding functor of the site on these manifolds, up to isomorphism. -/
  iso : toFunctor ≅ realise ⋙ S.embedding
  /-- The reduction of the value at `L` is diffeomorphic to `L`. -/
  diffeo (L : CartesianSpace) : Diffeomorph (𝓡 (S.reduction.obj (obj L)).dim) (𝓡 L.dim)
    (S.reduction.obj (obj L)) L.carrier ∞
  /-- The diffeomorphisms are natural. -/
  diffeo_map {L L' : CartesianSpace} (a : L ⟶ L') (x : S.reduction.obj (obj L)) :
    diffeo L' (S.reduction.map (map a) x) = a (diffeo L x)

end StructuredManifoldSite

end
