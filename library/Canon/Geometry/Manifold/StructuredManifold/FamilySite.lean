import Canon.Geometry.Manifold.StructuredManifold.Submersion
import Canon.Lemmas.Manifold.StructuredProduct
import Mathlib.CategoryTheory.Sites.Precoverage

/-!
# The site of families of structured manifolds

Over a site of structured manifolds, a family of `d`-dimensional manifolds is a submersion with
`d`-dimensional fibres to a structured cartesian space. A pair of maps of total spaces and of
bases between two families is a fiberwise open embedding when the induced map into the base change
of the target is an open embedding. Families, fiberwise open embeddings and covers by open
embeddings form the site `FEmb_d`; its simplicial presheaves are the fiberwise geometric
structures.

The base change of a family need not be representable, so being an open embedding into it is
asked on every test object of the base change. When the base change exists this says that the
induced map is an open embedding.

## Main definitions

* `Manifold.StructuredSite.IsFiberwiseOpenEmbedding`
* `Manifold.StructuredSite.FEmb`, a category, with `Manifold.StructuredSite.FEmb.precoverage`
* `Manifold.StructuredSite.FEmb.trivial`: the family `ι M × U → U`, with its functoriality in `M`
  (open embeddings over `U`) and in `U`
-/

open CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace StructuredSite

/-- The square `(f, g)` from `p : M ⟶ U` to `q : N ⟶ V` is a fiberwise open embedding when it
commutes and the map that it induces from `M` to the base change of `q` along `g` is an open
embedding.

See more: grady-pavlov-extended-field-theories-local p.22

Convention: the base change `g*N` is taken as the presheaf fibre product, its pairs `(t, s)` being the test objects, so no pullback is assumed; where a pullback exists this is that the induced morphism into it is an open embedding (proved). -/
def IsFiberwiseOpenEmbedding (S : StructuredSite) {M U N V : S.Obj} (p : M ⟶ U) (q : N ⟶ V)
    (f : M ⟶ N) (g : U ⟶ V) : Prop :=
  f ≫ q = p ≫ g ∧ ∀ ⦃T : S.Obj⦄ (t : T ⟶ U) (s : T ⟶ N), s ≫ q = t ≫ g →
    ∃ (P : S.Obj) (a : P ⟶ T) (b : P ⟶ M), IsStructuredOpenEmbedding S.reduction a ∧
      a ≫ t = b ≫ p ∧ a ≫ s = b ≫ f ∧
      ∀ ⦃Z : S.Obj⦄ (z : Z ⟶ T) (w : Z ⟶ M), z ≫ t = w ≫ p → z ≫ s = w ≫ f →
        ∃ u : Z ⟶ P, u ≫ a = z ∧ u ≫ b = w

variable {S : StructuredSite} {M U N V L W : S.Obj}

/-- The identity square is a fiberwise open embedding. -/
theorem isFiberwiseOpenEmbedding_id (p : M ⟶ U) :
    S.IsFiberwiseOpenEmbedding p p (𝟙 M) (𝟙 U) := by
  refine ⟨by rw [Category.id_comp, Category.comp_id], fun T t s h => ?_⟩
  rw [Category.comp_id] at h
  exact ⟨T, 𝟙 T, s, openEmbedding_id T, by rw [Category.id_comp, h],
    by rw [Category.id_comp, Category.comp_id], fun Z z w _ h2 => ⟨z, Category.comp_id z,
      h2.trans (Category.comp_id w)⟩⟩

/-- Fiberwise open embeddings compose. -/
theorem IsFiberwiseOpenEmbedding.comp {p : M ⟶ U} {q : N ⟶ V} {r : L ⟶ W} {f : M ⟶ N}
    {g : U ⟶ V} {f' : N ⟶ L} {g' : V ⟶ W} (h : S.IsFiberwiseOpenEmbedding p q f g)
    (h' : S.IsFiberwiseOpenEmbedding q r f' g') :
    S.IsFiberwiseOpenEmbedding p r (f ≫ f') (g ≫ g') := by
  refine ⟨by rw [Category.assoc, h'.1, ← Category.assoc, h.1, Category.assoc], fun T t s hts => ?_⟩
  obtain ⟨P₁, a₁, b₁, ha₁, hat₁, has₁, huniv₁⟩ :=
    h'.2 (t ≫ g) s (by rw [hts, Category.assoc])
  obtain ⟨P₂, a₂, b₂, ha₂, hat₂, has₂, huniv₂⟩ :=
    h.2 (a₁ ≫ t) b₁ (by rw [← hat₁, Category.assoc])
  refine ⟨P₂, a₂ ≫ a₁, b₂, openEmbedding_comp ha₂ ha₁, by rw [Category.assoc, hat₂],
    by rw [Category.assoc, has₁, ← Category.assoc, has₂, Category.assoc], fun Z z w hzt hzs => ?_⟩
  obtain ⟨u₁, hu₁a, hu₁b⟩ := huniv₁ z (w ≫ f)
    (by rw [← Category.assoc, hzt, Category.assoc, Category.assoc, h.1])
    (by rw [hzs, Category.assoc])
  obtain ⟨u₂, hu₂a, hu₂b⟩ := huniv₂ u₁ w (by rw [← Category.assoc, hu₁a, hzt]) hu₁b
  exact ⟨u₂, by rw [← Category.assoc, hu₂a, hu₁a], hu₂b⟩

/-- An open embedding of one total space into another over a common base is a fiberwise open
embedding. -/
theorem isFiberwiseOpenEmbedding_of_openEmbedding {p : M ⟶ U} {q : N ⟶ U} {f : M ⟶ N}
    (hf : f ≫ q = p) (ho : IsStructuredOpenEmbedding S.reduction f) :
    S.IsFiberwiseOpenEmbedding p q f (𝟙 U) := by
  refine ⟨hf.trans (Category.comp_id p).symm, fun T t s h => ?_⟩
  obtain ⟨P, a, b, ha, hpb, -⟩ := exists_isPullback_openEmbedding ho s
  rw [Category.comp_id] at h
  refine ⟨P, a, b, ha, ?_, hpb.w.symm, fun Z z w _ hzs => ⟨hpb.lift w z hzs.symm,
    hpb.lift_snd _ _ _, hpb.lift_fst _ _ _⟩⟩
  rw [← h, ← Category.assoc, ← hpb.w, Category.assoc, hf]

/-- A fiberwise open embedding over an identity is an open embedding of total spaces. -/
theorem IsFiberwiseOpenEmbedding.openEmbedding_of_id {p : M ⟶ U} {q : N ⟶ U} {f : M ⟶ N}
    (h : S.IsFiberwiseOpenEmbedding p q f (𝟙 U)) : IsStructuredOpenEmbedding S.reduction f := by
  have hf : f ≫ q = p := h.1.trans (Category.comp_id p)
  obtain ⟨P, a, b, ha, -, has, huniv⟩ :=
    h.2 q (𝟙 N) ((Category.id_comp q).trans (Category.comp_id q).symm)
  rw [Category.comp_id] at has
  obtain ⟨u, hua, hub⟩ := huniv f (𝟙 M) (hf.trans (Category.id_comp p).symm)
    ((Category.comp_id f).trans (Category.id_comp f).symm)
  have := openEmbedding_mono ha
  have : IsIso u := ⟨b, hub, by rw [← cancel_mono a, Category.assoc, hua, ← has, Category.id_comp]⟩
  have hu : IsStructuredOpenEmbedding S.reduction u :=
    openEmbedding_of_isPullback (IsPullback.of_horiz_isIso (fst := u) (snd := u) (f := 𝟙 P)
      (g := 𝟙 P) ⟨rfl⟩) (openEmbedding_id P)
  rw [← hua]
  exact openEmbedding_comp hu ha

/-- The base change of a product projection is a fiberwise open embedding. -/
theorem isFiberwiseOpenEmbedding_prod_map (A : S.Obj) (g : U ⟶ V) :
    S.IsFiberwiseOpenEmbedding (prod.snd : A ⨯ U ⟶ U) (prod.snd : A ⨯ V ⟶ V)
      (prod.map (𝟙 A) g) g := by
  refine ⟨prod.map_snd _ _, fun T t s h => ?_⟩
  refine ⟨T, 𝟙 T, prod.lift (s ≫ prod.fst) t, openEmbedding_id T, ?_, ?_,
    fun Z z w hzt hzs => ⟨z, Category.comp_id z, ?_⟩⟩
  · rw [Category.id_comp, prod.lift_snd]
  · rw [Category.id_comp]
    apply prod.hom_ext
    · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
    · rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc, h]
  · apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, ← Category.assoc, hzs, Category.assoc, prod.map_fst,
        Category.comp_id]
    · rw [Category.assoc, prod.lift_snd, hzt]

/-- An object of the site `FEmb_d` of a site of structured manifolds: a submersion with
`d`-dimensional fibres to a structured cartesian space. The morphisms of the category are the
fiberwise open embeddings.

See more: grady-pavlov-extended-field-theories-local p.22 -/
structure FEmb (S : StructuredSite) (d : ℕ) : Type where
  /-- The total space. -/
  total : S.Obj
  /-- The base. -/
  base : S.Obj
  /-- The projection. -/
  proj : total ⟶ base
  /-- The projection is a submersion with `d`-dimensional fibres. -/
  isSubmersion : S.IsSubmersion d proj
  /-- The base is a structured cartesian space. -/
  cartesian_base : S.cartesian base

namespace FEmb

variable {d : ℕ}

/-- A morphism of `FEmb_d`: maps of total spaces and of bases forming a fiberwise open
embedding. -/
@[ext]
structure Hom (X Y : S.FEmb d) : Type where
  /-- The map of total spaces. -/
  total : X.total ⟶ Y.total
  /-- The map of bases. -/
  base : X.base ⟶ Y.base
  /-- The square is a fiberwise open embedding. -/
  isFiberwiseOpenEmbedding : S.IsFiberwiseOpenEmbedding X.proj Y.proj total base

instance : Category (S.FEmb d) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, isFiberwiseOpenEmbedding_id X.proj⟩
  comp φ ψ := ⟨φ.total ≫ ψ.total, φ.base ≫ ψ.base,
    φ.isFiberwiseOpenEmbedding.comp ψ.isFiberwiseOpenEmbedding⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Morphisms of `FEmb_d` with equal components are equal. -/
@[ext]
theorem hom_ext {X Y : S.FEmb d} {φ ψ : X ⟶ Y} (h : φ.total = ψ.total) (h' : φ.base = ψ.base) :
    φ = ψ :=
  Hom.ext h h'

/-- The components of an identity. -/
@[simp]
theorem id_total (X : S.FEmb d) : (𝟙 X : X ⟶ X).total = 𝟙 _ :=
  rfl

/-- The components of an identity. -/
@[simp]
theorem id_base (X : S.FEmb d) : (𝟙 X : X ⟶ X).base = 𝟙 _ :=
  rfl

/-- The map of total spaces of a composite. -/
@[simp]
theorem comp_total {X Y Z : S.FEmb d} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).total = φ.total ≫ ψ.total :=
  rfl

/-- The map of bases of a composite. -/
@[simp]
theorem comp_base {X Y Z : S.FEmb d} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).base = φ.base ≫ ψ.base :=
  rfl

/-- The covering families of `FEmb_d`: both components of every member are open embeddings and
the maps of total spaces cover the total space. The bases need not cover.

See more: grady-pavlov-extended-field-theories-local p.22 -/
def precoverage (S : StructuredSite) (d : ℕ) : Precoverage (S.FEmb d) where
  coverings X := {R | (∀ ⦃Y⦄ (φ : Y ⟶ X), R φ →
      IsStructuredOpenEmbedding S.reduction φ.total ∧
        IsStructuredOpenEmbedding S.reduction φ.base) ∧
    ∀ x : S.reduction.obj X.total, ∃ (Y : S.FEmb d) (φ : Y ⟶ X), R φ ∧
      x ∈ Set.range (S.reduction.map φ.total)}

/-- The trivial family `ι M × U → U` of a `d`-dimensional manifold `M` over a structured
cartesian space `U`. -/
abbrev trivial (S : StructuredSite) {d : ℕ} (M : SmallSmoothManifoldCat) (hM : M.dim = d)
    (U : S.StCart) : S.FEmb d where
  total := S.embedding.obj M ⨯ U.obj
  base := U.obj
  proj := prod.snd
  isSubmersion := isSubmersion_embedding_prod_snd hM U.property
  cartesian_base := U.property

/-- An open embedding of total spaces over the base is a morphism of trivial families. -/
def trivialHom {M N : SmallSmoothManifoldCat} {hM : M.dim = d} {hN : N.dim = d} {U : S.StCart}
    (f : S.embedding.obj M ⨯ U.obj ⟶ S.embedding.obj N ⨯ U.obj) (hf : f ≫ prod.snd = prod.snd)
    (ho : IsStructuredOpenEmbedding S.reduction f) :
    trivial S M hM U ⟶ trivial S N hN U where
  total := f
  base := 𝟙 U.obj
  isFiberwiseOpenEmbedding := isFiberwiseOpenEmbedding_of_openEmbedding hf ho

/-- The base change of a trivial family along a map of structured cartesian spaces. -/
def trivialBaseChange (M : SmallSmoothManifoldCat) (hM : M.dim = d) {U' U : S.StCart}
    (g : U' ⟶ U) : trivial S M hM U' ⟶ trivial S M hM U where
  total := prod.map (𝟙 _) g.hom
  base := g.hom
  isFiberwiseOpenEmbedding := isFiberwiseOpenEmbedding_prod_map _ g.hom

end FEmb

end StructuredSite

end Manifold

end
