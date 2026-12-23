import Canon.Lemmas.Manifold.StructuredFamilyProduct
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# The site of families of manifolds enriched in smooth sets

The families of `d`-dimensional manifolds over structured cartesian spaces have, besides their
fiberwise open embeddings, smooth sets of them: a point parametrised by a cartesian space `L` is a
fiberwise open embedding out of the product of the source with `L` whose map of bases does not
depend on `L`. With the covering families of the site of families this is an enriched site.

Cartesian spaces are open subsets of Euclidean spaces, and the manifolds of a site of structured
manifolds are carried by sets of real numbers, so the inclusion of the former into the latter
takes an injection of each Euclidean space into `ℝ`. Another choice gives an isomorphic functor.

## Main definitions

* `CartesianSpace.toManifolds`: the inclusion of cartesian spaces into manifolds.
* `Manifold.StructuredSite.fembBar`: the enriched site.
-/

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace CartesianSpace

open SmallSmoothManifoldCat.Sanity

/-- Every Euclidean space has at most as many points as `ℝ`. -/
theorem nonempty_embedding_real (n : ℕ) : Nonempty (EuclideanSpace ℝ (Fin n) ↪ ℝ) := by
  induction n with
  | zero => exact ⟨⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    obtain ⟨j⟩ := ih
    obtain ⟨p⟩ := nonempty_prod_embedding
    refine ⟨⟨fun x => p (x 0, j (WithLp.toLp 2 (Fin.tail x.ofLp))), fun x y h => ?_⟩⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (p.injective h)
    refine PiLp.ext fun i => ?_
    refine Fin.cases h₁ (fun k => ?_) i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => v k) (j.injective h₂)

/-- An injection of the points of a cartesian space into `ℝ`. -/
def code (A : CartesianSpace) : A.carrier → ℝ :=
  (nonempty_embedding_real A.dim).some ∘ Subtype.val

/-- The injection is injective. -/
theorem code_injective (A : CartesianSpace) : Function.Injective A.code :=
  (nonempty_embedding_real A.dim).some.injective.comp Subtype.val_injective

/-- A cartesian space as a manifold carried by a set of real numbers. -/
abbrev toManifold (A : CartesianSpace) : SmallSmoothManifoldCat :=
  ofEmbedding (𝓡 A.dim) A.dim (ContinuousLinearEquiv.refl ℝ _) A.code A.code_injective

/-- The manifold of a cartesian space is diffeomorphic to it. -/
def toManifoldDiffeo (A : CartesianSpace) :
    Diffeomorph (𝓡 A.dim) (𝓡 A.dim) A.toManifold A.carrier ∞ :=
  ofEmbedding.diffeo _ _ _ _ _

/-- The inclusion of the cartesian spaces into the manifolds carried by sets of real numbers. -/
def toManifolds : CartesianSpace ⥤ SmallSmoothManifoldCat where
  obj := toManifold
  map {A B} f := (⟨fun x => B.toManifoldDiffeo.symm (f (A.toManifoldDiffeo x)),
    B.toManifoldDiffeo.symm.contMDiff.comp (f.contMDiff.comp A.toManifoldDiffeo.contMDiff)⟩ :
      C^∞⟮𝓡 A.dim, A.toManifold; 𝓡 B.dim, B.toManifold⟯)
  map_id A := ContMDiffMap.ext fun x => A.toManifoldDiffeo.symm_apply_apply x
  map_comp {A B D} f g := ContMDiffMap.ext fun x =>
    congrArg (fun y => D.toManifoldDiffeo.symm (g y))
      (B.toManifoldDiffeo.apply_symm_apply (f (A.toManifoldDiffeo x))).symm

end CartesianSpace

namespace Manifold

namespace StructuredSite

variable (S : StructuredSite)

/-- A cartesian space as a structured cartesian space, by the embedding functor of the site. -/
def cartesianSpaces : CartesianSpace ⥤ S.StCart :=
  S.cartesian.lift (CartesianSpace.toManifolds ⋙ S.embedding) fun A => by
    obtain ⟨e⟩ := A.diffeomorphic
    exact cartesian_embedding_obj S (n := A.dim) ⟨A.toManifoldDiffeo.trans e⟩

namespace FEmb

variable {S} {d : ℕ}

/-- The product of a family `W → U` with the identity of a structured cartesian space `L`: the
family `W × L → U × L`. -/
abbrev prodFamily (X : S.FEmb d) (L : S.StCart) : S.FEmb d where
  total := X.total ⨯ L.obj
  base := X.base ⨯ L.obj
  proj := prod.map X.proj (𝟙 L.obj)
  isSubmersion := X.isSubmersion.prodMap_id L.property
  cartesian_base := cartesian_prod X.cartesian_base L.property

/-- The projection of `W × L → U × L` to `W → U`. -/
def prodFamilyFst (X : S.FEmb d) (L : S.StCart) : X.prodFamily L ⟶ X where
  total := prod.fst
  base := prod.fst
  isFiberwiseOpenEmbedding := by
    refine ⟨(prod.map_fst _ _).symm, fun T t s hts => ?_⟩
    refine ⟨T, 𝟙 T, prod.lift s (t ≫ prod.snd), openEmbedding_id T, ?_, ?_,
      fun Z z w hzt hzs => ⟨z, Category.comp_id z, ?_⟩⟩
    · apply prod.hom_ext
      · rw [Category.id_comp, Category.assoc, prod.map_fst, prod.lift_fst_assoc, hts]
      · rw [Category.id_comp, Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd]
    · rw [Category.id_comp, prod.lift_fst]
    · have h := congrArg (fun c => CategoryStruct.comp c prod.snd) hzt
      simp only [Category.assoc, prod.map_snd, Category.comp_id] at h
      exact prod.hom_ext (by rw [Category.assoc, prod.lift_fst, hzs])
        (by rw [Category.assoc, prod.lift_snd, h])

/-- A morphism out of `W × L → U × L`, paired with a map of the parameter spaces. -/
def pairing {X Y : S.FEmb d} {L L' : S.StCart} (φ : X.prodFamily L ⟶ Y) (a : L ⟶ L') :
    X.prodFamily L ⟶ Y.prodFamily L' where
  total := prod.lift φ.total (prod.snd ≫ a.hom)
  base := prod.lift φ.base (prod.snd ≫ a.hom)
  isFiberwiseOpenEmbedding :=
    φ.isFiberwiseOpenEmbedding.lift (by rw [prod.map_snd_assoc, Category.id_comp])

/-- An `L`-point of the smooth set of morphisms from `W → U` to `W' → U'`: a morphism of families
`(f : W × L → W', u : U × L → U')` out of the product of the source with `L` such that `u` is the
projection to `U` followed by a map `U → U'`. -/
abbrev Point (X Y : S.FEmb d) (L : S.StCart) : Type :=
  { φ : X.prodFamily L ⟶ Y // ∃ u₀ : X.base ⟶ Y.base, φ.base = prod.fst ≫ u₀ }

namespace Point

variable {X Y Z W : S.FEmb d} {L L' L'' : S.StCart}

/-- Two points with the same maps are equal. -/
@[ext]
theorem ext {φ ψ : Point X Y L} (h : φ.1.total = ψ.1.total) (h' : φ.1.base = ψ.1.base) : φ = ψ :=
  Subtype.ext (FEmb.hom_ext h h')

/-- Restriction of a point along a map of parameter spaces. -/
def restrict (a : L' ⟶ L) (φ : Point X Y L) : Point X Y L' :=
  ⟨pairing (X.prodFamilyFst L') a ≫ φ.1, by
    obtain ⟨u, hu⟩ := φ.2
    refine ⟨u, ?_⟩
    change prod.lift prod.fst (prod.snd ≫ a.hom) ≫ φ.1.base = _
    rw [hu, prod.lift_fst_assoc]⟩

/-- The composite of two points with the same parameter space. -/
def comp (φ : Point X Y L) (ψ : Point Y Z L) : Point X Z L :=
  ⟨pairing φ.1 (𝟙 L) ≫ ψ.1, by
    obtain ⟨u, hu⟩ := φ.2
    obtain ⟨v, hv⟩ := ψ.2
    refine ⟨u ≫ v, ?_⟩
    change prod.lift φ.1.base (prod.snd ≫ 𝟙 _) ≫ ψ.1.base = _
    rw [hv, prod.lift_fst_assoc, hu, Category.assoc]⟩

variable (X L) in
/-- The identity point: the projection of the product to its first factor. -/
def id : Point X X L :=
  ⟨X.prodFamilyFst L, 𝟙 X.base, (Category.comp_id _).symm⟩

/-- Restriction along an identity. -/
theorem restrict_id (φ : Point X Y L) : φ.restrict (𝟙 L) = φ := by
  have h (A : S.Obj) : prod.lift prod.fst (prod.snd ≫ 𝟙 L.obj) = 𝟙 (A ⨯ L.obj) := by
    rw [Category.comp_id, prod.lift_fst_snd]
  ext
  · change prod.lift prod.fst (prod.snd ≫ 𝟙 L.obj) ≫ φ.1.total = φ.1.total
    rw [h, Category.id_comp]
  · change prod.lift prod.fst (prod.snd ≫ 𝟙 L.obj) ≫ φ.1.base = φ.1.base
    rw [h, Category.id_comp]

/-- Restriction along a composite. -/
theorem restrict_comp_map (b : L'' ⟶ L') (a : L' ⟶ L) (φ : Point X Y L) :
    φ.restrict (b ≫ a) = (φ.restrict a).restrict b := by
  have h (A : S.Obj) : prod.lift prod.fst (prod.snd ≫ b.hom) ≫
      prod.lift prod.fst (prod.snd ≫ a.hom) =
      (prod.lift prod.fst (prod.snd ≫ (b ≫ a).hom) : A ⨯ L''.obj ⟶ A ⨯ L.obj) := by
    rw [prod.comp_lift, prod.lift_fst, prod.lift_snd_assoc, Category.assoc]
    rfl
  ext
  · change _ = prod.lift prod.fst _ ≫ prod.lift prod.fst _ ≫ φ.1.total
    rw [← Category.assoc, h]
    rfl
  · change _ = prod.lift prod.fst _ ≫ prod.lift prod.fst _ ≫ φ.1.base
    rw [← Category.assoc, h]
    rfl

/-- Restriction respects composition. -/
theorem restrict_comp (a : L' ⟶ L) (φ : Point X Y L) (ψ : Point Y Z L) :
    (φ.comp ψ).restrict a = (φ.restrict a).comp (ψ.restrict a) := by
  ext
  · change prod.lift prod.fst _ ≫ prod.lift φ.1.total _ ≫ ψ.1.total =
      prod.lift (prod.lift prod.fst _ ≫ φ.1.total) _ ≫ prod.lift prod.fst _ ≫ ψ.1.total
    simp only [← Category.assoc]
    congr 1
    simp [prod.comp_lift, prod.lift_snd_assoc]
    erw [prod.lift_snd, prod.lift_fst]
  · change prod.lift prod.fst _ ≫ prod.lift φ.1.base _ ≫ ψ.1.base =
      prod.lift (prod.lift prod.fst _ ≫ φ.1.base) _ ≫ prod.lift prod.fst _ ≫ ψ.1.base
    simp only [← Category.assoc]
    congr 1
    simp [prod.comp_lift, prod.lift_snd_assoc]
    erw [prod.lift_snd, prod.lift_fst]

/-- The identity point restricts to the identity point. -/
theorem restrict_idPoint (a : L' ⟶ L) : (id X L).restrict a = id X L' :=
  ext (prod.lift_fst _ _) (prod.lift_fst _ _)

/-- Left unit. -/
theorem id_comp (φ : Point X Y L) : (id X L).comp φ = φ := by
  have h (A : S.Obj) : prod.lift prod.fst (prod.snd ≫ 𝟙 L.obj) = 𝟙 (A ⨯ L.obj) := by
    rw [Category.comp_id, prod.lift_fst_snd]
  ext
  · change prod.lift prod.fst (prod.snd ≫ 𝟙 L.obj) ≫ φ.1.total = φ.1.total
    rw [h, Category.id_comp]
  · change prod.lift prod.fst (prod.snd ≫ 𝟙 L.obj) ≫ φ.1.base = φ.1.base
    rw [h, Category.id_comp]

/-- Right unit. -/
theorem comp_id (φ : Point X Y L) : φ.comp (id Y L) = φ :=
  ext (prod.lift_fst _ _) (prod.lift_fst _ _)

/-- Associativity. -/
theorem assoc (φ : Point X Y L) (ψ : Point Y Z L) (χ : Point Z W L) :
    (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) := by
  ext
  · change prod.lift (prod.lift φ.1.total _ ≫ ψ.1.total) _ ≫ χ.1.total =
      prod.lift φ.1.total _ ≫ prod.lift ψ.1.total _ ≫ χ.1.total
    rw [← Category.assoc]
    simp [prod.comp_lift]
    erw [prod.lift_snd]
  · change prod.lift (prod.lift φ.1.base _ ≫ ψ.1.base) _ ≫ χ.1.base =
      prod.lift φ.1.base _ ≫ prod.lift ψ.1.base _ ≫ χ.1.base
    rw [← Category.assoc]
    simp [prod.comp_lift]
    erw [prod.lift_snd]

end Point

/-- The smooth set of morphisms from one family to another: the presheaf on cartesian spaces of
the points. -/
def homSmoothSet (X Y : S.FEmb d) : CartesianSpaceᵒᵖ ⥤ Type where
  obj L := Point X Y (S.cartesianSpaces.obj L.unop)
  map a := ↾fun φ => φ.restrict (S.cartesianSpaces.map a.unop)
  map_id L := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    change Point.restrict (S.cartesianSpaces.map (𝟙 L.unop)) φ = φ
    rw [CategoryTheory.Functor.map_id]
    exact φ.restrict_id
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    change Point.restrict (S.cartesianSpaces.map (b.unop ≫ a.unop)) φ = _
    rw [CategoryTheory.Functor.map_comp]
    exact Point.restrict_comp_map _ _ φ

end FEmb

/-- The families of `d`-dimensional manifolds with their smooth sets of morphisms, the composition
and the identities being those of the morphisms of families. -/
@[reducible]
def enrichedFamilies (d : ℕ) : EnrichedCategory (CartesianSpaceᵒᵖ ⥤ Type) (S.FEmb d) where
  Hom X Y := FEmb.homSmoothSet X Y
  id X :=
    { app L := ↾fun _ => FEmb.Point.id X _
      naturality _ _ a := by
        ext _
        exact (FEmb.Point.restrict_idPoint (S.cartesianSpaces.map a.unop)).symm }
  comp X Y Z :=
    { app L := ↾fun p => FEmb.Point.comp p.1 p.2
      naturality _ _ a := by
        ext p
        exact (FEmb.Point.restrict_comp (S.cartesianSpaces.map a.unop) p.1 p.2).symm }
  id_comp X Y := by
    ext L φ
    exact FEmb.Point.id_comp φ
  comp_id X Y := by
    ext L φ
    exact FEmb.Point.comp_id φ
  assoc W X Y Z := by
    ext L p
    exact FEmb.Point.assoc p.1 p.2.1 p.2.2

/-- The enriched site of families of `d`-dimensional manifolds over a site of structured
manifolds: the families `W → U`, enriched in presheaves of sets on cartesian spaces, the value at
`L` of the presheaf from `W → U` to `W' → U'` being the morphisms of families out of
`W × L → U × L` whose map of bases is the projection to `U` followed by a map `U → U'`; with the
Grothendieck topology generated by the covering families of the site of families.

See more: grady-pavlov-extended-field-theories-local p.22

Convention: cartesian spaces go to manifolds by chosen injections of Euclidean spaces into `ℝ` (other choices give an isomorphic functor), then to `S` by the embedding; the topology is on the category of families, whose morphisms are the points over a one-point parameter space. -/
def fembBar (d : ℕ) :
    EnrichedCategory (CartesianSpaceᵒᵖ ⥤ Type) (S.FEmb d) × GrothendieckTopology (S.FEmb d) :=
  (S.enrichedFamilies d, (FEmb.precoverage S d).toGrothendieck)

end StructuredSite

end Manifold

end
