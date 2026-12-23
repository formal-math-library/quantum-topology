import Canon.Geometry.Manifold.Bordism.FullyExtended
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.UnitInterval

open CategoryTheory Limits Opposite Manifold Module TopologicalSpace
open scoped ContDiff Topology

noncomputable section

/-- A smooth manifold, possibly with boundary or corners and not necessarily compact: a
Hausdorff, second-countable space `M` with a `C^∞` atlas of charts in the model space `H` of a
model with corners `I`, on a finite-dimensional real vector space `E` whose dimension is the
dimension of the manifold. These are the objects of the category `Man`; its morphisms, the
`Category` instance below, are the `C^∞` maps. Everything is in `Type`.

Convention: the objects of Definition 4.3's category `Man`: a manifold is Hausdorff, second countable and smooth on one model with corners, compactness not asked; the maps of `Man` are the smooth maps of the `Category` instance; the pro-manifold is `ProManifold`, its copresheaf `ProManifold.copresheaf`.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.3.
Catalogue: qt-def-pro-manifold. -/
structure SmoothManifoldCat where
  /-- The model vector space. -/
  E : Type
  [normedAddCommGroup : NormedAddCommGroup E]
  [normedSpace : NormedSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  /-- The model space with corners. -/
  H : Type
  [topologicalSpaceH : TopologicalSpace H]
  /-- The model with corners. -/
  I : ModelWithCorners ℝ E H
  /-- The underlying space. -/
  M : Type
  [topologicalSpace : TopologicalSpace M]
  [chartedSpace : ChartedSpace H M]
  [isManifold : IsManifold I ∞ M]
  [t2Space : T2Space M]
  [secondCountableTopology : SecondCountableTopology M]

attribute [instance] SmoothManifoldCat.normedAddCommGroup SmoothManifoldCat.normedSpace
  SmoothManifoldCat.finiteDimensional SmoothManifoldCat.topologicalSpaceH
  SmoothManifoldCat.topologicalSpace SmoothManifoldCat.chartedSpace SmoothManifoldCat.isManifold
  SmoothManifoldCat.t2Space SmoothManifoldCat.secondCountableTopology

/-- The category `Man` of smooth manifolds and smooth maps.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.3.
Catalogue: qt-def-pro-manifold. -/
instance : Category.{0} SmoothManifoldCat where
  Hom X Y := C^∞⟮X.I, X.M; Y.I, Y.M⟯
  id _ := ContMDiffMap.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The open submanifold of `Y` on an open subset `U`: the subspace `U` with Mathlib's manifold
structure on an open subset of a manifold (the charts of `Y` restricted to `U`), on the model of
`Y`.
Renders only open submanifold Z ⊆ Y; without boundary and containing X are carried by NbhdIndex.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
Catalogue: qt-def-pro-manifold-of-neighbourhoods-of-an-embedding-halation. -/
abbrev SmoothManifoldCat.ofOpens (Y : SmoothManifoldCat) (U : Opens Y.M) : SmoothManifoldCat where
  E := Y.E
  H := Y.H
  I := Y.I
  M := U

/-- A *pro-manifold*: a diagram `X : D → Man` indexed by a small cofiltered category `D`.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.3.
Catalogue: qt-def-pro-manifold. -/
structure ProManifold where
  /-- The indexing category `D`. -/
  Index : Type
  [category : SmallCategory Index]
  [isCofiltered : IsCofiltered Index]
  /-- The diagram `D → Man`. -/
  diagram : Index ⥤ SmoothManifoldCat

attribute [instance] ProManifold.category ProManifold.isCofiltered

/-- The copresheaf `LX = colim_{d ∈ Dᵒᵖ} Man(X d, -)` associated to a pro-manifold `X`.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.3.
Catalogue: qt-def-pro-manifold. -/
def ProManifold.copresheaf (X : ProManifold) : SmoothManifoldCat ⥤ Type :=
  colimit (X.diagram.op ⋙ coyoneda)

/-- The category of pro-manifolds: a map `X → Y` is a map of copresheaves `LY → LX`.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.3.
Catalogue: qt-def-pro-manifold. -/
instance : Category ProManifold :=
  inferInstanceAs (Category (InducedCategory (SmoothManifoldCat ⥤ Type)ᵒᵖ
    fun X : ProManifold => op X.copresheaf))

/-- A manifold regarded as a constant pro-manifold: the diagram with value `M` on the category
with one object and its identity.

See more: Pstrągowski, p. 45, prose after Definition 4.3.
Catalogue: qt-def-pro-manifold. -/
def ProManifold.of (M : SmoothManifoldCat) : ProManifold where
  Index := Discrete PUnit
  diagram := Functor.fromPUnit M

namespace SmoothManifoldCat

variable {X Y : SmoothManifoldCat}

/-- An embedding of `X` into the interior of `Y`: a smooth embedding whose image consists of
interior points of `Y`.
X and Y are not assumed compact, against the p. 6 convention.

Convention: smooth embeddings are those of Mathlib's `IsSmoothEmbedding`, linear in suitable charts. If `Y` has a boundary, this leaves out some embeddings into its interior, such as that of a point in `[0, 1]`. They are embeddings into the interior of `Y` as a manifold without boundary, which has the same open neighbourhoods `Z` of `X` and so gives the same halation.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
See more: Schommer-Pries, thesis (2D extended TQFT), Example 3.27.
Catalogue: qt-def-pro-manifold-of-neighbourhoods-of-an-embedding-halation. -/
structure InteriorEmbedding (X Y : SmoothManifoldCat) where
  /-- The embedding. -/
  toFun : X.M → Y.M
  isSmoothEmbedding : IsSmoothEmbedding X.I Y.I ∞ toFun
  range_subset_interior : Set.range toFun ⊆ Y.I.interior Y.M

namespace InteriorEmbedding

variable (e : InteriorEmbedding X Y)

/-- The open boundaryless submanifolds `Z ⊆ Y` containing `X`, ordered by inclusion.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
See more: Schommer-Pries, thesis (2D extended TQFT), Example 3.27.
Catalogue: qt-def-pro-manifold-of-neighbourhoods-of-an-embedding-halation. -/
def NbhdIndex : Type := {U : Opens Y.M // Set.range e.toFun ⊆ U ∧ (U : Set Y.M) ⊆ Y.I.interior Y.M}

/-- Inclusion order on neighbourhoods.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
Catalogue: qt-def-pro-manifold-of-neighbourhoods-of-an-embedding-halation. -/
instance : Preorder e.NbhdIndex := Subtype.preorder _

/-- Neighbourhoods are codirected (intersections) and the interior of `Y` is one: cofiltered.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
Catalogue: qt-def-pro-manifold-of-neighbourhoods-of-an-embedding-halation. -/
instance : IsCofiltered e.NbhdIndex :=
  haveI : IsCodirectedOrder e.NbhdIndex := ⟨fun U V => ⟨⟨U.1 ⊓ V.1,
    Set.subset_inter U.2.1 V.2.1, fun _ h => U.2.2 h.1⟩,
    (inf_le_left : U.1 ⊓ V.1 ≤ U.1), (inf_le_right : U.1 ⊓ V.1 ≤ V.1)⟩⟩
  haveI : Nonempty e.NbhdIndex := ⟨⟨⟨_, Y.I.isOpen_interior (n := ∞)
    (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])⟩,
    e.range_subset_interior, le_rfl⟩⟩
  inferInstance

/-- The diagram `Z ↦ Z` of neighbourhoods, with the inclusions.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
Catalogue: qt-def-pro-manifold-of-neighbourhoods-of-an-embedding-halation. -/
def nbhdDiagram : e.NbhdIndex ⥤ SmoothManifoldCat where
  obj U := Y.ofOpens U.1
  map h := ⟨Opens.inclusion (leOfHom h), contMDiff_inclusion (I := Y.I) (leOfHom h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pro-manifold `X̂` of neighbourhoods of `X` in `Y`.
X and Y are not assumed compact, against the p. 6 convention.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
See more: Schommer-Pries, thesis (2D extended TQFT), Example 3.27.
Catalogue: qt-def-pro-manifold-of-neighbourhoods-of-an-embedding-halation. -/
def nbhd : ProManifold := ⟨e.NbhdIndex, e.nbhdDiagram⟩

/-- Each neighbourhood contains the image of `X`. -/
theorem toFun_mem (U : e.NbhdIndex) (x : X.M) : e.toFun x ∈ U.1 := U.2.1 ⟨x, rfl⟩
/-- The corestriction `X → Z` of the embedding to a neighbourhood.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
Catalogue: qt-def-pro-manifold-of-neighbourhoods-of-an-embedding-halation. -/
def corestrict (U : e.NbhdIndex) : X ⟶ Y.ofOpens U.1 :=
  ⟨fun x => ⟨e.toFun x, e.toFun_mem U x⟩,
    (ContMDiff.subtypeVal_comp_iff (I := X.I) (I' := Y.I) _ _).mp e.isSmoothEmbedding.contMDiff⟩
/-- The *halation* `X ↪ X̂` associated to the embedding, induced by the corestrictions.
X and Y are not assumed compact, against the p. 6 convention.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
See more: Schommer-Pries, thesis (2D extended TQFT), Example 3.27.
Catalogue: qt-def-pro-manifold-of-neighbourhoods-of-an-embedding-halation. -/
def toNbhd : ProManifold.of X ⟶ e.nbhd :=
  ⟨(colimit.desc (e.nbhd.diagram.op ⋙ coyoneda)
    { pt := (ProManifold.of X).copresheaf
      ι := { app := fun U => coyoneda.map (e.corestrict U.unop).op ≫
                colimit.ι ((ProManifold.of X).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩)
             naturality := fun _ _ _ => by ext; rfl } }).op⟩

/-- The *dimension* of the halation of `e`: the dimension of the ambient manifold `Y`.
It is defined on the embedding, and X and Y are not assumed compact, against the p. 6 convention.
For empty `Y.M` the value is only the rank of the model space, not an intrinsic invariant.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.6.
Catalogue: qt-def-dimension-of-a-halation. -/
def dim (_ : InteriorEmbedding X Y) : ℕ := finrank ℝ Y.E

/-- The codimension `dim Y - dim X` of the embedding.
The source never defines codimension: the dimension of Definition 4.6 minus dim X, by
ℕ-subtraction, so 0 if dim X > dim Y; for nonempty X the rank is `finrank_normalSpace`.

Convention: `dim Y - dim X` is taken in the natural numbers, so it is `0` when `dim X > dim Y`; an embedding allows that only for empty `X`, which has no normal space; for nonempty `X` it is the rank of every normal space.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.7.
Catalogue: qt-def-coorientation-of-a-halation. -/
def codim : ℕ := e.dim - finrank ℝ X.E

/-- The *restriction* of the halation to a submanifold `j : X' ↪ X`: neighbourhoods of `X'` in `Y`.
It acts on the presenting embedding: given a smooth map `j` whose composite with `e` is a
smooth embedding, it returns the interior embedding `e ∘ j` of `X'` in `Y`. Embeddings of `X`
whose halations are isomorphic under `X` restrict to embeddings of `X'` whose halations are
isomorphic under `X'`: up to isomorphism the restricted halation depends on the halation over
`X` alone, not on the embedding that presents it.

Convention: the halation is given by the representative embedding `e` that the passage picks, its halation being `e.toNbhd`; the value is the composite embedding of `X'` into `Y`, and the restricted halation over `X'` is `(e.restrict j hj).toNbhd`. `j` is any smooth map with `e ∘ j` an embedding.
Convention: `hj` asks for an embedding in the sense of `InteriorEmbedding`. If `Y` has a boundary, a submanifold that this leaves out is embedded in the interior of `Y` as a manifold without boundary, and the halation is restricted to it there.

See more: Pstrągowski, Dualizable objects in bicategories, p. 46, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def restrict {X' : SmoothManifoldCat} (j : C^∞⟮X'.I, X'.M; X.I, X.M⟯)
    (hj : IsSmoothEmbedding X'.I Y.I ∞ (e.toFun ∘ j)) : InteriorEmbedding X' Y where
  toFun := e.toFun ∘ j
  isSmoothEmbedding := hj
  range_subset_interior := by rintro _ ⟨x, rfl⟩; exact e.range_subset_interior ⟨j x, rfl⟩

/-- The normal space `N_x = T_{i x} Y / dᵢ(T_x X)` at a point `x` of `X`: the fibre at `x` of the
normal bundle `N_{X ⊆ Z}`. It is taken in `Y` and is the same for every open `Z ⊆ Y` containing the
image, the tangent space of an open subset at a point being that of `Y`; its rank is the
codimension. The fibres are tied together by the continuous frames of `Coorientation`.
Definition 4.7 prints no formula for N.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.7.
Catalogue: qt-def-coorientation-of-a-halation. -/
abbrev normalSpace (x : X.M) : Type := TangentSpace Y.I (e.toFun x) ⧸
  LinearMap.range (mfderiv X.I Y.I e.toFun x :
    TangentSpace X.I x →ₗ[ℝ] TangentSpace Y.I (e.toFun x))

/-- A *coorientation*: orientations of the normal spaces, locally the orientation of a frame of
continuous vector fields along `X`. In codimension `0` the only one is the positive orientation.
X and Y are not assumed compact; users carry compactness.
⸢Compatible⸣ over Z is read as one family on the fibres taken in Y.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.7.
See more: Schommer-Pries, thesis (2D extended TQFT), p. 197, prose.
Catalogue: qt-def-coorientation-of-a-halation. -/
@[ext] structure Coorientation where
  /-- The orientation of each normal space. -/
  orientation : ∀ x : X.M, Orientation ℝ (e.normalSpace x) (Fin e.codim)
  exists_frame : ∀ x₀ : X.M, ∃ U ∈ 𝓝 x₀, ∃ v : Fin e.codim → X.M → TangentBundle Y.I Y.M,
    (∀ k, Continuous (v k)) ∧ (∀ k x, (v k x).proj = e.toFun x) ∧ ∀ x ∈ U,
      ∃ b : Basis (Fin e.codim) ℝ (e.normalSpace x),
        (∀ k, b k = Submodule.Quotient.mk (v k x).2) ∧ b.orientation = orientation x

end InteriorEmbedding

/-- A cooriented halation of dimension `n` over `X`, presented by an embedding.
A type of presentations (Y, emb, coorientation), not of pro-manifolds under X: equality of
terms is not isomorphism of halations; X is not asked compact.

Convention: a halation is given by a presentation, an embedding `emb` of `X` into the interior of `Y`; the halation itself is the arrow `emb.toNbhd` of pro-manifolds, of dimension `n` (`ProManifold.IsHalationOfDim`). Isomorphic halations may have several presentations; none are identified here.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.8.
Catalogue: qt-def-2-halo-over-a-manifold. -/
structure CoorientedHalation (X : SmoothManifoldCat) (n : ℕ) where
  /-- The ambient manifold. -/
  Y : SmoothManifoldCat
  /-- The embedding. -/
  emb : InteriorEmbedding X Y
  dim_eq : emb.dim = n
  /-- The coorientation. -/
  coorientation : emb.Coorientation

/-- A *2-halo* over `X^k`: for `k < 2`, cooriented halations `X ⊆ X̂₁ ⊆ X̂₂` of dimensions `1, 2`,
the inclusion `X̂₁ ⊆ X̂₂` represented by a smooth embedding `U₁ ↪ int Y₂` of a neighbourhood `U₁`
of `X` in `Y₁` extending `X ↪ Y₂`; for `k = 2`, one of dimension `2`; for `k > 2`, none.
A type of presentations (Y₁, Y₂, U₁, incl), not of pro-manifolds under X: equality of terms
is not isomorphism of haloes; X is not asked compact.

Convention: each halation is given by a presentation (`CoorientedHalation`) and the inclusion `X̂₁ ⊆ X̂₂` by an embedding into the interior of `Y₂` of an open neighbourhood of `X` in `Y₁`, extending the embedding of `X`. Isomorphic haloes may have several presentations; none are identified here.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.8.
Catalogue: qt-def-2-halo-over-a-manifold. -/
inductive TwoHalo (X : SmoothManifoldCat) : Type 1
  | ofLt (h : finrank ℝ X.E < 2) (h₁ : CoorientedHalation X 1) (h₂ : CoorientedHalation X 2)
      (U₁ : h₁.emb.NbhdIndex) (incl : InteriorEmbedding (h₁.Y.ofOpens U₁.1) h₂.Y)
      (incl_extends : ∀ x, incl.toFun ⟨h₁.emb.toFun x, h₁.emb.toFun_mem U₁ x⟩ = h₂.emb.toFun x)
  | ofEq (h : finrank ℝ X.E = 2) (h₂ : CoorientedHalation X 2)

end SmoothManifoldCat

/-- `f : X → P` *is a halation of dimension `n`*: isomorphic under `X` to `X ↪ X̂` of an
embedding into the interior of an `n`-manifold.
X and Y are not assumed compact, against the p. 6 convention. The dimension is a relation in `n`,
functional only for nonempty `X`: for empty `X` a halation is of every dimension `n`.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.6.
Catalogue: qt-def-dimension-of-a-halation. -/
def ProManifold.IsHalationOfDim {X : SmoothManifoldCat} {P : ProManifold}
    (f : ProManifold.of X ⟶ P) (n : ℕ) : Prop :=
  ∃ (Y : SmoothManifoldCat) (e : X.InteriorEmbedding Y), e.dim = n ∧
    Nonempty (Under.mk f ≅ Under.mk e.toNbhd)

/-- The category of *halations over `X`*: the full replete subcategory of pro-manifolds under `X`.
X and Y are not assumed compact, against the p. 6 convention.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
See more: Schommer-Pries, thesis (2D extended TQFT), Example 3.27.
Catalogue: qt-def-pro-manifold-of-neighbourhoods-of-an-embedding-halation. -/
def ProManifold.Halation (X : SmoothManifoldCat) : Type 1 :=
  ObjectProperty.FullSubcategory fun A : Under (ProManifold.of X) => ∃ n, IsHalationOfDim A.hom n

/-- Halations over `X` form a category: a map is any map of pro-manifolds under `X`. -/
instance (X : SmoothManifoldCat) : Category (ProManifold.Halation X) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory
    fun A : Under (ProManifold.of X) => ∃ n, ProManifold.IsHalationOfDim A.hom n))

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {D : ℕ}

/-- An *isotopy* of `D`-framings `φ ⇝ ψ`: a continuous family of `D`-framings over `[0, 1]`.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 1.7, unnumbered continuation.
Catalogue: qt-def-isotopy-of-framings. -/
structure Manifold.DFraming.Isotopy (φ ψ : DFraming I M D) where
  /-- The framing at time `t`. -/
  toFun : unitInterval → DFraming I M D
  continuous_toFun : Continuous fun p : unitInterval ×
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
        (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) =>
    (toFun p.1).toFraming.toTrivialization p.2
  toFun_zero : toFun 0 = φ
  toFun_one : toFun 1 = ψ

end Isotopy

end
