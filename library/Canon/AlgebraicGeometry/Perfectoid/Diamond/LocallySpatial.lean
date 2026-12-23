import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.RingTheory.RingHom.Etale

universe u v w

open CategoryTheory Opposite Limits Topology

namespace ComplementaryLemmas.Diamond

open AlgebraicGeometry.Perfectoid

variable {C : Type u} [Category.{v} C]

/-- `D` is a `J`-sheaf and a quotient `X/R` of a representable `X` by an equivalence relation
`s, t : R → X` whose projections lie in the class `W`: some `π : h_X → D` is a surjection of
`J`-sheaves with kernel pair `R`. -/
def IsQuotientByRelation (J : GrothendieckTopology C) (W : MorphismProperty C)
    (D : Cᵒᵖ ⥤ Type v) : Prop :=
  Presieve.IsSheaf J D ∧ ∃ (X R : C) (s t : R ⟶ X) (π : yoneda.obj X ⟶ D),
    W s ∧ W t ∧ IsPullback (yoneda.map s) (yoneda.map t) π π ∧ Presheaf.IsLocallySurjective J π

variable (P : PerfdData.{u, v, w} C) {X Y : C}

/-- `f : X → Y` is the finite étale map of a finite étale algebra over `𝒪(Y)`: the algebra `𝒪(X)`
is finite étale, and over `Y` a map `T → X` is the same as a map `𝒪(X) → 𝒪(T)` of `𝒪(Y)`-algebras.
For an affinoid `Y = Spa(B, B⁺)` these are the finite étale maps `Spa(A, A⁺) → Spa(B, B⁺)`: `A` is
finite étale over `B`, and `A⁺` is the integral closure of `B⁺` in `A`, which is what the maps from
`T` say without `A⁺`. -/
def IsFiniteEtale (f : X ⟶ Y) : Prop :=
  (P.ring.map f.op).hom.Finite ∧ (P.ring.map f.op).hom.Etale ∧
    ∀ {T : C} (g : T ⟶ Y) (φ : P.ring.obj (op X) ⟶ P.ring.obj (op T)),
      P.ring.map f.op ≫ φ = P.ring.map g.op → ∃! h : T ⟶ X, h ≫ f = g ∧ P.ring.map h.op = φ

/-- `f : X → Y` is étale: every point of `X` has an open neighbourhood `U` on which `f` is an open
immersion `U ↪ W` followed by a finite étale map `W → V` to an open `V ⊆ Y`. -/
def IsEtale (f : X ⟶ Y) : Prop :=
  ∀ x : P.space.obj X, ∃ (U W V : C) (i : U ⟶ X) (j : U ⟶ W) (g : W ⟶ V) (k : V ⟶ Y),
    P.openImmersion i ∧ P.openImmersion j ∧ IsFiniteEtale P g ∧ P.openImmersion k ∧
      x ∈ Set.range (P.space.map i) ∧ i ≫ f = j ≫ g ≫ k

/-- A map `f : X → Y` of affinoid perfectoid spaces is affinoid pro-étale: over `Y`, the space `X`
is the limit of a cofiltered system of affinoid perfectoid spaces étale over `Y`. (Its pair
`(A, A⁺)` is then the completed filtered colimit of theirs.) -/
def IsAffinoidProEtale (f : X ⟶ Y) : Prop :=
  P.IsAffinoid X ∧ P.IsAffinoid Y ∧ ∃ (I : Type w) (_ : SmallCategory I) (_ : IsCofiltered I)
    (F : I ⥤ Over Y) (π : (Functor.const I).obj (Over.mk f) ⟶ F),
    (∀ i, P.IsAffinoid (F.obj i).left ∧ IsEtale P (F.obj i).hom) ∧
      Nonempty (IsLimit (Cone.mk (Over.mk f) π))

/-- `f : X → Y` is pro-étale: locally on `X` and `Y` it is affinoid pro-étale. -/
def IsProEtale (f : X ⟶ Y) : Prop :=
  ∀ x : P.space.obj X, ∃ (U V : C) (i : U ⟶ X) (g : U ⟶ V) (k : V ⟶ Y),
    P.openImmersion i ∧ P.openImmersion k ∧ x ∈ Set.range (P.space.map i) ∧
      IsAffinoidProEtale P g ∧ i ≫ f = g ≫ k

/-- The pro-étale topology. The covers `{fᵢ : Xᵢ → Y}` are the families of pro-étale maps for which
every quasicompact open of `|Y|` is the union of the images of quasicompact opens of finitely many
of the `|Xᵢ|`. -/
def proEtaleTopology : GrothendieckTopology C :=
  Precoverage.toGrothendieck ⟨fun Y R => (∀ ⦃Z : C⦄ (f : Z ⟶ Y), R f → IsProEtale P f) ∧
    ∀ U : Set (P.space.obj Y), IsOpen U → IsCompact U →
      ∃ (s : Finset (Σ Z : C, {f : Z ⟶ Y // R f})) (V : ∀ a : Σ Z : C, {f : Z ⟶ Y // R f},
        Set (P.space.obj a.1)), (∀ a ∈ s, IsOpen (V a) ∧ IsCompact (V a)) ∧
          U = ⋃ a ∈ s, P.space.map a.2.1 '' V a⟩

/-- A diamond: a pro-étale sheaf `D` that is a quotient `X/R` of a perfectoid space `X` by an
equivalence relation `R ⊆ X × X`, where `R` is a perfectoid space and both projections `R → X` are
pro-étale.

See more: scholze-weinstein-berkeley p.70 -/
def IsDiamond (D : Cᵒᵖ ⥤ Type v) : Prop :=
  IsQuotientByRelation (proEtaleTopology P) (fun _ _ f => IsProEtale P f) D

/-- A locally spatial diamond: a diamond that is locally spatial as a v-sheaf, that is, covered by
spatial open subsheaves.

See more: scholze-weinstein-berkeley p.162 ; scholze-weinstein-berkeley p.70 -/
def IsLocallySpatialDiamond (D : Cᵒᵖ ⥤ Type v) : Prop :=
  IsDiamond P D ∧ P.IsLocallySpatial D

end ComplementaryLemmas.Diamond
