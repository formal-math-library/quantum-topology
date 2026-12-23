import Canon.Geometry.Manifold.Bordism.Halation
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.Widesubcategory

open CategoryTheory Limits Opposite Manifold Module
open scoped ContDiff

noncomputable section

/-- A manifold `M` as a pro-manifold over the point, functorially. The pro-map induced by a smooth
map `f : M → N` has as map of copresheaves `Man(N, -) → Man(M, -)` the precomposition by `f`.
Definition 3.22 describes this inclusion of manifolds into pro-manifolds in words, but does not
spell out its action on maps. Definition 3.28 uses it in `X ↪ X̂`.

See more: Schommer-Pries, thesis (2D extended TQFT), Definition 3.22.
See more: Schommer-Pries, thesis (2D extended TQFT), Definition 3.28.

Catalogue: qt-def-halation. -/
def ProManifold.ofFunctor : SmoothManifoldCat ⥤ ProManifold where
  obj := ProManifold.of
  map {M N} f := ⟨(colimit.desc ((ProManifold.of N).diagram.op ⋙ coyoneda)
    { pt := (ProManifold.of M).copresheaf
      ι := { app := fun _ => coyoneda.map f.op ≫
                colimit.ι ((ProManifold.of M).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩)
             naturality := fun _ _ _ => by ext; rfl } }).op⟩
  map_id M := by
    apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply colimit.hom_ext
    intro j
    erw [colimit.ι_desc]
    ext
    rfl
  map_comp {M N P} f g := by
    apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply colimit.hom_ext
    intro j
    erw [colimit.ι_desc, colimit.ι_desc_assoc]
    dsimp only [Quiver.Hom.unop_op]
    erw [Category.assoc, colimit.ι_desc]
    ext
    rfl

/-- The category `Man` (Definition 3.28; the hat as on p. 193) of *manifolds with halation*.
An object is a manifold `X` with a halation
`X ↪ X̂`: an arrow of pro-manifolds isomorphic under `X` to `X ↪ (X ⊆ Z)^` for an embedding of `X`
into the interior of a manifold `Z`, a *representative*. A map `(X, X̂) → (Y, Ŷ)` is a pair
`(f, f̂)` of a smooth map `f : X → Y` and a pro-map `f̂ : X̂ → Ŷ` making the square commute.
Example 3.27 states an embedding `X ⊆ Y` of manifolds with no interior condition; asking for an
embedding into the interior of `Z` here is literally narrower, although the source's own wording
elsewhere already requires it. Example 3.27 states no compactness hypothesis, and none is assumed
here. That the `∃ n` says no more than a representative exists is
`HalationAnyDim.exists_isHalationOfDim_iff`.
Definition 3.28 mentions no dimension; the `∃ n` over the dimension of the representative is
added here, not taken from the source.

See more: Schommer-Pries, thesis (2D extended TQFT), Example 3.27.
See more: Schommer-Pries, thesis (2D extended TQFT), Definition 3.28.
Catalogue: qt-def-halation. -/
abbrev ManifoldWithHalation : Type 1 :=
  ObjectProperty.FullSubcategory fun A : Comma ProManifold.ofFunctor (𝟭 ProManifold) =>
    ∃ n, ProManifold.IsHalationOfDim (X := A.left) A.hom n

namespace SmoothManifoldCat.InteriorEmbedding

variable {X X' Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y)
  (j : C^∞⟮X'.I, X'.M; X.I, X.M⟯) (hj : IsSmoothEmbedding X'.I Y.I ∞ (e.toFun ∘ j))

/-- The *restriction map* `(X' ⊆ Y)^ → (X ⊆ Y)^` along a submanifold `j : X' ↪ X`. Its source is
the restriction `X̂|_{X'}` of the halation `X̂ = (X ⊆ Y)^`. Every neighbourhood `U` of `X` in `Y`
is one of `X'`, and the map `L(X ⊆ Y)^ → L(X' ⊆ Y)^` of copresheaves sends the class at `U` of
`g : U → Z` to its class at `U`. The source prints `Ŷ|_X` and leaves this map unnamed.

See more: Schommer-Pries, thesis (2D extended TQFT), p. 193, prose (following Corollary 3.32).
Catalogue: qt-def-category-man-d-of-d-manifolds-with-halation. -/
def restrictNbhdMap : (e.restrict j hj).nbhd ⟶ e.nbhd :=
  let R : e.NbhdIndex ⥤ (e.restrict j hj).NbhdIndex := Monotone.functor
    (f := fun U => ⟨U.1, by rintro _ ⟨x, rfl⟩; exact U.2.1 ⟨j x, rfl⟩, U.2.2⟩) fun _ _ h => h
  ⟨(colimit.desc (e.nbhd.diagram.op ⋙ coyoneda)
    { pt := (e.restrict j hj).nbhd.copresheaf
      ι := { app := fun U => colimit.ι ((e.restrict j hj).nbhd.diagram.op ⋙ coyoneda)
                (op (R.obj U.unop))
             naturality := fun _ _ h => (colimit.w ((e.restrict j hj).nbhd.diagram.op ⋙ coyoneda)
                (R.map h.unop).op).trans (Category.comp_id _).symm } }).op⟩

end SmoothManifoldCat.InteriorEmbedding

namespace ManifoldWithHalation

open SmoothManifoldCat

/-- The manifold `X` of a manifold with halation `(X, X̂)`. -/
def manifold (A : ManifoldWithHalation) : SmoothManifoldCat :=
  A.obj.left

/-- The pro-manifold `X̂` of a manifold with halation `(X, X̂)`. -/
def proManifold (A : ManifoldWithHalation) : ProManifold :=
  A.obj.right

/-- The halation `X ↪ X̂` of a manifold with halation `(X, X̂)`. -/
def halation (A : ManifoldWithHalation) : ProManifold.of A.manifold ⟶ A.proManifold :=
  A.obj.hom

/-- A map `(f, f̂) : (X, X̂) → (Y, Ŷ)` *restricts the halation*: `f` is the inclusion of a
submanifold and `f̂` is an isomorphism `X̂ ≅ Ŷ|_X` onto the restriction of `Ŷ` to `X`. This is
tested at every representative `β : Ŷ ≅ (Y ⊆ W)^`. At each, `e ∘ f : X → W` is a smooth embedding,
and there is `α : X̂ ≅ (X ⊆ W)^ = Ŷ|_X` under `X` with `f̂ ≫ β = α ≫ ρ`, where `ρ` denotes
`restrictNbhdMap`, from `(X ⊆ W)^` to `(Y ⊆ W)^`.

See more: Schommer-Pries, thesis (2D extended TQFT), p. 193, prose (following Corollary 3.32).
Catalogue: qt-def-category-man-d-of-d-manifolds-with-halation. -/
def IsRestriction : MorphismProperty ManifoldWithHalation := fun A B φ =>
  ∀ (W : SmoothManifoldCat) (e : B.obj.left.InteriorEmbedding W)
    (β : Under.mk B.obj.hom ≅ Under.mk e.toNbhd),
    ∃ (h : IsSmoothEmbedding A.obj.left.I W.I ∞ (e.toFun ∘
        ⇑(show C^∞⟮A.obj.left.I, A.obj.left.M; B.obj.left.I, B.obj.left.M⟯ from φ.hom.left)))
      (α : Under.mk A.obj.hom ≅ Under.mk (e.restrict φ.hom.left h).toNbhd),
      φ.hom.right ≫ β.hom.right = α.hom.right ≫ e.restrictNbhdMap φ.hom.left h

/-- Restriction maps contain the identities and are closed under composition. -/
instance : IsRestriction.IsMultiplicative where
  id_mem A := by
    dsimp only [IsRestriction]
    intro W e β
    refine ⟨e.isSmoothEmbedding, β, ?_⟩
    have hρ : e.restrictNbhdMap (𝟙 A.obj.left) e.isSmoothEmbedding = 𝟙 e.nbhd := by
      apply InducedCategory.hom_ext
      apply Quiver.Hom.unop_inj
      apply colimit.hom_ext
      intro U
      erw [colimit.ι_desc]
      exact (Category.comp_id _).symm
    erw [hρ, Category.comp_id]
    exact Category.id_comp _
  comp_mem {A B C} f g hf hg := by
    dsimp only [IsRestriction] at hf hg ⊢
    intro W e γ
    obtain ⟨hg₁, αg, hg₂⟩ := hg W e γ
    obtain ⟨hf₁, αf, hf₂⟩ := hf W (e.restrict g.hom.left hg₁) αg
    refine ⟨hf₁, αf, ?_⟩
    have hρ : (e.restrict g.hom.left hg₁).restrictNbhdMap f.hom.left hf₁ ≫
        e.restrictNbhdMap g.hom.left hg₁ = e.restrictNbhdMap (f ≫ g).hom.left hf₁ := by
      apply InducedCategory.hom_ext
      apply Quiver.Hom.unop_inj
      apply colimit.hom_ext
      intro U
      erw [colimit.ι_desc_assoc, colimit.ι_desc, colimit.ι_desc]
      rfl
    rw [← hρ]
    exact (Category.assoc _ _ _).trans ((congrArg (f.hom.right ≫ ·) hg₂).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.restrictNbhdMap g.hom.left hg₁)
        hf₂).trans (Category.assoc _ _ _))))

end ManifoldWithHalation

/-- The category `Man_d` of `d`-dimensional manifolds with halation. An object consists of a manifold
with halation `(X, X̂)` with `X` of dimension `d`. A morphism consists of a map `(f, f̂)` with `f` a
submanifold inclusion and `f̂ : X̂ → Ŷ|_X` an isomorphism
(`ManifoldWithHalation.IsRestriction`).
The dimension is `finrank ℝ` of the model space, finite-dimensional by `SmoothManifoldCat`, so it
is the printed dimension.
The restriction `Ŷ|_X` is formed in a representative of `Ŷ`, and `IsRestriction` asks the
condition at every representative.

See more: Schommer-Pries, thesis (2D extended TQFT), p. 193, prose (following Corollary 3.32).
Catalogue: qt-def-category-man-d-of-d-manifolds-with-halation. -/
abbrev ManifoldWithHalationOfDim (d : ℕ) : Type 1 :=
  WideSubcategory (ManifoldWithHalation.IsRestriction.inverseImage
    (ObjectProperty.ι fun A : ManifoldWithHalation => finrank ℝ A.obj.left.E = d))

/-- The manifold with halation `(X, X̂)` of an object of `Man_d`. -/
def ManifoldWithHalationOfDim.toManifoldWithHalation {d : ℕ} (A : ManifoldWithHalationOfDim d) :
    ManifoldWithHalation :=
  A.obj.obj

end
