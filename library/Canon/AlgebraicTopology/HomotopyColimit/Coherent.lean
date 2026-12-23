import Canon.CategoryTheory.Localization.Saturated
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Elements

universe v₁ u₁ v u

open CategoryTheory Opposite Simplicial

namespace TopCat

variable {I : Type u₁} [Category.{v₁} I]

/-- A *homotopy coherent map* `X → Y` of diagrams of spaces `X, Y : I ⥤ Top`. For each chain
`d = (i₀ → ⋯ → iₙ)` of `n` composable arrows it gives a map `X(i₀) × Δⁿ → Y(iₙ)`. The maps
`Xᵢ → Yᵢ` need not be natural. For each `θ : [m] → [n]`, the map of `d` on `X(i₀) × θ(Δᵐ)` is the
map of the subchain `θ^*d` composed with the arrows `i₀ → i_{θ 0}` and `i_{θ m} → iₙ`.
See more: Dugger, A primer on homotopy colimits, §9.5, unnumbered.
Catalogue: ht-def-homotopy-coherent-diagram-map. -/
structure HomotopyCoherentMap (X Y : I ⥤ TopCat.{u}) where
  /-- The map `X(i₀) × Δⁿ → Y(iₙ)` attached to a chain `d = (i₀ → ⋯ → iₙ)`. -/
  app (n : ℕ) (d : ComposableArrows I n) :
    C(X.obj (d.obj 0) × stdSimplex ℝ (Fin (n + 1)), Y.obj (d.obj (Fin.last n)))
  /-- Compatibility with the simplicial operator `θ : [m] → [n]`. -/
  app_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (d : ComposableArrows I n) (x : X.obj (d.obj 0))
      (t : stdSimplex ℝ (Fin (m + 1))) :
    app n d (x, stdSimplex.map θ.toOrderHom t) =
      Y.map (d.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last m)))))
        (app m (θ.toOrderHom.monotone.functor ⋙ d)
          (X.map (d.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) x, t))

namespace HomotopyCoherentMap

variable {X X' Y Y' : I ⥤ TopCat.{u}}

/-- The map `hc(X, Y) → hc(X', Y)` induced by an honest map of diagrams `τ : X' ⟶ X`.
See more: Dugger, A primer on homotopy colimits, §9.5, unnumbered.
Catalogue: ht-def-homotopy-coherent-diagram-map. -/
def precomp (h : HomotopyCoherentMap X Y) (τ : X' ⟶ X) : HomotopyCoherentMap X' Y where
  app n d := (h.app n d).comp ((τ.app (d.obj 0)).hom.prodMap (ContinuousMap.id _))
  app_map θ d x t := by
    change h.app _ d (τ.app _ x, stdSimplex.map θ.toOrderHom t) =
      Y.map (d.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _)))))
        (h.app _ (θ.toOrderHom.monotone.functor ⋙ d)
          (τ.app _ (X'.map (d.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) x), t))
    rw [h.app_map θ d]
    exact congrArg (fun z ↦ Y.map (d.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _)))))
      (h.app _ (θ.toOrderHom.monotone.functor ⋙ d) (z, t))) (NatTrans.naturality_apply τ _ x).symm

/-- The map `hc(X, Y) → hc(X, Y')` induced by an honest map of diagrams `ρ : Y ⟶ Y'`.
See more: Dugger, A primer on homotopy colimits, §9.5, unnumbered.
Catalogue: ht-def-homotopy-coherent-diagram-map. -/
def postcomp (h : HomotopyCoherentMap X Y) (ρ : Y ⟶ Y') : HomotopyCoherentMap X Y' where
  app n d := (ρ.app (d.obj (Fin.last n))).hom.comp (h.app n d)
  app_map θ d x t := by
    change ρ.app _ (h.app _ d (x, stdSimplex.map θ.toOrderHom t)) =
      Y'.map (d.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _)))))
        (ρ.app _ (h.app _ (θ.toOrderHom.monotone.functor ⋙ d)
          (X.map (d.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) x, t)))
    rw [h.app_map θ d]
    exact NatTrans.naturality_apply ρ _ _

end HomotopyCoherentMap

end TopCat

namespace HomotopicalAlgebra

variable {I : Type u₁} [Category.{v₁} I] {M : Type u} [Category.{v} M]
  [CategoryWithWeakEquivalences M]

/-- A *rigidification* (*realization*) of a diagram `X : I ⥤ Ho(M)` is an honest diagram
`X̃ : I ⥤ M` together with an isomorphism in `Ho(M)^I` between `X` and the image of `X̃` under
the comparison functor `Ho(M^I) ⥤ Ho(M)^I`. Dugger takes `M = Top*`.
See more: Dugger, A primer on homotopy colimits, Example 15.2, unnumbered definition, p. 66.
Catalogue: ht-def-rigidification. -/
structure Rigidification (X : I ⥤ (weakEquivalences M).Localization) where
  /-- The honest diagram `X̃ : I ⥤ M`. -/
  diagram : I ⥤ M
  /-- The identification of the image of `X̃` in `Ho(M)^I` with `X`. -/
  iso : (DiagramHomotopyCategory.comparison I M).obj
    ((DiagramHomotopyCategory.Q I M).obj diagram) ≅ X

end HomotopicalAlgebra

namespace ContinuousMap

variable {X : Type u} [TopologicalSpace X] (f : C(X, X))
  (H : Homotopy (ContinuousMap.id X) (f.comp f))

/-- For `H : id ≃ f²`, the path `t ↦ H_t ∘ f` in `Map(X, X)` from `f` to `f³`, the curried
homotopy `H(f × id)`.
See more: Dugger, A primer on homotopy colimits, p. 66-67, prose.
Catalogue: ht-con-cooke-s-invariant-s-f-of-a-self-map-with-f-2-id. -/
def cookePrecompPath : Path f ((f.comp f).comp f) where
  toContinuousMap := (H.compContinuousMap f).curry
  source' := by ext x; simp only [comp_assoc, toFun_eq_coe, Homotopy.curry_zero, id_comp]
  target' := by ext x; simp only [comp_assoc, toFun_eq_coe, Homotopy.curry_one, comp_apply]

/-- For `H : id ≃ f²`, the path `t ↦ f ∘ H_t` in `Map(X, X)` from `f` to `f³`, the curried
homotopy `fH`.
See more: Dugger, A primer on homotopy colimits, p. 66-67, prose.
Catalogue: ht-con-cooke-s-invariant-s-f-of-a-self-map-with-f-2-id. -/
def cookePostcompPath : Path f ((f.comp f).comp f) where
  toContinuousMap := ((Homotopy.refl f).comp H).curry
  source' := by ext x; simp only [toFun_eq_coe, Homotopy.curry_zero, comp_id]
  target' := by ext x; simp only [toFun_eq_coe, Homotopy.curry_one, comp_apply, comp_assoc]

/-- Cooke's loop `J_(f,H) ∈ π₁(Map(X, X), f)`: the class of the path `H(f × id)` followed by the
reverse of the path `fH`. Both run from `f` to `f³`.
See more: Dugger, A primer on homotopy colimits, p. 66-67, prose.
Catalogue: ht-con-cooke-s-invariant-s-f-of-a-self-map-with-f-2-id. -/
noncomputable def cookeLoop : FundamentalGroup C(X, X) f :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((cookePrecompPath f H).trans (cookePostcompPath f H).symm))

/-- Cooke's invariant `S_f = {J_(f,H) : H a homotopy from id to f²} ⊆ π₁(Map(X, X), f)` of a
self-map `f` of a space. It is empty exactly when `f² ≄ id`.
See more: Dugger, A primer on homotopy colimits, p. 66-67, prose.
Catalogue: ht-con-cooke-s-invariant-s-f-of-a-self-map-with-f-2-id. -/
def cookeInvariant : Set (FundamentalGroup C(X, X) f) :=
  Set.range (cookeLoop f)

end ContinuousMap

namespace TopCat

variable {I : Type u₁} [Category.{v₁} I] {X : TopCat.{u}} {n : ℕ}

/-- The *fiber category* `F(D)_σ` of `D : I ⥤ Top` with `p : colim_I D → X` (given as a cocone
`p : D ⟶ const X`) over `σ : Δⁿ → X`. Objects are pairs `[i, α : Δⁿ → Dᵢ]` with `pᵢ ∘ α = σ`.
Morphisms `[i, α] → [j, β]` are arrows `u : i → j` with `D(u) ∘ α = β`.
See more: Dugger, A primer on homotopy colimits, §22, unnumbered (before Theorem 22.2).
Catalogue: ht-def-fiber-category-of-a-diagram-over-a-simplex-of-the-target-spa. -/
abbrev FiberCategory (D : I ⥤ TopCat.{u}) (p : D ⟶ (Functor.const I).obj X)
    (σ : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ X) :=
  ObjectProperty.FullSubcategory fun e :
      (D ⋙ coyoneda.obj (op (SimplexCategory.toTop.{u}.obj ⦋n⦌))).Elements ↦
    (e.2 : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ D.obj e.1) ≫ p.app e.1 = σ

/-- The *refined fiber category* `F̃(D)_σ`, for a simplicial lift `K : I ⥤ sSet` of `D` with
`φ : |K| ≅ D`. Objects are pairs `[i, α : Δ[n] → Kᵢ]` such that the composite
`Δⁿ ≅ |Δ[n]| → |Kᵢ| → Dᵢ → X` is `σ`. Morphisms are the arrows `u : i → j` with `K(u) ∘ α = β`.
See more: Dugger, A primer on homotopy colimits, §22, unnumbered (before Theorem 22.3).
Catalogue: ht-def-refined-fiber-category-using-a-simplicial-lift-of-the-diagra. -/
abbrev RefinedFiberCategory {D : I ⥤ TopCat.{u}} (p : D ⟶ (Functor.const I).obj X)
    (K : I ⥤ SSet.{u}) (φ : K ⋙ SSet.toTop ≅ D) (σ : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ X) :=
  ObjectProperty.FullSubcategory fun e : (K ⋙ coyoneda.obj (op Δ[n])).Elements ↦
    SSet.toTopSimplex.inv.app ⦋n⦌ ≫ SSet.toTop.map (e.2 : Δ[n] ⟶ K.obj e.1) ≫
      φ.hom.app e.1 ≫ p.app e.1 = σ

end TopCat

namespace SSet

variable {I : Type u₁} [Category.{v₁} I] {X : SSet.{u}} {n : ℕ}

/-- The *fiber category* `F(D)_σ` of `D : I ⥤ sSet` with `p : colim_I D → X` (given as a cocone
`p : D ⟶ const X`) over the simplex `σ ∈ Xₙ`. Objects are pairs `[i, α ∈ (Dᵢ)ₙ]` with
`pᵢ(α) = σ`. Morphisms `[i, α] → [j, β]` are arrows `u : i → j` with `D(u)(α) = β`.
See more: Dugger, A primer on homotopy colimits, §22.8, unnumbered.
Catalogue: ht-def-fiber-category-of-a-diagram-of-simplicial-sets-over-a-simple. -/
abbrev FiberCategory (D : I ⥤ SSet.{u}) (p : D ⟶ (Functor.const I).obj X) (σ : X _⦋n⦌) :=
  ObjectProperty.FullSubcategory fun e : (D ⋙ SSet.evaluation.obj (op ⦋n⦌)).Elements ↦
    (p.app e.1).app (op ⦋n⦌) (e.2 : (D.obj e.1) _⦋n⦌) = σ

end SSet
