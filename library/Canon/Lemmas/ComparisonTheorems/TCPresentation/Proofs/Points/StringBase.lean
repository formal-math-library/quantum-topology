import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.BaseChange
import Canon.Lemmas.InfinityCat.NerveEdges

/-!
# Restrictions of the diagrams of strings of level diagrams

The diagram in `Rex_k` of a restriction of a chain of icons of normal strings is a restriction of
the diagram of this chain.

## Main results

* `ComparisonTheorems.TCPresentation.Points.stringDiagram_pullback`: restriction of level diagrams and of
  strings.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Canon

namespace ComparisonTheorems.TCPresentation.Points

open Published2.DuskinNerve

variable {k : Type w} [Field k] {m a m' a' : ℕ} {R R' : Type} [Preorder R] [Preorder R']
  {V : R → LevelData k m (Fin (a + 1))} {c : SimplexCategory}

/-- Composites with functors to categories of 1-cells between equal objects. -/
theorem comp_functor_heq {J C : Type*} [Category J] [Category C] (G : J ⥤ C)
    {x y x' y' : RexOp.{w} k} (hx : x = x') (hy : y = y') {A : C ⥤ (x ⟶ y)}
    {A' : C ⥤ (x' ⟶ y')} (h : A ≍ A') : G ⋙ A ≍ G ⋙ A' := by
  subst hx hy
  cases eq_of_heq h
  rfl

variable (X : Fin (c.len + 1) ⥤ LevelString V) (φ₀ : ColourMap m' m)
  (f₀ : Fin (a' + 1) →o Fin (a + 1)) (g : R' →o R) {p q s : Place.{u} m' a'}

/-- The families of categories of a restriction. -/
theorem chainFamily_base (L : LevelData k m (Fin (a + 1))) (p : Place.{u} m' a') :
    chainFamily c (L.pullback φ₀ f₀) p = chainFamily c L ((Place.base φ₀ f₀).obj p) :=
  rfl

/-- The 1-cells of a restriction. -/
theorem chainArrow_base {β γ : R'} (h : β ≤ γ) {u : p ⟶ q}
    {u' : (Place.base φ₀ f₀).obj p ⟶ (Place.base φ₀ f₀).obj q}
    (hu : u' = (Place.base φ₀ f₀).map u) :
    chainArrow (X ⋙ LevelString.pullbackFunctor φ₀ f₀ g) h u ≍ chainArrow X (g.monotone h) u' := by
  subst hu
  exact comp_functor_heq (X ⋙ edges (g.monotone h)) (chainFamily_base (c := c) φ₀ f₀ _ p)
    (chainFamily_base (c := c) φ₀ f₀ _ q) (Place.arrows_base φ₀ f₀ u)

/-- The 2-cells of a restriction. -/
theorem chainComp_base {β γ δ : R'} (h : β ≤ γ) (h' : γ ≤ δ) {u : p ⟶ q} {v : q ⟶ s} {uv : p ⟶ s}
    (e : u ≫ v = uv) {u' : (Place.base φ₀ f₀).obj p ⟶ (Place.base φ₀ f₀).obj q}
    {v' : (Place.base φ₀ f₀).obj q ⟶ (Place.base φ₀ f₀).obj s}
    {uv' : (Place.base φ₀ f₀).obj p ⟶ (Place.base φ₀ f₀).obj s} (hu : u' = (Place.base φ₀ f₀).map u)
    (hv : v' = (Place.base φ₀ f₀).map v) (huv : uv' = (Place.base φ₀ f₀).map uv)
    (e' : u' ≫ v' = uv') :
    chainComp (X ⋙ LevelString.pullbackFunctor φ₀ f₀ g) h h' e ≍
      chainComp X (g.monotone h) (g.monotone h') e' := by
  refine Chains.comp_heq_of_app (chainFamily_base φ₀ f₀ (V (g β)) p)
    (chainFamily_base φ₀ f₀ (V (g γ)) q) (chainFamily_base φ₀ f₀ (V (g δ)) s)
    (chainArrow_base X φ₀ f₀ g h hu) (chainArrow_base X φ₀ f₀ g h' hv)
    (chainArrow_base X φ₀ f₀ g (h.trans h') huv) fun i => ?_
  subst hu hv huv
  exact Place.arrowComp_base φ₀ f₀ ((X.obj i).compIso (g.monotone h) (g.monotone h')) e e'

/-- The diagram of a restriction is a restriction of the diagram. -/
theorem stringDiagram_pullback (hX : ∀ i, IsNormal (X.obj i))
    (hX' : ∀ i, IsNormal ((X ⋙ LevelString.pullbackFunctor φ₀ f₀ g).obj i)) :
    stringDiagram (X ⋙ LevelString.pullbackFunctor φ₀ f₀ g) hX' =
      (stringDiagram X hX).comap
        (nerveMap (g.monotone.functor.prod (Place.base.{u} φ₀ f₀))) := by
  let F := g.monotone.functor.prod (Place.base.{u} φ₀ f₀)
  have h {x y : ComposableArrows (R' × Place.{u} m' a') 0} (e : (nerve _).Edge x y) :
      (nerve.homEquiv (e.map (nerveMap F))).2 =
        (Place.base φ₀ f₀).map (nerve.homEquiv e).2 :=
    congrArg Prod.snd (InfinityCat.homEquiv_map_nerveMap F e)
  refine Diagram.ext_heq (fun x => chainFamily_base φ₀ f₀ (V (g (nerveEquiv x).1)) (nerveEquiv x).2)
    (fun e => ?_) fun t => ?_
  · exact chainArrow_base X φ₀ f₀ g _ (h e)
  · exact chainComp_base X φ₀ f₀ g _ _ _ (h _) (h _) (h _) _

end ComparisonTheorems.TCPresentation.Points
