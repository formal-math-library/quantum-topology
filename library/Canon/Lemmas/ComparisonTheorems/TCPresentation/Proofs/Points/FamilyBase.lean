import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.LowSimplices
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringBase
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringFamily

/-!
# Restrictions of the families of algebras of strings of level diagrams

The places of pointed finite sets and simplices, and the maps to the rows of `Rex_k` of chains of
icons of normal strings of level diagrams, are compatible with restriction.

## Main results

* `ComparisonTheorems.TCPresentation.Points.stringHom_pullback`: the maps to the rows.
* `ComparisonTheorems.TCPresentation.Points.placeMap_natural`: the chains of places.
-/

universe w u

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet Canon InfinityCat
open CartesianMonoidalCategory (fst snd lift)

namespace ComparisonTheorems.TCPresentation.Points

open Published2.DuskinNerve

variable {k : Type w} [Field k] {m a m' a' : ℕ} {b b' : SimplexCategory}
  {V : Fin (b.len + 1) → LevelData k m (Fin (a + 1))} {l l' : Fin 1 → SimplexCategory}

/-- The map to a row of a restriction of a chain of icons of normal strings. -/
theorem stringHom_pullback (X : Fin ((l 0).len + 1) ⥤ LevelString V)
    (hX : ∀ i, IsNormal (X.obj i)) (φ₀ : ColourMap m' m) (f₀ : Fin (a' + 1) →o Fin (a + 1))
    (g : b' ⟶ b) (f : l' ⟶ l)
    (hX' : ∀ i, IsNormal (((f 0).toOrderHom.monotone.functor ⋙ X ⋙
      LevelString.pullbackFunctor φ₀ f₀ g.toOrderHom).obj i)) :
    stringHom ((f 0).toOrderHom.monotone.functor ⋙ X ⋙
        LevelString.pullbackFunctor φ₀ f₀ g.toOrderHom) hX' =
      nerveMap (g.toOrderHom.monotone.functor.prod (Place.base.{w + 2} φ₀ f₀)) ≫ stringHom X hX ≫
        (rows (RexOp.{w} k)).map f.op := by
  refine (congrArg Diagram.toHom (stringDiagram_pullback ((f 0).toOrderHom.monotone.functor ⋙ X)
    φ₀ f₀ g.toOrderHom (fun i => hX _) hX')).trans ((toHom_comap _ _).trans (congrArg (_ ≫ ·) ?_))
  rfl

/-- Places with the same data. -/
theorem Place.hom_heq {m a : ℕ} {p p' q q' : Place.{u} m a} (hp : p = p') (hq : q = q') {u : p ⟶ q}
    {u' : p' ⟶ q'} (h₁ : u.colourMap ≍ u'.colourMap) (h₂ : u.index ≍ u'.index)
    (h₃ : u.cellMap ≍ u'.cellMap) : u ≍ u' := by
  subst hp hq
  exact heq_of_eq (Place.Hom.ext (eq_of_heq h₁) (eq_of_heq h₂) (eq_of_heq h₃))

/-- The places of the restriction along maps of pointed sets and of ordinals. -/
theorem base_place {A A' : FinPtd.{u}} {I I' : Fin 1 → SimplexCategory} (α : A ⟶ A')
    (θ : I' ⟶ I) (x : Under A' × (Over (DeltaN.of.{u} I'))ᵒᵖ) :
    (Place.base (pointedColour α) (θ 0).toOrderHom).obj (place x) =
      place (((Under.map α).prod (Over.map ((DeltaN.lift 1).map θ)).op).obj x) :=
  congrArg (fun φ => (⟨_, _, _, φ, _, _⟩ : Place.{u} A.card (I 0).len))
    (pointedColour_comp α x.1.hom).symm

/-- The functors to places are compatible with restriction. -/
theorem placeFunctor_comp_base {A A' : FinPtd.{u}} {I I' : Fin 1 → SimplexCategory} (α : A ⟶ A')
    (θ : I' ⟶ I) :
    placeFunctor A' I' ⋙ Place.base (pointedColour α) (θ 0).toOrderHom =
      (Under.map α).prod (Over.map ((DeltaN.lift 1).map θ)).op ⋙ placeFunctor A I :=
  CategoryTheory.Functor.hext (base_place α θ) fun x y _ =>
    Place.hom_heq (base_place α θ x) (base_place α θ y) HEq.rfl HEq.rfl HEq.rfl

/-- The chains of places of a restriction. -/
theorem placeMap_natural {A A' : FinPtd.{u}} {I I' : Fin 1 → SimplexCategory} (α : A ⟶ A')
    (θ : I' ⟶ I) (g : b' ⟶ b) :
    placeMap A' I' b' ≫ nerveMap (g.toOrderHom.monotone.functor.prod
        (Place.base (pointedColour α) (θ 0).toOrderHom)) =
      (stdSimplex.{u}.map g ⊗ₘ (nerveMap (Under.map α) ⊗ₘ (NDelta.overFunctor.{u} 1).map θ)) ≫
        placeMap A I b := by
  ext ⟨n⟩ x
  exact congrArg (fun F => Functor.prod' ((stdSimplex.objEquiv x.1).toOrderHom.monotone.functor ⋙
    g.toOrderHom.monotone.functor) (Functor.prod' x.2.1 x.2.2 ⋙ F)) (placeFunctor_comp_base α θ)

end ComparisonTheorems.TCPresentation.Points
