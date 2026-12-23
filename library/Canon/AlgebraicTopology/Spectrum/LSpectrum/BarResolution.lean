import Canon.AlgebraicTopology.LoopSpace.MonadicBar
import Canon.AlgebraicTopology.Spectrum.LSpectrum.Realization
import Canon.AlgebraicTopology.Spectrum.LSpectrum.RingMonad
import Mathlib.CategoryTheory.Localization.Construction

universe v u w

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory

namespace Monad.TwoSidedBar

variable {C : Type u} [Category.{v} C] {T : Monad C} {X : T.Algebra}
  (B : T.TwoSidedBar X T.toRightModule)

/-- The augmentation `ε = ξ : B₀(S, S, R) = S R ⟶ R` of the bar resolution of an algebra.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.1.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §11, two-sided
monadic bar construction (after Theorem 11.4); Shulman, Homotopy limits and colimits and enriched
homotopy theory, arXiv:math/0610194, Definition 23.3.
See more: May, The geometry of iterated loop spaces, Construction 9.6.
Catalogue: ht-def-two-sided-monadic-bar-construction. -/
def augmentation : B.toSimplicialObject _⦋0⦌ ⟶ X.A := (B.iso 0).hom ≫ X.a

/-- The extra degeneracy `s₋₁ = η_{B_q} : S Sᵠ R ⟶ S S Sᵠ R` of `B_*(S, S, R)` over `R`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.1.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §11, two-sided
monadic bar construction (after Theorem 11.4); Shulman, Homotopy limits and colimits and enriched
homotopy theory, arXiv:math/0610194, Definition 23.3.
See more: May, The geometry of iterated loop spaces, Construction 9.6.
Catalogue: ht-def-two-sided-monadic-bar-construction. -/
def extraDegeneracy (q : ℕ) : B.toSimplicialObject _⦋q⦌ ⟶ B.toSimplicialObject _⦋q + 1⦌ :=
  (B.iso q).hom ≫ T.η.app _ ≫ (B.iso (q + 1)).inv

end Monad.TwoSidedBar

namespace Comonad

variable {D : Type u} [Category.{v} D] (G : Comonad D) {X X' : D}

/-- The iterate `Gᵏ f : Gᵏ X ⟶ Gᵏ X'` of a morphism `f : X ⟶ X'` (`G⁰ f = f`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, (8.5) and
following.
See more: Dugger, A primer on homotopy colimits, Example 3.15.
Catalogue: ht-def-the-functor-u-monadic-bar-resolution-of-a-ring-spectrum. -/
def barObjMap (f : X ⟶ X') (k : ℕ) : G.barObj X k ⟶ G.barObj X' k :=
  match k with
  | 0 => f
  | k + 1 => G.map (barObjMap f k)

variable {G}

open Simplicial in
/-- The map of comonadic bar resolutions `B_*(X) ⟶ B'_*(X')` over `f : X ⟶ X'`, with `q`-th
component `G^{q+1} f` read through the level identifications; it commutes with faces and
degeneracies (naturality of `ε` and `δ`), which generate `Δ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, (8.5) and following; Riehl,
Verity, Homotopy coherent adjunctions and the formal theory of monads, arXiv:1310.8279, 2.1.9.
See more: Dugger, A primer on homotopy colimits, Example 3.15.
Catalogue: ht-def-the-functor-u-monadic-bar-resolution-of-a-ring-spectrum. -/
def BarResolution.map (B : G.BarResolution X) (B' : G.BarResolution X') (f : X ⟶ X') :
    B.toAugmented.left ⟶ B'.toAugmented.left where
  app n := (B.iso n.unop.len).hom ≫ G.barObjMap f _ ≫ (B'.iso n.unop.len).inv
  naturality _ _ θ := by
    have hface (k : ℕ) : ∀ i : Fin (k + 1),
        G.barFace X k i ≫ G.barObjMap f k = G.barObjMap f (k + 1) ≫ G.barFace X' k i := by
      induction k with
      | zero =>
        rintro ⟨_ | i, h⟩
        · exact (G.ε.naturality f).symm
        · omega
      | succ k ih =>
        rintro ⟨_ | i, h⟩
        · exact (G.ε.naturality (G.barObjMap f (k + 1))).symm
        · exact (G.map_comp _ _).symm.trans
            ((congrArg G.map (ih ⟨i, by omega⟩)).trans (G.map_comp _ _))
    have hdeg (k : ℕ) : ∀ j : Fin (k + 1),
        G.barDegeneracy X k j ≫ G.barObjMap f (k + 2) =
          G.barObjMap f (k + 1) ≫ G.barDegeneracy X' k j := by
      induction k with
      | zero =>
        rintro ⟨_ | j, h⟩
        · exact (G.δ.naturality f).symm
        · omega
      | succ k ih =>
        rintro ⟨_ | j, h⟩
        · exact (G.δ.naturality (G.barObjMap f (k + 1))).symm
        · exact (G.map_comp _ _).symm.trans
            ((congrArg G.map (ih ⟨j, by omega⟩)).trans (G.map_comp _ _))
    refine (SimplexCategory.morphismProperty_eq_top
      (MorphismProperty.naturalityProperty (F₁ := B.toAugmented.left)
        (F₂ := B'.toAugmented.left)
        fun n ↦ (B.iso n.unop.len).hom ≫ G.barObjMap f _ ≫ (B'.iso n.unop.len).inv).unop
      (fun {k} i ↦ ?_) (fun {k} j ↦ ?_)).symm.le θ.unop trivial
    · change B.toAugmented.left.δ i ≫ _ = _ ≫ B'.toAugmented.left.δ i
      rw [B.δ_eq, B'.δ_eq]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% (hface (k + 1) i)]
    · change B.toAugmented.left.σ j ≫ _ = _ ≫ B'.toAugmented.left.σ j
      rw [B.σ_eq, B'.σ_eq]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% (hdeg k j)]

end Comonad

/-- The structure on a realization `|E_•|` arises pointwise: for the copies `ι q t` of `E_q` at the
points `t ∈ Δ_q`, a map `|E_•| ⟶ F` underlies a map of `𝒟` iff every restriction does.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VII.3.
See more: Rezk, Notes on the Hopkins–Miller theorem, 13.1; Blumberg, Cohen, Schlichtkrull, Topological
Hochschild homology of Thom spectra and the free loop space, arXiv:0811.0553, Lemma 3.1.
Catalogue: ht-def-induced-structure-on-a-geometric-realization-arising-pointwi. -/
def SimplicialObject.ArisesPointwise {D : Type u} [Category.{v} D] {D' : Type w}
    [Category.{v} D'] (Φ : D ⥤ D') (E : SimplicialObject D) (Ereal : D)
    (ι : ∀ q : ℕ, SimplexCategory.toTop₀.obj ⦋q⦌ → (Φ.obj (E _⦋q⦌) ⟶ Φ.obj Ereal)) : Prop :=
  ∀ (F : D) (f : Φ.obj Ereal ⟶ Φ.obj F),
    (∃ g : Ereal ⟶ F, Φ.map g = f) ↔ ∀ q t, ∃ g : E _⦋q⦌ ⟶ F, Φ.map g = ι q t ≫ f

namespace Monad

variable {C : Type u} [Category.{v} C]

/-- A lift of a realization functor `real` of simplicial objects of `C` to simplicial
`T`-algebras, relative to a given comparison `κ : T |E| ⟶ |T E|` (natural in the simplicial
`T`-algebra `E`, compatible with the unit and the multiplication of `T`): the realization of `E`
has underlying object `real (E ⋙ U)`, naturally in `E`, and structure map
`T |E| ⟶ |T E| ⟶ |E|`, the comparison `κ` followed by the realization of the levelwise structure
maps `ξ_q : T E_q ⟶ E_q`. In EKMM `κ` is the canonical `T |E| ≅ |T E|` of X.1.5.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, (8.5) and
following.
Catalogue: ht-def-the-functor-u-monadic-bar-resolution-of-a-ring-spectrum. -/
structure AlgebraRealization (T : Monad C) (real : SimplicialObject C ⥤ C)
    (κ : ((SimplicialObject.whiskering _ _).obj T.forget ⋙ real) ⋙ T.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (T.forget ⋙ T.toFunctor) ⋙ real) where
  /-- Unit law of `κ`: `η_{|E|}` followed by `κ` is the realization of the levelwise units. -/
  η_κ (E : SimplicialObject T.Algebra) :
    T.η.app (real.obj (E ⋙ T.forget)) ≫ κ.app E =
      real.map (((SimplicialObject.whiskering _ _).map
        ((Functor.rightUnitor T.forget).inv ≫ Functor.whiskerLeft T.forget T.η)).app E)
  /-- Multiplication law of `κ`: `μ_{|E|}` followed by `κ` is `T κ`, then `κ` at the levelwise
  free algebras `T E_q`, then the realization of the levelwise multiplications. -/
  μ_κ (E : SimplicialObject T.Algebra) :
    T.μ.app (real.obj (E ⋙ T.forget)) ≫ κ.app E =
      T.map (κ.app E) ≫ κ.app (E ⋙ T.forget ⋙ T.free) ≫
        real.map (((SimplicialObject.whiskering _ _).map
          (Functor.whiskerLeft T.forget T.μ)).app E)
  /-- Realization of simplicial `T`-algebras. -/
  functor : SimplicialObject T.Algebra ⥤ T.Algebra
  /-- Its underlying object is the realization of the underlying simplicial object, naturally. -/
  iso : functor ⋙ T.forget ≅ (SimplicialObject.whiskering _ _).obj T.forget ⋙ real
  /-- The structure map of `|E|` is `T |E| ⟶ |T E| ⟶ |E|`, the comparison `κ` followed by the
  realization of the levelwise structure maps `ξ_q = U ε_{E_q}`, read through `iso`. -/
  a_eq (E : SimplicialObject T.Algebra) : (functor.obj E).a =
    T.map (iso.hom.app E) ≫ κ.app E ≫
      real.map (((SimplicialObject.whiskering _ _).map
        (Functor.whiskerRight T.adj.counit T.forget)).app E) ≫ iso.inv.app E

/-- `UR = B(T, T, R)`: the realization of the simplicial `T`-algebra `B_*(T, T, R)`
(`T = M` for `A∞`, `T = C` for `E∞` ring spectra).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, (8.5) and
following.
Catalogue: ht-def-the-functor-u-monadic-bar-resolution-of-a-ring-spectrum. -/
def AlgebraRealization.barResolution {T : Monad C} {real : SimplicialObject C ⥤ C}
    {κ : ((SimplicialObject.whiskering _ _).obj T.forget ⋙ real) ⋙ T.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (T.forget ⋙ T.toFunctor) ⋙ real}
    (L : T.AlgebraRealization real κ) {R : T.Algebra} (B : T.adj.BarResolution R) : T.Algebra :=
  L.functor.obj B.toAugmented.left

/-- `U` on morphisms: `Uf : UR ⟶ UR'` for `f : R ⟶ R'`, the realization of the map of bar
resolutions `B_*(T, T, f)` (relative to the lift `L`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8, (8.5) and
following.
Catalogue: ht-def-the-functor-u-monadic-bar-resolution-of-a-ring-spectrum. -/
def AlgebraRealization.barResolutionMap {T : Monad C} {real : SimplicialObject C ⥤ C}
    {κ : ((SimplicialObject.whiskering _ _).obj T.forget ⋙ real) ⋙ T.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (T.forget ⋙ T.toFunctor) ⋙ real}
    (L : T.AlgebraRealization real κ) {R R' : T.Algebra} (f : R ⟶ R')
    (B : T.adj.BarResolution R) (B' : T.adj.BarResolution R') :
    L.barResolution B ⟶ L.barResolution B' :=
  L.functor.map (B.map B' f)

/-- `(UR; UM) = B(S[1], S[1], (R; M))` for the pair monad `S[1]`; `UM` is its second coordinate.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.7.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8.
Catalogue: ht-def-the-functor-u-on-modules-monadic-bar-resolution-of-a-module. -/
def PairMonad.barResolution {D : Type u} [Category.{v} D] {S : Monad C} (P : S.PairMonad D)
    {real : SimplicialObject (C × D) ⥤ C × D}
    {κ : ((SimplicialObject.whiskering _ _).obj P.toMonad.forget ⋙ real) ⋙ P.toMonad.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (P.toMonad.forget ⋙ P.toMonad.toFunctor) ⋙ real}
    (L : P.toMonad.AlgebraRealization real κ)
    {RM : P.toMonad.Algebra} (B : P.toMonad.adj.BarResolution RM) : P.toMonad.Algebra :=
  L.barResolution B

/-- `U` on morphisms of pairs: `(Uf; Ug) : (UR; UM) ⟶ (UR'; UM')` for a map of `S[1]`-algebras
`(f; g) : (R; M) ⟶ (R'; M')`, the ring-case map at the monad `S[1]`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition XII.1.7.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8.
Catalogue: ht-def-the-functor-u-on-modules-monadic-bar-resolution-of-a-module. -/
def PairMonad.barResolutionMap {D : Type u} [Category.{v} D] {S : Monad C} (P : S.PairMonad D)
    {real : SimplicialObject (C × D) ⥤ C × D}
    {κ : ((SimplicialObject.whiskering _ _).obj P.toMonad.forget ⋙ real) ⋙ P.toMonad.toFunctor ⟶
      (SimplicialObject.whiskering _ _).obj (P.toMonad.forget ⋙ P.toMonad.toFunctor) ⋙ real}
    (L : P.toMonad.AlgebraRealization real κ) {RM RM' : P.toMonad.Algebra} (f : RM ⟶ RM')
    (B : P.toMonad.adj.BarResolution RM) (B' : P.toMonad.adj.BarResolution RM') :
    P.barResolution L B ⟶ P.barResolution L B' :=
  L.barResolutionMap f B B'

end Monad

end CategoryTheory

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (𝕃 : LinearIsometriesMonad.{u, v} U)

/-- Weak equivalences of `𝕃`-spectra: maps whose underlying map of spectra is one.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §I.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §3, after
Theorem 3.2; May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813.
Catalogue: ht-con-stable-homotopy-category. -/
def LSpectrum.weakEquivalences : MorphismProperty (LSpectrum 𝕃) :=
  fun _ _ f => Spectrum.IsWeakEquivalence f.f

/-- The stable homotopy category `hS[𝕃]`: `𝕃`-spectra with the weak equivalences inverted.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §I.4.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §3, after
Theorem 3.2; May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813.
Catalogue: ht-con-stable-homotopy-category. -/
abbrev LSpectrum.StableHomotopyCategory : Type _ := (LSpectrum.weakEquivalences 𝕃).Localization

end CoordinateFree
