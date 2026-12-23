/-
Homotopy groups of the homotopy fibres of the maps in a diagram of coordinate-free spectra.
-/
import Canon.AlgebraicTopology.CellularHomology.Basic
import Canon.AlgebraicTopology.Spectrum.Basic
import Canon.Lemmas.ComplementaryLemmas.FilteredSpectrum.SpectralObject
import Canon.Topology.Homotopy.Puppe

/-!
# Homotopy groups of the fibres of a diagram of spectra

The maps `T(i) ⟶ T(j)` of a diagram `T` of spectra have homotopy fibres, computed in the based
spaces `T(i)(V)`.

## Main definitions

* `ComplementaryLemmas.homotopyFibre`: the homotopy fibre of a based map, as a functor.
* `ComplementaryLemmas.fibreBoundary`: the boundary of a pair of based maps `X ⟶ Y ⟶ Z` on cubes.
* `ComplementaryLemmas.fibreHomotopy T V d`: the groups `π_{d+2}` of the homotopy fibres of the maps
  `T(i)(V) ⟶ T(j)(V)`.
-/

universe u v w w'

open CategoryTheory ComposableArrows Module Topology.Homotopy unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- A based map preserves base points. -/
theorem basedMap_pt {X Y : PointedTopCat.{v}} (f : X ⟶ Y) : f.right.hom X.pt = Y.pt :=
  ConcreteCategory.congr_hom (Under.w f) PUnit.unit

/-- The homotopy fibre `F(f)` of a based map, as a functor of `f`: a square `b ∘ f = f' ∘ a` sends
`(x, γ)` to `(a x, b ∘ γ)`. -/
def homotopyFibre : Arrow PointedTopCat.{v} ⥤ PointedTopCat.{v} where
  obj a := PointedTopCat.homotopyFiber a.hom
  map {a b} φ := Under.homMk (TopCat.ofHom
    ⟨fun p => ⟨(φ.left.right.hom p.1.1, φ.right.right.hom.comp p.1.2),
      (congrArg φ.right.right.hom p.2.1).trans (basedMap_pt φ.right),
      (congrArg φ.right.right.hom p.2.2).trans
        (ConcreteCategory.congr_hom (congrArg CommaMorphism.right φ.w) p.1.1).symm⟩,
      ((φ.left.right.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (φ.right.right.hom.continuous_postcomp.comp
          (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩) (by
      ext ⟨⟩
      exact Subtype.ext (Prod.ext (basedMap_pt φ.left)
        (ContinuousMap.ext fun _ => basedMap_pt φ.right)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The homotopy group `π_{d+2}` as a functor from based spaces to abelian groups. -/
def homotopyModule (d : ℕ) : PointedTopCat.{v} ⥤ ModuleCat.{v} ℤ where
  obj X := ModuleCat.of ℤ (Additive (HomotopyGroup.Pi (d + 2) X.right X.pt))
  map f := ModuleCat.ofHom
    (MonoidHom.toAdditive (HomotopyGroup.mapHom f.right.hom (basedMap_pt f) (d + 1))).toIntLinearMap
  map_id X := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Quotient.inductionOn (motive := fun y : HomotopyGroup.Pi (d + 2) X.right X.pt =>
      HomotopyGroup.mapHom (𝟙 X : X ⟶ X).right.hom (basedMap_pt (𝟙 X)) (d + 1) y = y) x
        fun _ => rfl)
  map_comp {X _ _} f g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Quotient.inductionOn (motive := fun y : HomotopyGroup.Pi (d + 2) X.right X.pt =>
      HomotopyGroup.mapHom (f ≫ g).right.hom (basedMap_pt (f ≫ g)) (d + 1) y =
        HomotopyGroup.mapHom g.right.hom (basedMap_pt g) (d + 1)
          (HomotopyGroup.mapHom f.right.hom (basedMap_pt f) (d + 1) y)) x fun _ => rfl)

/-- The boundary of the pair of based maps `f : X ⟶ Y` and `g : Y ⟶ Z` on cubes: a cube `γ` in the
homotopy fibre of `g`, with first component the cube `y` in `Y`, goes to the cube
`t ↦ (∗, s ↦ y(s, t))` in the homotopy fibre of `f`. -/
def fibreBoundary {X Y Z : PointedTopCat.{v}} (f : X ⟶ Y) (g : Y ⟶ Z) {d : ℕ}
    (γ : Ω^ (Fin (d + 1)) (PointedTopCat.homotopyFiber g).right
      (PointedTopCat.homotopyFiber g).pt) :
    Ω^ (Fin d) (PointedTopCat.homotopyFiber f).right (PointedTopCat.homotopyFiber f).pt :=
  have hγ (t : Fin d → I) (s : I) (h : Fin.cons s t ∈ Cube.boundary (Fin (d + 1))) :
      (γ (Fin.cons s t)).1.1 = Y.pt := congrArg (fun p => p.1.1) (γ.2 _ h)
  let y : C((Fin d → I) × I, Y.right) := ⟨fun p => (γ (Fin.cons p.2 p.1)).1.1,
    continuous_fst.comp (continuous_subtype_val.comp (γ.1.continuous.comp
      (continuous_pi (Fin.cases continuous_snd
        fun i => (continuous_apply i).comp continuous_fst))))⟩
  ⟨⟨fun t => ⟨(X.pt, y.curry t), hγ t 0 ⟨0, .inl rfl⟩,
      (hγ t 1 ⟨0, .inr rfl⟩).trans (basedMap_pt f).symm⟩,
    (continuous_const.prodMk y.curry.continuous).subtype_mk _⟩,
    fun t ⟨i, hi⟩ => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => hγ t s ⟨i.succ, hi⟩))⟩

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {A : CoordinateFree.IndexingSet U}

/-- The based space `X(V)` of a spectrum `X`, as a functor of `X`. -/
def levelSpace (V : A) : CoordinateFree.Spectrum.{u, v} A ⥤ PointedTopCat.{v} where
  obj X := PointedTopCat.of (X.obj.space V) (X.obj.base V)
  map f := Under.homMk (TopCat.ofHom (f.hom.map V)) (by ext ⟨⟩; exact f.hom.map_base V)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {ι : Type w} [Category.{w'} ι] (T : ι ⥤ CoordinateFree.Spectrum.{u, v} A)

/-- The homotopy fibre `F(T(i)(V) ⟶ T(j)(V))` at the level `V` of an arrow `i ⟶ j`. -/
abbrev levelFibre (V : A) {i j : ι} (f : i ⟶ j) : PointedTopCat.{v} :=
  PointedTopCat.homotopyFiber ((levelSpace V).map (T.map f))

/-- The groups `π_{d+2} F(T(i)(V) ⟶ T(j)(V))` as a functor of the arrow `i ⟶ j`. -/
def fibreHomotopy (V : A) (d : ℕ) : ComposableArrows ι 1 ⥤ ModuleCat.{v} ℤ :=
  Tower.toArrow ι ⋙ (T ⋙ levelSpace V).mapArrow ⋙ homotopyFibre ⋙ homotopyModule d

variable {T} in
/-- The class in `π_{d+2} F(T(i)(V) ⟶ T(j)(V))` of a cube. -/
def fibreClass {V : A} {i j : ι} {f : i ⟶ j} {d : ℕ}
    (γ : Ω^ (Fin (d + 2)) (levelFibre T V f).right (levelFibre T V f).pt) :
    (fibreHomotopy T V d).obj (mk₁ f) :=
  Additive.ofMul (Quotient.mk _ γ : HomotopyGroup.Pi (d + 2) _ _)

end ComplementaryLemmas
