import Canon.AlgebraicGeometry.Group.FiniteFlat.Order
import Canon.AlgebraicGeometry.IndCoh.Basic
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.HopfAlgebra.Basic

universe w' u' w v u v₂ u₂

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open scoped TensorProduct

namespace AlgebraicGeometry

namespace AffineGroupScheme

variable (k : Type u) [CommRing k]

/-- The affine group scheme `G = lim_n (G_a)^{×n}` (infinite type), as its Hopf algebra
`O(G) = colim_n k[x₀, …, x_{n-1}] = Sym(k^(ℕ))`, each coordinate primitive.
See more: gaitsgory-sheaves-of-categories, §7.3.1, unnumbered.
Catalogue: rt-con-affine-group-scheme-g-lim-n. -/
abbrev ProAdditive : Type u := SymmetricAlgebra k (ℕ →₀ k)

/-- The coordinate `x_n ∈ O(G)`: the `n`-th factor `G → G_a` of the limit.
See more: gaitsgory-sheaves-of-categories, §7.3.1, unnumbered.
Catalogue: rt-con-affine-group-scheme-g-lim-n. -/
def ProAdditive.coord (n : ℕ) : ProAdditive k := SymmetricAlgebra.ι k _ (Finsupp.single n 1)

/-- The comorphism `O((G_a)^n) = Sym(kⁿ) → O(G)` of the limit projection `G → (G_a)^{×n}` onto
the first `n` factors.
See more: gaitsgory-sheaves-of-categories, §7.3.1, unnumbered.
Catalogue: rt-con-affine-group-scheme-g-lim-n. -/
def ProAdditive.proj (n : ℕ) : SymmetricAlgebra k (Fin n →₀ k) →ₐ[k] ProAdditive k :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ Finsupp.lmapDomain k k Fin.val)

end AffineGroupScheme

namespace DerivedGeometry

variable {C : Type u} [Category.{v} C] (D : DerivedGeometry.{v, u, v₂, u₂} C)
  {X U V : C} (i : X ⟶ V) (f : U ⟶ V)

/-- `G_{X/V} ×^L_X Z` for `Z = X ×^L_V U`, `G_{X/V} = X ×^L_V X` over `X` by its second
projection, `Z` by its first.
See more: arinkin-gaitsgory-singular-support, §9.4.1.
Catalogue: rt-con-adjoint-functors-f-g-action-g-x-v-z. -/
abbrev actSource : D.DSch _⦋0⦌ := SSet.cubeCorner (D.fiberSquare
  (derivedFiberProduct.snd D i i) (derivedFiberProduct.fst D i f)) ∅

/-- `Z ×^L_U Z` for `Z = X ×^L_V U`.
See more: arinkin-gaitsgory-singular-support, §1.3.6, unnumbered.
Catalogue: rt-con-action-map-act-pt-v-z. -/
abbrev selfProduct : D.DSch _⦋0⦌ := SSet.cubeCorner (D.fiberSquare
  (derivedFiberProduct.snd D i f) (derivedFiberProduct.snd D i f)) ∅

/-- The face `{U ⊆ {0, 2}}` of the 3-cube as a 2-cube, `{0} ↦ {0}`, `{1} ↦ {2}`.
See more: arinkin-gaitsgory-singular-support, §1.3.6, unnumbered.
Catalogue: rt-con-action-map-act-pt-v-z. -/
def sideFace : ULift.{w} (Finset (Fin 2)) ⥤ ULift.{w} (Finset (Fin 3)) :=
  Monotone.functor (f := fun U ↦ ⟨U.down.map ⟨![0, 2], by decide⟩⟩) fun _ _ h ↦
    Finset.map_subset_map.2 h

/-- `U ↦ U \ {2}` on the 3-cube; a face followed by it is degenerate in direction `2`.
See more: arinkin-gaitsgory-singular-support, §1.3.6, unnumbered.
Catalogue: rt-con-action-map-act-pt-v-z. -/
def eraseTwo : ULift.{w} (Finset (Fin 3)) ⥤ ULift.{w} (Finset (Fin 3)) :=
  Monotone.functor (f := fun U ↦ ⟨U.down.erase 2⟩) fun _ _ h ↦ Finset.erase_subset_erase _ h

/-- The canonical identification `Z ×^L_U Z ≃ G_{X/V} ×^L_X Z`, `(z₁, z₂) ↦ (g, z₁)`, as coherent
data in `DSch`. `cube` has vertices `∅ ↦ Z ×^L_U Z`, `{0} ↦ Z` (`z₁`), `{1} ↦ Z` (`z₂`),
`{2} ↦ G_{X/V}`, `{0, 1} ↦ U`, `{0, 2}, {1, 2} ↦ X`, `{0, 1, 2} ↦ V`: its faces are the chosen
squares of `Z ×^L_U Z`, of `X ×^L_V U` (at `z₁` and `z₂`) and of `X ×^L_V X`, so `z₁` lies over the
second and `z₂` over the first coordinate of `g`. `comparison` is a map of squares from the face
`(∅, z₁, g, X)` of `cube` to the chosen square of `G_{X/V} ×^L_X Z`, degenerate over the cospan
`G_{X/V} → X ← Z`; the identification is its edge `∅ → {2}`, invertible in `h DSch`.
See more: arinkin-gaitsgory-singular-support, §1.3.6, unnumbered.
Catalogue: rt-con-action-map-act-pt-v-z. -/
structure ActionSplitting where
  /-- The cube of `Z ×^L_U Z` over `G_{X/V}`. -/
  cube : SSet.cube 3 ⟶ D.DSch
  cube_lower : nerveMap lowerFace ≫ cube =
    D.fiberSquare (derivedFiberProduct.snd D i f) (derivedFiberProduct.snd D i f)
  cube_upper_zero : nerveMap (upperFace 0) ≫ cube = D.fiberSquare (D.inclEdge i) (D.inclEdge f)
  cube_upper_one : nerveMap (upperFace 1) ≫ cube = D.fiberSquare (D.inclEdge i) (D.inclEdge f)
  cube_upper_two : nerveMap (upperFace 2) ≫ cube = D.fiberSquare (D.inclEdge i) (D.inclEdge i)
  /-- The comparison cube into the chosen square of `G_{X/V} ×^L_X Z`. -/
  comparison : SSet.cube 3 ⟶ D.DSch
  comparison_lower : nerveMap lowerFace ≫ comparison = nerveMap sideFace ≫ cube
  comparison_upper : nerveMap (upperFace 2) ≫ comparison =
    D.fiberSquare (derivedFiberProduct.snd D i i) (derivedFiberProduct.fst D i f)
  comparison_degenerate_zero :
    nerveMap (upperFace 0 ⋙ eraseTwo) ≫ comparison = nerveMap (upperFace 0) ≫ comparison
  comparison_degenerate_one :
    nerveMap (upperFace 1 ⋙ eraseTwo) ≫ comparison = nerveMap (upperFace 1) ≫ comparison
  /-- The comparison edge `Z ×^L_U Z → G_{X/V} ×^L_X Z`. -/
  edge : D.DSch.Edge (D.selfProduct i f) (D.actSource i f)
  edge_eq : (cubeEdge comparison (Finset.empty_subset {2})).edge = edge.edge
  isIso_edge : IsIso (D.hoHom edge)

variable {D i f}

/-- The identification `Z ×^L_U Z ≅ G_{X/V} ×^L_X Z` in `h DSch`.
See more: arinkin-gaitsgory-singular-support, §1.3.6, unnumbered.
Catalogue: rt-con-action-map-act-pt-v-z. -/
def ActionSplitting.iso (s : D.ActionSplitting i f) :
    D.hoObj (D.selfProduct i f) ≅ D.hoObj (D.actSource i f) :=
  @asIso _ _ _ _ _ s.isIso_edge

/-- The action map `act_{G_{X/V},Z} : G_{X/V} ×^L_X Z → Z`, `(g, z₁) ↦ z₂`: the second projection
of `Z ×^L_U Z` through the canonical identification.
See more: arinkin-gaitsgory-singular-support, §1.3.6, unnumbered.
See more: arinkin-gaitsgory-singular-support, §9.4.1.
Catalogue: rt-con-action-map-act-pt-v-z. -/
def actionMap (s : D.ActionSplitting i f) :
    D.hoObj (D.actSource i f) ⟶ D.hoObj (D.derivedFiberProduct i f) :=
  s.iso.inv ≫ D.hoHom (D.fiberSnd _ _)

/-- `act_{pt/V,Z} : G_{pt/V} × Z → Z` for `Z = pt ×^L_V U`: `actionMap` at `X = pt`.
See more: arinkin-gaitsgory-singular-support, §1.3.6, unnumbered.
Catalogue: rt-con-action-map-act-pt-v-z. -/
abbrev actionMapPt [HasTerminal C] {o : ⊤_ C ⟶ V} (s : D.ActionSplitting o f) :
    D.hoObj (D.actSource o f) ⟶ D.hoObj (D.derivedFiberProduct o f) :=
  actionMap s

end DerivedGeometry

namespace SheafCategories

variable {C : Type u} [Category.{v} C] {𝒱 : SSet.{u'}} {μ : 𝒱.MonoidalData}

/-- `IndCoh` pushforward `f^{IndCoh}_* : QC^!(X) → QC^!(Y)`, functorial, and, for `f`
proper, left adjoint to `f^!`.
See more: arinkin-gaitsgory-singular-support, §5.6.1, equation (5.10).
Catalogue: rt-con-adjoint-functors-f-g-action-map. -/
structure ProperPushforward (S : SheafCategories.{w'} C 𝒱 μ) where
  /-- The proper morphisms. -/
  proper : MorphismProperty C
  /-- `f^{IndCoh}_*`. -/
  push {X Y : C} (f : X ⟶ Y) : (S.indCoh (op X)).carrier ⟶ (S.indCoh (op Y)).carrier
  push_id (X : C) : push (𝟙 X) = 𝟙 _
  push_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : push (f ≫ g) = push f ≫ push g
  /-- `f^{IndCoh}_* ⊣ f^!` for `f` proper. -/
  adj {X Y : C} (f : X ⟶ Y) (hf : proper f) : Bicategory.Adjunction
    (ObjectProperty.homMk (push f) : (⟨(S.indCoh (op X)).carrier, (S.indCoh (op X)).isStable.1⟩ :
      SSet.QCat) ⟶ ⟨(S.indCoh (op Y)).carrier, (S.indCoh (op Y)).isStable.1⟩)
    (ObjectProperty.homMk (S.shriek f.op))

variable {C' : Type u} [Category.{v} C'] {D : DerivedGeometry.{v, u, v₂, u₂} C'} {X U V : C'}
  {i : X ⟶ V} {f : U ⟶ V} {S : SheafCategories.{w'} D.Ho 𝒱 μ}

/-- `F := (act_{G_{X/V},Z})^{IndCoh}_* : IndCoh(G_{X/V} ×_X Z) → IndCoh(Z)` for `act` proper, the
left adjoint of `actShriek`.
See more: arinkin-gaitsgory-singular-support, §9.4.1.
Catalogue: rt-con-adjoint-functors-f-g-action-g-x-v-z. -/
def actPushforward (P : S.ProperPushforward) (s : D.ActionSplitting i f)
    (_ : P.proper (DerivedGeometry.actionMap s)) :
    (S.indCoh (op (D.hoObj (D.actSource i f)))).carrier ⟶
      (S.indCoh (op (D.hoObj (D.derivedFiberProduct i f)))).carrier :=
  P.push (DerivedGeometry.actionMap s)

/-- `G := (act_{G_{X/V},Z})^! : IndCoh(Z) → IndCoh(G_{X/V} ×_X Z)`
(`≃ HC(X/V)-mod ⊗_{QCoh(X)} IndCoh(Z)`).
See more: arinkin-gaitsgory-singular-support, §9.4.1.
Catalogue: rt-con-adjoint-functors-f-g-action-g-x-v-z. -/
def actShriek (s : D.ActionSplitting i f) :
    (S.indCoh (op (D.hoObj (D.derivedFiberProduct i f)))).carrier ⟶
      (S.indCoh (op (D.hoObj (D.actSource i f)))).carrier :=
  S.shriek (DerivedGeometry.actionMap s).op

/-- `F := (act_{G_{pt/V},Z})^{IndCoh}_*` for `act` proper: `actPushforward` at `X = pt`.
See more: arinkin-gaitsgory-singular-support, §5.6.1, equation (5.10).
Catalogue: rt-con-adjoint-functors-f-g-action-map. -/
abbrev actPushforwardPt [HasTerminal C'] {o : ⊤_ C' ⟶ V} (P : S.ProperPushforward)
    (s : D.ActionSplitting o f) (h : P.proper (DerivedGeometry.actionMap s)) :=
  actPushforward P s h

/-- `G := (act_{G_{pt/V},Z})^!`: `actShriek` at `X = pt`.
See more: arinkin-gaitsgory-singular-support, §5.6.1, equation (5.10).
Catalogue: rt-con-adjoint-functors-f-g-action-map. -/
abbrev actShriekPt [HasTerminal C'] {o : ⊤_ C' ⟶ V} (s : D.ActionSplitting o f) :=
  actShriek (S := S) s

end SheafCategories

end AlgebraicGeometry
