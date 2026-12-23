import Canon.AlgebraicGeometry.IndCoh.DerivedFiberProduct
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.MorphismProperty.Basic

universe v u v₂ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

/-- `IndCoh^!` via duality: for `F : C ⥤ 𝒟` (`X ↦ IndCoh(X)`, `f ↦ f_*^{IndCoh}`) with self-dual
values, `X ↦ F X`, `f ↦ f^! = (f_*)^∨`, the right adjoint mate of `f_*`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, Chapter 5, §4.3.2,
unnumbered (equations (4.4)–(4.5)).
Catalogue: rt-con-construction-pullback-functor-schemes-via-duality-bypassing-. -/
noncomputable def CategoryTheory.Functor.shriekViaDuality {C : Type u} [Category.{v} C]
    {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] (F : C ⥤ 𝒟)
    (d : ∀ X, ExactPairing (F.obj X) (F.obj X)) : Cᵒᵖ ⥤ 𝒟 :=
  letI (X : C) : HasRightDual (F.obj X) := { rightDual := F.obj X, exact := d X }
  { obj X := F.obj X.unop
    map f := (F.map f.unop)ᘁ
    map_id X := by rw [unop_id, F.map_id, rightAdjointMate_id]; rfl
    map_comp f g := by rw [unop_comp, F.map_comp, comp_rightAdjointMate] }

namespace AlgebraicGeometry

/-- `IndCoh` as a lax monoidal functor out of correspondences: pullbacks `f^!` for all maps
and direct images `f_*` for the maps of a class `W` (the schematic ones among prestacks), with the
external product `⊠`, which commutes with both, and base change `g^! f_* = f'_* g'^!` along derived
fibre squares.  Only these laws are asked, so other theories that satisfy them are allowed too.

The maps of `C` are homotopy classes of maps of derived schemes or prestacks.  There derived fibre
products exist but have no universal property, and ordinary ones do not have base change:
`pt ×_{𝔸¹} pt = pt` classically, but `i^! i_* k = k ⊕ k[-1]`.  So the derived fibre squares are
given, with the properties that are used.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §5.2.1–5.2.2, unnumbered.
Catalogue: rt-con-convolution-algebra-convolution-monoidal-category. -/
structure IndCohPullPush (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    (𝒟 : Type u₂) [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] (W : MorphismProperty C) where
  /-- `IndCoh^!`: `X ↦ IndCoh(X)`, `f ↦ f^!`. -/
  shriek : Cᵒᵖ ⥤ 𝒟
  [laxMonoidal : shriek.LaxMonoidal]
  /-- `f_*` for `f ∈ W`. -/
  push {X Y : C} (f : X ⟶ Y) (hf : W f) : shriek.obj (op X) ⟶ shriek.obj (op Y)
  push_id (X : C) (h : W (𝟙 X)) : push (𝟙 X) h = 𝟙 _
  push_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : W f) (hg : W g) (hfg : W (f ≫ g)) :
    push (f ≫ g) hfg = push f hf ≫ push g hg
  /-- `f_* F ⊠ g_* G = (f × g)_* (F ⊠ G)`. -/
  tensor_push {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') (hf : W f) (hg : W g)
    (hfg : W (f ⊗ₘ g)) : (push f hf ⊗ₘ push g hg) ≫ Functor.LaxMonoidal.μ shriek (op Y) (op Y') =
      Functor.LaxMonoidal.μ shriek (op X) (op X') ≫ push (f ⊗ₘ g) hfg
  /-- The derived fibre squares `X' = X ×_Y Y'` of `C`, `g' : X' → X`, `f' : X' → Y'`. -/
  IsCartesian {X Y X' Y' : C} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) : Prop
  comm_of_isCartesian {X Y X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h : IsCartesian g' f' f g) : g' ≫ f = f' ≫ g
  /-- Derived fibre products exist, and `W` is closed under base change. -/
  exists_isCartesian {X Y Y' : C} (f : X ⟶ Y) (hf : W f) (g : Y' ⟶ Y) :
    ∃ (X' : C) (g' : X' ⟶ X) (f' : X' ⟶ Y'), W f' ∧ IsCartesian g' f' f g
  /-- The base change along an isomorphism. -/
  isCartesian_of_isIso {X Y X' Y' : C} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    [IsIso g'] [IsIso g] (h : g' ≫ f = f' ≫ g) : IsCartesian g' f' f g
  /-- The base change along a projection: `X ×_Y (Y × Z) = X × Z`. -/
  isCartesian_fst {X Y : C} (f : X ⟶ Y) (Z : C) : IsCartesian (fst X Z) (f ▷ Z) f (fst Y Z)
  /-- Base change `g^! f_* = f'_* g'^!` along a derived fibre square. -/
  baseChange {X Y X' Y' : C} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (h : IsCartesian g' f' f g) (hf : W f) (hf' : W f') :
    push f hf ≫ shriek.map g.op = shriek.map g'.op ≫ push f' hf'

attribute [instance] IndCohPullPush.laxMonoidal

namespace IndCohPullPush

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {𝒟 : Type u₂}
  [Category.{v₂} 𝒟] [MonoidalCategory 𝒟] {W : MorphismProperty C} (P : IndCohPullPush C 𝒟 W)
  (X : SimplicialObject C)

/-- The convolution on `IndCoh(X₁)`, `X_•` (Segal) simplicial: `F ⋆ G = (d₁)_* (d₂, d₀)^! (F ⊠ G)`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §5.2, unnumbered, end.
Catalogue: rt-con-convolution-monoidal-category. -/
noncomputable def convolution (h : W (X.δ (n := 1) 1)) :
    P.shriek.obj (op (X _⦋1⦌)) ⊗ P.shriek.obj (op (X _⦋1⦌)) ⟶ P.shriek.obj (op (X _⦋1⦌)) :=
  Functor.LaxMonoidal.μ P.shriek (op (X _⦋1⦌)) (op (X _⦋1⦌)) ≫
    P.shriek.map (lift (X.δ (n := 1) 2) (X.δ 0)).op ≫ P.push (X.δ 1) h

/-- The unit of the convolution product: `(s₀)_* ω_{X₀}`, `ω_{X₀} = p^! k`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §5.2, unnumbered, end.
Catalogue: rt-con-convolution-monoidal-category. -/
noncomputable def convolutionUnit (h : W (X.σ (n := 0) 0)) :
    𝟙_ 𝒟 ⟶ P.shriek.obj (op (X _⦋1⦌)) :=
  Functor.LaxMonoidal.ε P.shriek ≫ P.shriek.map (toUnit (X _⦋0⦌)).op ≫ P.push (X.σ 0) h

/-- The convolution action of `IndCoh(R)` on `IndCoh(X)`, `R_•` a Segal object, `R₀ = X`,
`R₁ = R`: pull-push along `R → X × R → X`, `M · F = (p_t)_* (p_s, id)^! (M ⊠ F)` with
`p_s = d₁`, `p_t = d₀`; a right action, `(M · F) · G = M · (F ⋆ G)`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §5.2.1–5.2.2, unnumbered.
Catalogue: rt-con-convolution-algebra-convolution-monoidal-category. -/
noncomputable def convolutionAction (h : W (X.δ (n := 0) 0)) :
    P.shriek.obj (op (X _⦋0⦌)) ⊗ P.shriek.obj (op (X _⦋1⦌)) ⟶ P.shriek.obj (op (X _⦋0⦌)) :=
  Functor.LaxMonoidal.μ P.shriek (op (X _⦋0⦌)) (op (X _⦋1⦌)) ≫
    P.shriek.map (lift (X.δ (n := 0) 1) (𝟙 _)).op ≫ P.push (X.δ 0) h

/-- The convolution product on `IndCoh(G)` of a group (monoid) `G` of `C`: `F ⋆ F' = m_*(F ⊠ F')`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.6.1, unnumbered.
Catalogue: rt-con-monoidal-structure-indcoh. -/
noncomputable def groupConvolution (G : C) [MonObj G] (h : W (MonObj.mul : G ⊗ G ⟶ G)) :
    P.shriek.obj (op G) ⊗ P.shriek.obj (op G) ⟶ P.shriek.obj (op G) :=
  Functor.LaxMonoidal.μ P.shriek (op G) (op G) ≫ P.push MonObj.mul h

/-- The unit of the convolution on `IndCoh(G)`: `e_*(k)`, the delta sheaf at the unit.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.6.1, unnumbered.
Catalogue: rt-con-monoidal-structure-indcoh. -/
noncomputable def groupConvolutionUnit (G : C) [MonObj G] (h : W (MonObj.one : 𝟙_ C ⟶ G)) :
    𝟙_ 𝒟 ⟶ P.shriek.obj (op G) :=
  Functor.LaxMonoidal.ε P.shriek ≫ P.push MonObj.one h

end IndCohPullPush

namespace DerivedGeometry

variable {C : Type u} [Category.{v} C] (G : DerivedGeometry.{v, u, v₂, u₂} C) {X S : C}
  (f : X ⟶ S)

/-- The convolution `F₁ * F₂ = pr₁₃_*(pr₁₂^* F₁ ⊗ pr₂₃^* F₂)` on `DGCoh(X ×^L_S X)`, given closure.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §1.2.2, unnumbered.
Catalogue: rt-con-convolution-monoidal-structure-dgcoh-self-fiber-product-modu. -/
noncomputable def dgCohConvolution (h : ∀ F₁ F₂, G.isCoh _ F₁ → G.isCoh _ F₂ →
      G.isCoh _ (((G.selfIntersectionConvolution f).obj F₁).obj F₂)) :
    G.DGCoh (G.hoObj (G.derivedFiberProduct f f)) ⥤ G.DGCoh (G.hoObj (G.derivedFiberProduct f f))
      ⥤ G.DGCoh (G.hoObj (G.derivedFiberProduct f f)) :=
  Functor.curryObj ((G.isCoh _).lift (Functor.uncurry.obj ((G.isCoh _).ι ⋙
    G.selfIntersectionConvolution f ⋙ (Functor.whiskeringLeft _ _ _).obj (G.isCoh _).ι))
      fun F => h _ _ F.1.property F.2.property)

/-- The action `F · M = pr₁_*(F ⊗ pr₂^* M)` of `DGCoh(X ×^L_S X)` on `D^b(Coh(X))` (given closure).
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §1.2.2, unnumbered.
Catalogue: rt-con-convolution-monoidal-structure-dgcoh-self-fiber-product-modu. -/
noncomputable def dgCohAction (h : ∀ F M, G.isCoh _ F → G.isCoh _ M →
      G.isCoh _ (((G.selfIntersectionAction f).obj F).obj M)) :
    G.DGCoh (G.hoObj (G.derivedFiberProduct f f)) ⥤ G.DGCoh (G.hoObj (G.inclObj X)) ⥤
      G.DGCoh (G.hoObj (G.inclObj X)) :=
  Functor.curryObj ((G.isCoh _).lift (Functor.uncurry.obj ((G.isCoh _).ι ⋙
    G.selfIntersectionAction f ⋙ (Functor.whiskeringLeft _ _ _).obj (G.isCoh _).ι))
      fun F => h _ _ F.1.property F.2.property)

end DerivedGeometry

end AlgebraicGeometry
