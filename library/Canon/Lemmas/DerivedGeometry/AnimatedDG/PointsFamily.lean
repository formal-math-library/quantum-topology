import Canon.DerivedGeometry.PolynomialTheory
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Families of points indexed by a diagram of polynomial algebras

A diagram of polynomial algebras of shape `K` gives each `n`-simplex `σ` of `K` the algebra of its
first vertex. A family of points in a simplicial commutative algebra `B` is a map from each of
these algebras to `B n`, compatible with the simplicial operators: the strict data of a cocone
with apex `B`.

* `DerivedGeometry.PointsFamily p B`: the families.
* `DerivedGeometry.PointsFamily.postcomp`, `DerivedGeometry.PointsFamily.restrict`: their
  functoriality.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K L : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k))

/-- The chain of polynomial algebras of a simplex. -/
abbrev diagramChain {n : SimplexCategoryᵒᵖ} (σ : K.obj n) :
    ComposableArrows (PolynomialAlgebraCat k) n.unop.len :=
  p.app n σ

/-- The polynomial algebra of the first vertex of a simplex. -/
abbrev diagramSource {n : SimplexCategoryᵒᵖ} (σ : K.obj n) : PolynomialAlgebraCat k :=
  (diagramChain p σ).obj 0

theorem diagramChain_map {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (σ : K.obj n) :
    diagramChain p (K.map θ σ) =
      (diagramChain p σ).whiskerLeft θ.unop.toOrderHom.monotone.functor :=
  NatTrans.naturality_apply p θ σ

/-- The algebra of the vertex at which an operator starts. -/
theorem diagramSource_map {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (σ : K.obj n) :
    diagramSource p (K.map θ σ) = (diagramChain p σ).obj (θ.unop.toOrderHom 0) :=
  congrArg (fun x : ComposableArrows (PolynomialAlgebraCat k) l.unop.len => x.obj 0)
    (diagramChain_map p θ σ)

/-- The map from the algebra of the first vertex of a simplex to that of the vertex at which a
simplicial operator starts. -/
abbrev diagramTransition {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (σ : K.obj n) :
    diagramSource p σ ⟶ diagramSource p (K.map θ σ) :=
  (diagramChain p σ).map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) ≫
    eqToHom (diagramSource_map p θ σ).symm

/-- An operator that fixes the first vertex does not change the algebra. -/
theorem diagramSource_map_of_zero {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (σ : K.obj n)
    (h : θ.unop.toOrderHom 0 = 0) : diagramSource p (K.map θ σ) = diagramSource p σ :=
  (diagramSource_map p θ σ).trans (congrArg (diagramChain p σ).obj h)

/-- The transition along an operator that fixes the first vertex is an identification. -/
theorem diagramTransition_of_zero {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (σ : K.obj n)
    (h : θ.unop.toOrderHom 0 = 0) :
    diagramTransition p θ σ = eqToHom (diagramSource_map_of_zero p θ σ h).symm := by
  have key : ∀ (x : ComposableArrows (PolynomialAlgebraCat k) n.unop.len)
      (i : Fin (n.unop.len + 1)) (hi : i = 0),
      x.map (homOfLE (Fin.zero_le i)) = eqToHom (congrArg x.obj hi.symm) := by
    rintro x i rfl
    exact x.map_id _
  exact (congrArg (· ≫ _) (key (diagramChain p σ) _ h)).trans (eqToHom_trans _ _)

/-- Transitions compose. -/
theorem diagramTransition_comp {n l r : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (θ' : l ⟶ r)
    (σ : K.obj n) :
    diagramTransition p (θ ≫ θ') σ =
      diagramTransition p θ σ ≫ diagramTransition p θ' (K.map θ σ) ≫
        eqToHom (congrArg (diagramSource p) (Functor.map_comp_apply K θ θ' σ).symm) := by
  have key : ∀ (x : ComposableArrows (PolynomialAlgebraCat k) l.unop.len)
      (y : ComposableArrows (PolynomialAlgebraCat k) n.unop.len)
      (e : x = y.whiskerLeft θ.unop.toOrderHom.monotone.functor) (i : Fin (l.unop.len + 1)),
      y.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom i))) =
        y.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) ≫
          eqToHom (congrArg (fun z : ComposableArrows (PolynomialAlgebraCat k) l.unop.len =>
            z.obj 0) e).symm ≫
          x.map (homOfLE (Fin.zero_le i)) ≫
            eqToHom (congrArg (fun z : ComposableArrows (PolynomialAlgebraCat k) l.unop.len =>
              z.obj i) e) := by
    rintro _ y rfl i
    simp only [eqToHom_refl]
    exact ((y.map_comp (homOfLE _) (homOfLE (θ.unop.toOrderHom.monotone (Fin.zero_le i)))).trans
      (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have h := key _ (diagramChain p σ) (diagramChain_map p θ σ) (θ'.unop.toOrderHom 0)
  simp only [diagramTransition, Category.assoc, eqToHom_trans]
  exact (congrArg (· ≫ eqToHom _) h).trans <| (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
    (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))

omit p in
/-- Composition with an identification of polynomial algebras is injective. -/
theorem comp_eqToHom_injective {a b : PolynomialAlgebraCat k} (e : a = b) {C : Type u}
    [CommRing C] [Algebra k C] {f f' : b.Ring →ₐ[k] C}
    (h : f.comp (eqToHom e : a ⟶ b) = f'.comp (eqToHom e : a ⟶ b)) : f = f' := by
  subst e
  exact h

/-- Points in a simplicial algebra indexed by the simplices of a diagram of polynomial algebras. -/
@[ext]
structure PointsFamily (B : SimplicialObject (CommAlgCat.{u} k)) where
  /-- The point of a simplex. -/
  point {n : SimplexCategoryᵒᵖ} (σ : K.obj n) : (diagramSource p σ).Ring →ₐ[k] B.obj n
  /-- The points are compatible with the simplicial operators. -/
  map_point {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (σ : K.obj n) :
    (B.map θ).hom.comp (point σ) = (point (K.map θ σ)).comp (diagramTransition p θ σ)

namespace PointsFamily

variable {p} {B B' : SimplicialObject (CommAlgCat.{u} k)}

/-- The points of equal simplices agree. -/
theorem point_congr (c : PointsFamily p B) {n : SimplexCategoryᵒᵖ} {σ τ : K.obj n} (h : σ = τ) :
    c.point σ = (c.point τ).comp (eqToHom (congrArg (diagramSource p) h) :
      diagramSource p σ ⟶ diagramSource p τ) := by
  subst h
  rfl

/-- The image of a family under a map of simplicial algebras. -/
def postcomp (φ : B ⟶ B') (c : PointsFamily p B) : PointsFamily p B' where
  point {n} σ := (φ.app n).hom.comp (c.point σ)
  map_point {n l} θ σ := by
    have h : (B'.map θ).hom.comp (φ.app n).hom = (φ.app l).hom.comp (B.map θ).hom :=
      (congrArg CommAlgCat.Hom.hom (φ.naturality θ)).symm
    rw [← AlgHom.comp_assoc, h, AlgHom.comp_assoc, c.map_point, AlgHom.comp_assoc]

theorem postcomp_id (c : PointsFamily p B) : c.postcomp (𝟙 B) = c :=
  rfl

theorem postcomp_comp {B'' : SimplicialObject (CommAlgCat.{u} k)} (φ : B ⟶ B') (ψ : B' ⟶ B'')
    (c : PointsFamily p B) : c.postcomp (φ ≫ ψ) = (c.postcomp φ).postcomp ψ :=
  rfl

/-- The restriction of a family along a map of shapes. -/
def restrict (f : L ⟶ K) (c : PointsFamily p B) : PointsFamily (f ≫ p) B where
  point {n} σ := c.point (f.app n σ)
  map_point {n l} θ σ := by
    refine (c.map_point θ _).trans ?_
    have e : ∀ {x y : K.obj l} (h : x = y) {a : PolynomialAlgebraCat k}
        (g : a ⟶ diagramSource p x),
        (c.point x).comp g = (c.point y).comp (g ≫ eqToHom (congrArg (diagramSource p) h) :
          a ⟶ diagramSource p y) := by
      rintro x _ rfl a g
      exact congrArg (c.point x).comp (Category.comp_id g).symm
    refine (e (NatTrans.naturality_apply f θ σ).symm _).trans ?_
    exact congrArg (c.point _).comp
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))

theorem restrict_postcomp (f : L ⟶ K) (φ : B ⟶ B') (c : PointsFamily p B) :
    (c.postcomp φ).restrict f = (c.restrict f).postcomp φ :=
  rfl

end PointsFamily

end DerivedGeometry
