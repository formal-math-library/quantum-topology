import Canon.HigherCat.ArrowSpace
import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.LoopingHybrid
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.BarHom
import Canon.Lemmas.HigherCat.PathHom
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the space of arrows between two objects

The nerve of a category, with discrete levels, is a 1-uple simplicial space whose spaces of
arrows have the morphisms of the category as objects: in the nerve of the order `0 < 1` there is
an arrow from `0` to `1` and none from `1` to `0`. For a constant diagram on a set, in any
number of directions, there are arrows from `x` to `y` only when `x = y`.

With two directions the arrows are those of the first one: for the nerve of a category put in
the first direction and constant in the second (`nerveInDirection 0`), the objects of the space
of arrows are again the morphisms of the category, whereas for the nerve put in the second
direction (`nerveInDirection 1`) there are arrows from `x` to `y` only when `x = y`.

For a constant diagram on a Kan complex the arrows from `x` to `y` are the paths: there is one
exactly when `x` and `y` lie in the same path component. On the interval `Δ[1]` there is an
arrow between the two different end points, so the fibre is a homotopy fibre.

Every level of a space of arrows is a space of arrows `mapSpace` of a simplicial space; for a
simplicial space viewed as a 1-uple simplicial space the two notions agree.

The last section looks at all levels and all simplicial degrees. For a diagram with discrete
levels every level of the space of arrows is the discrete space on the corresponding set of
arrows; for the nerve of a category it is the discrete space of morphisms. The space of arrows
of the (n+1)-fold bar construction of a commutative monoid is the n-fold bar construction, as
n-uple simplicial spaces, and so is an n-fold Segal space.

For the constant diagram on a Kan complex `K` the space of arrows from `x` to `y` is the space of
paths from `x` to `y`, the homotopy fibre product of the two points: the comparison map is a weak
homotopy equivalence in every level. On the interval `Δ[1]`, not a Kan complex, it is not.

In general the arrows between two objects of an (n+1)-fold Segal space form an n-fold Segal
space, as Definitions 2.11 and 2.17 of the source say. If the (n+1)-fold Segal space is
m-hybrid, the arrows form an (m-1)-hybrid n-fold Segal space, which is Remark 2.18 of the source;
in particular the arrows of a complete (n+1)-fold Segal space form a complete n-fold Segal space.
On this domain the levels are homotopy fibres: every level involved is a Kan complex, levelwise
weak homotopy equivalences of (n+1)-fold Segal spaces induce such equivalences of the spaces of
arrows, and at a level where the end point map is a Kan fibration, as in a Reedy fibrant Segal
space, the strict fibre is weakly equivalent to the space of arrows.
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open NUpleSimplicialSpace

/-- The nerve of a category as a 1-uple simplicial space: its level `k` is the set of chains of
`k` composable morphisms, as a discrete simplicial set. -/
def nerveSpace (C : Type u) [Category.{v} C] : NUpleSimplicialSpace.{max u v} 1 :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C ⋙
    SimplicialObject.const (Type (max u v))

/-- The objects of the space of arrows from `x` to `y` of the nerve of a category are the
morphisms from `x` to `y`. -/
theorem nonempty_obj_homSpace_nerveSpace_equiv (C : Type u) [Category.{v} C] (x y : C) :
    Nonempty (((nerveSpace C).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj ≃ (x ⟶ y)) :=
  ⟨discreteSpace.nerveHomEquiv x y⟩

/-- In the nerve of the order `0 < 1` there is an arrow from `0` to `1`. -/
theorem nonempty_obj_homSpace_nerveSpace_fin_two :
    Nonempty ((nerveSpace (Fin 2)).homSpace (nerveEquiv.symm 0) (nerveEquiv.symm 1)).Obj :=
  ⟨(discreteSpace.nerveHomEquiv (0 : Fin 2) 1).symm (homOfLE (by decide))⟩

/-- In the nerve of the order `0 < 1` there is no arrow from `1` to `0`: source and target are
not interchangeable. -/
theorem isEmpty_obj_homSpace_nerveSpace_fin_two :
    IsEmpty ((nerveSpace (Fin 2)).homSpace (nerveEquiv.symm 1) (nerveEquiv.symm 0)).Obj :=
  ⟨fun u => absurd (leOfHom (discreteSpace.nerveHomEquiv (1 : Fin 2) 0 u)) (by decide)⟩

/-- The nerve of a category put in the direction `i` of a 2-uple simplicial space: the level at
a multi-index `(k₀, k₁)` is the set of chains of `k_i` composable morphisms, as a discrete
simplicial set, and the diagram is constant in the other direction. -/
def nerveInDirection (i : Fin 2) (C : Type u) [Category.{v} C] :
    NUpleSimplicialSpace.{max u v} 2 :=
  (Pi.eval (fun _ : Fin 2 => SimplexCategory) i).op ⋙ nerve C ⋙
    SimplicialObject.const (Type (max u v))

/-- The nerve of a category put in the first of two directions: the objects of the space of
arrows from `x` to `y` are the morphisms from `x` to `y`. Arrows are taken in the first
direction. -/
theorem nonempty_obj_homSpace_nerveInDirection_zero_equiv (C : Type u) [Category.{v} C]
    (x y : C) :
    Nonempty (((nerveInDirection 0 C).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj ≃
      (x ⟶ y)) := by
  let X : NUpleSimplicialSpace.{max u v} 2 := nerveInDirection 0 C
  let F : discrete.obj ((nerve C) _⦋1⦌) ⟶
      discrete.obj ((nerve C) _⦋0⦌) ⊗ discrete.obj ((nerve C) _⦋0⦌) :=
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 1))
  let g : Δ[0] ⟶ discrete.obj ((nerve C) _⦋0⦌) ⊗ discrete.obj ((nerve C) _⦋0⦌) :=
    (lift (X.objPoint (nerveEquiv.symm x)) (X.objPoint (nerveEquiv.symm y))).app
      (op (zeroIndex 1))
  have e : (X.homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj ≃ discreteFibre F g :=
    discreteFibre.vertexEquiv (discreteSpace.hasConstantPaths₂ _ _) F g
  have hF : ∀ a : (nerve C) _⦋1⦌, F.app (op ⦋0⦌) a = ((nerve C).δ 1 a, (nerve C).δ 0 a) := by
    intro a
    have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
    have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
    change ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op a,
      (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op a) = _
    rw [e₁, e₀]
    rfl
  have hg : g.app (op ⦋0⦌) pointVertex = (nerveEquiv.symm x, nerveEquiv.symm y) := by
    have h : ∀ z : (nerve C) _⦋0⦌,
        (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z := by
      intro z
      rw [SimplexCategory.const_eq_id]
      simp
    exact Prod.ext (h _) (h _)
  refine ⟨e.trans (Equiv.trans ?_ (nerve.homEquiv (x := nerveEquiv.symm x)
    (y := nerveEquiv.symm y)))⟩
  exact
    { toFun := fun s => SSet.Edge.mk s.1
        ((Prod.mk.inj ((hF s.1).symm.trans (s.2.trans hg))).1)
        ((Prod.mk.inj ((hF s.1).symm.trans (s.2.trans hg))).2)
      invFun := fun p => ⟨p.edge, (hF p.edge).trans
        ((Prod.ext p.src_eq p.tgt_eq).trans hg.symm)⟩
      left_inv := fun s => rfl
      right_inv := fun p => rfl }

/-- In the nerve of the order `0 < 1` put in the first of two directions there is an arrow from
`0` to `1`. -/
theorem nonempty_obj_homSpace_nerveInDirection_zero_fin_two :
    Nonempty ((nerveInDirection 0 (Fin 2)).homSpace (nerveEquiv.symm 0) (nerveEquiv.symm 1)).Obj :=
  (nonempty_obj_homSpace_nerveInDirection_zero_equiv (Fin 2) 0 1).map fun e =>
    e.symm (homOfLE (by decide))

/-- In the nerve of the order `0 < 1` put in the first of two directions there is no arrow from
`1` to `0`. -/
theorem isEmpty_obj_homSpace_nerveInDirection_zero_fin_two :
    IsEmpty ((nerveInDirection 0 (Fin 2)).homSpace (nerveEquiv.symm 1) (nerveEquiv.symm 0)).Obj :=
  let ⟨e⟩ := nonempty_obj_homSpace_nerveInDirection_zero_equiv (Fin 2) 1 0
  ⟨fun u => absurd (leOfHom (e u)) (by decide)⟩

/-- The nerve of a category put in the second of two directions has an arrow from `x` to `y`
only when `x = y`: arrows are taken in the first direction, in which this diagram is constant,
and not in the last one. -/
theorem nonempty_obj_homSpace_nerveInDirection_one_iff (C : Type u) [Category.{v} C] (x y : C) :
    Nonempty ((nerveInDirection 1 C).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj ↔
      x = y := by
  let X : NUpleSimplicialSpace.{max u v} 2 := nerveInDirection 1 C
  let F : discrete.obj ((nerve C) _⦋0⦌) ⟶
      discrete.obj ((nerve C) _⦋0⦌) ⊗ discrete.obj ((nerve C) _⦋0⦌) :=
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 1))
  let g : Δ[0] ⟶ discrete.obj ((nerve C) _⦋0⦌) ⊗ discrete.obj ((nerve C) _⦋0⦌) :=
    (lift (X.objPoint (nerveEquiv.symm x)) (X.objPoint (nerveEquiv.symm y))).app
      (op (zeroIndex 1))
  have e : (X.homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).Obj ≃ discreteFibre F g :=
    discreteFibre.vertexEquiv (discreteSpace.hasConstantPaths₂ _ _) F g
  have h : ∀ z : (nerve C) _⦋0⦌, (nerve C).map (𝟙 (⦋0⦌ : SimplexCategory)).op z = z := by
    intro z
    simp
  have hF : ∀ a : (nerve C) _⦋0⦌, F.app (op ⦋0⦌) a = (a, a) := fun a => Prod.ext (h a) (h a)
  have hg : g.app (op ⦋0⦌) pointVertex = (nerveEquiv.symm x, nerveEquiv.symm y) := by
    have h' : ∀ z : (nerve C) _⦋0⦌,
        (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z := by
      intro z
      rw [SimplexCategory.const_eq_id]
      simp
    exact Prod.ext (h' _) (h' _)
  constructor
  · rintro ⟨u⟩
    have hu : ((e u).1, (e u).1) = (nerveEquiv.symm x, nerveEquiv.symm y) :=
      (hF _).symm.trans ((e u).2.trans hg)
    exact nerveEquiv.symm.injective ((Prod.mk.inj hu).1.symm.trans (Prod.mk.inj hu).2)
  · rintro rfl
    exact ⟨e.symm ⟨nerveEquiv.symm x, (hF _).trans hg.symm⟩⟩

/-- In the nerve of the order `0 < 1` put in the second of two directions there is no arrow from
`0` to `1`: the morphism `0 ⟶ 1` lies in the second direction. -/
theorem isEmpty_obj_homSpace_nerveInDirection_one_fin_two :
    IsEmpty ((nerveInDirection 1 (Fin 2)).homSpace (nerveEquiv.symm 0) (nerveEquiv.symm 1)).Obj :=
  ⟨fun u => absurd ((nonempty_obj_homSpace_nerveInDirection_one_iff (Fin 2) 0 1).1 ⟨u⟩)
    (by decide)⟩

/-- The constant diagram on a set, in `n + 1` directions, has an arrow from `x` to `y` only when
`x = y`: its space of arrows is the space of paths from `x` to `y` in a discrete space. -/
theorem nonempty_obj_homSpace_const_discrete_iff (n : ℕ) (S : Type u) (x y : S) :
    Nonempty (homSpace (n := n) ((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj
      ((SimplicialObject.const (Type u)).obj S)) x y).Obj ↔ x = y := by
  let X : NUpleSimplicialSpace.{u} (n + 1) :=
    (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj ((SimplicialObject.const (Type u)).obj S)
  let F : discrete.obj S ⟶ discrete.obj S ⊗ discrete.obj S :=
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex n))
  let g : Δ[0] ⟶ discrete.obj S ⊗ discrete.obj S :=
    (lift (X.objPoint x) (X.objPoint y)).app (op (zeroIndex n))
  have e : (X.homSpace x y).Obj ≃ discreteFibre F g :=
    discreteFibre.vertexEquiv (discreteSpace.hasConstantPaths₂ S S) F g
  have hF : ∀ a : S, F.app (op ⦋0⦌) a = (a, a) := fun a => rfl
  have hg : g.app (op ⦋0⦌) pointVertex = (x, y) := rfl
  constructor
  · rintro ⟨u⟩
    have h : ((e u).1, (e u).1) = (x, y) := (hF _).symm.trans ((e u).2.trans hg)
    exact (Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2
  · rintro rfl
    exact ⟨e.symm ⟨x, (hF x).trans hg.symm⟩⟩

/-- Every level of the space of arrows of an (n+1)-uple simplicial space is a space of arrows
`mapSpace` of a simplicial space: at the multi-index `k` it is the space of arrows of
`X_{•, k}` between the degenerate images of the two objects. -/
theorem homSpace_obj_eq_mapSpace {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (X.homSpace x y).obj k =
      mapSpace (X.curry.flip.obj k)
        ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x)
        ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) y) :=
  rfl

/-- For a simplicial space `X`, viewed as a 1-uple simplicial space, the space of arrows from
`x` to `y` is the space of arrows `mapSpace X x y`. -/
theorem homSpace_obj_eq_mapSpace_of_simplicialSpace (X : SimplicialObject SSet.{u})
    (x y : (X _⦋0⦌) _⦋0⦌) (k : (Fin 0 → SimplexCategory)ᵒᵖ) :
    (homSpace (n := 0) ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ X) x y).obj k =
      mapSpace X x y := by
  have hk : k = op (zeroIndex 0) := Opposite.unop_injective (funext fun i => i.elim0)
  subst hk
  have hz : ∀ z : (X _⦋0⦌) _⦋0⦌,
      (objPoint ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ X) z).app
        (op (zeroIndex 0)) = SSet.const z := by
    intro z
    have h : X.map ((toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) 0).op = 𝟙 _ := by
      rw [show (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) 0 = 𝟙 ⦋0⦌ from
        Subsingleton.elim _ _]
      exact X.map_id _
    change SSet.const ((X.map ((toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) 0).op).app
      (op ⦋0⦌) z) = _
    rw [h]
    rfl
  unfold homSpace mapSpace hoPullbackFunctor
  dsimp only
  congr 1
  exact congrArg₂ lift (hz x) (hz y)

/-- The constant diagram on a simplicial set `K`, in `n + 1` directions, has an arrow from `x`
to `y` exactly when some vertex of `K` has an edge to `x` and an edge to `y`: an arrow is a
vertex with a path to `x` and a path to `y`. -/
theorem nonempty_obj_homSpace_const_iff (n : ℕ) (K : SSet.{u}) (x y : K _⦋0⦌) :
    Nonempty (homSpace (n := n)
      ((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj K) x y).Obj ↔
      ∃ z : K _⦋0⦌, Nonempty (SSet.Edge z x) ∧ Nonempty (SSet.Edge z y) := by
  let X : NUpleSimplicialSpace.{u} (n + 1) :=
    (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj K
  let Y : SimplicialObject SSet.{u} := X.curry.flip.obj (op (zeroIndex n))
  constructor
  · rintro ⟨f⟩
    exact mapSpace.exists_edges Y (x := x) (y := y) f
  · rintro ⟨z, ⟨p⟩, ⟨q⟩⟩
    exact ⟨SSet.yonedaEquiv (mapSpace.pathPoint Y (x := x) (y := y) z
      (SSet.yonedaEquiv.symm p.edge) (SSet.yonedaEquiv.symm q.edge)
      (intervalVertex_zero_comp_edge p) (intervalVertex_one_comp_edge p)
      (intervalVertex_zero_comp_edge q) (intervalVertex_one_comp_edge q))⟩

/-- The constant diagram on a Kan complex `K` has an arrow from `x` to `y` exactly when `x` and
`y` lie in the same path component of `K`: the arrows are the paths. -/
theorem nonempty_obj_homSpace_const_iff_π₀_mk_eq (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K]
    (x y : K _⦋0⦌) :
    Nonempty (homSpace (n := n)
      ((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj K) x y).Obj ↔
      SSet.π₀.mk x = SSet.π₀.mk y := by
  rw [nonempty_obj_homSpace_const_iff]
  constructor
  · rintro ⟨z, ⟨p⟩, ⟨q⟩⟩
    exact (SSet.π₀.sound p).symm.trans (SSet.π₀.sound q)
  · intro h
    exact ⟨x, ⟨SSet.Edge.id x⟩, nonempty_edge_of_π₀_mk_eq K h⟩

/-- The constant diagram on the interval `Δ[1]` has an arrow from the vertex `0` to the vertex
`1`, although the two vertices are different: the fibre is a homotopy fibre. -/
theorem nonempty_obj_homSpace_const_stdSimplex_one (n : ℕ) :
    Nonempty (homSpace (n := n)
      ((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.obj₀Equiv.symm 0) (SSet.stdSimplex.obj₀Equiv.symm 1)).Obj :=
  (nonempty_obj_homSpace_const_iff n _ _ _).2
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0, (stdSimplex_nonempty_edge_iff 0 0).2 le_rfl,
      (stdSimplex_nonempty_edge_iff 0 1).2 (by decide)⟩

/-! ### The spaces of arrows in all levels and all simplicial degrees -/

section Levels

variable {n : ℕ} (A : Type u) [AddCommMonoid A]

/-- The space of arrows between two objects of the (n+1)-fold bar construction of a commutative
monoid `A`, the (n+1)-fold delooping of `A`, is the n-fold bar construction, as n-uple simplicial
spaces: in every level, in every simplicial degree, and compatibly with all the operators. -/
theorem nonempty_homSpace_bar_iso (x y : (bar (n + 1) A).Obj) :
    Nonempty ((bar (n + 1) A).homSpace x y ≅ bar n A) :=
  ⟨barHomIso A x y⟩

/-- In every simplicial degree, the level `(1, …, 1)` of the space of arrows of the (n+1)-fold
bar construction of `A` has as many simplices as `A` has elements: it is the discrete space
`A`. -/
theorem card_homSpace_bar_cube (x y : (bar (n + 1) A).Obj) (m : SimplexCategoryᵒᵖ) :
    Nat.card ((((bar (n + 1) A).homSpace x y).obj (op fun _ => ⦋1⦌)).obj m) = Nat.card A :=
  Nat.card_congr ((((barHomIso A x y).app (op fun _ => ⦋1⦌)).app m).toEquiv.trans
    (barSet.cubeEquiv A))

/-- In every simplicial degree, a level of the space of arrows of the (n+1)-fold bar construction
with an index `0` has exactly one simplex: it is a point. -/
theorem card_homSpace_bar_of_len_eq_zero (x y : (bar (n + 1) A).Obj)
    {K : Fin n → SimplexCategory} {i : Fin n} (h : (K i).len = 0) (m : SimplexCategoryᵒᵖ) :
    Nat.card ((((bar (n + 1) A).homSpace x y).obj (op K)).obj m) = 1 :=
  (Nat.card_congr ((((barHomIso A x y).app (op K)).app m).toEquiv.trans
    (barSet.equivPUnit A h))).trans Nat.card_unique

/-- The arrows of the double delooping of the cyclic group of order `3` form its delooping: the
level `(1)` of the space of arrows has exactly three vertices. -/
theorem card_homSpace_bar_two_zmod_three (x y : (bar 2 (ZMod 3)).Obj) :
    Nat.card ((((bar 2 (ZMod 3)).homSpace x y).obj (op fun _ => ⦋1⦌)) _⦋0⦌) = 3 :=
  (card_homSpace_bar_cube (n := 1) (ZMod 3) x y (op ⦋0⦌)).trans (Nat.card_zmod 3)

/-- The space of arrows between two objects of the (n+1)-fold bar construction, an (n+1)-fold
Segal space, is an n-fold Segal space. -/
theorem isNFoldSegal_homSpace_bar (x y : (bar (n + 1) A).Obj) :
    IsNFoldSegal ((bar (n + 1) A).homSpace x y) :=
  bar_homSpace_isNFoldSegal A x y

/-- Every level of the space of arrows of an (n+1)-uple simplicial space with discrete levels is
a discrete space: the level `K` of the arrows from `x` to `y` is the set of the elements of the
level `(1, K)` whose restrictions to the two ends of the first direction are the degenerate
images of `x` and of `y`. -/
theorem nonempty_homSpace_comp_discrete_obj_iso
    (S : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u) (x y : S.obj (op (zeroIndex (n + 1))))
    (K : Fin n → SimplexCategory) :
    Nonempty ((homSpace (S ⋙ discrete) x y).obj (op K) ≅
      discrete.obj {e : S.obj (op ((consFunctor n).obj (⦋1⦌, K))) //
        S.map ((consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 K) :
            ((⦋0⦌, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K))).op e =
          S.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op x ∧
        S.map ((consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 K) :
            ((⦋0⦌, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K))).op e =
          S.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op y}) := by
  let X : NUpleSimplicialSpace.{u} (n + 1) := S ⋙ discrete
  let F : discrete.obj (S.obj (op ((consFunctor n).obj (⦋1⦌, K)))) ⟶
      discrete.obj (S.obj (op ((consFunctor n).obj (⦋0⦌, K)))) ⊗
        discrete.obj (S.obj (op ((consFunctor n).obj (⦋0⦌, K)))) :=
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op K)
  let g : Δ[0] ⟶ discrete.obj (S.obj (op ((consFunctor n).obj (⦋0⦌, K)))) ⊗
      discrete.obj (S.obj (op ((consFunctor n).obj (⦋0⦌, K)))) :=
    (lift (X.objPoint x) (X.objPoint y)).app (op K)
  refine ⟨discreteFibreIso (discreteSpace.hasConstantPaths₂ _ _) F g ≪≫
    discrete.mapIso (Equiv.toIso (Equiv.subtypeEquivRight fun e => ?_))⟩
  exact Prod.ext_iff

/-- The space of arrows from `x` to `y` of a simplicial set `N` with discrete levels, viewed as
a 1-uple simplicial space, is the discrete space on the set of edges of `N` from `x` to `y`. -/
theorem nonempty_homSpace_discreteSpace_obj_iso (N : SSet.{u}) (x y : N _⦋0⦌)
    (K : Fin 0 → SimplexCategory) :
    Nonempty (((discreteSpace.obj N).homSpace x y).obj (op K) ≅ discrete.obj (N.Edge x y)) := by
  obtain rfl : K = zeroIndex 0 := funext fun i => i.elim0
  exact ⟨discreteFibreIso (discreteSpace.hasConstantPaths₂ _ _) (discreteSpace.endsMap N)
      (discreteSpace.endsPoint N x y) ≪≫
    discrete.mapIso (Equiv.toIso (discreteSpace.edgeEquivFibre N x y).symm)⟩

/-- The space of arrows from `x` to `y` of the nerve of a small category is the discrete space
on the set of morphisms from `x` to `y`. -/
theorem nonempty_homSpace_nerveSpace_obj_iso (C : Type u) [SmallCategory C] (x y : C)
    (K : Fin 0 → SimplexCategory) :
    Nonempty (((nerveSpace C).homSpace (nerveEquiv.symm x) (nerveEquiv.symm y)).obj (op K) ≅
      (SimplicialObject.const (Type u)).obj (x ⟶ y)) :=
  (nonempty_homSpace_discreteSpace_obj_iso (nerve C) (nerveEquiv.symm x) (nerveEquiv.symm y)
    K).map fun e => e ≪≫ discrete.mapIso (Equiv.toIso nerve.homEquiv)

end Levels

/-! ### The arrows of a constant diagram on a Kan complex are the paths -/

section Paths

/-- The space of paths from `x` to `y` in a simplicial set `K`, the homotopy fibre product of the
two points, has a point exactly when `K` has an edge from `x` to `y`. -/
theorem nonempty_pathSpace_iff (K : SSet.{u}) (x y : K _⦋0⦌) :
    Nonempty ((hoPullback (SSet.const x : Δ[0] ⟶ K) (SSet.const y : Δ[0] ⟶ K)) _⦋0⦌) ↔
      Nonempty (SSet.Edge x y) :=
  nonempty_hoPullback_const_const_iff x y

/-- Compatibility with extension. For a Kan complex `K`, viewed as the constant diagram in
`n + 1` directions, the space of arrows from `x` to `y` is the space of paths from `x` to `y` in
`K`: the map from the constant diagram on the space of paths, which sends a path `γ` to the arrow
made of the point `x`, the constant path at `x` and the path `γ`, is a weak homotopy equivalence
in every level. -/
theorem isWeakEquivalence_pathToHomSpaceConst_app_of_kanComplex (n : ℕ) (K : SSet.{u})
    [SSet.KanComplex K] (x y : K _⦋0⦌) (k : Fin n → SimplexCategory) :
    IsWeakEquivalence ((pathToHomSpaceConst n K x y).app (op k)) :=
  isWeakEquivalence_pathToHomSpaceConst_app n K x y (op k)

/-- The point under the arrow of a path from `x` to `y` is `x`. -/
theorem pathToHomSpaceConst_app_comp_fst (n : ℕ) (K : SSet.{u}) (x y : K _⦋0⦌)
    (k : Fin n → SimplexCategory) :
    (pathToHomSpaceConst n K x y).app (op k) ≫ hoPullback.fst _ _ = SSet.const x :=
  (pathToDiagonalFibre_fst (SSet.const x) (SSet.const y)).trans (SSet.comp_const _ _)

/-- The Kan condition is needed: on the interval `Δ[1]` the space of paths from the vertex `1`
to the vertex `0` is empty, but there is an arrow from `1` to `0` in the constant diagram, the
vertex `0` with its edges to `1` and to `0`; so the comparison map is not a weak homotopy
equivalence. -/
theorem not_isWeakEquivalence_pathToHomSpaceConst_app_stdSimplex_one (n : ℕ) :
    ¬ IsWeakEquivalence ((pathToHomSpaceConst n (Δ[1] : SSet.{u})
      (SSet.stdSimplex.obj₀Equiv.symm 1) (SSet.stdSimplex.obj₀Equiv.symm 0)).app
        (op (zeroIndex n))) := by
  intro h
  obtain ⟨u⟩ := (nonempty_obj_homSpace_const_iff n (Δ[1] : SSet.{u})
    (SSet.stdSimplex.obj₀Equiv.symm 1) (SSet.stdSimplex.obj₀Equiv.symm 0)).2
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0, (stdSimplex_nonempty_edge_iff 0 1).2 (by decide),
      (stdSimplex_nonempty_edge_iff 0 0).2 le_rfl⟩
  obtain ⟨c, -⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk u)
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  exact absurd ((stdSimplex_nonempty_edge_iff 1 0).1
    ((nonempty_hoPullback_const_const_iff _ _).1 ⟨p⟩)) (by decide)

end Paths

/-! ### The arrows of a fold Segal space -/

/-- The arrows between two objects of an (n+1)-fold Segal space form an n-fold Segal space: the
space of arrows is the one that Definitions 2.11 and 2.17 of the source assign to a pair of
objects. Its levels are Kan complexes, it satisfies the Segal condition in each of its `n`
directions and it is essentially constant behind an index `0`. -/
theorem isNFoldSegal_homSpace {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) (x y : X.Obj) : IsNFoldSegal (X.homSpace x y) :=
  hX.homSpace x y

/-- Remark 2.18 of the source: the arrows between two objects of an m-hybrid (n+1)-fold Segal
space form an (m-1)-hybrid n-fold Segal space. Its first `m - 1` places are discrete and the
others are complete: both conditions pass to the levelwise homotopy fibres. For `m = 0`, the
arrows of a complete (n+1)-fold Segal space form a complete n-fold Segal space. -/
theorem isHybrid_sub_one_homSpace {n m : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsHybrid m X) (x y : X.Obj) : IsHybrid (m - 1) (X.homSpace x y) :=
  h.homSpace x y

/-- The arrows between two objects of a complete (n+1)-fold Segal space form a complete n-fold
Segal space. -/
theorem isCompleteNFoldSegal_homSpace {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) (x y : X.Obj) : IsCompleteNFoldSegal (X.homSpace x y) :=
  have h' : IsHybrid 0 (X.homSpace x y) :=
    IsHybrid.homSpace (m := 0) ⟨h.1, h.2.1, fun i _ => h.2.2 i, fun j hj => absurd hj (by omega)⟩
      x y
  ⟨h'.1, h'.2.1, fun i => h'.2.2.1 i (Nat.zero_le _)⟩

/-! ### The spaces of arrows are homotopy fibres -/

/-- Every level of an (n+1)-fold Segal space and every level of its spaces of arrows is a Kan
complex: on the source's domain the path-space model is applied to Kan complexes only. -/
theorem kanComplex_levels_of_isNFoldSegal {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) (x y : X.Obj) :
    (∀ M, SSet.KanComplex (X.obj M)) ∧ ∀ K, SSet.KanComplex ((X.homSpace x y).obj K) :=
  ⟨fun M => hX.1.kanComplex_obj 0 M.unop,
    kanComplex_homSpace_obj (fun M => hX.1.kanComplex_obj 0 M.unop) x y⟩

/-- Homotopy invariance on the source's domain: a map of (n+1)-fold Segal spaces that is a weak
homotopy equivalence at every level induces such maps on all spaces of arrows. -/
theorem isWeakEquivalence_homSpaceMap_app_of_isNFoldSegal {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y)
    (f : X ⟶ Y) (hf : ∀ M, IsWeakEquivalence (f.app M)) (x y : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((homSpaceMap f x y).app K) :=
  isWeakEquivalence_homSpaceMapOfEq_app f (x := x) (x' := y) rfl rfl
    (fun M => hX.1.kanComplex_obj 0 M.unop) (fun M => hY.1.kanComplex_obj 0 M.unop) hf K

open SSet.modelCategoryQuillen in
/-- At a level where the end point map `X_{1, k} ⟶ X_{0, k} × X_{0, k}` is a Kan fibration, as
it is in a Reedy fibrant Segal space, the strict fibre over the images of `x` and `y` maps
into the space of arrows by a weak homotopy equivalence: the constant paths. -/
theorem exists_isWeakEquivalence_strictFibre_homSpace {n : ℕ}
    (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ)
    [HomotopicalAlgebra.Fibration
      ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K)] :
    ∃ w : Limits.pullback
        ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K)
        ((lift (X.objPoint x) (X.objPoint y)).app K) ⟶ (X.homSpace x y).obj K,
      IsWeakEquivalence w :=
  ⟨hoPullback.lift Limits.pullback.condition,
    isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback _ _)⟩

end HigherCat
