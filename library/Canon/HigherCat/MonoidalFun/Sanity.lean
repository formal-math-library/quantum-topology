import Canon.HigherCat.MonoidalFun
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.CoherentNat.Sanity
import Canon.HigherCat.EssentiallyConstant
import Canon.HigherCat.Gamma.Witnesses.VectGamma
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.UnderlyingGroupoid
import Canon.Lemmas.Checks.FunctorSpace.Complete
import Canon.Lemmas.Checks.HigherCatDuals.Core
import Canon.Lemmas.HigherCat.CoherentDiscrete
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.GammaMonoidFunctor
import Canon.Lemmas.HigherCat.GlobularYoneda
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.PiComponents
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.FurtherNotions.FramedPoints.Theory
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Tests for the space of symmetric monoidal functors and its evaluation maps

* Evaluation at an object is evaluation at a cell of the multi-index `(0, …, 0)`, and the object
  of a natural transformation `F` evaluates at a cell `p` to `F p`.  Evaluation at a cell is
  natural in the target and in the source of the symmetric monoidal functors.
* The evaluation functor: its component at every multi-index evaluates a cell of functors at the
  degenerate cell of the object, on the cells of natural transformations it gives their values,
  on identity cells it is the evaluation at a degenerate cell, and its components are natural up
  to homotopy; on the identity cells it is, up to homotopy, the evaluation on objects followed by
  the degeneracy of the target, which is how it passes through the underlying ∞-groupoid of the
  target when the space of functors is essentially constant.  The universal family restricts
  along every simplex to the family of that simplex.
* Into a target with only constant paths, evaluation is strictly compatible with the maps of
  Segal's category.
* For the `Γ`-objects of two commutative monoids `M` and `N`, the symmetric monoidal categories
  with only identity morphisms that they are: every symmetric monoidal functor evaluates to an
  additive map that sends `0` to `0`, every homomorphism of monoids is the evaluation of a
  symmetric monoidal functor, and the map `a ↦ a + 1` of the natural numbers is not; the
  evaluation depends on the object of `A⟨1⟩`, also when `A⟨0⟩` has a single object.
* There is no symmetric monoidal functor from a source with an object to a target without
  objects.
* For the `Γ`-object corepresented by `⟨1⟩`, which presents the free symmetric monoidal
  ∞-groupoid on one object, evaluation at the generating object is a weak homotopy equivalence
  from the space of symmetric monoidal functors to the space of objects of the target, for
  every target, discrete or not: the homotopy coherent Yoneda lemma for `Γ`-objects.  With one
  direction the evaluation functor is such an equivalence on the cells of every multi-index:
  level by level, the simplicial space of symmetric monoidal functors is the target.  With any
  number of directions it is such an equivalence on the cells of the multi-indices
  `(k₁, 0, …, 0)`, whose walking cells are the represented simplices.
* For the nerve of the natural numbers as a symmetric monoidal poset, the inequality `0 ≤ a` is
  a natural transformation from the zero functor to the identity functor: a cell of the
  multi-index `(1)` of the space of symmetric monoidal functors whose two faces differ, so that
  this n-uple simplicial space is not essentially constant.
* The n-uple simplicial space of symmetric monoidal functors is constant in the directions after
  a `0`, by isomorphisms and for all sources and targets: the globular half of the n-fold Segal
  condition.  This comes from the walking cells, which over an object in one direction are
  collapsed in the later directions; with one direction they are the represented simplices.
* The walking cell of a multi-index `k` is forced: it is constant in the directions after a
  `0` and initial with that property among the n-uple simplicial sets with a cell of
  multi-index `k`, and any n-uple simplicial set with this universal property is isomorphic
  to it; the represented n-uple simplicial sets are not constant after a `0`.  Into a target
  with discrete values that are constant after a `0`, evaluation at the generating object of
  the free `Γ`-object is an isomorphism on the cells of every multi-index.
* The walking cells lose nothing up to weak equivalence either: for every number of directions
  and every multi-index, evaluation at the generating object of the free `Γ`-object is a weak
  equivalence into every levelwise Kan target that is essentially constant in the directions
  after a `0`, in particular into every symmetric monoidal complete n-fold Segal space, and then
  the n-uple simplicial space of functors is itself a complete n-fold Segal space.
* The walking cell of the multi-index `(1, 1)` is the free 2-cell: its two parallel arrows are
  different cells, its source and its target are different cells, and over its source the second
  direction is collapsed to one cell.  Accordingly a 2-cell between symmetric monoidal functors
  has a source arrow and a target arrow that can differ, and the evaluation functor tells them
  apart: over an arrow in the first direction the functor space is not constant in the second.
* Into the `Γ`-object constant at the contractible groupoid on two objects there is a symmetric
  monoidal functor, out of the `Γ`-object corepresented by `⟨1⟩`, that is not strict: it is the
  object of no natural transformation, as it preserves the unit only up to a path.
* The evaluation functor on objects takes these values: it is a weak homotopy equivalence
  at the generating object of the free `Γ`-object, it is additive in the object between
  commutative monoids, it returns `a` on the identity functor, and `a ↦ a + 1` is not among
  its values.
* Evaluation is pinned down by naturality: a family of maps from the spaces of objects of the
  functors out of the free `Γ`-object that is natural in the target is evaluation at the
  generator or at the unit.
* Into a symmetric monoidal complete n-fold Segal space the symmetric monoidal functors form a
  complete n-fold Segal space, a model of an (∞,n)-category, for every source.
* When these functors form an ∞-groupoid, the evaluation functor factors through the underlying
  ∞-groupoid of the target, by a functor that is unique up to a path.  On objects this functor is
  the evaluation on objects, and it is an equivalence exactly when that map is a weak homotopy
  equivalence.
* For the framed bordism category and its point `∗` this is the functor `Z ↦ Z(∗)` of the cobordism
  hypothesis.  In dimension three every element of an abelian group is a value `Z(∗)`.
* For the classification diagrams of the symmetric monoidal categories of finite-dimensional and
  of all vector spaces, the inclusion is a symmetric monoidal functor that evaluates at a vector
  space to that vector space.
* For two commutative monoids both `Γ`-objects are symmetric monoidal complete n-fold Segal
  spaces, and the n-uple simplicial space of functors between them is a complete n-fold Segal
  space, all of whose cells are degenerate, with exactly one object for every homomorphism.
* Into a symmetric monoidal target, whose Segal maps are weak homotopy equivalences, every
  homotopy coherent map of `Γ`-objects preserves the unit and the product up to paths, on the
  cells of every multi-index: its value at a unit lies in the path component of the units, and
  its value at the product of a pair lies in the path component of the product of every pair
  whose two components lie in the path components of its values at the two components.  Both
  rest on the naturality up to a path of the values along the maps of Segal's category, which
  holds for all sources and targets.
-/

namespace HigherCat

namespace MonoidalFunSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {n : ℕ}

/-! ### Evaluation -/

/-- Evaluation at an object is evaluation at a cell of the multi-index `(0, …, 0)`. -/
theorem evalObj_eq_evalAt {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : (A.obj (1 : ℕ)).Obj) :
    symmMonoidalFun.evalObj B p = symmMonoidalFun.evalAt B (op (zeroIndex n)) p :=
  symmMonoidalFun.evalObj_eq B p

/-- The object of a natural transformation `F` evaluates at a cell `p` of any multi-index to
`F p`. -/
theorem evalAt_ofNatTrans {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt B k p).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      ((F.app (1 : ℕ)).app k).app (op ⦋0⦌) p :=
  coherentNat.evalAt_ofNatTrans _ _ _

/-- The object of a natural transformation `F` evaluates at an object `p` to `F p`. -/
theorem evalObj_ofNatTrans {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B)
    (p : (A.obj (1 : ℕ)).Obj) :
    (symmMonoidalFun.evalObj B p).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) p := by
  rw [symmMonoidalFun.evalObj_eq]
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-- The identity functor evaluates at a cell to that cell. -/
theorem evalAt_ofNatTrans_id (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt A k p).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 A)) = p :=
  coherentNat.evalAt_ofNatTrans _ _ _

/-- There is no symmetric monoidal functor from a source with an object to a target without
objects. -/
theorem isEmpty_obj_of_isEmpty {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (p : (A.obj (1 : ℕ)).Obj) [h : IsEmpty (B.obj (1 : ℕ)).Obj] :
    IsEmpty (symmMonoidalFun A B).Obj :=
  ⟨fun Z => h.false ((symmMonoidalFun.evalObj B p).app (op ⦋0⦌) Z)⟩

/-- Evaluation is natural in the target: for a natural transformation `G` from `B` to `B'`,
composing the symmetric monoidal functors with `G` and evaluating at a cell `p` is evaluating at
`p` and applying the component of `G` at `⟨1⟩` and the multi-index of `p`. -/
theorem postcomp_evalAt {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (G : B ⟶ B')
    (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (coherentNat.postcomp _ (Functor.uncurry.map G) :
        (symmMonoidalFun A B).core ⟶ (symmMonoidalFun A B').core) ≫
      symmMonoidalFun.evalAt B' k p = symmMonoidalFun.evalAt B k p ≫ (G.app (1 : ℕ)).app k :=
  coherentNat.postcomp_evalAt _ _ _

/-- Evaluation is natural in the source: for a natural transformation `α` from `A'` to `A`,
restricting the symmetric monoidal functors along `α` and evaluating at a cell `p` of `A'⟨1⟩` is
evaluating at the image of `p` under `α`. -/
theorem precomp_evalAt {A A' B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (α : A' ⟶ A)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A'.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (coherentNat.precomp (Functor.uncurry.map α ▷ _) _ :
        (symmMonoidalFun A B).core ⟶ (symmMonoidalFun A' B).core) ≫
      symmMonoidalFun.evalAt B k p =
        symmMonoidalFun.evalAt B k (((α.app (1 : ℕ)).app k).app (op ⦋0⦌) p) :=
  coherentNat.precomp_evalAt _ _ _

/-! ### The evaluation functor -/

section Universal

variable {D : Type} [SmallCategory D]

/-- The universal family restricts along the map `Δ[q] ⟶ coherentNat F G` of a simplex `φ` to
the family `φ`. -/
theorem universal_comap_yonedaEquiv_symm {F G : D ⥤ SSet.{u}} {q : SimplexCategory}
    (φ : (coherentNat F G).obj (op q)) :
    (coherentNat.universal F G).comap (SSet.yonedaEquiv.symm φ) = φ.1 := by
  funext m σ
  ext q' ⟨a, t, s⟩
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  have h := SSet.yonedaEquiv_symm_app_objEquiv_symm φ f
  refine (congrArg (fun ψ : (coherentNat F G).obj q' =>
    (ψ.1 m σ).app q' ⟨a, t, SSet.stdSimplex.objEquiv.symm (𝟙 q'.unop)⟩) h).trans ?_
  exact congrArg (fun s => (φ.1 m σ).app q' ⟨a, t, SSet.stdSimplex.objEquiv.symm s⟩)
    (Category.id_comp f)

/-- The components of a homotopy coherent natural transformation `φ` are natural up to homotopy:
for an arrow `f : d ⟶ d'` there is a homotopy from the component at `d` followed by `G(f)` to
`F(f)` followed by the component at `d'`. -/
theorem component_homotopy {F G : D ⥤ SSet.{u}} (φ : (coherentNat F G) _⦋0⦌) {d d' : D}
    (f : d ⟶ d') :
    ∃ H : F.obj d ⊗ Δ[1] ⟶ G.obj d',
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H =
        coherentNat.component φ d ≫ G.map f ∧
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H =
        F.map f ≫ coherentNat.component φ d' := by
  have hc : ∀ i : Fin 2, (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : F.obj d ⟶ Δ[0]) ≫
      SSet.stdSimplex.δ i = SSet.const (SSet.stdSimplex.obj₀Equiv.symm (i.succAbove 0)) :=
    fun i => (SSet.const_comp _ _).trans (congrArg SSet.const
      (SSet.stdSimplex.obj₀Equiv.injective (by fin_cases i <;> rfl)))
  have e : ∀ i : Fin 2,
      lift (𝟙 (F.obj d)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (i.succAbove 0))) ≫
        F.obj d ◁ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
        lift (𝟙 _) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫
            F.obj d ◁ (SSet.stdSimplex.δ i ▷ Δ[0]) := by
    intro i
    ext q x
    · rfl
    · exact (congrArg (fun g : F.obj d ⟶ Δ[1] => g.app q x) (hc i)).symm
  refine ⟨F.obj d ◁ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
    φ.1 1 (ComposableArrows.mk₁ f), ?_, ?_⟩
  · have h := CoherentNatSanity.edge_source φ f
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.1 1 (ComposableArrows.mk₁ f))
      (e 1))).trans ((Category.assoc _ _ _).trans ((congrArg (fun g => lift (𝟙 (F.obj d))
        (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫ g) h).trans
            (Category.assoc _ _ _).symm))
  · have h := CoherentNatSanity.edge_target φ f
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.1 1 (ComposableArrows.mk₁ f))
      (e 0))).trans ((Category.assoc _ _ _).trans ((congrArg (fun g => lift (𝟙 (F.obj d))
        (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫ g) h).trans ?_))
    ext q x
    rfl

/-- The component at `d` of a homotopy coherent natural transformation `φ` takes at a vertex `x`
of `F(d)` the value at `φ` of the evaluation at `d` and `x`. -/
theorem component_app_eq_evalAt_app {F G : D ⥤ SSet.{u}} (φ : (coherentNat F G) _⦋0⦌) (d : D)
    (x : F.obj d _⦋0⦌) :
    (coherentNat.component φ d).app (op ⦋0⦌) x = (coherentNat.evalAt d x).app (op ⦋0⦌) φ := by
  refine congrArg (fun a => (φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌) a) ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change x = (SSet.const (X := Δ[0]) x).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    simp
  · exact SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
  · exact SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))

/-- The two vertices of the simplex `Δ[1]` lie in one path component. -/
theorem π₀_mk_stdSimplex_one :
    SSet.π₀.mk (X := (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  have h := π₀_mk_vertex_eq (K := (Δ[1] : SSet.{u})) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) 0 1
  have e : ∀ i : Fin 2,
      vertex (K := (Δ[1] : SSet.{u})) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) i =
        SSet.stdSimplex.obj₀Equiv.symm i := fun i =>
    SSet.stdSimplex.obj₀Equiv.injective (by fin_cases i <;> rfl)
  rwa [e 0, e 1] at h

/-- The values of a homotopy coherent natural transformation `φ` are natural up to a path: for
an arrow `g : d ⟶ d'` and a vertex `x` of `F(d)`, the value of `φ` at the image of `x` under
`F(g)` lies in the path component of the image under `G(g)` of the value of `φ` at `x`. -/
theorem π₀_mk_evalAt_map {F G : D ⥤ SSet.{u}} (φ : (coherentNat F G) _⦋0⦌) {d d' : D}
    (g : d ⟶ d') (x : F.obj d _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.evalAt (G := G) d' ((F.map g).app _ x)).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((G.map g).app _ ((coherentNat.evalAt d x).app (op ⦋0⦌) φ)) := by
  obtain ⟨H, h₀, h₁⟩ := component_homotopy φ g
  let E : Δ[1] ⟶ G.obj d' := lift (SSet.const x) (𝟙 _) ≫ H
  have e : ∀ i : Fin 2, E.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
      (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H).app (op ⦋0⦌) x := by
    intro i
    refine congrArg (fun a => H.app (op ⦋0⦌) a) (Prod.ext ?_ ?_)
    · change (SSet.const (X := Δ[1]) x).app (op ⦋0⦌) _ = x
      simp
    · refine Eq.symm ?_
      change (SSet.const (X := F.obj d) (SSet.stdSimplex.obj₀Equiv.symm i)).app (op ⦋0⦌) x =
        SSet.stdSimplex.obj₀Equiv.symm i
      simp
  have h := congrArg (SSet.mapπ₀ E) π₀_mk_stdSimplex_one
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, e 0, e 1, h₀, h₁] at h
  rw [← component_app_eq_evalAt_app, ← component_app_eq_evalAt_app]
  exact h.symm

end Universal

/-- The component of the evaluation functor at a multi-index `k` is the evaluation of homotopy
coherent transformations at the object `(⟨1⟩, k)` and the degenerate cell of `p` of multi-index
`k` paired with the cell of the identity of `k` of the walking cell. -/
theorem component_eval {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : (A.obj (1 : ℕ)).Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    coherentNat.component (symmMonoidalFun.eval B p) k =
      coherentNat.evalAt (F := Functor.uncurry.obj A ⊗
          (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
            (NUpleSimplicialSpace.cell.{u} n).obj k.unop))
        (G := Functor.uncurry.obj B) (((1 : ℕ), k) : SegalGamma × _)
        (symmMonoidalFun.evalVertex A p k) := by
  refine Eq.trans ?_ (coherentNat.universal_evalAt (F := Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj k.unop))
    (G := Functor.uncurry.obj B) (((1 : ℕ), k) : SegalGamma × _)
    (symmMonoidalFun.evalVertex A p k))
  ext q Z
  rfl

/-- On the cell of multi-index `k` given by a natural transformation `F`, the identity cell of
the functor `F`, the evaluation functor at `p` takes as value the image under `F` of the
degenerate cell of `p` of multi-index `k`. -/
theorem component_eval_ofNatTrans {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B)
    (p : (A.obj (1 : ℕ)).Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (coherentNat.component (symmMonoidalFun.eval B p) k).app (op ⦋0⦌)
        (coherentNat.ofNatTrans (fst _ _ ≫ Functor.uncurry.map F)) =
      ((F.app (1 : ℕ)).app k).app (op ⦋0⦌)
        (((A.obj (1 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) p) := by
  rw [component_eval]
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-- On identity cells the evaluation functor is the evaluation at a degenerate cell: the
degeneracy map of the space of symmetric monoidal functors to the multi-index `k`, followed by
the component of the evaluation functor at `k`, is the evaluation at the degenerate cell of `p`
of multi-index `k`. -/
theorem map_toZero_component_eval {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : (A.obj (1 : ℕ)).Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (symmMonoidalFun A B).map (toZero k.unop).op ≫
        coherentNat.component (symmMonoidalFun.eval B p) k =
      symmMonoidalFun.evalAt B k (((A.obj (1 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) p) := by
  rw [component_eval]
  refine (coherentNat.precomp_evalAt _ _ _).trans ?_
  unfold symmMonoidalFun.evalAt coherentHom.evalAt
  congr 1

/-- The evaluation functor is natural up to homotopy: for a morphism `f : k ⟶ k'` of
multi-indices there is a homotopy from its component at `k` followed by the map of `B⟨1⟩` along
`f` to the map of the space of symmetric monoidal functors along `f` followed by its component
at `k'`. -/
theorem component_eval_homotopy {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : (A.obj (1 : ℕ)).Obj)
    {k k' : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    ∃ H : (symmMonoidalFun A B).obj k ⊗ Δ[1] ⟶ (B.obj (1 : ℕ)).obj k',
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H =
        coherentNat.component (symmMonoidalFun.eval B p) k ≫ (B.obj (1 : ℕ)).map f ∧
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H =
        (symmMonoidalFun A B).map f ≫ coherentNat.component (symmMonoidalFun.eval B p) k' :=
  component_homotopy (symmMonoidalFun.eval B p) f

/-- The evaluation functor on the identity cells, up to homotopy: for a multi-index `k`, the
evaluation on objects followed by the degeneracy map of `B⟨1⟩` to the level `k` is homotopic to
the degeneracy map of the space of symmetric monoidal functors to the level `k` followed by the
component at `k` of the evaluation functor.  When the n-uple simplicial space of symmetric
monoidal functors is essentially constant, its degeneracy maps being weak homotopy equivalences,
the evaluation functor is thus given, up to homotopy, by the evaluation on objects with values
in the degenerate cells of `B⟨1⟩`, the cells of its underlying ∞-groupoid. -/
theorem evalObj_map_toZero_homotopy {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : (A.obj (1 : ℕ)).Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ H : (symmMonoidalFun A B).core ⊗ Δ[1] ⟶ (B.obj (1 : ℕ)).obj k,
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H =
        symmMonoidalFun.evalObj B p ≫ (B.obj (1 : ℕ)).map (toZero k.unop).op ∧
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H =
        (symmMonoidalFun A B).map (toZero k.unop).op ≫
          coherentNat.component (symmMonoidalFun.eval B p) k :=
  component_eval_homotopy B p (toZero k.unop).op

/-! ### The (∞,n)-category of functors and the underlying ∞-groupoid of the target -/

/-- **The symmetric monoidal functors form an (∞,n)-category.**  Into a symmetric monoidal complete
n-fold Segal space they form a complete n-fold Segal space, whatever the source. -/
theorem isCompleteNFoldSegal_symmMonoidalFun (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hB : IsSymmetricMonoidalComplete B) :
    IsCompleteNFoldSegal (symmMonoidalFun A B) :=
  Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun A hB.2

/-- Homotopy coherent natural transformations joined by a path have homotopic components. -/
theorem homotopyClass_component_eq {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}
    {φ ψ : coherentNat F G _⦋0⦌} (h : SSet.π₀.mk φ = SSet.π₀.mk ψ) (d : D) :
    HomotopyClass.mk (coherentNat.component φ d) =
      HomotopyClass.mk (coherentNat.component ψ d) := by
  refine congrArg (SSet.π₀.lift (fun χ : coherentNat F G _⦋0⦌ =>
    HomotopyClass.mk (coherentNat.component χ d)) fun χ χ' e => ?_) h
  have hi (i : Fin 2) : SSet.const (SSet.stdSimplex.obj₀Equiv.symm (i.succAbove 0)) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : F.obj d ⟶ Δ[0]) ≫ SSet.stdSimplex.δ i :=
    ((SSet.const_comp _ _).trans (congrArg SSet.const
      (SSet.stdSimplex.obj₀Equiv.injective (by fin_cases i <;> rfl)))).symm
  let H : F.obj d ⊗ Δ[1] ⟶ G.obj d :=
    F.obj d ◁ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      e.edge.1 0 (ComposableArrows.mk₀ d)
  have hH (i : Fin 2) :
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (i.succAbove 0))) ≫ H =
        coherentNat.component ((coherentNat F G).δ i e.edge) d := by
    rw [hi]
    ext q x
    rfl
  exact HomotopyClass.mk_eq_of_homotopy
    { h := H
      h₀ := (hH 1).trans (congrArg (coherentNat.component · d) e.src_eq)
      h₁ := (hH 0).trans (congrArg (coherentNat.component · d) e.tgt_eq)
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        exact hx.elim }

section Groupoid

open NUpleSimplicialSpace (underlyingGroupoid)

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {p : (A.obj (1 : ℕ)).Obj}

/-- **Evaluation factors through the underlying ∞-groupoid.**  When the symmetric monoidal functors
to a symmetric monoidal complete n-fold Segal space `B` form an ∞-groupoid, there is up to a path
exactly one functor from it to the underlying ∞-groupoid of `B⟨1⟩` whose composite with the
inclusion is the evaluation functor. -/
theorem existsUnique_postcomp_eq_eval (hB : IsSymmetricMonoidalComplete B)
    (h : IsEssentiallyConstant (symmMonoidalFun A B)) (p : (A.obj (1 : ℕ)).Obj) :
    ∃! c : SSet.π₀ (coherentNat (symmMonoidalFun A B) (underlyingGroupoid (B.obj (1 : ℕ))).left),
      SSet.mapπ₀ (coherentNat.postcomp _ (underlyingGroupoid (B.obj (1 : ℕ))).hom) c =
        SSet.π₀.mk (symmMonoidalFun.eval B p) :=
  (Checks.HigherCatDuals.isWeakEquivalence_postcomp_coreInclusion _ (B.obj (1 : ℕ)) h
    fun k => (hB.2 _).2.1 k.unop).bijective_mapπ₀.existsUnique _

/-- A functor `φ` to the underlying ∞-groupoid of `B⟨1⟩` through which the evaluation functor
factors is on objects the map `evalObj`, up to homotopy. -/
theorem homotopyClass_component_eq_evalObj
    {φ : coherentNat (symmMonoidalFun A B) (underlyingGroupoid (B.obj (1 : ℕ))).left _⦋0⦌}
    (hφ : SSet.π₀.mk ((coherentNat.postcomp _ (underlyingGroupoid (B.obj (1 : ℕ))).hom).app _ φ) =
      SSet.π₀.mk (symmMonoidalFun.eval B p)) :
    HomotopyClass.mk (coherentNat.component φ (op (zeroIndex n))) =
      HomotopyClass.mk (symmMonoidalFun.evalObj B p) := by
  refine Eq.trans (congrArg HomotopyClass.mk ?_) (homotopyClass_component_eq hφ _)
  have e : (underlyingGroupoid (B.obj (1 : ℕ))).hom.app (op (zeroIndex n)) = 𝟙 _ :=
    (congrArg (B.obj (1 : ℕ)).map (Quiver.Hom.unop_inj (funext fun _ =>
      SimplexCategory.isTerminalZero.hom_ext _ _))).trans ((B.obj (1 : ℕ)).map_id _)
  exact ((congrArg (coherentNat.component φ _ ≫ ·) e).trans (Category.comp_id _)).symm

/-- **Whether evaluation is an equivalence is decided on objects.**  When the symmetric monoidal
functors form an ∞-groupoid, a functor `φ` to the underlying ∞-groupoid of `B⟨1⟩` through which the
evaluation functor factors is a weak homotopy equivalence at a multi-index exactly when the map
`evalObj` of spaces of objects is one. -/
theorem isWeakEquivalence_component_iff_evalObj (h : IsEssentiallyConstant (symmMonoidalFun A B))
    {φ : coherentNat (symmMonoidalFun A B) (underlyingGroupoid (B.obj (1 : ℕ))).left _⦋0⦌}
    (hφ : SSet.π₀.mk ((coherentNat.postcomp _ (underlyingGroupoid (B.obj (1 : ℕ))).hom).app _ φ) =
      SSet.π₀.mk (symmMonoidalFun.eval B p)) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (coherentNat.component φ k) ↔
      IsWeakEquivalence (symmMonoidalFun.evalObj B p) := by
  obtain ⟨H, h₀, h₁⟩ := component_homotopy φ (toZero k.unop).op
  have e : HomotopyClass.mk ((symmMonoidalFun A B).map (toZero k.unop).op ≫
      coherentNat.component φ k) = HomotopyClass.mk (symmMonoidalFun.evalObj B p) :=
    (HomotopyClass.mk_eq_of_homotopy
      { h := H
        h₀ := h₀.trans (Category.comp_id _)
        h₁ := h₁
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          exact hx.elim }).symm.trans (homotopyClass_component_eq_evalObj hφ)
  exact ⟨fun hk => ((h k.unop).comp hk).of_homotopyClass_eq e,
    fun h₀ => (h k.unop).of_comp_left (h₀.of_homotopyClass_eq e.symm)⟩

end Groupoid

/-! ### The framed bordism category and its point -/

section Framed

open HigherBord NUpleSimplicialSpace

/-- **The evaluation functor of the cobordism hypothesis.**  The source is the framed bordism
category and the object is its point `∗` with the standard framing.  When the field theories with
values in a symmetric monoidal complete n-fold Segal space `C` form an ∞-groupoid, `Z ↦ Z(∗)` is a
functor `φ` from it to the underlying ∞-groupoid of `C`, and `φ` is an equivalence exactly when the
map `PBordFrGamma.evalPoint` of spaces of objects is one. -/
theorem exists_factor_evalPoint (n : ℕ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsSymmetricMonoidalComplete C)
    (h : IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C)) :
    ∃ φ : coherentNat (symmMonoidalFun (PBordFrGamma n n) C)
        (underlyingGroupoid (C.obj (1 : ℕ))).left _⦋0⦌,
      SSet.π₀.mk ((coherentNat.postcomp _ (underlyingGroupoid (C.obj (1 : ℕ))).hom).app _ φ) =
          SSet.π₀.mk (symmMonoidalFun.eval C (PBordFrGamma.point n)) ∧
        ∀ k, IsWeakEquivalence (coherentNat.component φ k) ↔
          IsWeakEquivalence (PBordFrGamma.evalPoint n C) := by
  obtain ⟨c, hc, -⟩ := existsUnique_postcomp_eq_eval hC h (PBordFrGamma.point n)
  obtain ⟨φ, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨φ, hc, isWeakEquivalence_component_iff_evalObj h hc⟩

/-- Every element `a` of an abelian group is the value `Z(∗)` of a framed field theory of dimension
three with values in that group, the theory that sends a bordism to `a` times its signed number of
points. -/
theorem exists_component_eval_point_eq {M : Type} [AddCommGroup M] (a : M) :
    ∃ Z : (symmMonoidalFun (PBordFrGamma 3 3) ((gammaConst 3).obj (AddCommMonCat.of M))).Obj,
      gammaConst.toElement ((coherentNat.component
        (symmMonoidalFun.eval ((gammaConst 3).obj (AddCommMonCat.of M)) (PBordFrGamma.point 3))
          (op (zeroIndex 3))).app (op ⦋0⦌) Z) = a := by
  refine ⟨symmMonoidalFun.ofNatTrans (pointCountGamma ≫
    (gammaConst 3).map (AddCommMonCat.ofHom (zmultiplesHom M a))), ?_⟩
  refine (congrArg gammaConst.toElement (evalObj_ofNatTrans _ _)).trans ?_
  have h := pointCountGamma_signedPoint 1
  rw [show PBordFrGamma.signedPoint 3 1 = PBordFrGamma.point 3 from
    (congrArg (fun g => StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) g)
      (PBordFrGamma.point 3)) (Units.ext (by simp [firstSignMatrix]))).trans
        (StableStrTuple.reframe_one (PBordFrGamma.point 3))] at h
  exact (congrArg (fun x => zmultiplesHom M a (gammaConst.toElement x)) h).trans (one_zsmul a)

end Framed

/-! ### Compatibility with the maps of Segal's category -/

/-- The evaluation of the homotopy coherent maps of `Γ`-objects at the vertices of the level `k`
of any value `A⟨m⟩` is strictly natural along a map `γ : ⟨m⟩ ⟶ ⟨m'⟩` of Segal's category when
the level `k` of `B⟨m'⟩` has only constant paths. -/
theorem coherentHom_evalAt_map {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {m m' : SegalGamma}
    (γ : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ)
    (hB : HasConstantPaths ((B.obj m').obj k)) (x : ((A.obj m).obj k) _⦋0⦌) :
    coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj B) ((m', k) : SegalGamma × _)
        (((A.map γ).app k).app _ x) =
      coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj B) ((m, k) : SegalGamma × _) x ≫
        (B.map γ).app k := by
  have h := coherentNat.evalAt_map
    (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    (G := Functor.uncurry.obj B) (d := ((m, k) : SegalGamma × _)) (d' := ((m', k) : SegalGamma × _))
    ((γ, 𝟙 k) : ((m, k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ (m', k)) hB
    ⟨x, ULift.up (Quot.mk _ (toZero k.unop))⟩
  have e2 : (Functor.uncurry.obj B).map
      ((γ, 𝟙 k) : ((m, k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ (m', k)) =
      (B.map γ).app k := by
    simp [Functor.uncurry]
  rw [e2] at h
  refine Eq.trans ?_ h
  unfold coherentHom.evalAt
  congr 1
  refine Prod.ext ?_ ?_
  · simp [Functor.uncurry]
    rfl
  · exact congrArg (fun f => ULift.up (Quot.mk _ f)) (Category.id_comp _).symm

/-- For a target whose level `k` at `⟨1⟩` has only constant paths, the value of a symmetric
monoidal functor `Z` at the image of a vertex `x` of the level `k` of `A⟨m⟩` under a map
`γ : ⟨m⟩ ⟶ ⟨1⟩` of Segal's category is the image under `γ` of the value of `Z` at `x`. -/
theorem evalAt_map_apply {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {m : SegalGamma}
    (γ : m ⟶ (1 : ℕ)) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (hB : HasConstantPaths ((B.obj (1 : ℕ)).obj k))
    (x : ((A.obj m).obj k) _⦋0⦌) (Z : (symmMonoidalFun A B).Obj) :
    (symmMonoidalFun.evalAt B k (((A.map γ).app k).app _ x)).app (op ⦋0⦌) Z =
      ((B.map γ).app k).app _
        ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj B)
          ((m, k) : SegalGamma × _) x).app (op ⦋0⦌) Z) :=
  congrArg (fun f => f.app (op ⦋0⦌) Z) (coherentHom_evalAt_map γ k hB x)

/-! ### Commutative monoids -/

section Monoid

variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]

/-- A symmetric monoidal functor between the `Γ`-objects of two commutative monoids is additive
on the cells of every multi-index. -/
theorem evalAt_add
    (Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (a b : M) :
    gammaConst.toElement ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of N)) k
        (gammaConst.ofElement n k (a + b))).app (op ⦋0⦌) Z) =
      gammaConst.toElement ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of N)) k
        (gammaConst.ofElement n k a)).app (op ⦋0⦌) Z) +
      gammaConst.toElement ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of N)) k
        (gammaConst.ofElement n k b)).app (op ⦋0⦌) Z) := by
  let x2 : ((((gammaConst n).obj (AddCommMonCat.of M)).obj (2 : ℕ)).obj k) _⦋0⦌ :=
    (![a, b] : Fin 2 → M)
  have key : ∀ γ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ), _ :=
    fun γ => evalAt_map_apply γ k (hasConstantPaths_discrete _) x2 Z
  have e : ∀ (β : Fin 2),
      gammaConst.toElement ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of N)) k
        (gammaConst.ofElement n k ((![a, b] : Fin 2 → M) β))).app (op ⦋0⦌) Z) =
      ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)))
          (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N)))
          (((2 : ℕ), k) : SegalGamma × _) x2).app (op ⦋0⦌) Z : Fin 2 → N) β :=
    fun β => (congrArg (fun p => gammaConst.toElement
        ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of N)) k p).app (op ⦋0⦌) Z))
        (gammaConst_map_segalMorphism 2 β x2 _ _).symm).trans
      ((congrArg gammaConst.toElement (key (SegalGamma.segalMorphism 2 β))).trans
        (congrFun (gammaConst_map_segalMorphism 2 β _ _ _) 0))
  have e2 := (congrArg (fun p => gammaConst.toElement
      ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of N)) k p).app (op ⦋0⦌) Z))
      (gammaConst_map_fold x2 _ _).symm).trans
    ((congrArg gammaConst.toElement (key SegalGamma.fold)).trans
      (congrFun (gammaConst_map_fold _ _ _) 0))
  exact e2.trans (congrArg₂ (· + ·) (e 0).symm (e 1).symm)

/-- A symmetric monoidal functor between the `Γ`-objects of two commutative monoids sends the
zero object to the zero object. -/
theorem evalObj_zero
    (Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj) :
    gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of N))
        (gammaConst.ofElement n (op (zeroIndex n)) (0 : M))).app (op ⦋0⦌) Z) = 0 := by
  let x0 : ((((gammaConst n).obj (AddCommMonCat.of M)).obj (0 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ :=
    (Fin.elim0 : Fin 0 → M)
  have key := evalAt_map_apply SegalGamma.fromZero (op (zeroIndex n))
    (hasConstantPaths_discrete _) x0 Z
  rw [symmMonoidalFun.evalObj_eq]
  exact (congrArg (fun p => gammaConst.toElement
      ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of N)) (op (zeroIndex n))
        p).app (op ⦋0⦌) Z))
      (gammaConst_map_fromZero x0 _ _).symm).trans
    ((congrArg gammaConst.toElement key).trans (congrFun (gammaConst_map_fromZero _ _ _) 0))

/-- A symmetric monoidal functor between the `Γ`-objects of two commutative monoids is additive
on objects. -/
theorem evalObj_add
    (Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj) (a b : M) :
    gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of N))
        (gammaConst.ofElement n (op (zeroIndex n)) (a + b))).app (op ⦋0⦌) Z) =
      gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of N))
        (gammaConst.ofElement n (op (zeroIndex n)) a)).app (op ⦋0⦌) Z) +
      gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of N))
        (gammaConst.ofElement n (op (zeroIndex n)) b)).app (op ⦋0⦌) Z) := by
  simp only [symmMonoidalFun.evalObj_eq]
  exact evalAt_add Z (op (zeroIndex n)) a b

/-- The identity functor of the `Γ`-object of a commutative monoid evaluates at the object `a`
to `a`. -/
theorem evalObj_id_gammaConst (a : M) :
    gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of M))
        (gammaConst.ofElement n (op (zeroIndex n)) a)).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans (𝟙 ((gammaConst n).obj (AddCommMonCat.of M))))) = a :=
  congrArg gammaConst.toElement (evalObj_ofNatTrans _ _)

/-- The identity functor of the `Γ`-object of a commutative monoid evaluates at the cell `a` of
any multi-index to `a`. -/
theorem evalAt_id_gammaConst (k : (Fin n → SimplexCategory)ᵒᵖ) (a : M) :
    gammaConst.toElement ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of M)) k
        (gammaConst.ofElement n k a)).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans (𝟙 ((gammaConst n).obj (AddCommMonCat.of M))))) = a :=
  congrArg gammaConst.toElement (evalAt_ofNatTrans _ _ _)

/-- Every homomorphism of commutative monoids is the evaluation on objects of a symmetric
monoidal functor between their `Γ`-objects. -/
theorem exists_evalObj_eq (f : M →+ N) :
    ∃ Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj,
      ∀ a : M, gammaConst.toElement
        ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of N))
          (gammaConst.ofElement n (op (zeroIndex n)) a)).app (op ⦋0⦌) Z) = f a :=
  ⟨symmMonoidalFun.ofNatTrans ((gammaConst n).map (AddCommMonCat.ofHom f)), fun _ =>
    congrArg gammaConst.toElement (evalObj_ofNatTrans _ _)⟩

/-- No symmetric monoidal functor from the natural numbers to themselves evaluates on objects
to the map `a ↦ a + 1`, which is not additive. -/
theorem not_exists_evalObj_succ :
    ¬ ∃ Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of ℕ))
      ((gammaConst n).obj (AddCommMonCat.of ℕ))).Obj,
      ∀ a : ℕ, gammaConst.toElement
        ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of ℕ))
          (gammaConst.ofElement n (op (zeroIndex n)) a)).app (op ⦋0⦌) Z) = a + 1 := by
  rintro ⟨Z, hZ⟩
  have h := evalObj_zero Z
  rw [hZ 0] at h
  exact absurd h (by decide)

/-- Evaluation on objects depends on the object of `A⟨1⟩` at which it is taken, and not only on
the level `⟨0⟩`: there are `Γ`-objects `A`, `B`, the `Γ`-objects of the natural numbers, whose
level `A⟨0⟩` has a single object, a symmetric monoidal functor `Z` and two objects `p`, `q`
at which the values of `Z` differ. -/
theorem exists_evalObj_ne_of_subsingleton (n : ℕ) :
    ∃ (A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (Z : (symmMonoidalFun A B).Obj) (p q : _),
      Subsingleton (A.obj (0 : ℕ)).Obj ∧
        (symmMonoidalFun.evalObj B p).app (op ⦋0⦌) Z ≠
          (symmMonoidalFun.evalObj B q).app (op ⦋0⦌) Z := by
  refine ⟨(gammaConst n).obj (AddCommMonCat.of ℕ), (gammaConst n).obj (AddCommMonCat.of ℕ),
    symmMonoidalFun.ofNatTrans (𝟙 _), gammaConst.ofElement n (op (zeroIndex n)) (0 : ℕ),
    gammaConst.ofElement n (op (zeroIndex n)) (1 : ℕ),
    ⟨fun a b => funext fun i => i.elim0⟩, fun h => ?_⟩
  have h0 := evalObj_id_gammaConst (n := n) (0 : ℕ)
  have h1 := evalObj_id_gammaConst (n := n) (1 : ℕ)
  rw [h] at h0
  exact absurd (h0.symm.trans h1) (by decide)

end Monoid

/-! ### The free `Γ`-object on one object -/

/-- The `Γ`-object corepresented by `⟨1⟩`: its value at `⟨m⟩` is the discrete n-uple simplicial
space on the set of maps `⟨1⟩ ⟶ ⟨m⟩` of Segal's category.  By the Yoneda lemma the strict maps of
`Γ`-objects out of it are the objects of the target; in this sense it presents the free
symmetric monoidal ∞-groupoid on one object. -/
def freeGamma (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  coyoneda.obj (op (1 : ℕ)) ⋙ discrete ⋙ Functor.const _

/-- The generating object of the `Γ`-object corepresented by `⟨1⟩`: the identity of `⟨1⟩`. -/
def freeGamma.generator (n : ℕ) : ((freeGamma n).obj (1 : ℕ)).Obj :=
  (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ))

/-- The walking cell of the multi-index `(0, …, 0)` is a point: it has one cell of every
multi-index `l`, that of the unique morphism from `l` to `(0, …, 0)`. -/
theorem cellSet_zeroIndex_eq (l : (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((NUpleSimplicialSpace.cellSet n).obj (zeroIndex n)).obj l) :
    x = Quot.mk _ (toZero l.unop) := by
  induction x using Quot.ind with
  | mk f => exact congrArg (Quot.mk _) (funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The functor on the product of Segal's category with the multi-indices whose value at
`(⟨m⟩, l)` is the set of pairs of a map `⟨1⟩ ⟶ ⟨m⟩` and a cell of multi-index `l` of the walking
cell of multi-index `k`. -/
def freePairs (k : Fin n → SimplexCategory) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Type where
  obj d := (@Quiver.Hom SegalGamma _ (1 : ℕ) d.1) ×
    ULift.{0, 0} (((NUpleSimplicialSpace.cellSet n).obj k).obj d.2)
  map f := ↾fun p => (p.1 ≫ f.1,
    ULift.up (((NUpleSimplicialSpace.cellSet n).obj k).map f.2 p.2.down))
  map_id d := by
    ext p : 3
    refine Prod.ext (Category.comp_id _) (ULift.ext _ _ ?_)
    exact Functor.map_id_apply _ _ _
  map_comp f g := by
    ext p : 3
    refine Prod.ext (Category.assoc _ _ _).symm (ULift.ext _ _ ?_)
    exact Functor.map_comp_apply _ _ _ _

/-- When the walking cell of multi-index `k` is the represented n-uple simplicial set, no two
morphisms to `k` being identified, the pair of the identity of `⟨1⟩` and the cell of the identity
of `k` is a universal element of the functor of pairs. -/
def freePairsUniversalElement (k : Fin n → SimplexCategory)
    (hk : ∀ {l : Fin n → SimplexCategory} {f g : l ⟶ k},
      NUpleSimplicialSpace.CellRel f g → f = g) :
    UniversalElement (freePairs k) (((1 : ℕ), op k) : SegalGamma × _) where
  elt := (𝟙 _, ULift.up (Quot.mk _ (𝟙 k)))
  arrow {d} p := (p.1, (Quot.lift (fun f : d.2.unop ⟶ k => f) (fun _ _ h => hk h) p.2.down).op)
  map_arrow := by
    rintro d ⟨γ, ⟨⟨f⟩⟩⟩
    exact Prod.ext (Category.id_comp _) (congrArg (fun g => ULift.up (Quot.mk _ g))
      (Category.comp_id f))
  arrow_map f := by
    refine Prod.ext (Category.id_comp _) ?_
    apply Quiver.Hom.unop_inj
    exact Category.comp_id _

/-- The source diagram of the cells of multi-index `k` of the symmetric monoidal functors out of
the `Γ`-object corepresented by `⟨1⟩`. -/
abbrev freeSource (k : Fin n → SimplexCategory) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  Functor.uncurry.obj (freeGamma n) ⊗
    (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj k)

/-- The diagram of discrete simplicial sets of the functor of pairs maps to the source diagram of
the cells of multi-index `k` of the symmetric monoidal functors out of the `Γ`-object
corepresented by `⟨1⟩`: in every simplicial degree, the identity map of the set of pairs. -/
def freePairsHom (k : Fin n → SimplexCategory) : freePairs k ⋙ discrete ⟶ freeSource k where
  app d := { app := fun c => ↾fun x => x, naturality := fun _ _ _ => rfl }
  naturality := by
    rintro ⟨m, l⟩ ⟨m', l'⟩ ⟨γ, θ⟩
    rfl

/-- The inverse of `freePairsHom`. -/
def freePairsInv (k : Fin n → SimplexCategory) : freeSource k ⟶ freePairs k ⋙ discrete where
  app d := { app := fun c => ↾fun x => x, naturality := fun _ _ _ => rfl }
  naturality := by
    rintro ⟨m, l⟩ ⟨m', l'⟩ ⟨γ, θ⟩
    rfl

/-- The homotopy coherent Yoneda lemma for the cells of a multi-index `k` whose walking cell is
the represented n-uple simplicial set: for every target `B`, the component at `k` of the
evaluation functor at the generating object of the `Γ`-object corepresented by `⟨1⟩` is a weak
homotopy equivalence from the cells of multi-index `k` of the symmetric monoidal functors to the
cells of multi-index `k` of `B⟨1⟩`. -/
theorem isWeakEquivalence_component_eval_freeGamma_of_cellRel
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (hk : ∀ {l : Fin n → SimplexCategory} {f g : l ⟶ k.unop},
      NUpleSimplicialSpace.CellRel f g → f = g) :
    IsWeakEquivalence (coherentNat.component
      (symmMonoidalFun.eval B (freeGamma.generator n)) k) := by
  have hiso : IsIso (coherentNat.precomp (freePairsHom k.unop) (Functor.uncurry.obj B)) :=
    ⟨coherentNat.precomp (freePairsInv k.unop) _,
      by rw [← coherentNat.precomp_comp]; exact coherentNat.precomp_id _ _,
      by rw [← coherentNat.precomp_comp]; exact coherentNat.precomp_id _ _⟩
  have h := (isWeakEquivalence_of_isIso
      (coherentNat.precomp (freePairsHom k.unop) (Functor.uncurry.obj B))).comp
    ((freePairsUniversalElement k.unop hk).isWeakEquivalence_evalAt (Functor.uncurry.obj B))
  rw [coherentNat.precomp_evalAt] at h
  rw [component_eval]
  exact h

/-- The homotopy coherent Yoneda lemma for `Γ`-objects: for every target `B`, discrete or not,
evaluation at the generating object is a weak homotopy equivalence from the space of symmetric
monoidal functors out of the `Γ`-object corepresented by `⟨1⟩` to the space of objects of `B`.
This is the universal property of the free symmetric monoidal ∞-groupoid on one object. -/
theorem isWeakEquivalence_evalObj_freeGamma (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    IsWeakEquivalence (symmMonoidalFun.evalObj B (freeGamma.generator n)) :=
  isWeakEquivalence_component_eval_freeGamma_of_cellRel B (op (zeroIndex n)) fun _ =>
    funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _

/-- Every object of a target is, up to a path, the value at the generating object of a symmetric
monoidal functor out of the `Γ`-object corepresented by `⟨1⟩`, and two such functors with values
in the same path component lie in the same path component of the space of functors. -/
theorem bijective_mapπ₀_evalObj_freeGamma (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    Function.Bijective (SSet.mapπ₀ (symmMonoidalFun.evalObj B (freeGamma.generator n))) :=
  (isWeakEquivalence_evalObj_freeGamma B).bijective_mapπ₀

/-! ### A natural transformation that is not invertible -/

/-- With one direction the walking cells are the represented simplices: two morphisms of
multi-indices with a single entry that give the same cell are equal. -/
theorem eq_of_cellRel_one {l k : Fin 1 → SimplexCategory} {f g : l ⟶ k}
    (h : NUpleSimplicialSpace.CellRel f g) : f = g := by
  obtain ⟨i, hi, -⟩ := h
  funext j
  exact hi j (le_of_eq (Subsingleton.elim j i))

/-- With one direction, the evaluation functor at the generating object of the `Γ`-object
corepresented by `⟨1⟩` is a weak homotopy equivalence on the cells of every multi-index, for
every target `B`: level by level, the simplicial space of symmetric monoidal functors out of the
free symmetric monoidal ∞-groupoid on one object is the simplicial space `B⟨1⟩`, its objects
those of `B⟨1⟩` and its natural transformations the arrows of `B⟨1⟩`. -/
theorem isWeakEquivalence_component_eval_freeGamma_one
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (coherentNat.component
      (symmMonoidalFun.eval B (freeGamma.generator 1)) k) :=
  isWeakEquivalence_component_eval_freeGamma_of_cellRel B k eq_of_cellRel_one

/-- On the nerve of the natural numbers as a symmetric monoidal poset, the strict map that
multiplies a chain by the chain of zeros and ones of a cell of the walking arrow, a morphism to
the multi-index `(1)`: it is the natural transformation `0 ≤ a` from the zero functor to the
identity functor. -/
def cutTrans :
    Functor.uncurry.obj (gammaMonoid.obj natChains) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin 1 → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{0} 1).obj (fun _ => ⦋1⦌)) ⟶
      Functor.uncurry.obj (gammaMonoid.obj natChains) where
  app d :=
    { app := fun c => ↾fun x => (fun j => Quot.lift (natChains.cutHom d.2)
        (fun _ _ h => congrArg (natChains.cutHom d.2) (eq_of_cellRel_one h)) x.2.down (x.1 j))
      naturality := fun _ _ _ => rfl }
  naturality := by
    rintro ⟨m, l⟩ ⟨m', l'⟩ ⟨γ, θ⟩
    ext c ⟨x, ⟨⟨φ⟩⟩⟩
    have h := gammaPush_map (natChains.cutHom l φ) γ.hom.toFun x
    funext j
    apply Subtype.ext
    funext t
    exact congrArg (fun y => (y j).1 ((θ.unop 0).toOrderHom t)) h

/-- The cell of the multi-index `(1)` of the space of symmetric monoidal endofunctors of the
nerve of the natural numbers given by the natural transformation `0 ≤ a`. -/
def cutCell :
    ((symmMonoidalFun (gammaMonoid.obj natChains) (gammaMonoid.obj natChains)).obj
      (op fun _ => ⦋1⦌)) _⦋0⦌ :=
  coherentNat.ofNatTrans cutTrans

/-- The face number `i` of the natural transformation `0 ≤ a` evaluates at the object `1` to
the image of the vertex `0` under the `i`-th coface map: to `1` for the target, the identity
functor, and to `0` for the source, the zero functor. -/
theorem evalObj_face_cutCell (i : Fin 2) :
    (fun y : Fin 1 → natChainSubmonoid 0 => (y 0).1 0)
      ((symmMonoidalFun.evalObj (gammaMonoid.obj natChains) natChains.one).app (op ⦋0⦌)
        (((symmMonoidalFun (gammaMonoid.obj natChains) (gammaMonoid.obj natChains)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.δ i) :
            op (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ op (zeroIndex 1))).app (op ⦋0⦌)
          cutCell)) =
      ((SimplexCategory.δ i).toOrderHom (0 : Fin 1) : ℕ) := by
  have h1 := coherentNat.precomp_ofNatTrans
    (Functor.uncurry.obj (gammaMonoid.obj natChains) ◁ Functor.whiskerLeft
      (CategoryTheory.Prod.snd SegalGamma (Fin 1 → SimplexCategory)ᵒᵖ)
      ((NUpleSimplicialSpace.cell.{0} 1).map
        (fun _ => SimplexCategory.δ i : zeroIndex 1 ⟶ fun _ : Fin 1 => (⦋1⦌ : SimplexCategory))))
    cutTrans
  rw [symmMonoidalFun.evalObj_eq]
  refine (congrArg (fun V => (fun y : Fin 1 → natChainSubmonoid 0 => (y 0).1 0)
    ((symmMonoidalFun.evalAt (gammaMonoid.obj natChains) (op (zeroIndex 1))
      natChains.one).app (op ⦋0⦌) V))
    h1).trans ?_
  refine (congrArg (fun y : Fin 1 → natChainSubmonoid 0 => (y 0).1 0)
    (coherentNat.evalAt_ofNatTrans _ _ _)).trans ?_
  exact Nat.one_mul _

/-- The space of symmetric monoidal endofunctors of the nerve of the natural numbers has a cell
of the multi-index `(1)`, a natural transformation, whose two faces are different objects. -/
theorem exists_faces_ne :
    ∃ W : ((symmMonoidalFun (gammaMonoid.obj natChains) (gammaMonoid.obj natChains)).obj
        (op fun _ => ⦋1⦌)) _⦋0⦌,
      ((symmMonoidalFun (gammaMonoid.obj natChains) (gammaMonoid.obj natChains)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 0) :
          op (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ op (zeroIndex 1))).app (op ⦋0⦌) W ≠
      ((symmMonoidalFun (gammaMonoid.obj natChains) (gammaMonoid.obj natChains)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1) :
          op (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ op (zeroIndex 1))).app (op ⦋0⦌) W := by
  refine ⟨cutCell, fun h => ?_⟩
  have h0 := evalObj_face_cutCell 0
  have h1 := evalObj_face_cutCell 1
  rw [h] at h0
  have h2 : ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) : ℕ) =
      ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) : ℕ) := h0.symm.trans h1
  exact absurd h2 (by decide)

/-- The space of symmetric monoidal endofunctors of the nerve of the natural numbers is not
essentially constant: the natural transformation `0 ≤ a` is not invertible, its source and its
target lying in different components of the space of objects. -/
theorem not_isEssentiallyConstant :
    ¬ IsEssentiallyConstant
      (symmMonoidalFun (gammaMonoid.obj natChains) (gammaMonoid.obj natChains)) := by
  intro hX
  have hs := (hX (fun _ => ⦋1⦌)).bijective_mapπ₀
  have hd : ∀ i : Fin 2,
      (symmMonoidalFun (gammaMonoid.obj natChains) (gammaMonoid.obj natChains)).map
          (toZero (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory))).op ≫
        (symmMonoidalFun (gammaMonoid.obj natChains) (gammaMonoid.obj natChains)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.δ i) :
            op (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ op (zeroIndex 1)) = 𝟙 _ := by
    intro i
    rw [← Functor.map_comp, ← op_comp]
    have e : (fun _ => SimplexCategory.δ i :
        zeroIndex 1 ⟶ fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ≫
        toZero (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) = 𝟙 (zeroIndex 1) := by
      funext j
      exact SimplexCategory.isTerminalZero.hom_ext _ _
    rw [e, op_id, CategoryTheory.Functor.map_id]
  obtain ⟨c, hc⟩ := hs.2 (SSet.π₀.mk cutCell)
  have e : ∀ i : Fin 2, SSet.mapπ₀
      ((symmMonoidalFun (gammaMonoid.obj natChains) (gammaMonoid.obj natChains)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ i) :
          op (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ op (zeroIndex 1)))
      (SSet.π₀.mk cutCell) = c := by
    intro i
    rw [← hc, ← SSet.mapπ₀_comp_apply, hd i, SSet.mapπ₀_id_apply]
  have e' := (e 0).trans (e 1).symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e'
  have e'' := congrArg (fun c => π₀DiscreteEquiv _ (SSet.mapπ₀
    (symmMonoidalFun.evalObj (gammaMonoid.obj natChains) natChains.one) c)) e'
  have h0 := evalObj_face_cutCell 0
  have h1 := evalObj_face_cutCell 1
  have h2 : ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) : ℕ) =
      ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) : ℕ) :=
    h0.symm.trans ((congrArg (fun y : Fin 1 → natChainSubmonoid 0 => (y 0).1 0) e'').trans h1)
  exact absurd h2 (by decide)

/-! ### Constant in the directions after a `0` -/

/-- A morphism to an object `⦋0⦌` of the simplex category is constant. -/
theorem exists_eq_const_of_len_eq_zero {x y : SimplexCategory} (hy : y.len = 0) (g : x ⟶ y) :
    ∃ c, g = x.const y c := by
  refine ⟨g.toOrderHom 0, ?_⟩
  ext a
  have h1 := (g.toOrderHom a).2
  have h2 := (g.toOrderHom 0).2
  show (g.toOrderHom a : ℕ) = (g.toOrderHom 0 : ℕ)
  omega

/-- The functor `freezeFunctor i k` sends an endomorphism `e` of a multi-index `l` to a morphism
that is the identity in the directions up to `i`. -/
theorem freezeFunctor_map_apply_of_le (i j : Fin n) (h : j ≤ i) (k l : Fin n → SimplexCategory)
    (e : l ⟶ l) : (freezeFunctor i k).map e j = 𝟙 _ := by
  show (if j < i then (Functor.const (Fin n → SimplexCategory)).obj (k j)
    else if j = i then (Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌
    else Pi.eval (fun _ : Fin n => SimplexCategory) j).map e = 𝟙 _
  by_cases h1 : j < i
  · rw [if_pos h1]
    rfl
  · rw [if_neg h1, if_pos (le_antisymm h (not_lt.mp h1))]
    rfl

/-- Over an object in the direction `i` the later directions of a walking cell are collapsed:
composition with the image under `freezeFunctor i k` of an endomorphism of a multi-index does
not change a cell. -/
theorem cellRel_comp_freezeFunctor_map (i : Fin n) (k l l' : Fin n → SimplexCategory)
    (e : l ⟶ l) (f : l' ⟶ (freezeFunctor i k).obj l) :
    NUpleSimplicialSpace.CellRel (f ≫ (freezeFunctor i k).map e) f := by
  have hid : ∀ j, j ≤ i → (f ≫ (freezeFunctor i k).map e) j = f j := fun j hj =>
    (congrArg (f j ≫ ·) (freezeFunctor_map_apply_of_le i j hj k l e)).trans (Category.comp_id _)
  have hlen : ((freezeFunctor i k).obj l i).len = 0 := by
    show ((if i < i then (Functor.const (Fin n → SimplexCategory)).obj (k i)
      else if i = i then (Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌
      else Pi.eval (fun _ : Fin n => SimplexCategory) i).obj l).len = 0
    rw [if_neg (lt_irrefl i), if_pos rfl]
    rfl
  exact ⟨i, hid, exists_eq_const_of_len_eq_zero hlen _⟩

/-- The walking cells are constant in the directions after a `0`: for a multi-index with `0` at
the place `i`, the walking cell is isomorphic, by the map that sends the later entries to `0`,
to the walking cell of the multi-index whose entries from the place `i` on are all `0`. -/
theorem isIso_cell_map_freezeFunctor (i : Fin n) (k l : Fin n → SimplexCategory) :
    IsIso ((NUpleSimplicialSpace.cell.{u} n).map ((freezeFunctor i k).map (toZero l))) := by
  let s : zeroIndex n ⟶ l := fun j => SimplexCategory.const ⦋0⦌ (l j) 0
  have hs : s ≫ toZero l = 𝟙 _ := funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
  refine ⟨(NUpleSimplicialSpace.cell.{u} n).map ((freezeFunctor i k).map s), ?_, ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_comp]
    ext l' c ⟨⟨f⟩⟩
    exact congrArg ULift.up (Quot.sound (cellRel_comp_freezeFunctor_map i k l l'.unop _ f))
  · rw [← Functor.map_comp, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]

/-- Precomposition with an isomorphism of source diagrams is an isomorphism of the simplicial
sets of homotopy coherent natural transformations. -/
theorem isIso_precomp {D : Type} [SmallCategory D] {F F' : D ⥤ SSet.{u}} (α : F' ⟶ F) [IsIso α]
    (G : D ⥤ SSet.{u}) : IsIso (coherentNat.precomp α G) :=
  ⟨coherentNat.precomp (inv α) G,
    by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id],
    by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩

/-- The n-uple simplicial space of symmetric monoidal functors is constant in the directions
after a `0`, for all `A` and `B`: the degeneracy maps of the diagram
`(symmMonoidalFun A B)_{k₁, …, k_{i-1}, 0, •, …, •}` in the later indices are isomorphisms. -/
theorem isIso_map_freezeFunctor (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (i : Fin n)
    (k l : Fin n → SimplexCategory) :
    IsIso (((freezeFunctor i k).op ⋙ symmMonoidalFun A B).map (toZero l).op) := by
  have h := isIso_cell_map_freezeFunctor.{u} i k l
  exact isIso_precomp (Functor.uncurry.obj A ◁ Functor.whiskerLeft
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
      ((NUpleSimplicialSpace.cell.{u} n).map ((freezeFunctor i k).map (toZero l)))) _

/-- The globular half of the n-fold Segal condition holds for the n-uple simplicial space of
symmetric monoidal functors, for all `A` and `B`: once an index is `0`, it is essentially
constant in the later indices. -/
theorem isEssentiallyConstant_freezeFunctor (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (i : Fin n) (k : Fin n → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ symmMonoidalFun A B) := fun l =>
  haveI := isIso_map_freezeFunctor A B i k l
  isWeakEquivalence_of_isIso _

/-! ### The walking cells of the multi-indices `(k₁, 0, …, 0)` -/

/-- The walking cell of a multi-index `(k₁, 0, …, 0)` is the represented n-uple simplicial set,
the simplex `Δ[k₁]` in the first direction: two morphisms to such a multi-index that give the
same cell are equal. -/
theorem eq_of_cellRel_of_len_eq_zero {l k : Fin n → SimplexCategory}
    (hk : ∀ j : Fin n, (j : ℕ) ≠ 0 → (k j).len = 0) {f g : l ⟶ k}
    (h : NUpleSimplicialSpace.CellRel f g) : f = g := by
  obtain ⟨i, hi, -⟩ := h
  funext j
  by_cases hj : j ≤ i
  · exact hi j hj
  · have h0 : (j : ℕ) ≠ 0 := fun e => hj (Fin.le_def.mpr (by omega))
    obtain ⟨c, hc⟩ := exists_eq_const_of_len_eq_zero (hk j h0) (f j)
    obtain ⟨c', hc'⟩ := exists_eq_const_of_len_eq_zero (hk j h0) (g j)
    have hcc : c = c' := Fin.ext (by have := c.2; have := c'.2; have := hk j h0; omega)
    rw [hc, hc', hcc]

/-- For every number of directions, the evaluation functor at the generating object of the
`Γ`-object corepresented by `⟨1⟩` is a weak homotopy equivalence on the cells of the multi-indices
`(k₁, 0, …, 0)`, for every target `B`: the symmetric monoidal functors out of the free symmetric
monoidal ∞-groupoid on one object and their chains of natural transformations are the objects
of `B⟨1⟩` and their chains of arrows in the first direction. -/
theorem isWeakEquivalence_component_eval_freeGamma_of_len_eq_zero
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (hk : ∀ j : Fin n, (j : ℕ) ≠ 0 → (k.unop j).len = 0) :
    IsWeakEquivalence (coherentNat.component
      (symmMonoidalFun.eval B (freeGamma.generator n)) k) :=
  isWeakEquivalence_component_eval_freeGamma_of_cellRel B k (eq_of_cellRel_of_len_eq_zero hk)

/-! ### The walking cells are forced by globularity -/

/-- An n-uple simplicial set is constant in the directions after a `0` when, for every direction
`i` with index `0`, the degeneracy maps in the later directions are bijective: the condition on a
strict model of n-categories that makes an n-uple category globular. -/
def IsConstantAfterZero (X : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type) : Prop :=
  ∀ (i : Fin n) (k l : Fin n → SimplexCategory),
    Function.Bijective (X.map ((freezeFunctor i k).map (toZero l)).op)

/-- The value of `freezeFunctor i l` at `m` agrees with `l` before `i`. -/
theorem freeze_obj_of_lt {i j : Fin n} (h : j < i) (l m : Fin n → SimplexCategory) :
    (freezeFunctor i l).obj m j = l j := by
  show (if j < i then (Functor.const (Fin n → SimplexCategory)).obj (l j)
    else if j = i then (Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌
    else Pi.eval (fun _ : Fin n => SimplexCategory) j).obj m = l j
  rw [if_pos h]
  rfl

/-- The value of `freezeFunctor i l` at `m` is `0` in the direction `i`. -/
theorem freeze_obj_self (i : Fin n) (l m : Fin n → SimplexCategory) :
    (freezeFunctor i l).obj m i = ⦋0⦌ := by
  show (if i < i then (Functor.const (Fin n → SimplexCategory)).obj (l i)
    else if i = i then (Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌
    else Pi.eval (fun _ : Fin n => SimplexCategory) i).obj m = ⦋0⦌
  rw [if_neg (lt_irrefl i), if_pos rfl]
  rfl

/-- The value of `freezeFunctor i l` at `m` agrees with `m` after `i`. -/
theorem freeze_obj_of_gt {i j : Fin n} (h : i < j) (l m : Fin n → SimplexCategory) :
    (freezeFunctor i l).obj m j = m j := by
  show (if j < i then (Functor.const (Fin n → SimplexCategory)).obj (l j)
    else if j = i then (Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌
    else Pi.eval (fun _ : Fin n => SimplexCategory) j).obj m = m j
  rw [if_neg h.asymm, if_neg h.ne']
  rfl

/-- `freezeFunctor i l` is the identity in the directions up to `i` on every morphism. -/
theorem freeze_map_of_le {i j : Fin n} (h : j ≤ i) (l : Fin n → SimplexCategory)
    {m m' : Fin n → SimplexCategory} (e : m ⟶ m') :
    ∃ eq : (freezeFunctor i l).obj m j = (freezeFunctor i l).obj m' j,
      (freezeFunctor i l).map e j = eqToHom eq := by
  show ∃ eq : (if j < i then (Functor.const (Fin n → SimplexCategory)).obj (l j)
      else if j = i then (Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌
      else Pi.eval (fun _ : Fin n => SimplexCategory) j).obj m =
    (if j < i then (Functor.const (Fin n → SimplexCategory)).obj (l j)
      else if j = i then (Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌
      else Pi.eval (fun _ : Fin n => SimplexCategory) j).obj m',
    (if j < i then (Functor.const (Fin n → SimplexCategory)).obj (l j)
      else if j = i then (Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌
      else Pi.eval (fun _ : Fin n => SimplexCategory) j).map e = eqToHom eq
  rcases eq_or_lt_of_le h with rfl | h1
  · rw [if_neg (lt_irrefl _), if_pos rfl]
    exact ⟨rfl, rfl⟩
  · rw [if_pos h1]
    exact ⟨rfl, rfl⟩

/-- The part of a morphism `f : l ⟶ k` that is left over an object in the direction `i`: the
morphism from `l` to the multi-index with `0` at `i` that agrees with `f` in the other
directions. -/
def overObject (i : Fin n) {l k : Fin n → SimplexCategory} (f : l ⟶ k) :
    l ⟶ (freezeFunctor i k).obj k := fun j =>
  if hj : j = i then
    (l j).const ⦋0⦌ 0 ≫ eqToHom (by subst hj; exact (freeze_obj_self j k k).symm)
  else f j ≫ eqToHom (by
    rcases lt_or_gt_of_ne hj with h | h
    · exact (freeze_obj_of_lt h k k).symm
    · exact (freeze_obj_of_gt h k k).symm)

/-- The inclusion of the multi-index with `0` at `i` as the vertex `c` in the direction `i`. -/
def objectInclusion (i : Fin n) (k : Fin n → SimplexCategory) (c : Fin ((k i).len + 1)) :
    (freezeFunctor i k).obj k ⟶ k := fun j =>
  if hj : j = i then
    eqToHom (by subst hj; exact freeze_obj_self j k k) ≫
      SimplexCategory.const ⦋0⦌ (k j) (Fin.cast (by rw [hj]) c)
  else eqToHom (by
    rcases lt_or_gt_of_ne hj with h | h
    · exact freeze_obj_of_lt h k k
    · exact freeze_obj_of_gt h k k)

/-- A morphism that is constant at `c` in the direction `i` factors through the vertex `c`. -/
theorem overObject_comp_objectInclusion (i : Fin n) {l k : Fin n → SimplexCategory} (f : l ⟶ k)
    (c : Fin ((k i).len + 1)) (hc : f i = (l i).const (k i) c) :
    overObject i f ≫ objectInclusion i k c = f := by
  funext j
  show overObject i f j ≫ objectInclusion i k c j = f j
  unfold overObject objectInclusion
  by_cases hj : j = i
  · subst hj
    rw [dif_pos rfl, dif_pos rfl, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, hc]
    rfl
  · rw [dif_neg hj, dif_neg hj, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Two morphisms that agree up to `i` have the same part over an object in the direction `i`
once the later directions are sent to `0`. -/
theorem overObject_comp_toZero (i : Fin n) {l k : Fin n → SimplexCategory} (f g : l ⟶ k)
    (h : ∀ j, j ≤ i → f j = g j) :
    overObject i f ≫ (freezeFunctor i k).map (toZero k) =
      overObject i g ≫ (freezeFunctor i k).map (toZero k) := by
  funext j
  show overObject i f j ≫ _ = overObject i g j ≫ _
  by_cases hj : j ≤ i
  · unfold overObject
    rw [h j hj]
  · have e : (freezeFunctor i k).obj (zeroIndex n) j = ⦋0⦌ :=
      freeze_obj_of_gt (not_le.mp hj) k (zeroIndex n)
    apply (cancel_mono (eqToHom e)).mp
    exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- Over an object in a direction the later directions of a walking cell are collapsed, so the
walking cells are themselves constant in the directions after a `0`. -/
theorem isConstantAfterZero_cellSet (k : Fin n → SimplexCategory) :
    IsConstantAfterZero ((NUpleSimplicialSpace.cellSet n).obj k) := by
  intro i m l
  let s : zeroIndex n ⟶ l := fun j => SimplexCategory.const ⦋0⦌ (l j) 0
  have hs : (freezeFunctor i m).map s ≫ (freezeFunctor i m).map (toZero l) = 𝟙 _ := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact congrArg _ (funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _)
  constructor
  · intro a b hab
    induction a using Quot.ind with | mk a => ?_
    induction b using Quot.ind with | mk b => ?_
    have h : Quot.mk NUpleSimplicialSpace.CellRel
          ((freezeFunctor i m).map s ≫ (freezeFunctor i m).map (toZero l) ≫ a) =
        Quot.mk _ ((freezeFunctor i m).map s ≫ (freezeFunctor i m).map (toZero l) ≫ b) :=
      congrArg (((NUpleSimplicialSpace.cellSet n).obj k).map ((freezeFunctor i m).map s).op) hab
    rw [← Category.assoc, ← Category.assoc, hs] at h
    exact (congrArg (Quot.mk _) (Category.id_comp a).symm).trans
      (h.trans (congrArg (Quot.mk _) (Category.id_comp b)))
  · intro a
    induction a using Quot.ind with | mk a => ?_
    refine ⟨Quot.mk _ ((freezeFunctor i m).map s ≫ a), Quot.sound ⟨i, fun j hj => ?_, ?_⟩⟩
    · obtain ⟨e₁, h₁⟩ := freeze_map_of_le hj m (toZero l)
      obtain ⟨e₂, h₂⟩ := freeze_map_of_le hj m s
      show (freezeFunctor i m).map (toZero l) j ≫ (freezeFunctor i m).map s j ≫ a j = a j
      rw [h₁, h₂, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · have hl : ((freezeFunctor i m).obj l i).len = 0 := by rw [freeze_obj_self]
      refine ⟨((freezeFunctor i m).map (toZero l) ≫
        (freezeFunctor i m).map s ≫ a) i |>.toOrderHom 0,
        ?_⟩
      ext x
      have hx : x = 0 := Fin.ext (by
        have hx' := x.2
        have hl' : ((freezeFunctor i m).obj l i).len = 0 := hl
        change (x : ℕ) < ((freezeFunctor i m).obj l i).len + 1 at hx'
        show (x : ℕ) = 0
        omega)
      subst hx
      rfl

/-- In an n-uple simplicial set constant in the directions after a `0`, related morphisms of
multi-indices take a cell to the same cell. -/
theorem map_eq_map_of_cellRel {X : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type}
    (hX : IsConstantAfterZero X) {l k : Fin n → SimplexCategory} (x : X.obj (op k))
    {f g : l ⟶ k} (h : NUpleSimplicialSpace.CellRel f g) : X.map f.op x = X.map g.op x := by
  obtain ⟨i, hfg, c, hc⟩ := h
  have hc' : g i = (l i).const (k i) c := (hfg i le_rfl).symm.trans hc
  obtain ⟨y, hy⟩ := (hX i k k).2 (X.map (objectInclusion i k c).op x)
  rw [← overObject_comp_objectInclusion i f c hc, ← overObject_comp_objectInclusion i g c hc',
    op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← hy,
    ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    overObject_comp_toZero i f g hfg]

/-- The universal property that forces the walking cell `Θ(k)`: for every n-uple simplicial set
`X` constant in the directions after a `0`, every cell of multi-index `k` of `X` extends in
exactly one way to a map from the walking cell.  With `isConstantAfterZero_cellSet`, this says
that `Θ(k)` is the reflection of the represented n-uple simplicial set into these. -/
theorem existsUnique_cellSet_hom {X : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type}
    (hX : IsConstantAfterZero X) (k : Fin n → SimplexCategory) (x : X.obj (op k)) :
    ∃! α : (NUpleSimplicialSpace.cellSet n).obj k ⟶ X,
      α.app (op k) (Quot.mk _ (𝟙 k)) = x := by
  have key := fun (l : (Fin n → SimplexCategory)ᵒᵖ) (f g : l.unop ⟶ k) h =>
    map_eq_map_of_cellRel (l := l.unop) hX x (f := f) (g := g) h
  refine ⟨{ app := fun l => ↾Quot.lift (fun f => X.map f.op x) (key l), naturality := ?_ },
    ?_, ?_⟩
  · intro l l' u
    ext ⟨f⟩
    exact Functor.map_comp_apply X f.op u x
  · show X.map (𝟙 k).op x = x
    rw [op_id, X.map_id]
    rfl
  · intro α hα
    ext l ⟨f⟩
    subst hα
    refine Eq.trans ?_ (NatTrans.naturality_apply α f.op (Quot.mk _ (𝟙 k)))
    exact congrArg (α.app l) (congrArg (Quot.mk _) (Category.comp_id f).symm)

/-- The walking cell is the only such n-uple simplicial set: one that is constant in the
directions after a `0` and has a cell of multi-index `k` with the same universal property is
isomorphic to it, by an isomorphism that matches the two cells.  So the choice of `Θ(k)` is
forced by the representation of cells and globularity. -/
theorem exists_iso_cellSet {Y : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type}
    (hY : IsConstantAfterZero Y) (k : Fin n → SimplexCategory) (y : Y.obj (op k))
    (huniv : ∀ (X : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type), IsConstantAfterZero X →
      ∀ x : X.obj (op k), ∃! α : Y ⟶ X, α.app (op k) y = x) :
    ∃ e : (NUpleSimplicialSpace.cellSet n).obj k ≅ Y,
      e.hom.app (op k) (Quot.mk _ (𝟙 k)) = y := by
  obtain ⟨a, ha, -⟩ := existsUnique_cellSet_hom hY k y
  obtain ⟨b, hb, -⟩ := huniv _ (isConstantAfterZero_cellSet k) (Quot.mk _ (𝟙 k))
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (existsUnique_cellSet_hom (isConstantAfterZero_cellSet k) k (Quot.mk _ (𝟙 k))).unique
      ?_ rfl
    show b.app (op k) (a.app (op k) _) = _
    rw [ha, hb]
  · refine (huniv Y hY y).unique ?_ rfl
    show a.app (op k) (b.app (op k) y) = _
    rw [hb, ha]

/-- The represented n-uple simplicial sets are not constant in the directions after a `0`: for
two directions the represented one of `(0, 1)` has an arrow in the second direction over its one
object of the first that is no identity. -/
theorem not_isConstantAfterZero_yoneda :
    ¬ IsConstantAfterZero (yoneda.obj ((freezeFunctor (0 : Fin 2) (zeroIndex 2)).obj
      fun _ => ⦋1⦌)) := by
  intro h
  obtain ⟨g, hg⟩ := (h 0 (zeroIndex 2) fun _ => ⦋1⦌).2 (𝟙 _)
  have hj : (freezeFunctor (0 : Fin 2) (zeroIndex 2)).obj (zeroIndex 2) 1 = ⦋0⦌ :=
    freeze_obj_of_gt (by decide) _ _
  have h0 := congrArg (fun (u : (freezeFunctor (0 : Fin 2) (zeroIndex 2)).obj (fun _ => ⦋1⦌) ⟶
    (freezeFunctor (0 : Fin 2) (zeroIndex 2)).obj (fun _ => ⦋1⦌)) => u 1) hg
  have hj' : (freezeFunctor (0 : Fin 2) (zeroIndex 2)).obj (fun _ => ⦋1⦌) 1 = ⦋1⦌ :=
    freeze_obj_of_gt (by decide) _ _
  have hg1 : (freezeFunctor (0 : Fin 2) (zeroIndex 2)).map (toZero fun _ => ⦋1⦌) 1 ≫ g 1 =
      𝟙 _ := h0
  have hmono : Mono (eqToHom hj'.symm ≫
      (freezeFunctor (0 : Fin 2) (zeroIndex 2)).map (toZero fun _ => ⦋1⦌) 1 ≫ eqToHom hj) := by
    have : IsSplitMono (eqToHom hj'.symm ≫
        (freezeFunctor (0 : Fin 2) (zeroIndex 2)).map (toZero fun _ => ⦋1⦌) 1 ≫ eqToHom hj) := by
      refine ⟨⟨eqToHom hj.symm ≫ g 1 ≫ eqToHom hj', ?_⟩⟩
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      reassoc_of% hg1, eqToHom_trans]
    infer_instance
  have := SimplexCategory.len_le_of_mono (eqToHom hj'.symm ≫
    (freezeFunctor (0 : Fin 2) (zeroIndex 2)).map (toZero fun _ => ⦋1⦌) 1 ≫ eqToHom hj)
  exact absurd this (by decide)

/-- The natural transformation out of the pairs given by a cell `y` of multi-index `k` of a
diagram of sets that is constant in the directions after a `0`: it sends the pair of
`γ : ⟨1⟩ ⟶ ⟨m⟩` and the cell of `f : l ⟶ k` to the image of `y` along `γ` and `f`. -/
def freePairsDesc (V : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Type)
    (hV : ∀ m, IsConstantAfterZero ((Functor.curry.obj V).obj m)) (k : Fin n → SimplexCategory)
    (y : V.obj (((1 : ℕ), op k) : SegalGamma × _)) : freePairs k ⟶ V where
  app d := ↾fun p => Quot.lift
    (fun f : d.2.unop ⟶ k => V.map ((p.1, f.op) : (((1 : ℕ), op k) : SegalGamma × _) ⟶ d) y)
    (fun f g h => by
      have e : ∀ f : d.2.unop ⟶ k,
          V.map ((p.1, f.op) : (((1 : ℕ), op k) : SegalGamma × _) ⟶ d) y =
            ((Functor.curry.obj V).obj d.1).map f.op (V.map
              ((p.1, 𝟙 _) : (((1 : ℕ), op k) : SegalGamma × _) ⟶ (d.1, op k)) y) := fun f => by
        refine Eq.trans ?_ (Functor.map_comp_apply V _ _ y)
        exact congrArg (fun t => V.map t y) (Prod.ext (Category.comp_id p.1).symm
          (Category.id_comp f.op).symm)
      exact (e f).trans ((map_eq_map_of_cellRel (hV d.1) _ h).trans (e g).symm)) p.2.down
  naturality d d' g := by
    ext ⟨γ, ⟨⟨f⟩⟩⟩
    exact Functor.map_comp_apply V
      ((γ, f.op) : (((1 : ℕ), op k) : SegalGamma × _) ⟶ d) g y

/-- The walking cells lose nothing: into a diagram of sets constant in the directions after a
`0`, as is a strict n-category, evaluation at the generator is an isomorphism from the coherent
transformations out of the pairs to the cells of multi-index `k`, for every multi-index `k`. -/
theorem isIso_evalAt_freePairs (V : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Type)
    (hV : ∀ m, IsConstantAfterZero ((Functor.curry.obj V).obj m)) (k : Fin n → SimplexCategory) :
    IsIso (coherentNat.evalAt (F := freePairs k ⋙ discrete) (G := V ⋙ discrete)
      (((1 : ℕ), op k) : SegalGamma × _) ((𝟙 _, ULift.up (Quot.mk _ (𝟙 k))) :
        (freePairs k).obj (((1 : ℕ), op k) : SegalGamma × _))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  rw [CategoryTheory.isIso_iff_bijective]
  constructor
  · intro φ ψ h
    refine Subtype.ext (CoherentFamily.ext_of_evalAt φ.2 ψ.2 ?_)
    rintro d ⟨γ, ⟨⟨f⟩⟩⟩
    have e := SSet.yonedaEquiv.injective h
    have hp : ((freePairs k).map
          ((γ, f.op) : (((1 : ℕ), op k) : SegalGamma × _) ⟶ d)
          (𝟙 _, ULift.up (Quot.mk _ (𝟙 k)))) = (γ, ULift.up (Quot.mk _ f)) :=
      Prod.ext (Category.id_comp γ)
        (congrArg (fun g => ULift.up (Quot.mk _ g)) (Category.comp_id f))
    have a := φ.2.evalAt_map ((γ, f.op) : (((1 : ℕ), op k) : SegalGamma × _) ⟶ d)
      (hasConstantPaths_discrete _) ((𝟙 _, ULift.up (Quot.mk _ (𝟙 k))))
    have b := ψ.2.evalAt_map ((γ, f.op) : (((1 : ℕ), op k) : SegalGamma × _) ⟶ d)
      (hasConstantPaths_discrete _) ((𝟙 _, ULift.up (Quot.mk _ (𝟙 k))))
    exact (congrArg (fun q => φ.1.evalAt d q) hp.symm).trans (a.trans
      ((congrArg (· ≫ _) e).trans (b.symm.trans (congrArg (fun q => ψ.1.evalAt d q) hp))))
  · intro y
    refine ⟨(coherentNat (freePairs k ⋙ discrete) (V ⋙ discrete)).map
      (Δ.unop.const ⦋0⦌ 0).op
        (coherentNat.ofNatTrans (Functor.whiskerRight (freePairsDesc V hV k y) discrete)), ?_⟩
    refine (NatTrans.naturality_apply _ _ _).trans ?_
    refine (congrArg _ (coherentNat.evalAt_ofNatTrans
      (Functor.whiskerRight (freePairsDesc V hV k y) discrete) _ _)).trans ?_
    exact Eq.trans rfl (congrArg (fun t => (ConcreteCategory.hom t) y)
      (V.map_id ((((1 : ℕ), op k) : SegalGamma × _))))

/-- For a target whose values are discrete and constant in the directions after a `0`, a
symmetric monoidal strict n-category, and for every multi-index `k`, the evaluation functor at
the generating object of the free `Γ`-object is an isomorphism on the cells of multi-index `k`:
the functors out of the free object and their higher transformations are exactly the objects
and cells of `B⟨1⟩`, so replacing the represented objects by the walking cells loses nothing. -/
theorem isIso_component_eval_freeGamma_of_isConstantAfterZero
    (B : SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ Type) (hB : ∀ m, IsConstantAfterZero (B.obj m))
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsIso (coherentNat.component (symmMonoidalFun.eval
      (B ⋙ (Functor.whiskeringRight _ _ _).obj discrete) (freeGamma.generator n)) k) := by
  have hcurry : ∀ m, IsConstantAfterZero ((Functor.curry.obj (Functor.uncurry.obj B)).obj m) := by
    intro m i j l
    have e : ((Functor.curry.obj (Functor.uncurry.obj B)).obj m).map
        ((freezeFunctor i j).map (toZero l)).op =
        (B.obj m).map ((freezeFunctor i j).map (toZero l)).op := by
      simp
    rw [e]
    exact hB m i j l
  let G := Functor.uncurry.obj (B ⋙ (Functor.whiskeringRight _ _ _).obj discrete)
  have hiso : IsIso (coherentNat.precomp (freePairsHom k.unop) G) :=
    ⟨coherentNat.precomp (freePairsInv k.unop) _,
      by rw [← coherentNat.precomp_comp]; exact coherentNat.precomp_id _ _,
      by rw [← coherentNat.precomp_comp]; exact coherentNat.precomp_id _ _⟩
  have h := isIso_evalAt_freePairs (Functor.uncurry.obj B) hcurry k.unop
  rw [component_eval]
  have e := coherentNat.precomp_evalAt (G := G) (freePairsHom k.unop)
    (((1 : ℕ), k) : SegalGamma × _) (𝟙 _, ULift.up (Quot.mk _ (𝟙 k.unop)))
  exact e ▸ IsIso.comp_isIso' hiso h

/-! ### Targets that are globular up to weak equivalence -/

section Globular

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The cells of multi-index `k` of the pairs with all collapses map to those of the source
diagram of the functors out of the free `Γ`-object. -/
def allPairsHom (k : Fin n → SimplexCategory) :
    GlobularYoneda.pairs (C := SegalGamma) (1 : ℕ) k Set.univ ⋙ discrete ⟶ freeSource k where
  app d := { app := fun c => ↾fun x => (x.1, ULift.up (Quot.lift (Quot.mk _)
              (fun _ _ h => h.elim (congrArg _) fun ⟨p, _, hp, hc⟩ =>
                Quot.sound ⟨p.1, hp, p.2, hc⟩) x.2))
             naturality := fun _ _ _ => rfl }
  naturality := by
    rintro d d' u
    ext c ⟨γ, ⟨f⟩⟩
    rfl

/-- The inverse of `allPairsHom`: two morphisms with the same cell have the same class. -/
def allPairsInv (k : Fin n → SimplexCategory) :
    freeSource k ⟶ GlobularYoneda.pairs (C := SegalGamma) (1 : ℕ) k Set.univ ⋙ discrete where
  app d := { app := fun c => ↾fun x => (x.1, Quot.map (fun f => f)
              (fun _ _ ⟨i, hi, c, hc⟩ => Or.inr ⟨⟨i, c⟩, trivial, hi, hc⟩) x.2.down)
             naturality := fun _ _ _ => rfl }
  naturality := by
    rintro d d' u
    ext c ⟨γ, ⟨⟨f⟩⟩⟩
    rfl

/-- The walking cells lose nothing up to weak equivalence: for every number of directions, every
multi-index `k` and every target with Kan levels whose value at `⟨1⟩` is globular, that is
essentially constant in the directions after a `0`, the component at `k` of the evaluation
functor at the generating object of the free `Γ`-object is a weak homotopy equivalence. -/
theorem isWeakEquivalence_component_eval_freeGamma_of_globular
    (hK : ∀ m k, SSet.KanComplex ((B.obj m).obj k))
    (hB : ∀ (i : Fin n) (l : Fin n → SimplexCategory),
      IsEssentiallyConstant ((freezeFunctor i l).op ⋙ B.obj (1 : ℕ)))
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (coherentNat.component
      (symmMonoidalFun.eval B (freeGamma.generator n)) k) := by
  have hiso : IsIso (coherentNat.precomp (allPairsHom k.unop) (Functor.uncurry.obj B)) := by
    refine ⟨coherentNat.precomp (allPairsInv k.unop) _, ?_, ?_⟩
    · rw [← coherentNat.precomp_comp,
        show allPairsInv k.unop ≫ allPairsHom k.unop = 𝟙 _ from by
          ext d c ⟨γ, ⟨⟨f⟩⟩⟩ <;> rfl, coherentNat.precomp_id]
    · rw [← coherentNat.precomp_comp,
        show allPairsHom k.unop ≫ allPairsInv k.unop = 𝟙 _ from by
          ext d c ⟨γ, ⟨f⟩⟩; rfl, coherentNat.precomp_id]
  have h := GlobularYoneda.isWeakEquivalence_evalAt_point (C := SegalGamma) (e := (1 : ℕ))
    (G := Functor.uncurry.obj B) k.unop (fun d => hK d.1 d.2) fun i l m => by
      have e : (Functor.uncurry.obj B).map ((𝟙 _, ((freezeFunctor i l).map (toZero m)).op) :
          (((1 : ℕ), op ((freezeFunctor i l).obj (zeroIndex n))) : SegalGamma × _) ⟶
            ((1 : ℕ), op ((freezeFunctor i l).obj m))) =
          (B.obj (1 : ℕ)).map ((freezeFunctor i l).map (toZero m)).op := by simp
      rw [e]
      exact hB i l m
  have h' := (isWeakEquivalence_of_isIso
    (coherentNat.precomp (allPairsHom k.unop) (Functor.uncurry.obj B))).comp h
  rw [coherentNat.precomp_evalAt] at h'
  rw [component_eval]
  exact h'

/-- The diagram with the represented multi-simplicial sets in place of the walking cells. -/
def representedFun (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    NUpleSimplicialSpace.{0} n where
  obj k := coherentNat (GlobularYoneda.pairs (C := SegalGamma) (1 : ℕ) k.unop ∅ ⋙ discrete)
    (Functor.uncurry.obj B)
  map {k k'} f := coherentNat.precomp (Functor.whiskerRight
    (GlobularYoneda.pairsMap (C := SegalGamma) (1 : ℕ) f.unop fun _ _ h =>
      Or.inl (congrArg (· ≫ f.unop)
        (h.resolve_right fun ⟨_, hp, _⟩ => Set.notMem_empty _ hp))) discrete) _
  map_id k := by
    refine Eq.trans (congrArg (fun α => coherentNat.precomp α _) ?_) (coherentNat.precomp_id _ _)
    ext d c ⟨γ, ⟨f⟩⟩
    exact Prod.ext rfl (congrArg (Quot.mk _) (Category.comp_id f))
  map_comp f g := by
    rw [← coherentNat.precomp_comp]
    refine congrArg (fun α => coherentNat.precomp α _) ?_
    ext d c ⟨γ, ⟨h⟩⟩
    exact Prod.ext rfl (congrArg (Quot.mk _) (Category.assoc h _ _).symm)

/-- Restriction from the walking cells to the represented multi-simplicial sets. -/
def toRepresentedFun (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    symmMonoidalFun (freeGamma n) B ⟶ representedFun B where
  app k := coherentNat.precomp (Functor.whiskerRight
    (GlobularYoneda.pairsMap (C := SegalGamma) (1 : ℕ)
      (A := (∅ : Set (Σ j, Fin ((k.unop j).len + 1))))
      (B := Set.univ) (𝟙 k.unop) fun _ _ h =>
        Or.inl (congrArg (· ≫ 𝟙 k.unop)
          (h.resolve_right fun ⟨_, hp, _⟩ => Set.notMem_empty _ hp))) discrete ≫
      allPairsHom k.unop) _
  naturality k k' f := by
    refine (coherentNat.precomp_comp _ _ _).symm.trans
      (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
    refine congrArg (fun α => coherentNat.precomp α _) ?_
    ext d c ⟨γ, ⟨g⟩⟩
    · rfl
    · refine ULift.ext _ _ ?_
      show Quot.mk _ ((g ≫ 𝟙 k'.unop) ≫ f.unop) = Quot.mk _ ((g ≫ f.unop) ≫ 𝟙 k.unop)
      rw [Category.comp_id, Category.comp_id]

/-- A cell of `B⟨1⟩` gives the strict transformation out of the represented multi-simplicial
set that it classifies. -/
def ofCell (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    B.obj (1 : ℕ) ⟶ representedFun B where
  app k := (GlobularYoneda.pointUniversal (C := SegalGamma) (1 : ℕ) k.unop ∅
    fun _ _ h => h.resolve_right fun ⟨_, hp, _⟩ => Set.notMem_empty _ hp).coherentNatSection
      (Functor.uncurry.obj B)
  naturality k k' f := by
    ext Δ y
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext q ⟨⟨γ, ⟨g⟩⟩, t, κ⟩
    let G := Functor.uncurry.obj B
    let a : σ.left ⟶ σ.right := σ.hom
    let φ : (((1 : ℕ), k) : SegalGamma × _) ⟶ ((1 : ℕ), k') :=
      (@CategoryStruct.id SegalGamma _ (1 : ℕ), f)
    have e₁ : G.map φ = (B.obj (1 : ℕ)).map f := by simp [G, φ]
    have e₂ : SSet.yonedaEquiv.symm ((G.map φ).app Δ y) = SSet.yonedaEquiv.symm y ≫ G.map φ :=
      (SSet.yonedaEquiv_symm_comp y (G.map φ)).symm
    change (G.map (((γ, g.op) : (((1 : ℕ), k') : SegalGamma × _) ⟶ σ.left) ≫ a)).app q
        ((SSet.yonedaEquiv.symm (((B.obj (1 : ℕ)).map f).app Δ y)).app q κ) =
      (G.map (((γ, (g ≫ f.unop).op) : (((1 : ℕ), k) : SegalGamma × _) ⟶ σ.left) ≫ a)).app q
        ((SSet.yonedaEquiv.symm y).app q κ)
    rw [← e₁, e₂]
    let b : (((1 : ℕ), k') : SegalGamma × _) ⟶ σ.left := (γ, g.op)
    let c : (((1 : ℕ), k) : SegalGamma × _) ⟶ σ.left := (γ, (g ≫ f.unop).op)
    have e₃ : φ ≫ b = c := Prod.ext (Category.id_comp γ) rfl
    have e₄ : G.map φ ≫ G.map (b ≫ a) = G.map (c ≫ a) := by
      rw [← G.map_comp, ← e₃, Category.assoc]
    exact congrArg (fun ψ : SSet.stdSimplex.obj Δ.unop ⟶ G.obj σ.right => ψ.app q κ)
      ((Category.assoc _ _ _).trans (congrArg (SSet.yonedaEquiv.symm y ≫ ·) e₄))

/-- Out of the free `Γ`-object into a symmetric monoidal complete n-fold Segal space, the
functors form a complete n-fold Segal space. -/
theorem isCompleteNFoldSegal_symmMonoidalFun_freeGamma (hB : IsSymmetricMonoidalComplete B) :
    IsCompleteNFoldSegal (symmMonoidalFun (freeGamma n) B) := by
  have hK : ∀ m k, SSet.KanComplex ((B.obj m).obj k) := fun m k => (hB.2 m).2.1 k.unop
  have hd : ∀ d, SSet.KanComplex ((Functor.uncurry.obj B).obj d) := fun d => hK d.1 d.2
  have hR : ∀ k, IsWeakEquivalence ((ofCell B).app k) := fun k => by
    let U := GlobularYoneda.pointUniversal (C := SegalGamma) (1 : ℕ) k.unop ∅
      fun _ _ h => h.resolve_right fun ⟨_, hp, _⟩ => Set.notMem_empty _ hp
    have hS : IsWeakEquivalence (U.coherentNatSection (Functor.uncurry.obj B)) := by
      refine IsWeakEquivalence.of_comp_right (U.isWeakEquivalence_evalAt _) ?_
      rw [U.coherentNatSection_evalAt]
      exact isWeakEquivalence_id _
    exact hS
  have hT : ∀ k, IsWeakEquivalence ((toRepresentedFun B).app k) := fun k => by
    refine IsWeakEquivalence.of_comp_right ((GlobularYoneda.pointUniversal (C := SegalGamma)
      ((1 : ℕ) : SegalGamma) k.unop ∅
        fun _ _ h => h.resolve_right fun ⟨_, hp, _⟩ =>
          Set.notMem_empty _ hp).isWeakEquivalence_evalAt _) ?_
    have h := isWeakEquivalence_component_eval_freeGamma_of_globular hK
      (fun i l => (hB.1.1 (1 : ℕ)).2 i l) k
    rw [component_eval] at h
    erw [coherentNat.precomp_evalAt]
    exact h
  exact (isCompleteNFoldSegal_iff_of_isWeakEquivalence (toRepresentedFun B) hT
    (fun _ => coherentNat.kanComplex_of_kanComplex hd)
    (fun _ => coherentNat.kanComplex_of_kanComplex hd)).2
    ((isCompleteNFoldSegal_iff_of_isWeakEquivalence (ofCell B) hR (hK _)
      (fun _ => coherentNat.kanComplex_of_kanComplex hd)).1 (hB.2 (1 : ℕ)))

/-- Into a symmetric monoidal complete n-fold Segal space the walking cells lose nothing: at
every multi-index evaluation at the generating object of the free `Γ`-object is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_component_eval_freeGamma_of_isSymmetricMonoidalComplete
    (hB : IsSymmetricMonoidalComplete B) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (coherentNat.component
      (symmMonoidalFun.eval B (freeGamma.generator n)) k) :=
  isWeakEquivalence_component_eval_freeGamma_of_globular
    (fun m k => (hB.2 m).2.1 k.unop) (fun i l => (hB.1.1 (1 : ℕ)).2 i l) k

end Globular

/-! ### The walking 2-cell -/

/-- The two parallel arrows of the walking cell of the multi-index `(1, 1)`, the free 2-cell,
are different: the cells of the pairs `(id, 0)` and `(id, 1)`, the identity 2-cells of the two
arrows, are not identified.  Over an arrow in the first direction the second direction is not
collapsed. -/
theorem cell_one_one_arrow_ne :
    (Quot.mk NUpleSimplicialSpace.CellRel
        (fun j => if j = 0 then 𝟙 ⦋1⦌ else SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) :
      ((NUpleSimplicialSpace.cellSet 2).obj fun _ => ⦋1⦌).obj (op fun _ => ⦋1⦌)) ≠
      Quot.mk NUpleSimplicialSpace.CellRel
        (fun j => if j = 0 then 𝟙 ⦋1⦌ else SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) := by
  have hid : ∀ c : Fin 2, 𝟙 (⦋1⦌ : SimplexCategory) ≠ SimplexCategory.const ⦋1⦌ ⦋1⦌ c := by
    intro c e
    have h0 := congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => g.toOrderHom 0) e
    have h1 := congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => g.toOrderHom 1) e
    exact absurd (h0.trans h1.symm) (by decide)
  let f₀ : (fun _ : Fin 2 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋1⦌ :=
    fun j => if j = 0 then 𝟙 ⦋1⦌ else SimplexCategory.const ⦋1⦌ ⦋1⦌ 0
  have key : ∀ a b : (fun _ : Fin 2 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋1⦌,
      NUpleSimplicialSpace.CellRel a b → (a = f₀) = (b = f₀) := by
    rintro a b ⟨i, hab, c, hc⟩
    have h0 : a 0 = b 0 := hab 0 (Fin.zero_le i)
    fin_cases i
    · refine propext ⟨fun e => ?_, fun e => ?_⟩
      · exact absurd ((congrFun e 0).symm.trans hc) (hid c)
      · exact absurd ((congrFun e 0).symm.trans (h0.symm.trans hc)) (hid c)
    · have e : a = b := funext fun j => hab j (Fin.le_last j)
      rw [e]
  intro h
  have h' := congrArg (Quot.lift (fun a => a = f₀) key) h
  have e := congrFun (h'.mp rfl) 1
  have h1 := congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => (g.toOrderHom 0 : ℕ)) e
  exact absurd (show (1 : ℕ) = 0 from h1) Nat.one_ne_zero

/-- The source object of the walking cell of the multi-index `(1, 1)` is one cell: over the
vertex `0` of the first direction the second direction is collapsed, so that the vertices
`(0, 0)` and `(0, 1)` of the square give the same cell. -/
theorem cell_one_one_vertex_eq :
    (Quot.mk NUpleSimplicialSpace.CellRel (fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :
      ((NUpleSimplicialSpace.cellSet 2).obj fun _ => ⦋1⦌).obj (op (zeroIndex 2))) =
      Quot.mk NUpleSimplicialSpace.CellRel
        (fun j => if j = 0 then SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
          else SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
  Quot.sound ⟨0, fun j hj => by rw [Fin.le_zero_iff.mp hj]; rfl, 0, rfl⟩

/-- The source and the target object of the walking cell of the multi-index `(1, 1)` are
different cells. -/
theorem cell_one_one_vertex_ne :
    (Quot.mk NUpleSimplicialSpace.CellRel (fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :
      ((NUpleSimplicialSpace.cellSet 2).obj fun _ => ⦋1⦌).obj (op (zeroIndex 2))) ≠
      Quot.mk NUpleSimplicialSpace.CellRel (fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
  intro h
  have h' := congrArg (Quot.lift (fun a : zeroIndex 2 ⟶ fun _ => ⦋1⦌ => a 0)
    fun a b ⟨i, hab, _⟩ => hab 0 (Fin.zero_le i)) h
  have h1 := congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => (g.toOrderHom 0 : ℕ)) h'
  exact absurd (show (0 : ℕ) = 1 from h1) Nat.zero_ne_one

/-- A 2-cell between symmetric monoidal functors has a source arrow and a target arrow, and the
evaluation functor tells them apart: for the constant `Γ`-object at the free 2-cell, with two
directions, there is a cell `W` of the multi-index `(1, 1)` of the space of symmetric monoidal
endofunctors such that the component at `(1, 1)` of the evaluation functor takes different values
on the identity 2-cells of the source arrow and of the target arrow of `W`, its restrictions
along the maps `(id, 0)` and `(id, 1)` of multi-indices.  Over an arrow in the first direction the
cells of the functor space are not constant in the second direction. -/
theorem exists_component_eval_map_arrow_ne :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (p : (B.obj (1 : ℕ)).Obj)
      (W : ((symmMonoidalFun B B).obj (op fun _ => ⦋1⦌)) _⦋0⦌),
      (coherentNat.component (symmMonoidalFun.eval B p) (op fun _ => ⦋1⦌)).app (op ⦋0⦌)
          (((symmMonoidalFun B B).map (Quiver.Hom.op
            (fun j => if j = 0 then 𝟙 ⦋1⦌ else SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) :
              op (fun _ : Fin 2 => (⦋1⦌ : SimplexCategory)) ⟶ op fun _ => ⦋1⦌)).app (op ⦋0⦌) W) ≠
        (coherentNat.component (symmMonoidalFun.eval B p) (op fun _ => ⦋1⦌)).app (op ⦋0⦌)
          (((symmMonoidalFun B B).map (Quiver.Hom.op
            (fun j => if j = 0 then 𝟙 ⦋1⦌ else SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) :
              op (fun _ : Fin 2 => (⦋1⦌ : SimplexCategory)) ⟶ op fun _ => ⦋1⦌)).app (op ⦋0⦌)
            W) := by
  let K : Fin 2 → SimplexCategory := fun _ => ⦋1⦌
  let X : NUpleSimplicialSpace.{0} 2 := (NUpleSimplicialSpace.cell.{0} 2).obj K
  let B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 := (Functor.const SegalGamma).obj X
  let P := CategoryTheory.Prod.snd SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ
  let ι : P ⋙ X ⟶ Functor.uncurry.obj B :=
    { app := fun d => 𝟙 _
      naturality := by
        rintro ⟨m, l⟩ ⟨m', l'⟩ ⟨γ, θ⟩
        simp [Functor.uncurry, B, P] }
  let τ : Functor.uncurry.obj B ⊗ (P ⋙ X) ⟶ Functor.uncurry.obj B := snd _ _ ≫ ι
  let W : ((symmMonoidalFun B B).obj (op K)) _⦋0⦌ := coherentNat.ofNatTrans τ
  let p : (B.obj (1 : ℕ)).Obj := ULift.up (Quot.mk _ fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  let d : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ := ((1 : ℕ), op K)
  have key : ∀ f : K ⟶ K,
      (coherentNat.component (symmMonoidalFun.eval B p) (op K)).app (op ⦋0⦌)
        (((symmMonoidalFun B B).map (Quiver.Hom.op f : op K ⟶ op K)).app (op ⦋0⦌) W) =
      (ULift.up (Quot.mk _ f) : (X.obj (op K)) _⦋0⦌) := by
    intro f
    rw [component_eval]
    refine (congrArg (fun t => t.app (op ⦋0⦌) W) (coherentNat.precomp_evalAt
      (G := Functor.uncurry.obj B) (Functor.uncurry.obj B ◁ Functor.whiskerLeft P
        ((NUpleSimplicialSpace.cell.{0} 2).map f)) d
      (symmMonoidalFun.evalVertex B p (op K)))).trans ?_
    refine (coherentNat.evalAt_ofNatTrans τ d _).trans ?_
    exact congrArg (fun g => ULift.up (Quot.mk _ g)) (Category.id_comp f)
  refine ⟨B, p, W, fun h => cell_one_one_arrow_ne ?_⟩
  exact congrArg ULift.down (((key _).symm.trans h).trans (key _))

/-- The n-uple simplicial space of symmetric monoidal functors is not constant in the second
direction over an arrow in the first: with two directions there is a cell `W` of the multi-index
`(1, 1)`, a 2-cell between symmetric monoidal functors, whose restrictions along the maps
`(id, 0)` and `(id, 1)` of multi-indices, the identity 2-cells of its source arrow and of its
target arrow, are different cells. -/
theorem exists_map_arrow_ne :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
      (W : ((symmMonoidalFun B B).obj (op fun _ => ⦋1⦌)) _⦋0⦌),
      ((symmMonoidalFun B B).map (Quiver.Hom.op
          (fun j => if j = 0 then 𝟙 ⦋1⦌ else SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) :
            op (fun _ : Fin 2 => (⦋1⦌ : SimplexCategory)) ⟶ op fun _ => ⦋1⦌)).app (op ⦋0⦌) W ≠
        ((symmMonoidalFun B B).map (Quiver.Hom.op
          (fun j => if j = 0 then 𝟙 ⦋1⦌ else SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) :
            op (fun _ : Fin 2 => (⦋1⦌ : SimplexCategory)) ⟶ op fun _ => ⦋1⦌)).app (op ⦋0⦌) W := by
  obtain ⟨B, p, W, h⟩ := exists_component_eval_map_arrow_ne
  exact ⟨B, W, fun e => h (congrArg
    ((coherentNat.component (symmMonoidalFun.eval B p) (op fun _ => ⦋1⦌)).app (op ⦋0⦌)) e)⟩

/-! ### A symmetric monoidal functor that is not strict -/

section NotStrict

variable {D : Type} [SmallCategory D]

/-- A map from the nerve of `D` to `Y` gives, for every source diagram `F`, a homotopy coherent
transformation from `F` to the constant diagram at `Y` whose value at every vertex of `F(d)` is
the image of the vertex `d` of the nerve. -/
theorem exists_evalAt_eq_nerve_map (F : D ⥤ SSet.{0}) (Y : SSet.{0}) (g : nerve D ⟶ Y) :
    ∃ φ : (coherentNat F ((Functor.const D).obj Y)) _⦋0⦌, ∀ (d : D) (x : F.obj d _⦋0⦌),
      (coherentNat.evalAt d x).app (op ⦋0⦌) φ = g.app (op ⦋0⦌) (ComposableArrows.mk₀ d) := by
  obtain ⟨φ₀, hφ₀⟩ := CoherentNatSanity.exists_of_nerve_map Y g
  let τ : F ⟶ (Functor.const D).obj (Δ[0] : SSet.{0}) :=
    { app := fun d => SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  refine ⟨(coherentNat.precomp τ _).app (op ⦋0⦌) φ₀, fun d x => ?_⟩
  have h := congrArg (fun t => t.app (op ⦋0⦌) φ₀)
    (coherentNat.precomp_evalAt (G := (Functor.const D).obj Y) τ d x)
  refine h.trans ?_
  have e : (τ.app d).app (op ⦋0⦌) x = SSet.stdSimplex.obj₀Equiv.symm 0 :=
    SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rw [e]
  exact CoherentNatSanity.evalAt_of_nerve_map Y g φ₀ hφ₀ d

/-- The `Γ`-object that is constant at the nerve of the contractible groupoid on the two objects
`false` and `true`: a presentation of the trivial symmetric monoidal ∞-groupoid with two objects
joined by an isomorphism. -/
def pairGamma (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  (Functor.const _).obj ((Functor.const _).obj (nerve (Codiscrete Bool)))

/-- The diagram of `pairGamma` over the product of Segal's category with the multi-indices is
the constant diagram. -/
def pairGammaHom (n : ℕ) :
    (Functor.const (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)).obj (nerve (Codiscrete Bool)) ⟶
      Functor.uncurry.obj (pairGamma n) where
  app d := 𝟙 _
  naturality := by
    rintro ⟨m, l⟩ ⟨m', l'⟩ ⟨γ, θ⟩
    simp [Functor.uncurry, pairGamma]

/-- The map from the nerve of the product of Segal's category with the multi-indices to the
nerve of the contractible groupoid on two objects that sends `(⟨m⟩, l)` to `true` when `m` is
not zero and to `false` when it is. -/
def pairNerveMap (n : ℕ) :
    nerve (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ nerve (Codiscrete Bool) :=
  nerveMap (Codiscrete.functor fun d => decide ((show ℕ from d.1) ≠ 0))

/-- A symmetric monoidal functor need not be strict: into the `Γ`-object constant at the
contractible groupoid on two objects there is a homotopy coherent map of `Γ`-objects, out of the
`Γ`-object corepresented by `⟨1⟩`, that is the object of no natural transformation.  The one
constructed sends the object of the level `⟨0⟩` to `false` and the objects of the level `⟨1⟩` to
`true`, whereas a natural transformation into a constant `Γ`-object takes the same value on the
object of the level `⟨0⟩` and on its image, the unit object of the level `⟨1⟩`. -/
theorem exists_obj_ne_ofNatTrans (n : ℕ) :
    ∃ Z : (symmMonoidalFun (freeGamma n) (pairGamma n)).Obj,
      ∀ F : freeGamma n ⟶ pairGamma n, Z ≠ symmMonoidalFun.ofNatTrans F := by
  obtain ⟨φ, hφ⟩ := exists_evalAt_eq_nerve_map (freeSource (zeroIndex n)) _ (pairNerveMap n)
  refine ⟨(coherentNat.postcomp _ (pairGammaHom n)).app (op ⦋0⦌) φ, fun F h => ?_⟩
  -- the two objects and the arrow between them
  let d₀ : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((0 : ℕ), op (zeroIndex n))
  let d₁ : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((1 : ℕ), op (zeroIndex n))
  let ι : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) :=
    InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl }
  let ζ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) :=
    InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl }
  let f : d₀ ⟶ d₁ := (ι, 𝟙 _)
  let x₀ : (freeSource (zeroIndex n)).obj d₀ _⦋0⦌ :=
    ⟨ζ, ULift.up (Quot.mk _ (toZero (zeroIndex n)))⟩
  let x₁ : (freeSource (zeroIndex n)).obj d₁ _⦋0⦌ := ((freeSource (zeroIndex n)).map f).app _ x₀
  -- the values of the coherent map
  have v : ∀ (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
      (x : (freeSource (zeroIndex n)).obj d _⦋0⦌),
      (coherentNat.evalAt d x).app (op ⦋0⦌)
          ((coherentNat.postcomp _ (pairGammaHom n)).app (op ⦋0⦌) φ) =
        (pairNerveMap n).app (op ⦋0⦌) (ComposableArrows.mk₀ d) := by
    intro d x
    have h1 := congrArg (fun t => t.app (op ⦋0⦌) φ)
      (coherentNat.postcomp_evalAt (F := freeSource (zeroIndex n)) (pairGammaHom n) d x)
    refine h1.trans ?_
    exact hφ d x
  have v₀ := v d₀ x₀
  have v₁ := v d₁ x₁
  rw [h] at v₀ v₁
  erw [coherentNat.evalAt_ofNatTrans] at v₀ v₁
  -- naturality of the strict map
  have hnat := congrArg (fun t => t.app (op ⦋0⦌) x₀)
    ((fst (Functor.uncurry.obj (freeGamma n))
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell n).obj (zeroIndex n)) ≫
      Functor.uncurry.map F).naturality f)
  have hid : (Functor.uncurry.obj (pairGamma n)).map f = 𝟙 _ := by
    simp [Functor.uncurry, pairGamma]
  rw [hid] at hnat
  have key := v₁.symm.trans (hnat.trans v₀)
  have key' := congrArg (fun σ : ComposableArrows (Codiscrete Bool) 0 => (σ.obj 0).as) key
  exact Bool.noConfusion (show true = false from key')

end NotStrict

/-! ### The evaluation functor on objects: values -/

/-- The universal property of the free symmetric monoidal ∞-groupoid on one object, for the
evaluation functor: on the spaces of objects, the evaluation functor at the generating object of
the `Γ`-object corepresented by `⟨1⟩` is a weak homotopy equivalence, for every target `B`. -/
theorem isWeakEquivalence_component_eval_freeGamma
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    IsWeakEquivalence (coherentNat.component
      (symmMonoidalFun.eval B (freeGamma.generator n)) (op (zeroIndex n))) :=
  isWeakEquivalence_evalObj_freeGamma B

section Monoid

variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]

/-- Between the `Γ`-objects of two commutative monoids the evaluation functors are additive in
the object: on a symmetric monoidal functor `Z`, the evaluation functor at `a + b` takes the
sum of the values of those at `a` and at `b`. -/
theorem component_eval_add
    (Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj) (a b : M) :
    gammaConst.toElement ((coherentNat.component
        (symmMonoidalFun.eval ((gammaConst n).obj (AddCommMonCat.of N))
          (gammaConst.ofElement n (op (zeroIndex n)) (a + b))) (op (zeroIndex n))).app
        (op ⦋0⦌) Z) =
      gammaConst.toElement ((coherentNat.component
        (symmMonoidalFun.eval ((gammaConst n).obj (AddCommMonCat.of N))
          (gammaConst.ofElement n (op (zeroIndex n)) a)) (op (zeroIndex n))).app (op ⦋0⦌) Z) +
      gammaConst.toElement ((coherentNat.component
        (symmMonoidalFun.eval ((gammaConst n).obj (AddCommMonCat.of N))
          (gammaConst.ofElement n (op (zeroIndex n)) b)) (op (zeroIndex n))).app (op ⦋0⦌) Z) :=
  evalObj_add Z a b

/-- On the identity functor of the `Γ`-object of a commutative monoid, the evaluation functor
at the object `a` takes the value `a`. -/
theorem component_eval_id_gammaConst (a : M) :
    gammaConst.toElement ((coherentNat.component
        (symmMonoidalFun.eval ((gammaConst n).obj (AddCommMonCat.of M))
          (gammaConst.ofElement n (op (zeroIndex n)) a)) (op (zeroIndex n))).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans (𝟙 ((gammaConst n).obj (AddCommMonCat.of M))))) = a :=
  evalObj_id_gammaConst a

/-- No symmetric monoidal functor from the natural numbers to themselves has the map
`a ↦ a + 1`, which is not additive, as the values of its evaluation functors on objects. -/
theorem not_exists_component_eval_succ :
    ¬ ∃ Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of ℕ))
      ((gammaConst n).obj (AddCommMonCat.of ℕ))).Obj,
      ∀ a : ℕ, gammaConst.toElement ((coherentNat.component
        (symmMonoidalFun.eval ((gammaConst n).obj (AddCommMonCat.of ℕ))
          (gammaConst.ofElement n (op (zeroIndex n)) a)) (op (zeroIndex n))).app
        (op ⦋0⦌) Z) = a + 1 :=
  not_exists_evalObj_succ

/-- The evaluation functor depends on the object of `A⟨1⟩` at which it is taken, and not only
on the level `⟨0⟩`: there are `Γ`-objects `A`, `B`, the `Γ`-objects of the natural numbers, whose
level `A⟨0⟩` has a single object, a symmetric monoidal functor `Z` and two objects `p`, `q` such
that the evaluation functors at `p` and at `q` take different values on `Z`. -/
theorem exists_component_eval_ne_of_subsingleton (n : ℕ) :
    ∃ (A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (Z : (symmMonoidalFun A B).Obj) (p q : _),
      Subsingleton (A.obj (0 : ℕ)).Obj ∧
        (coherentNat.component (symmMonoidalFun.eval B p) (op (zeroIndex n))).app (op ⦋0⦌) Z ≠
          (coherentNat.component (symmMonoidalFun.eval B q) (op (zeroIndex n))).app (op ⦋0⦌) Z :=
  exists_evalObj_ne_of_subsingleton n

end Monoid

/-! ### Into a symmetric monoidal target -/

/-- The values of a homotopy coherent map `Z` of `Γ`-objects are natural up to a path along the
maps of Segal's category, for all sources and targets: for `γ : ⟨m⟩ ⟶ ⟨m'⟩` and a vertex `x` of
the level `k` of `A⟨m⟩`, the value of `Z` at the image of `x` under `γ` lies in the path
component of the image under `γ` of the value of `Z` at `x`. -/
theorem π₀_mk_coherentHom_evalAt_map {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {m m' : SegalGamma} (γ : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((A.obj m).obj k) _⦋0⦌) (Z : (symmMonoidalFun A B).Obj) :
    SSet.π₀.mk
        ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj B) ((m', k) : SegalGamma × _)
          (((A.map γ).app k).app _ x)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk (((B.map γ).app k).app _
        ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj B)
          ((m, k) : SegalGamma × _) x).app (op ⦋0⦌) Z)) := by
  have h := π₀_mk_evalAt_map
    (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    (G := Functor.uncurry.obj B) Z (d := ((m, k) : SegalGamma × _))
    (d' := ((m', k) : SegalGamma × _))
    ((γ, 𝟙 k) : ((m, k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ (m', k))
    ⟨x, ULift.up (Quot.mk _ (toZero k.unop))⟩
  have e2 : (Functor.uncurry.obj B).map
      ((γ, 𝟙 k) : ((m, k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ (m', k)) =
      (B.map γ).app k := by
    simp [Functor.uncurry]
  rw [e2] at h
  refine Eq.trans (congrArg (fun v => SSet.π₀.mk ((coherentNat.evalAt
    (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    (G := Functor.uncurry.obj B) ((m', k) : SegalGamma × _) v).app (op ⦋0⦌) Z)) ?_) h
  refine Prod.ext ?_ ?_
  · simp [Functor.uncurry]
    rfl
  · exact congrArg (fun f => ULift.up (Quot.mk _ f)) (Category.id_comp _).symm

/-- Into a symmetric monoidal target `B`, a symmetric monoidal functor `Z` preserves the unit up
to a path, on the cells of every multi-index `k`: its value at the unit given by a vertex `a`
of the level `k` of `A⟨0⟩`, the image of `a` under `⟨0⟩ ⟶ ⟨1⟩`, lies in the path component of
the unit given by any vertex `b` of the level `k` of `B⟨0⟩`. -/
theorem π₀_mk_evalAt_fromZero {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hB : IsSymmetricMonoidal B) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (Z : (symmMonoidalFun A B).Obj) (a : ((A.obj (0 : ℕ)).obj k) _⦋0⦌)
    (b : ((B.obj (0 : ℕ)).obj k) _⦋0⦌) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt B k
        (((A.map SegalGamma.fromZero).app k).app _ a)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk (((B.map SegalGamma.fromZero).app k).app _ b) := by
  have hw : SSet.π₀.mk
      ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj B)
        (((0 : ℕ), k) : SegalGamma × _) a).app (op ⦋0⦌) Z) = SSet.π₀.mk b := by
    apply (hB.2 0 k).bijective_mapπ₀.1
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact π₀_mk_eq_of_forall_pi_π fun β => β.elim0
  refine (π₀_mk_coherentHom_evalAt_map SegalGamma.fromZero k a Z).trans ?_
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  exact congrArg _ hw

/-- Into a symmetric monoidal target `B`, a symmetric monoidal functor `Z` sends a unit object
into the path component of the unit objects: the case of the objects of
`π₀_mk_evalAt_fromZero`, for the evaluation functor on objects. -/
theorem π₀_mk_evalObj_fromZero {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hB : IsSymmetricMonoidal B) (Z : (symmMonoidalFun A B).Obj) (a : (A.obj (0 : ℕ)).Obj)
    (b : (B.obj (0 : ℕ)).Obj) :
    SSet.π₀.mk ((symmMonoidalFun.evalObj B
        (((A.map SegalGamma.fromZero).app (op (zeroIndex n))).app _ a)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk (((B.map SegalGamma.fromZero).app (op (zeroIndex n))).app _ b) := by
  rw [symmMonoidalFun.evalObj_eq]
  exact π₀_mk_evalAt_fromZero hB (op (zeroIndex n)) Z a b

/-- Into a symmetric monoidal target `B`, a symmetric monoidal functor `Z` preserves the product
up to a path, on the cells of every multi-index `k`.  A vertex `x` of the level `k` of `A⟨2⟩`
is a pair: its two components are its images under the two Segal morphisms `⟨2⟩ ⟶ ⟨1⟩`, and
its product is its image under the fold map `⟨2⟩ ⟶ ⟨1⟩`.  For every pair `y` of `B` whose two
components lie in the path components of the values of `Z` at the two components of `x`, the
value of `Z` at the product of `x` lies in the path component of the product of `y`. -/
theorem π₀_mk_evalAt_fold {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hB : IsSymmetricMonoidal B) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (Z : (symmMonoidalFun A B).Obj) (x : ((A.obj (2 : ℕ)).obj k) _⦋0⦌)
    (y : ((B.obj (2 : ℕ)).obj k) _⦋0⦌)
    (hy : ∀ β : Fin 2, SSet.π₀.mk (((B.map (SegalGamma.segalMorphism 2 β)).app k).app _ y) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt B k
        (((A.map (SegalGamma.segalMorphism 2 β)).app k).app _ x)).app (op ⦋0⦌) Z)) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt B k
        (((A.map SegalGamma.fold).app k).app _ x)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk (((B.map SegalGamma.fold).app k).app _ y) := by
  have hw : SSet.π₀.mk y = SSet.π₀.mk
      ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj B)
        (((2 : ℕ), k) : SegalGamma × _) x).app (op ⦋0⦌) Z) := by
    apply (hB.2 2 k).bijective_mapπ₀.1
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine π₀_mk_eq_of_forall_pi_π fun β => ?_
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, Limits.Pi.lift_π]
    exact (hy β).trans (π₀_mk_coherentHom_evalAt_map (SegalGamma.segalMorphism 2 β) k x Z)
  refine (π₀_mk_coherentHom_evalAt_map SegalGamma.fold k x Z).trans ?_
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  exact congrArg _ hw.symm

/-! ### Both source and target symmetric monoidal -/

section GammaConst

variable {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- A simplex of cells of functors between the `Γ`-objects of two commutative monoids takes the
same values at every cell of the walking cell. -/
theorem evalAt_gammaConst_cell {k : Fin n → SimplexCategory} {K : SSet.{u}}
    {φ : CoherentFamily (Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)) ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{u} n).obj k))
      (Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of N))) K}
    (hφ : φ.IsCoherent) (j : ℕ) (l : Fin n → SimplexCategory) (a : Fin j → M) (f : l ⟶ k) :
    φ.evalAt ((j, op l) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
        (a, ULift.up (Quot.mk _ f)) =
      φ.evalAt ((j, op k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
        (a, ULift.up (Quot.mk _ (𝟙 k))) := by
  have h := hφ.evalAt_map
    ((𝟙 _, f.op) : ((j, op k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ (j, op l))
    (hasConstantPaths_discrete _) (a, ULift.up (Quot.mk _ (𝟙 k)))
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (φ.evalAt _) (Prod.ext ?_ ?_)
    · simp [Functor.uncurry_obj_map]
      rfl
    · exact congrArg (fun g => ULift.up (Quot.mk _ g)) (Category.comp_id f).symm
  · refine Eq.trans ?_ (Category.comp_id _)
    congr 1
    simp [Functor.uncurry_obj_map]
    rfl

/-- Between the `Γ`-objects of two commutative monoids every cell of functors is degenerate: all
structure maps of the n-uple simplicial space of functors from the objects are isomorphisms. -/
theorem isIso_map_toZero_gammaConst (k : Fin n → SimplexCategory) :
    IsIso ((symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).map (toZero k).op) := by
  let X := symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))
  let v : zeroIndex n ⟶ k := fun i => SimplexCategory.const _ _ 0
  refine ⟨X.map v.op, ?_, ?_⟩
  · rw [← X.map_comp, ← X.map_id]
    exact congrArg X.map (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))
  · rw [← X.map_comp]
    ext Δ φ
    refine Subtype.ext (CoherentFamily.ext_of_evalAt_of_eq_discrete
      (V := fun d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ => Fin (show ℕ from d.1) → N)
      (fun d => rfl) ?_ φ.2 fun d x => ?_)
    · exact ((X.map (v.op ≫ (toZero k).op)).app Δ φ).2
    obtain ⟨j, ⟨l⟩⟩ := d
    obtain ⟨a, ⟨c⟩⟩ := x
    induction c using Quot.ind with
    | _ f =>
      refine (CoherentFamily.evalAt_precomp _ _ _ φ.1).trans ?_
      exact (evalAt_gammaConst_cell φ.2 j l a _).trans
        (evalAt_gammaConst_cell φ.2 j l a f).symm

/-- The symmetric monoidal functors between the `Γ`-objects of two commutative monoids, which
are symmetric monoidal complete n-fold Segal spaces, form a complete n-fold Segal space. -/
theorem isCompleteNFoldSegal_symmMonoidalFun_gammaConst (n : ℕ) (M N : Type u) [AddCommMonoid M]
    [AddCommMonoid N] :
    IsSymmetricMonoidalComplete ((gammaConst n).obj (AddCommMonCat.of M)) ∧
      IsSymmetricMonoidalComplete ((gammaConst n).obj (AddCommMonCat.of N)) ∧
      IsCompleteNFoldSegal (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
        ((gammaConst n).obj (AddCommMonCat.of N))) := by
  refine ⟨isSymmetricMonoidalComplete_gammaConst n M, isSymmetricMonoidalComplete_gammaConst n N,
    ?_⟩
  let X := symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))
  have : ∀ k, IsIso (X.constCoreMap.app k) := fun k => isIso_map_toZero_gammaConst k.unop
  have : IsIso X.constCoreMap := NatIso.isIso_of_isIso_app _
  have : SSet.KanComplex X.core := coherentNat.kanComplex_of_kanComplex fun d =>
    inferInstanceAs (SSet.KanComplex (discrete.obj (Fin (show ℕ from d.1) → N)))
  exact IsCompleteNFoldSegal.of_iso (asIso X.constCoreMap)
    (isCompleteNFoldSegal_const_of_kanComplex n X.core)

/-- The objects of the space of symmetric monoidal functors between the `Γ`-objects of two
commutative monoids are exactly the homomorphisms of monoids: for every homomorphism there is
one and only one symmetric monoidal functor with its values at the objects. -/
theorem existsUnique_evalObj_eq {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N) :
    ∃! Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj,
      ∀ a : M, gammaConst.toElement
        ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of N))
          (gammaConst.ofElement n (op (zeroIndex n)) a)).app (op ⦋0⦌) Z) = f a := by
  obtain ⟨Z, hZ⟩ := exists_evalObj_eq (n := n) f
  exact ⟨Z, hZ, fun W hW => gammaConst.functorValue_injective
    (funext fun a => (hW a).trans (hZ a).symm)⟩

end GammaConst

/-! ### Symmetric monoidal categories -/

/-- **Classification diagrams**: those of the symmetric monoidal categories of finite-dimensional
and of all vector spaces are symmetric monoidal complete Segal spaces, and the inclusion is an
object of the space of symmetric monoidal functors between them: it evaluates at a
finite-dimensional vector space to that vector space. -/
theorem exists_evalObj_fdVectGamma_eq (K : Type u) [Field K] :
    IsSymmetricMonoidalComplete (fdVectGamma K) ∧ IsSymmetricMonoidalComplete (vectGamma K) ∧
      ∃ F : (symmMonoidalFun (fdVectGamma K) (vectGamma K)).Obj,
        ∀ X : (TensorFamily.finiteDimensional K 1).FullSubcategory,
          isoNerveObj (C := TensorFamily K 1) ((symmMonoidalFun.evalObj (vectGamma K)
            (isoNervePoint X : ((fdVectGamma K).obj (1 : ℕ)).Obj)).app _ F) = X.obj :=
  ⟨⟨isSymmetricMonoidal_fdVectGamma K, isCompleteNFoldSegal_gammaNerve_obj _⟩,
    ⟨isSymmetricMonoidal_vectGamma K, isCompleteNFoldSegal_gammaNerve_obj _⟩,
    symmMonoidalFun.ofNatTrans (fdVectIncl K), fun X =>
      (congrArg (isoNerveObj (C := TensorFamily K 1))
        (evalObj_ofNatTrans (fdVectIncl K) (isoNervePoint X))).trans rfl⟩

/-! ### Evaluation is pinned down by naturality -/

/-- The only pointed maps from `⟨1⟩` to itself are the identity and the collapse. -/
theorem eq_id_or_eq_collapse (γ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :
    γ = 𝟙 _ ∨ γ = SegalGamma.collapse := by
  have h0 : γ.hom.toFun (0 : Fin 2) = (0 : Fin 2) := γ.hom.map_point
  rcases Fin.exists_fin_two.mp ⟨γ.hom.toFun (1 : Fin 2), rfl⟩ with h | h
  · right
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext i
    fin_cases i
    · exact h0
    · exact h
  · left
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext i
    fin_cases i
    · exact h0
    · exact h

/-- Naturality pins evaluation down: a family of maps from the spaces of objects of the functors
out of the free `Γ`-object to the spaces of objects of the targets that is natural in the target
is, on the functors given by natural transformations, evaluation at the generating object or
evaluation at the unit, the image of the generator under the collapse of `⟨1⟩`, with one choice
for all targets. -/
theorem evalObj_generator_or_unit_of_natural
    (e : ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n,
      (symmMonoidalFun (freeGamma n) B).core ⟶ (B.obj (1 : ℕ)).core)
    (he : ∀ {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (G : B ⟶ B'),
      coherentNat.postcomp _ (Functor.uncurry.map G) ≫ e B' =
        e B ≫ (G.app (1 : ℕ)).app (op (zeroIndex n))) :
    (∀ B (F : freeGamma n ⟶ B), (e B).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
        (symmMonoidalFun.evalObj B (freeGamma.generator n)).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans F)) ∨
      ∀ B (F : freeGamma n ⟶ B), (e B).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
        (symmMonoidalFun.evalObj B (SegalGamma.collapse : ((freeGamma n).obj (1 : ℕ)).Obj)).app
          (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) := by
  let x : ((freeGamma n).obj (1 : ℕ)).Obj :=
    (e (freeGamma n)).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 _))
  have key : ∀ B (F : freeGamma n ⟶ B), (e B).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      (symmMonoidalFun.evalObj B x).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) := by
    intro B F
    have hF : (coherentNat.postcomp _ (Functor.uncurry.map F)).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (freeGamma n))) = symmMonoidalFun.ofNatTrans F := by
      refine (coherentNat.postcomp_ofNatTrans _ _).trans ?_
      unfold symmMonoidalFun.ofNatTrans
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [evalObj_ofNatTrans, ← hF]
    exact congrArg (fun t => t.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 (freeGamma n))))
      (he F)
  rcases eq_id_or_eq_collapse x with h | h
  · left
    intro B F
    rw [key B F, h]
    rfl
  · right
    intro B F
    rw [key B F, h]

end MonoidalFunSanity

end HigherCat
