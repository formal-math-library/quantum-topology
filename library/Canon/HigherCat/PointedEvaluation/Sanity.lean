import Canon.HigherCat.PointedEvaluation
import Canon.HigherCat.Pointed.Sanity
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.Pointed

/-!
# Tests for evaluation of pointed maps at a vertex
-/

namespace HigherCat

namespace PointedEvaluationSanity

universe u

open CategoryTheory Simplicial Opposite PointedSanity

variable {N : ℕ}

/-- The value on maps that are pointed on the nose. If the underlying transformation of a point
of the space of pointed maps is a map `f` of `N`-uple simplicial spaces, then evaluation at `a`
takes that point to `f a`. -/
theorem evalAt_of_forget_eq {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) (f : A ⟶ C)
    (v : Δ[0] ⟶ pointedMapSpace j C x)
    (hv : v ≫ pointedMapSpace.forget j C x = SSet.const (coherentNat.ofNatTrans f))
    (K : (Fin N → SimplexCategory)ᵒᵖ) (a : A.obj K _⦋0⦌) :
    v ≫ pointedMapSpace.evalAt j C x K a = SSet.const ((f.app K).app (op ⦋0⦌) a) := by
  unfold pointedMapSpace.evalAt
  rw [← Category.assoc, hv, SSet.const_comp]
  exact congrArg SSet.const (coherentNat.evalAt_ofNatTrans f K a)

/-- Every map `f` that is constant at `x` on `A₀` is a point of the space of pointed maps, and
evaluation at `a` takes it to `f a`. -/
theorem exists_point_evalAt_of_strict {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) (f : A ⟶ C) (hf : j ≫ f = A₀.constAt x)
    (K : (Fin N → SimplexCategory)ᵒᵖ) (a : A.obj K _⦋0⦌) :
    ∃ v : Δ[0] ⟶ pointedMapSpace j C x,
      v ≫ pointedMapSpace.forget j C x = SSet.const (coherentNat.ofNatTrans f) ∧
        v ≫ pointedMapSpace.evalAt j C x K a = SSet.const ((f.app K).app (op ⦋0⦌) a) := by
  obtain ⟨v, hv⟩ := exists_point_of_strict j x f hf
  exact ⟨v, hv, evalAt_of_forget_eq j C x f v hv K a⟩

/-- The constant map at `x` is a pointed map, and its value at every vertex of the level `K` is
the degenerate image of `x` in that level. -/
theorem exists_point_evalAt_constAt {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) (K : (Fin N → SimplexCategory)ᵒᵖ)
    (a : A.obj K _⦋0⦌) :
    ∃ v : Δ[0] ⟶ pointedMapSpace j C x,
      v ≫ pointedMapSpace.forget j C x =
          SSet.const (coherentNat.ofNatTrans (A.constAt x)) ∧
        v ≫ pointedMapSpace.evalAt j C x K a =
          SSet.const ((C.map (toZero K.unop).op).app (op ⦋0⦌) x) := by
  obtain ⟨v, h1, h2⟩ := exists_point_evalAt_of_strict j C x (A.constAt x)
    (NUpleSimplicialSpace.comp_constAt j x) K a
  exact ⟨v, h1, h2.trans (congrArg SSet.const (constAt_app_vertex A x K a))⟩

/-- A pointed map takes the base to `x`, up to a path: evaluation at the image of a vertex `a`
of the level `K` of `A₀` is joined by a family of paths to the constant map at the degenerate
image of `x`. -/
theorem exists_path_evalAt_base {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) (K : (Fin N → SimplexCategory)ᵒᵖ)
    (a : (A₀.obj K) _⦋0⦌) :
    ∃ p : pointedMapSpace j C x ⟶ pathSpace (C.obj K),
      p ≫ pathSpace.ev _ 0 = pointedMapSpace.evalAt j C x K ((j.app K).app (op ⦋0⦌) a) ∧
        p ≫ pathSpace.ev _ 1 = SSet.const ((C.map (toZero K.unop).op).app (op ⦋0⦌) x) :=
  exists_path_evalAt j C x K a

/-- The path cannot be left out: the value at a vertex of the base need not be the chosen object.
In the constant diagram at the interval `Δ[1]`, pointed by its vertex `1`, there is a pointed map
from a point, all of which is the base, whose value is the vertex `0`. -/
theorem exists_point_evalAt_base_interval (N : ℕ) :
    ∃ v : Δ[0] ⟶ pointedMapSpace (𝟙 (NUpleSimplicialSpace.const N (Δ[0] : SSet.{u})))
        (NUpleSimplicialSpace.const N (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 1),
      v ≫ pointedMapSpace.evalAt (𝟙 (NUpleSimplicialSpace.const N (Δ[0] : SSet.{u})))
          (NUpleSimplicialSpace.const N (Δ[1] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm 1)
          (op (zeroIndex N)) (SSet.stdSimplex.obj₀Equiv.symm 0) =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  obtain ⟨v, hv⟩ := exists_point_constAt_interval N
  refine ⟨v, (evalAt_of_forget_eq _ _ _ _ v hv _ _).trans (congrArg SSet.const ?_)⟩
  exact constAt_app_vertex _ _ _ _

/-- When the level `K` of the target has only constant paths, evaluation at a vertex of the base
is the constant map at the degenerate image of `x`, on the nose. -/
theorem evalAt_base_of_hasConstantPaths {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) (K : (Fin N → SimplexCategory)ᵒᵖ)
    (hC : HasConstantPaths (C.obj K)) (a : (A₀.obj K) _⦋0⦌) :
    pointedMapSpace.evalAt j C x K ((j.app K).app (op ⦋0⦌) a) =
      SSet.const ((C.map (toZero K.unop).op).app (op ⦋0⦌) x) :=
  forget_evalAt_of_hasConstantPaths j C x K hC a

/-- The map of spaces of pointed maps induced by a map `g` of targets: it composes the
transformation and the path with `g`, and the chosen object `x` goes to its image under `g`. -/
noncomputable def pointedPostcomp {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    {C C' : NUpleSimplicialSpace.{u} N} (g : C ⟶ C') (x : C.Obj) :
    pointedMapSpace j C x ⟶
      pointedMapSpace j C' ((g.app (op (zeroIndex N))).app (op ⦋0⦌) x) :=
  hoPullback.map (coherentNat.postcomp A g) (𝟙 Δ[0]) (coherentNat.postcomp A₀ g)
    (coherentNat.precomp_postcomp j g).symm
    (by rw [SSet.const_comp, Category.id_comp, coherentNat.postcomp_ofNatTrans, constAt_comp])

/-- Evaluation is natural in the target: composing a pointed map with a map `g` of targets and
then evaluating at `a` is evaluating at `a` and then applying `g`. -/
theorem pointedPostcomp_evalAt {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    {C C' : NUpleSimplicialSpace.{u} N} (g : C ⟶ C') (x : C.Obj)
    (K : (Fin N → SimplexCategory)ᵒᵖ) (a : A.obj K _⦋0⦌) :
    pointedPostcomp j g x ≫ pointedMapSpace.evalAt j C' _ K a =
      pointedMapSpace.evalAt j C x K a ≫ g.app K := by
  unfold pointedMapSpace.evalAt pointedPostcomp pointedMapSpace.forget
  rw [← Category.assoc, hoPullback.map_fst, Category.assoc, coherentNat.postcomp_evalAt,
    Category.assoc]

/-- Evaluation is natural in the source: restricting a pointed map along a map of sources that
respects the bases and then evaluating at `b` is evaluating at the image of `b`. -/
theorem map_evalAt {A₀ A B₀ B : NUpleSimplicialSpace.{u} N} {j : A₀ ⟶ A} {i : B₀ ⟶ B}
    (f₀ : B₀ ⟶ A₀) (f : B ⟶ A) (w : i ≫ f = f₀ ≫ j) (C : NUpleSimplicialSpace.{u} N)
    (x : C.Obj) (K : (Fin N → SimplexCategory)ᵒᵖ) (b : B.obj K _⦋0⦌) :
    pointedMapSpace.map f₀ f w C x ≫ pointedMapSpace.evalAt i C x K b =
      pointedMapSpace.evalAt j C x K ((f.app K).app (op ⦋0⦌) b) := by
  unfold pointedMapSpace.evalAt
  rw [← Category.assoc, pointedMapSpace.map_forget, Category.assoc, coherentNat.precomp_evalAt]

/-- On the `k`-cell relative to its boundary, evaluation at the identity multi-simplex of the
cell is the map that takes a `k`-endomorphism of `x` to its underlying `k`-morphism. -/
theorem evalAt_cell (k : ℕ) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    pointedMapSpace.evalAt (representableBoundaryι.{u} (cellIndex N k)) C x (op (cellIndex N k))
        (ULift.up (𝟙 (cellIndex N k))) = kEnd.toCell k C x :=
  rfl

/-- An evaluation that is a weak homotopy equivalence. In the `k`-fold bar construction of an
additive commutative monoid `A`, the `k`-fold delooping of `A`, evaluation at the identity
multi-simplex of the `k`-cell is a weak homotopy equivalence from the space of maps out of the
`k`-cell that are constant on its boundary onto the level `(1, …, 1)`, the discrete space of the
elements of `A`. -/
theorem isWeakEquivalence_evalAt_bar (k : ℕ) (A : Type u) [AddCommMonoid A]
    (x : (bar k A).Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt (representableBoundaryι.{u} (cellIndex k k)) (bar k
        A) x
      (op (cellIndex k k)) (ULift.up (𝟙 (cellIndex k k)))) :=
  isWeakEquivalence_toCell_bar k A x

/-- The map of nerves induced by a functor `F` takes the `1`-morphism of a morphism `g` to the
`1`-morphism of `F g`. -/
theorem nerveSpaceMap_app_nerveHom {𝒜 𝒞 : Type} [SmallCategory 𝒜] [SmallCategory 𝒞]
    (F : 𝒜 ⥤ 𝒞) {b c : 𝒜} (g : b ⟶ c) :
    ((nerveSpaceMap F).app (op (cellIndex 1 1))).app (op ⦋0⦌) (nerveHom g) =
      nerveHom (F.map g) := by
  have h : (ComposableArrows.mk₁ g ⋙ F : ComposableArrows 𝒞 1) =
      ComposableArrows.mk₁ (F.map g) :=
    ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
  exact h

/-- An example between categories. A functor `F` between small categories, viewed as a map of
nerves, is pointed by an object `a` and its image: the space of pointed maps has a point over
it. -/
theorem exists_point_forget_nerve {𝒜 𝒞 : Type} [SmallCategory 𝒜] [SmallCategory 𝒞] (a : 𝒜)
    (F : 𝒜 ⥤ 𝒞) :
    ∃ v : Δ[0] ⟶ pointedMapSpace ((NUpleSimplicialSpace.const 1 Δ[0]).constAt (nerveObj a))
        (nerveSpace 𝒞) (nerveObj (F.obj a)),
      v ≫ pointedMapSpace.forget _ (nerveSpace 𝒞) (nerveObj (F.obj a)) =
        SSet.const (coherentNat.ofNatTrans (nerveSpaceMap F)) :=
  (exists_point_nerve_iff a (F.obj a) F).2 rfl

/-- The value in the example between categories. For a functor `F` between small categories,
viewed as a map of nerves pointed by an object `a` and its image, evaluation at the
`1`-morphism of a morphism `g` gives the `1`-morphism of `F g`: every point of the space of
pointed maps over `F` has this value. -/
theorem evalAt_nerve {𝒜 𝒞 : Type} [SmallCategory 𝒜] [SmallCategory 𝒞] (a : 𝒜) (F : 𝒜 ⥤ 𝒞)
    {b c : 𝒜} (g : b ⟶ c)
    (v : Δ[0] ⟶ pointedMapSpace ((NUpleSimplicialSpace.const 1 Δ[0]).constAt (nerveObj a))
      (nerveSpace 𝒞) (nerveObj (F.obj a)))
    (hv : v ≫ pointedMapSpace.forget _ (nerveSpace 𝒞) (nerveObj (F.obj a)) =
      SSet.const (coherentNat.ofNatTrans (nerveSpaceMap F))) :
    v ≫ pointedMapSpace.evalAt _ (nerveSpace 𝒞) (nerveObj (F.obj a)) (op (cellIndex 1 1))
      (nerveHom g) = SSet.const (nerveHom (F.map g)) := by
  rw [evalAt_of_forget_eq _ _ _ _ v hv, nerveSpaceMap_app_nerveHom]

/-- The `1`-morphisms of the nerve given by two parallel morphisms are equal only if the
morphisms are. -/
theorem nerveHom_injective {𝒞 : Type} [SmallCategory 𝒞] {b c : 𝒞} (g h : b ⟶ c)
    (e : nerveHom g = nerveHom h) : g = h :=
  eq_of_heq (congr_arg_heq (fun t : ComposableArrows 𝒞 1 => t.hom) e)

/-- Evaluation tells morphisms apart: the value of the identity of the nerve of a small category
at the `1`-morphism of a morphism `g` is not the `1`-morphism of another morphism `h` between
the same objects. -/
theorem evalAt_nerve_ne {𝒞 : Type} [SmallCategory 𝒞] (a : 𝒞) {b c : 𝒞} (g h : b ⟶ c)
    (hgh : g ≠ h)
    (v : Δ[0] ⟶ pointedMapSpace ((NUpleSimplicialSpace.const 1 Δ[0]).constAt (nerveObj a))
      (nerveSpace 𝒞) (nerveObj a))
    (hv : v ≫ pointedMapSpace.forget _ (nerveSpace 𝒞) (nerveObj a) =
      SSet.const (coherentNat.ofNatTrans (𝟙 (nerveSpace 𝒞)))) :
    v ≫ pointedMapSpace.evalAt _ (nerveSpace 𝒞) (nerveObj a) (op (cellIndex 1 1))
      (nerveHom g) ≠ SSet.const (nerveHom h) := by
  rw [evalAt_of_forget_eq _ _ _ _ v hv]
  intro e
  have e' := congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) e
  simp only [const_app_vertex] at e'
  exact hgh (nerveHom_injective g h e')

/-- In the nerve of the multiplicative monoid of natural numbers, pointed by its object, the
identity map is a pointed map, and its value at the `1`-morphism `2` is not the identity
`1`-morphism: evaluation is not the constant map at the base object. -/
theorem exists_point_evalAt_nat_ne :
    ∃ v : Δ[0] ⟶ pointedMapSpace ((NUpleSimplicialSpace.const 1 Δ[0]).constAt
        (nerveObj (SingleObj.star ℕ))) (nerveSpace (SingleObj ℕ)) (nerveObj (SingleObj.star ℕ)),
      v ≫ pointedMapSpace.evalAt _ (nerveSpace (SingleObj ℕ)) (nerveObj (SingleObj.star ℕ))
          (op (cellIndex 1 1))
          (nerveHom (a := SingleObj.star ℕ) (b := SingleObj.star ℕ) (2 : ℕ)) ≠
        SSet.const (nerveHom (𝟙 (SingleObj.star ℕ))) := by
  obtain ⟨v, hv⟩ := exists_point_of_strict
    ((NUpleSimplicialSpace.const 1 Δ[0]).constAt (nerveObj (SingleObj.star ℕ)))
    (nerveObj (SingleObj.star ℕ)) (𝟙 (nerveSpace (SingleObj ℕ))) (Category.comp_id _)
  refine ⟨v, evalAt_nerve_ne (SingleObj.star ℕ) _ _ ?_ v hv⟩
  change (2 : ℕ) ≠ 1
  decide

end PointedEvaluationSanity

end HigherCat
