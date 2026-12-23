import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.Restriction
import Canon.Lemmas.FurtherNotions.LittleCubes.OperadicNerve

/-!
# The simplicial functor from ∞-operads to ∞-categories

The operators of the simplicial coloured operad of ∞-operads are families of multilinear maps.
Restricting these to the underlying ∞-categories gives a simplicial functor to the operators of
the Cartesian operad of ∞-categories.

## Main definitions

* `ComplementaryLemmas.UnderlyingCategory.functor`: the simplicial functor.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SimplicialCategory Simplicial Opposite SSet InfinityCat
open SSet.InfinityOperad SSet.InfinityOperad.Aux FoundationalLemmas
open FurtherNotions.SimplicialOperad

noncomputable section

namespace ComplementaryLemmas.UnderlyingCategory

attribute [local instance 2000] Classical.decEq

/-- The underlying ∞-categories of a finite sequence of ∞-operads. -/
def family (X : Operators simplicialColoredOperad.{u}) : CatFamily.{u} :=
  ⟨X.len, fun i => category (X.color i)⟩

/-- Restriction to the underlying ∞-categories is compatible with the restriction of simplices. -/
theorem map_restriction {I : Type} (X : I → InfinityOperad.{u}) (Y : InfinityOperad.{u})
    {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d') (s : (multimorphismSpace X Y : SSet.{u}).obj d) :
    (restriction X Y).app d' ((multimorphismSpace X Y : SSet.{u}).map f s) =
      (core (sHom (categories X) (category Y).carrier) : SSet.{u}).map f
        ((restriction X Y).app d s) := by
  have h := NatTrans.naturality_apply (restriction X Y) f s
  exact h

/-- A family of multilinear maps, restricted to the underlying ∞-categories. -/
def onMaps (X Y : Operators simplicialColoredOperad.{u}) :
    (sHom X Y : SSet.{u}) ⟶ sHom (family X) (family Y) where
  app d := ↾fun (φ : atDim X d ⟶ atDim Y d) =>
    (⟨fun i => φ.base.hom.toFun (some i), fun j => (restriction
      (fun i : ColoredOperad.Tensor.fiber φ.base j => X.color i.1) (Y.color j)).app d (φ.mul j)⟩ :
        (CatFamily.mapObj (family X) (family Y)).obj d)
  naturality d d' f := by
    ext φ
    exact Sigma.ext rfl (heq_of_eq (funext fun j => map_restriction _ _ f (φ.mul j)))

/-- The identity operation on one of a family of equal ∞-operads is the projection. -/
theorem ofSimplex_hom_heq {I : Type} [Finite I] {C : InfinityOperad.{u}} {X : I → InfinityOperad.{u}}
    (hX : ∀ i, X i = C) (i₀ : I) (e : I ≃ PUnit) {d : SimplexCategoryᵒᵖ}
    {s : (multimorphismSpace X C : SSet.{u}).obj d}
    (hs : s ≍ (simplicialColoredOperad.{u}.level d).relabel (X := fun _ => C) e
      ((simplicialColoredOperad.{u}.level d).id C)) :
    (MulSimplex.ofSimplex (m := d.unop) s).hom ≍
      fst (∏ᶜ fun i => (X i).toSSet) (SSet.stdSimplex.obj d.unop) ≫
        Pi.π (fun i => (X i).toSSet) i₀ := by
  obtain rfl : X = fun _ => C := funext hX
  obtain rfl := eq_of_heq hs
  refine heq_of_eq ?_
  have h : (MulSimplex.ofSimplex (m := d.unop) ((simplicialColoredOperad.{u}.level d).relabel
      (X := fun _ => C) e ((simplicialColoredOperad.{u}.level d).id C))) =
      MulSimplex.relabel e (MulSimplex.identity C d.unop) := by
    refine (MulSimplex.ofSimplex_toSimplex _).trans ?_
    exact congrArg (MulSimplex.relabel e) (MulSimplex.ofSimplex_toSimplex _)
  rw [h]
  have h' := Pi.reindex_hom_π e (fun _ : PUnit => C.toSSet) i₀
  refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
  exact h'

/-- The identity operation of an ∞-operad restricts to the identity functor. -/
theorem evalSimplex_unitMul {I : Type} [Finite I] (X : I → InfinityOperad.{u}) (i₀ : I)
    (h : ∀ i, i = i₀) {d c : SimplexCategoryᵒᵖ} (f : d ⟶ c) (x : (categories X).obj c) :
    CatFamily.evalSimplex ((restriction X (X i₀)).app d (ColoredOperad.Tensor.unitMul
      (O := simplices simplicialColoredOperad.{u} d) X i₀ h)).1 c f x = x i₀ := by
  obtain ⟨⟨n⟩⟩ := c
  refine underlyingι_app_injective (p := (X i₀).proj) ?_
  refine (underlyingι_app_evalSimplex _ f x).trans ?_
  have h' := eq_of_heq (ofSimplex_hom_heq (fun i => congrArg X (h i)) i₀
    ⟨fun _ => PUnit.unit, fun _ => i₀, fun i => (h i).symm, fun _ => rfl⟩
    (ColoredOperad.Tensor.unitMul_heq (O := simplices simplicialColoredOperad.{u} d) X i₀ h _))
  rw [h']
  exact π_app_inclusion X i₀ x

/-- Two simplices of a product with the same members are equal. -/
theorem pi_ext {I : Type} {A : I → SSet.{u}} {c : SimplexCategoryᵒᵖ} {x y : (∏ᶜ A).obj c}
    (h : ∀ i, (Pi.π A i).app c x = (Pi.π A i).app c y) : x = y := by
  have e : (piSSetLift fun i => Pi.π A i) ≫ Pi.lift (fun i => piSSetProj (X := A) i) = 𝟙 (∏ᶜ A) :=
    Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Pi.lift_π, piSSetLift_proj, Category.id_comp]
  have e' : ∀ z : (∏ᶜ A).obj c, (Pi.lift (fun i => piSSetProj (X := A) i)).app c
      (fun i => (Pi.π A i).app c z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app e c) z
  rw [← e' x, ← e' y, funext h]

/-- The members of a relabelled family. -/
theorem π_reindex_heq {I I' : Type} (e : I ≃ I') (A : I' → SSet.{u}) (j : I')
    {c : SimplexCategoryᵒᵖ} (y : (∏ᶜ (A ∘ e)).obj c) :
    (Pi.π A j).app c ((Pi.reindex e A).hom.app c y) ≍ (Pi.π (A ∘ e) (e.symm j)).app c y := by
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [e.symm_apply_apply]
  exact heq_of_eq (ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.reindex_hom_π e A i) c) y)

/-- A composite of families of multilinear maps restricts to the composite of the functors. -/
theorem evalSimplex_comp {X Y Z : Operators simplicialColoredOperad.{u}}
    {d c : SimplexCategoryᵒᵖ} (φ : atDim X d ⟶ atDim Y d) (ψ : atDim Y d ⟶ atDim Z d)
    (k : Fin Z.len) (f : d ⟶ c) (x : (categories fun i : ColoredOperad.Tensor.fiber
      (φ.base ≫ ψ.base) k => X.color i.1).obj c) :
    CatFamily.evalSimplex ((restriction _ (Z.color k)).app d ((φ ≫ ψ).mul k)).1 c f x =
      CatFamily.evalSimplex ((restriction _ (Z.color k)).app d (ψ.mul k)).1 c f fun p =>
        CatFamily.evalSimplex ((restriction _ (Y.color p.1)).app d (φ.mul p.1)).1 c f fun q =>
          x ((ColoredOperad.Tensor.compFiberEquiv φ.base ψ.base k).symm ⟨p, q⟩) := by
  obtain ⟨⟨n⟩⟩ := c
  refine underlyingι_app_injective (p := (Z.color k).proj) ?_
  refine (underlyingι_app_evalSimplex _ f x).trans
    (Eq.trans ?_ (underlyingι_app_evalSimplex _ f _).symm)
  have h : MulSimplex.ofSimplex (m := d.unop) ((φ ≫ ψ).mul k) =
      MulSimplex.relabel (ColoredOperad.Tensor.compFiberEquiv φ.base ψ.base k)
        (MulSimplex.comp (fun j : ColoredOperad.Tensor.fiber ψ.base k =>
          MulSimplex.ofSimplex (m := d.unop) (φ.mul j.1))
            (MulSimplex.ofSimplex (m := d.unop) (ψ.mul k))) := by
    refine (MulSimplex.ofSimplex_toSimplex _).trans ?_
    exact congrArg (MulSimplex.relabel _) (MulSimplex.ofSimplex_toSimplex _)
  refine (congrArg (fun D : MulSimplex (fun i : ColoredOperad.Tensor.fiber (φ.base ≫ ψ.base) k =>
    (X.color i.1 : InfinityOperad.{u})) (Z.color k) d.unop => D.hom.app (op ⦋n⦌)
      ((inclusion _).app _ x, SSet.stdSimplex.objEquiv.symm f.unop)) h).trans ?_
  refine congrArg (fun y => (MulSimplex.ofSimplex (m := d.unop) (ψ.mul k)).hom.app (op ⦋n⦌)
    (y, SSet.stdSimplex.objEquiv.symm f.unop)) (pi_ext fun p => ?_)
  refine Eq.trans ?_ (π_app_inclusion (fun p : ColoredOperad.Tensor.fiber ψ.base k =>
    (Y.color p.1 : InfinityOperad.{u})) p _).symm
  refine Eq.trans ?_ (underlyingι_app_evalSimplex (X := fun q : ColoredOperad.Tensor.fiber
    φ.base p.1 => (X.color q.1 : InfinityOperad.{u})) (φ.mul p.1) f _).symm
  refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π (fun j =>
    ((Pi.lift fun i => Pi.π (fun r : Σ j : ColoredOperad.Tensor.fiber ψ.base k,
      ColoredOperad.Tensor.fiber φ.base j.1 => (X.color r.2.1 : InfinityOperad.{u}).toSSet)
        ⟨j, i⟩) ▷ SSet.stdSimplex.obj d.unop) ≫
          (MulSimplex.ofSimplex (m := d.unop) (φ.mul j.1)).hom) p) (op ⦋n⦌)) _) ?_
  refine congrArg (fun y => (MulSimplex.ofSimplex (m := d.unop) (φ.mul p.1)).hom.app (op ⦋n⦌)
    (y, SSet.stdSimplex.objEquiv.symm f.unop)) (pi_ext fun q => ?_)
  refine Eq.trans ?_ (π_app_inclusion (fun q : ColoredOperad.Tensor.fiber φ.base p.1 =>
    (X.color q.1 : InfinityOperad.{u})) q _).symm
  refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π (fun i =>
    Pi.π (fun r : Σ j : ColoredOperad.Tensor.fiber ψ.base k,
      ColoredOperad.Tensor.fiber φ.base j.1 => (X.color r.2.1 : InfinityOperad.{u}).toSSet)
        ⟨p, i⟩) q) (op ⦋n⦌)) _) ?_
  refine (eq_of_heq (π_reindex_heq (ColoredOperad.Tensor.compFiberEquiv φ.base ψ.base k)
    (fun r : Σ j : ColoredOperad.Tensor.fiber ψ.base k,
      ColoredOperad.Tensor.fiber φ.base j.1 => (X.color r.2.1 : InfinityOperad.{u}).toSSet)
        ⟨p, q⟩ _)).trans ?_
  exact π_app_inclusion _ _ x

/-- The map of pointed sets of a composite of operators, in terms of partial maps. -/
theorem index_comp {X Y Z : Operators simplicialColoredOperad.{u}} {d : SimplexCategoryᵒᵖ}
    (φ : atDim X d ⟶ atDim Y d) (ψ : atDim Y d ⟶ atDim Z d) (i : Fin X.len) :
    (φ ≫ ψ).base.hom.toFun (some i) =
      CatFamily.compIndex (fun i => φ.base.hom.toFun (some i))
        (fun j => ψ.base.hom.toFun (some j)) i := by
  change ψ.base.hom.toFun (φ.base.hom.toFun (some i)) =
    (φ.base.hom.toFun (some i)).bind fun j => ψ.base.hom.toFun (some j)
  rcases φ.base.hom.toFun (some i) with _ | j
  · exact ψ.base.hom.map_point
  · rfl

/-- The simplicial functor from the operators of ∞-operads to those of ∞-categories that takes an
∞-operad to its underlying ∞-category. -/
def functor : EnrichedFunctor SSet.{u} (Operators simplicialColoredOperad.{u}) CatFamily.{u} where
  obj := family
  map := onMaps
  map_id X := by
    ext d u
    refine CatFamily.mapObj_ext rfl fun j c f x => ?_
    have h := evalSimplex_unitMul
      (fun i : ColoredOperad.Tensor.fiber (𝟙 (FinPointed.of X.len)) j => X.color i.1) ⟨j, rfl⟩
      (fun i => Subtype.ext (Option.some_injective _ i.2)) f x
    exact h
  map_comp X Y Z := by
    ext d ⟨φ, ψ⟩
    refine CatFamily.mapObj_ext (funext (index_comp φ ψ)) fun k c f x => ?_
    have h := evalSimplex_comp φ ψ k f fun q => x ⟨q.1, (index_comp φ ψ q.1).symm.trans q.2⟩
    exact h

end ComplementaryLemmas.UnderlyingCategory
