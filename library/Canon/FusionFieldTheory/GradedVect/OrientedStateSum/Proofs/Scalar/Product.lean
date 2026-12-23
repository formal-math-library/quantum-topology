/-
The scalar values of a field theory are multiplicative under the monoidal product.
-/
import Canon.Lemmas.HigherCat.ClosedValueFold
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.FourLoopFold
import Canon.Lemmas.TensorCat.ScalarValue.Basic
import Canon.TensorCat.TC.ScalarValue
import Canon.TensorCat.TC.StrictUnit

/-!
# The product of the scalars of closed 3-morphisms

The monoidal product of two 3-fold loops at the unit is their composite, by the argument of
Eckmann and Hilton, and composition of the 3-morphisms of scalars is multiplication.  So the
scalar of a field theory at the product of two closed 3-morphisms, as at a disjoint union of
closed manifolds, is the product of the scalars at the factors.  Nothing is used of the monoidal
product of a presentation but its unit.

## Main results

* `FusionFieldTheory.isScalarValue_map_fold`: the scalar at a product is the product.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

universe w

namespace FusionFieldTheory

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat

/-- The twofold looping of a 3-uple simplicial space at an object, with its iterated identity, is
the space of arrows between identity arrows at cells that are that object and its identities,
with the identity arrow there. -/
theorem sigma_iteratedLooping_two (X : NUpleSimplicialSpace.{w} 3) {x a : X.Obj} (ha : a = x)
    {f : (X.homSpace a a).Obj} (hf : f = X.idHom a)
    {φ : ((X.homSpace a a).homSpace f f).Obj} (hφ : φ = (X.homSpace a a).idHom f) :
    (⟨iteratedLooping 2 (n := 1) X x, iteratedLooping.base 2 (n := 1) X x⟩ :
      Σ W : NUpleSimplicialSpace.{w} 1, W.Obj) = ⟨(X.homSpace a a).homSpace f f, φ⟩ := by
  subst ha hf hφ
  exact (iteratedLooping.sigma_base_succ 1 (n := 1) X a).trans
    (iteratedLooping.sigma_base_succ 0 (n := 1) _ _)

/-- If the twofold looping at the unit is `X` at `x`, a loop that is, in `X`, a composite of the
values of `Z` at the two factors of a pair of closed cells is the value of `Z` at their
product. -/
theorem isLoopValue_map_fold {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (0 + 3)}
    (hA : IsSymmetricMonoidal (n := 3) A) (Z : (symmMonoidalFun F A).Obj)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((A.obj (0 : ℕ)).obj M)))
    (e : (A.obj (0 : ℕ)).Obj)
    (c : ((F.obj (2 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌)
    (d : ((F.obj (0 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌)
    (hc : HaveSameFaces 3 (F.obj (2 : ℕ)) (zeroIndex 0) c
      (((F.map (SegalGamma.unitHom (2 : ℕ))).app (op (loopIndex 3 (zeroIndex 0)))).app (op ⦋0⦌) d))
    {X : NUpleSimplicialSpace.{w} 1} {x : X.Obj}
    (hX : (⟨iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)),
        iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))⟩ :
      Σ X : NUpleSimplicialSpace.{w} 1, X.Obj) = ⟨X, x⟩)
    {a b r : (iteratedLooping 3 (n := 0) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {a' b' r' : (X.homSpace x x).Obj} (ha : HEq a a') (hb : HEq b b') (hr : HEq r r')
    (hcomp : IsCompositeArrow X a' b' r')
    (h₀ : symmMonoidalFun.IsLoopValue 3 Z
      (((F.map (SegalGamma.segalMorphism 2 0)).app _).app (op ⦋0⦌) c) e a)
    (h₁ : symmMonoidalFun.IsLoopValue 3 Z
      (((F.map (SegalGamma.segalMorphism 2 1)).app _).app (op ⦋0⦌) c) e b) :
    symmMonoidalFun.IsLoopValue 3 Z (((F.map SegalGamma.fold).app _).app (op ⦋0⦌) c) e r := by
  obtain ⟨t, ht⟩ := symmMonoidalFun.exists_forall_isLoopValue_map (k := 3) Z kA cA e c d hc
  refine (symmMonoidalFun.isLoopValue_congr (k := 3) Z _ ?_).1 (ht SegalGamma.fold)
  exact (IsSymmetricMonoidal.exists_factors_and_π₀_mk_fold_eq_iteratedLooping (k := 2) (A := A)
    hA e (W := fun m => iteratedLooping 3 (n := 0) (A.obj m) (gammaBase A e m))
    (φ := fun f => iteratedLoopingMap 3 (n := 0) (A.map f) (objMap_map_gammaBase A e f))
    (fun _ => rfl) (fun _ => heq_of_eq rfl) hX).2 t a b r a' b' r' ha hb hr hcomp
    (symmMonoidalFun.IsLoopValue.π₀_mk_eq (k := 3) kA cA (ht _) h₀)
    (symmMonoidalFun.IsLoopValue.π₀_mk_eq (k := 3) kA cA (ht _) h₁)

variable {k : Type w} [Field k] [PerfectField k] {F A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A)

/-- The 3-morphism of a product of two scalars is a composite of those of the scalars. -/
theorem isCompositeArrow_three_scalar_mul {C D : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k C D) (z z' : k) :
    IsCompositeArrow (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one M))
      (P.three (TCPresentation.IsScalarValue.scalar M z))
      (P.three (TCPresentation.IsScalarValue.scalar M z'))
      (P.three (TCPresentation.IsScalarValue.scalar M (z * z'))) := by
  convert P.three_comp (TCPresentation.IsScalarValue.scalar M z)
    (TCPresentation.IsScalarValue.scalar M z') using 2
  refine BimoduleFunctor.hom_ext ?_
  change (z * z') • 𝟙 (𝟭 M.carrier) = (z • 𝟙 (𝟭 M.carrier)) ≫ (z' • 𝟙 (𝟭 M.carrier))
  rw [Linear.smul_comp, Category.id_comp, smul_smul]

/-- Carrying a cell to the multi-index of a loop commutes with the maps of `Γ`. -/
theorem map_loopIndex_naturality {m m' : SegalGamma} (f : m ⟶ m')
    (c : ((F.obj m).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) :
    ((F.obj m').map (eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌)
        (((F.map f).app _).app (op ⦋0⦌) c) =
      ((F.map f).app (op (loopIndex 3 (zeroIndex 0)))).app (op ⦋0⦌)
        (((F.obj m).map (eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) c) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app ((F.map f).naturality (eqToHom (loopIndex_zeroIndex 3)).op).symm (op ⦋0⦌)) c

variable {e : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e) (Z : (symmMonoidalFun F A).Obj)

/-- The 3-fold loop at the unit that a presentation strict at the unit gives to a scalar, in the
index form of `HigherCat.symmMonoidalFun.IsLoopValue`. -/
noncomputable def scalarLoop (y : k) :
    (iteratedLooping 3 (n := 0) (Functor.obj (D := NUpleSimplicialSpace.{w} (0 + 3)) A (1 : ℕ))
      (gammaBase (n := 0 + 3) A e (1 : ℕ))).Obj :=
  cast (congrArg NUpleSimplicialSpace.Obj (hP.homSpace_eq_iteratedLooping.trans
      (rfl : iteratedLooping 3 (n := 0) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) = _)))
    (P.three (TCPresentation.IsScalarValue.scalar (FinBimodCat.regular (FinTensorCat.vect k)) y))

/-- The loop of a scalar is its 3-morphism, read along the equalities of strictness. -/
theorem heq_scalarLoop (y : k) : HEq (scalarLoop P hP y)
    (P.three
      (TCPresentation.IsScalarValue.scalar (FinBimodCat.regular (FinTensorCat.vect k)) y)) :=
  cast_heq _ _

/-- The value at `p` is the scalar `y` exactly when the loop of `y` is the value at `p`. -/
theorem isScalarValue_iff_scalarLoop
    (p : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌) (y : k) :
    P.IsScalarValue Z p y ↔
      symmMonoidalFun.IsLoopValue 3 Z
        (((F.obj (1 : ℕ)).map (eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) p) e
        (scalarLoop P hP y) :=
  P.isScalarValue_iff_isLoopValue_of_heq Z p hP (heq_scalarLoop P hP y)

include hP in
/-- **The scalar at a product is the product of the scalars.** If a 3-morphism `c` of `F⟨2⟩` has
the faces of the image of a cell of the unit part, as a pair of closed manifolds has, and `Z` has
the scalars `z` and `z'` at its two Segal images, then it has the scalar `z * z'` at its image
under the fold map. -/
theorem isScalarValue_map_fold
    (c : ((F.obj (2 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    (d : ((F.obj (0 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌)
    (hc : HaveSameFaces 3 (F.obj (2 : ℕ)) (zeroIndex 0)
      (((F.obj (2 : ℕ)).map (eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) c)
      (((F.map (SegalGamma.unitHom (2 : ℕ))).app (op (loopIndex 3 (zeroIndex 0)))).app (op ⦋0⦌) d))
    {z z' : k}
    (hz : P.IsScalarValue Z
      (((F.map (SegalGamma.segalMorphism 2 0)).app _).app (op ⦋0⦌) c) z)
    (hz' : P.IsScalarValue Z
      (((F.map (SegalGamma.segalMorphism 2 1)).app _).app (op ⦋0⦌) c) z') :
    P.IsScalarValue Z (((F.map SegalGamma.fold).app _).app (op ⦋0⦌) c) (z * z') := by
  rw [isScalarValue_iff_scalarLoop P hP, map_loopIndex_naturality] at hz hz'
  rw [isScalarValue_iff_scalarLoop P hP, map_loopIndex_naturality]
  exact isLoopValue_map_fold P.monoidal.1 Z
    (fun m M => (P.monoidal.1.1 m).1.kanComplex_obj 0 M.unop)
    P.monoidal.1.isWeakEquivalence_toUnit_obj_zero e _ d hc
    (sigma_iteratedLooping_two (A.obj (1 : ℕ)) hP.1 hP.2.1 hP.2.2)
    (heq_scalarLoop P hP z) (heq_scalarLoop P hP z') (heq_scalarLoop P hP (z * z'))
    (isCompositeArrow_three_scalar_mul P _ z z') hz hz'

end FusionFieldTheory
