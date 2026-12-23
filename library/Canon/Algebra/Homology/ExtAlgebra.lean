import Canon.Algebra.Homology.YonedaRing.Linear
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Functoriality of the Yoneda algebra

An exact linear functor between `k`-linear abelian categories gives homomorphisms between the
Yoneda algebras of objects.

## Main definitions

* `CategoryTheory.Abelian.ExtAlgebra.mapTo F e`: the homomorphism `Ext^•(X, X) → Ext^•(Y, Y)` of
  an exact linear functor `F` with an isomorphism `e : F X ≅ Y`.
-/

noncomputable section

universe t w w' v v' u u'

open DirectSum CategoryTheory.Limits

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (X : C)

attribute [local instance] extGMul extGOne extGRing

variable (k : Type t) [CommRing k] [Linear k C]

attribute [local instance] extGAlgebra

namespace ExtAlgebra

section Functor

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] [Linear k D]
  {X} {Y : D} (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] (e : F.obj X ≅ Y)

/-- The map `Ext^n(X, X) → Ext^n(Y, Y)`: apply the functor and transport along the isomorphism. -/
def mapToComponent (n : ℕ) : Ext X X n →ₗ[k] Ext Y Y n :=
  (Ext.bilinearCompOfLinear k Y (F.obj X) Y 0 n n (zero_add n) (Ext.mk₀ e.inv)).comp
    ((Ext.postcompOfLinear (Ext.mk₀ e.hom) k (F.obj X) (add_zero n)).comp
      (F.mapExtLinearMap k X X n))

/-- The component of `mapTo` on a class. -/
theorem mapToComponent_apply (n : ℕ) (f : Ext X X n) :
    mapToComponent k F e n f = (Ext.mk₀ e.inv).comp
      ((f.mapExactFunctor F).comp (Ext.mk₀ e.hom) (add_zero n)) (zero_add n) :=
  rfl

/-- The component of `mapTo` in degree zero keeps the unit. -/
theorem lof_mapToComponent_one :
    (DirectSum.lof k ℕ (fun m => Ext Y Y m) 0).comp (mapToComponent k F e 0)
        (GradedMonoid.GOne.one (A := fun n : ℕ => Ext X X n)) = 1 := by
  rw [LinearMap.comp_apply, mapToComponent_apply]
  show DirectSum.of (fun m => Ext Y Y m) 0 _ = _
  congr 1
  show (Ext.mk₀ e.inv).comp (((Ext.mk₀ (𝟙 X)).mapExactFunctor F).comp _ _) _ = Ext.mk₀ (𝟙 Y)
  rw [Ext.mapExactFunctor_mk₀, F.map_id, Ext.mk₀_comp_mk₀, Category.id_comp,
    Ext.mk₀_comp_mk₀, e.inv_hom_id]

/-- The components of `mapTo` are multiplicative. -/
theorem lof_mapToComponent_mul {i j : ℕ} (f : Ext X X i) (g : Ext X X j) :
    (DirectSum.lof k ℕ (fun m => Ext Y Y m) (i + j)).comp (mapToComponent k F e (i + j))
        (GradedMonoid.GMul.mul (A := fun n : ℕ => Ext X X n) f g) =
      (DirectSum.lof k ℕ (fun m => Ext Y Y m) i).comp (mapToComponent k F e i) f *
        (DirectSum.lof k ℕ (fun m => Ext Y Y m) j).comp (mapToComponent k F e j) g := by
  simp only [LinearMap.comp_apply, mapToComponent_apply]
  show DirectSum.of (fun m => Ext Y Y m) (i + j) _ =
    DirectSum.of (fun m => Ext Y Y m) i _ * DirectSum.of (fun m => Ext Y Y m) j _
  rw [DirectSum.of_mul_of]
  congr 1
  show _ = Ext.comp _ _ (add_comm j i)
  rw [show GradedMonoid.GMul.mul (A := fun n : ℕ => Ext X X n) f g =
    g.comp f (add_comm j i) from rfl, Ext.mapExactFunctor_comp]
  set G := g.mapExactFunctor F
  set H := f.mapExactFunctor F
  rw [Ext.comp_assoc (Ext.mk₀ e.inv) (G.comp (Ext.mk₀ e.hom) (add_zero j))
    ((Ext.mk₀ e.inv).comp (H.comp (Ext.mk₀ e.hom) (add_zero i)) (zero_add i)) (zero_add j)
    (add_comm j i) (by omega)]
  congr 1
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id,
    Ext.mk₀_id_comp, Ext.comp_assoc_of_third_deg_zero]

/-- The homomorphism of Yoneda algebras `Ext^•(X, X) → Ext^•(Y, Y)` of an exact `k`-linear
functor `F` and an isomorphism `e : F X ≅ Y`: a class of degree `n` is mapped by `F` and
transported along `e`.

See more: standard textbooks -/
def mapTo : ExtAlgebra X →ₐ[k] ExtAlgebra Y :=
  let φ := DirectSum.toAlgebra k (fun n : ℕ => Ext X X n)
    (fun n => (DirectSum.lof k ℕ (fun m => Ext Y Y m) n).comp (mapToComponent k F e n))
    (lof_mapToComponent_one k F e) (fun f g => lof_mapToComponent_mul k F e f g)
  { φ.toRingHom with commutes' := fun _ => φ.commutes _ }

/-- The value of `mapTo` on a class. -/
theorem mapTo_of (n : ℕ) (f : Ext X X n) :
    mapTo k F e (of n f) = of n ((Ext.mk₀ e.inv).comp
      ((f.mapExactFunctor F).comp (Ext.mk₀ e.hom) (add_zero n)) (zero_add n)) :=
  by
    delta mapTo of
    exact DirectSum.toAddMonoid_of
      (fun m => ((DirectSum.lof k ℕ (fun l => Ext Y Y l) m).comp
        (mapToComponent k F e m)).toAddMonoidHom) n f

end Functor

end ExtAlgebra

end CategoryTheory.Abelian
