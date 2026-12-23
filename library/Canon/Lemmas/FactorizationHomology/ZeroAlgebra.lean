/-
The zero algebra: the map from the ∞-category of surfaces to the ∞-operad of locally presentable
linear categories whose values are the zero category.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.PrOperad.Cells
import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.PrOperad.Morphisms
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# The zero algebra

The category with one object and one morphism is locally presentable and `k`-linear.  Sending
every family of `n` surfaces to the family of `n` copies of it is a map from the ∞-category of
surfaces to `PrTensor.PrOp k`: the simplest map to test notions on.

* `PrTensor.PrCat.zero k`: the zero category, as a locally presentable `k`-linear category.
* `FactorizationHomology.zeroAlgebra k s`: the map from `Mfld2Op s` to `PrOp k` that sends a
  family of `n` surfaces to the family of `n` copies of the zero category.
* `FactorizationHomology.zeroAlgebra_app_ofEmpty`: it sends the morphism from the empty family of
  surfaces to a surface to the object of the zero category.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

noncomputable section

namespace PrTensor

variable (k : Type w) [CommRing k]

namespace PrCat

/-- The category with one object and one morphism, as the category of functors from the empty
category to the `k`-modules. -/
abbrev ZeroCat : Type (w + 1) :=
  Discrete PEmpty.{w + 1} ⥤ ModuleCat.{w} k

/-- The zero category has at most one object. -/
instance : Subsingleton (ZeroCat.{w} k) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun X => X.as.elim) fun X _ _ => X.as.elim⟩

/-- There is at most one morphism between two objects of the zero category. -/
instance (F G : ZeroCat.{w} k) : Subsingleton (F ⟶ G) :=
  ⟨fun a b => by ext X; exact X.as.elim⟩

/-- The category with one object and one morphism is locally presentable. -/
theorem isLocallyPresentable_zeroCat : IsLocallyPresentable.{w} (ZeroCat.{w} k) := by
  have := PrTensor.isLocallyPresentable_moduleCat.{w} k
  exact ((Discrete.opposite PEmpty.{w + 1}).congrLeft (E := ModuleCat.{w} k)).isLocallyPresentable

/-- The zero category, as a locally presentable `k`-linear category. -/
abbrev zero : Pr.{w, w, w+1} k :=
  have := isLocallyPresentable_zeroCat.{w} k
  ⟨ZeroCat.{w} k⟩

/-- The category of the zero locally presentable category has at most one object. -/
instance : Subsingleton (zero.{w} k).carrier :=
  inferInstanceAs (Subsingleton (ZeroCat.{w} k))

/-- There is at most one morphism between two objects of the category of the zero locally
presentable category. -/
instance (x y : (zero.{w} k).carrier) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton ((x : ZeroCat.{w} k) ⟶ y))

/-- Every endofunctor of the zero category is additive, linear and cocontinuous. -/
theorem additive_linear_preservesColimits_zero
    (F : (zero.{w} k).carrier ⥤ (zero.{w} k).carrier) :
    F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F := by
  obtain rfl : F = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end PrCat

namespace PrOp

/-- The family of `n` copies of the zero category. -/
abbrev zeroFam (n : ℕ) : PrOp.Fam.{w} k :=
  ⟨n, fun _ => PrCat.zero k⟩

/-- Two functors to a product of copies of the zero category are equal. -/
theorem zeroFam_functor_eq {A : Type*} [Category A] {n : ℕ}
    (F G : A ⥤ (zeroFam.{w} k n).total) : F = G :=
  CategoryTheory.Functor.ext (fun _ => funext fun _ => Subsingleton.elim _ _)
    fun _ _ _ => funext fun _ => Subsingleton.elim _ _

/-- Two morphisms to a family of copies of the zero category with the same map of indices are
equal. -/
theorem zeroFam_hom_ext {X : PrOp.Fam.{w} k} {n : ℕ} {f g : X ⟶ zeroFam.{w} k n}
    (h : PrOp.Fam.Hom.index f = PrOp.Fam.Hom.index g) : f = g :=
  PrOp.Fam.Hom.ext' h (zeroFam_functor_eq k _ _)

/-- The morphism between families of copies of the zero category over a map of pointed finite
sets. -/
def zeroHom {m n : ℕ} (α : Fin m → Option (Fin n)) : zeroFam.{w} k m ⟶ zeroFam.{w} k n :=
  PrOp.Fam.Hom.mk' α (fun _ => (Functor.const _).obj ((Functor.empty _ : PrCat.ZeroCat.{w} k)))
    fun _ _ _ => PrCat.additive_linear_preservesColimits_zero k _

/-- The functor from pointed finite sets to families of categories that sends `⟨n⟩` to the
family of `n` copies of the zero category. -/
def zeroFunctor : FinPtd.{w + 2} ⥤ PrOp.Fam.{w} k where
  obj n := zeroFam k n.card
  map α := zeroHom k α
  map_id _ := zeroFam_hom_ext k (funext fun _ => rfl)
  map_comp _ _ := zeroFam_hom_ext k (funext fun _ => rfl)

/-- The map from the nerve of pointed finite sets to `PrOp k` that sends `⟨n⟩` to the family of
`n` copies of the zero category. -/
def zeroNerve : NFin.{w + 2} ⟶ PrOp.{w} k :=
  (⟨fun d => ↾fun (x : ComposableArrows FinPtd.{w + 2} d.unop.len) => x ⋙ zeroFunctor k,
    fun _ _ _ => rfl⟩ : NFin.{w + 2} ⟶ nerve (PrOp.Fam.{w} k)) ≫
      CoherentNerve.ofNerve (PrOp.Fam.{w} k)

/-- An edge of `PrOp k` from the empty family to the zero category is the edge of the object of
the zero category. -/
theorem ofNerve_mk₁_eq_edge_ofObj_zero {X Y : PrOp.Fam.{w} k} (hX : X = PrOp.Fam.empty k)
    (hY : Y = PrOp.Fam.single (PrCat.zero k)) (g : X ⟶ Y) :
    (CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
      PrOp.edge (PrOp.Fam.Hom.ofObj (D := PrCat.zero.{w} k) (Functor.empty _)) := by
  subst hX hY
  rw [← PrOp.Fam.Hom.ofObj_toObj g]
  exact congrArg (fun d => PrOp.edge (PrOp.Fam.Hom.ofObj (D := PrCat.zero.{w} k) d))
    (Subsingleton.elim _ _)

end PrOp

end PrTensor

namespace FactorizationHomology

open PrTensor

variable (k : Type w) [CommRing k]

/-- The zero algebra: the map from the ∞-category of surfaces to `PrOp k` that sends a family
of `n` surfaces to the family of `n` copies of the zero category. -/
def zeroAlgebra (s : Bool) : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k :=
  (Mfld2Op.{w + 1} s).2 ≫ PrOp.zeroNerve k

/-- The zero algebra sends the morphism from the empty family of surfaces to a surface to the
object of the zero category. -/
theorem zeroAlgebra_app_ofEmpty (s : Bool) (S : Surface.{w + 1} s) :
    (zeroAlgebra k s).app _ ((Mfld2Op.ofNerve s).app (op ⦋1⦌) (ComposableArrows.mk₁
      (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj _ _ S)))) =
        PrOp.edge (PrOp.Fam.Hom.ofObj (D := PrCat.zero.{w} k) (Functor.empty _)) := by
  have h := Mfld2Op.proj_ofNerve s (op ⦋1⦌) (ComposableArrows.mk₁
    (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj _ _ S)))
  change (CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋1⦌)
    (((Mfld2Op.{w + 1} s).2.app (op ⦋1⦌) _ : ComposableArrows FinPtd.{w + 2} 1) ⋙
      PrOp.zeroFunctor k) = _
  rw [h]
  change (CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋1⦌)
    ((ComposableArrows.mk₁ _ ⋙ OperadicNerve.Fam.indexFunctor _ _) ⋙ PrOp.zeroFunctor k) = _
  rw [CoherentNerve.mk₁_comp, CoherentNerve.mk₁_comp]
  exact PrOp.ofNerve_mk₁_eq_edge_ofObj_zero k (X := PrOp.zeroFam k 0) (Y := PrOp.zeroFam k 1)
    (Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0))) rfl _

end FactorizationHomology
