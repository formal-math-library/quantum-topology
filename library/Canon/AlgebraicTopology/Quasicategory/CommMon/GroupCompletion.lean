import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
/-!
# Group completion and symmetric monoidal quasicategories

A commutative monoid in a quasicategory `X` is a functor from the nerve of the category of finite
based sets to `X` with the Segal property. This file defines group completions of commutative
monoids and free functors by their universal properties, symmetric monoidal quasicategories as
diagrams of quasicategories on the finite based sets, and the symmetric monoidal structure that a
localisation inherits.
-/

universe w u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial

noncomputable section

namespace SSet

variable {X : SSet.{w}}

/-- The edge `η` from `M` to `G` is a **group completion** in `X`: `M` is a commutative monoid, `G`
is a commutative group, and each map from `M` to a commutative group `H` factors through `η` in
exactly one way.  This is asked in the homotopy categories of functors on every simplicial set `K`,
for the constant functors with these values, so that it holds for the spaces of maps. -/
def IsGroupCompletion {M G : ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj X) _⦋0⦌}
    (η : Edge M G) : Prop :=
  IsSegalCommMonoid (homOfVertex M) ∧ IsSegalCommGroup (homOfVertex G) ∧
    ∀ (K : SSet.{w}) (H : ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj X) _⦋0⦌),
      IsSegalCommGroup (homOfVertex H) →
      let c := curry (snd K ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj X))
      Function.Bijective fun f : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
          ((ihom K).obj ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj X))) (c.app _ G) ⟶
          Truncated.HomotopyCategory.mk (c.app _ H) =>
        Truncated.HomotopyCategory.homMk (η.map c).toTruncated ≫ f

/-- The map `free` takes an object `x` of `X` to the **free object** on `x` among those functors
from the nerve of the finite based sets to `X` that have the property `P`.  It has values of this
kind, and there is a natural transformation `unit` from `x` to the value of `free x` at the based
set with one further point, such that each map from `x` to the value of `H` there comes, for an `H`
with the property `P`, from exactly one map from `free x` to `H`.  This is asked in the homotopy
categories of functors on every simplicial set `K`, so that it holds for the spaces of maps. -/
def IsFreeFunctor (P : ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj X) _⦋0⦌ → Prop)
    (free : X ⟶ (ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj X) : Prop :=
  let ev := evalAt X (nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))))
  (∀ x : X _⦋0⦌, P (free.app _ x)) ∧ ∃ unit : X ⊗ Δ[1] ⟶ X,
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ unit = 𝟙 X ∧
    ∃ unit_one : lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ unit = free ≫ ev,
    ∀ (x : X _⦋0⦌) (K : SSet.{w})
      (H : ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj X) _⦋0⦌),
      P H → Function.Bijective fun f : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
          ((ihom K).obj ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj X)))
          ((curry (snd K _)).app _ (free.app _ x)) ⟶
          Truncated.HomotopyCategory.mk ((curry (snd K _)).app _ H) =>
        Truncated.HomotopyCategory.homMk ((Edge.mk' (yonedaEquiv
            (lift (const x) (𝟙 Δ[1]) ≫ unit))).map (curry (snd K X))).toTruncated ≫
          eqToHom (congrArg Truncated.HomotopyCategory.mk (by
            have h : (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫
                lift (const x) (𝟙 Δ[1]) =
                  const x ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) := by
              ext1 <;> simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply,
                comp_lift, comp_const, Category.comp_id, lift_fst, lift_snd]
            rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← Category.assoc, h,
              Category.assoc, unit_one, yonedaEquiv_comp, yonedaEquiv_const]
            exact congrArg (fun g => g.app _ (free.app _ x))
              (show ev ≫ curry (snd K X) = curry (snd K _) ≫ (ihom K).map ev by
                rw [← curry_natural_left, ← curry_natural_right, whiskerLeft_snd]))) ≫
          (hoFunctor.map ((ihom K).map ev)).toFunctor.map f

/-- The functor `C` from the finite based sets to simplicial sets is a **symmetric monoidal
quasicategory**: its values are quasicategories, and the value at `n` is equivalent to the `n`-th
power of the value at `1` by the Segal map. -/
structure IsSymmMonQCat (C : FinBasedSet.Skel ⥤ SSet.{w}) : Prop where
  /-- The values are quasicategories. -/
  quasicategory (n : FinBasedSet.Skel) : (C.obj n).Quasicategory
  /-- The Segal maps are equivalences of quasicategories: they induce equivalences of the homotopy
  categories of functors on every simplicial set `A`. -/
  segal (n : ℕ) (A : SSet.{w}) :
    (hoEHomMap A (Pi.lift fun i : Fin n => C.map (FinBasedSet.rho n i))).IsEquivalence

/-- The category of symmetric monoidal quasicategories, a full subcategory of the functors from the
finite based sets to simplicial sets. -/
abbrev SymmMonQCat := ObjectProperty.FullSubcategory IsSymmMonQCat.{w}

namespace SymmMonQCat

/-- The morphisms that are equivalences of quasicategories at every finite based set. -/
def levelwiseEquivalences : MorphismProperty SymmMonQCat.{w} :=
  fun _ _ f => ∀ (n : FinBasedSet.Skel) (A : SSet.{w}), (hoEHomMap A (f.hom.app n)).IsEquivalence

/-- The symmetric monoidal structure on `Y` for which `F` is a symmetric monoidal functor from `C`,
whose underlying quasicategory is `X` through the equivalence `e`, and for which the tensor product
of `Y` preserves small colimits in each variable. -/
structure CanonicalStructure (C : SymmMonQCat.{w}) {X Y : SSet.{w}}
    (e : C.obj.obj (show FinBasedSet.Skel from (1 : ℕ)) ⟶ X) (F : X ⟶ Y) where
  /-- The map `e` is an equivalence. -/
  e_equiv (A : SSet.{w}) : (hoEHomMap A e).IsEquivalence
  /-- The symmetric monoidal quasicategory that gives the structure on `Y`. -/
  tensor : SymmMonQCat.{w}
  /-- Its underlying quasicategory is `Y` through this map. -/
  underlying : tensor.obj.obj (show FinBasedSet.Skel from (1 : ℕ)) ⟶ Y
  /-- This map is an equivalence. -/
  underlying_equiv (A : SSet.{w}) : (hoEHomMap A underlying).IsEquivalence
  /-- An inverse of the Segal map for two factors. -/
  pairing : tensor.obj.obj (show FinBasedSet.Skel from (1 : ℕ)) ⊗
    tensor.obj.obj (show FinBasedSet.Skel from (1 : ℕ)) ⟶
    tensor.obj.obj (show FinBasedSet.Skel from (2 : ℕ))
  /-- The pairing followed by the Segal map is isomorphic to the identity. -/
  pairing_segal : Nonempty ((hoFunctor.obj.equiv _).symm (diagramVertex
      (pairing ≫ Pi.lift fun i : Fin 2 => tensor.obj.map (FinBasedSet.rho 2 i))) ≅
    (hoFunctor.obj.equiv _).symm (diagramVertex
      (Pi.lift (f := fun _ : Fin 2 => tensor.obj.obj (show FinBasedSet.Skel from (1 : ℕ)))
        ![fst _ _, snd _ _])))
  /-- The tensor product with `t` on the left preserves small colimits. -/
  tensor_left (t : (tensor.obj.obj (show FinBasedSet.Skel from (1 : ℕ))) _⦋0⦌) :
    PreservesSmallColimits.{w}
      (lift (const t) (𝟙 _) ≫ pairing ≫ tensor.obj.map (FinBasedSet.fold 2))
  /-- So does the tensor product with `t` on the right. -/
  tensor_right (t : (tensor.obj.obj (show FinBasedSet.Skel from (1 : ℕ))) _⦋0⦌) :
    PreservesSmallColimits.{w}
      (lift (𝟙 _) (const t) ≫ pairing ≫ tensor.obj.map (FinBasedSet.fold 2))
  /-- A symmetric monoidal quasicategory that replaces `C`. -/
  source : SymmMonQCat.{w}
  /-- The map from the replacement to `C`. -/
  weq : source ⟶ C
  /-- It is an equivalence at every finite based set. -/
  weq_equiv : levelwiseEquivalences weq
  /-- The symmetric monoidal functor from the replacement to the structure on `Y`. -/
  freeMap : source ⟶ tensor
  /-- On the underlying quasicategories it is `F`, up to isomorphism. -/
  free_comm : Nonempty ((hoFunctor.obj.equiv _).symm
      (diagramVertex (freeMap.hom.app (show FinBasedSet.Skel from (1 : ℕ)) ≫ underlying)) ≅
    (hoFunctor.obj.equiv _).symm
      (diagramVertex (weq.hom.app (show FinBasedSet.Skel from (1 : ℕ)) ≫ e ≫ F)))

end SymmMonQCat

end SSet

/-- The functor `C` from the finite based sets to categories is a **symmetric monoidal category**:
the value at `n` is equivalent to the `n`-th power of the value at `1` by the Segal functor. -/
structure IsSymmMonCat (C : FinBasedSet.Skel ⥤ Cat.{u, u}) : Prop where
  /-- The Segal functors are equivalences. -/
  segal (n : ℕ) :
    (Functor.pi' fun i : Fin n => (C.map (FinBasedSet.rho n i)).toFunctor).IsEquivalence

/-- The category of symmetric monoidal categories in this form, a full subcategory of the functors
from the finite based sets to categories. -/
abbrev SymmMonCat := ObjectProperty.FullSubcategory IsSymmMonCat.{u}

/-- The morphisms that are equivalences of categories at every finite based set. -/
def SymmMonCat.levelwiseEquivalences : MorphismProperty SymmMonCat.{u} :=
  fun _ _ f => ∀ n : FinBasedSet.Skel, (f.hom.app n).toFunctor.IsEquivalence
