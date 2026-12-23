import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.InducedTopology
import Mathlib.NumberTheory.Padics.PadicIntegers
import Canon.NumberTheory.ArithmeticDuality.Torsion

universe u v w

open CategoryTheory

namespace CommAlgCat

variable (R : Type u) [CommRing R] (p : ℕ)

/-- The property of an `R`-algebra `S` that `p` is nilpotent in `S`.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, §4.1, unnumbered, p. 37.
Catalogue: nt-def-the-site-nilp-op-r-for-a-p-adically-complete-zp-algebra-r. -/
def pNilpotent : ObjectProperty (CommAlgCat.{u} R) := fun S => IsNilpotent (p : S)

/-- `Nilp_R`: the category of (commutative) `R`-algebras on which `p` is nilpotent, with all
`R`-algebra maps.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, §4.1, unnumbered, p. 37.
Catalogue: nt-def-the-site-nilp-op-r-for-a-p-adically-complete-zp-algebra-r. -/
abbrev PNilp : Type (u + 1) := (pNilpotent R p).FullSubcategory

/-- `Nilp_R^op`: the opposite of the category `PNilp R p` of `R`-algebras in which `p` is
nilpotent.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, §4.1, unnumbered, p. 37.
Catalogue: nt-def-the-site-nilp-op-r-for-a-p-adically-complete-zp-algebra-r. -/
abbrev PNilpOp : Type (u + 1) := (PNilp R p)ᵒᵖ

/-- The functor `Nilp_R^op → Sch`, `S ↦ Spec S`.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, §4.1, unnumbered, p. 37.
Catalogue: nt-def-the-site-nilp-op-r-for-a-p-adically-complete-zp-algebra-r. -/
noncomputable def specPNilpOp : PNilpOp R p ⥤ AlgebraicGeometry.Scheme.{u} :=
  (ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).op ⋙
    AlgebraicGeometry.Scheme.Spec

/-- The fpqc topology on `Nilp_R^op`, making it the site of the source: the coarsest topology in
which a sieve covers when its image under `Spec` generates an fpqc-covering sieve of schemes.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, §4.1, unnumbered, p. 37.
Catalogue: nt-def-the-site-nilp-op-r-for-a-p-adically-complete-zp-algebra-r. -/
noncomputable def fpqcTopologyPNilpOp : GrothendieckTopology (PNilpOp R p) :=
  (specPNilpOp R p).restrictedTopology AlgebraicGeometry.Scheme.fpqcTopology

/-- `Nilp`: the category of `ℤ_p`-algebras in which `p` is nilpotent.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, §4.1, unnumbered, p. 37.
Catalogue: nt-def-the-category-nilp-of-zp-algebras-on-which-p-is-nilpotent. -/
abbrev Nilp (p : ℕ) [Fact p.Prime] : Type 1 := PNilp ℤ_[p] p

end CommAlgCat

namespace AddCommGroup

variable (p : ℕ) (A : Type v) [AddCommGroup A]

/-- The universal cover `Ã = lim_{×p} A`: sequences `(x_n)` with `p x_{n+1} = x_n`.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, Definition 4.1.1, p. 37.
Catalogue: nt-def-tate-module-of-a-p-divisible-group. -/
def universalCover : AddSubgroup (ℕ → A) where
  carrier := {x | ∀ n, p • x (n + 1) = x n}
  add_mem' {x y} hx hy n := by simp only [Pi.add_apply, smul_add, hx n, hy n]
  zero_mem' n := by simp only [Pi.zero_apply, nsmul_zero]
  neg_mem' {x} hx n := by simp only [Pi.neg_apply, smul_neg, hx n]

/-- Membership in the universal cover `Ã`.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, Definition 4.1.1, p. 37.
Catalogue: nt-def-tate-module-of-a-p-divisible-group. -/
@[simp] lemma mem_universalCover {x : ℕ → A} :
    x ∈ universalCover p A ↔ ∀ n, p • x (n + 1) = x n := Iff.rfl

variable {A} {B : Type v} [AddCommGroup B]

/-- The map `T_p A → T_p B` induced by `f : A → B`, termwise, on the Tate module
`AddCommGroup.tateModule A (p : ℤ)`.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, Definition 4.1.1, p. 37.
Catalogue: nt-def-tate-module-of-a-p-divisible-group. -/
def tateModuleMap (f : A →+ B) : tateModule A (p : ℤ) →+ tateModule B (p : ℤ) :=
  ((f.compLeft ℕ).comp (tateModule A (p : ℤ)).subtype).codRestrict _ fun x =>
    ⟨fun n => by
      simp only [AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply,
        AddMonoidHom.compLeft_apply, ← map_zsmul, x.2.1 n, map_zero],
    fun n => by
      simp only [AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply,
        AddMonoidHom.compLeft_apply, ← map_zsmul, x.2.2 n]⟩

/-- The map `Ã → B̃` induced by `f : A → B`, termwise.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, Definition 4.1.1, p. 37.
Catalogue: nt-def-tate-module-of-a-p-divisible-group. -/
def universalCoverMap (f : A →+ B) : universalCover p A →+ universalCover p B :=
  ((f.compLeft ℕ).comp (universalCover p A).subtype).codRestrict _ fun x n => by
    simp only [AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply,
      AddMonoidHom.compLeft_apply, ← map_nsmul, x.2 n]

/-- The map `T_p A → T_p B` induced by `f` acts termwise.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, Definition 4.1.1, p. 37.
Catalogue: nt-def-tate-module-of-a-p-divisible-group. -/
@[simp] lemma tateModuleMap_apply (f : A →+ B) (x : tateModule A (p : ℤ)) (n : ℕ) :
    (tateModuleMap p f x : ℕ → B) n = f ((x : ℕ → A) n) := rfl

/-- The map `Ã → B̃` induced by `f` acts termwise.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, Definition 4.1.1, p. 37.
Catalogue: nt-def-tate-module-of-a-p-divisible-group. -/
@[simp] lemma universalCoverMap_apply (f : A →+ B) (x : universalCover p A) (n : ℕ) :
    (universalCoverMap p f x : ℕ → B) n = f ((x : ℕ → A) n) := rfl

end AddCommGroup

namespace CategoryTheory.Functor

variable (p : ℕ) {C : Type u} [Category.{w} C] (F : C ⥤ AddCommGrpCat.{v})

/-- The Tate module of a presheaf `F` of abelian groups (on `Nilp_R^op`, say):
`T_p F (S) = lim_n F(S)[pⁿ]`. For `F` the sheaf of a `p`-divisible group `G` this is `T_p(G)`.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, Definition 4.1.1, p. 37.
Catalogue: nt-def-tate-module-of-a-p-divisible-group. -/
def tateModule : C ⥤ AddCommGrpCat.{v} where
  obj S := AddCommGrpCat.of (AddCommGroup.tateModule (F.obj S) (p : ℤ))
  map f := AddCommGrpCat.ofHom (AddCommGroup.tateModuleMap p (F.map f).hom)
  map_id S := by
    ext x n
    simp only [map_id, AddCommGrpCat.hom_id, ConcreteCategory.hom_ofHom,
      AddCommGroup.tateModuleMap_apply, AddMonoidHom.id_apply]
  map_comp f g := by
    ext x n
    simp only [map_comp, AddCommGrpCat.hom_comp, ConcreteCategory.hom_ofHom,
      AddCommGroup.tateModuleMap_apply, AddMonoidHom.coe_comp, Function.comp_apply]

/-- The universal cover of a presheaf `F` of abelian groups: `F̃ (S) = lim_{×p} F(S)`. For `F`
the sheaf of a `p`-divisible group `G` this is `G̃`.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, Definition 4.1.1, p. 37.
Catalogue: nt-def-tate-module-of-a-p-divisible-group. -/
def universalCover : C ⥤ AddCommGrpCat.{v} where
  obj S := AddCommGrpCat.of (AddCommGroup.universalCover p (F.obj S))
  map f := AddCommGrpCat.ofHom (AddCommGroup.universalCoverMap p (F.map f).hom)
  map_id S := by
    ext x n
    simp only [map_id, AddCommGrpCat.hom_id, ConcreteCategory.hom_ofHom,
      AddCommGroup.universalCoverMap_apply, AddMonoidHom.id_apply]
  map_comp f g := by
    ext x n
    simp only [map_comp, AddCommGrpCat.hom_comp, ConcreteCategory.hom_ofHom,
      AddCommGroup.universalCoverMap_apply, AddMonoidHom.coe_comp, Function.comp_apply]

end CategoryTheory.Functor
