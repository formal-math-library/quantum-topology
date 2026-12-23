import Canon.AlgebraicGeometry.Group.Torsor.Galois
import Canon.CategoryTheory.Monoidal.BalancedQuotient
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Quotients of functors of groups

The spaces are functors of sets on a category `J`, for example functors of points. A functor of
groups `G` is a group object among them. For a map `i : K ⟶ G` of functors of groups, `G/K` is the
functor of the cosets, and for a space `Y` with an action of `G` the twisted product `G ×^K Y` is
`G/K × Y` by `[g, y] ↦ (g K, g y)`.

## Main definitions

* `ComplementaryLemmas.functorGrp G`: a functor of groups as a group object.
* `ComplementaryLemmas.cosetFunctor i`: the functor `G/K` of cosets, with the action of `G`.
* `ComplementaryLemmas.cosetQuotient i Y`: the quotients `G/K` and `G ×^K Y`.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace ComplementaryLemmas

variable {J : Type u} [Category.{v} J]

/-- Maps of functors of sets are equal if they agree on elements. -/
lemma functorHom_ext {A B : J ⥤ Type w} {f g : A ⟶ B} (h : ∀ j a, f.app j a = g.app j a) : f = g :=
  NatTrans.ext <| funext fun j => ConcreteCategory.hom_ext _ _ (h j)

/-- A functor of groups as a group object among the functors of sets. -/
def functorGrp (G : J ⥤ GrpCat.{w}) : Grp (J ⥤ Type w) where
  X := G ⋙ forget GrpCat
  grp :=
    { one := { app j := TypeCat.ofHom fun _ => (1 : G.obj j) }
      mul := { app j := TypeCat.ofHom fun p => (p.1 * p.2 : G.obj j) }
      inv := { app j := TypeCat.ofHom fun g => (g⁻¹ : G.obj j) }
      one_mul := functorHom_ext fun j x => one_mul (M := G.obj j) x.2
      mul_one := functorHom_ext fun j x => mul_one (M := G.obj j) x.1
      mul_assoc := functorHom_ext fun j x => mul_assoc (G := G.obj j) x.1.1 x.1.2 x.2
      left_inv := functorHom_ext fun j x => inv_mul_cancel (G := G.obj j) x
      right_inv := functorHom_ext fun j x => mul_inv_cancel (G := G.obj j) x }

/-- The action of the group `G j` on the set `Y j`, for an action of `G` on `Y`. -/
abbrev objAction (G : J ⥤ GrpCat.{w}) (Y : J ⥤ Type w) [ModObj (functorGrp G).X Y] (j : J) :
    MulAction (G.obj j) (Y.obj j) where
  smul g y := (γ[(functorGrp G).X, Y] : (functorGrp G).X ⊗ Y ⟶ Y).app j (g, y)
  one_smul y := ConcreteCategory.congr_hom (congrArg
    (fun t : 𝟙_ (J ⥤ Type w) ⊗ Y ⟶ Y => t.app j) (ModObj.one_smul_self (M := (functorGrp G).X) Y))
      ((PUnit.unit, y) : PUnit × Y.obj j)
  mul_smul g h y := ConcreteCategory.congr_hom (congrArg
    (fun t : ((functorGrp G).X ⊗ (functorGrp G).X) ⊗ Y ⟶ Y => t.app j)
      (ModObj.mul_smul_self (M := (functorGrp G).X) Y))
        (((g, h), y) : (G.obj j × G.obj j) × Y.obj j)

variable {K G : J ⥤ GrpCat.{w}} (i : K ⟶ G)

/-- A map of functors of groups as a map of group objects. -/
def functorGrpMap : (functorGrp K).X ⟶ (functorGrp G).X :=
  Functor.whiskerRight i (forget GrpCat)

instance : IsMonHom (functorGrpMap i) where
  one_hom := functorHom_ext fun j _ => map_one (i.app j).hom
  mul_hom := functorHom_ext fun j (x : K.obj j × K.obj j) => map_mul (i.app j).hom x.1 x.2

/-- The functor `G/K` of the cosets of `K` in `G`. -/
def cosetFunctor : J ⥤ Type w where
  obj j := G.obj j ⧸ (i.app j).hom.range
  map {a b} f := TypeCat.ofHom (Quotient.map' (G.map f).hom fun x y h => by
    obtain ⟨g, hg⟩ := QuotientGroup.leftRel_apply.1 h
    refine QuotientGroup.leftRel_apply.2 ⟨(K.map f).hom g, ?_⟩
    rw [← map_inv, ← map_mul, ← hg]
    exact ConcreteCategory.congr_hom (i.naturality f) g)
  map_id j := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.inductionOn' with
    | h g => exact congrArg Quotient.mk'' (ConcreteCategory.congr_hom (G.map_id j) g)
  map_comp f f' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quotient.inductionOn' with
    | h g => exact congrArg Quotient.mk'' (ConcreteCategory.congr_hom (G.map_comp f f') g)

/-- `G` acts on `G/K` by left translations. -/
instance : ModObj (functorGrp G).X (cosetFunctor i) where
  smul :=
    { app j := TypeCat.ofHom fun p : G.obj j × (G.obj j ⧸ (i.app j).hom.range) => p.1 • p.2
      naturality a b f := ConcreteCategory.hom_ext _ _
        fun p : G.obj a × (G.obj a ⧸ (i.app a).hom.range) => by
          obtain ⟨g, x⟩ := p
          induction x using Quotient.inductionOn' with
          | h x => exact congrArg Quotient.mk'' (map_mul (G.map f).hom g x).symm }
  one_smul := functorHom_ext fun j (p : PUnit × (G.obj j ⧸ (i.app j).hom.range)) =>
    one_smul (G.obj j) p.2
  mul_smul := functorHom_ext fun j
    (p : (G.obj j × G.obj j) × (G.obj j ⧸ (i.app j).hom.range)) => mul_smul p.1.1 p.1.2 p.2

/-- The quotient map `G ⟶ G/K`. -/
def toCosets : (functorGrp G).X ⟶ cosetFunctor i where
  app j := TypeCat.ofHom fun g => (QuotientGroup.mk g : G.obj j ⧸ (i.app j).hom.range)
  naturality _ _ _ := rfl

/-- A map of functors of sets is a quotient map if it is surjective and elements with the same image
are related. -/
def isColimitOfSurjective {A B X : J ⥤ Type w} {f g : A ⟶ B} {π : B ⟶ X} (h : f ≫ π = g ≫ π)
    (hs : ∀ j, Function.Surjective (π.app j))
    (hr : ∀ j b b', π.app j b = π.app j b' → ∃ a, f.app j a = b ∧ g.app j a = b') :
    IsColimit (Cofork.ofπ π h) := by
  have key (s : Cofork f g) (j : J) (b b' : B.obj j) (hb : π.app j b = π.app j b') :
      s.π.app j b = s.π.app j b' := by
    obtain ⟨a, rfl, rfl⟩ := hr j b b' hb
    exact ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t j) s.condition) a
  refine Cofork.IsColimit.mk _ (fun s =>
    { app j := TypeCat.ofHom fun x => s.π.app j (Function.surjInv (hs j) x)
      naturality i j φ := ConcreteCategory.hom_ext _ _ fun x =>
        (key s j _ (B.map φ (Function.surjInv (hs i) x)) ?_).trans
          (NatTrans.naturality_apply s.π φ _) }) (fun s => functorHom_ext fun j b =>
      key s j _ b (Function.surjInv_eq (hs j) _)) fun s m hm => functorHom_ext fun j x => ?_
  · exact (Function.surjInv_eq (hs j) _).trans ((NatTrans.naturality_apply π φ _).trans
      (congrArg (X.map φ) (Function.surjInv_eq (hs i) x))).symm
  · exact (congrArg (m.app j) (Function.surjInv_eq (hs j) x).symm).trans
      (ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t j) hm) _)

/-- `K` acts on `G` by right translations. -/
abbrev rightTranslations : RightActObj (functorGrp K).X (functorGrp G).X :=
  letI := RightActObj.regular (functorGrp G).X
  RightActObj.comap (functorGrpMap i)

/-- Two elements of `G` have the same coset if they differ by an element of `K`. -/
lemma exists_of_mk_eq {j : J} {g g' : G.obj j}
    (h : (QuotientGroup.mk g : G.obj j ⧸ (i.app j).hom.range) = QuotientGroup.mk g') :
    ∃ a, g' * (i.app j).hom a = g := by
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1 h.symm
  exact ⟨a, by rw [ha, mul_inv_cancel_left]⟩

/-- For a space `Y` with an action of `G`, the twisted product `G ×^K Y` is `G/K × Y` by
`[g, y] ↦ (g K, g y)`. -/
def cosetQuotient (Y : J ⥤ Type w) [ModObj (functorGrp G).X Y] :
    letI := rightTranslations i
    letI := Mod.scalarRestriction (functorGrpMap i) Y
    BalancedQuotient (functorGrp K).X (functorGrp G).X Y (cosetFunctor i) (cosetFunctor i ⊗ Y) :=
  letI := rightTranslations i
  letI := Mod.scalarRestriction (functorGrpMap i) Y
  letI := objAction G Y
  { π := toCosets i
    act_π := functorHom_ext fun j (p : G.obj j × K.obj j) =>
      QuotientGroup.mk_mul_of_mem p.1 ⟨p.2, rfl⟩
    isColimit_π := ⟨isColimitOfSurjective _ (fun j => Quotient.mk''_surjective) fun j g g' h => by
      obtain ⟨a, ha⟩ := exists_of_mk_eq i h
      exact ⟨(g', a), ha, rfl⟩⟩
    q := lift (fst _ _ ≫ toCosets i) γ[(functorGrp G).X, Y]
    act_q := functorHom_ext fun j (p : (G.obj j × K.obj j) × Y.obj j) =>
      Prod.ext (QuotientGroup.mk_mul_of_mem p.1.1 ⟨p.1.2, rfl⟩)
        (mul_smul p.1.1 ((i.app j).hom p.1.2) p.2)
    isColimit_q := ⟨isColimitOfSurjective _
      (fun j (p : (G.obj j ⧸ (i.app j).hom.range) × Y.obj j) => by
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective p.1
        exact ⟨(g, (g⁻¹ • p.2 : Y.obj j)), Prod.ext hg (smul_inv_smul g p.2)⟩)
      fun j (p p' : G.obj j × Y.obj j) h => by
        obtain ⟨a, ha⟩ := exists_of_mk_eq i (congrArg Prod.fst h)
        have h1 : (p'.1 * (i.app j).hom a) • p.2 = p'.1 • p'.2 :=
          (congrArg (· • p.2) ha).trans (congrArg Prod.snd h)
        exact ⟨((p'.1, a), p.2), Prod.ext ha rfl,
          Prod.ext rfl (smul_left_cancel p'.1 ((mul_smul _ _ _).symm.trans h1))⟩⟩ }

end ComplementaryLemmas
