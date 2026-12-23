/-
The passage to nFoam• and the link homology of Queffelec and Rose.
-/
import Canon.Bicategory.ShiftedIdempotentCompletion
import Canon.FoamCategories.NFoam
import Canon.FoamCategories.QIdentity
import Canon.Lemmas.FoamCategories.Foam.TwoCategory
import Canon.Lemmas.FoamCategories.PresentedCoarser
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# The foam homology of a dual complex

In `nFoam•` a `1`-facet with `n` dots is zero.  A complex of webs of `nFoam` becomes one of
`nFoam•` by taking the classes of its foams.  The link homology of Queffelec and Rose is the
homology of the foams from a shifted identity web into the dual of such a complex.

## Main definitions

* `FoamCat.bulletFoam`: the class in `nFoam•` of a foam of `nFoam`; `FoamCat.bulletFoam.kernel`:
  the foams whose class is zero.
* `FoamCat.toBullet`: the functor from the webs of `nFoam` to those of `nFoam•`.
* `FoamCat.dualFoamHomology`: the homology of the foams from a web into a dual complex.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits PresentedBicategory

namespace FoamCat

/-- The extension of an additive functor to direct summands of formal sums is additive. -/
theorem functorExtension₂_mapMat_additive {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    ((Idempotents.functorExtension₂ (Mat_ C) (Mat_ D)).obj F.mapMat_).Additive :=
  ⟨fun {_ _ η θ} => Idempotents.Karoubi.Hom.ext
    (funext fun p => funext fun q => F.map_add (f := η.f p q) (g := θ.f p q))⟩

variable {k : Type u} [CommRing k] {n : ℕ}

/-- An object of `nFoam` as an object of `nFoam•`: the same sequence of labels. -/
abbrev bulletObj (a : NFoam k n) : NFoamBullet k n :=
  sumsOf (FoamTwoCategory.obj (FoamTwoCategory.label (underObj a)))

/-- The relations of `nFoam•` contain those of `nFoam`. -/
theorem foamRel_le_bulletFoamRel (o : Option (List ℕ)) (x y : List WebStep) :
    variantRel k n false o x y ⊆ variantRel k n true o x y :=
  fun _ => Or.inl

section Coarsen

variable {v v' : Bool} (h : ∀ o x y, variantRel k n v o x y ⊆ variantRel k n v' o x y)
  {a b : FoamTwoCategory k n v}

/-- A web read over other relations. -/
def coarsenWeb (v' : Bool) (f : a ⟶ b) :
    (FoamTwoCategory.obj (FoamTwoCategory.label a) : FoamTwoCategory k n v') ⟶
      FoamTwoCategory.obj (FoamTwoCategory.label b) :=
  ZeroWords.Hom.mk (FoamTwoCategory.word f) (FoamTwoCategory.wordAct_word f)

/-- The class of a foam modulo more relations. -/
def coarsenFoam {f g : a ⟶ b} (η : f ⟶ g) : coarsenWeb v' f ⟶ coarsenWeb v' g :=
  coarsenClass h _ _ _ η

/-- The class of an identity. -/
theorem coarsenFoam_id (f : a ⟶ b) : coarsenFoam h (𝟙 f) = 𝟙 (coarsenWeb v' f) :=
  rfl

/-- The class of a composite. -/
theorem coarsenFoam_comp {f g e : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ e) :
    coarsenFoam h (η ≫ θ) = coarsenFoam h η ≫ coarsenFoam h θ :=
  coarsenClass_comp h η θ

/-- The class of a sum. -/
theorem coarsenFoam_add {f g : a ⟶ b} (η θ : f ⟶ g) :
    coarsenFoam h (η + θ) = coarsenFoam h η + coarsenFoam h θ :=
  map_add (coarsenClass h _ _ _) η θ

end Coarsen

/-- The class in `nFoam•` of a homogeneous foam is homogeneous. -/
theorem coarsenFoam_mem_deg {a b : NFoamDiagrams k n} {f g : a ⟶ b} {η : f ⟶ g} {d : ℤ}
    (hη : η ∈ Grading.deg f g d) :
    coarsenFoam foamRel_le_bulletFoamRel η ∈ Grading.deg (coarsenWeb true f) (coarsenWeb true g) d :=
  coarsenClass_mem_degree foamRel_le_bulletFoamRel hη

/-- An object of `nFoam`'s diagrams as one of `nFoam•`: the same sequence of labels. -/
abbrev bulletLabel (a : NFoamDiagrams k n) : NFoamBulletDiagrams k n :=
  FoamTwoCategory.obj (FoamTwoCategory.label a)

/-- A web of `nFoam` in `nFoam•`. -/
def bulletWeb {a b : NFoamDiagrams k n} (f : a ⟶ b) : bulletLabel a ⟶ bulletLabel b :=
  coarsenWeb true f

/-- Imposing the relation of `nFoam•` on a foam of `nFoam`: the 2-morphism of `nFoam•` given by
the same combination of foams between the webs with the same words, taken modulo the relations of
`nFoam` together with the vanishing of `n` dots on a `1`-facet.  On every pair of webs this is the
quotient map by which `nFoam•` is obtained from `nFoam`.

See more: queffelec-rose-athfraksl-n-foam p.177
Convention: as for `NFoamBulletDiagrams`; that 2-category is the page's `nFoam•`, and this is its quotient map from `nFoam`. -/
def bulletFoam {a b : NFoamDiagrams k n} {f g : a ⟶ b} (η : f ⟶ g) : bulletWeb f ⟶ bulletWeb g :=
  coarsenFoam foamRel_le_bulletFoamRel η

/-- The foams of `nFoam` between two webs that are zero in `nFoam•`. -/
def bulletFoam.kernel {a b : NFoamDiagrams k n} (f g : a ⟶ b) : Set (f ⟶ g) :=
  {η | bulletFoam η = 0}

/-- The class in `nFoam•` of a homogeneous foam of `nFoam` is homogeneous. -/
theorem bulletFoam_mem_deg {a b : NFoamDiagrams k n} {f g : a ⟶ b} {η : f ⟶ g} {d : ℤ}
    (hη : η ∈ Grading.deg f g d) : bulletFoam η ∈ Grading.deg (bulletWeb f) (bulletWeb g) d :=
  coarsenFoam_mem_deg hη

/-- The functor on shifted webs. -/
def bulletShifted (a b : FormalSums (Shifted (NFoamDiagrams k n))) : (a.as ⟶ b.as) ⥤
    (FormalSums.as (C := Shifted (NFoamBulletDiagrams k n)) (bulletObj a) ⟶
      FormalSums.as (C := Shifted (NFoamBulletDiagrams k n)) (bulletObj b)) where
  obj f := (bulletWeb f.1, f.2)
  map η := ⟨bulletFoam η.1, bulletFoam_mem_deg η.2⟩
  map_id _ := Subtype.ext (coarsenFoam_id _ _)
  map_comp η θ := Subtype.ext (coarsenFoam_comp _ η.1 θ.1)

instance bulletShifted_additive (a b : FormalSums (Shifted (NFoamDiagrams k n))) :
    (bulletShifted a b).Additive :=
  ⟨fun {_ _ η θ} => Subtype.ext (coarsenFoam_add _ η.1 θ.1)⟩

/-- The functor from the formal sums of shifted webs between two objects of `nFoam`, with their
direct summands, to those of `nFoam•`: each entry of a matrix of foams goes to its class.

See more: queffelec-rose-athfraksl-n-foam p.177
Convention: `nFoam•` has the webs of `nFoam` and more relations. -/
def toBullet (a b : NFoam k n) :
    Idempotents.Karoubi (a ⟶ b) ⥤ Idempotents.Karoubi (bulletObj a ⟶ bulletObj b) :=
  (Idempotents.functorExtension₂ _ _).obj (bulletShifted a b).mapMat_

instance toBullet_additive (a b : NFoam k n) : (toBullet a b).Additive :=
  functorExtension₂_mapMat_additive (bulletShifted a b)

/-- The bigraded homology in `nFoam•` of the dual of a complex `K` of webs from `a` to itself:
the homology in degree `i` of the foams of degree zero out of the identity web into the dual,
with the quantum degree `j`.  The dual has the term `K^{-p}` in degree `p` and lives in the
opposite category, where the foams read backwards and a shift `t` counts as `-t`; so the foams of
degree `j` are those from a summand `W{t}` of `K^{-i}` to the identity web that have the degree
`j + t` as foams of `nFoam•`, that is the 2-morphisms to `qIdentity a j`.  The source's foams from
`1` to `q^k 1` vanish for `k < 0`.

See more: queffelec-rose-athfraksl-n-foam p.194
See more: queffelec-rose-athfraksl-n-foam p.178
Convention: `K` is a complex of `nFoam`, where the invariant of a link lies (p. 178), read in `nFoam•`; any `k` and boundary; the dual lies in the opposite category, not by turning the foams upside down; `q^k` lowers degrees, so degree `j`, where a dot counts `2`, is `Hom(q^{-j} 1, -)` of the source's functor. -/
def dualFoamHomology {a : NFoam k n} (K : CochainComplex (Idempotents.Karoubi (a ⟶ a)) ℤ)
    (i j : ℤ) : ModuleCat.{u} k :=
  letI : ∀ x y : NFoamBullet k n, Linear k (x ⟶ y) :=
    Shifted.formalSumsHomLinear k (NFoamBulletDiagrams k n) smul_mem_bulletDegree
  letI : Linear k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear k
  ((((linearYoneda k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a))).obj
      ((toBullet a a).obj (qIdentity a j))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((CochainComplex.opEquivalence (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a))).functor.obj
      (Opposite.op (((toBullet a a).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))).homology i

end FoamCat

end
