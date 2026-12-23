/-
The graded 2-categories of `sl_2` foams.
-/
import Canon.FoamCategories.LinearTwoCategory
import Canon.FoamCategories.Sl2.Foam
import Canon.Lemmas.FurtherTheory.FoamCategories.AbsorbingObject
import Canon.Lemmas.FurtherTheory.FoamCategories.InducedBicategoryLinear
import Canon.Lemmas.FoamCategories.ShiftedFormalSumsLinear
import Canon.Lemmas.FoamCategories.Sl2.FoamDegrees
import Mathlib.CategoryTheory.ConcreteCategory.Bundled

/-!
# The graded 2-categories of `sl_2` foams

The relations of `sl_2` foams are homogeneous, so the presented 2-categories are graded. With
formal shifts and direct sums adjoined they are biequivalent to the 2-categories `2BFoam_m` of
Lauda, Queffelec and Rose, for all sums of the labels at once, and to their quotient by the
parameter. The coefficients lie in a commutative ring `k`, which is `ℤ` where none is given.

* `FoamCat.Sl2.FoamDiagrams m k`, `FoamCat.Sl2.FoamZeroDiagrams m k`: all foams, of every degree,
  with the bicategory of sums of shifted webs made from them.
* `FoamCat.Sl2.Foam m k`, `FoamCat.Sl2.FoamZero m k`: the additive 2-categories of shifted webs and
  foams of degree zero.
* `FoamCat.Sl2.FoamZero.Equal`: equality of combinations of foams when the parameter is `0`.
-/

open CategoryTheory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {k : Type} [CommRing k]

/-- The relations of foams are homogeneous. -/
theorem relations_homogeneous (x : Option (Labels m)) (u v : List (Rung m)) (ρ : Cell m k)
    (h : ρ ∈ relations x u v) : ∃ n, ρ ∈ PreCell.homogeneousPart k Gen.degree n := by
  rcases h with h | h | ⟨-, -, -, rfl⟩
  · exact h.homogeneous
  · exact h.homogeneous
  · exact ⟨0, one_mem_homogeneousPart⟩

/-- The relations of foams with vanishing parameter are homogeneous. -/
theorem relationsZero_homogeneous (x : Option (Labels m)) (u v : List (Rung m)) (ρ : Cell m k)
    (h : ρ ∈ relationsZero x u v) : ∃ n, ρ ∈ PreCell.homogeneousPart k Gen.degree n := by
  rcases h with h | ⟨-, -, rfl⟩
  · exact relations_homogeneous x u v ρ h
  · exact ⟨4, param_mem⟩

/-- The bicategory of the formal direct sums of shifted 1-morphisms of a graded bicategory: a
2-morphism is a matrix of 2-morphisms that preserve the degree. -/
abbrev sumsOfShifts {C : Type} [Bicategory.{0, 0} C] [∀ a b : C, Preadditive (a ⟶ b)]
    (_ : Bicategory.Grading C) :
    Bicategory.{0, 1} (Bicategory.FormalSums (Bicategory.Shifted C)) :=
  Bicategory.Shifted.instBicategoryFormalSums C

variable (m)

/-- The `k`-linear 2-category of `sl_2` foams between ladder webs on `m` uprights, for a commutative
ring `k`, in two forms on the same objects, the sequences of labels `0`, `1`, `2` and a zero object.
It is the source's 2-category of all enhanced webs and foams (`FoamCat.Sl2.AllWebs`) up to
biequivalence: ladders have the same foams of every degree between them there, every web is a direct
sum of shifted ladders (`FoamCat.Sl2.FoamDiagrams.bijOn_toWebs`), and so the additive forms are
biequivalent (`FoamCat.Sl2.Foam.isBiequivalence_toWebs`). There the 1-morphisms are the webs drawn
in the plane with straight segments (`FoamCat.Sl2.ThickSegments.IsWebBetween.exists_isCarried_hom`),
and over `ℤ` the 2-morphisms are the combinations of foams in space, of which one is zero exactly if
it evaluates to zero however it is closed off (`FoamCat.Sl2.AllWebs.exists_surjective_isClassOf`).

Convention: left-directed ladder webs, no oriented cup, cap, circle: others are sums of these (p. 157), so equivalent; 3-dotted sphere free (p. 67); forms of p. 49 (`W{t}` is `q^{-t} W`) and QR p. 59 (all degrees, no shifts or sums); QR p. 98's degree, minus LQR's; all `N` at once; any ring `k`, `ℤ` by default.

* The additive form is the bicategory of `Foam`: its 1-morphisms are formal direct sums of shifted
  ladder webs, its 2-morphisms matrices of `k`-linear combinations of foams modulo isotopy and the
  local relations, an entry from `W{t}` to `W'{t'}` having degree `t - t'`.
* The graded pre-additive form, of which the former is made, is strict: its 1-morphisms are the
  ladder webs alone, its 2-morphisms the combinations of foams of every degree.

A foam has the degree of its surface in space (`FoamCat.Sl2.AllWebs.existsUnique_isClassOf`). When
this is closed off by identities, that is minus the Euler characteristic of what is left when the
facets labelled `2` are deleted, plus `2` for every dot (`GlFoam.DecoratedFoam.degree_two`). The
sphere with three dots is free, as the relations of the source leave it, and two dots on a facet
labelled `1` are this sphere. Over `ℤ` a combination of foams vanishes exactly if its surfaces in
space evaluate to zero however they are closed off: `FoamCat.Sl2.localRelation_iff_surfaceValues`.

The value bundles both forms and the zero object.

See more: lqr-khovanov-homology-skew p.49
See more: lqr-khovanov-homology-skew p.29
See more: queffelec-rose-athfraksl-n-foam p.59
See more: queffelec-rose-athfraksl-n-foam p.98 -/
abbrev FoamDiagrams (k : Type := ℤ) [CommRing k] :
    Bundled fun C : Type => (_ : Bicategory.{0, 0} C) ×'
      (_ : Bicategory.Strict C ×'
        Bicategory.{0, 1} (Bicategory.FormalSums (Bicategory.Shifted C))) ×'
      (_ : ∀ a b : C, Preadditive (a ⟶ b)) ×' (_ : Bicategory.Grading C) ×'
      (_ : ∀ a b : C, Linear k (a ⟶ b)) ×' (_ : BicategoryLinear k C) ×'
      ∃ z : C, Bicategory.IsZeroObject z ∧ ∀ a : C,
        Nonempty (Mat_ (a ⟶ z) ≌ Discrete PUnit.{1}) ∧
          Nonempty (Mat_ (z ⟶ a) ≌ Discrete PUnit.{1}) :=
  ⟨PresentedBicategory k (Rung.act (m := m)) Gen.reg Gen.dom Gen.cod relations,
    PresentedBicategory.bicategory,
    ⟨PresentedBicategory.strict, sumsOfShifts <| PresentedBicategory.grading Gen.degree
      fun x u v ρ h _ => relations_homogeneous x u v ρ h⟩,
    PresentedBicategory.homPreadditive,
    PresentedBicategory.grading Gen.degree fun x u v ρ h _ => relations_homogeneous x u v ρ h,
    PresentedBicategory.homLinear,
    FurtherTheory.bicategoryLinear_presentedBicategory k Rung.act Gen.reg Gen.dom Gen.cod relations,
    FurtherTheory.exists_zero_presented (z := none) (fun _ => rfl)
      (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))⟩

/-- The bicategory of ladders and foams. -/
instance FoamDiagrams.bicategory (k : Type := ℤ) [CommRing k] : Bicategory (FoamDiagrams m k) :=
  (FoamDiagrams m k).str.1

/-- The bicategory of ladders and foams is strict. -/
instance FoamDiagrams.strict (k : Type := ℤ) [CommRing k] :
    Bicategory.Strict (FoamDiagrams m k) := (FoamDiagrams m k).str.2.1.1

/-- The category of ladders and foams between two sequences of labels. -/
instance FoamDiagrams.homCategory {k : Type} [CommRing k] (a b : FoamDiagrams m k) :
    Category (a ⟶ b) := (FoamDiagrams.bicategory m k).homCategory a b

/-- The addition of foams. -/
instance FoamDiagrams.homPreadditive {k : Type} [CommRing k] (a b : FoamDiagrams m k) :
    Preadditive (a ⟶ b) := (FoamDiagrams m k).str.2.2.1 a b

/-- The grading of foams by degree. -/
instance FoamDiagrams.grading (k : Type := ℤ) [CommRing k] :
    Bicategory.Grading (FoamDiagrams m k) := (FoamDiagrams m k).str.2.2.2.1

/-- The `k`-linear 2-category of `sl_2` foams in which the parameter, the sphere with three dots, is
`0`, for a commutative ring `k`. It is the source's 2-category of all enhanced webs and foams
(`FoamCat.Sl2.AllWebs`) up to biequivalence: ladders have the same foams of every degree between
them there, every web is a direct sum of shifted ladders
(`FoamCat.Sl2.FoamZeroDiagrams.bijOn_deg_toWebs`), and so the additive forms are biequivalent
(`FoamCat.Sl2.FoamZero.toWebs_isBiequivalence`). There the 1-morphisms are the webs drawn in the
plane with straight segments (`FoamCat.Sl2.ThickSegments.IsWebBetween.exists_isCarried_hom`), and
over `ℤ` the 2-morphisms are the combinations of foams in space, modulo those that evaluate to zero
however they are closed off (`FoamCat.Sl2.AllWebs.exists_surjective_isClassOf`) and the multiples of
the parameter (`FoamCat.Sl2.AllWebs.exists_sphere_mul`).

Convention: p. 49's at parameter `0` (p. 160); `W{t}` is `q^{-t} W`; and a pre-additive form (QR p. 59): all degrees, no sums or shifts; left-directed ladder webs (p. 157): no oriented cup, cap or circle; all sums `N` at once; sources differ: QR p. 98's degree, minus LQR's; any ring `k`, `ℤ` by default.

It has the two forms of `FoamDiagrams`: the additive one, with formal direct sums of shifted ladder
webs and matrices of foams of degree zero between them, is the bicategory of `FoamZero`, and the
graded pre-additive one has the ladder webs alone and the foams of every degree. A dot has degree
`2`. It is bundled as `FoamDiagrams` is. Between closed ladders a combination of foams vanishes
exactly if every closed foam that it completes evaluates to zero:
`FoamCat.Sl2.FoamSanity.relationsZero_iff_closed_off`.

See more: lqr-khovanov-homology-skew p.160
See more: lqr-khovanov-homology-skew p.49
See more: lqr-khovanov-homology-skew p.29
See more: queffelec-rose-athfraksl-n-foam p.98 -/
abbrev FoamZeroDiagrams (k : Type := ℤ) [CommRing k] :
    Bundled fun C : Type => (_ : Bicategory.{0, 0} C) ×'
      (_ : Bicategory.Strict C ×'
        Bicategory.{0, 1} (Bicategory.FormalSums (Bicategory.Shifted C))) ×'
      (_ : ∀ a b : C, Preadditive (a ⟶ b)) ×' (_ : Bicategory.Grading C) ×'
      (_ : ∀ a b : C, Linear k (a ⟶ b)) ×' (_ : BicategoryLinear k C) ×'
      ∃ z : C, Bicategory.IsZeroObject z ∧ ∀ a : C,
        Nonempty (Mat_ (a ⟶ z) ≌ Discrete PUnit.{1}) ∧
          Nonempty (Mat_ (z ⟶ a) ≌ Discrete PUnit.{1}) :=
  ⟨PresentedBicategory k (Rung.act (m := m)) Gen.reg Gen.dom Gen.cod relationsZero,
    PresentedBicategory.bicategory,
    ⟨PresentedBicategory.strict, sumsOfShifts <| PresentedBicategory.grading Gen.degree
      fun x u v ρ h _ => relationsZero_homogeneous x u v ρ h⟩,
    PresentedBicategory.homPreadditive,
    PresentedBicategory.grading Gen.degree fun x u v ρ h _ =>
      relationsZero_homogeneous x u v ρ h,
    PresentedBicategory.homLinear,
    FurtherTheory.bicategoryLinear_presentedBicategory k Rung.act Gen.reg Gen.dom Gen.cod
      relationsZero,
    FurtherTheory.exists_zero_presented (z := none) (fun _ => rfl)
      (.inl (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩)))⟩

/-- The bicategory of ladders and foams at parameter zero. -/
instance FoamZeroDiagrams.bicategory (k : Type := ℤ) [CommRing k] :
    Bicategory (FoamZeroDiagrams m k) := (FoamZeroDiagrams m k).str.1

/-- The bicategory of ladders and foams at parameter zero is strict. -/
instance FoamZeroDiagrams.strict (k : Type := ℤ) [CommRing k] :
    Bicategory.Strict (FoamZeroDiagrams m k) := (FoamZeroDiagrams m k).str.2.1.1

/-- The category of ladders and foams at parameter zero between two sequences of labels. -/
instance FoamZeroDiagrams.homCategory {k : Type} [CommRing k] (a b : FoamZeroDiagrams m k) :
    Category (a ⟶ b) := (FoamZeroDiagrams.bicategory m k).homCategory a b

/-- The addition of foams at parameter zero. -/
instance FoamZeroDiagrams.homPreadditive {k : Type} [CommRing k] (a b : FoamZeroDiagrams m k) :
    Preadditive (a ⟶ b) := (FoamZeroDiagrams m k).str.2.2.1 a b

/-- The grading of foams with vanishing parameter by degree. -/
instance FoamZeroDiagrams.grading (k : Type := ℤ) [CommRing k] :
    Bicategory.Grading (FoamZeroDiagrams m k) := (FoamZeroDiagrams m k).str.2.2.2.1

/-- The graded additive `k`-linear 2-category of `sl_2` foams on `m` uprights, for a commutative
ring `k`: the objects are the sequences of labels `0`, `1`, `2` and a zero object, the 1-morphisms
the formal direct sums of shifted ladder webs, and the 2-morphisms the matrices of `k`-linear
combinations of foams with an entry from `W{t}` to `W'{t'}` of degree `t - t'`. It is biequivalent
to the source's 2-category of all enhanced webs, with cups, caps and circles in both directions, and
all foams between them: `FoamCat.Sl2.Foam.isBiequivalence_toWebs`. That one is `FoamCat.Sl2.AllWebs`
with shifts and sums adjoined: its webs are those drawn in the plane with straight segments
(`FoamCat.Sl2.ThickSegments.IsWebBetween.exists_isCarried_hom`), and over `ℤ` the 2-morphisms
between them are the combinations of foams in space, of which one is zero exactly if it evaluates to
zero however it is closed off (`FoamCat.Sl2.AllWebs.exists_surjective_isClassOf`).

Convention: `W{t}` is `q^{-t} W`, degree of QR p. 98, minus LQR's; parameter, the three-dotted sphere, free as on p. 67; left-directed ladder webs only: no oriented cup, cap, circle; other webs sums of ladders (p. 157), so equivalent; each sum `N` a full sub-2-category; `k` any commutative ring, `ℤ` by default.

Over the integers every 1-morphism is a direct sum of shifted webs
(`FoamCat.Sl2.Foam.exists_iso_biproduct_web`), every 2-morphism between two shifted webs is a
combination of foams (`FoamCat.Sl2.Foam.exists_eq_matrix`), and two combinations are the same
2-morphism exactly if their surfaces in space evaluate alike however they are closed off
(`FoamCat.Sl2.Foam.matrix_eq_matrix_iff`).

The value is the type of the objects bundled with its structure: the bicategory, the addition of
2-morphisms, the finite direct sums of 1-morphisms, the scalars, the linearity of both compositions,
and the zero object, between which and any object there is one 1-morphism, in either direction, up
to a unique isomorphism.

See more: lqr-khovanov-homology-skew p.49
See more: lqr-khovanov-homology-skew p.29
See more: queffelec-rose-athfraksl-n-foam p.59
See more: queffelec-rose-athfraksl-n-foam p.98 -/
abbrev Foam (k : Type := ℤ) [CommRing k] : Bundled fun C : Type =>
    (_ : Bicategory.{0, 1} C) ×' (_ : ∀ a b : C, Preadditive (a ⟶ b)) ×'
      (_ : ∀ a b : C, Limits.HasFiniteBiproducts (a ⟶ b)) ×'
      (_ : ∀ a b : C, Linear k (a ⟶ b)) ×' (_ : BicategoryLinear k C) ×'
      ∃ z : C, ∀ a : C, Nonempty ((a ⟶ z) ≌ Discrete PUnit.{1}) ∧
        Nonempty ((z ⟶ a) ≌ Discrete PUnit.{1}) :=
  letI := (FoamDiagrams m k).str.2.2.2.2.1
  ⟨Bicategory.FormalSums (Bicategory.Shifted (FoamDiagrams m k)), inferInstance, inferInstance,
    inferInstance,
    Bicategory.Shifted.formalSumsHomLinear k (FoamDiagrams m k)
      fun r _ hx => Submodule.smul_mem _ r hx,
    Bicategory.Shifted.formalSums_bicategoryLinear (fun r _ hx => Submodule.smul_mem _ r hx)
      (FoamDiagrams m k).str.2.2.2.2.2.1.whiskerLeft_smul
      (FoamDiagrams m k).str.2.2.2.2.2.1.smul_whiskerRight,
    FurtherTheory.exists_zero_formalSums (FoamDiagrams m k).str.2.2.2.2.2.2⟩

/-- The bicategory of sums of shifted ladders. -/
instance Foam.bicategory (k : Type := ℤ) [CommRing k] : Bicategory (Foam m k) :=
  (Foam m k).str.1

/-- The addition of matrices of foams. -/
instance Foam.homPreadditive {k : Type} [CommRing k] (a b : Foam m k) : Preadditive (a ⟶ b) :=
  (Foam m k).str.2.1 a b

/-- The 1-morphisms have finite direct sums. -/
instance Foam.hasFiniteBiproducts {k : Type} [CommRing k] (a b : Foam m k) :
    Limits.HasFiniteBiproducts (a ⟶ b) := (Foam m k).str.2.2.1 a b

/-- Horizontal composition is biadditive. -/
instance Foam.locallyPreadditive (k : Type := ℤ) [CommRing k] :
    Bicategory.LocallyPreadditive (Foam m k) :=
  letI := (Foam m k).str.2.2.2.1
  ⟨(Foam m k).str.2.2.2.2.1.whiskerLeft_add, (Foam m k).str.2.2.2.2.1.add_whiskerRight⟩

/-- The quotient of the `k`-linear 2-category of `sl_2` foams in which the three-dotted sphere is
`0`, for a commutative ring `k`. It is biequivalent to the source's 2-category of all enhanced webs,
with cups, caps and circles in both directions, and all foams between them:
`FoamCat.Sl2.FoamZero.toWebs_isBiequivalence`. That one is `FoamCat.Sl2.AllWebs` with shifts and
sums adjoined: its webs are those drawn in the plane with straight segments
(`FoamCat.Sl2.ThickSegments.IsWebBetween.exists_isCarried_hom`), and over `ℤ` the 2-morphisms
between them are the combinations of foams in space, modulo those that evaluate to zero however they
are closed off (`FoamCat.Sl2.AllWebs.exists_surjective_isClassOf`) and the multiples of the
three-dotted sphere (`FoamCat.Sl2.AllWebs.exists_sphere_mul`).

It is bundled as `Foam` is. Over `ℤ` the foams from the identity web to a resolution of a link
diagram are a free abelian group whose rank is `2` to the number of circles:
`FurtherTheory.Sl2Foam.finrank_stateSpace_resolve`.

See more: lqr-khovanov-homology-skew p.49
See more: lqr-khovanov-homology-skew p.160
See more: lqr-khovanov-homology-skew p.28
See more: queffelec-rose-athfraksl-n-foam p.98
Convention: parameter `0`; `W{t}` is `q^{-t} W`, degree of QR p. 98, minus LQR's; left-directed ladder webs only: no oriented cup, cap, circle; other webs sums of ladders (p. 157), so equivalent; each sum `N` a full sub-2-category; `k` any commutative ring, `ℤ` by default. -/
abbrev FoamZero (k : Type := ℤ) [CommRing k] : Bundled fun C : Type =>
    (_ : Bicategory.{0, 1} C) ×' (_ : ∀ a b : C, Preadditive (a ⟶ b)) ×'
      (_ : ∀ a b : C, Limits.HasFiniteBiproducts (a ⟶ b)) ×'
      (_ : ∀ a b : C, Linear k (a ⟶ b)) ×' (_ : BicategoryLinear k C) ×'
      ∃ z : C, ∀ a : C, Nonempty ((a ⟶ z) ≌ Discrete PUnit.{1}) ∧
        Nonempty ((z ⟶ a) ≌ Discrete PUnit.{1}) :=
  letI := (FoamZeroDiagrams m k).str.2.2.2.2.1
  ⟨Bicategory.FormalSums (Bicategory.Shifted (FoamZeroDiagrams m k)), inferInstance,
    inferInstance, inferInstance,
    Bicategory.Shifted.formalSumsHomLinear k (FoamZeroDiagrams m k)
      fun r _ hx => Submodule.smul_mem _ r hx,
    Bicategory.Shifted.formalSums_bicategoryLinear (fun r _ hx => Submodule.smul_mem _ r hx)
      (FoamZeroDiagrams m k).str.2.2.2.2.2.1.whiskerLeft_smul
      (FoamZeroDiagrams m k).str.2.2.2.2.2.1.smul_whiskerRight,
    FurtherTheory.exists_zero_formalSums (FoamZeroDiagrams m k).str.2.2.2.2.2.2⟩

/-- The bicategory of sums of shifted ladders at parameter zero. -/
instance FoamZero.bicategory (k : Type := ℤ) [CommRing k] : Bicategory (FoamZero m k) :=
  (FoamZero m k).str.1

/-- The addition of matrices of foams at parameter zero. -/
instance FoamZero.homPreadditive {k : Type} [CommRing k] (a b : FoamZero m k) :
    Preadditive (a ⟶ b) := (FoamZero m k).str.2.1 a b

/-- The 1-morphisms at parameter zero have finite direct sums. -/
instance FoamZero.hasFiniteBiproducts {k : Type} [CommRing k] (a b : FoamZero m k) :
    Limits.HasFiniteBiproducts (a ⟶ b) := (FoamZero m k).str.2.2.1 a b

/-- Horizontal composition at parameter zero is biadditive. -/
instance FoamZero.locallyPreadditive (k : Type := ℤ) [CommRing k] :
    Bicategory.LocallyPreadditive (FoamZero m k) :=
  letI := (FoamZero m k).str.2.2.2.1
  ⟨(FoamZero m k).str.2.2.2.2.1.whiskerLeft_add, (FoamZero m k).str.2.2.2.2.1.add_whiskerRight⟩

variable {m}

/-- Two combinations of composable foams from the word `u` to the word `v` over `x` are equal when
the parameter is `0`: their difference is in the ideal that the relations generate under the two
compositions of foams. Equivalently the foams between the webs of the two ladders are equal in the
2-category of all enhanced webs and foams, ladders or not:
`FoamCat.Sl2.FoamZero.equal_iff_map₂_toWebs_eq`. This is so exactly if they differ, up to the
relations of foams, by a multiple of the parameter
(`FoamCat.Sl2.FoamZero.equal_iff_exists_param_mul`), and between closed ladders exactly if both
evaluate to the same integer, however they are closed off
(`FoamCat.Sl2.foamZero_equal_iff_coeff_zero_eq`).

See more: lqr-khovanov-homology-skew p.160
Convention: over `ℤ`, as the results here are, so that `k`-linear combinations are integral combinations; combinations of composable diagrams only, a product being their vertical composite, so that this is equality of 2-morphisms of `FoamZeroDiagrams`. -/
def FoamZero.Equal (x : Option (Labels m)) (u v : List (Rung m))
    (ρ ρ' : cells ℤ Rung.act Gen.reg Gen.dom Gen.cod x u v) : Prop :=
  ρ.1 - ρ'.1 ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero x u v

end FoamCat.Sl2
