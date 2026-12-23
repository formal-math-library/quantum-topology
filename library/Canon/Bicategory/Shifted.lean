/-
The 2-category of shifted 1-morphisms of a graded bicategory.
-/
import Canon.Bicategory.Graded
import Canon.Lemmas.Bicategory.FormalSums
import Canon.Lemmas.Bicategory.Graded

/-!
# Grading shifts in a graded bicategory

Let `B` be a graded bicategory.  Its shifted 1-morphisms are the 1-morphisms of `B` with a
formal grading shift, written `f{t}`, and the 2-morphisms from `f{t}` to `g{t'}` that preserve
the degree are the 2-morphisms `f ⟶ g` of `B` of degree `t - t'`.  The shifted 1-morphisms
form a bicategory on the type `Shifted B` of the objects of `B`; their formal finite direct
sums, with the matrices of 2-morphisms that preserve the degree, form a bicategory on the type
`FormalSums (Shifted B)`, whose categories of 1-morphisms are additive.

* `CategoryTheory.Bicategory.Shifted B`: the objects.
* `CategoryTheory.Bicategory.Shifted.Hom`: the shifted 1-morphisms, with `Hom.mk`, `Hom.hom` and
  `Hom.shift`.
* `CategoryTheory.Bicategory.Shifted.homCategory`: the categories of shifted 1-morphisms.
* `CategoryTheory.Bicategory.Shifted.bicategory`: the two bicategory structures, on the single
  shifted 1-morphisms and on their formal finite direct sums, with the additive structures and
  the translations.
* `CategoryTheory.Bicategory.Shifted.translation`: the translation `f{t} ↦ f{t + s}`.
* `CategoryTheory.Bicategory.Shifted.instBicategory`,
  `CategoryTheory.Bicategory.Shifted.instBicategoryFormalSums`: the two structures as instances
  on `Shifted B` and on `FormalSums (Shifted B)`.
* `CategoryTheory.Bicategory.Shifted.shift`: the shifted 1-morphism `f{t}` as a 1-morphism of
  `Shifted B`; `CategoryTheory.Bicategory.Shifted.oneSum`: a shifted 1-morphism as a formal
  direct sum with one summand.

The 2-morphisms of `Shifted B` preserve the degree, so that `f{t}` and `f{t'}` are in general
not isomorphic for `t ≠ t'`.  The group of all 2-morphisms from `f` to `g` of `B` is recovered
as the direct sum, over the integers `s`, of the groups of 2-morphisms from `f{t + s}` to
`g{t'}`.

## Implementation notes

`Shifted.Hom a b` is a type synonym of the product `(a.as ⟶ b.as) × ℤ`, so that it carries its
own category structure.  Its constructor `Hom.mk` and its projections `Hom.hom` and `Hom.shift`
are reducible: `(Hom.mk f t).hom` and `(Hom.mk f t).shift` unfold to `f` and to `t`.  The
instance `Shifted.homCategory` and the bicategory `Shifted.single` are written with the
components `f.1` and `f.2` of the pair, which are `f.hom` and `f.shift`.

The formal direct sums are those of Mathlib's `Mat_`, whose identity matrices are not
computable; so `Shifted.bicategory` and the instances taken from it are noncomputable.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

/-- A copy of the type `B`, whose element `⟨b⟩` stands for the element `b` of `B`. For a graded
bicategory `B` it is the type of objects that carries the bicategories built in
`Shifted.bicategory`, so that their instances do not compete with the bicategory structure of
`B` itself. The copy has no grading data of its own.

See more: standard notion (type synonym)
Convention: an auxiliary type synonym for the objects alone, which the upgrade by formal shifts leaves unchanged; the shifts, the degrees and the translations are on 1-morphisms and 2-morphisms and are `Shifted.bicategory` on this type. -/
structure Shifted (B : Type u) where
  /-- The object of `B` that an object of `Shifted B` stands for. -/
  as : B

namespace Shifted

variable {B : Type u} [Bicategory.{w, v} B]

/-- The type of shifted 1-morphisms from `a` to `b`: the pairs of a 1-morphism of `B` and an
integer, the formal grading shift.  The pair of `f` and `t` is `Hom.mk f t`, written `f{t}` in
the sources. -/
def Hom (a b : Shifted B) : Type v :=
  (a.as ⟶ b.as) × ℤ

namespace Hom

variable {a b : Shifted B}

/-- The shifted 1-morphism `f{t}`. -/
abbrev mk (f : a.as ⟶ b.as) (t : ℤ) : Hom a b :=
  (f, t)

/-- The underlying 1-morphism of `B`: that of `f{t}` is `f`. -/
abbrev hom (f : Hom a b) : a.as ⟶ b.as :=
  f.1

/-- The grading shift: that of `f{t}` is `t`. -/
abbrev shift (f : Hom a b) : ℤ :=
  f.2

/-- Two shifted 1-morphisms with the same underlying 1-morphism and the same shift are
equal. -/
@[ext]
theorem ext {f g : Hom a b} (h : f.hom = g.hom) (h' : f.shift = g.shift) : f = g :=
  Prod.ext h h'

end Hom

variable [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

open Grading

/-- The category of shifted 1-morphisms from `a` to `b` of a graded bicategory.  A morphism
from `f{t}` to `g{t'}` is a 2-morphism `f ⟶ g` of `B` that is homogeneous of degree `t - t'`;
identities and composition are those of `B`. -/
instance homCategory (a b : Shifted B) : Category (Hom a b) where
  Hom f g := deg f.1 g.1 (f.2 - g.2)
  id f := ⟨𝟙 f.1, mem_of_eq (by omega) (id_mem f.1)⟩
  comp η θ := ⟨η.1 ≫ θ.1, mem_of_eq (by omega) (comp_mem η.2 θ.2)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc ..)

/-- The 2-morphisms between two shifted 1-morphisms form an additive group: a homogeneous
part of a group of 2-morphisms of `B`. -/
instance homAddCommGroup {a b : Shifted B} (f g : Hom a b) : AddCommGroup (f ⟶ g) :=
  AddSubgroup.toAddCommGroup _

/-- The categories of shifted 1-morphisms are preadditive. -/
instance homPreadditive (a b : Shifted B) : Preadditive (Hom a b) where
  homGroup f g := homAddCommGroup f g
  add_comp _ _ _ η η' θ := Subtype.ext (Preadditive.add_comp _ _ _ η.1 η'.1 θ.1)
  comp_add _ _ _ η θ θ' := Subtype.ext (Preadditive.comp_add _ _ _ η.1 θ.1 θ'.1)

variable (B)

/-- The bicategory of the single shifted 1-morphisms `f{t}` of a graded bicategory `B`, with
the 2-morphisms that preserve the degree: the 2-morphisms from `f{t}` to `g{t'}` are the
2-morphisms `f ⟶ g` of `B` of degree `t - t'`.  The identity 1-morphism is the identity with
shift zero, composition of 1-morphisms composes the underlying 1-morphisms and adds the shifts,
and whiskering and the associativity and unit constraints are those of `B`. -/
@[reducible]
def single : Bicategory (Shifted B) where
  Hom := Hom
  id a := (𝟙 a.as, 0)
  comp f g := (f.1 ≫ g.1, f.2 + g.2)
  homCategory := homCategory
  whiskerLeft f _ _ η := ⟨f.1 ◁ η.1, mem_of_eq (by ring) (whiskerLeft_mem f.1 η.2)⟩
  whiskerRight η h := ⟨η.1 ▷ h.1, mem_of_eq (by ring) (whiskerRight_mem h.1 η.2)⟩
  associator f g h :=
    { hom := ⟨(α_ f.1 g.1 h.1).hom, mem_of_eq (by ring) (associator_hom_mem ..)⟩
      inv := ⟨(α_ f.1 g.1 h.1).inv, mem_of_eq (by ring) (associator_inv_mem ..)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  leftUnitor f :=
    { hom := ⟨(λ_ f.1).hom, mem_of_eq (by ring) (leftUnitor_hom_mem _)⟩
      inv := ⟨(λ_ f.1).inv, mem_of_eq (by ring) (leftUnitor_inv_mem _)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  rightUnitor f :=
    { hom := ⟨(ρ_ f.1).hom, mem_of_eq (by ring) (rightUnitor_hom_mem _)⟩
      inv := ⟨(ρ_ f.1).inv, mem_of_eq (by ring) (rightUnitor_inv_mem _)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  whiskerLeft_id _ _ := Subtype.ext (whiskerLeft_id ..)
  whiskerLeft_comp _ _ _ _ _ _ := Subtype.ext (whiskerLeft_comp ..)
  id_whiskerLeft _ := Subtype.ext (id_whiskerLeft _)
  comp_whiskerLeft _ _ _ _ _ := Subtype.ext (comp_whiskerLeft ..)
  id_whiskerRight _ _ := Subtype.ext (id_whiskerRight ..)
  comp_whiskerRight _ _ _ := Subtype.ext (comp_whiskerRight ..)
  whiskerRight_id _ := Subtype.ext (whiskerRight_id _)
  whiskerRight_comp _ _ _ := Subtype.ext (whiskerRight_comp ..)
  whisker_assoc _ _ _ _ _ := Subtype.ext (whisker_assoc ..)
  whisker_exchange _ _ := Subtype.ext (whisker_exchange ..)
  pentagon _ _ _ _ := Subtype.ext (pentagon ..)
  triangle _ _ := Subtype.ext (triangle ..)

/-- Horizontal composition of single shifted 1-morphisms is additive in each variable. -/
theorem single_locallyPreadditive : @LocallyPreadditive (Shifted B) (single B) homPreadditive :=
  @LocallyPreadditive.mk (Shifted B) (single B) homPreadditive
    (fun f _ _ η θ => Subtype.ext (LocallyPreadditive.whiskerLeft_add f.1 η.1 θ.1))
    (fun η θ h => Subtype.ext (LocallyPreadditive.add_whiskerRight η.1 θ.1 h.1))

variable {B}

/-- The translation by `s` of the shifted 1-morphisms from `a` to `b`: it takes `f{t}` to
`f{t + s}` and does not change the underlying 2-morphisms of `B`. -/
def translation (a b : Shifted B) (s : ℤ) : Hom a b ⥤ Hom a b where
  obj x := (x.1, x.2 + s)
  map η := ⟨η.1, mem_of_eq (by ring) η.2⟩

/-- Translation of shifted 1-morphisms is additive on 2-morphisms. -/
instance translation_additive (a b : Shifted B) (s : ℤ) : (translation a b s).Additive :=
  ⟨Subtype.ext rfl⟩

variable (B)

/-- The 2-category of shifted 1-morphisms of a graded bicategory `B`, with the 2-morphisms that
preserve the degree, in two forms on the objects of `B`, together with the additive structures of
the 2-morphisms and the translations of the shifts.

The first component is the bicategory of the single shifted 1-morphisms `f{t}`: the 2-morphisms
from `f{t}` to `g{t'}` are the 2-morphisms `f ⟶ g` of `B` of degree `t - t'`, the identity
1-morphism is the identity with shift zero, composition of 1-morphisms composes the underlying
1-morphisms and adds the shifts, and whiskering and the associativity and unit constraints are
those of `B`.  So `f{t}` and `f{t'}` are in general not isomorphic for `t ≠ t'`.

The second component is the bicategory of the formal finite direct sums of shifted 1-morphisms:
the 2-morphisms are the matrices of 2-morphisms of the first, composed by the matrix product,
the composite of two sums is the sum of the composites of the summands, and the identity
1-morphism is the sum with the one summand `𝟙{0}`.  Its categories of 1-morphisms are additive,
and the first is its full sub-2-category on the sums with one summand.

For objects `a`, `b` the last component consists of the addition of the 2-morphisms between
shifted 1-morphisms from `a` to `b`, the entrywise addition of the matrices between their sums,
and, for every integer `s`, the translation `f{t} ↦ f{t + s}` and the translation of sums that
translates every summand. The group of all 2-morphisms `f ⟶ g` of `B` is the sum over `s` of
those from `f{t + s}` to `g{t'}`.

See more: rouquier-2-kac-moody p.7
Convention: C from D in each hom category of a graded bicategory: f{t} is the family with f at index -t, so f{t} → g{t'} has degree t - t'; second component: finite families. T^s adds s to t. Additive for k-linear (k = ℤ); an equivalent form of enlarging by formal shifts, keeping degree zero. -/
@[reducible]
noncomputable def bicategory :
    Bicategory (Shifted B) × Bicategory (FormalSums (Shifted B)) ×
      (∀ a b : Shifted B,
        Preadditive (Hom a b) × Preadditive (Mat_ (Hom a b)) × (ℤ → Hom a b ⥤ Hom a b) ×
          (ℤ → Mat_ (Hom a b) ⥤ Mat_ (Hom a b))) :=
  (single B,
    @FormalSums.bicategory (Shifted B) (single B) homPreadditive (single_locallyPreadditive B),
    fun a b =>
      (homPreadditive a b, inferInstance, translation a b, fun s => (translation a b s).mapMat_))

/-- The bicategory of the single shifted 1-morphisms of a graded bicategory `B`: the first
component of `Shifted.bicategory`. -/
noncomputable instance instBicategory : Bicategory (Shifted B) :=
  (bicategory B).1

/-- The 2-morphisms between two shifted 1-morphisms form an additive group. -/
instance instAddCommGroupHom₂ {a b : Shifted B} (f g : a ⟶ b) : AddCommGroup (f ⟶ g) :=
  homAddCommGroup f g

/-- The categories of shifted 1-morphisms are preadditive. -/
instance instPreadditiveHom (a b : Shifted B) : Preadditive (a ⟶ b) :=
  homPreadditive a b

/-- Horizontal composition in `Shifted B` is additive in each variable. -/
instance instLocallyPreadditive : LocallyPreadditive (Shifted B) :=
  single_locallyPreadditive B

/-- The bicategory of the formal finite direct sums of shifted 1-morphisms of a graded
bicategory `B`: the second component of `Shifted.bicategory`. -/
noncomputable instance instBicategoryFormalSums : Bicategory (FormalSums (Shifted B)) :=
  (bicategory B).2.1

variable {B}

/-- The formal direct sum with the one summand `f`, as a 1-morphism of the second component of
`Shifted.bicategory`. -/
abbrev oneSum {a b : FormalSums (Shifted B)} (f : a.as ⟶ b.as) : a ⟶ b :=
  ⟨PUnit, fun _ => f⟩

/-- The shifted 1-morphism `f{t}`: the 1-morphism `f` of a graded bicategory `B` with the
grading shift `t`, as a 1-morphism of the bicategory `Shifted B`.  The 2-morphisms from `f{t}`
to `g{t'}` are the 2-morphisms `f ⟶ g` of `B` that are homogeneous of degree `t - t'`; the
identity 1-morphisms are the `𝟙{0}`, and `f{s} ≫ g{t} = (f ≫ g){s + t}`.

See more: bar-natan-tangles-cobordisms p.26
See more: rouquier-2-kac-moody p.7
Convention: the formal symbol f{t} of the upgrade, for a 1-morphism f of any graded bicategory, taken in its degree-zero part: a 2-morphism f{t} → g{t'} there has degree t - t'. The upgrade with all 2-morphisms, regraded, is `Translated B`, of which this is the degree-zero part. -/
abbrev shift {a b : B} (f : a ⟶ b) (t : ℤ) : ({ as := a } : Shifted B) ⟶ { as := b } :=
  Hom.mk f t

end Shifted

end CategoryTheory.Bicategory
