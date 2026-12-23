/-
The sl_n foam 2-category of Queffelec and Rose.
-/
import Canon.Bicategory.ShiftedIdempotentCompletion
import Canon.FoamCategories.LinearTwoCategory
import Canon.FoamCategories.ZeroWords
import Canon.Lemmas.Bicategory.ShiftedFormalSums
import Canon.Lemmas.FoamCategories.Foam.Homogeneous
import Canon.Lemmas.FoamCategories.ShiftedFormalSumsLinear
import Mathlib.CategoryTheory.ConcreteCategory.Bundled

/-!
# The `sl_n` foam 2-category

In `FoamCat.NFoam` the objects are the finite sequences of labels in `{0, …, n}` and a zero
object, the 1-morphisms the formal sums of shifted left-directed webs and the 2-morphisms matrices
of combinations of foams of degree zero modulo isotopy and the local relations.

* `FoamCat.FoamObject n`: the objects; `FoamCat.eraseObject` deletes the labels `0`.
* `FoamCat.FoamTwoCategory k n bullet`: webs and all combinations of foams modulo isotopy and the
  local relations, for `bullet = true` also modulo the extra relation of link homology.
* `FoamCat.FoamTwoCategory.web`, `FoamCat.FoamTwoCategory.foam`: the 1-morphism of a word of
  vertices and the 2-morphism of a combination of foams.
* `FoamCat.NFoamDiagrams k n`: the case `bullet = false`, graded by degree.
* `FoamCat.NFoam k n`: the graded additive `k`-linear 2-category made of it, bundled with its
  structure (`FoamCat.LinearTwoCategoryStr`); `FoamCat.underObj` and `FoamCat.sumsOf` pass
  between its objects and those of `NFoamDiagrams`.
* `FoamCat.NFoamBulletDiagrams k n`, `FoamCat.NFoamBullet k n`: the same with the extra relation
  that a `1`-facet with `n` dots is zero.
* `FoamCat.NFoamDiagrams.grading`, `FoamCat.NFoamBulletDiagrams.grading`: the degree of foams.

A web does not see the points labelled `0`: the webs from a sequence to another are the words of
vertices from the one with the zeros erased to the other. A word that leaves the labels is zero and
counts as a 1-morphism between any two objects.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

noncomputable section

namespace FoamCat

/-- The objects of the `sl_n` foam 2-category: `some a` is the sequence `a` of labels in
`{0, …, n}` and `none` is the zero object.

Convention: the sequences of all lengths and sums make one 2-category, the length and the sum being preserved up to erased zeros. -/
abbrev FoamObject (n : ℕ) : Type := Option (List (Fin (n + 1)))

/-- An object with the labels `0` erased. -/
def eraseObject {n : ℕ} (o : FoamObject n) : Option (List ℕ) :=
  o.map fun l => eraseZeros (l.map Fin.val)

variable (k : Type u) [CommRing k] (n : ℕ)

/-- A relation datum for foams between left-directed webs. -/
abbrev FoamRelations : Type u :=
  Option (List ℕ) → List WebStep → List WebStep → Set (FoamCell k)

/-- The relations by which `FoamCat.FoamTwoCategory k n bullet` takes the foams: isotopy and the
local relations, for `bullet = true` also that a `1`-facet with `n` dots is zero. -/
abbrev variantRel : Bool → FoamRelations k
  | false => foamRel k n
  | true => bulletFoamRel k n

/-- Labels outside `{1, …, n}` absorb every vertex, and their foams are zero. -/
theorem isZeroRegion_none (bullet : Bool) :
    IsZeroRegion (webAct n) (variantRel k n bullet) none :=
  ⟨fun _ => rfl, by cases bullet <;> simp [bulletFoamRel, foamRel]⟩

/-- The webs between the objects and their foams: a word of vertices is a web from `a` to `b` if it
takes the sequence of `a` to that of `b`, and one that leaves the labels `{1, …, n}` is a zero
1-morphism between any two objects. -/
abbrev Webs (bullet : Bool) : Type :=
  ZeroWords FoamGen.reg FoamGen.dom FoamGen.cod (isZeroRegion_none k n bullet)
    (eraseObject (n := n))

/-- From every sequence a merge in no place leads out of the labels. -/
theorem exists_wordAct_eq_none (o : Option (List ℕ)) : ∃ w, wordAct (webAct n) w o = none := by
  cases o with
  | none => exact ⟨[], rfl⟩
  | some l =>
    have h : ∀ l : List ℕ, WebStep.mergeLabels n l.length l = none := fun l => by
      induction l with
      | nil => rfl
      | cons x r ih => simp [WebStep.mergeLabels, ih]
    exact ⟨[.merge l.length], by simp [webAct, WebStep.apply, h]⟩

/-- The pre-additive 2-category of `sl_n` foams, from which `FoamCat.NFoam` is made by adding shifts
and sums, in degree zero: the objects are the sequences of labels in `{0, …, n}` and the zero
object `none`, the 1-morphisms the left-directed webs, with no edge at a point labelled `0`, and
the 2-morphisms the `k`-linear combinations of foams modulo isotopy and the local relations
(`foamRel`), for `bullet = true` also the relation that a `1`-facet with `n` dots is zero. Isotopy
is that of foams in space (`FoamCat.SpaceFoam.foam_eq_iff`), and every 2-morphism is a combination
of foams in space (`FoamCat.SpaceFoam.span_foam_eq_top`). Isotopic webs in the plane are isomorphic
1-morphisms (`FoamCat.SpaceFoam.nonempty_iso_of_isotopic`), and every 1-morphism that does not leave
the labels is a web in the plane (`FoamCat.SpaceFoam.exists_isWebAt`). A word that leaves the labels
`{1, …, n}` is zero; it is a 1-morphism between any two objects, so that there is, up to a unique
isomorphism, one 1-morphism between `none` and any object, in either direction.

Convention: `false`: p.59's 2-category; `true`: with p.177's relation; `NFoam`, `NFoamBullet`: degree zero, sums. Webs are words of vertices; isotopic ones are isomorphic, not equal; words that leave the labels are zero 1-morphisms. All lengths, sums; any ring, `n`. 

The value is the type of the objects bundled with its structure: the instances `bicategory`,
`strict`, `homPreadditive` and `homLinear`, the linearity of horizontal composition and the zero
object.

See more: queffelec-rose-athfraksl-n-foam p.59
See more: queffelec-rose-athfraksl-n-foam p.62
See more: queffelec-rose-athfraksl-n-foam p.177 -/
def FoamTwoCategory (bullet : Bool) :
    Bundled fun C : Type => (_ : Bicategory.{u, 0} C) ×' (_ : Bicategory.Strict C) ×'
      (_ : ∀ a b : C, Preadditive (a ⟶ b)) ×' (_ : ∀ a b : C, Linear k (a ⟶ b)) ×'
      ((∀ {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η θ : g ⟶ g'),
          f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ) ∧
        (∀ {a b c : C} {f f' : a ⟶ b} (r : k) (η θ : f ⟶ f') (g : b ⟶ c),
          (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g) ∧
        ∃ z : C, ∀ a : C, Nonempty ((a ⟶ z) ≌ Discrete PUnit.{1}) ∧
          Nonempty ((z ⟶ a) ≌ Discrete PUnit.{1})) :=
  ⟨Webs k n bullet, ZeroWords.bicategory, inferInstance, ZeroWords.homPreadditive,
    ZeroWords.homLinear, ZeroWords.whiskerLeft_smul_add, ZeroWords.smul_add_whiskerRight,
    (none : FoamObject n), fun a =>
      let ⟨w, hw⟩ := exists_wordAct_eq_none n (eraseObject a)
      ZeroWords.nonempty_equiv rfl a w hw⟩

namespace FoamTwoCategory

variable {k n} {v : Bool}

instance bicategory : Bicategory (FoamTwoCategory k n v) :=
  (FoamTwoCategory k n v).str.1

instance strict : Bicategory.Strict (FoamTwoCategory k n v) :=
  (FoamTwoCategory k n v).str.2.1

/-- The additive structure: the foams between two webs form an abelian group and vertical
composition is biadditive. -/
instance homPreadditive (a b : FoamTwoCategory k n v) : Preadditive (a ⟶ b) :=
  (FoamTwoCategory k n v).str.2.2.1 a b

/-- The `k`-linear structure: the foams between two webs form a `k`-module and vertical
composition is `k`-bilinear. -/
instance homLinear (a b : FoamTwoCategory k n v) : Linear k (a ⟶ b) :=
  (FoamTwoCategory k n v).str.2.2.2.1 a b

/-- Horizontal composition is `k`-linear in its second variable. -/
theorem whiskerLeft_smul_add {a b c : FoamTwoCategory k n v} (f : a ⟶ b) {g g' : b ⟶ c}
    (r : k) (η θ : g ⟶ g') : f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ :=
  (FoamTwoCategory k n v).str.2.2.2.2.1 f r η θ

/-- Horizontal composition is `k`-linear in its first variable. -/
theorem smul_add_whiskerRight {a b c : FoamTwoCategory k n v} {f f' : a ⟶ b} (r : k)
    (η θ : f ⟶ f') (g : b ⟶ c) : (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g :=
  (FoamTwoCategory k n v).str.2.2.2.2.2.1 r η θ g

/-- A sequence of labels, or `none` for the zero object, as an object. -/
@[reducible]
def obj (o : FoamObject n) : FoamTwoCategory k n v := o

/-- The sequence of labels of an object, `none` for the zero object. -/
@[reducible]
def label (a : FoamTwoCategory k n v) : FoamObject n := a

/-- The word of vertices of a web. -/
def word {a b : FoamTwoCategory k n v} (f : a ⟶ b) : List WebStep := ZeroWords.Hom.word f

/-- The word of a web takes the erased source to the erased target, unless it leaves the labels. -/
theorem wordAct_word {a b : FoamTwoCategory k n v} (f : a ⟶ b) :
    wordAct (webAct n) (word f) (eraseObject (label a)) = eraseObject (label b) ∨
      wordAct (webAct n) (word f) (eraseObject (label a)) = none :=
  ZeroWords.Hom.leads f

/-- The web given by a word of vertices that takes the sequence of `a`, with its zeros erased,
to that of `b`. It is the only web with this word (`FoamCat.FoamTwoCategory.word_web`,
`FoamCat.FoamTwoCategory.word_injective`). Every 1-morphism that does not leave the labels is a
left-directed web in the plane (`FoamCat.SpaceFoam.IsWebIsotopy.exists_isWebAt`), and isotopic webs
are isomorphic (`FoamCat.SpaceFoam.nonempty_iso_of_isotopic`).

See more: queffelec-rose-athfraksl-n-foam p.59
Convention: the last vertex of the word is met first. -/
def web {a b : FoamTwoCategory k n v} (w : List WebStep)
    (h : wordAct (webAct n) w (eraseObject (label a)) = eraseObject (label b)) : a ⟶ b :=
  ZeroWords.Hom.mk w (.inl h)

open scoped Classical in
/-- The 2-morphism between two webs given by a combination of foams: its class modulo the
relations when it is a combination of foams from the first web to the second, and zero
otherwise. Two combinations give the same 2-morphism exactly when they differ by isotopies of foams
in space and local relations (`FoamCat.SpaceFoam.foam_eq_iff`). Every 2-morphism is the foam of a
combination (`FoamCat.FoamTwoCategory.exists_foam`), and gluing along a web is composition
(`FoamCat.FoamTwoCategory.foam_comp`).

See more: queffelec-rose-athfraksl-n-foam p.59
See more: queffelec-rose-athfraksl-n-foam p.62
Convention: the value is `0` outside the combinations of foams between the two webs. -/
def foam {a b : FoamTwoCategory k n v} (f g : a ⟶ b) (ρ : FoamCell k) : f ⟶ g :=
  if h : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (eraseObject (label a))
      (word f) (word g)
  then Hom₂.mk (variantRel k n v) ρ h
  else 0

end FoamTwoCategory

/-- The pre-additive `sl_n` foam 2-category: webs and combinations of foams modulo isotopy and
the local relations of Queffelec and Rose. Isotopy is that of foams in space:
`FoamCat.NFoamDiagrams.exists_linearMap_space`. The 2-category is graded by the degree of foams
(`FoamCat.NFoamDiagrams.grading`).

See more: queffelec-rose-athfraksl-n-foam p.59
See more: queffelec-rose-athfraksl-n-foam p.66
Convention: `FoamTwoCategory` at `false`: words that leave the labels are zero 1-morphisms between any two objects, `none` the zero object; `n` dots on a `1`-facet are not zero, p.177 adds that for `NFoamBulletDiagrams`. Exchanges of heights of distant vertices are invertible. -/
abbrev NFoamDiagrams : Type := FoamTwoCategory k n false

/-- The pre-additive 2-category of foams in which also a `1`-facet with `n` dots is zero. Isotopy is
that of foams in space: `FoamCat.NFoamBulletDiagrams.exists_linearMap_space`. A foam of
`NFoamDiagrams` is zero here exactly when it is a sum of foams with `n` dots on a facet labelled
`1`: `FoamCat.bulletFoam_eq_zero_iff`.

See more: queffelec-rose-athfraksl-n-foam p.177
Convention: as for `NFoamDiagrams`. -/
abbrev NFoamBulletDiagrams : Type := FoamTwoCategory k n true

/-- The relations of both variants are homogeneous. -/
theorem variantRel_homogeneous (v : Bool) (o : Option (List ℕ)) (x y : List WebStep)
    (ρ : FoamCell k) (h : ρ ∈ variantRel k n v o x y) :
    ∃ d, ρ ∈ PreCell.homogeneousPart k FoamGen.degree d := by
  cases v
  · exact (FoamHomogeneous.foamRel_homogeneous o x y ρ h).imp fun _ hd => hd.mem
  · exact (FoamHomogeneous.bulletFoamRel_homogeneous o x y ρ h).imp fun _ hd => hd.mem

/-- The grading by the degree of foams. -/
abbrev FoamTwoCategory.gradingOf (v : Bool) : Grading (FoamTwoCategory k n v) :=
  ZeroWords.grading FoamGen.degree fun o x y ρ h _ => variantRel_homogeneous k n v o x y ρ h

/-- The grading of `NFoamDiagrams` by the degree of foams, which is that of Queffelec and Rose
(`FoamCat.NFoamDiagrams.mem_deg_iff_weightedEuler`): a foam `F` from a web `W` to a web `W'` has the
degree `-χ(F) + (χ(W) + χ(W')) / 2` plus the degrees of its decorations. Here `χ` is the alternating
sum over the cells of their weights, which are `k(n-k)` in a facet or an edge `k`, `(k+l)(n-k-l)+kl`
on a seam or at a vertex where `k` and `l` meet, and `(k+l+m)(n-k-l-m)+kl+km+lm` where seams cross.
The cells of a foam are those of the webs between its generators and, for each generator, its
facets, its seams, the point where they cross and the products of the rest of the web with an
interval.

See more: queffelec-rose-athfraksl-n-foam p.98 -/
instance NFoamDiagrams.grading : Grading (NFoamDiagrams k n) :=
  FoamTwoCategory.gradingOf k n false

/-- The grading of `NFoamBulletDiagrams` by the degree of foams, which is that of Queffelec and Rose
(`FoamCat.NFoamBulletDiagrams.mem_bulletDeg_iff_weightedEuler`): a foam `F` from a web `W` to a web
`W'` has the degree `-χ(F) + (χ(W) + χ(W')) / 2` plus the degrees of its decorations. Here `χ` is
the alternating sum over the cells of their weights, which are `k(n-k)` in a facet or an edge `k`,
`(k+l)(n-k-l)+kl` on a seam or at a vertex where `k` and `l` meet, and
`(k+l+m)(n-k-l-m)+kl+km+lm` where seams cross. The cells of a foam are those of the webs between its
generators and, for each generator, its facets, its seams, the point where they cross and the
products of the rest of the web with an interval.

See more: queffelec-rose-athfraksl-n-foam p.98
See more: queffelec-rose-athfraksl-n-foam p.177 -/
instance NFoamBulletDiagrams.grading : Grading (NFoamBulletDiagrams k n) :=
  FoamTwoCategory.gradingOf k n true

variable {k n}

/-- The object of the foam 2-category under an object of formal sums of shifted webs. -/
abbrev underObj {v : Bool}
    (a : FormalSums (Shifted (FoamTwoCategory k n v))) : FoamTwoCategory k n v := a.as.as

/-- An object of the foam 2-category as an object of formal sums of shifted webs. -/
abbrev sumsOf {v : Bool} (a : FoamTwoCategory k n v) :
    FormalSums (Shifted (FoamTwoCategory k n v)) := FormalSums.of ⟨a⟩

/-- A scalar multiple of a homogeneous foam is homogeneous of the same degree. -/
theorem smul_mem_foamDegree {a b : NFoamDiagrams k n} {f g : a ⟶ b} {s : ℤ} (r : k)
    {x : f ⟶ g} (hx : x ∈ Grading.deg f g s) : r • x ∈ Grading.deg f g s :=
  Submodule.smul_mem (Hom₂.degree (k := k) _ _ _ _ _ _) r hx

/-- A scalar multiple of a homogeneous foam of `NFoamBulletDiagrams` is homogeneous of the same
degree. -/
theorem smul_mem_bulletDegree {a b : NFoamBulletDiagrams k n} {f g : a ⟶ b} {s : ℤ} (r : k)
    {x : f ⟶ g} (hx : x ∈ Grading.deg f g s) : r • x ∈ Grading.deg f g s :=
  Submodule.smul_mem (Hom₂.degree (k := k) _ _ _ _ _ _) r hx

/-- Whiskering of foams on the left commutes with scalars. -/
theorem FoamTwoCategory.whiskerLeft_smul {v : Bool}
    {a b c : FoamTwoCategory k n v} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η : g ⟶ g') :
    f ◁ (r • η) = r • f ◁ η := by
  have h := FoamTwoCategory.whiskerLeft_smul_add f r η 0
  have h0 := FoamTwoCategory.whiskerLeft_smul_add f (1 : k) (0 : g ⟶ g') 0
  simp only [one_smul, add_zero, left_eq_add] at h0
  rwa [add_zero, h0, add_zero] at h

/-- Whiskering of foams on the right commutes with scalars. -/
theorem FoamTwoCategory.smul_whiskerRight {v : Bool}
    {a b c : FoamTwoCategory k n v} {f f' : a ⟶ b} (r : k) (η : f ⟶ f') (g : b ⟶ c) :
    (r • η) ▷ g = r • η ▷ g := by
  have h := FoamTwoCategory.smul_add_whiskerRight r η 0 g
  have h0 := FoamTwoCategory.smul_add_whiskerRight (1 : k) (0 : f ⟶ f') 0 g
  simp only [one_smul, add_zero, left_eq_add] at h0
  rwa [add_zero, h0, add_zero] at h

variable (k n)

/-- The `sl_n` foam 2-category: the objects of `NFoamDiagrams`, formal finite sums of shifted
webs, and matrices of combinations of foams, the entry from `W{t}` to `W'{t'}` of degree
`t - t'`. The foams are those in space modulo isotopy and local relations:
`FoamCat.NFoam.exists_linearMap_space`. Every category of 1-morphisms has finite direct sums.

The value is the type of the objects bundled with the bicategory, its `k`-linear structure and
the linearity of horizontal composition.

See more: queffelec-rose-athfraksl-n-foam p.98
Convention: degree `t - t'` from `W{t}` to `W'{t'}`, as in `FoamCat.CategorifiedGl`; `W{t}` is the source's `q^{-t} W`; sequences of all lengths and sums make one 2-category. -/
abbrev NFoam : Bundled.{0} (LinearTwoCategoryStr k) :=
  ⟨FormalSums (Shifted (NFoamDiagrams k n)),
    Shifted.instBicategoryFormalSums (NFoamDiagrams k n),
    Shifted.instPreadditiveFormalSumsHom (NFoamDiagrams k n),
    Shifted.formalSumsHomLinear k (NFoamDiagrams k n) smul_mem_foamDegree,
    Shifted.formalSums_bicategoryLinear smul_mem_foamDegree FoamTwoCategory.whiskerLeft_smul
      FoamTwoCategory.smul_whiskerRight⟩

/-- The 2-category `nFoam•` of link homology: `NFoam` with a `1`-facet with `n` dots zero, bundled
with the same structure. The foams are those in space modulo isotopy and local relations:
`FoamCat.NFoamBullet.exists_linearMap_space`. It is the quotient of `NFoam` by the foams that
contain such a facet: `FoamCat.bulletFoam_surjective`, `FoamCat.bulletFoam_eq_zero_iff`.

See more: queffelec-rose-athfraksl-n-foam p.177
Convention: as for `NFoam`. -/
abbrev NFoamBullet : Bundled.{0} (LinearTwoCategoryStr k) :=
  ⟨FormalSums (Shifted (NFoamBulletDiagrams k n)),
    Shifted.instBicategoryFormalSums (NFoamBulletDiagrams k n),
    Shifted.instPreadditiveFormalSumsHom (NFoamBulletDiagrams k n),
    Shifted.formalSumsHomLinear k (NFoamBulletDiagrams k n) smul_mem_bulletDegree,
    Shifted.formalSums_bicategoryLinear smul_mem_bulletDegree FoamTwoCategory.whiskerLeft_smul
      FoamTwoCategory.smul_whiskerRight⟩

end FoamCat
