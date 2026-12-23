import Canon.Bicategory.Presented.Graded
import Canon.Bicategory.Shifted
import Canon.Lemmas.CategoryTheory.MatShift
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The dotted Temperley–Lieb category

The dotted Temperley–Lieb category of Hogancamp, Rose and Wedrich is the graded linear pivotal
category on one symmetrically self-dual object `c` with an endomorphism of degree `2`, the dot,
modulo three local relations. It is presented here as the category of endomorphisms of the only
object of a presented 2-category: a word in one letter is a tensor power `cⁿ`, the generating
2-morphisms are the dot, the cup and the cap, and planar isotopy enters as the interchange law,
the two zigzags and the two slides of a dot along a cup and a cap.

By a theorem of Russell, over a field of characteristic zero it is, after adding finite sums, the
Bar-Natan category of the annulus;
the object `cⁿ` stands for `n` essential circles and the dot for a dotted annulus.

## Main definitions

* `FoamCat.DottedTL`: the category, with the grading `FoamCat.DottedTL.grading`.
* `FoamCat.ShiftedDottedTL`: its objects with grading shifts and the morphisms of degree zero.
* `FoamCat.AnnularBarNatan`: the annular Bar-Natan category in this presentation.
* `FoamCat.DottedTL.gen`, with `DottedTL.dot`: one generator among parallel strands.
-/

noncomputable section

namespace FoamCat

open CategoryTheory PresentedBicategory

/-- The generating morphisms of the dotted Temperley–Lieb category: the dot and the two folds of
a strand, the cup and the cap. -/
abbrev DottedTLGen : Type := Unit ⊕ Bool

namespace DottedTLGen

/-- The dot `c ⟶ c`. -/
@[match_pattern] abbrev dot : DottedTLGen := .inl ()

/-- The cup `𝟙 ⟶ c ⊗ c`. -/
@[match_pattern] abbrev cup : DottedTLGen := .inr false

/-- The cap `c ⊗ c ⟶ 𝟙`. -/
@[match_pattern] abbrev cap : DottedTLGen := .inr true

/-- The number of strands below a generator. -/
def dom : DottedTLGen → ℕ
  | dot => 1
  | cup => 0
  | cap => 2

/-- The number of strands above a generator. -/
def cod : DottedTLGen → ℕ
  | dot => 1
  | cup => 2
  | cap => 0

/-- The degree of a generator: a dot has degree `2`, a cup or a cap degree `0`. -/
def degree : DottedTLGen → ℤ
  | dot => 2
  | cup => 0
  | cap => 0

end DottedTLGen

namespace DottedTL

/-- The word of `n` parallel strands. -/
def word (n : ℕ) : List Unit := List.replicate n ()

/-- The strands below a generator. -/
abbrev source (g : DottedTLGen) : List Unit := word g.dom

/-- The strands above a generator. -/
abbrev target (g : DottedTLGen) : List Unit := word g.cod

/-- A generator with `a` strands on its left and `b` strands on its right. -/
def layer (a : ℕ) (g : DottedTLGen) (b : ℕ) : Layer Unit DottedTLGen := (word a, g, word b)

variable (k : Type) [CommRing k]

/-- The product of a list of layers, the first one lowest. -/
def diagram (d : List (Layer Unit DottedTLGen)) : PreCell k Unit DottedTLGen :=
  (d.map (FreeAlgebra.ι k)).prod

open DottedTLGen in
/-- The local relations of the dotted Temperley–Lieb category: the two zigzags, the slides of
a dot along a cap and along a cup, circle `= 2`, two dots on a strand `= 0`, and the relation
between dots on two parallel strands. For an object `V` of a linear monoidal category that is its
own dual, with an endomorphism `x`, all of them hold exactly if the three relations of the source
hold, from which the slides follow: `FoamCat.DottedTL.forall_relation_iff`. With them the object `c`
is its own dual and has a dot (`FoamCat.DottedTL.exists_exactPairing`), and the category is the
universal one with such an object (`FoamCat.DottedTL.exists_functor_of_selfDual`,
`FoamCat.DottedTL.existsUnique_natTrans_of_selfDual`).

See more: hrw-kirby-color-khovanov p.16
Convention: the first four are what planar isotopy in a pivotal category with a symmetrically self-dual object asks of cups, caps and the dot. -/
inductive Relation : List Unit → List Unit → PreCell k Unit DottedTLGen → Prop
  /-- The first zigzag. -/
  | zigzag : Relation (word 1) (word 1) (diagram k [layer 0 cup 1, layer 1 cap 0] - 1)
  /-- The second zigzag. -/
  | zigzag' : Relation (word 1) (word 1) (diagram k [layer 1 cup 0, layer 0 cap 1] - 1)
  /-- A dot slides along a cap. -/
  | dotCap : Relation (word 2) (word 0)
      (diagram k [layer 0 dot 1, layer 0 cap 0] - diagram k [layer 1 dot 0, layer 0 cap 0])
  /-- A dot slides along a cup. -/
  | dotCup : Relation (word 0) (word 2)
      (diagram k [layer 0 cup 0, layer 0 dot 1] - diagram k [layer 0 cup 0, layer 1 dot 0])
  /-- A circle equals `2`. -/
  | circle : Relation (word 0) (word 0) (diagram k [layer 0 cup 0, layer 0 cap 0] - (2 : k) • 1)
  /-- Two dots on a strand vanish. -/
  | dotSq : Relation (word 1) (word 1) (diagram k [layer 0 dot 0, layer 0 dot 0])
  /-- The sum of the dots on two parallel strands. -/
  | neck : Relation (word 2) (word 2)
      (diagram k [layer 0 dot 1] + diagram k [layer 1 dot 0] -
        diagram k [layer 0 dot 1, layer 0 cap 0, layer 0 cup 0] -
        diagram k [layer 0 cap 0, layer 0 cup 0, layer 0 dot 1])

/-- The relations as the family of sets expected by `PresentedBicategory`. -/
def relations (_ : Unit) (x y : List Unit) : Set (PreCell k Unit DottedTLGen) :=
  {ρ | Relation k x y ρ}

/-- The 2-category with one object whose 1-morphisms are the tensor powers of `c`. -/
abbrev Bicat : Type :=
  PresentedBicategory k (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) source target
    (relations k)

/-- The only object of `DottedTL.Bicat`. -/
abbrev pt : Bicat k := mk ()

/-- Every local relation is homogeneous. -/
theorem relation_homogeneous {x y : List Unit} {ρ : PreCell k Unit DottedTLGen}
    (h : Relation k x y ρ) :
    ∃ n, ρ ∈ PreCell.homogeneousPart k DottedTLGen.degree n := by
  have mem (d : List (Layer Unit DottedTLGen)) {n : ℤ}
      (hn : layersDeg DottedTLGen.degree d = n) :
      diagram k d ∈ PreCell.homogeneousPart k DottedTLGen.degree n :=
    hn ▸ prod_mem_homogeneousPart d
  cases h
  · exact ⟨0, sub_mem (mem _ rfl) one_mem_homogeneousPart⟩
  · exact ⟨0, sub_mem (mem _ rfl) one_mem_homogeneousPart⟩
  · exact ⟨2, sub_mem (mem _ rfl) (mem _ rfl)⟩
  · exact ⟨2, sub_mem (mem _ rfl) (mem _ rfl)⟩
  · exact ⟨0, sub_mem (mem _ rfl) (Submodule.smul_mem _ _ one_mem_homogeneousPart)⟩
  · exact ⟨4, mem _ rfl⟩
  · exact ⟨2, sub_mem (sub_mem (add_mem (mem _ rfl) (mem _ rfl)) (mem _ rfl)) (mem _ rfl)⟩

/-- The grading of the dotted Temperley–Lieb category: a diagram has degree twice its number
of dots. -/
instance grading : Bicategory.Grading (Bicat k) :=
  PresentedBicategory.grading DottedTLGen.degree
    fun _ _ _ _ hρ _ => relation_homogeneous k hρ

end DottedTL

/-- The dotted Temperley–Lieb category over `k`: the linear monoidal category generated by an
object `c` that is its own dual through a cup and a cap, and a dot `c ⟶ c`, subject to planar
isotopy and the relations circle `= 2`, dot² `= 0` and
`x ⊗ 1 + 1 ⊗ x = (cup ∘ cap) (x ⊗ 1) + (x ⊗ 1) (cup ∘ cap)`. That `c` has this structure is the
theorem `FoamCat.DottedTL.exists_exactPairing`, and the universal property is
`FoamCat.DottedTL.exists_functor_of_selfDual` with
`FoamCat.DottedTL.existsUnique_natTrans_of_selfDual`. The objects are the tensor powers
`DottedTL.obj k n` of `c`; the category comes with its grading by twice the number of dots.

See more: hrw-kirby-color-khovanov p.16
Convention: any commutative ring for the source's field of characteristic zero, elsewhere a default: where 2 is not invertible a dotted circle need not vanish; pivotality is the cup and cap of `c` with their relations; tensor is one-object 2-category composition, its word written second factor first. -/
abbrev DottedTL (k : Type) [CommRing k] : Bundled fun C : Type =>
    (_ : Category.{0} C) ×' (_ : MonoidalCategory C) ×' (_ : Preadditive C) ×' (_ : Linear k C) ×'
      Bicategory.Grading (DottedTL.Bicat k) :=
  ⟨EndMonoidal (DottedTL.pt k), inferInstance, inferInstance,
    inferInstanceAs (Preadditive (DottedTL.pt k ⟶ DottedTL.pt k)),
    inferInstanceAs (Linear k (DottedTL.pt k ⟶ DottedTL.pt k)), DottedTL.grading k⟩

namespace DottedTL

variable (k : Type) [CommRing k]

/-- The tensor power `cⁿ`. -/
def obj (n : ℕ) : DottedTL k := homMk (word n) rfl

variable {k}

/-- A sequence of layers from `n` to `m` strands as a morphism `cⁿ ⟶ cᵐ`. -/
def hom {n m : ℕ} (d : List (Layer Unit DottedTLGen))
    (h : IsDiag (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) source target ()
      (word n) (word m) d) :
    obj k n ⟶ obj k m :=
  cell (obj k n) (obj k m) (diagram k d) (prod_mem_cells h)

/-- Two words in one letter are equal when they have the same length. -/
theorem eq_of_length_eq {u v : List Unit} (h : u.length = v.length) : u = v :=
  List.ext_getElem h fun _ _ _ => rfl

/-- A single layer is a diagram between the numbers of strands below and above it. -/
theorem isDiag_layer {n m a b : ℕ} {g : DottedTLGen} (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) :
    IsDiag (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) source target ()
      (word n) (word m) [layer a g b] :=
  ⟨rfl, rfl, eq_of_length_eq (by simp [layer, source, word, ← hn, Nat.add_assoc]),
    eq_of_length_eq (by simp [layer, target, word, ← hm, Nat.add_assoc])⟩

/-- A generator with `a` strands on its left and `b` strands on its right. -/
def gen {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) : obj k n ⟶ obj k m :=
  hom [layer a g b] (isDiag_layer hn hm)

/-- The dot on strand `i` of `n`. -/
def dot {n : ℕ} (i : Fin n) : obj k n ⟶ obj k n :=
  gen .dot i (n - 1 - i) (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)

/-- The turnback on the strands `i` and `i + 1` of `n + 1`: a cap followed by a cup. -/
def turnback {n : ℕ} (i : Fin n) : End (obj k (n + 1)) :=
  gen (m := n - 1) .cap i (n - 1 - i) (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod]; omega) ≫
    gen .cup i (n - 1 - i) (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)

variable (k)

/-- A generator among parallel strands is homogeneous of its degree. -/
theorem gen_mem_deg {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) :
    gen (k := k) g a b hn hm ∈ Bicategory.Grading.deg (obj k n) (obj k m) g.degree :=
  mk_mem_grading_deg _ _ _ <| by
    simp only [diagram, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact ι_mem_homogeneousPart (layer a g b)

end DottedTL

namespace ShiftedDottedTL

variable (k : Type) [CommRing k]

/-- The objects `q^t cⁿ` of the shifted dotted Temperley–Lieb category. -/
abbrev Obj : Type :=
  Bicategory.Shifted.Hom (⟨DottedTL.pt k⟩ : Bicategory.Shifted (DottedTL.Bicat k))
    ⟨DottedTL.pt k⟩

variable {k}

/-- The morphisms `q^t cⁿ ⟶ q^s cᵐ`: those of degree `t - s`, composed as in `DottedTL`. The
morphisms `cⁿ ⟶ cᵐ` of `DottedTL` are the direct sum of these over all `t`:
`FoamCat.ShiftedDottedTL.exists_directSum_linearEquiv`. Over a field of characteristic zero the
formal finite sums of the objects `q^t cⁿ` form the category of the formal finite sums of shifted
curves in the annulus, with the dotted surfaces between them modulo the relations of Bar-Natan:
`FurtherNotions.AnnularCobordism.exists_equivalence`. A functor to it is the same as a functor to
`DottedTL` together with shifts of the objects such that morphisms have the difference of the shifts
as their degree (`FoamCat.ShiftedDottedTL.existsUnique_functor`).

See more: hrw-kirby-color-khovanov p.10
See more: hrw-kirby-color-khovanov p.16
See more: hrw-kirby-color-khovanov p.8
Convention: the degree-zero morphisms of p.10's completion of `dTL` by shifts and sums, on the shifted objects `q^t cⁿ` without the sums. -/
instance category : Category (Obj k) := Bicategory.Shifted.homCategory _ _

/-- Morphisms of one degree are added as in `DottedTL`. It is the only addition that agrees with
that of `DottedTL`: `FoamCat.ShiftedDottedTL.eq_preadditive_iff`. With this addition the morphisms
between all shifts of two powers add up to those of `DottedTL`:
`FoamCat.ShiftedDottedTL.exists_directSum_linearEquiv`.

See more: hrw-kirby-color-khovanov p.8
See more: hrw-kirby-color-khovanov p.10
See more: hrw-kirby-color-khovanov p.16
Convention: the addition of morphisms of p.8's degree-zero subcategory between the one-term objects `q^t cⁿ` of p.10, not sums of objects: those formal sums, with matrices of these morphisms, are `AnnularBarNatan`; the scalars of p.8 are `linear`. -/
instance preadditive : Preadditive (Obj k) := Bicategory.Shifted.homPreadditive _ _

/-- The homogeneous morphisms of one degree are closed under scalars. -/
theorem smul_mem_deg {f g : DottedTL.pt k ⟶ DottedTL.pt k} {n : ℤ} (c : k) {η : f ⟶ g}
    (h : η ∈ Bicategory.Grading.deg f g n) : c • η ∈ Bicategory.Grading.deg f g n :=
  Submodule.smul_mem _ c h

instance homModule (X Y : Obj k) : Module k (X ⟶ Y) where
  smul c η := ⟨c • η.1, smul_mem_deg c η.2⟩
  one_smul η := Subtype.ext (one_smul k η.1)
  mul_smul c d η := Subtype.ext (mul_smul c d η.1)
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c η θ := Subtype.ext (smul_add c η.1 θ.1)
  add_smul c d η := Subtype.ext (add_smul c d η.1)
  zero_smul η := Subtype.ext (zero_smul k η.1)

/-- Scalars act on the morphisms of each degree as in `DottedTL`. It is the only linear structure on
this category for which this is so: `FoamCat.ShiftedDottedTL.eq_linear_iff`. Over a field of
characteristic zero the equivalence with the sums of shifted curves in the annulus is linear for
this action: `FurtherNotions.AnnularCobordism.exists_equivalence`.

See more: hrw-kirby-color-khovanov p.10
See more: hrw-kirby-color-khovanov p.16
See more: hrw-kirby-color-khovanov p.8
Convention: the scalar action of p.10's completion, on its degree-zero morphisms between the shifted objects `q^t cⁿ`, without formal sums of objects. -/
instance linear : Linear k (Obj k) where
  homModule := homModule
  smul_comp _ _ _ _ η θ := Subtype.ext (Linear.smul_comp _ _ _ _ η.1 θ.1)
  comp_smul _ _ _ η _ θ := Subtype.ext (Linear.comp_smul _ _ _ η.1 _ θ.1)

end ShiftedDottedTL

/-- The dotted Temperley–Lieb category with formal grading shifts and the morphisms of degree
zero: an object is `q^t cⁿ` and a morphism `q^t cⁿ ⟶ q^s cᵐ` is a morphism of `DottedTL` of
degree `t - s`. The morphisms `cⁿ ⟶ cᵐ` of `DottedTL` are the direct sum of these over all `t`:
`FoamCat.ShiftedDottedTL.exists_directSum_linearEquiv`. Over a field of characteristic zero its
formal finite sums are the sums of shifted curves in the annulus with the dotted surfaces between
them, modulo the relations of Bar-Natan: `FurtherNotions.AnnularCobordism.exists_equivalence`.

See more: hrw-kirby-color-khovanov p.10
See more: hrw-kirby-color-khovanov p.8
Convention: the shifted objects of the source's completion by shifts and sums, with its morphisms of degree zero; only this linear category is meant, sums are added by `Mat_` and the tensor product stays on `DottedTL`. -/
abbrev ShiftedDottedTL (k : Type) [CommRing k] : Bundled fun C : Type =>
    (_ : Category.{0} C) ×' (_ : Preadditive C) ×' Linear k C :=
  ⟨ShiftedDottedTL.Obj k, ShiftedDottedTL.category, ShiftedDottedTL.preadditive,
    ShiftedDottedTL.linear⟩

/-- The annular Bar-Natan category `ABN`, in Russell's presentation: the formal finite sums of
shifted tensor powers of the dotted Temperley–Lieb category, linear over `k`, together with the
grading shifts `q^s`, which add `s` to the shift of every summand. Over a field of characteristic
zero it is the category of curves in the annulus and of embedded dotted cobordisms between them,
up to isotopy and modulo the relations of Bar-Natan, with formal sums and shifts: this is the
theorem `FurtherNotions.AnnularCobordism.exists_equivalence`. The object `q^t cⁿ` is the
configuration of `n` nested essential circles in the annulus, the dot the dotted annulus over a
circle, the cup and the cap the annuli joining two neighbouring circles. The morphisms of degree
`j` from `X` to `Y` are the morphisms from `X` to the shift of `Y` by `-j`.

See more: hrw-kirby-color-khovanov p.20
See more: hrw-kirby-color-khovanov p.21
See more: hrw-kirby-color-khovanov p.10
Convention: `BN` of the annulus through the source's Proposition (p.21), `ABN ≅ Mat(dTL)`, taken as definition: curves are sums of `q^t cⁿ`, foams matrices over dTL; stored as degree-zero morphisms (p.8) with the shifts, degree `j` being maps to `q^(-j)`; outside char 0 a default; no tensor bundled. -/
abbrev AnnularBarNatan (k : Type) [CommRing k] : Bundled fun C : Type 1 =>
    (_ : Category.{0} C) ×' (_ : Preadditive C) ×' (_ : Linear k C) ×' (ℤ → C ⥤ C) :=
  ⟨Mat_ (ShiftedDottedTL k), inferInstance, inferInstance, Mat_.entrywiseLinear k,
    fun s => (Bicategory.Shifted.translation _ _ s).mapMat_⟩

namespace ShiftedDottedTL

variable (k : Type) [CommRing k]

/-- The shifted tensor power `q^t cⁿ`. The morphisms `cⁿ ⟶ cᵐ` of `DottedTL` are the sums of
morphisms between the shifts of these powers
(`FoamCat.ShiftedDottedTL.exists_directSum_linearEquiv`). Over a field of characteristic zero it
stands for `n` concentric circles in the annulus with the shift `t`:
`FurtherNotions.AnnularCobordism.exists_equivalence`.

See more: hrw-kirby-color-khovanov p.10
See more: hrw-kirby-color-khovanov p.16
Convention: p.10's formal shift `q^t` of the tensor power `cⁿ` of p.16. -/
abbrev obj (t : ℤ) (n : ℕ) : ShiftedDottedTL k := Bicategory.Shifted.Hom.mk (DottedTL.obj k n) t

variable {k}

/-- The dot, the cup or the cap with `a` strands on its left and `b` on its right, as a morphism
`q^t cⁿ ⟶ q^s cᵐ`, where `t - s` is its degree. Over a field of characteristic zero it stands for
the surface of revolution of the picture: `FurtherNotions.AnnularCobordism.exists_equivalence`. It is
the tensor product of the dot, cup or cap with the identities of the powers of `c` on its two sides
(`FoamCat.ShiftedDottedTL.gen_eq_tensor`), and every morphism is a combination of composites of such
morphisms (`FoamCat.ShiftedDottedTL.hom_induction`).

See more: hrw-kirby-color-khovanov p.16
See more: hrw-kirby-color-khovanov p.10
Convention: p.16's generator among straight strands, as a degree-zero morphism of p.10's completion between the shifts `q^t` and `q^s` with `t - s` its degree. -/
def gen {n m : ℕ} {t s : ℤ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hd : g.degree = t - s) : obj k t n ⟶ obj k s m :=
  ⟨DottedTL.gen g a b hn hm, hd ▸ DottedTL.gen_mem_deg k g a b hn hm⟩

/-- The turnback on two neighbouring strands as an endomorphism of degree zero. -/
def turnback (t : ℤ) {n : ℕ} (i : Fin n) : End (obj k t (n + 1)) :=
  ⟨DottedTL.turnback i, by
    have h := Bicategory.Grading.comp_mem
      (DottedTL.gen_mem_deg k .cap i (n - 1 - i) (n := n + 1) (m := n - 1)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega))
      (DottedTL.gen_mem_deg k .cup i (n - 1 - i) (m := n + 1)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega))
    rwa [sub_self]⟩

end ShiftedDottedTL

end FoamCat
