/-
Tests for braided categorifications: derived properties, examples (vector spaces, the
representations of the dihedral group of order six and of the orthogonal and symplectic groups) and
non-examples.
-/
import Canon.KazhdanWenzl.BraidedCategorification
import Canon.Lemmas.BundledBasedRing.Examples
import Canon.Lemmas.KazhdanWenzl.BCD.Classical.Reductive
import Canon.Lemmas.KazhdanWenzl.DihedralPlane
import Canon.Lemmas.PolynomialRep.Constituents
import Canon.Lemmas.PolynomialRep.OrthogonalRotation
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.CyclicTwoAugmentation
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Cyclic
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.TensorCat.Categorification.Sanity
import Canon.TensorCat.CategorificationEquivalence
import Canon.TensorCat.Grothendieck.Sanity
import Canon.TensorCat.VecG.Braided
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for braided categorifications

* The isomorphism maps the identity to the class of the unit object and every element of the
  distinguished set to the class of a simple object; the unit object is simple, so the
  identity of the ring lies in the distinguished set, and a ring whose distinguished set
  misses the identity has no braided categorification.
* The braiding makes the ring commutative: a ring that is not commutative has no braided
  categorification, for instance the group ring of the symmetric group on three letters,
  which graded vector spaces categorify without a braiding.
* The category is semisimple: every epimorphism has a section. The representations of the
  group of order two in characteristic two, a braided tensor category that is not semisimple,
  are not equivalent to the category of a braided categorification of any ring.
* A braided categorification is a braided tensor category with a categorification in the
  sense of `TensorCat.IsSemisimpleCategorification`, and conversely.
* The distinguished set is a basis of the ring over `ℤ` with non-negative structure constants,
  and the basis of a based ring when the field is algebraically closed.
* With a finite distinguished set the category is a fusion category, and over an algebraically
  closed field forgetting the braiding gives a categorification of the based ring of a basis
  with these members, in the sense of `TensorCat.Categorification`; conversely
  every braided fusion category with an isomorphism of based rings to its Grothendieck ring
  is a braided categorification. So for a based ring of finite rank whose identity is a basis
  element the braided categorifications are the categorifications with a braiding.
* The polynomial representations of the orthogonal groups and of the symplectic groups are braided
  categorifications of their representation rings. For an orthogonal group of matrices of size two
  or more the distinguished set is infinite, so no multifusion category categorifies its ring.
* Vector spaces categorify the integers, and `{1}` is the only set of integers with a braided
  categorification; graded vector spaces with the braiding of an abelian 3-cocycle categorify
  the group ring of a finite abelian group; every semisimple braided tensor category
  categorifies its own Grothendieck ring, for instance the representations of the dihedral
  group of order six. In this example the braiding of the plane representation with itself
  acts on the three summands of its tensor square by `1`, `-1` and `1`, as for the vector
  representation of an orthogonal group.
* The braiding need not be symmetric: vector spaces graded by the cyclic group of order 25 with
  the braiding `ζ ^ (a b)` categorify its group ring, and the double braiding of the line of
  degree one with itself is `ζ ^ 2`, not the identity.
-/

namespace TubaWenzl.BraidedCategorificationSanity

open CategoryTheory MonoidalCategory TensorCat

universe w' w v u

section Structure

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}

/-- Property. The identification sends the identity of the ring to the class of the unit
object. -/
theorem iso_one (𝒞 : BraidedCategorification.{w', w, v, u} k B) :
    𝒞.iso.1 1 = GrothendieckRing.mk (𝟙_ 𝒞.C) := by
  rw [map_one, GrothendieckRing.mk_unit]

/-- Property. Every element of the distinguished set is the class of a simple object, and the
class of every simple object comes from the distinguished set. -/
theorem iso_mem_iff (𝒞 : BraidedCategorification.{w', w, v, u} k B) (a : A) :
    a ∈ B ↔ ∃ X : 𝒞.C, Simple X ∧ 𝒞.iso.1 a = GrothendieckRing.mk X := by
  have h := 𝒞.iso.2
  constructor
  · intro ha
    have h1 : 𝒞.iso.1 a ∈ GrothendieckRing.simpleClasses 𝒞.C :=
      h.subset (Set.mem_image_of_mem _ ha)
    exact h1
  · rintro ⟨X, hX, hXa⟩
    obtain ⟨b, hb, hba⟩ : 𝒞.iso.1 a ∈ 𝒞.iso.1 '' B := h.superset ⟨X, hX, hXa⟩
    rwa [← 𝒞.iso.1.injective hba]

/-- Property. The unit object of a braided categorification is simple, as Tuba and Wenzl
assume of their categories: it is semisimple and its endomorphisms are the scalars. -/
theorem simple_unit (𝒞 : BraidedCategorification.{w', w, v, u} k B) : Simple (𝟙_ 𝒞.C) :=
  (𝒞.isSemisimple.isSemisimpleObject (𝟙_ 𝒞.C)).simple_of_bijective k 𝒞.isTensor.unit_end

/-- Property. Semisimplicity, which Tuba and Wenzl assume of their categories: in a braided
categorification every epimorphism has a section, so that every short exact sequence
splits. -/
theorem exists_section_of_epi (𝒞 : BraidedCategorification.{w', w, v, u} k B) {Y Z : 𝒞.C}
    (p : Y ⟶ Z) [Epi p] : ∃ s : Z ⟶ Y, s ≫ p = 𝟙 Z :=
  CategoryTheory.Semisimple.exists_section_of_epi
    (fun X => 𝒞.isSemisimple.isSemisimpleObject X) p

/-- Property. In a braided categorification every object is a direct sum of finitely many
simple objects: its endomorphisms are finite dimensional, so the family of simple summands
that semisimplicity gives is finite. -/
theorem exists_bicone_simple (𝒞 : BraidedCategorification.{w', w, v, u} k B) (X : 𝒞.C) :
    ∃ (n : ℕ) (S : Fin n → 𝒞.C) (b : Limits.Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) :=
  haveI := 𝒞.isSemisimple
  haveI := 𝒞.isTensor
  TensorCat.exists_bicone_simple k X

/-- Non-example. Over a field of characteristic two the finite-dimensional representations of
the group of order two are a braided tensor category that is not semisimple: the sum of the
coordinates of the regular representation is an epimorphism onto the trivial representation
without a section. So this category is not equivalent to the category of a braided
categorification, of whatever ring. -/
theorem isEmpty_equivalence_fdRep_cyclicTwo [CharP k 2]
    (𝒞 : BraidedCategorification.{w', w, v, u} k B) :
    IsEmpty (𝒞.C ≌ FDRep k (Multiplicative (ZMod 2))) :=
  ⟨fun e => by
    have := swapAugmentation_epi k
    obtain ⟨s, hs⟩ := exists_section_of_epi 𝒞 (e.inverse.map (swapAugmentation k))
    obtain ⟨t, rfl⟩ := e.inverse.map_surjective s
    rw [← Functor.map_comp, ← e.inverse.map_id] at hs
    exact swapAugmentation_not_section k t (e.inverse.map_injective hs)⟩

/-- Link. A braided categorification is a categorification of the ring with its distinguished
set in the sense of `TensorCat.IsSemisimpleCategorification`: the category is a tensor category, it
is semisimple, and the identification maps the distinguished set onto the set of classes of
the simple objects. -/
theorem isSemisimpleCategorification (𝒞 : BraidedCategorification.{w', w, v, u} k B) :
    IsSemisimpleCategorification k 𝒞.C B 𝒞.iso.1 :=
  ⟨𝒞.isTensor, 𝒞.isSemisimple, 𝒞.iso.2⟩

/-- Property. The identity of the ring belongs to the distinguished set: it is the class of
the unit object, which is simple. -/
theorem one_mem (𝒞 : BraidedCategorification.{w', w, v, u} k B) : (1 : A) ∈ B :=
  (iso_mem_iff 𝒞 1).2 ⟨𝟙_ 𝒞.C, simple_unit 𝒞, iso_one 𝒞⟩

/-- Property. The braiding makes the ring commutative. -/
theorem mul_comm_of_braidedCategorification (𝒞 : BraidedCategorification.{w', w, v, u} k B)
    (a b : A) : a * b = b * a := by
  apply 𝒞.iso.1.injective
  rw [map_mul, map_mul]
  generalize 𝒞.iso.1 a = x
  generalize 𝒞.iso.1 b = y
  induction x using GrothendieckRing.induction_on with
  | h_mk X =>
    induction y using GrothendieckRing.induction_on with
    | h_mk Y =>
      rw [← GrothendieckRing.mk_tensor, ← GrothendieckRing.mk_tensor]
      exact GrothendieckRing.mk_eq_of_iso (β_ X Y)
    | h_add y z hy hz => rw [mul_add, add_mul, hy, hz]
    | h_neg y hy => rw [mul_neg, neg_mul, hy]
  | h_add x z hx hz => rw [mul_add, add_mul, hx, hz]
  | h_neg x hx => rw [mul_neg, neg_mul, hx]

/-- Non-example. A ring with a distinguished set that misses the identity has no braided
categorification. -/
theorem isEmpty_of_one_not_mem (h : (1 : A) ∉ B) :
    IsEmpty (BraidedCategorification.{w', w, v, u} k B) :=
  ⟨fun 𝒞 => h (one_mem 𝒞)⟩

/-- Non-example. The integers with distinguished set `{2}` have no braided categorification
over the complex numbers, say among the categories with small morphism sets. -/
theorem isEmpty_int_two (B : Set ℤ) (hB : B = {2}) :
    IsEmpty (BraidedCategorification.{0, 0, 0, 1} ℂ B) :=
  isEmpty_of_one_not_mem (by simp [hB])

/-- Non-example. A ring that is not commutative, such as the ring of `2 × 2` integer matrices,
has no braided categorification, whatever the distinguished set. -/
theorem isEmpty_matrix (B : Set (Matrix (Fin 2) (Fin 2) ℤ)) :
    IsEmpty (BraidedCategorification.{0, 0, v, u} ℂ B) :=
  ⟨fun 𝒞 => by
    have h := mul_comm_of_braidedCategorification 𝒞 !![0, 1; 0, 0] !![0, 0; 1, 0]
    have h1 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1⟩

/-- Non-example. The group ring of the symmetric group on three letters, with the group
elements as distinguished set, has no braided categorification: two transpositions do not
commute. -/
theorem isEmpty_groupRing_perm :
    IsEmpty (BraidedCategorification.{0, 0, 0, 1} ℂ
      (Set.range (MonoidAlgebra.of ℤ (Equiv.Perm (Fin 3))))) :=
  ⟨fun 𝒞 => by
    have h := mul_comm_of_braidedCategorification 𝒞
      (MonoidAlgebra.of ℤ (Equiv.Perm (Fin 3)) (Equiv.swap 0 1))
      (MonoidAlgebra.of ℤ (Equiv.Perm (Fin 3)) (Equiv.swap 1 2))
    rw [← map_mul, ← map_mul] at h
    exact absurd (MonoidAlgebra.of_injective h) (by decide)⟩

/-- Contrast. Without a braiding the group ring of the symmetric group on three letters is
categorified, by the graded vector spaces, in the sense of `TensorCat.Categorification`: the
braiding is what excludes it above. -/
theorem nonempty_categorification_groupRing_perm :
    Nonempty (TensorCat.Categorification.{0, 0, 0, 1} ℂ
      (BundledBasedRing.groupRing (Equiv.Perm (Fin 3)))) := by
  obtain ⟨i, -, hi⟩ := IsCategorification.Sanity.vecG_exists ℂ
    (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)
  refine ⟨⟨VecG ℂ 1, VecG.isFusion.toIsMultifusion, i, ?_⟩⟩
  rw [BundledBasedRing.range_basis_groupRing]
  exact hi.2.2

/-- Property. A set with a braided categorification is a basis of the ring over `ℤ`: the
notion, stated for an arbitrary set of elements of a ring, gives back a ring with a
distinguished basis. -/
theorem exists_basis (𝒞 : BraidedCategorification.{w', w, v, u} k B) :
    ∃ b : Module.Basis B ℤ A, ∀ x : B, b x = (x : A) :=
  IsCategorification.Sanity.exists_basis 𝒞.isTensor.toIsMultitensor 𝒞.isSemisimple 𝒞.iso.2

/-- Property. A basis of the ring whose set of members has a braided categorification makes
it a `ℤ₊`-ring: the products of basis elements and the identity have non-negative
coordinates. -/
theorem isZPlusRing (𝒞 : BraidedCategorification.{w', w, v, u} k B) {ι : Type*}
    (b : Module.Basis ι ℤ A) (hb : Set.range b = B) : IsZPlusRing b :=
  IsCategorification.Sanity.isZPlusRing 𝒞.isTensor.toIsMultitensor 𝒞.iso.2 b hb

/-- Property. The based ring of the source. Over an algebraically closed field, a basis of
the ring whose set of members has a braided categorification is the basis of a based ring. -/
theorem isBasedRing (𝒞 : BraidedCategorification.{w', w, v, u} k B)
    {ι : Type*} (b : Module.Basis ι ℤ A) (hb : Set.range b = B) : IsBasedRing b :=
  IsCategorification.Sanity.isBasedRing 𝒞.isTensor.toIsMultitensor 𝒞.isSemisimple 𝒞.iso.2 b hb

/-- Property. The fusion category of the source. When the distinguished set is finite, the
category of a braided categorification is a fusion category: a finite semisimple tensor
category. -/
theorem isFusion_of_finite (𝒞 : BraidedCategorification.{w', w, v, u} k B) (hB : B.Finite) :
    IsFusion k 𝒞.C :=
  ((IsCategorification.Sanity.iff_isFusion (one_mem 𝒞)).1
    ((isSemisimpleCategorification 𝒞).isCategorification hB)).1

/-- Link. Forgetting the braiding, a braided categorification over an algebraically closed
field of a ring whose distinguished set is finite and is the set of members of a basis `b`
is a categorification, by a multifusion category, of the based ring of `b`, in the sense of
`TensorCat.Categorification`. -/
theorem nonempty_categorification_of_finite
    (𝒞 : BraidedCategorification.{w', w, v, u} k B) (hB : B.Finite) {ι : Type w}
    (b : Module.Basis ι ℤ A) (hb : Set.range b = B) :
    Nonempty (TensorCat.Categorification.{w', w, v, u} k
      (BundledBasedRing.ofIsBasedRing b (isBasedRing 𝒞 b hb))) := by
  refine ⟨⟨𝒞.C, (isFusion_of_finite 𝒞 hB).toIsMultifusion, 𝒞.iso.1, ?_⟩⟩
  change 𝒞.iso.1 '' Set.range b = GrothendieckRing.simpleClasses 𝒞.C
  rw [hb]
  exact 𝒞.iso.2

end Structure

section Examples

/-- Example. Finite-dimensional vector spaces over a field `k` form a braided categorification
of the ring of integers with distinguished set `{1}`. -/
theorem nonempty_int (k : Type u) [Field k] [IsAlgClosed k] (B : Set ℤ) (hB : B = {1}) :
    Nonempty (BraidedCategorification.{u, 0, u, u + 1} k B) := by
  subst hB
  obtain ⟨e, -⟩ := GrothendieckRing.Sanity.vec_exists_ringEquiv k
  have : IsTensor k (FGModuleCat.{u} k) := fgModuleCat_isTensor
  have : IsSemisimple (FGModuleCat.{u} k) := fgModuleCat_isSemisimple
  refine ⟨⟨FGModuleCat.{u} k, ⟨e.symm, ?_⟩⟩⟩
  rw [Set.image_singleton, map_one, GrothendieckRing.Sanity.vec_simpleClasses]

/-- Value. A set of integers has a braided categorification over the complex numbers, say
among the categories with small morphism sets, exactly when it is `{1}`: it is a basis of
`ℤ` that contains `1`. -/
theorem nonempty_int_iff (B : Set ℤ) :
    Nonempty (BraidedCategorification.{0, 0, 0, 1} ℂ B) ↔ B = {1} := by
  refine ⟨fun ⟨𝒞⟩ => ?_, nonempty_int ℂ B⟩
  obtain ⟨b, hb⟩ := exists_basis 𝒞
  have : Finite B := Module.Finite.finite_basis b
  have : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = 1 := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_self]
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  ext n
  constructor
  · intro hn
    have h1 := hx ⟨n, hn⟩
    have h2 := hx ⟨1, one_mem 𝒞⟩
    exact Subtype.ext_iff.1 (h1.trans h2.symm)
  · rintro rfl
    exact one_mem 𝒞

/-- Link. Conversely, a braided tensor category with an isomorphism from a ring with a
distinguished set to its Grothendieck ring that makes it a categorification in the sense of
`TensorCat.IsSemisimpleCategorification` is a braided categorification. The additive structure of a
tensor category is that of an abelian category, which is the abelian structure of the
categorification. -/
theorem nonempty_of_isSemisimpleCategorification (k : Type w') [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    {A : Type w} [Ring A] {B : Set A} (iso : A ≃+* GrothendieckRing C)
    (hB : IsSemisimpleCategorification k C B iso) :
    Nonempty (BraidedCategorification.{w', w, v, u} k B) := by
  obtain ⟨h, hs, hB⟩ := hB
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  exact ⟨⟨C, ⟨iso, hB⟩⟩⟩

/-- Example. Every semisimple braided tensor category is a braided categorification of its own
Grothendieck ring with the classes of the simple objects as distinguished set. -/
theorem nonempty_self (k : Type w') [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] (h : IsTensor k C)
    (hs : IsSemisimple C) :
    Nonempty (BraidedCategorification.{w', u, v, u} k (GrothendieckRing.simpleClasses C)) :=
  nonempty_of_isSemisimpleCategorification k C (RingEquiv.refl _)
    (isSemisimpleCategorification_refl k C h hs)

/-- Link. Every braided fusion category with an isomorphism of based rings from a ring with a
distinguished set to its Grothendieck ring, that is a categorification in the sense of
`TensorCat.Categorification` whose category is braided with scalar endomorphisms of the unit
object, is a braided categorification. -/
theorem nonempty_of_isFusion (k : Type w') [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] (h : IsFusion k C)
    {A : Type w} [Ring A] {B : Set A} (iso : A ≃+* GrothendieckRing C)
    (hB : iso '' B = GrothendieckRing.simpleClasses C) :
    Nonempty (BraidedCategorification.{w', w, v, u} k B) := by
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  have : IsTensor k C := { h.toIsMultitensor with unit_end := h.unit_end }
  have : IsSemisimple C := h.toIsSemisimple
  exact ⟨⟨C, ⟨iso, hB⟩⟩⟩

/-- Link. A braided fusion category with an identification of a ring with its Grothendieck ring
gives a braided categorification with the same braiding: a double braiding that is not the
identity stays one. -/
theorem exists_doubleBraiding_ne_id_of_isFusion (k : Type w') [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (h : IsFusion k C) {A : Type w} [Ring A] {B : Set A}
    (iso : A ≃+* GrothendieckRing C) (hB : iso '' B = GrothendieckRing.simpleClasses C) (X : C)
    (hX : (β_ X X).hom ≫ (β_ X X).hom ≠ 𝟙 (X ⊗ X)) :
    ∃ (𝒞 : BraidedCategorification.{w', w, v, u} k B) (Y : 𝒞.C),
      (β_ Y Y).hom ≫ (β_ Y Y).hom ≠ 𝟙 (Y ⊗ Y) := by
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  have : IsTensor k C := { h.toIsMultitensor with unit_end := h.unit_end }
  have : IsSemisimple C := h.toIsSemisimple
  exact ⟨⟨C, ⟨iso, hB⟩⟩, X, hX⟩

/-- Link. The categorifications by multifusion categories. A based ring of finite rank has a
braided categorification exactly when its identity is a basis element and some categorification of
it, in the sense of `TensorCat.Categorification`, has a braiding. -/
theorem nonempty_iff_exists_categorification (k : Type w') [Field k] [IsAlgClosed k]
    (R : BundledBasedRing.{w}) [Finite R.Index] :
    Nonempty (BraidedCategorification.{w', w, v, u} k (Set.range R.basis)) ↔
      (1 : R.carrier) ∈ Set.range R.basis ∧
        ∃ 𝒟 : Categorification.{w', w, v, u} k R, Nonempty (BraidedCategory 𝒟.carrier) := by
  refine ⟨fun ⟨𝒞⟩ => ⟨one_mem 𝒞, ⟨𝒞.C, (isFusion_of_finite 𝒞 (Set.finite_range _)).toIsMultifusion,
    𝒞.iso.1, 𝒞.iso.2⟩, ⟨𝒞.braided⟩⟩, fun ⟨h1, 𝒟, ⟨_⟩⟩ => ?_⟩
  have h := (IsCategorification.Sanity.iff_isFusion h1).1
    ⟨𝒟.isMultifusion.toIsMultitensor, 𝒟.isMultifusion.toIsSemisimple, 𝒟.isMultifusion, 𝒟.map_basis⟩
  exact nonempty_of_isFusion k 𝒟.carrier h.1 𝒟.iso h.2

/-- Example. For a finite abelian group `G` and an abelian 3-cocycle `ζ` with values in
`kˣ`, for instance the trivial one, the `G`-graded vector spaces with the associativity and
the braiding of `ζ` form a braided categorification over `k` of the group ring of `G` over
`ℤ`, with the group elements as distinguished set. -/
theorem nonempty_groupRing (k : Type u) [Field k] [IsAlgClosed k] {G : Type v} [CommGroup G] [Finite G]
    (ζ : groupCohomology.mulAbelianCocycles₃ G kˣ) :
    Nonempty (BraidedCategorification.{u, v, u, max 1 v} k
      (Set.range (MonoidAlgebra.of ℤ G))) := by
  obtain ⟨i, -, hi⟩ := IsCategorification.Sanity.vecG_exists k
    (groupCohomology.mulAbelianCocycles₃.toCocycle ζ)
  exact nonempty_of_isFusion k _ VecG.isFusion i hi.2.2

/-- Example. The braiding need not be symmetric, as for the categories of quantum groups that
Tuba and Wenzl classify: some braided categorification of the group ring of the cyclic group of
order `25` has a double braiding that is not the identity. -/
theorem exists_doubleBraiding_ne_id :
    ∃ (𝒞 : BraidedCategorification.{0, 0, 0, 1} ℂ
        (Set.range (MonoidAlgebra.of ℤ (Multiplicative (ZMod 25))))) (X : 𝒞.C),
      (β_ X X).hom ≫ (β_ X X).hom ≠ 𝟙 (X ⊗ X) := by
  obtain ⟨i, -, hi⟩ := IsCategorification.Sanity.vecG_exists ℂ
    (groupCohomology.mulAbelianCocycles₃.toCocycle TensorCat.VecG.cyclic25Cocycle)
  refine exists_doubleBraiding_ne_id_of_isFusion ℂ _ VecG.isFusion i hi.2.2
    (VecG.single ℂ _ (Multiplicative.ofAdd (1 : ZMod 25))) fun e => ?_
  have e' := Units.ext (VecG.pairing_eq_of_double_braiding_eq_smul
    (VecG.single ℂ _ (Multiplicative.ofAdd (1 : ZMod 25))) (VecG.single ℂ _ (Multiplicative.ofAdd (1 : ZMod 25)))
    (c := ((1 : ℂˣ) : ℂ)) (by rw [Units.val_one, one_smul]; exact e) PUnit.unit PUnit.unit)
  rw [VecG.cyclic25Cocycle_pairing, ← orderOf_dvd_iff_pow_eq_one, VecG.orderOf_zeta25_sq] at e'
  revert e'
  decide

/-- Example of orthogonal type. The polynomial representations of the orthogonal group of `N × N`
complex matrices, with the exchange of tensor factors as braiding, are a braided categorification of
their Grothendieck ring. -/
theorem nonempty_orthogonal (N : ℕ) :
    Nonempty (BraidedCategorification.{0, 1, 0, 1} ℂ (GrothendieckRing.simpleClasses
      (FDRep.IsPolynomial (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory)) :=
  nonempty_self ℂ _ (isTensor_polynomial (isSemisimpleRepresentation_orthogonal N)
    (exists_inv_polynomial_orthogonal N))
    (isSemisimple_polynomial (isSemisimpleRepresentation_orthogonal N))

/-- Example of symplectic type. The polynomial representations of the symplectic group of `2N × 2N`
complex matrices are a braided categorification of their Grothendieck ring. -/
theorem nonempty_symplectic (N : ℕ) :
    Nonempty (BraidedCategorification.{0, 1, 0, 1} ℂ (GrothendieckRing.simpleClasses
      (FDRep.IsPolynomial (Matrix.symplecticGroup (Fin N) ℂ).subtype).FullSubcategory)) :=
  nonempty_self ℂ _ (isTensor_polynomial (isSemisimpleRepresentation_symplectic N)
    (exists_inv_polynomial_symplectic N))
    (isSemisimple_polynomial (isSemisimpleRepresentation_symplectic N))

/-- Value. The orthogonal group of `N × N` matrices, for `N` at least two, has infinitely many
simple representations: otherwise all characters would have algebraic integers as values, but a
rotation by a complex angle has the trace `N + 1 / 2`. -/
theorem infinite_simpleClasses_orthogonal {N : ℕ} (hN : 2 ≤ N) :
    Set.Infinite (GrothendieckRing.simpleClasses
      (FDRep.IsPolynomial (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory) := by
  intro hfin
  obtain ⟨𝒞⟩ := nonempty_orthogonal N
  obtain ⟨b, -⟩ := exists_basis 𝒞
  have := hfin.to_subtype
  have := Module.Finite.of_basis b
  have hpq : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp
  let g := OrthogonalGroup.rot hpq (Units.mk0 2 two_ne_zero)
  let ι := (Matrix.orthogonalGroup (Fin N) ℂ).subtype
  have h := (IsIntegral.of_finite ℤ (GrothendieckRing.mk (polyVector ι))).map
    (FDRep.IsPolynomial.traceHom ι g).toIntAlgHom
  have ht : (FDRep.IsPolynomial.traceHom ι g).toIntAlgHom (GrothendieckRing.mk (polyVector ι)) =
      algebraMap ℚ ℂ (N + 1 / 2) := by
    refine (FDRep.IsPolynomial.traceHom_mk _ _).trans ?_
    change LinearMap.trace ℂ (Fin N → ℂ) (Matrix.toLin' g.1) = _
    have hd (a : Fin N) : g.1 a a = 1 + ((if a = ⟨0, by omega⟩ then 1 / 4 else 0) +
        if a = ⟨1, by omega⟩ then 1 / 4 else 0) := by
      change (if a = _ then if a = _ then OrthogonalGroup.rotCos 2 else _ else
        if a = _ then if a = _ then _ else if a = _ then OrthogonalGroup.rotCos 2 else _ else _) = _
      have hc : OrthogonalGroup.rotCos 2 = 1 + 1 / 4 := by norm_num [OrthogonalGroup.rotCos]
      by_cases h0 : a = ⟨0, by omega⟩
      · simp [h0, hc]
      by_cases h1 : a = ⟨1, by omega⟩ <;> simp [h0, h1, hc]
    rw [Matrix.trace_toLin'_eq, Matrix.trace]
    simp only [Matrix.diag_apply, hd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [ht, isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective,
    IsIntegrallyClosed.isIntegral_iff] at h
  obtain ⟨y, hy⟩ := h
  have h2 : (2 * y : ℚ) = 2 * N + 1 := by
    rw [eq_intCast] at hy
    linarith
  norm_cast at h2
  omega

/-- Contrast. No multifusion category categorifies the representation ring of an orthogonal group of
matrices of size two or more. -/
theorem not_isCategorification_orthogonal {N : ℕ} (hN : 2 ≤ N) (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] (i : GrothendieckRing
      (FDRep.IsPolynomial (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory ≃+*
        GrothendieckRing C) :
    ¬ IsCategorification ℂ C (GrothendieckRing.simpleClasses _) i :=
  fun h => infinite_simpleClasses_orthogonal hN (IsCategorification.Sanity.finite h)

/-- Example. The representations of the dihedral group of order six, a finite group of
orthogonal transformations of the plane, categorify their own Grothendieck ring. -/
theorem nonempty_dihedral :
    Nonempty (BraidedCategorification.{0, 1, 0, 1} ℂ
      (GrothendieckRing.simpleClasses (FDRep ℂ (DihedralGroup 3)))) :=
  nonempty_self ℂ (FDRep ℂ (DihedralGroup 3)) isTensor_fdRep_dihedralThree
    isSemisimpleCategorification_fdRep_dihedralThree.2.1

/-- Example of orthogonal type. The representations of the dihedral group of order six, a
finite group of orthogonal transformations of the plane, are a braided categorification of
their Grothendieck ring in which the plane representation `X` behaves like the vector
representation of an orthogonal group with its symmetric braiding: the plane itself, the
determinant representation and the unit representation are summands of `X ⊗ X`, two of them
with different classes, and the braiding of `X` with itself multiplies every morphism from
them to `X ⊗ X` by `1`, `-1` and `1`. -/
theorem exists_braidedCategorification_dihedral_eigenvalues :
    ∃ (𝒞 : BraidedCategorification.{0, 1, 0, 1} ℂ
        (GrothendieckRing.simpleClasses (FDRep ℂ (DihedralGroup 3)))) (X X₂ X₁₁ : 𝒞.C),
      Simple X ∧ GrothendieckRing.mk X₂ ≠ GrothendieckRing.mk X₁₁ ∧ IsEmpty (X₂ ≅ 𝟙_ 𝒞.C) ∧
      (∃ f : X₂ ⟶ X ⊗ X, f ≠ 0) ∧ (∃ f : X₁₁ ⟶ X ⊗ X, f ≠ 0) ∧
      (∃ f : 𝟙_ 𝒞.C ⟶ X ⊗ X, f ≠ 0) ∧
      (∀ f : X₂ ⟶ X ⊗ X, f ≫ (β_ X X).hom = (1 : ℂ) • f) ∧
      (∀ f : X₁₁ ⟶ X ⊗ X, f ≫ (β_ X X).hom = (-1 : ℂ) • f) ∧
      ∀ f : 𝟙_ 𝒞.C ⟶ X ⊗ X, f ≫ (β_ X X).hom = (1 : ℂ) • f := by
  have : IsTensor ℂ (FDRep ℂ (DihedralGroup 3)) := isTensor_fdRep_dihedralThree
  have : IsSemisimple (FDRep ℂ (DihedralGroup 3)) :=
    isSemisimpleCategorification_fdRep_dihedralThree.2.1
  refine ⟨⟨FDRep ℂ (DihedralGroup 3), ⟨RingEquiv.refl _,
    isSemisimpleCategorification_fdRep_dihedralThree.2.2⟩⟩, dihedralPlane, dihedralPlane,
    dihedralSign,
    simple_dihedralPlane, mk_dihedralPlane_ne_mk_dihedralSign, ⟨not_iso_dihedralPlane_unit⟩,
    exists_plane_hom_ne_zero, ⟨wedgeHom, wedgeHom_ne_zero⟩, exists_unit_hom_ne_zero,
    fun f => ?_, fun f => ?_, fun f => ?_⟩
  · rw [one_smul]
    exact plane_hom_comp_braiding f
  · rw [neg_smul, one_smul]
    exact sign_hom_comp_braiding f
  · rw [one_smul]
    exact unit_hom_comp_braiding f

end Examples

end TubaWenzl.BraidedCategorificationSanity
