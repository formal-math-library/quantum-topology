import Canon.BarNatan.FormalComplex
import Canon.Lemmas.BarNatan.BracketInvariance
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Canon.Lemmas.BarNatan.TraceEulerKom
import Canon.Lemmas.BarNatan.KhovanovFunctor

/-!
# Tests for formal complexes

Finite length: one-term and two-term complexes have it, a complex that is non-zero in all
non-positive (or all non-negative) degrees does not, and it amounts to having finitely many
non-zero chain objects.  Morphisms of `Kom C` are the chain maps.  In `Kom/h(C)` two chain maps
become equal exactly when they are homotopic, isomorphism is homotopy equivalence, the complex
`A ⟶ A` with the identity as differential becomes isomorphic to zero, and a non-zero object in
a single degree does not.  Over the additive closure of `ℤ`: the identity of the complex
`ℤ ⟶ ℤ` is homotopic to zero, the identity of `ℤ` in a single degree is homotopic neither to
zero nor to its negative, every object of `Kom/h` is the class of a formal complex, and `ℤ` in
a single degree is homotopy equivalent, but not isomorphic, to its direct sum with `ℤ ⟶ ℤ`.
The chain `[[T]]` of every oriented tangle diagram is a complex (Proposition 3.4 of the paper).
In `Kob/h(∅)`, formal complexes over the additive closure of `Cob³/l(∅)` modulo homotopy, a
smoothing in a single degree is not isomorphic to zero, and the cone of its identity is
isomorphic to zero there but not in `Kob(∅)`.

No zero object of `C` is assumed: `Kom C` has an object exactly when `C` has a zero object, and
the ring `ℤ` as a category with one object has no formal complex, while its additive closure has.

Links with Mathlib: a complex has finite length exactly when it is strictly supported in
degrees `≥ a` and `≤ b` for some `a` and `b`, and `Kom/h(C)` embeds fully and faithfully into
`HomotopyCategory C (ComplexShape.up ℤ)`.

Traces: for a trace on `C` with values in an abelian group, in the sense of Section 10.1 of the
paper, the Lefschetz number of an endomorphism of a formal complex depends only on its class in
`Kom/h(C)`, and the Euler characteristic of a formal complex only on its isomorphism class in
`Kom/h(C)` (Proposition 10.4 there; the proofs are in `Canon.Lemmas.BarNatan.TraceEuler` and
`Canon.Lemmas.BarNatan.TraceEulerKom`).  For the trace of integer matrices the complex `ℤ` in
degree `0` has Euler characteristic `1`, as has its direct sum with `ℤ ⟶ ℤ`, the complex `ℤ` in
degree `1` has Euler characteristic `-1` and so is not isomorphic in `Kom/h` to `ℤ` in degree
`0`, the complex `ℤ ⟶ ℤ` has Euler characteristic `0`, and the negative of the identity of `ℤ`
has Lefschetz number `-1`.
-/

namespace BarNatan

namespace FormalComplexSanity

open CategoryTheory Limits ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The complex with the object `A` in every degree `≤ 0`, zero objects in positive degrees,
and zero differentials. -/
noncomputable def lowerRay (A : C) : CochainComplex C ℤ where
  X i := if i ≤ 0 then A else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- The complex with the object `A` in every degree `≥ 0`, zero objects in negative degrees,
and zero differentials. -/
noncomputable def upperRay (A : C) : CochainComplex C ℤ where
  X i := if 0 ≤ i then A else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- An object placed in a single degree is a complex of finite length. -/
theorem finiteLength_single (A : C) (n : ℤ) :
    finiteLength C ((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A) :=
  ⟨n, n, fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n A i (by omega)⟩

/-- A two-term complex `A ⟶ B` placed in degrees `n` and `n + 1` has finite length. -/
theorem finiteLength_double {A B : C} (f : A ⟶ B) (n : ℤ) :
    finiteLength C (HomologicalComplex.double f (c := ComplexShape.up ℤ)
      (i₀ := n) (i₁ := n + 1) rfl) :=
  ⟨n, n + 1, fun i hi => HomologicalComplex.isZero_double_X f _ i (by omega) (by omega)⟩

/-- The zero complex has finite length. -/
theorem finiteLength_zero : finiteLength C (0 : CochainComplex C ℤ) :=
  ⟨0, 0, fun i _ => (HomologicalComplex.eval C (ComplexShape.up ℤ) i).map_isZero (isZero_zero _)⟩

omit [HasZeroObject C] in
/-- Finite length is invariant under isomorphism of complexes. -/
theorem finiteLength_of_iso {K L : CochainComplex C ℤ} (e : K ≅ L) (hK : finiteLength C K) :
    finiteLength C L := by
  obtain ⟨a, b, h⟩ := hK
  exact ⟨a, b, fun i hi => (h i hi).of_iso
    ((HomologicalComplex.eval C (ComplexShape.up ℤ) i).mapIso e.symm)⟩

omit [HasZeroObject C] in
/-- A complex has finite length exactly when only finitely many of its chain objects are
non-zero. -/
theorem finiteLength_iff_finite (K : CochainComplex C ℤ) :
    finiteLength C K ↔ {i : ℤ | ¬ IsZero (K.X i)}.Finite := by
  constructor
  · rintro ⟨a, b, h⟩
    refine (Set.finite_Icc a b).subset fun i hi => ?_
    by_contra hi'
    exact hi (h i (by simp only [Set.mem_Icc, not_and_or, not_le] at hi'; exact hi'))
  · intro h
    obtain ⟨a, ha⟩ := h.bddBelow
    obtain ⟨b, hb⟩ := h.bddAbove
    refine ⟨a, b, fun i hi => ?_⟩
    by_contra hi'
    have h₁ := ha hi'
    have h₂ := hb hi'
    omega

/-- A complex carrying a non-zero object in every non-positive degree is not of finite
length. -/
theorem not_finiteLength_lowerRay (A : C) (hA : ¬ IsZero A) :
    ¬ finiteLength C (lowerRay A) := by
  rintro ⟨a, b, h⟩
  have h' := h (min a 0 - 1) (Or.inl (by omega))
  have : (lowerRay A).X (min a 0 - 1) = A := if_pos (by omega)
  rw [this] at h'
  exact hA h'

/-- A complex carrying a non-zero object in every non-negative degree is not of finite
length. -/
theorem not_finiteLength_upperRay (A : C) (hA : ¬ IsZero A) :
    ¬ finiteLength C (upperRay A) := by
  rintro ⟨a, b, h⟩
  have h' := h (max b 0 + 1) (Or.inr (by omega))
  have : (upperRay A).X (max b 0 + 1) = A := if_pos (by omega)
  rw [this] at h'
  exact hA h'

omit [HasZeroObject C] in
/-- The morphisms of `Kom C` are exactly the chain maps between the underlying complexes. -/
theorem kom_hom_bijective (K L : Kom C) :
    Function.Bijective (fun f : K ⟶ L => f.hom) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩

omit [HasZeroObject C] in
/-- Composition in `Kom C` is composition of chain maps, degree by degree. -/
theorem kom_comp_hom_f {K L M : Kom C} (f : K ⟶ L) (g : L ⟶ M) (i : ℤ) :
    (f ≫ g).hom.f i = f.hom.f i ≫ g.hom.f i :=
  rfl

omit [HasZeroObject C] in
/-- Homotopy is an equivalence relation on each morphism set of `Kom C`, compatible with
composition on both sides. -/
theorem homotopic_congruence : Congruence (Kom.homotopic C) where
  equivalence :=
    ⟨fun f => ⟨Homotopy.refl f.hom⟩, fun ⟨h⟩ => ⟨h.symm⟩, fun ⟨h⟩ ⟨h'⟩ => ⟨h.trans h'⟩⟩
  comp_left := fun f _ _ ⟨h⟩ => ⟨h.compLeft f.hom⟩
  comp_right := fun g ⟨h⟩ => ⟨h.compRight g.hom⟩

omit [HasZeroObject C] in
/-- Two chain maps have the same class in `Kom/h(C)` exactly when they are homotopic. -/
theorem quotient_map_eq_iff {K L : Kom C} (f g : K ⟶ L) :
    (KomH.quotient C).map f = (KomH.quotient C).map g ↔ Nonempty (Homotopy f.hom g.hom) :=
  @CategoryTheory.Quotient.functor_map_eq_iff _ _ (Kom.homotopic C) homotopic_congruence _ _ f g

omit [HasZeroObject C] in
/-- `Kom/h(C)` has the same objects as `Kom C`. -/
theorem quotient_obj_bijective : Function.Bijective (KomH.quotient C).obj :=
  ⟨fun _ _ h => congrArg CategoryTheory.Quotient.as h, fun X => ⟨X.as, rfl⟩⟩

omit [HasZeroObject C] in
/-- Every morphism of `Kom/h(C)` is the class of a chain map. -/
theorem quotient_map_surjective (K L : Kom C) :
    Function.Surjective (fun f : K ⟶ L => (KomH.quotient C).map f) :=
  fun f => (CategoryTheory.Quotient.full_functor (Kom.homotopic C)).map_surjective f

omit [HasZeroObject C] in
/-- Two formal complexes are isomorphic in `Kom/h(C)` exactly when they are homotopy
equivalent. -/
theorem nonempty_iso_iff_homotopyEquiv (K L : Kom C) :
    Nonempty ((KomH.quotient C).obj K ≅ (KomH.quotient C).obj L) ↔
      Nonempty (HomotopyEquiv K.obj L.obj) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := quotient_map_surjective K L e.hom
    obtain ⟨g, hg⟩ := quotient_map_surjective L K e.inv
    have h₁ : (KomH.quotient C).map (f ≫ g) = (KomH.quotient C).map (𝟙 K) := by
      rw [(KomH.quotient C).map_comp, (KomH.quotient C).map_id]
      exact (congrArg₂ (· ≫ ·) hf hg).trans e.hom_inv_id
    have h₂ : (KomH.quotient C).map (g ≫ f) = (KomH.quotient C).map (𝟙 L) := by
      rw [(KomH.quotient C).map_comp, (KomH.quotient C).map_id]
      exact (congrArg₂ (· ≫ ·) hg hf).trans e.inv_hom_id
    obtain ⟨H₁⟩ := (quotient_map_eq_iff _ _).1 h₁
    obtain ⟨H₂⟩ := (quotient_map_eq_iff _ _).1 h₂
    exact ⟨⟨f.hom, g.hom, H₁, H₂⟩⟩
  · rintro ⟨e⟩
    refine ⟨⟨(KomH.quotient C).map (ObjectProperty.homMk e.hom),
      (KomH.quotient C).map (ObjectProperty.homMk e.inv), ?_, ?_⟩⟩
    · rw [← (KomH.quotient C).map_comp, ← (KomH.quotient C).map_id, quotient_map_eq_iff]
      exact ⟨e.homotopyHomInvId⟩
    · rw [← (KomH.quotient C).map_comp, ← (KomH.quotient C).map_id, quotient_map_eq_iff]
      exact ⟨e.homotopyInvHomId⟩

omit [HasZeroObject C] in
/-- The chain objects of the complex underlying a formal complex vanish outside a bounded range
of degrees. -/
theorem exists_isZero_complex_X (K : Kom C) :
    ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → IsZero (K.complex.X i) :=
  K.property

omit [HasZeroObject C] in
/-- Two formal complexes are homotopy equivalent exactly when there are chain maps both ways
between the underlying complexes whose composites are homotopic to the identities. -/
theorem homotopyEquivalent_iff (K L : Kom C) :
    K.HomotopyEquivalent L ↔ Nonempty (HomotopyEquiv K.complex L.complex) :=
  nonempty_iso_iff_homotopyEquiv K L

omit [HasZeroObject C] in
/-- The cone of a chain map between complexes of finite length has finite length. -/
theorem finiteLength_mappingCone [HasBinaryBiproducts C] {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (hK : finiteLength C K) (hL : finiteLength C L) :
    finiteLength C (CochainComplex.mappingCone φ) := by
  obtain ⟨a, b, h⟩ := hK
  obtain ⟨a', b', h'⟩ := hL
  refine ⟨min (a - 1) a', max b b', fun i hi => ?_⟩
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨h _ (by omega), h' _ (by omega)⟩

/-- A formal complex with a contracting homotopy is isomorphic to the zero complex in
`Kom/h(C)`. -/
theorem nonempty_iso_zero_of_homotopy (K : Kom C) (h : Homotopy (𝟙 K.obj) 0) :
    Nonempty ((KomH.quotient C).obj K ≅
      (KomH.quotient C).obj ⟨(0 : CochainComplex C ℤ), finiteLength_zero⟩) := by
  rw [nonempty_iso_iff_homotopyEquiv]
  exact ⟨⟨0, 0, by rw [comp_zero]; exact h.symm, Homotopy.ofEq ((isZero_zero _).eq_of_src _ _)⟩⟩

/-- The cone of the identity of a formal complex, for instance the two-term complex `A ⟶ A`
whose differential is the identity, is isomorphic to the zero complex in `Kom/h(C)`. -/
theorem nonempty_mappingCone_id_iso_zero [HasBinaryBiproducts C] (K : Kom C) :
    Nonempty ((KomH.quotient C).obj
        ⟨CochainComplex.mappingCone (𝟙 K.obj),
          finiteLength_mappingCone (𝟙 K.obj) K.property K.property⟩ ≅
      (KomH.quotient C).obj ⟨(0 : CochainComplex C ℤ), finiteLength_zero⟩) :=
  nonempty_iso_zero_of_homotopy _ (CochainComplex.mappingCone.homotopyToZeroOfId K.obj)

omit [HasZeroObject C] in
/-- Homotopic endomorphisms of a complex concentrated in one degree agree in that degree: such
a complex has zero differentials, so a homotopy contributes nothing. -/
theorem single_f_eq_of_homotopy [HasZeroObject C] (A : C) (n : ℤ)
    {f g : (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A ⟶
      (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A} (h : Homotopy f g) :
    f.f n = g.f n := by
  have hc := h.comm n
  have h₁ : dNext n h.hom = 0 := by
    rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)]
    erw [HomologicalComplex.single_obj_d]
    rw [zero_comp]
  have h₂ : prevD n h.hom = 0 := by
    rw [prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
    erw [HomologicalComplex.single_obj_d]
    rw [comp_zero]
  rw [h₁, h₂, zero_add, zero_add] at hc
  exact hc

/-- A non-zero object placed in a single degree is not isomorphic to the zero complex in
`Kom/h(C)`: passing to homotopy classes does not collapse everything. -/
theorem isEmpty_single_iso_zero (A : C) (hA : ¬ IsZero A) (n : ℤ) :
    IsEmpty ((KomH.quotient C).obj
        ⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A, finiteLength_single A n⟩ ≅
      (KomH.quotient C).obj ⟨(0 : CochainComplex C ℤ), finiteLength_zero⟩) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e'⟩ := (nonempty_iso_iff_homotopyEquiv _ _).1 ⟨e⟩
  have h₀ : e'.hom ≫ e'.inv = 0 := by
    rw [(isZero_zero _).eq_of_tgt e'.hom 0, zero_comp]
  have h₃ : 𝟙 (((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A).X n) = 0 := by
    have := single_f_eq_of_homotopy A n e'.homotopyHomInvId
    rw [h₀] at this
    exact this.symm
  exact hA (((IsZero.iff_id_eq_zero _).2 h₃).of_iso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n A).symm)

end FormalComplexSanity

namespace FormalComplexSanity

open CategoryTheory Limits ZeroObject

/-- The formal sum with one summand in the additive closure of the one-object preadditive
category of the ring `ℤ`. -/
noncomputable def unitSum : Mat_ (SingleObj ℤ) :=
  (Mat_.embedding (SingleObj ℤ)).obj (SingleObj.star ℤ)

/-- The one-term formal sum is not a zero object: its identity matrix has the entry `1`. -/
theorem not_isZero_unitSum : ¬ IsZero unitSum := by
  intro h
  have h₁ : (𝟙 unitSum : unitSum ⟶ unitSum) = 0 := (IsZero.iff_id_eq_zero _).1 h
  have h₂ : (𝟙 unitSum : unitSum ⟶ unitSum) PUnit.unit PUnit.unit = (1 : ℤ) :=
    Mat_.id_apply_self unitSum PUnit.unit
  rw [h₁] at h₂
  have h₃ : (0 : ℤ) = 1 := h₂
  exact absurd h₃ (by decide)

/-- The additive closure of `ℤ` has binary biproducts, as it has all finite ones. -/
local instance matHasBinaryBiproducts : HasBinaryBiproducts (Mat_ (SingleObj ℤ)) :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- The formal complex over the additive closure of `ℤ` that has the one-term formal sum in
degree `0` and zero elsewhere. -/
noncomputable def unitComplex : Kom (Mat_ (SingleObj ℤ)) :=
  ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj unitSum, finiteLength_single unitSum 0⟩

/-- The cone of the identity of `unitComplex`: the one-term formal sum in degrees `-1` and `0`,
with an isomorphism as differential. -/
noncomputable def unitCone : Kom (Mat_ (SingleObj ℤ)) :=
  ⟨CochainComplex.mappingCone (𝟙 unitComplex.obj),
    finiteLength_mappingCone _ unitComplex.property unitComplex.property⟩

/-- Over the additive closure of `ℤ`, the one-term formal sum in a single degree is a formal
complex which is not isomorphic to zero up to homotopy. -/
theorem isEmpty_unitComplex_iso_zero :
    IsEmpty ((KomH.quotient (Mat_ (SingleObj ℤ))).obj unitComplex ≅
      (KomH.quotient (Mat_ (SingleObj ℤ))).obj
        ⟨(0 : CochainComplex (Mat_ (SingleObj ℤ)) ℤ), finiteLength_zero⟩) :=
  isEmpty_single_iso_zero unitSum not_isZero_unitSum 0

/-- The identity of `unitComplex` and its negative have different classes up to homotopy. -/
theorem quotient_map_id_ne_map_neg_id_unitComplex :
    (KomH.quotient (Mat_ (SingleObj ℤ))).map (𝟙 unitComplex) ≠
      (KomH.quotient (Mat_ (SingleObj ℤ))).map
        (ObjectProperty.homMk (-𝟙 unitComplex.obj) : unitComplex ⟶ unitComplex) := by
  rw [Ne, quotient_map_eq_iff]
  rintro ⟨h⟩
  have h₁ := single_f_eq_of_homotopy unitSum 0 h
  have h₂ : (𝟙 unitComplex.obj : unitComplex.obj ⟶ unitComplex.obj).f 0 =
      -(𝟙 unitComplex.obj : unitComplex.obj ⟶ unitComplex.obj).f 0 := h₁
  have e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) unitSum
  have h₃ : (𝟙 unitSum : unitSum ⟶ unitSum) = -𝟙 unitSum := by
    calc (𝟙 unitSum : unitSum ⟶ unitSum) = e.inv ≫ 𝟙 _ ≫ e.hom := by
          rw [Category.id_comp, e.inv_hom_id]
      _ = e.inv ≫ (-𝟙 _) ≫ e.hom := congrArg (fun k => e.inv ≫ k ≫ e.hom) h₂
      _ = -𝟙 unitSum := by
          rw [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, e.inv_hom_id]
  have h₄ : (𝟙 unitSum : unitSum ⟶ unitSum) PUnit.unit PUnit.unit = (1 : ℤ) :=
    Mat_.id_apply_self unitSum PUnit.unit
  have h₅ : (-𝟙 unitSum : unitSum ⟶ unitSum) PUnit.unit PUnit.unit = (-1 : ℤ) :=
    congrArg (fun k : ℤ => -k) h₄
  rw [← h₃, h₄] at h₅
  have h₆ : (1 : ℤ) = -1 := h₅
  exact absurd h₆ (by decide)

/-- The cone of the identity of `unitComplex` is isomorphic to zero up to homotopy, although it
is not a zero complex. -/
theorem nonempty_unitCone_iso_zero :
    Nonempty ((KomH.quotient (Mat_ (SingleObj ℤ))).obj unitCone ≅
      (KomH.quotient (Mat_ (SingleObj ℤ))).obj
        ⟨(0 : CochainComplex (Mat_ (SingleObj ℤ)) ℤ), finiteLength_zero⟩) :=
  nonempty_mappingCone_id_iso_zero unitComplex

/-- Over the additive closure of `ℤ`, the complex with the one-term formal sum in every
non-positive degree is not a formal complex. -/
theorem not_finiteLength_lowerRay_unitSum :
    ¬ finiteLength (Mat_ (SingleObj ℤ)) (lowerRay unitSum) :=
  not_finiteLength_lowerRay unitSum not_isZero_unitSum

/-- Over the additive closure of `ℤ`, the complex with the one-term formal sum in every
non-negative degree is not a formal complex. -/
theorem not_finiteLength_upperRay_unitSum :
    ¬ finiteLength (Mat_ (SingleObj ℤ)) (upperRay unitSum) :=
  not_finiteLength_upperRay unitSum not_isZero_unitSum

/-- No formal complex over the additive closure of `ℤ` has the ray of one-term formal sums as
its underlying complex. -/
theorem kom_complex_ne_lowerRay_unitSum (K : Kom (Mat_ (SingleObj ℤ))) :
    K.complex ≠ lowerRay unitSum :=
  fun h => not_finiteLength_lowerRay_unitSum (h ▸ K.property)

/-- The cone of the identity of `unitComplex` is homotopy equivalent to the zero complex. -/
theorem homotopyEquivalent_unitCone_zero :
    unitCone.HomotopyEquivalent
      ⟨(0 : CochainComplex (Mat_ (SingleObj ℤ)) ℤ), finiteLength_zero⟩ :=
  nonempty_unitCone_iso_zero

/-- The one-term formal sum in a single degree is not homotopy equivalent to the zero
complex. -/
theorem not_homotopyEquivalent_unitComplex_zero :
    ¬ unitComplex.HomotopyEquivalent
      ⟨(0 : CochainComplex (Mat_ (SingleObj ℤ)) ℤ), finiteLength_zero⟩ :=
  fun h => isEmpty_unitComplex_iso_zero.false h.some

/-- **A contractible complex.**  The identity of the cone of the identity of `unitComplex` is
homotopic to the zero map: the homotopy is the identity of the one-term formal sum, from degree
`0` to degree `-1`, and both terms `d ≫ h` and `h ≫ d` are needed. -/
theorem homotopic_id_zero_unitCone :
    Kom.homotopic (Mat_ (SingleObj ℤ)) (𝟙 unitCone)
      (ObjectProperty.homMk (0 : unitCone.obj ⟶ unitCone.obj)) :=
  ⟨CochainComplex.mappingCone.homotopyToZeroOfId unitComplex.obj⟩

/-- The identity of `unitComplex`, a non-zero object in a single degree, is not homotopic to
the zero map: between complexes with zero differentials a homotopy changes nothing. -/
theorem not_homotopic_id_zero_unitComplex :
    ¬ Kom.homotopic (Mat_ (SingleObj ℤ)) (𝟙 unitComplex)
      (ObjectProperty.homMk (0 : unitComplex.obj ⟶ unitComplex.obj)) := by
  rintro ⟨h⟩
  have h₁ := single_f_eq_of_homotopy unitSum 0 h
  have h₂ : (𝟙 unitComplex.obj : unitComplex.obj ⟶ unitComplex.obj).f 0 = 0 := h₁
  exact not_isZero_unitSum (((IsZero.iff_id_eq_zero _).2 h₂).of_iso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) unitSum).symm)

/-- The identity of `unitComplex` is not homotopic to its negative. -/
theorem not_homotopic_id_neg_id_unitComplex :
    ¬ Kom.homotopic (Mat_ (SingleObj ℤ)) (𝟙 unitComplex)
      (ObjectProperty.homMk (-𝟙 unitComplex.obj)) :=
  fun h => quotient_map_id_ne_map_neg_id_unitComplex ((quotient_map_eq_iff _ _).2 h)

/-- Over the additive closure of `ℤ`, every object of `Kom/h` is the class of a formal complex,
a complex of finite length. -/
theorem exists_quotient_obj_eq (X : KomH (Mat_ (SingleObj ℤ))) :
    ∃ K : Kom (Mat_ (SingleObj ℤ)), (KomH.quotient (Mat_ (SingleObj ℤ))).obj K = X :=
  quotient_obj_bijective.2 X

/-- The direct sum of two complexes of finite length has finite length. -/
theorem finiteLength_biprod (K L : CochainComplex (Mat_ (SingleObj ℤ)) ℤ)
    (hK : finiteLength (Mat_ (SingleObj ℤ)) K) (hL : finiteLength (Mat_ (SingleObj ℤ)) L) :
    finiteLength (Mat_ (SingleObj ℤ)) (K ⊞ L) := by
  obtain ⟨a, b, h⟩ := hK
  obtain ⟨a', b', h'⟩ := hL
  refine ⟨min a a', max b b', fun i hi => ?_⟩
  have h₁ : IsZero (K.X i) := h i (by omega)
  have h₂ : IsZero (L.X i) := h' i (by omega)
  refine IsZero.of_iso ?_ (HomologicalComplex.biprodXIso K L i)
  rw [IsZero.iff_id_eq_zero]
  exact biprod.hom_ext _ _ (h₁.eq_of_tgt _ _) (h₂.eq_of_tgt _ _)

/-- The direct sum of `unitComplex` and of the contractible complex `unitCone`: the one-term
formal sum in degree `-1` and two copies of it in degree `0`. -/
noncomputable def unitSumCone : Kom (Mat_ (SingleObj ℤ)) :=
  ⟨unitComplex.obj ⊞ unitCone.obj,
    finiteLength_biprod _ _ unitComplex.property unitCone.property⟩

/-- **A homotopy equivalence that is no isomorphism.**  The one-term complex `unitComplex` is
homotopy equivalent to its direct sum with the contractible complex `unitCone`: the inclusion
and the projection are inverse to each other up to homotopy, although the identity of neither
complex is homotopic to zero. -/
theorem homotopyEquivalent_unitComplex_unitSumCone :
    unitComplex.HomotopyEquivalent unitSumCone := by
  rw [homotopyEquivalent_iff]
  have h₀ : Homotopy (𝟙 unitCone.obj) 0 :=
    CochainComplex.mappingCone.homotopyToZeroOfId unitComplex.obj
  have h₁ : Homotopy (biprod.snd ≫ biprod.inr :
      unitComplex.obj ⊞ unitCone.obj ⟶ unitComplex.obj ⊞ unitCone.obj) 0 :=
    (Homotopy.ofEq (by rw [Category.id_comp])).trans
      (((h₀.compRight biprod.inr).compLeft biprod.snd).trans
        (Homotopy.ofEq (by rw [zero_comp, comp_zero])))
  exact ⟨⟨biprod.inl, biprod.fst, Homotopy.ofEq biprod.inl_fst,
    (Homotopy.ofEq (add_zero _).symm).trans
      (((Homotopy.refl (biprod.fst ≫ biprod.inl)).add h₁.symm).trans
        (Homotopy.ofEq biprod.total))⟩⟩

/-- The complexes `unitComplex` and `unitSumCone` are not isomorphic in `Kom`: in degree `-1`
the first is zero and the second is not. -/
theorem isEmpty_iso_unitComplex_unitSumCone : IsEmpty (unitComplex ≅ unitSumCone) := by
  refine ⟨fun e => ?_⟩
  have h₃ : (e.inv ≫ e.hom).hom.f (-1) = 0 := by
    have : e.inv.hom.f (-1) = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 unitSum (-1)
        (by omega)).eq_of_tgt _ _
    rw [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f, this, zero_comp]
  have h₄ : 𝟙 ((unitComplex.obj ⊞ unitCone.obj).X (-1)) = 0 := by
    have := congrArg (fun k : unitSumCone ⟶ unitSumCone => k.hom.f (-1)) e.inv_hom_id
    exact this.symm.trans h₃
  have h₅ : IsZero (unitComplex.obj.X (-1) ⊞ unitCone.obj.X (-1)) :=
    ((IsZero.iff_id_eq_zero _).2 h₄).of_iso
      (HomologicalComplex.biprodXIso unitComplex.obj unitCone.obj (-1)).symm
  have h₆ : IsZero ((CochainComplex.mappingCone (𝟙 unitComplex.obj)).X (-1)) := by
    rw [IsZero.iff_id_eq_zero]
    change 𝟙 (unitCone.obj.X (-1)) = 0
    have : (biprod.inr : unitCone.obj.X (-1) ⟶ unitComplex.obj.X (-1) ⊞ unitCone.obj.X (-1)) = 0 :=
      h₅.eq_of_tgt _ _
    rw [← biprod.inr_snd (X := unitComplex.obj.X (-1)) (Y := unitCone.obj.X (-1)), this,
      zero_comp]
  have h₇ := ((CochainComplex.mappingCone.isZero_X_iff (𝟙 unitComplex.obj) (-1)).1 h₆).1
  exact not_isZero_unitSum (h₇.of_iso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) unitSum).symm)

/-- The formal complex of a tangle diagram is an object of `Kom` over the additive closure of
the cobordism category.  When the cube of cobordisms commutes, its underlying complex is the
flattened cube of smoothings, and its chain objects vanish outside the degrees from `-n₋` to
`n - n₋`, for a diagram with `n` crossings of which `n₋` are negative. -/
theorem exists_kom_obj_eq_cubeComplex {s : List Bool} (T : OrientedTangleDiagram s)
    (h : IsCommCube T.cubeEdgeMap) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    ∃ K : Kom (Mat_ (Cob3l s.length)),
      K.obj = cubeComplex T.cubeEdgeMap h lo so T.numNegative ∧
        ∀ i : ℤ, i < -(T.numNegative : ℤ) ∨ (T.numCrossings : ℤ) - T.numNegative < i →
          IsZero (K.obj.X i) := by
  refine ⟨bracket T lo so, bracket_obj_of_isCommCube T h lo so, fun i hi => ?_⟩
  rw [bracket_obj_of_isCommCube T h lo so]
  refine isZero_cubeComplex_X T.cubeEdgeMap h lo so T.numNegative i ?_
  rw [Fintype.card_fin]
  exact hi

/-- **Proposition 3.4 of the paper.**  For every oriented tangle diagram `T` two consecutive
differentials of the chain `[[T]]` compose to zero, so that `[[T]]` is a complex: the formal
complex `khovanovBracket T lo so`, an object of `Kom` over the additive closure of `Cob³(∂T)`,
has the flattened cube of smoothings and cobordisms of `T` as its underlying complex. -/
theorem khovanovBracket_obj_eq_cubeComplex {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    (∀ j : ℤ, cubeD T.cubeFreeMap lo so T.numNegative j ≫
        cubeD T.cubeFreeMap lo so T.numNegative (j + 1) = 0) ∧
      ∃ h : IsCommCube T.cubeFreeMap,
        (khovanovBracket T lo so).obj = cubeComplex T.cubeFreeMap h lo so T.numNegative :=
  have h : IsCommCube T.cubeFreeMap := T.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
  ⟨cubeD_comp_cubeD T.cubeFreeMap h lo so T.numNegative, h,
    khovanovBracket_obj_of_isCommCube T h lo so⟩

/-- A smoothing without boundary points is not a zero object of the additive closure of
`Cob³/l(∅)`: its identity cobordism does not vanish modulo the local relations. -/
theorem not_isZero_embedding_cob3l (O : Smoothing 0) :
    ¬ IsZero ((Mat_.embedding (Cob3l 0)).obj (Cob3l.of O)) := by
  intro h
  have h₁ : (Mat_.embedding (Cob3l 0)).map (𝟙 (Cob3l.of O)) =
      (Mat_.embedding (Cob3l 0)).map 0 := by
    rw [CategoryTheory.Functor.map_id, Functor.map_zero]
    exact (IsZero.iff_id_eq_zero _).1 h
  have h₂ : 𝟙 (Cob3l.of O) = 0 := (Mat_.embedding (Cob3l 0)).map_injective h₁
  exact one_ne_zero ((Cob3l.zsmul_id_eq_zero_iff O 1).1 ((one_smul ℤ _).trans h₂))

/-- **An example in `Kob/h(∅)`**, the category `Kom/h(Mat(Cob³/l(∅)))` of the invariance
theorem.  A smoothing without boundary points placed in a single degree is not isomorphic to
the zero complex in `Kob/h(∅)`. -/
theorem isEmpty_kobH_single_iso_zero (O : Smoothing 0) (n : ℤ) :
    IsEmpty ((KomH.quotient (Mat_ (Cob3l 0))).obj
        ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj
          ((Mat_.embedding (Cob3l 0)).obj (Cob3l.of O)), finiteLength_single _ n⟩ ≅
      (KomH.quotient (Mat_ (Cob3l 0))).obj
        ⟨(0 : CochainComplex (Mat_ (Cob3l 0)) ℤ), finiteLength_zero⟩) :=
  isEmpty_single_iso_zero _ (not_isZero_embedding_cob3l O) n

/-- The additive closure of `Cob³/l(∅)` has binary biproducts, as it has all finite ones. -/
local instance kobHasBinaryBiproducts : HasBinaryBiproducts (Mat_ (Cob3l 0)) :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- **An example in `Kob/h(∅)`.**  The cone of the identity of a smoothing without boundary
points placed in a single degree, a complex with that smoothing in two consecutive degrees and
the identity cobordism as differential, is isomorphic to the zero complex in `Kob/h(∅)`, but not
in `Kob(∅)`: it has a chain object that is not zero. -/
theorem kobH_cone_iso_zero_and_not_kob (O : Smoothing 0) (n : ℤ) :
    let K : Kom (Mat_ (Cob3l 0)) :=
      ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj
        ((Mat_.embedding (Cob3l 0)).obj (Cob3l.of O)), finiteLength_single _ n⟩
    let L : Kom (Mat_ (Cob3l 0)) :=
      ⟨CochainComplex.mappingCone (𝟙 K.obj),
        finiteLength_mappingCone (𝟙 K.obj) K.property K.property⟩
    Nonempty ((KomH.quotient (Mat_ (Cob3l 0))).obj L ≅
        (KomH.quotient (Mat_ (Cob3l 0))).obj
          ⟨(0 : CochainComplex (Mat_ (Cob3l 0)) ℤ), finiteLength_zero⟩) ∧
      IsEmpty (L ≅ ⟨(0 : CochainComplex (Mat_ (Cob3l 0)) ℤ), finiteLength_zero⟩) := by
  intro K L
  refine ⟨nonempty_mappingCone_id_iso_zero K, ⟨fun e => ?_⟩⟩
  have e' : L.obj ≅ (0 : CochainComplex (Mat_ (Cob3l 0)) ℤ) :=
    (ObjectProperty.ι _).mapIso e
  have hz : IsZero (L.obj.X n) :=
    ((HomologicalComplex.eval _ (ComplexShape.up ℤ) n).map_isZero (isZero_zero _)).of_iso
      ((HomologicalComplex.eval _ (ComplexShape.up ℤ) n).mapIso e')
  have hz' : IsZero (K.obj.X n) :=
    ((CochainComplex.mappingCone.isZero_X_iff (𝟙 K.obj) n).1 hz).2
  exact not_isZero_embedding_cob3l O
    (hz'.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n _).symm)

end FormalComplexSanity

namespace FormalComplexSanity

open CategoryTheory Limits ZeroObject

universe v u w

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

omit [HasZeroObject C] in
/-- Two chain maps have the same class in `Kom/h(C)` exactly when they are homotopic. -/
theorem sameClass_iff_homotopic {K L : Kom C} (f g : K ⟶ L) :
    Kom.SameClass f g ↔ Nonempty (Homotopy f.hom g.hom) :=
  quotient_map_eq_iff f g

omit [HasZeroObject C] in
/-- Having the same class in `Kom/h(C)` means having the same image under the quotient
functor. -/
theorem sameClass_iff_quotient_map_eq {K L : Kom C} (f g : K ⟶ L) :
    Kom.SameClass f g ↔ (KomH.quotient C).map f = (KomH.quotient C).map g :=
  Iff.rfl

omit [HasZeroObject C] in
/-- Having the same class is compatible with addition of chain maps: the morphisms of
`Kom/h(C)` between two complexes inherit the addition of chain maps. -/
theorem sameClass_add {K L : Kom C} {f f' g g' : K ⟶ L} (h : Kom.SameClass f f')
    (h' : Kom.SameClass g g') :
    Kom.SameClass (ObjectProperty.homMk (f.hom + g.hom) : K ⟶ L)
      (ObjectProperty.homMk (f'.hom + g'.hom)) := by
  rw [sameClass_iff_homotopic] at h h' ⊢
  exact ⟨h.some.add h'.some⟩

/-- The identity of the contractible complex `unitCone` has the class of the zero map. -/
theorem sameClass_id_zero_unitCone :
    Kom.SameClass (𝟙 unitCone) (ObjectProperty.homMk (0 : unitCone.obj ⟶ unitCone.obj)) :=
  (sameClass_iff_homotopic _ _).2 homotopic_id_zero_unitCone

/-- The identity of the one-term formal sum in degree `0` and its negative do not have the same
class: morphisms of `Kom/h` are not taken up to sign. -/
theorem not_sameClass_id_neg_id_unitComplex :
    ¬ Kom.SameClass (𝟙 unitComplex)
      (ObjectProperty.homMk (-𝟙 unitComplex.obj) : unitComplex ⟶ unitComplex) :=
  quotient_map_id_ne_map_neg_id_unitComplex

omit [HasZeroObject C] in
/-- Two formal complexes are homotopy equivalent exactly when there are chain maps `F` and `G`
between them, one in each direction, whose two composites are homotopic to the identities. -/
theorem homotopyEquivalent_iff_exists_homotopic (K L : Kom C) :
    K.HomotopyEquivalent L ↔ ∃ (F : K ⟶ L) (G : L ⟶ K),
      Kom.homotopic C (F ≫ G) (𝟙 K) ∧ Kom.homotopic C (G ≫ F) (𝟙 L) := by
  rw [homotopyEquivalent_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨ObjectProperty.homMk e.hom, ObjectProperty.homMk e.inv, ⟨e.homotopyHomInvId⟩,
      ⟨e.homotopyInvHomId⟩⟩
  · rintro ⟨F, G, ⟨h⟩, ⟨h'⟩⟩
    exact ⟨⟨F.hom, G.hom, h, h'⟩⟩

omit [HasZeroObject C] in
/-- Homotopy equivalence is an equivalence relation on formal complexes. -/
theorem homotopyEquivalent_equivalence :
    Equivalence (Kom.HomotopyEquivalent : Kom C → Kom C → Prop) :=
  ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩

omit [HasZeroObject C] in
/-- **The link with Mathlib's homotopy category.**  `Kom/h(C)` is the homotopy category of
Mathlib, restricted to the complexes of finite length: there is a full and faithful functor from
`Kom/h(C)` to `HomotopyCategory C (ComplexShape.up ℤ)` that sends the class of a formal complex
to the class of its underlying complex and the class of a chain map to its class. -/
theorem exists_fullyFaithful_to_homotopyCategory :
    ∃ F : KomH C ⥤ HomotopyCategory C (ComplexShape.up ℤ), F.Full ∧ F.Faithful ∧
      KomH.quotient C ⋙ F =
        (finiteLength C).ι ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ) := by
  let F : KomH C ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
    CategoryTheory.Quotient.lift (Kom.homotopic C)
      ((finiteLength C).ι ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (fun _ _ f g h => h.elim fun H => HomotopyCategory.eq_of_homotopy f.hom g.hom H)
  have hF : KomH.quotient C ⋙ F =
      (finiteLength C).ι ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ) :=
    CategoryTheory.Quotient.lift_spec _ _ _
  refine ⟨F, ⟨fun {X Y} φ => ?_⟩, ⟨fun {X Y} f g h => ?_⟩, hF⟩
  · obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective φ
    exact ⟨(KomH.quotient C).map (ObjectProperty.homMk f : X.as ⟶ Y.as), rfl⟩
  · obtain ⟨f, rfl⟩ := quotient_map_surjective X.as Y.as f
    obtain ⟨g, rfl⟩ := quotient_map_surjective X.as Y.as g
    have h' : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f.hom =
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g.hom := h
    exact (quotient_map_eq_iff f g).2 ⟨HomotopyCategory.homotopyOfEq _ _ h'⟩

omit [HasZeroObject C] in
/-- **The link with Mathlib's bounded complexes.**  A cochain complex has finite length exactly
when it is strictly supported in the degrees `≥ a` and in the degrees `≤ b`, in the sense of
Mathlib, for some integers `a` and `b`. -/
theorem finiteLength_iff_isStrictlyGE_isStrictlyLE (K : CochainComplex C ℤ) :
    finiteLength C K ↔ ∃ a b : ℤ, K.IsStrictlyGE a ∧ K.IsStrictlyLE b := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, (CochainComplex.isStrictlyGE_iff K a).2 fun i hi => h i (Or.inl hi),
      (CochainComplex.isStrictlyLE_iff K b).2 fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨a, b, fun i hi => hi.elim (fun hi => K.isZero_of_isStrictlyGE a i hi)
      (fun hi => K.isZero_of_isStrictlyLE b i hi)⟩

section Trace

variable {A : Type w} [AddCommGroup A]

omit [HasZeroObject C] in
/-- **Lefschetz numbers are well defined on the morphisms of `Kom/h(C)`** (Proposition 10.4 (1)
of the paper).  For a trace `τ` on `C`, two endomorphisms of a formal complex that have the same
class in `Kom/h(C)` have the same Lefschetz number, the alternating sum of the traces of their
components. -/
theorem lefschetzNumber_eq_of_sameClass (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) {K : Kom C}
    (F G : K ⟶ K) (h : Kom.SameClass F G) :
    lefschetzNumber τ F.hom = lefschetzNumber τ G.hom :=
  Kom.lefschetzNumber_eq_of_quotient_map_eq τ hτ h

omit [HasZeroObject C] in
/-- The Lefschetz number for a trace descends to the endomorphisms of a formal complex in
`Kom/h(C)`: there is a function on these whose value on the class of a chain map is the
Lefschetz number of the chain map. -/
theorem exists_lefschetzNumber_komH (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) (K : Kom C) :
    ∃ ℓ : ((KomH.quotient C).obj K ⟶ (KomH.quotient C).obj K) → A,
      ∀ F : K ⟶ K, ℓ ((KomH.quotient C).map F) = lefschetzNumber τ F.hom :=
  Kom.exists_lefschetz_komH τ hτ K

omit [HasZeroObject C] in
/-- **Euler characteristics are invariants of `Kom/h(C)`** (Proposition 10.4 (2) of the paper).
For a trace `τ` on `C`, two formal complexes that are isomorphic in `Kom/h(C)` have the same
Euler characteristic, the alternating sum of the traces of the identities of their chain
objects. -/
theorem traceEulerChar_eq_of_komH_iso (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) (K L : Kom C)
    (e : (KomH.quotient C).obj K ≅ (KomH.quotient C).obj L) :
    traceEulerChar τ K.obj = traceEulerChar τ L.obj :=
  Kom.traceEulerChar_eq_of_iso τ hτ e

omit [HasZeroObject C] in
/-- Homotopy equivalent formal complexes have the same Euler characteristic for every trace. -/
theorem traceEulerChar_eq_of_homotopyEquivalent (τ : ∀ X : C, (X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f)) {K L : Kom C}
    (h : K.HomotopyEquivalent L) : traceEulerChar τ K.obj = traceEulerChar τ L.obj :=
  h.traceEulerChar_eq τ hτ

end Trace

/-- The trace on the one-object category of the ring `ℤ` that sends an integer to itself. -/
def intTrace (X : SingleObj ℤ) : (X ⟶ X) →+ ℤ := AddMonoidHom.id ℤ

/-- The identity of `ℤ` is a trace on the one-object category of `ℤ`: the ring is
commutative. -/
theorem intTrace_comm {X Y : SingleObj ℤ} (f : X ⟶ Y) (g : Y ⟶ X) :
    intTrace X (f ≫ g) = intTrace Y (g ≫ f) :=
  Int.mul_comm g f

/-- The trace on the additive closure of `ℤ` that sends a square integer matrix to the sum of
its diagonal entries. -/
def matIntTrace (M : Mat_ (SingleObj ℤ)) : (M ⟶ M) →+ ℤ := matTraceHom intTrace M

/-- The sum of the diagonal entries is a trace on the additive closure of `ℤ`. -/
theorem matIntTrace_comm {M N : Mat_ (SingleObj ℤ)} (f : M ⟶ N) (g : N ⟶ M) :
    matIntTrace M (f ≫ g) = matIntTrace N (g ≫ f) :=
  matTraceHom_comm intTrace intTrace_comm f g

/-- The dimension of the one-term formal sum is `1`. -/
theorem matIntTrace_id_unitSum : matIntTrace unitSum (𝟙 unitSum) = 1 := by
  change matTraceHom intTrace unitSum (𝟙 unitSum) = 1
  rw [matTraceHom_id]
  exact Finset.sum_singleton _ _

/-- **A value.**  The Euler characteristic of `unitComplex`, the one-term formal sum in degree
`0`, is `1`. -/
theorem traceEulerChar_unitComplex : traceEulerChar matIntTrace unitComplex.obj = 1 := by
  change traceEulerChar matIntTrace
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj unitSum) = 1
  rw [traceEulerChar_single matIntTrace matIntTrace_comm, matIntTrace_id_unitSum]
  rfl

/-- **A value.**  The Euler characteristic of the one-term formal sum placed in degree `1` is
`-1`: the sign of a term is the parity of its degree. -/
theorem traceEulerChar_single_one :
    traceEulerChar matIntTrace
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 1).obj unitSum) = -1 := by
  rw [traceEulerChar_single matIntTrace matIntTrace_comm, matIntTrace_id_unitSum]
  rfl

/-- **A value.**  The Euler characteristic of the zero complex is `0`. -/
theorem traceEulerChar_zero :
    traceEulerChar matIntTrace (0 : CochainComplex (Mat_ (SingleObj ℤ)) ℤ) = 0 :=
  traceEulerChar_eq_zero_of_homotopy matIntTrace matIntTrace_comm finiteLength_zero
    (Homotopy.ofEq ((isZero_zero _).eq_of_src _ _))

/-- **A value.**  The Euler characteristic of `unitCone`, the complex `ℤ ⟶ ℤ` with the identity
as differential, is `0`: it is isomorphic to the zero complex in `Kom/h`. -/
theorem traceEulerChar_unitCone : traceEulerChar matIntTrace unitCone.obj = 0 :=
  (traceEulerChar_eq_of_komH_iso matIntTrace matIntTrace_comm unitCone _
    nonempty_unitCone_iso_zero.some).trans traceEulerChar_zero

/-- **A value.**  The Euler characteristic of `unitSumCone` is `1`, that of `unitComplex`: the
two complexes are isomorphic in `Kom/h`, although they are not isomorphic in `Kom`. -/
theorem traceEulerChar_unitSumCone : traceEulerChar matIntTrace unitSumCone.obj = 1 :=
  (traceEulerChar_eq_of_homotopyEquivalent matIntTrace matIntTrace_comm
    homotopyEquivalent_unitComplex_unitSumCone).symm.trans traceEulerChar_unitComplex

/-- **The Euler characteristic tells classes of `Kom/h` apart.**  The one-term formal sum in
degree `0` and the same formal sum in degree `1` are not isomorphic in `Kom/h`: their Euler
characteristics are `1` and `-1`. -/
theorem isEmpty_komH_iso_unitComplex_single_one :
    IsEmpty ((KomH.quotient (Mat_ (SingleObj ℤ))).obj unitComplex ≅
      (KomH.quotient (Mat_ (SingleObj ℤ))).obj
        ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) 1).obj unitSum,
          finiteLength_single unitSum 1⟩) := by
  refine ⟨fun e => ?_⟩
  have h := traceEulerChar_eq_of_komH_iso matIntTrace matIntTrace_comm _ _ e
  rw [traceEulerChar_unitComplex] at h
  have h' : (1 : ℤ) = -1 := h.trans traceEulerChar_single_one
  exact absurd h' (by decide)

/-- **The Lefschetz number tells classes of chain maps apart.**  The identity of `unitComplex`
has Lefschetz number `1`, its Euler characteristic, and its negative has Lefschetz number
`-1`. -/
theorem lefschetzNumber_neg_id_unitComplex :
    lefschetzNumber matIntTrace (-𝟙 unitComplex.obj) = -1 := by
  have hK : ∀ i : ℤ, i < 0 ∨ 0 < i → IsZero (unitComplex.obj.X i) :=
    fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 unitSum i (by omega)
  have h1 : traceEulerChar matIntTrace unitComplex.obj = 1 := traceEulerChar_unitComplex
  rw [traceEulerChar_eq_sum matIntTrace hK, Finset.Icc_self, Finset.sum_singleton] at h1
  rw [lefschetzNumber_eq_sum matIntTrace hK, Finset.Icc_self, Finset.sum_singleton,
    HomologicalComplex.neg_f_apply, HomologicalComplex.id_f, map_neg, smul_neg, h1]

/-! ### Categories without a zero object -/

omit [HasZeroObject C] in
/-- **What a zero object is needed for.**  No zero object of `C` is assumed in `Kom C`, and
`Kom C` has an object exactly when `C` has a zero object: a complex of finite length has zero
objects outside a bounded range of degrees, and over a category with a zero object the zero
complex has finite length. -/
theorem nonempty_kom_iff_hasZeroObject : Nonempty (Kom C) ↔ HasZeroObject C := by
  constructor
  · rintro ⟨K⟩
    obtain ⟨a, b, h⟩ := K.property
    exact ⟨⟨K.obj.X (b + 1), h (b + 1) (Or.inr (by omega))⟩⟩
  · intro h
    exact ⟨⟨(0 : CochainComplex C ℤ), finiteLength_zero⟩⟩

/-- **A category with no formal complex.**  The ring `ℤ`, as a preadditive category with one
object, has no zero object: its only object has the non-zero identity `1`.  So there is no formal
complex over it, while its additive closure has the formal complex `unitComplex`. -/
theorem isEmpty_kom_singleObj : IsEmpty (Kom (SingleObj ℤ)) := by
  rw [← not_nonempty_iff, nonempty_kom_iff_hasZeroObject]
  rintro ⟨A, hA⟩
  have h : (1 : ℤ) = 0 := hA.eq_of_src (𝟙 A) 0
  exact absurd h (by decide)

/-- Over the additive closure of `ℤ` there are formal complexes. -/
theorem nonempty_kom_mat : Nonempty (Kom (Mat_ (SingleObj ℤ))) :=
  ⟨unitComplex⟩

end FormalComplexSanity

end BarNatan
