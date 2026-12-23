/-
Tests for the category of complexes of crossingless tangles.
-/
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.TwoStrandProjector
import Canon.FurtherTheorems.FramedTangle.Kom
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.CochainComplexPlus

/-!
# Tests: the category `Kom(n)`

With falling differentials it is Mathlib's category of cochain complexes bounded below, the degrees
being negated; with rising differentials its objects are the cochain complexes bounded above.

Examples are the complexes of tangle diagrams and the projector on two strands, which has a term in
every degree up to `0`.  A complex with a tangle in every degree is not an object.  The morphisms
are all the chain maps, and objects can be stacked.
-/

namespace FurtherTheorems.FramedTangle.KomSanity

open CategoryTheory BarNatan

variable (R : Type) [CommRing R] {c : ComplexShape ℤ}

/-- **Cooper and Krushkal's category**: for falling differentials `Kom` is Mathlib's category of
cochain complexes that are bounded below. -/
noncomputable def equivalencePlus (k : ℕ) :
    Kom R (ComplexShape.down ℤ) k ≌ CochainComplex.Plus (Mat_ (ShiftedDotted R k)) :=
  (ChainComplex.cochainComplexEquivalence _).congrFullSubcategory (by
    ext K
    refine ⟨fun ⟨n, hn⟩ => ⟨-n, fun i hi => ?_⟩, fun ⟨a, ha⟩ =>
      ⟨-a, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => ha (-i) (by omega)⟩⟩
    exact neg_neg i ▸ (CochainComplex.isStrictlyGE_iff _ _).1 hn (-i) (by omega))

/-- The term in degree `i` of the cochain complex is the term in degree `-i`. -/
theorem equivalencePlus_X {k : ℕ} (K : Kom R (ComplexShape.down ℤ) k) (i : ℤ) :
    ((equivalencePlus R k).functor.obj K).obj.X i = K.complex.X (-i) :=
  rfl

/-- For rising differentials the objects are the cochain complexes bounded above. -/
theorem exists_obj_eq_iff {k : ℕ} (K : CochainComplex (Mat_ (ShiftedDotted R k)) ℤ) :
    (∃ L : Kom R (ComplexShape.up ℤ) k, L.complex = K) ↔ ∃ n : ℤ, K.IsStrictlyLE n := by
  refine ⟨?_, fun ⟨n, hn⟩ => ⟨⟨K, n, (K.isStrictlyLE_iff n).1 hn⟩, rfl⟩⟩
  rintro ⟨⟨_, n, hn⟩, rfl⟩
  exact ⟨n, (CochainComplex.isStrictlyLE_iff _ n).2 hn⟩

/-- All chain maps are morphisms. -/
theorem bijective_hom {k : ℕ} (K L : Kom R c k) :
    Function.Bijective fun f : K ⟶ L => (f.hom : K.complex ⟶ L.complex) :=
  (boundedAbove.fullyFaithfulι.homEquiv (X := K) (Y := L)).bijective

/-- The tangle `O` with the shift `m`, in degree `0`. -/
noncomputable def tangle (c : ComplexShape ℤ) {k : ℕ} (O : Smoothing k) (m : ℤ) : Kom R c k :=
  ⟨(HomologicalComplex.single _ c 0).obj ((Mat_.embedding _).obj (ShiftedDotted.of R O m)),
    0, fun _ hi => HomologicalComplex.isZero_single_obj_X c 0 _ _ hi.ne'⟩

/-- **Morphisms have degree `0`**: from `O{m}` to `O'{m'}` they are the combinations of dotted
cobordisms of degree `m - m'`. -/
theorem nonempty_hom_equiv {k : ℕ} (O O' : Smoothing k) (m m' : ℤ) :
    Nonempty ((tangle R c O m ⟶ tangle R c O' m') ≃ Cob3Dotl.homogeneous R O O' (m - m')) :=
  ⟨(boundedAbove.fullyFaithfulι.homEquiv (X := tangle R c O m) (Y := tangle R c O' m')).trans
    ((Functor.FullyFaithful.ofFullyFaithful
      (Mat_.embedding (ShiftedDotted R k) ⋙ HomologicalComplex.single _ c 0)).homEquiv
        (X := ShiftedDotted.of R O m) (Y := ShiftedDotted.of R O' m') |>.symm.trans
    (ShiftedDotted.homEquiv R _ _))⟩

/-- **Tangle diagrams give objects**: the complex of a diagram, with its degrees negated when the
differentials fall. -/
theorem exists_dottedKhovanovComplex {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    (∃ K : Kom R (ComplexShape.up ℤ) s.length, K.complex = (dottedKhovanovComplex R T lo so).obj) ∧
      ∃ K : Kom R (ComplexShape.down ℤ) s.length,
        ∀ i, K.complex.X i = (dottedKhovanovComplex R T lo so).obj.X (-i) := by
  obtain ⟨a, b, h⟩ := (dottedKhovanovComplex R T lo so).property
  exact ⟨⟨⟨_, b, fun i hi => h i (Or.inr hi)⟩, rfl⟩,
    (equivalencePlus R _).inverse.obj
      ⟨_, a, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => h i (Or.inl hi)⟩, fun _ => rfl⟩

/-- **The projector on two strands is an object** with a non-zero term in every degree up to `0`:
the complexes may be infinite. -/
theorem exists_twoStrandProjector [Nontrivial R] :
    ∃ P : Kom R (ComplexShape.down ℤ) (2 + 2), P.complex = twoStrandProjector R ∧
      ∀ i ≤ 0, ¬ Limits.IsZero (P.complex.X i) :=
  ⟨⟨_, (isCategorifiedProjector_twoStrandProjector R).boundedAbove⟩, rfl, fun i hi h =>
    (isEmpty_of_isZero h).false ⟨(-i).toNat, Int.toNat_of_nonneg (by omega)⟩⟩

/-- A tangle in every degree. -/
noncomputable def everywhere (c : ComplexShape ℤ) {k : ℕ} (O : Smoothing k) :
    HomologicalComplex (Mat_ (ShiftedDotted R k)) c where
  X _ := ⟨Unit, fun _ => ShiftedDotted.of R O 0⟩
  d _ _ := 0

/-- **A tangle in every degree is not an object.** -/
theorem isEmpty_everywhere [Nontrivial R] {k : ℕ} (O : Smoothing k) (K : Kom R c k) :
    IsEmpty (K.complex ≅ everywhere R c O) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a, ha⟩ := K.property
  exact (isEmpty_of_isZero ((ha (a + 1) (by omega)).of_iso
    ((HomologicalComplex.eval _ _ (a + 1)).mapIso e).symm)).false ()

/-- **Stacking**: the tensor product of two objects is an object. -/
theorem exists_stackComplex (hc : StepsByOne c) {l m n : ℕ} (K : Kom R c (m + n))
    (L : Kom R c (l + m)) :
    ∃ (M : Kom R c (l + n)) (hK : boundedAbove K.complex) (hL : boundedAbove L.complex),
      M.complex = stackComplex hc K.complex L.complex hK hL :=
  ⟨⟨_, boundedAbove_stackComplex hc K.property L.property⟩, K.property, L.property, rfl⟩

end FurtherTheorems.FramedTangle.KomSanity
