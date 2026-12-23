import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Coherence
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.OnWalkerSurfaces
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Sphere
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core.Sanity
import Canon.Lemmas.ModularFunctor.Counts
import Canon.Lemmas.ModularFunctor.DisjointUnion
import Canon.Lemmas.ModularFunctor.EmptySurface
import Canon.Lemmas.ModularFunctor.Renumber

/-!
# Tests for the axioms of a modular functor

The example throughout is the pre-modular functor `DijkgraafWitten.dwPre n` of the finite gauge
theory with gauge group `ℤ/n`, whose labels are the pairs in `ℤ/n × ℤ/n`; it is built in
`Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction`.

## The empty surface axiom

The axiom says that the space of an empty surface is isomorphic to `ℂ`.  An empty labelled
extended surface exists, so the axiom is not void.  The gauge theory of `ℤ/n` satisfies it.  The
constant functor with value `W` satisfies it exactly when `W` has dimension one: the constant
functor `ℂ` does, the zero functor and the constant functor `ℂ × ℂ` do not.

## The disjoint union axiom

The axiom gives isomorphisms `V(Y₁ ⊔ Y₂) ≅ V(Y₁) ⊗ V(Y₂)`, compatible with the morphisms and
associative.  Under it dimensions multiply, so the space of an empty surface has dimension at
most one, and dimension one as soon as some space is not zero; the isomorphism for `Y ⊔ ∅ = Y`
is then `x ↦ x ⊗ u` for one vector `u` of the empty surface.  The constant functor `ℂ` and the
gauge theory of `ℤ/n` carry the structure; the constant functor `ℂ × ℂ` carries none, by
dimensions, and the rank-one functor twisted by the framing of the empty surfaces carries none,
by compatibility with the morphisms, although its spaces have associative isomorphisms.

## The gluing axiom

Its isomorphisms are compatible with the morphisms, not only associative: in a constant
functor they do not depend on the numbering of the circles of the glued surface.  When a hole is
capped by a disc there is one summand for each label of the seam, so the dimensions add up over
the labels; hence the constant functor `ℂ` has no gluing as soon as there are two labels, and in
the gauge theory of `ℤ/n` the sum for the trivially labelled disc is one.  By associativity
gluing along no circle is the identity.

## The gauge theory of `ℤ/n`

The pre-modular functor `DijkgraafWitten.dwPre n` satisfies the disjoint union axiom, the gluing
axiom, the sphere axiom, the disk axiom and the annulus axiom, its isomorphisms for disjoint
unions are symmetric and commute with those for gluings, and so it is a modular functor; with its
pairings it is a modular functor with duality.

## The sphere axiom and symmetry

An extended sphere without circles exists, so the sphere axiom is not void: the constant functor
with value `W` satisfies it exactly when `W` has dimension one.  The summands of a disjoint union
may be exchanged, so symmetry is asked at every union; it does not follow from naturality and
associativity, as the constant functor `ℂ` shows with its isomorphisms multiplied by
`2 ^ (n(Y₁) c(Y₂))`, for `n` the number of circles and `c` the number of non-trivially labelled
ones.

## The disk axiom

The axiom says that the space of a disk is isomorphic to `ℂ` when its circle carries the trivial
label and is zero otherwise.  Walker's standard disk is a disk, so the axiom is not void.  The
constant functor with value `W` satisfies it exactly when `W` has dimension one and there is
only one label; the gauge theory of `ℤ/3` gives a line for the trivial label and zero for the
label `(1, 0)`.

## The annulus axiom

The axiom says that the space of an annulus with labels `a` and `b` on its two circles is
isomorphic to `ℂ` when `a` is the dual of `b` and is zero otherwise.  Walker's standard annulus
is an annulus, so the axiom is not void.  The constant functor with value `W` satisfies it
exactly when `W` has dimension one and there is only one label; the gauge theory of `ℤ/3`
gives a line for the labels `(1, 1)`, `(2, 2)` and zero for the labels `(1, 1)`, `(1, 1)`.

## The duality axiom

The axiom gives scalars `S(a)` and perfect pairings of `V(Y)` with `V(-Y)`, symmetric,
compatible with the morphisms, multiplicative on disjoint unions and, for a gluing, equal to the
sum over the labellings of the seams of the pairings of the cut surface weighted by the `S(a)`.
Under it `V(Y)` is the dual space of `V(-Y)`, the two have the same dimension, the pairing is
non-degenerate in each argument, and `V(f)` is adjoint to the inverse of `V(f')`.  In the gauge
theory of `ℤ/n` the scalars are all `1 / n`.  Three things that are not dualities: the zero
pairing of a space that is not zero; twice the pairing of the gauge theory of `ℤ/3`, by the
disjoint union clause; its pairing with the scalars `2 S(a)`, by the gluing clause.
Clause (1) is not void, since the identity map of `Y` is a morphism from `-(-Y)` to `Y`; for it
the pairings of `Y` and of `-Y` are the same.  The pairing of the gauge theory of `ℤ/n` is the
pairing of a duality.
-/

namespace PreModularFunctor.BasicSanity

open ModularFunctor.LabelSet DijkgraafWitten
open StandardSurfaceConstruction (Q D_isDisk A_isAnnulus)

section EmptySurface

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

/-- The empty surface axiom in the form `V(∅) ≅ ℂ`: the space of every labelled extended
surface with empty carrier is isomorphic to the complex numbers. -/
theorem emptySurfaceAxiom_iff_nonempty_linearEquiv (V : PreModularFunctor L) :
    V.EmptySurfaceAxiom ↔ ∀ Y : LabeledExtendedSurface L,
      IsEmpty Y.toExtendedSurface.carrier → Nonempty (V.space Y ≃ₗ[ℂ] ℂ) :=
  forall₂_congr fun _ _ => Module.nonempty_linearEquiv_iff_finrank_eq_one.symm.trans
    ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩

/-- The empty surface axiom is not void: a functor that satisfies it has a one-dimensional
space on some labelled extended surface with empty carrier. -/
theorem exists_finrank_space_eq_one_of_emptySurfaceAxiom (V : PreModularFunctor L)
    (h : V.EmptySurfaceAxiom) :
    ∃ Y : LabeledExtendedSurface L,
      IsEmpty Y.toExtendedSurface.carrier ∧ Module.finrank ℂ (V.space Y) = 1 := by
  obtain ⟨Y, hY, -⟩ := exists_labeledExtendedSurface_isEmpty_carrier L
  exact ⟨Y, hY, h Y hY⟩

/-- Under the empty surface axiom, the spaces of any two empty surfaces are isomorphic. -/
theorem nonempty_linearEquiv_of_emptySurfaceAxiom (V : PreModularFunctor L)
    (h : V.EmptySurfaceAxiom) (Y Y' : LabeledExtendedSurface L)
    (hY : IsEmpty Y.toExtendedSurface.carrier) (hY' : IsEmpty Y'.toExtendedSurface.carrier) :
    Nonempty (V.space Y ≃ₗ[ℂ] V.space Y') :=
  ⟨LinearEquiv.ofFinrankEq _ _ ((h Y hY).trans (h Y' hY').symm)⟩

/-- The constant functor with value `W` satisfies the empty surface axiom exactly when `W` is
one-dimensional. -/
theorem const_emptySurfaceAxiom_iff (W : ModuleCat.{0} ℂ) [FiniteDimensional ℂ W] :
    (const L W).EmptySurfaceAxiom ↔ Module.finrank ℂ W = 1 := by
  constructor
  · intro h
    obtain ⟨Y, hY, -⟩ := exists_labeledExtendedSurface_isEmpty_carrier L
    exact h Y hY
  · intro h Y _
    exact h

/-- The constant functor with value `ℂ` satisfies the empty surface axiom. -/
theorem const_complex_emptySurfaceAxiom : (const L (ModuleCat.of ℂ ℂ)).EmptySurfaceAxiom :=
  (const_emptySurfaceAxiom_iff _).mpr (Module.finrank_self ℂ)

/-- The zero functor does not satisfy the empty surface axiom: the space of the empty surface
is `ℂ` and not zero. -/
theorem not_const_punit_emptySurfaceAxiom :
    ¬ (const L (ModuleCat.of ℂ PUnit)).EmptySurfaceAxiom := fun h => by
  have h1 := (const_emptySurfaceAxiom_iff _).mp h
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

/-- The constant functor with the two-dimensional value `ℂ × ℂ` does not satisfy the empty
surface axiom. -/
theorem not_const_prod_emptySurfaceAxiom :
    ¬ (const L (ModuleCat.of ℂ (ℂ × ℂ))).EmptySurfaceAxiom := fun h => by
  have h1 := (const_emptySurfaceAxiom_iff _).mp h
  have h2 : Module.finrank ℂ (ModuleCat.of ℂ (ℂ × ℂ)) = 2 := by
    change Module.finrank ℂ (ℂ × ℂ) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  omega

/-- The gauge theory with gauge group `ℤ/n` satisfies the empty surface axiom. -/
theorem dwPre_emptySurfaceAxiom (n : ℕ) [NeZero n] : (dwPre n).EmptySurfaceAxiom :=
  dwEmptySurface n

end EmptySurface

section GaugeTheory

noncomputable section

variable (n : ℕ) [NeZero n]

/-- The gauge theory with gauge group `ℤ/n` satisfies the disjoint union axiom. -/
def dwDisjointUnionAxiom : (dwPre n).DisjointUnionAxiom where
  iso := dwDuIso n
  iso_naturality := dwDuIso_naturality n
  iso_assoc := dwDuIso_assoc n

/-- The gauge theory with gauge group `ℤ/n` satisfies the gluing axiom. -/
def dwGluingAxiom : (dwPre n).GluingAxiom where
  iso := dwGlIso n
  iso_naturality := dwGlIso_naturality n
  iso_assoc := dwGlIso_assoc n

/-- The gauge theory with gauge group `ℤ/n` satisfies the duality axiom. -/
def dwDualityAxiom : (dwPre n).DualityAxiom (dwDisjointUnionAxiom n) (dwGluingAxiom n) where
  S := dwS n
  pairing := dwPairing n
  pairing_bijective := dwPairing_bijective n
  pairing_reverse := dwPairing_reverse n
  pairing_map := dwPairing_map n
  pairing_disjointUnion := dwPairing_disjointUnion n
  pairing_gluing := dwPairing_gluing n

/-- The gauge theory with gauge group `ℤ/n` satisfies the disk axiom. -/
theorem dwPre_diskAxiom : (dwPre n).DiskAxiom :=
  dwDisk n

/-- The gauge theory with gauge group `ℤ/n` satisfies the annulus axiom. -/
theorem dwPre_annulusAxiom : (dwPre n).AnnulusAxiom :=
  dwAnnulus n

/-- The disjoint union isomorphisms of the gauge theory commute with the flip. -/
theorem dwDisjointUnionAxiom_isSymmetric : (dwDisjointUnionAxiom n).IsSymmetric :=
  fun e he he' x => dwDuIso_symm n e he he' x

/-- In the gauge theory gluing in two summands is gluing in their disjoint union. -/
theorem dwGluingAxiom_isCompatibleWith :
    (dwGluingAxiom n).IsCompatibleWith (dwDisjointUnionAxiom n) :=
  fun e he e₁ he₁ e₂ he₂ eZ hZ eY m m₁ m₂ hY hτ₁ hτ₂ hq x =>
    dwGlIso_dwDuIso n e he e₁ he₁ e₂ he₂ eZ hZ eY m m₁ m₂ hY hτ₁ hτ₂ hq x

/-- The gauge theory gives a line to every sphere without circles. -/
theorem dwPre_sphereAxiom : (dwPre n).SphereAxiom :=
  dwSphere n

/-- The modular functor of the gauge theory with gauge group `ℤ/n`. -/
def dwModularFunctor : ModularFunctor (Lab n) where
  toPreModularFunctor := dwPre n
  disjointUnion := dwDisjointUnionAxiom n
  disjointUnion_symm := dwDisjointUnionAxiom_isSymmetric n
  gluing := dwGluingAxiom n
  gluing_disjointUnion := dwGluingAxiom_isCompatibleWith n
  emptySurface := dwEmptySurface n
  sphere := dwSphere n
  disk := dwDisk n
  annulus := dwAnnulus n

/-- The same modular functor with the pairings of the gauge theory. -/
def dwModularFunctorWithDuality : ModularFunctor.WithDuality (Lab n) where
  toModularFunctor := dwModularFunctor n
  duality := dwDualityAxiom n

end

end GaugeTheory

section DiskAxiom

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

/-- The disk axiom in the form `V(D, a) ≅ ℂ` for the trivial label `a` and `V(D, a) = 0` for
every other label. -/
theorem diskAxiom_iff_nonempty_linearEquiv (V : PreModularFunctor L) :
    V.DiskAxiom ↔ ∀ Y : LabeledExtendedSurface L, Y.toExtendedSurface.IsDisk → ∀ i,
      (Y.label i = one → Nonempty (V.space Y ≃ₗ[ℂ] ℂ)) ∧
        (Y.label i ≠ one → Subsingleton (V.space Y)) :=
  forall₃_congr fun _ _ _ => and_congr
    (imp_congr_right fun _ => Module.nonempty_linearEquiv_iff_finrank_eq_one.symm.trans
      ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩)
    (imp_congr_right fun _ => Module.finrank_zero_iff)

/-- The disk axiom is not void: under it, Walker's standard disk with the trivial label has a
one-dimensional space. -/
theorem finrank_space_standardDisk_one_of_diskAxiom (V : PreModularFunctor L)
    (h : V.DiskAxiom) :
    Module.finrank ℂ (V.space ((Q 0).labeled fun _ => (one : L))) = 1 :=
  (h ((Q 0).labeled fun _ => one) D_isDisk ((Q 0).numbering 0)).1 rfl

/-- Under the disk axiom, Walker's standard disk with a label other than the trivial one has
the zero space. -/
theorem finrank_space_standardDisk_of_ne_one_of_diskAxiom (V : PreModularFunctor L)
    (h : V.DiskAxiom) {a : L} (ha : a ≠ one) :
    Module.finrank ℂ (V.space ((Q 0).labeled fun _ => a)) = 0 :=
  (h ((Q 0).labeled fun _ => a) D_isDisk ((Q 0).numbering 0)).2 ha

/-- The constant functor with value `W` satisfies the disk axiom exactly when `W` is
one-dimensional and the trivial label is the only label. -/
theorem const_diskAxiom_iff (W : ModuleCat.{0} ℂ) [FiniteDimensional ℂ W] :
    (const L W).DiskAxiom ↔ Module.finrank ℂ W = 1 ∧ Subsingleton L := by
  constructor
  · intro h
    have h1 : Module.finrank ℂ W = 1 := finrank_space_standardDisk_one_of_diskAxiom _ h
    refine ⟨h1, ⟨fun a b => ?_⟩⟩
    have key : ∀ c : L, c = one := fun c => by
      by_contra hc
      have h0 : Module.finrank ℂ W = 0 :=
        finrank_space_standardDisk_of_ne_one_of_diskAxiom _ h hc
      omega
    rw [key a, key b]
  · rintro ⟨h1, hs⟩ Y _ i
    exact ⟨fun _ => h1, fun hne => absurd (Subsingleton.elim _ _) hne⟩

/-- With a single label, the constant functor `ℂ` satisfies the disk axiom. -/
theorem const_complex_diskAxiom [Subsingleton L] : (const L (ModuleCat.of ℂ ℂ)).DiskAxiom :=
  (const_diskAxiom_iff _).mpr ⟨Module.finrank_self ℂ, inferInstance⟩

/-- The zero functor does not satisfy the disk axiom: the disk with the trivial label has the
space `ℂ` and not zero. -/
theorem not_const_punit_diskAxiom : ¬ (const L (ModuleCat.of ℂ PUnit)).DiskAxiom := fun h => by
  have h1 := ((const_diskAxiom_iff _).mp h).1
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

/-- With the four labels of `ℤ/2 × ℤ/2`, the constant functor `ℂ` does not satisfy the disk
axiom: the disk with a non-trivial label has the zero space. -/
theorem not_const_complex_diskAxiom_lab_two :
    ¬ (const (Lab 2) (ModuleCat.of ℂ ℂ)).DiskAxiom := fun h => by
  have h1 := ((const_diskAxiom_iff _).mp h).2
  have h2 : ((1, 0) : Lab 2) = (0, 0) := Subsingleton.elim _ _
  revert h2
  decide

/-- The gauge theory of `ℤ/3` on Walker's standard disk: the trivial label gives a line. -/
theorem dwPre_finrank_space_standardDisk_one :
    Module.finrank ℂ ((dwPre 3).space ((Q 0).labeled fun _ => (one : Lab 3))) = 1 :=
  finrank_space_standardDisk_one_of_diskAxiom _ (dwPre_diskAxiom 3)

/-- The gauge theory of `ℤ/3` on Walker's standard disk: the label `(1, 0)` gives zero. -/
theorem dwPre_finrank_space_standardDisk_ne_one :
    Module.finrank ℂ ((dwPre 3).space ((Q 0).labeled fun _ => ((1, 0) : Lab 3))) = 0 :=
  finrank_space_standardDisk_of_ne_one_of_diskAxiom _ (dwPre_diskAxiom 3)
    (by show ((1, 0) : ZMod 3 × ZMod 3) ≠ 0; decide)

end DiskAxiom

section AnnulusAxiom

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

/-- The annulus axiom in the form `V(A, (a, b)) ≅ ℂ` when `a` is the dual of `b` and
`V(A, (a, b)) = 0` otherwise. -/
theorem annulusAxiom_iff_nonempty_linearEquiv (V : PreModularFunctor L) :
    V.AnnulusAxiom ↔ ∀ Y : LabeledExtendedSurface L, Y.toExtendedSurface.IsAnnulus →
      ∀ i j, i ≠ j →
        (Y.label i = dual (Y.label j) → Nonempty (V.space Y ≃ₗ[ℂ] ℂ)) ∧
          (Y.label i ≠ dual (Y.label j) → Subsingleton (V.space Y)) :=
  forall₅_congr fun _ _ _ _ _ => and_congr
    (imp_congr_right fun _ => Module.nonempty_linearEquiv_iff_finrank_eq_one.symm.trans
      ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩)
    (imp_congr_right fun _ => Module.finrank_zero_iff)

/-- The annulus axiom is not void: under it, Walker's standard annulus with the labels `a` and
`b` on its two circles has a one-dimensional space when `a` is the dual of `b`, and the zero
space otherwise. -/
theorem finrank_space_standardAnnulus_of_annulusAxiom (V : PreModularFunctor L)
    (h : V.AnnulusAxiom) (a b : L) :
    (a = dual b → Module.finrank ℂ (V.space ((Q 1).labeled ![a, b])) = 1) ∧
      (a ≠ dual b → Module.finrank ℂ (V.space ((Q 1).labeled ![a, b])) = 0) := by
  have h1 := h ((Q 1).labeled ![a, b]) A_isAnnulus ((Q 1).numbering 0) ((Q 1).numbering 1)
    (fun h => by simpa using (Q 1).numbering.injective h)
  simpa [ModularFunctor.StandardSurface.labeled] using h1

omit [Finite L] in
/-- The two circles of the annulus play the same role: `a` is the dual of `b` exactly when `b`
is the dual of `a`. -/
theorem eq_dual_comm (a b : L) : a = dual b ↔ b = dual a :=
  ⟨fun h => by rw [h, dual_dual], fun h => by rw [h, dual_dual]⟩

/-- The constant functor with value `W` satisfies the annulus axiom exactly when `W` is
one-dimensional and there is only one label. -/
theorem const_annulusAxiom_iff (W : ModuleCat.{0} ℂ) [FiniteDimensional ℂ W] :
    (const L W).AnnulusAxiom ↔ Module.finrank ℂ W = 1 ∧ Subsingleton L := by
  constructor
  · intro h
    have h1 : Module.finrank ℂ W = 1 :=
      (finrank_space_standardAnnulus_of_annulusAxiom _ h (dual one) one).1 rfl
    refine ⟨h1, ⟨fun a b => ?_⟩⟩
    have key : ∀ c : L, c = dual one := fun c => by
      by_contra hc
      have h0 : Module.finrank ℂ W = 0 :=
        (finrank_space_standardAnnulus_of_annulusAxiom _ h c one).2 hc
      omega
    rw [key a, key b]
  · rintro ⟨h1, hs⟩ Y _ i j _
    exact ⟨fun _ => h1, fun hne => absurd (Subsingleton.elim _ _) hne⟩

/-- With a single label, the constant functor `ℂ` satisfies the annulus axiom. -/
theorem const_complex_annulusAxiom [Subsingleton L] :
    (const L (ModuleCat.of ℂ ℂ)).AnnulusAxiom :=
  (const_annulusAxiom_iff _).mpr ⟨Module.finrank_self ℂ, inferInstance⟩

/-- The zero functor does not satisfy the annulus axiom. -/
theorem not_const_punit_annulusAxiom : ¬ (const L (ModuleCat.of ℂ PUnit)).AnnulusAxiom :=
  fun h => by
    have h1 := ((const_annulusAxiom_iff _).mp h).1
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1

/-- With the four labels of `ℤ/2 × ℤ/2`, the constant functor `ℂ` does not satisfy the annulus
axiom: an annulus whose labels are not dual to each other has the zero space. -/
theorem not_const_complex_annulusAxiom_lab_two :
    ¬ (const (Lab 2) (ModuleCat.of ℂ ℂ)).AnnulusAxiom := fun h => by
  have h1 := ((const_annulusAxiom_iff _).mp h).2
  have h2 : ((1, 0) : Lab 2) = (0, 0) := Subsingleton.elim _ _
  revert h2
  decide

/-- The gauge theory of `ℤ/3` on Walker's standard annulus: the labels `(1, 1)` and its dual
`(2, 2)` give a line. -/
theorem dwPre_finrank_space_standardAnnulus_dual :
    Module.finrank ℂ ((dwPre 3).space ((Q 1).labeled ![((1, 1) : Lab 3), (2, 2)])) = 1 :=
  (finrank_space_standardAnnulus_of_annulusAxiom _ (dwPre_annulusAxiom 3) _ _).1
    (by show ((1, 1) : ZMod 3 × ZMod 3) = -(2, 2); decide)

/-- The gauge theory of `ℤ/3` on Walker's standard annulus: the label `(1, 1)` on both circles
gives zero, since `(1, 1)` is not its own dual. -/
theorem dwPre_finrank_space_standardAnnulus_same :
    Module.finrank ℂ ((dwPre 3).space ((Q 1).labeled ![((1, 1) : Lab 3), (1, 1)])) = 0 :=
  (finrank_space_standardAnnulus_of_annulusAxiom _ (dwPre_annulusAxiom 3) _ _).2
    (by show ((1, 1) : ZMod 3 × ZMod 3) ≠ -(1, 1); decide)

end AnnulusAxiom

section DisjointUnion

open scoped TensorProduct

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

/-- The homeomorphism of a space with its disjoint union with an empty space. -/
def inlHomeomorph (X E : Type) [TopologicalSpace X] [TopologicalSpace E] [IsEmpty E] :
    X ≃ₜ X ⊕ E :=
  (Homeomorph.sumEmpty X E).symm

omit [Finite L] in
/-- `Y ⊔ ∅ = Y`: a labelled extended surface is the disjoint union of itself and an empty
one. -/
theorem isDisjointUnionVia_inlHomeomorph (Y E : LabeledExtendedSurface L)
    [IsEmpty E.toExtendedSurface.carrier] :
    Y.IsDisjointUnionVia E Y (inlHomeomorph _ _) :=
  isDisjointUnionVia_of_isEmpty_right Y E _ fun _ => rfl

/-- Property (i): under the disjoint union axiom the dimensions multiply,
`dim V(Y₁ ⊔ Y₂) = dim V(Y₁) · dim V(Y₂)`. -/
theorem finrank_space_of_isDisjointUnionVia (V : PreModularFunctor L)
    (D : V.DisjointUnionAxiom) {Y₁ Y₂ Z : LabeledExtendedSurface L}
    (e : Z.toExtendedSurface.carrier ≃ₜ
      Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier)
    (he : Y₁.IsDisjointUnionVia Y₂ Z e) :
    Module.finrank ℂ (V.space Z) =
      Module.finrank ℂ (V.space Y₁) * Module.finrank ℂ (V.space Y₂) := by
  rw [(D.iso e he).finrank_eq, Module.finrank_tensorProduct]

/-- Under the disjoint union axiom the space of an empty surface has dimension at most one,
since `∅ ⊔ ∅ = ∅`. -/
theorem finrank_space_le_one_of_isEmpty (V : PreModularFunctor L) (D : V.DisjointUnionAxiom)
    (E : LabeledExtendedSurface L) [IsEmpty E.toExtendedSurface.carrier] :
    Module.finrank ℂ (V.space E) ≤ 1 := by
  have h := finrank_space_of_isDisjointUnionVia V D _ (isDisjointUnionVia_inlHomeomorph E E)
  by_contra hlt
  have h2 : 2 ≤ Module.finrank ℂ (V.space E) := by omega
  nlinarith

/-- Under the disjoint union axiom the space of an empty surface is a line as soon as the space
of some surface is not zero, since `Y ⊔ ∅ = Y`. -/
theorem finrank_space_eq_one_of_isEmpty (V : PreModularFunctor L) (D : V.DisjointUnionAxiom)
    (E : LabeledExtendedSurface L) [IsEmpty E.toExtendedSurface.carrier]
    (Y : LabeledExtendedSurface L) (hY : Module.finrank ℂ (V.space Y) ≠ 0) :
    Module.finrank ℂ (V.space E) = 1 := by
  have h := finrank_space_of_isDisjointUnionVia V D _ (isDisjointUnionVia_inlHomeomorph Y E)
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hY) (by rw [mul_one, ← h])

/-- The constant functor `ℂ` carries the structure of the disjoint union axiom, with the
canonical isomorphisms `ℂ ≅ ℂ ⊗ ℂ`. -/
def constDisjointUnionAxiom : (const L (ModuleCat.of ℂ ℂ)).DisjointUnionAxiom where
  iso _ _ := (TensorProduct.lid ℂ ℂ).symm
  iso_naturality _ _ _ _ _ _ _ _ _ _ := rfl
  iso_assoc _ _ _ _ _ _ _ _ _ _ := rfl

/-- A constant functor that carries the structure of the disjoint union axiom has a value of
dimension at most one. -/
theorem finrank_le_one_of_const_disjointUnionAxiom (W : ModuleCat.{0} ℂ) [FiniteDimensional ℂ W]
    (D : (const L W).DisjointUnionAxiom) : Module.finrank ℂ W ≤ 1 := by
  obtain ⟨E, hE, _⟩ := exists_labeledExtendedSurface_isEmpty_carrier L
  exact finrank_space_le_one_of_isEmpty _ D E

/-- Something that fails it: the constant functor `ℂ × ℂ` carries no structure of the disjoint
union axiom, since `ℂ × ℂ` is not isomorphic to its tensor square. -/
theorem isEmpty_const_prod_disjointUnionAxiom :
    IsEmpty (const L (ModuleCat.of ℂ (ℂ × ℂ))).DisjointUnionAxiom :=
  ⟨fun D => by
    have h := finrank_le_one_of_const_disjointUnionAxiom _ D
    have h2 : Module.finrank ℂ (ModuleCat.of ℂ (ℂ × ℂ)) = 2 := by
      show Module.finrank ℂ (ℂ × ℂ) = 2
      simp
    omega⟩

omit [Finite L] in
/-- Walker's standard disk is not empty. -/
theorem nonempty_carrier_standardDisk (a : L) :
    Nonempty ((Q 0).labeled fun _ => a).toExtendedSurface.carrier :=
  let ⟨t⟩ := nonempty_stdPLCircle
  ⟨((Q 0).labeled fun _ => a).toExtendedSurface.param ((Q 0).numbering 0) t⟩

/-- Property (ii), compatibility with the morphisms: the rank-one functor on which the
morphisms of the empty surfaces act by the powers `q ^ n` of their framing, `q ≠ 1`, and all
other morphisms by the identity carries no structure of the disjoint union axiom, although its
spaces `ℂ` have the associative isomorphisms `ℂ ≅ ℂ ⊗ ℂ`.  On the disk `Y = Y ⊔ ∅` the identity
with framing `1` is the union of the identity of `Y` with the identity of `∅` with framing `1`;
the first acts by `1` and the union by `1 ⊗ q`. -/
theorem isEmpty_framingTwist_disjointUnionAxiom (q : ℂˣ) (hq : q ≠ 1) :
    IsEmpty (framingTwist L q).DisjointUnionAxiom :=
  ⟨fun D => by
    obtain ⟨E, hE, _⟩ := exists_labeledExtendedSurface_isEmpty_carrier L
    obtain ⟨Y, hY⟩ : ∃ Y : LabeledExtendedSurface L, Nonempty Y.toExtendedSurface.carrier :=
      ⟨_, nonempty_carrier_standardDisk one⟩
    have hYE := isDisjointUnionVia_inlHomeomorph Y E
    have key : ∀ y, TensorProduct.map (LinearEquiv.refl ℂ ℂ).toLinearMap
        (LinearEquiv.smulOfUnit (q ^ (1 : ℤ)) : ℂ ≃ₗ[ℂ] ℂ).toLinearMap y = (q : ℂ) • y := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [TensorProduct.map_tmul]
        show a ⊗ₜ[ℂ] ((q ^ (1 : ℤ) : ℂˣ) • b) = (q : ℂ) • (a ⊗ₜ[ℂ] b)
        rw [zpow_one, Units.smul_def, TensorProduct.tmul_smul]
      | add y z hy hz => rw [map_add, hy, hz, smul_add]
    have h1 : ∀ x, D.iso _ hYE x = (q : ℂ) • D.iso _ hYE x := fun x => by
      have h := D.iso_naturality _ hYE _ hYE (shift Y 0) (shift E 1) (shift Y 1)
        ⟨ExtendedSurface.Homeo.refl _, ExtendedSurface.Homeo.refl _,
          ExtendedSurface.Homeo.refl _, rfl, rfl, rfl, fun _ => rfl⟩ rfl x
      rw [framingTwist_map_of_nonempty, framingTwist_map_of_nonempty,
        framingTwist_map_of_isEmpty] at h
      exact h.trans (key _)
    have h2 : ((1 : ℂ) - q) • D.iso _ hYE (1 : ℂ) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact h1 _
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hq (Units.ext (sub_eq_zero.1 h3).symm)
    · exact (one_ne_zero : (1 : ℂ) ≠ 0) ((LinearEquiv.map_eq_zero_iff _).1 h3)⟩

/-- Property (iii), associativity, in the form of a unit law: under the disjoint union axiom
the empty surface `E` has a vector `u` such that, for every `Y`, the isomorphism of
`Y = Y ⊔ E` is `x ↦ x ⊗ u`.  It follows from associativity for `Y ⊔ E ⊔ E`. -/
theorem exists_iso_inlHomeomorph_eq_tmul (V : PreModularFunctor L) (D : V.DisjointUnionAxiom)
    (E : LabeledExtendedSurface L) [IsEmpty E.toExtendedSurface.carrier] :
    ∃ u : V.space E, ∀ (Y : LabeledExtendedSurface L) (x : V.space Y),
      D.iso _ (isDisjointUnionVia_inlHomeomorph Y E) x = x ⊗ₜ[ℂ] u := by
  have hd := finrank_space_le_one_of_isEmpty V D E
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with h0 | h1
  · refine ⟨0, fun Y x => ?_⟩
    have : Subsingleton (V.space Y ⊗[ℂ] V.space E) := by
      apply (Module.finrank_zero_iff (R := ℂ)).1
      rw [Module.finrank_tensorProduct, h0, mul_zero]
    exact Subsingleton.elim _ _
  · obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 h1
    have hvv : ∀ t : V.space E ⊗[ℂ] V.space E, ∃ a : ℂ, t = a • (v ⊗ₜ[ℂ] v) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, (zero_smul _ _).symm⟩
      | tmul x y =>
        obtain ⟨c, rfl⟩ := hspan x
        obtain ⟨c', rfl⟩ := hspan y
        exact ⟨c * c', by rw [TensorProduct.smul_tmul_smul]⟩
      | add s t hs ht =>
        obtain ⟨a, rfl⟩ := hs
        obtain ⟨b, rfl⟩ := ht
        exact ⟨a + b, (add_smul _ _ _).symm⟩
    obtain ⟨a, ha⟩ := hvv (D.iso _ (isDisjointUnionVia_inlHomeomorph E E) v)
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : V.space E →ₗ[ℂ] ℂ, ℓ v = 1 := by
      obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ (V.space E), φ v ≠ 0 := by
        by_contra hcon
        exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 fun φ =>
          by_contra fun h => hcon ⟨φ, h⟩)
      exact ⟨(φ v)⁻¹ • φ, by simp [hφ]⟩
    refine ⟨a • v, fun Y x => ?_⟩
    have h1 := D.iso_assoc _ (isDisjointUnionVia_inlHomeomorph Y E) _
      (isDisjointUnionVia_inlHomeomorph E E) _ (isDisjointUnionVia_inlHomeomorph Y E) _
      (isDisjointUnionVia_inlHomeomorph Y E) (fun w => rfl)
      ((D.iso _ (isDisjointUnionVia_inlHomeomorph Y E)).symm (x ⊗ₜ[ℂ] v))
    rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, TensorProduct.map_tmul] at h1
    simp only [LinearMap.id_coe, id_eq, LinearEquiv.coe_coe, ha] at h1
    have h2 := congrArg (fun t => TensorProduct.rid ℂ _ (TensorProduct.map LinearMap.id ℓ
      ((TensorProduct.assoc ℂ _ _ _).symm t))) h1
    simp only [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      TensorProduct.rid_tmul, TensorProduct.tmul_smul, map_smul,
      TensorProduct.assoc_symm_tmul] at h2
    rw [hℓ, one_smul, one_smul] at h2
    rw [h2, TensorProduct.tmul_smul]

/-- The gauge theory with gauge group `ℤ/n` carries the structure of the disjoint union
axiom. -/
theorem nonempty_dwPre_disjointUnionAxiom (n : ℕ) [NeZero n] :
    Nonempty (dwPre n).DisjointUnionAxiom :=
  ⟨dwDisjointUnionAxiom n⟩

end DisjointUnion

section Duality

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

/-- The duality axiom makes `V(Y)` the dual space of `V(-Y)`. -/
theorem nonempty_linearEquiv_dual_of_dualityAxiom (V : PreModularFunctor L)
    {du : V.DisjointUnionAxiom} {gl : V.GluingAxiom} (D : V.DualityAxiom du gl)
    (Y : LabeledExtendedSurface L) :
    Nonempty (V.space Y ≃ₗ[ℂ] Module.Dual ℂ (V.space Y.reverse)) :=
  ⟨LinearEquiv.ofBijective (D.pairing Y) (D.pairing_bijective Y)⟩

/-- Under the duality axiom a surface and its reverse have spaces of the same dimension. -/
theorem finrank_space_reverse_of_dualityAxiom (V : PreModularFunctor L)
    {du : V.DisjointUnionAxiom} {gl : V.GluingAxiom} (D : V.DualityAxiom du gl)
    (Y : LabeledExtendedSurface L) :
    Module.finrank ℂ (V.space Y.reverse) = Module.finrank ℂ (V.space Y) := by
  rw [(LinearEquiv.ofBijective (D.pairing Y) (D.pairing_bijective Y)).finrank_eq]
  exact (Subspace.dual_finrank_eq).symm

/-- The pairing of the duality axiom is non-degenerate in its first argument. -/
theorem pairing_eq_zero_iff_of_dualityAxiom (V : PreModularFunctor L)
    {du : V.DisjointUnionAxiom} {gl : V.GluingAxiom} (D : V.DualityAxiom du gl)
    (Y : LabeledExtendedSurface L) (x : V.space Y) :
    (∀ y, D.pairing Y x y = 0) ↔ x = 0 := by
  constructor
  · intro h
    exact (D.pairing_bijective Y).1 ((LinearMap.ext h).trans (map_zero _).symm)
  · rintro rfl y
    simp

/-- The pairing of the duality axiom is non-degenerate in its second argument. -/
theorem pairing_right_eq_zero_iff_of_dualityAxiom (V : PreModularFunctor L)
    {du : V.DisjointUnionAxiom} {gl : V.GluingAxiom} (D : V.DualityAxiom du gl)
    (Y : LabeledExtendedSurface L) (y : V.space Y.reverse) :
    (∀ x, D.pairing Y x y = 0) ↔ y = 0 := by
  constructor
  · intro h
    refine (Module.forall_dual_apply_eq_zero_iff ℂ y).1 fun φ => ?_
    obtain ⟨x, rfl⟩ := (D.pairing_bijective Y).2 φ
    exact h x
  · rintro rfl x
    simp

/-- The pairing of a space that is not zero is not zero, so the zero pairing is no duality. -/
theorem exists_pairing_ne_zero_of_dualityAxiom (V : PreModularFunctor L)
    {du : V.DisjointUnionAxiom} {gl : V.GluingAxiom} (D : V.DualityAxiom du gl)
    (Y : LabeledExtendedSurface L) (h : Module.finrank ℂ (V.space Y) ≠ 0) :
    ∃ x y, D.pairing Y x y ≠ 0 := by
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero h)
  by_contra hc
  push Not at hc
  exact hv ((pairing_eq_zero_iff_of_dualityAxiom V D Y v).1 (hc v))

/-- Clause (2) read as an adjunction: when `f` and `f'` have the same underlying map and
opposite framings, pairing with `V(f) x` is pairing `x` with the inverse of `V(f')`. -/
theorem pairing_map_symm_of_dualityAxiom (V : PreModularFunctor L)
    {du : V.DisjointUnionAxiom} {gl : V.GluingAxiom} (D : V.DualityAxiom du gl)
    {Y₁ Y₂ : LabeledExtendedSurface L} (f : Y₁.Hom Y₂) (f' : Y₁.reverse.Hom Y₂.reverse)
    (hf : ∃ h h', (Quot.mk _ h : ExtendedSurface.MappingClass _ _) =
        f.toExtendedMorphism.mappingClass ∧
      (Quot.mk _ h' : ExtendedSurface.MappingClass _ _) = f'.toExtendedMorphism.mappingClass ∧
      ∀ z, ExtendedSurface.Homeo.toHomeomorph h z = ExtendedSurface.Homeo.toHomeomorph h' z)
    (hn : f'.toExtendedMorphism.framing = -f.toExtendedMorphism.framing)
    (x : V.space Y₁) (y : V.space Y₂.reverse) :
    D.pairing Y₂ (V.map f x) y = D.pairing Y₁ x ((V.map f').symm y) := by
  have h := D.pairing_map f f' hf hn x ((V.map f').symm y)
  rwa [LinearEquiv.apply_symm_apply] at h

/-- The scalars of the duality of the gauge theory of `ℤ/n` are all `1 / n`. -/
theorem dwDualityAxiom_S (n : ℕ) [NeZero n] (a : Lab n) :
    ((dwDualityAxiom n).S a : ℂ) = (n : ℂ)⁻¹ :=
  rfl

/-- In the gauge theory of `ℤ/n` a label and its dual have the same scalar. -/
theorem dwDualityAxiom_S_dual (n : ℕ) [NeZero n] (a : Lab n) :
    (dwDualityAxiom n).S (dual a) = (dwDualityAxiom n).S a :=
  rfl

open DijkgraafWitten.OnWalkerSurfaces in
/-- The gluing clause ties the scalars `S(a)` to the pairing: the gauge theory of `ℤ/3` has no
duality with its own pairing and the scalars `2 S(a)`.  Gluing Walker's disk onto his annulus
writes a pairing that is not zero as the sum over the labels `a` of `S(a)` times one and the
same number, which doubling the scalars would double. -/
theorem not_exists_dualityAxiom_dwPairing_two_mul_dwS :
    ¬ ∃ D : (dwPre 3).DualityAxiom (dwDisjointUnionAxiom 3) (dwGluingAxiom 3),
      D.pairing = dwPairing 3 ∧ ∀ a, (D.S a : ℂ) = 2 * (dwS 3 a : ℂ) := by
  rintro ⟨D, hp, hS⟩
  have hp' : D.pairing = (dwDualityAxiom 3).pairing := hp
  have hS' : ∀ a, (D.S a : ℂ) = 2 * ((dwDualityAxiom 3).S a : ℂ) := hS
  have hC := capC 0
  obtain ⟨α, β, hαβ⟩ := exists_pairing_ne_zero_of_dualityAxiom _ (dwDualityAxiom 3)
    ((Q 0).labeled fun _ => (one : Lab 3)) (by rw [disk_one 3]; exact one_ne_zero)
  have h1 := D.pairing_gluing (Z := (Q 0).labeled fun _ => (one : Lab 3)) (Cap 0).gluing
    (Cap 0).isGluingVia
    (DijkgraafWitten.Reversal.isGluingVia_reverse _ _ _ _ (Cap 0).isGluingVia)
    {(Cap 0).last} hC.1 hC.2 α β
  have h2 := (dwDualityAxiom 3).pairing_gluing (Z := (Q 0).labeled fun _ => (one : Lab 3))
    (Cap 0).gluing (Cap 0).isGluingVia
    (DijkgraafWitten.Reversal.isGluingVia_reverse _ _ _ _ (Cap 0).isGluingVia)
    {(Cap 0).last} hC.1 hC.2 α β
  rw [hp'] at h1
  simp only [finprod_mem_singleton, hS', mul_assoc] at h1
  simp only [finprod_mem_singleton] at h2
  rw [← mul_finsum, ← h2] at h1
  exact hαβ (by linear_combination (-1 : ℂ) * h1)

open DijkgraafWitten.OnWalkerSurfaces in
/-- The disjoint union clause fixes the scale of the pairing: the gauge theory of `ℤ/3` has no
duality whose pairing is twice its own.  On the disjoint union of Walker's annulus and disk
such a pairing would be twice the product of the pairings of the pieces, and the clause makes
it four times that product. -/
theorem not_exists_dualityAxiom_two_smul_dwPairing :
    ¬ ∃ D : (dwPre 3).DualityAxiom (dwDisjointUnionAxiom 3) (dwGluingAxiom 3),
      ∀ Y, D.pairing Y = (2 : ℂ) • dwPairing 3 Y := by
  rintro ⟨D, hp⟩
  have hA : Module.finrank ℂ
      ((dwPre 3).space ((Q (0 + 1)).labeled fun _ => (one : Lab 3))) = 1 := by
    have h := (annulus_dim 3 one one).1 dual_one.symm
    have e : (![one, one] : Fin 2 → Lab 3) = fun _ => one := by
      funext j; fin_cases j <;> rfl
    rw [e] at h; exact h
  obtain ⟨α₁, β₁, h₁⟩ := exists_pairing_ne_zero_of_dualityAxiom _ (dwDualityAxiom 3)
    ((Q (0 + 1)).labeled fun _ => (one : Lab 3)) (by rw [hA]; exact one_ne_zero)
  obtain ⟨α₂, β₂, h₂⟩ := exists_pairing_ne_zero_of_dualityAxiom _ (dwDualityAxiom 3)
    ((Q 0).labeled fun _ => (one : Lab 3)) (by rw [disk_one 3]; exact one_ne_zero)
  have he' : LabeledExtendedSurface.IsDisjointUnionVia
      ((Q (0 + 1)).labeled fun _ => (one : Lab 3)).reverse
      ((Q 0).labeled fun _ => (one : Lab 3)).reverse
      (⟨(Cap 0).surface, fun _ => one⟩ : LabeledExtendedSurface (Lab 3)).reverse
      (Cap 0).disjointUnion :=
    DijkgraafWitten.Reversal.isDisjointUnionVia_reverse _ _ _ _ _ (Cap 0).isDisjointUnionVia
  have k1 := D.pairing_disjointUnion
    (Y₁ := (Q (0 + 1)).labeled fun _ => (one : Lab 3))
    (Y₂ := (Q 0).labeled fun _ => (one : Lab 3))
    (Z := ⟨(Cap 0).surface, fun _ => one⟩)
    (Cap 0).disjointUnion (Cap 0).isDisjointUnionVia he' α₁ α₂ β₁ β₂
  have k2 := (dwDualityAxiom 3).pairing_disjointUnion
    (Y₁ := (Q (0 + 1)).labeled fun _ => (one : Lab 3))
    (Y₂ := (Q 0).labeled fun _ => (one : Lab 3))
    (Z := ⟨(Cap 0).surface, fun _ => one⟩)
    (Cap 0).disjointUnion (Cap 0).isDisjointUnionVia he' α₁ α₂ β₁ β₂
  have hp' : ∀ Y, D.pairing Y = (2 : ℂ) • (dwDualityAxiom 3).pairing Y := hp
  simp only [hp', LinearMap.smul_apply, smul_eq_mul] at k1
  exact mul_ne_zero h₁ h₂ (by linear_combination (-1 / 2 : ℂ) * k1 + k2)

/-- Clause (1) is not void: the identity map of `Y` is a morphism from `-(-Y)` to `Y` of framing
zero, and for it the pairing of `Y` and the pairing of `-Y` are one and the same pairing. -/
theorem exists_hom_pairing_eq_pairing_reverse_of_dualityAxiom (V : PreModularFunctor L)
    {du : V.DisjointUnionAxiom} {gl : V.GluingAxiom} (D : V.DualityAxiom du gl)
    (Y : LabeledExtendedSurface L) :
    ∃ r : Y.reverse.reverse.Hom Y,
      (∃ h, (Quot.mk _ h : ExtendedSurface.MappingClass _ _) =
          r.toExtendedMorphism.mappingClass ∧
        ∀ z, ExtendedSurface.Homeo.toHomeomorph h z = z) ∧
      r.toExtendedMorphism.framing = 0 ∧
      ∀ x y, D.pairing Y x y = D.pairing Y.reverse y ((V.map r).symm x) :=
  ⟨Reversal.revRevHom Y, ⟨Reversal.revRevHomeo _, rfl, fun _ => rfl⟩, rfl,
    D.pairing_reverse Y _ ⟨Reversal.revRevHomeo _, rfl, fun _ => rfl⟩ rfl⟩

/-- The pairing of the gauge theory of `ℤ/n` is the pairing of a duality. -/
theorem exists_dualityAxiom_pairing_eq_dwPairing (n : ℕ) [NeZero n] :
    ∃ D : (dwPre n).DualityAxiom (dwDisjointUnionAxiom n) (dwGluingAxiom n),
      D.pairing = dwPairing n :=
  ⟨dwDualityAxiom n, rfl⟩

end Duality

section Gluing

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

/-- The gluing axiom is compatible with the morphisms: in a constant functor the isomorphism
of a gluing does not change when the circles of the glued surface are renumbered, since the
identity map is then a morphism lying over the identity of the cut surface.  Isomorphisms that
are only associative need not have this property: they may be multiplied by `c(Z) / c(Y)` for
any function `c` of the surfaces. -/
theorem gluingAxiom_iso_renumber (W : ModuleCat.{0} ℂ) [FiniteDimensional ℂ W]
    (gl : (const L W).GluingAxiom) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    (Z : ExtendedSurface) (l : Z.boundaryIndex → L) (σ : Equiv.Perm Z.boundaryIndex)
    (e : Z.carrier ≃ₜ Y.GluedSpace τ) (he : Y.IsGluingVia τ Z e)
    (he' : Y.IsGluingVia τ (Z.renumber σ) e) (m : Y.GluingLabelings τ ⟨Z, l⟩ e)
    (m' : Y.GluingLabelings τ ⟨Z.renumber σ, l ∘ σ⟩ e) (hm : m'.1 = m.1) (x : W) :
    gl.iso (Z := ⟨Z.renumber σ, l ∘ σ⟩) e he' x m' = gl.iso (Z := ⟨Z, l⟩) e he x m :=
  gl.iso_naturality (Z := ⟨Z, l⟩) (Z' := ⟨Z.renumber σ, l ∘ σ⟩) e he e he'
    ⟨⟨Quot.mk _ (Z.renumberHomeo σ), 0⟩, Z.renumberHomeo σ, rfl, fun i =>
      ⟨σ.symm i, fun t => (congrArg (fun j => Z.param j t) (σ.apply_symm_apply i)).symm,
        congrArg l (σ.apply_symm_apply i)⟩⟩
    m m' ⟨⟨Quot.mk _ (ExtendedSurface.Homeo.refl _), 0⟩, ExtendedSurface.Homeo.refl _, rfl,
      fun i => ⟨i, fun _ => rfl, congrFun hm i⟩⟩
    ⟨ExtendedSurface.Homeo.refl _, Z.renumberHomeo σ, rfl, rfl,
      fun _ => e.apply_symm_apply _⟩ rfl x

open SurfaceGluingSanity StandardSurfaceConstruction in
open scoped Classical in
/-- Capping the last hole of `Q (n + 1)` by a disc: a pre-modular functor with gluing gives `Q n`
the sum, over the labelings of the cut surface, of the dimensions of the cut surface, and there
is one such labeling for every label. -/
theorem finrank_capping_of_gluingAxiom (V : PreModularFunctor L) (gl : V.GluingAxiom) (n : ℕ)
    (l : Fin (n + 1) → L) :
    Module.finrank ℂ (V.space ((Q n).labeled l)) =
      ∑ᶠ m : (capData L n).surface.GluingLabelings
        (Equiv.swap (capData L n).last (capData L n).cap) ((Q n).labeled l)
        (capData L n).gluing, Module.finrank ℂ (V.space ⟨(capData L n).surface, m.1⟩) := by
  have := Finite.of_injective _ (capData_gluingLabelings_bijective L n l).1
  have := Fintype.ofFinite ((capData L n).surface.GluingLabelings
    (Equiv.swap (capData L n).last (capData L n).cap) ((Q n).labeled l) (capData L n).gluing)
  have := V.finiteDimensional
  rw [(gl.iso (Z := (Q n).labeled l) _ (isGluingVia_capData L n)).finrank_eq,
    Module.finrank_directSum, finsum_eq_sum_of_fintype]

open SurfaceGluingSanity StandardSurfaceConstruction in
/-- Something that fails the axiom: with more than one label the constant functor `ℂ` has no
gluing, since capping a hole makes one line out of as many lines as there are labels. -/
theorem isEmpty_const_complex_gluingAxiom [Nontrivial L] :
    IsEmpty (const L (ModuleCat.of ℂ ℂ)).GluingAxiom :=
  ⟨fun gl => by
    classical
    have h := finrank_capping_of_gluingAxiom _ gl 0 fun _ => (one : L)
    have hb := capData_gluingLabelings_bijective L 0 fun _ => (one : L)
    have := Finite.of_injective _ hb.1
    have := Fintype.ofFinite ((capData L 0).surface.GluingLabelings
      (Equiv.swap (capData L 0).last (capData L 0).cap) ((Q 0).labeled fun _ => (one : L))
      (capData L 0).gluing)
    have key : ∀ Y, Module.finrank ℂ ((const L (ModuleCat.of ℂ ℂ)).space Y) = 1 := fun _ =>
      Module.finrank_self ℂ
    simp only [key, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one] at h
    have h1 : Fintype.card _ = Nat.card L :=
      Nat.card_eq_fintype_card.symm.trans (Nat.card_congr (Equiv.ofBijective _ hb))
    have h2 : 1 < Nat.card L := Finite.one_lt_card (α := L)
    omega⟩

open SurfaceGluingSanity StandardSurfaceConstruction DijkgraafWitten in
open scoped Classical in
/-- A glued dimension: in the gauge theory of `ℤ/n` the spaces of the cut surface, summed over
the labels of the seam, make the line of the trivially labelled disc. -/
theorem dwPre_finsum_finrank_capping (n : ℕ) [NeZero n] :
    ∑ᶠ m : (capData (Lab n) 0).surface.GluingLabelings
        (Equiv.swap (capData (Lab n) 0).last (capData (Lab n) 0).cap)
        ((Q 0).labeled fun _ => (one : Lab n)) (capData (Lab n) 0).gluing,
      Module.finrank ℂ ((dwPre n).space ⟨(capData (Lab n) 0).surface, m.1⟩) = 1 :=
  ((finrank_capping_of_gluingAxiom (dwPre n) (dwGluingAxiom n) 0 fun _ => one).symm.trans
    ((dwPre_diskAxiom n _ D_isDisk ((Q 0).numbering 0)).1 rfl))

open SurfaceGluingSanity in
open scoped Classical in
/-- Gluing along no circle is the identity: by associativity the isomorphism of a trivial gluing
is idempotent, and it is injective. -/
theorem gluingAxiom_iso_one (V : PreModularFunctor L) (gl : V.GluingAxiom) (Y : ExtendedSurface)
    (l : Y.boundaryIndex → L) (e : Y.carrier ≃ₜ Y.GluedSpace 1) (he : Y.IsGluingVia 1 Y e)
    (hmap : ∀ y, e y = Y.gluingMap 1 y) (m : Y.GluingLabelings 1 ⟨Y, l⟩ e) (hm : m.1 = l)
    (x : V.space ⟨Y, l⟩) : hm ▸ gl.iso (Z := ⟨Y, l⟩) e he x m = x := by
  obtain ⟨l', h⟩ := m
  change l' = l at hm
  subst hm
  let P : V.space ⟨Y, l'⟩ → V.space ⟨Y, l'⟩ := fun z =>
    gl.iso (Z := ⟨Y, l'⟩) e he z ⟨l', h⟩
  have hP : P (P x) = P x :=
    gl.iso_assoc (Z := ⟨Y, l'⟩) e he e he e he (fun y => hmap _) x ⟨l', h⟩ ⟨l', h⟩ ⟨l', h⟩ rfl
  have hinj : Function.Injective P := fun z w hzw =>
    (gl.iso (Z := ⟨Y, l'⟩) e he).injective (DFinsupp.ext fun m' => by
      obtain rfl : m' = ⟨l', h⟩ :=
        Subtype.ext ((gluingLabelings_one_iff Y l' e hmap _).1 ⟨m', rfl⟩)
      exact hzw)
  exact hinj hP

end Gluing

section Sphere

variable {L : Type} [ModularFunctor.LabelSet L] [Finite L]

omit [Finite L] in
/-- A labelled sphere without circles exists, so the sphere axiom is not void. -/
theorem exists_labeledExtendedSurface_sphere :
    ∃ Y : LabeledExtendedSurface L, IsEmpty Y.toExtendedSurface.boundaryIndex ∧
      Nonempty (Y.toExtendedSurface.carrier ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  let ⟨Y, hb, hs⟩ := SphereSurface.exists_sphere
  ⟨(⟨Y, fun i => (hb.false i).elim⟩ : LabeledExtendedSurface L), hb, hs⟩

/-- The constant functor with value `W` satisfies the sphere axiom exactly when `W` is
one-dimensional. -/
theorem const_sphereAxiom_iff (W : ModuleCat.{0} ℂ) [FiniteDimensional ℂ W] :
    (const L W).SphereAxiom ↔ Module.finrank ℂ W = 1 := by
  refine ⟨fun h => ?_, fun h Y _ _ => h⟩
  obtain ⟨Y, hb, hs⟩ := exists_labeledExtendedSurface_sphere (L := L)
  exact h Y hs hb

/-- Something that fails it: the zero functor gives the sphere the zero space. -/
theorem not_const_punit_sphereAxiom :
    ¬ (const L (ModuleCat.of ℂ PUnit)).SphereAxiom := fun h => by
  have h1 := (const_sphereAxiom_iff _).mp h
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

/-- The constant functor with the two-dimensional value `ℂ × ℂ` does not satisfy it. -/
theorem not_const_prod_sphereAxiom :
    ¬ (const L (ModuleCat.of ℂ (ℂ × ℂ))).SphereAxiom := fun h => by
  have h1 := (const_sphereAxiom_iff _).mp h
  have h2 : Module.finrank ℂ (ModuleCat.of ℂ (ℂ × ℂ)) = 2 := by
    change Module.finrank ℂ (ℂ × ℂ) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  omega

/-- The gauge theory of `ℤ/3` on a sphere without circles: one line. -/
theorem dwPre_exists_sphere_line :
    ∃ Y : LabeledExtendedSurface (Lab 3), IsEmpty Y.toExtendedSurface.boundaryIndex ∧
      Nonempty (Y.toExtendedSurface.carrier ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      Module.finrank ℂ ((dwPre 3).space Y) = 1 :=
  let ⟨Y, hb, hs⟩ := exists_labeledExtendedSurface_sphere (L := Lab 3)
  ⟨Y, hb, hs, dwSphere 3 Y hs hb⟩

end Sphere

section Symmetry

open scoped TensorProduct
open ExtendedSurface

variable {L : Type} [ModularFunctor.LabelSet L]

/-- Twisted unit isomorphisms of `ℂ` are associative when the factors form a cocycle. -/
theorem smul_lid_assoc (a b c d : ℂˣ) (h : (a : ℂ) * b = c * d) (x : ℂ) :
    TensorProduct.assoc ℂ ℂ ℂ ℂ (TensorProduct.map
        ((LinearEquiv.smulOfUnit a).trans (TensorProduct.lid ℂ ℂ).symm).toLinearMap
        LinearMap.id ((TensorProduct.lid ℂ ℂ).symm (b • x))) =
      TensorProduct.map LinearMap.id
        ((LinearEquiv.smulOfUnit d).trans (TensorProduct.lid ℂ ℂ).symm).toLinearMap
        ((TensorProduct.lid ℂ ℂ).symm (c • x)) := by
  have e1 : ∀ (u : ℂˣ) (z : ℂ), (LinearEquiv.smulOfUnit u) z = (u : ℂ) • z := fun _ _ => rfl
  refine ((TensorProduct.lid ℂ (ℂ ⊗[ℂ] ℂ)).trans (TensorProduct.lid ℂ ℂ)).injective ?_
  simp [e1, Units.smul_def]
  linear_combination x * h

/-- The flip fixes the unit isomorphisms of `ℂ`, so a factor in them is the same on both sides. -/
theorem smul_lid_comm (a b : ℂˣ) (h : (TensorProduct.lid ℂ ℂ).symm (a • (1 : ℂ)) =
    TensorProduct.comm ℂ ℂ ℂ ((TensorProduct.lid ℂ ℂ).symm (b • (1 : ℂ)))) :
    (a : ℂ) = b := by
  have h' := congrArg (TensorProduct.lid ℂ ℂ) h
  simpa [Units.smul_def] using h'

/-- The factor `2 ^ (n(Y₁) c(Y₂))`, for `n` the number of circles and `c` the number of those
with a label other than the trivial one. -/
noncomputable def twist {n : ℕ} [NeZero n] (Y₁ Y₂ : LES n) : ℂˣ :=
  (Units.mk0 2 two_ne_zero) ^ (circleCount Y₁ * chargedCount Y₂)

/-- The constant functor `ℂ` with the isomorphisms `ℂ ≅ ℂ ⊗ ℂ` multiplied by `twist`: they are
natural and associative. -/
noncomputable def twistedUnion (n : ℕ) [NeZero n] :
    (const (Lab n) (ModuleCat.of ℂ ℂ)).DisjointUnionAxiom where
  iso := fun {Y₁ Y₂ _} _ _ =>
    (LinearEquiv.smulOfUnit (twist Y₁ Y₂)).trans (TensorProduct.lid ℂ ℂ).symm
  iso_naturality := fun {Y₁ Y₂ Z Y₁' Y₂' Z'} e he e' he' f₁ f₂ f _ _ x => by
    show (TensorProduct.lid ℂ ℂ).symm (twist Y₁' Y₂' • (x : ℂ)) =
      TensorProduct.map LinearMap.id LinearMap.id
        ((TensorProduct.lid ℂ ℂ).symm (twist Y₁ Y₂ • (x : ℂ)))
    rw [TensorProduct.map_id, LinearMap.id_apply, twist, twist, (count_of_hom f₁).1,
      (count_of_hom f₂).2]
  iso_assoc := fun {Y₁ Y₂ Y₃ Y₁₂ Y₂₃ W} e₁₂ h₁₂ e₂₃ h₂₃ e h e' h' _ x =>
    smul_lid_assoc (twist Y₁ Y₂) (twist Y₁₂ Y₃) (twist Y₁ Y₂₃) (twist Y₂ Y₃)
      (by
        simp only [twist, Units.val_pow_eq_pow_val, ← pow_add]
        rw [(count_of_isDisjointUnionVia h₁₂).1, (count_of_isDisjointUnionVia h₂₃).2]
        ring_nf) x

/-- If the twisted isomorphisms are symmetric, so is the factor on the summands of a union. -/
theorem twist_comm_of_isSymmetric {n : ℕ} [NeZero n] (H : (twistedUnion n).IsSymmetric)
    {Y₁ Y₂ Z : LES n} {e : Z.toExtendedSurface.carrier ≃ₜ
      Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier}
    (he : Y₁.IsDisjointUnionVia Y₂ Z e) : (twist Y₂ Y₁ : ℂ) = twist Y₁ Y₂ :=
  smul_lid_comm _ _ (H e he (isDisjointUnionVia_sumComm e he) (1 : ℂ))

open SurfaceGluingSanity in
/-- Isomorphisms that are natural and associative need not be symmetric: on Walker's annulus
with two non-trivial labels beside his trivially labelled disc the twisted isomorphisms of the
constant functor `ℂ` differ by the factor `4` from the flipped ones of the exchanged union. -/
theorem not_isSymmetric_twistedUnion : ¬ (twistedUnion 2).IsSymmetric := by
  classical
  intro H
  let C := StandardSurfaceConstruction.capData (Lab 2) 0
  let a : Lab 2 := (1, 0)
  have ha : a ≠ one := by show ((1, 0) : ZMod 2 × ZMod 2) ≠ (0, 0); decide
  let Y₁ : LES 2 := (Q (0 + 1)).labeled fun _ => a
  let Y₂ : LES 2 := (Q 0).labeled fun _ => (one : Lab 2)
  let Z : LES 2 := ⟨C.surface, fun j =>
    if ∃ i, ∀ t, C.disjointUnion (C.surface.param j t) = .inl ((Q (0 + 1)).param i t) then a
    else one⟩
  have he : Y₁.IsDisjointUnionVia Y₂ Z C.disjointUnion := by
    obtain ⟨hg, -, -⟩ := C.isDisjointUnionVia
    refine ⟨hg, fun j i h => if_pos ⟨i, h⟩, fun j i h => if_neg ?_⟩
    rintro ⟨i', h'⟩
    exact Sum.inl_ne_inr ((h' (vtx 0)).symm.trans (h (vtx 0)))
  have h12 : chargedCount Y₂ = 0 := by
    have : IsEmpty {i // Y₂.label i ≠ one} := ⟨fun i => i.2 rfl⟩
    exact Nat.card_of_isEmpty
  have h21 : circleCount Y₂ = 1 :=
    (Nat.card_congr (Q 0).numbering.symm).trans (Nat.card_fin 1)
  have h11 : chargedCount Y₁ = 2 :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => ha)).trans
      ((Nat.card_congr (Q (0 + 1)).numbering.symm).trans (Nat.card_fin 2))
  have h : (twist Y₂ Y₁ : ℂ) = twist Y₁ Y₂ :=
    twist_comm_of_isSymmetric H he
  simp [twist, h11, h12, h21] at h
  try norm_num at h

/-- In a modular functor the vector that two vectors give on a disjoint union does not depend on
the order of the summands. -/
theorem disjointUnion_iso_symm_tmul_comm {L : Type} [ModularFunctor.LabelSet L] [Finite L]
    (V : ModularFunctor L) {Y₁ Y₂ Z : LabeledExtendedSurface L} (e : _ ≃ₜ _ ⊕ _)
    (he : Y₁.IsDisjointUnionVia Y₂ Z e)
    (he' : Y₂.IsDisjointUnionVia Y₁ Z (e.trans (Homeomorph.sumComm _ _)))
    (a : V.space Y₁) (b : V.space Y₂) :
    (V.disjointUnion.iso e he).symm (a ⊗ₜ[ℂ] b) =
      (V.disjointUnion.iso (e.trans (Homeomorph.sumComm _ _)) he').symm (b ⊗ₜ[ℂ] a) := by
  refine (V.disjointUnion.iso (e.trans (Homeomorph.sumComm _ _)) he').injective ?_
  rw [V.disjointUnion_symm e he he', LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

end Symmetry

end PreModularFunctor.BasicSanity
