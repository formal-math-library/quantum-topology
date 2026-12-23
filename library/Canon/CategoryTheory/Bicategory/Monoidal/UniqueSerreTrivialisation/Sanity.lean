/-
Tests for objects with a unique trivialisation of the Serre automorphism: 2-vector spaces of
rank at most one, sign lines, relations and the integer model.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.UniqueSerreTrivialisation
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauObject.Sanity
import Canon.Lemmas.Supplements.Bicategory.DualizableEquivalence
import Canon.Lemmas.Morita.FrobeniusDual
import Mathlib.Data.ZMod.Basic

/-!
# Tests for unique trivialisations of Serre automorphisms

* Having a unique trivialisation is having, on all duality data, exactly one Calabi–Yau object.
* Over the field with two elements the 2-vector space of rank one has one, the only unit of
  the field.
* With the Koszul symmetry a sign line has one exactly when it is even: the odd line is fully
  dualizable and has none.
* The empty set among relations has none, although on its duality data the Serre automorphism
  is isomorphic to the identity in one way only: it is not fully dualizable.
* In the integer model every object has many, so none has a unique one.
* An object has a unique trivialisation exactly when it underlies a Calabi–Yau object and its
  identity has no automorphism but the identity: the trivialisations for given duality data are
  a torsor under these automorphisms.
* Symmetric Frobenius algebras show both cases in the Morita bicategory.  Over the field with two
  elements each algebra `k^n`, not invertible for `n ≥ 2`, has a unique trivialisation, as `1` is
  its only unit; over the rationals `ℚ × ℚ` underlies Calabi–Yau objects and has no unique one.
* The choice of duality data does not matter: if one choice has exactly one trivialisation, all
  have.  An object has a unique trivialisation exactly when it underlies a Calabi–Yau object and
  its identity is a 1-morphism between any two Calabi–Yau objects on it, and equivalent objects
  have the property together.
-/

namespace CategoryTheory.Bicategory.UniqueSerreTrivialisationSanity

universe w v u

open CategoryTheory Bicategory

open SymMonBicat CalabiYauObjectSanity SerreAutomorphismSanity

section General

variable {C : SymMonBicat.{w, v, u}}

/-- A unique trivialisation of the Serre automorphism of `x` is the same as a fully dualizable
`x` with exactly one Calabi–Yau object on each choice of its duality data. -/
theorem hasUniqueSerreTrivialisation_iff_existsUnique (x : C.carrier) :
    C.HasUniqueSerreTrivialisation x ↔ C.monoidal.IsFullyDualizableObject x ∧
      ∀ D : C.AdjointDualPair, D.pair.left = x → ∃! P : C.CalabiYauObject, P.dual = D := by
  refine and_congr_right fun hfd => forall₂_congr fun D hD => ?_
  constructor
  · rintro ⟨_⟩
    refine ⟨⟨D, hD ▸ hfd, default⟩, rfl, ?_⟩
    rintro ⟨_, _, t⟩ rfl
    rw [Subsingleton.elim t default]
  · rintro ⟨⟨D', hfd', t₀⟩, rfl, hu⟩
    refine ⟨{ default := t₀, uniq := fun t => ?_ }⟩
    injection hu ⟨D', hfd', t⟩ rfl

/-- An object with a unique trivialisation of its Serre automorphism underlies a Calabi–Yau
object: being fully dualizable it has duality data, and these carry the trivialisation. -/
theorem exists_calabiYauObject_of_hasUniqueSerreTrivialisation {x : C.carrier}
    (h : C.HasUniqueSerreTrivialisation x) :
    ∃ P : C.CalabiYauObject, P.dual.pair.left = x := by
  obtain ⟨D, rfl⟩ := exists_adjointDualPair_of_isFullyDualizableObject h.1
  obtain ⟨u⟩ := h.2 D rfl
  exact ⟨⟨D, h.1, u.default⟩, rfl⟩

/-- A Calabi–Yau object, with at most one trivialisation for every choice of the duality data
of its object, gives its object a unique one: trivialisations are carried to other duality
data. -/
theorem hasUniqueSerreTrivialisation_of_calabiYauObject (P : C.CalabiYauObject)
    (h : ∀ D : C.AdjointDualPair, D.pair.left = P.dual.pair.left →
      Subsingleton (D.serre ≅ 𝟙 D.pair.left)) :
    C.HasUniqueSerreTrivialisation P.dual.pair.left := by
  refine ⟨P.fullyDualizable, fun D hD => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : P.dual.pair.left ⟶ D.pair.left, Bicategory.IsEquivalence f := by
    rw [hD]
    exact ⟨𝟙 _, Bicategory.IsEquivalence.id _⟩
  obtain ⟨t, -⟩ := (P.existsUnique_triv_isCompatible D (hD ▸ P.fullyDualizable) hf).exists
  exact ⟨{ default := t, uniq := fun s => (h D hD).elim s t }⟩

/-- An object has a unique trivialisation of its Serre automorphism exactly when it underlies a
Calabi–Yau object and its identity 1-cell has one automorphism only. -/
theorem hasUniqueSerreTrivialisation_iff_subsingleton_aut (x : C.carrier) :
    C.HasUniqueSerreTrivialisation x ↔
      (∃ P : C.CalabiYauObject, P.dual.pair.left = x) ∧ Subsingleton (𝟙 x ≅ 𝟙 x) := by
  constructor
  · intro h
    obtain ⟨P, rfl⟩ := exists_calabiYauObject_of_hasUniqueSerreTrivialisation h
    obtain ⟨u⟩ := h.2 P.dual rfl
    refine ⟨⟨P, rfl⟩, ⟨fun a b => ?_⟩⟩
    have e : P.triv ≪≫ a = P.triv ≪≫ b := (u.uniq _).trans (u.uniq _).symm
    exact Iso.ext ((cancel_epi P.triv.hom).1 (congrArg Iso.hom e))
  · rintro ⟨⟨P, rfl⟩, hs⟩
    refine hasUniqueSerreTrivialisation_of_calabiYauObject P fun D hD => ⟨fun s t => ?_⟩
    have hs' : Subsingleton (𝟙 D.pair.left ≅ 𝟙 D.pair.left) := by rw [hD]; exact hs
    have e : s.symm ≪≫ t = Iso.refl _ := hs'.elim _ _
    have e' := congrArg (fun i => s ≪≫ i) e
    simpa using e'.symm

end General

/-- The 2-vector space of rank one over the field with two elements has a unique trivialisation
of its Serre automorphism. -/
theorem hasUniqueSerreTrivialisation_rankOne :
    rankOneSym.HasUniqueSerreTrivialisation unitCY.dual.pair.left :=
  hasUniqueSerreTrivialisation_of_calabiYauObject unitCY fun D hD => ⟨fun s t => by
    injection eq_of_dual_eq ⟨D, hD ▸ unitCY.fullyDualizable, s⟩
      ⟨D, hD ▸ unitCY.fullyDualizable, t⟩ rfl⟩

section SignLines

open SignLine

/-- With the Koszul symmetry a sign line has a unique trivialisation of its Serre automorphism
exactly when it is even: the odd line is fully dualizable and has none. -/
theorem hasUniqueSerreTrivialisation_koszul_iff (a : SignLine) :
    koszulLines.HasUniqueSerreTrivialisation ⟨a⟩ ↔ bar a = 0 := by
  constructor
  · rintro ⟨hfd, hu⟩
    obtain ⟨u⟩ := hu (lineDual a 0) rfl
    exact bar_obj_eq_zero ⟨lineDual a 0, hfd, u.default⟩
  · intro h
    exact hasUniqueSerreTrivialisation_of_calabiYauObject (evenLine a h 0)
      fun D _ => ⟨fun s t => Iso.ext (Subsingleton.elim _ _)⟩

end SignLines

section Relations

open SubsingletonRel

attribute [local instance] rel

/-- The empty set has no unique trivialisation of its Serre automorphism, as it is not fully
dualizable. -/
theorem not_hasUniqueSerreTrivialisation_empty :
    ¬ relSym.HasUniqueSerreTrivialisation (0 : ZMod 2) :=
  fun h => not_isFullyDualizableObject_empty h.1

end Relations

section Integers

open IntegerModel

/-- In the integer model no object has a unique trivialisation of its Serre automorphism: the
values `0` and `1` give two. -/
theorem not_hasUniqueSerreTrivialisation_int (a : ℤ) :
    ¬ intSym.{0}.HasUniqueSerreTrivialisation ⟨a⟩ := by
  rintro ⟨-, hu⟩
  obtain ⟨u⟩ := hu (intCY a 0 0 0 0 0).dual rfl
  have e : (intCY a 0 0 0 0 0).triv = (intCY a 0 0 0 0 1).triv :=
    (u.uniq _).trans (u.uniq _).symm
  exact absurd (show (0 : ℤ) = 1 from congrArg val (congrArg Iso.hom e)) (by decide)

end Integers

section Frobenius

open Morita Morita.Alg2

/-- An automorphism of the identity bimodule of a commutative algebra is multiplication by a
unit. -/
theorem autId_apply {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (a : 𝟙 (of k A) ≅ 𝟙 (of k A)) (x : A) : a.hom x = x * a.hom (1 : A) :=
  (congrArg a.hom (mul_one x).symm).trans (map_lsmul a.hom x (1 : A))

/-- The identity bimodule of `(ZMod 2)^n` has no automorphism but the identity. -/
theorem subsingleton_autId_pi (n : ℕ) :
    Subsingleton
      (𝟙 (of (ZMod 2) (Fin n → ZMod 2)) ≅ 𝟙 (of (ZMod 2) (Fin n → ZMod 2))) := by
  refine ⟨fun a b => ?_⟩
  have hone : ∀ c : 𝟙 (of (ZMod 2) (Fin n → ZMod 2)) ≅ 𝟙 (of (ZMod 2) (Fin n → ZMod 2)),
      c.hom (1 : Fin n → ZMod 2) = (1 : Fin n → ZMod 2) := by
    intro c
    have h : (show Fin n → ZMod 2 from c.inv (1 : Fin n → ZMod 2)) * c.hom (1 : Fin n → ZMod 2) =
        (1 : Fin n → ZMod 2) :=
      (autId_apply c _).symm.trans (hom_inv_apply c.symm _)
    funext i
    have hi := congrFun h i
    have hq : ∀ p q : ZMod 2, p * q = 1 → q = 1 := by decide
    exact hq _ _ hi
  refine Iso.ext (hom₂_ext_apply fun x => ?_)
  rw [autId_apply, autId_apply b, hone, hone]

/-- Over the field with two elements every algebra `k^n` of the Morita bicategory, with its
Frobenius form the sum of the values, has a unique trivialisation of its Serre automorphism. -/
theorem hasUniqueSerreTrivialisation_pi_two (n : ℕ) :
    (Morita.Alg2.symMonBicat (ZMod 2)).HasUniqueSerreTrivialisation
      (of (ZMod 2) (Fin n → ZMod 2)) :=
  (hasUniqueSerreTrivialisation_iff_subsingleton_aut _).2
    ⟨⟨(piForm (ZMod 2) n).calabiYau 1, rfl⟩, subsingleton_autId_pi n⟩

/-- The object `(ZMod 2)^2` with a unique trivialisation is not invertible: its evaluation is not
an equivalence. -/
theorem not_isEquivalence_ev_pi_two :
    (Morita.Alg2.symMonBicat (ZMod 2)).HasUniqueSerreTrivialisation
        (of (ZMod 2) (Fin 2 → ZMod 2)) ∧
      ¬ IsEquivalence ((piForm (ZMod 2) 2).calabiYau 1).dual.pair.ev :=
  ⟨hasUniqueSerreTrivialisation_pi_two 2, not_isEquivalence_multEv_pi (i := 0) (j := 1) (by decide)⟩

/-- Over the rationals the symmetric Frobenius algebra `ℚ × ℚ` underlies Calabi–Yau objects and
has no unique trivialisation of its Serre automorphism: `1` and `-1` give two. -/
theorem not_hasUniqueSerreTrivialisation_rat_prod :
    (∃ P : (Morita.Alg2.symMonBicat ℚ).CalabiYauObject,
        P.dual.pair.left = of ℚ (Fin 2 → ℚ)) ∧
      ¬ (Morita.Alg2.symMonBicat ℚ).HasUniqueSerreTrivialisation (of ℚ (Fin 2 → ℚ)) := by
  refine ⟨⟨(piForm ℚ 2).calabiYau 1, rfl⟩, fun h => ?_⟩
  obtain ⟨u⟩ := h.2 (piForm ℚ 2).adjointDualPair rfl
  have e : ((piForm ℚ 2).calabiYau 1).triv = ((piForm ℚ 2).calabiYau (-1)).triv :=
    (u.uniq _).trans (u.uniq _).symm
  have h' := congrArg (fun v : (Fin 2 → ℚ)ˣ => (v : Fin 2 → ℚ) 0)
    ((piForm ℚ 2).calabiYau_injective (congrArg (SymMonBicat.CalabiYauObject.mk
      (piForm ℚ 2).adjointDualPair (piForm ℚ 2).isFullyDualizableObject) e))
  norm_num at h'

end Frobenius

end CategoryTheory.Bicategory.UniqueSerreTrivialisationSanity

namespace Supplements.SerreTrivialisation

universe w v u

open CategoryTheory Bicategory

open SymMonBicat UniqueSerreTrivialisationSanity CalabiYauObjectSanity SerreAutomorphismSanity

variable {C : SymMonBicat.{w, v, u}}

/-- The choice of duality data does not matter: a fully dualizable object has a unique
trivialisation of its Serre automorphism as soon as one choice of its duality data has exactly
one trivialisation. -/
theorem hasUniqueSerreTrivialisation_iff_exists (x : C.carrier) :
    C.HasUniqueSerreTrivialisation x ↔ C.monoidal.IsFullyDualizableObject x ∧
      ∃ D : C.AdjointDualPair, D.pair.left = x ∧
        Nonempty (Unique (D.serre ≅ 𝟙 D.pair.left)) := by
  refine ⟨fun h => ⟨h.1, ?_⟩, ?_⟩
  · obtain ⟨D, hD⟩ := exists_adjointDualPair_of_isFullyDualizableObject h.1
    exact ⟨D, hD, h.2 D hD⟩
  · rintro ⟨h, D, rfl, ⟨u⟩⟩
    refine (hasUniqueSerreTrivialisation_iff_subsingleton_aut _).2
      ⟨⟨⟨D, h, u.default⟩, rfl⟩, ⟨fun a b => ?_⟩⟩
    have e : u.default ≪≫ a = u.default ≪≫ b := (u.uniq _).trans (u.uniq _).symm
    exact Iso.ext ((cancel_epi u.default.hom).1 (congrArg Iso.hom e))

/-- A unique trivialisation is a unique Calabi–Yau structure: an object `x` has a unique
trivialisation of its Serre automorphism exactly when it underlies a Calabi–Yau object and the
identity of `x` is a 1-morphism between any two Calabi–Yau objects on `x`, whatever their duality
data. -/
theorem hasUniqueSerreTrivialisation_iff_isCompatible (x : C.carrier) :
    C.HasUniqueSerreTrivialisation x ↔ (∃ P : C.CalabiYauObject, P.dual.pair.left = x) ∧
      ∀ (P Q : C.CalabiYauObject) (hP : P.dual.pair.left = x) (hQ : Q.dual.pair.left = x),
        P.IsCompatible Q (eqToHom (hP.trans hQ.symm)) := by
  constructor
  · refine fun h => ⟨exists_calabiYauObject_of_hasUniqueSerreTrivialisation h, fun P Q hP hQ => ?_⟩
    have he : ∀ {a b : C.carrier} (h : a = b), IsEquivalence (eqToHom h) := by
      rintro a _ rfl
      exact IsEquivalence.id _
    obtain ⟨t, ht, -⟩ := P.existsUnique_triv_isCompatible Q.dual Q.fullyDualizable
      (he (hP.trans hQ.symm))
    obtain ⟨u⟩ := h.2 Q.dual hQ
    rwa [(u.uniq t).trans (u.uniq Q.triv).symm] at ht
  · rintro ⟨⟨P, rfl⟩, h⟩
    refine (hasUniqueSerreTrivialisation_iff_exists _).2
      ⟨P.fullyDualizable, P.dual, rfl, ⟨{ default := P.triv, uniq := fun t => ?_ }⟩⟩
    exact (P.existsUnique_triv_isCompatible P.dual P.fullyDualizable
      (IsEquivalence.id _)).unique (h P ⟨P.dual, P.fullyDualizable, t⟩ rfl rfl) (h P P rfl rfl)

/-- The property is carried along equivalences. -/
theorem hasUniqueSerreTrivialisation_of_equivalence {x y : C.carrier} (e : x ≌ y)
    (h : C.HasUniqueSerreTrivialisation x) : C.HasUniqueSerreTrivialisation y := by
  have hy := DualPairs.isFullyDualizableObject_of_equivalence e h.1
  obtain ⟨P, rfl⟩ := exists_calabiYauObject_of_hasUniqueSerreTrivialisation h
  obtain ⟨D, rfl⟩ := exists_adjointDualPair_of_isFullyDualizableObject hy
  obtain ⟨t, -, ht⟩ := P.existsUnique_triv_isCompatible D hy (f := e.hom)
    ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  refine (hasUniqueSerreTrivialisation_iff_exists _).2
    ⟨hy, D, rfl, ⟨{ default := t, uniq := fun s => ht s ?_ }⟩⟩
  obtain ⟨r, hr, -⟩ := CalabiYauObject.existsUnique_triv_isCompatible ⟨D, hy, s⟩ P.dual
    P.fullyDualizable (f := e.inv) ⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩
  obtain ⟨u⟩ := h.2 P.dual rfl
  rw [(u.uniq r).trans (u.uniq P.triv).symm] at hr
  exact hr.of_inverse e.counit.symm e.unit.symm

/-- Of two equivalent objects, one has a unique trivialisation of its Serre automorphism exactly
when the other has. -/
theorem hasUniqueSerreTrivialisation_iff_of_equivalence {x y : C.carrier} (e : x ≌ y) :
    C.HasUniqueSerreTrivialisation x ↔ C.HasUniqueSerreTrivialisation y :=
  ⟨hasUniqueSerreTrivialisation_of_equivalence e,
    hasUniqueSerreTrivialisation_of_equivalence e.symm⟩

end Supplements.SerreTrivialisation
