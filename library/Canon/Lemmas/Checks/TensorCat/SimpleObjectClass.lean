/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.RingTheory.Spectrum.Maximal.Defs

/-!
# The simple modules over a commutative ring

For the category of modules over a commutative ring `R` the set `O(C)` of isomorphism classes of
simple objects is the set of maximal ideals of `R`: the class of `R ⧸ m` belongs to `m`.  This
computes `TensorCat.SimpleClass` and `TensorCat.SimpleClass.mk`.

## Main results

* `Checks.bijective_simpleClass_quotient`: the maximal ideals and the classes of simple modules.
* `Checks.simpleClass_mk_eq_iff_annihilator`: the class of a simple module is given by its
  annihilator.
-/

open CategoryTheory TensorCat

universe u

namespace Checks

variable {R : Type u} [CommRing R]

/-- Two simple modules over a commutative ring have the same class exactly when they have the same
annihilator. -/
theorem simpleClass_mk_eq_iff_annihilator (M N : ModuleCat.{u} R) [Simple M] [Simple N] :
    SimpleClass.mk M = SimpleClass.mk N ↔ Module.annihilator R M = Module.annihilator R N := by
  rw [SimpleClass.mk_eq_mk_iff]
  constructor
  · exact fun ⟨e⟩ => e.toLinearEquiv.annihilator_eq
  · intro h
    obtain ⟨I, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 ((simple_iff_isSimpleModule' M).1 ‹_›)
    obtain ⟨J, _, ⟨f⟩⟩ := isSimpleModule_iff_quot_maximal.1 ((simple_iff_isSimpleModule' N).1 ‹_›)
    rw [e.annihilator_eq, f.annihilator_eq, Ideal.annihilator_quotient,
      Ideal.annihilator_quotient] at h
    subst h
    exact ⟨(e.trans f.symm).toModuleIso⟩

/-- The quotient of a commutative ring by a maximal ideal is a simple module. -/
theorem simple_quotient (m : MaximalSpectrum R) : Simple (ModuleCat.of R (R ⧸ m.asIdeal)) :=
  simple_iff_isSimpleModule.2
    (isSimpleModule_iff_quot_maximal.2 ⟨m.asIdeal, m.isMaximal, ⟨.refl _ _⟩⟩)

/-- The isomorphism classes of simple modules over a commutative ring are the classes of the
quotients by the maximal ideals, one for each ideal. -/
theorem bijective_simpleClass_quotient :
    Function.Bijective fun m : MaximalSpectrum R =>
      SimpleClass.mk (ModuleCat.of R (R ⧸ m.asIdeal)) (h := simple_quotient m) := by
  constructor
  · intro m n h
    have := simple_quotient m
    have := simple_quotient n
    have h' := (simpleClass_mk_eq_iff_annihilator _ _).1 h
    exact MaximalSpectrum.ext (by simpa [Ideal.annihilator_quotient] using h')
  · intro a
    obtain ⟨I, hI, ⟨e⟩⟩ :=
      isSimpleModule_iff_quot_maximal.1 ((simple_iff_isSimpleModule' a.out).1 inferInstance)
    have := simple_quotient ⟨I, hI⟩
    refine ⟨⟨I, hI⟩, ?_⟩
    rw [← SimpleClass.mk_out a]
    exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e.symm.toModuleIso⟩

end Checks
