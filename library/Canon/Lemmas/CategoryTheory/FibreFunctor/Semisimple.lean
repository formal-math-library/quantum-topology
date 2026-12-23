import Canon.Lemmas.Semisimple.Projective
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Additive functors out of semisimple abelian categories

An additive functor out of an abelian category in which every object is a finite direct sum of
simple objects is exact, and it is faithful if and only if it kills no simple object. This is how
total cohomology becomes an exact and faithful functor on the Satake category.
-/

universe v' u' v u

open CategoryTheory Limits

namespace CategoryTheory.FibreFunctor

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]
  (hC : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
    (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))

include hC

/-- An additive functor out of a semisimple abelian category carries short exact sequences to
short exact sequences. -/
theorem map_shortExact_of_semisimple (S : ShortComplex C) (hS : S.ShortExact) :
    (S.map F).ShortExact := by
  obtain ⟨h⟩ := Semisimple.nonempty_splitting_of_shortExact hC S hS
  exact (h.map F).shortExact

/-- An additive functor out of a semisimple abelian category is left exact. -/
theorem preservesFiniteLimits_of_semisimple : PreservesFiniteLimits F :=
  have h : (∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact) ↔
      (PreservesFiniteLimits F ∧ PreservesFiniteColimits F) := (Functor.exact_tfae F).out 0 3
  (h.1 (map_shortExact_of_semisimple F hC)).1

/-- An additive functor out of a semisimple abelian category is right exact. -/
theorem preservesFiniteColimits_of_semisimple : PreservesFiniteColimits F :=
  have h : (∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact) ↔
      (PreservesFiniteLimits F ∧ PreservesFiniteColimits F) := (Functor.exact_tfae F).out 0 3
  (h.1 (map_shortExact_of_semisimple F hC)).2

/-- An additive functor out of a semisimple abelian category that kills no simple object is
faithful. -/
theorem faithful_of_map_simple_ne_zero (hF : ∀ S : C, Simple S → ¬IsZero (F.obj S)) :
    F.Faithful := by
  have := preservesFiniteLimits_of_semisimple F hC
  have := preservesFiniteColimits_of_semisimple F hC
  have hzero : ∀ {X Y : C} (f : X ⟶ Y), F.map f = 0 → f = 0 := by
    intro X Y f hf
    have hI : IsZero (F.obj (Abelian.image f)) := by
      have h : F.map (Abelian.factorThruImage f) ≫ F.map (Abelian.image.ι f) = 0 := by
        rw [← F.map_comp, Abelian.image.fac, hf]
      have : Mono (F.map (Abelian.image.ι f)) := F.map_mono _
      have : Epi (F.map (Abelian.factorThruImage f)) := F.map_epi _
      have h0 : F.map (Abelian.factorThruImage f) = 0 := zero_of_comp_mono _ h
      exact IsZero.of_epi_eq_zero _ h0
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hC (Abelian.image f)
    have hid : 𝟙 b.pt = 0 := by
      refine Semisimple.eq_zero_of_bicone_ι_comp b hb _ fun i => ?_
      refine absurd ?_ (hF (S i) (hS i))
      have hI' : IsZero (F.obj b.pt) := hI.of_iso (F.mapIso e.symm)
      have : IsSplitMono (b.ι i) := IsSplitMono.mk' ⟨b.π i, bicone_ι_π_self b i⟩
      exact IsZero.of_mono (F.map (b.ι i)) hI'
    have hz : IsZero (Abelian.image f) := ((IsZero.iff_id_eq_zero _).2 hid).of_iso e
    rw [← Abelian.image.fac f, hz.eq_of_src (Abelian.image.ι f) 0, comp_zero]
  exact ⟨fun {X Y} f g h => sub_eq_zero.1 (hzero _ (by rw [F.map_sub, h, sub_self]))⟩

omit [Abelian D] [F.Additive] hC in
/-- A faithful functor kills no simple object. -/
theorem not_isZero_map_simple [F.Faithful] (S : C) [Simple S] : ¬IsZero (F.obj S) := fun h =>
  id_nonzero S (F.map_injective (h.eq_of_src _ _))

end CategoryTheory.FibreFunctor
