import Canon.AlgebraicGeometry.Adic.LocusQuotient
import Canon.AlgebraicGeometry.Adic.PreAdicSpace
import Canon.Lemmas.AdicSpace.DiscreteRing
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Checks of the automorphisms of a locus

Over a discrete ring the automorphisms of the locus `{|u| ≠ 0}` are the automorphisms of the pair
that map it onto itself.  On `ℤ × ℤ` the exchange of the factors is one for `u = (2, 4)`, which it
moves, and none for `u = (2, 1)`.  A point and its translate lie in one orbit, and for the identity
different points lie in different orbits.

A space with rings and valuations can lie over `ℤ[X]` in several ways.
-/

namespace Spa.LocusAutomorphismSanity

open CategoryTheory Limits PrimeSpectrum

universe v

variable {A : Type v} [CommRing A] [TopologicalSpace A] {P : HuberPair A} {u : A}

/-- The identity is an automorphism of every locus. -/
theorem exists_refl (P : HuberPair A) (u : A) :
    ∃ g : LocusAutomorphism P u, g.toRingEquiv = RingEquiv.refl A :=
  ⟨⟨RingEquiv.refl A, continuous_id, continuous_id, Subring.map_id _, rfl⟩, rfl⟩

/-- An automorphism of a locus keeps its complement. -/
theorem vle_zero_iff (g : LocusAutomorphism P u) (x : Spa P) :
    x.1.vle (g.toRingEquiv u) 0 ↔ x.1.vle u 0 :=
  ⟨fun h => not_not.1 fun h' => not_vle_zero_of_mem_radical
      (g.radical_eq.ge (Ideal.le_radical (Ideal.mem_span_singleton_self u))) h' h,
    fun h => not_not.1 fun h' => not_vle_zero_of_mem_radical
      (g.radical_eq.le (Ideal.le_radical (Ideal.mem_span_singleton_self _))) h' h⟩

/-- Over a discrete ring the automorphisms of a locus are the automorphisms of the pair that keep
its complement. -/
theorem exists_iff [DiscreteTopology A] (Φ : A ≃+* A) :
    (∃ g : LocusAutomorphism P u, g.toRingEquiv = Φ) ↔
      P.plus.map (Φ : A →+* A) = P.plus ∧ ∀ x : Spa P, x.1.vle (Φ u) 0 ↔ x.1.vle u 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.map_plus, vle_zero_iff g⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨Φ, continuous_of_discreteTopology, continuous_of_discreteTopology, h₁,
      zeroLocus_eq_iff.1 ?_⟩, rfl⟩
    ext 𝔭
    have h := h₂ (DiscreteRing.primePoint P 𝔭)
    simpa [DiscreteRing.primePoint_vle_zero_iff] using h

/-- Exchanging the factors of `ℤ × ℤ` is an automorphism of the locus of `(2, 4)`. -/
theorem exists_prodComm : ∃ g : LocusAutomorphism (HuberPair.ofDiscrete (ℤ × ℤ)) (2, 4),
    g.toRingEquiv = RingEquiv.prodComm := by
  refine ⟨⟨RingEquiv.prodComm, continuous_swap, continuous_swap, ?_, ?_⟩, rfl⟩
  · exact top_le_iff.1 fun x _ => ⟨x.swap, trivial, rfl⟩
  · apply le_antisymm <;> refine (Ideal.radical_isRadical _).radical_le_iff.2
      ((Ideal.span_singleton_le_iff_mem _).2 ⟨2, Ideal.mem_span_singleton'.2 ?_⟩)
    · exact ⟨(8, 1), rfl⟩
    · exact ⟨(1, 8), rfl⟩

/-- Exchanging the factors of `ℤ × ℤ` is no automorphism of the locus of `(2, 1)`. -/
theorem not_exists_prodComm : ¬ ∃ g : LocusAutomorphism (HuberPair.ofDiscrete (ℤ × ℤ)) (2, 1),
    g.toRingEquiv = RingEquiv.prodComm := by
  rintro ⟨g, hg⟩
  have h := g.radical_eq.ge (Ideal.le_radical (Ideal.mem_span_singleton_self _))
  rw [hg] at h
  obtain ⟨n, hn⟩ := h
  obtain ⟨⟨a, b⟩, h⟩ := Ideal.mem_span_singleton'.1 hn
  have h' : b * 2 = (1 : ℤ) ^ n := congrArg Prod.snd h
  rw [one_pow] at h'
  omega

/-- A point and its translate have one image in the orbit space. -/
theorem proj_homeomorph (g : LocusAutomorphism P u) (y : {x : Spa P // ¬ x.1.vle u 0}) :
    g.proj (g.homeomorph y) = g.proj y :=
  Quotient.sound ⟨⟨_, Subgroup.mem_zpowers _⟩, rfl⟩

/-- For the identity different points have different images. -/
theorem proj_injective (g : LocusAutomorphism P u) (hg : g.toRingEquiv = RingEquiv.refl A) :
    Function.Injective g.proj := by
  have e : g.homeomorph.toEquiv = 1 := by
    refine Equiv.ext fun y => Subtype.ext (Subtype.ext (ValuativeRel.ext (funext₂ fun a b => ?_)))
    change y.1.1.vle (g.toRingEquiv a) (g.toRingEquiv b) = y.1.1.vle a b
    rw [hg]
    rfl
  intro y z h
  obtain ⟨⟨σ, hσ⟩, h⟩ := Quotient.exact h
  rw [e, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hσ
  subst hσ
  exact h.symm

/-- The point with the integers, as an object over `ℤ[X]`. -/
noncomputable def point (f : Polynomial ℤ →+* ℤ) :
    AlgebraicGeometry.ValuedPresheafedSpaceOver.{0} (Polynomial ℤ) where
  carrier := TopCat.of PUnit
  presheaf := (Functor.const _).obj (TopCommRingCat.of ℤ)
  valuation x := DiscreteField.trivialRel ((Int.castRingHom ℚ).comp
    (show TopCat.Presheaf.stalk (C := CommRingCat) ((Functor.const _).obj (TopCommRingCat.of ℤ) ⋙
        forget₂ TopCommRingCat CommRingCat) x →+* ℤ from
      (colimit.desc _ ({ pt := CommRingCat.of ℤ, ι := { app := fun _ => 𝟙 _ } } : Cocone _)).hom))
  structureMap := f

/-- An object over a ring is more than a space with rings and valuations: the maps from `ℤ[X]` to
the global sections differ. -/
theorem exists_ne : ∃ X Y : AlgebraicGeometry.ValuedPresheafedSpaceOver.{0} (Polynomial ℤ),
    X.toPresheafedSpace = Y.toPresheafedSpace ∧ HEq X.valuation Y.valuation ∧ X ≠ Y := by
  refine ⟨point (Polynomial.evalRingHom 0), point (Polynomial.evalRingHom 1), rfl, HEq.rfl,
    fun h => ?_⟩
  injection h with _ _ h
  have h' := congrArg (fun f : Polynomial ℤ →+* ℤ => f Polynomial.X) h
  simp at h'

end Spa.LocusAutomorphismSanity
