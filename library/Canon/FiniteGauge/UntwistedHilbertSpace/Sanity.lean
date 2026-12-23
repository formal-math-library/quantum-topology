/-
Tests for the quantum Hilbert space of untwisted finite gauge theory.
-/
import Canon.Bordism.Circle
import Canon.FiniteGauge.UntwistedHilbertSpace
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.FiniteGauge.BundleAut
import Canon.Lemmas.FiniteGauge.IsoClassCard
import Canon.Lemmas.FiniteGauge.PartitionFunction
import Canon.Lemmas.FiniteGauge.SectionSpace
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tests for `FiniteGauge.untwistedHilbertSpace`

* The indicators of two different classes are orthogonal, and that of the class of `P` has the
  norm squared `1 / #Aut P`.
* The norm squared of the function `1` is the partition function of the manifold.
* Values: over a simply connected manifold `⟨f, g⟩ = conj f * g / #Γ`, so the space of the point
  is not `ℂ` with its standard form unless the group is trivial; for the circle the dimension is
  the number of conjugacy classes.
* The space is complete, and it is the space of the invariant sections of the constant line
  bundle `ℂ` of the twisted theory, isometrically.
-/

namespace FiniteGauge.UntwistedHilbertSpaceSanity

universe v

open CategoryTheory ComplexConjugate BordismB

noncomputable section

/-- A function on the classes of bundles, as a vector of the space. -/
abbrev vec {Γ : Type v} [Group Γ] [Finite Γ] {d : ℕ} (Y : ClosedOrientedManifold d)
    (f : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) → ℂ) :
    untwistedHilbertSpace Γ Y :=
  f

section General

variable {Γ : Type v} [Group Γ] [Finite Γ] {d : ℕ} (Y : ClosedOrientedManifold d)

/-- The inner product of two functions, as a sum over the classes. -/
private theorem inner_vec
    (f g : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) → ℂ) :
    inner ℂ (vec Y f) (vec Y g) = ∑ᶠ c, (isoClassMeasure c : ℂ) * (conj (f c) * g c) :=
  rfl

/-- Property. Over the finitely many classes, the inner product is the integral of `conj f * g`
against the masses `1 / #Aut` of any bundles that represent the classes. -/
theorem inner_untwisted_eq_finsum
    (f g : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) → ℂ)
    (r : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) →
      PrincipalBundleB Γ Y.carrier)
    (hr : ∀ c, Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) (r c) = c) :
    inner ℂ (vec Y f) (vec Y g) = ∑ᶠ c, (Nat.card (Aut (r c)) : ℂ)⁻¹ * (conj (f c) * g c) := by
  rw [inner_vec]
  refine finsum_congr fun c => ?_
  conv_lhs => arg 1; rw [← hr c]; change ((1 / (Nat.card (Aut (r c)) : ℚ) : ℚ) : ℂ)
  push_cast
  rw [one_div]

open Classical in
/-- Value. The indicators of two different classes are orthogonal, and the indicator of the class
of a bundle `P` has the norm squared `1 / #Aut P`. -/
theorem inner_untwisted_indicator (P : PrincipalBundleB Γ Y.carrier)
    (c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier))) :
    inner ℂ (vec Y (Pi.single (Quotient.mk _ P) 1)) (vec Y (Pi.single c 1)) =
      if c = Quotient.mk _ P then 1 / (Nat.card (Aut P) : ℂ) else 0 := by
  rw [inner_vec]
  refine (finsum_eq_single _ (Quotient.mk _ P) fun b hb => ?_).trans ?_
  · simp [Pi.single_eq_of_ne hb]
  · rw [Pi.single_eq_same]
    by_cases h : c = Quotient.mk _ P
    · subst h
      rw [if_pos rfl, Pi.single_eq_same, map_one, one_mul, mul_one]
      change ((1 / (Nat.card (Aut P) : ℚ) : ℚ) : ℂ) = _
      push_cast
      rfl
    · rw [if_neg h, Pi.single_eq_of_ne (fun e => h e.symm), mul_zero, mul_zero]

/-- Value. The norm squared of the function `1` is the partition function of the manifold, the
total mass of the classes of bundles. -/
theorem inner_untwisted_one :
    inner ℂ (vec Y fun _ : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) => (1 : ℂ))
        (vec Y fun _ => 1) =
      ((partitionFunction Γ Y.carrier : ℚ) : ℂ) := by
  have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
  have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
  rw [partitionFunction, finsum_eq_sum_of_fintype, Rat.cast_sum]
  rw [inner_vec]
  refine (finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [map_one, one_mul, mul_one]
  rfl

/-- Value, and what it is not. Over a simply connected manifold, the point for instance, there is
one class of bundles and `⟨f, g⟩ = conj f * g / #Γ`: not the counting form. -/
theorem inner_untwisted_of_simplyConnectedSpace (Γ : Type) [Group Γ] [Finite Γ] (d : ℕ)
    (Y : ClosedOrientedManifold d) [SimplyConnectedSpace Y.carrier]
    [LocallyPathConnectedSpace Y.carrier]
    (f g : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) → ℂ)
    (P : PrincipalBundleB Γ Y.carrier) :
    inner ℂ (vec Y f) (vec Y g) =
      conj (f (Quotient.mk _ P)) * g (Quotient.mk _ P) / (Nat.card Γ : ℂ) := by
  rw [inner_vec]
  refine (PrincipalBundleB.finsum_isoClass_of_simplyConnectedSpace _ P).trans ?_
  change ((1 / (Nat.card (Aut P) : ℚ) : ℚ) : ℂ) * _ = _
  rw [P.card_aut_of_simplyConnectedSpace]
  push_cast
  ring

/-- Property. The space is finite dimensional, of dimension the number of classes of bundles,
and complete. -/
theorem finrank_untwisted :
    Module.finrank ℂ (untwistedHilbertSpace Γ Y) =
        Nat.card (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier))) ∧
      CompleteSpace (untwistedHilbertSpace Γ Y) := by
  have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
  have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
  have : FiniteDimensional ℂ (untwistedHilbertSpace Γ Y) :=
    inferInstanceAs (FiniteDimensional ℂ
      (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) → ℂ))
  refine ⟨?_, FiniteDimensional.complete ℂ _⟩
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_pi ℂ

/-- Example. For the circle the space has the dimension of the class functions on the group. -/
theorem finrank_untwisted_circle (G : Type) [Group G] [Finite G] :
    Module.finrank ℂ (untwistedHilbertSpace G circle) = Nat.card (ConjClasses G) := by
  rw [(finrank_untwisted circle).1]
  exact Nat.card_congr (PrincipalBundleB.nonempty_isoClass_circle_equiv G).some

/-- The link with the twisted theory: a function on the classes is an invariant section of the
constant line bundle `ℂ`, and this is a bijection that preserves the inner product. -/
theorem exists_linearEquiv_invariantSectionSpace
    [∀ Q : PrincipalBundleB Γ Y.carrier, Fact (Module.finrank ℂ
      (((Functor.const (PrincipalBundleB Γ Y.carrier)).obj (⟨ℂ⟩ : HermitianSpace.{0})).obj Q) = 1)] :
    ∃ Ψ : untwistedHilbertSpace Γ Y ≃ₗ[ℂ] invariantSectionSpace Y
        ((Functor.const (PrincipalBundleB Γ Y.carrier)).obj (⟨ℂ⟩ : HermitianSpace.{0})),
      (∀ (f : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) → ℂ)
        (P : PrincipalBundleB Γ Y.carrier), Ψ (vec Y f) P = f (Quotient.mk _ P)) ∧
      ∀ v w : untwistedHilbertSpace Γ Y, inner ℂ (Ψ v) (Ψ w) = inner ℂ v w := by
  refine ⟨
    { toFun := fun f => invariantSectionSpace.mk (fun P => f (Quotient.mk _ P)) fun {P Q} φ =>
        congrArg f (Quotient.sound ⟨asIso φ⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun s => Quotient.lift (fun P => (s P : ℂ)) fun P Q (h : IsIsomorphic P Q) =>
        h.elim fun e => invariantSectionSpace.map_apply s e.hom
      left_inv := fun f => funext fun c => Quotient.inductionOn c fun _ => rfl
      right_inv := fun s => Subtype.ext (funext fun _ => rfl) }, fun _ _ => rfl, fun v w => ?_⟩
  rw [invariantSectionSpace.inner_eq_finsum_isoClassMeasure]
  refine finsum_congr fun c => ?_
  change _ * inner ℂ ((show _ → ℂ from v) (Quotient.mk _ c.out))
    ((show _ → ℂ from w) (Quotient.mk _ c.out)) = _
  rw [Quotient.out_eq, RCLike.inner_apply, mul_comm (_ : ℂ) (conj _)]

end General

end

end FiniteGauge.UntwistedHilbertSpaceSanity
