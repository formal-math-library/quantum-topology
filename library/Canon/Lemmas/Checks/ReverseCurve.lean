/-
The two orientations of an embedded circle.
-/
import Canon.Knot.HomeomorphEquivalence
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam

/-!
# The reverse of an oriented knot

An embedded circle has exactly two orientations: each parametrisation of the image of an oriented
knot `k` is oriented like `k` or like `Knot.reverseCurve k`, and never like both.

## Main results

* `Checks.ReverseCurve.xor_carriesOrientation`
-/

open Topology

namespace Checks.ReverseCurve

open Knot

variable {M : Type*} [TopologicalSpace M] {k k' : Circle → M}

/-- The inversion of the circle reverses its orientation. -/
theorem not_homotopic_invMap_id : ¬ Circle.invMap.Homotopic (ContinuousMap.id Circle) := by
  intro h
  have e : Circle.invMap = ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
    ext z
    simp [Circle.invMap]
  have d := Circle.degree_eq_of_homotopic h
  rw [e, Circle.degree_zpow, Circle.degree_id] at d
  norm_num at d

/-- **The two orientations of a knot**: a parametrisation of the image of the embedded circle `k`
has either the orientation of `k` or that of the reverse of `k`. -/
theorem xor_carriesOrientation (hk : IsEmbedding k) (hk' : IsEmbedding k')
    (hr : Set.range k' = Set.range k) :
    Xor (CarriesOrientation (Homeomorph.refl M) k' k)
      (CarriesOrientation (Homeomorph.refl M) k' (reverseCurve k)) := by
  let s : Circle ≃ₜ Circle :=
    (hk'.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hk.toHomeomorph.symm
  have hs : ∀ z, k (s z) = k' z := fun z => by
    have h := congrArg Subtype.val (hk.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr (hk'.toHomeomorph z)))
    exact h
  have hinv : Circle.invMap.comp Circle.invMap = ContinuousMap.id Circle := by
    ext z
    simp
  have h1 : CarriesOrientation (Homeomorph.refl M) k' k ↔
      (s : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) := by
    constructor
    · rintro ⟨φ, hφ, e⟩
      have : (φ : C(Circle, Circle)) = s := by
        ext z
        exact congrArg Subtype.val (hk.injective ((e z).symm.trans (hs z).symm))
      rwa [← this]
    · exact fun h => ⟨s, h, fun z => (hs z).symm⟩
  have h2 : CarriesOrientation (Homeomorph.refl M) k' (reverseCurve k) ↔
      (s : C(Circle, Circle)).Homotopic Circle.invMap := by
    constructor
    · rintro ⟨φ, hφ, e⟩
      have : Circle.invMap.comp (φ : C(Circle, Circle)) = s := by
        ext z
        exact congrArg Subtype.val (hk.injective ((e z).symm.trans (hs z).symm))
      rw [← this]
      simpa using (ContinuousMap.Homotopic.refl Circle.invMap).comp hφ
    · intro h
      refine ⟨s.trans (Homeomorph.inv Circle), ?_, fun z => ?_⟩
      · have := (ContinuousMap.Homotopic.refl Circle.invMap).comp h
        rw [hinv] at this
        exact this
      · show k' z = k (s z)⁻¹⁻¹
        rw [inv_inv, hs]
  rw [h1, h2]
  rcases Circle.homotopic_id_or_inv_of_injective (s : C(Circle, Circle)) s.injective with h | h
  · exact Or.inl ⟨h, fun h' => not_homotopic_invMap_id (h'.symm.trans h)⟩
  · exact Or.inr ⟨h, fun h' => not_homotopic_invMap_id (h.symm.trans h')⟩

end Checks.ReverseCurve
