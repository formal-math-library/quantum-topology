/-
The meridian and the longitude of a knot generate a free abelian group unless the knot is trivial.
-/
import Canon.Bridge.Proofs.Knot.Menasco.BoundaryTorusInjective
import Canon.Lemmas.Knot.MeridianReflection
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.PeripheralPairInvariance
import Canon.Lemmas.Knot.StandardSymmetries

/-!
# The peripheral pair of a nontrivial knot

The boundary torus of a tubular neighbourhood of a knot `K` has the fundamental group `ℤ × ℤ`, with
the meridian and the longitude as a basis.  Unless `K` is trivial, this group injects into the group
of `K`.  So the peripheral pairs of the library satisfy no relation but the one that they commute,
and the unknot is the only knot with trivial longitude.

## Main results

* `Checks.PeripheralPair.zpow_mul_zpow_eq_one_iff`
* `Checks.PeripheralPair.longitude_eq_one_iff`
-/

open FundamentalGroup Knot Metric Set
open scoped Manifold unitInterval

noncomputable section

namespace Checks.PeripheralPair

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {x : K.toSphere.complement}
  {μ ℓ : FundamentalGroup K.toSphere.complement x}

/-- **The peripheral subgroup of a nontrivial knot.** The meridian and the longitude of a knot that
is not trivial are a basis of a free abelian group of rank two. -/
theorem zpow_mul_zpow_eq_one_iff (hK : ¬ K.IsUnknot)
    (h : IsPeripheralPair K.toSphere μ ℓ) (p q : ℤ) : μ ^ p * ℓ ^ q = 1 ↔ p = 0 ∧ q = 0 := by
  refine ⟨fun hpq => ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  obtain ⟨T, -, -, γ, rfl, rfl⟩ := h
  rw [← map_zpow, ← map_zpow, ← map_mul, MulEquiv.map_eq_one_iff] at hpq
  replace hpq := (T.torus_eq_zpow_mul_zpow 0 (T.torusLoop 0) (fun _ _ _ => rfl) p q).trans hpq
  have hT := T.isPi1Injective_boundaryTorus_knot fun h => hK <| by
    have h' := h.trans trivialLink_one_isotopic_unknot.equivalent.unorientedEquivalent
    rcases Link.unorientedEquivalent_iff.1 h' with h' | h'
    · exact h'
    · exact (K.reverse_reverse ▸ h'.reverse : K.IsotopicB _).trans unknot_isotopic_reverse.symm
  set S : Set K.toSphere.complement := Subtype.val ⁻¹' T.boundaryTorus 0
  -- the loop on the boundary torus
  have hS : ∀ s, T.torusLoop 0 p q s ∈ S := fun s => T.apply_mem_boundaryTorus_iff.2 ⟨rfl, by
    simpa using Complex.norm_exp_ofReal_mul_I (p * (2 * Real.pi * s))⟩
  let b : S := ⟨T.basePoint 0, T.apply_mem_boundaryTorus_iff.2 ⟨rfl, by simp⟩⟩
  let c : Path b b := ⟨⟨fun s => ⟨_, hS s⟩, by fun_prop⟩, Subtype.ext (T.torusLoop 0 p q).source,
    Subtype.ext (T.torusLoop 0 p q).target⟩
  have hc : fromPath (Path.Homotopic.Quotient.mk c) = 1 :=
    hT b (Eq.trans hpq (map_one _).symm)
  -- a coordinate of the torus that winds `k` times along the loop
  have key : ∀ (f : C(S, Circle)) (k : ℤ), (∀ s, f (c s) = Circle.exp (k * (2 * Real.pi * s))) →
      k = 0 := by
    intro f k hf
    have h := (Circle.fundamentalGroupEquiv_apply_eq_iff (c.map f.continuous)
      ⟨fun s => k * (2 * Real.pi * s), by fun_prop⟩ (fun s => (hf s).symm) k).2 (by simp)
    exact (congrArg Multiplicative.toAdd h).symm.trans <| congrArg Multiplicative.toAdd <|
      (congrArg (Circle.fundamentalGroupEquiv _) <|
        (congrArg (FundamentalGroup.map f b) hc).trans (map_one _)).trans (map_one _)
  have hr : ∀ y : S, (y.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range (T 0) := fun y => by
    obtain ⟨p, -, hp⟩ := y.2
    exact ⟨p, hp⟩
  let r : S → range (T 0) := fun y => ⟨y.1, hr y⟩
  have hrc : Continuous r := by fun_prop
  constructor
  · have hd : ∀ y : S, T.discCoord 0 (r y) ∈ Submonoid.unitSphere ℂ := fun y => by
      obtain ⟨⟨t, w⟩, ⟨-, hw⟩, h⟩ := y.2
      rw [show r y = T.rangeMap 0 (t, w) from Subtype.ext h.symm, T.discCoord_rangeMap]
      exact hw
    refine key ⟨fun y => ⟨_, hd y⟩, ((T.continuous_discCoord 0).comp hrc).subtype_mk hd⟩ p
      fun s => Circle.ext ((T.discCoord_rangeMap 0 (q * (2 * Real.pi * s), _)).trans ?_)
    rw [Circle.coe_exp]
    push_cast
    rfl
  · refine key ⟨fun y => T.angleCoord 0 (r y), (T.continuous_angleCoord 0).comp hrc⟩ q fun s => ?_
    exact T.angleCoord_rangeMap 0 (q * (2 * Real.pi * s), _)

/-- **The longitude detects the unknot.** The longitude of a knot is trivial in the group of the
knot exactly when the knot is trivial. -/
theorem longitude_eq_one_iff (h : IsPeripheralPair K.toSphere μ ℓ) : ℓ = 1 ↔ K.IsUnknot := by
  refine ⟨fun hℓ => by_contra fun hK => ?_, fun hK => ?_⟩
  · simpa using (zpow_mul_zpow_eq_one_iff hK h 0 1).1 (by simp [hℓ])
  · obtain ⟨c, -⟩ := Link.IsotopicB.exists_homeomorph_isPeripheralPair
      (Link.IsotopicB.toSphere hK)
    obtain ⟨y, rfl⟩ := c.surjective x
    have hc := FundamentalGroup.map_homeomorph_bijective c y
    have hab : ∀ a b : FundamentalGroup K.toSphere.complement (c y), a * b = b * a := by
      intro a b
      obtain ⟨a, rfl⟩ := hc.2 a
      obtain ⟨b, rfl⟩ := hc.2 b
      exact (map_mul _ a b).symm.trans
        ((congrArg _ (unknotGroup_mul_comm y a b)).trans (map_mul _ b a))
    have h1 := (QuotientGroup.eq_one_iff ℓ).1 h.abelianization_of_eq_one
    rwa [commutator_eq_closure, Subgroup.closure_eq_bot_iff.2, Subgroup.mem_bot] at h1
    rintro _ ⟨a, b, rfl⟩
    exact commutatorElement_eq_one_iff_mul_comm.2 (hab a b)

end Checks.PeripheralPair
