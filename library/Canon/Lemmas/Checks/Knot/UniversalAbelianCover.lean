/-
The covering of the linking number of a knot is the universal abelian cover of its complement.
-/
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.Knot.Blanchfield.Covering
import Canon.Lemmas.Knot.ComplementFibreProduct
import Canon.Topology.Covering.InfiniteCyclicCover.Knot

/-!
# The universal abelian cover of a knot complement

For the complement `X` of a knot in the 3-sphere Borodzik and Zarzycki take the cover of the
surjection `π₁(X) → H₁(X; ℤ) = ℤ`, the universal abelian cover of `X`.  The library asks instead
that a lift of a knot `J` of the complement ends at the translate of its start by
`t ^ lk (K, J)`.  A map is such a covering for some `t` exactly when it is the universal abelian
cover.  The fibre product of the line with a map of the complement to the circle is one.

## Main statements

* `Checks.UniversalAbelianCover.exists_isLinkingNumberCovering_iff`
* `Checks.UniversalAbelianCover.isLinkingNumberCovering_knotInfiniteCyclicCover`
-/

open Metric
open scoped Manifold

namespace Checks.UniversalAbelianCover

/-- Homeomorphisms of `E'` as homeomorphisms of `E`, through a homeomorphism of the spaces. -/
def conj {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E'] (φ : E ≃ₜ E') :
    (E' ≃ₜ E') →* (E ≃ₜ E) where
  toFun s := φ.trans (s.trans φ.symm)
  map_one' := Homeomorph.ext fun a => φ.symm_apply_apply a
  map_mul' s s' := Homeomorph.ext fun a =>
    congrArg (fun x => φ.symm (s x)) (φ.apply_symm_apply (s' (φ a))).symm

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E E' : Type}
  [TopologicalSpace E] [TopologicalSpace E'] {p : E → K.complement}

/-- A covering isomorphic to one of the linking number is one of the linking number. -/
theorem isLinkingNumberCovering_comp {p' : E' → K.complement} {t : E' ≃ₜ E'}
    (h : Knot.IsLinkingNumberCovering K p' t) (φ : E ≃ₜ E') (hp : IsCoveringMap p)
    (hφ : ∀ a, p' (φ a) = p a) : Knot.IsLinkingNumberCovering K p (conj φ t) := by
  obtain ⟨⟨-, hs, hE, hfib, hfree⟩, hL⟩ := h
  have hpow : ∀ (n : ℤ) (a : E), φ ((conj φ t ^ n) a) = (t ^ n) (φ a) := fun n a => by
    rw [← map_zpow]
    exact φ.apply_symm_apply _
  refine ⟨⟨hp, fun x => ?_, φ.symm.surjective.pathConnectedSpace φ.symm.continuous, fun a b => ?_,
    fun n a ha => hfree n (φ a) ?_⟩, fun L hKL γ hγ hpγ => φ.injective ?_⟩
  · obtain ⟨y, hy⟩ := hs x
    exact ⟨φ.symm y, by rw [← hφ, φ.apply_symm_apply, hy]⟩
  · rw [← hφ, ← hφ, hfib]
    exact exists_congr fun n => by rw [← hpow, φ.injective.eq_iff]
  · rw [← hpow, ha]
  · rw [hpow]
    exact hL L hKL (fun s => φ (γ s)) (φ.continuous.comp hγ) fun s => by rw [hφ, hpγ]

/-- The fundamental group of an infinite cyclic covering of a knot complement is the commutator
subgroup. -/
theorem range_map_eq_commutator {t : E ≃ₜ E} (h : IsInfiniteCyclicCovering p t) (e : E) :
    (FundamentalGroup.map ⟨p, h.1.continuous⟩ e).range =
      commutator (FundamentalGroup K.complement (p e)) := by
  have := h.2.2.1
  obtain ⟨ψ, hψ, hker, -⟩ := h.1.exists_monodromy_eq_zpow h.2.1 h.2.2.2.1
    (fun n hn => h.2.2.2.2 n e (by rw [hn]; rfl)) e
  have := K.isCyclic_abelianization_fundamentalGroup_complement (p e)
  rw [← hker]
  exact MonoidHom.ker_eq_commutator_of_isCyclic_abelianization ψ hψ

/-- **The covering of the linking number is the universal abelian cover** of the knot complement
`X`: the map `p : E → X` has a transformation `t` that makes it the covering of the linking number
exactly when it is a covering by a path connected space whose fundamental group is the commutator
subgroup of `π₁(X)`, the kernel of `π₁(X) → H₁(X; ℤ)`. -/
theorem exists_isLinkingNumberCovering_iff :
    (∃ t : E ≃ₜ E, Knot.IsLinkingNumberCovering K p t) ↔
      ∃ hp : IsCoveringMap p, PathConnectedSpace E ∧ ∀ e : E,
        (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range =
          commutator (FundamentalGroup K.complement (p e)) := by
  constructor
  · rintro ⟨t, h⟩
    exact ⟨h.1.1, h.1.2.2.1, range_map_eq_commutator h.1⟩
  · rintro ⟨hp, hE, hr⟩
    obtain ⟨E', _, p', t, h⟩ := Knot.exists_isLinkingNumberCovering K
    have := h.1.2.2.1
    have : LocallyPathConnectedSpace K.complement :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) K.complement
    have := hp.locallyPathConnectedSpace
    have := h.1.1.locallyPathConnectedSpace
    obtain ⟨e⟩ := hE.nonempty
    obtain ⟨e', he'⟩ := h.1.2.1 (p e)
    have hr' : ∀ {F : Type} [TopologicalSpace F] {q : F → K.complement} (hq : Continuous q)
        {x : K.complement} (a : F) (ha : q a = x), (FundamentalGroup.map ⟨q, hq⟩ a).range =
          commutator (FundamentalGroup K.complement (q a)) →
        (FundamentalGroup.mapOfEq ⟨q, hq⟩ ha).range =
          commutator (FundamentalGroup K.complement x) := by
      intro F _ q hq x a ha h
      subst ha
      rwa [Hurewicz.mapOfEq_rfl]
    obtain ⟨φ, hφ, -⟩ := hp.exists_homeomorph_of_range_eq h.1.1 (x := p e) ⟨e, rfl⟩ ⟨e', he'⟩
      ((hr' hp.continuous e rfl (hr e)).trans
        (hr' h.1.1.continuous e' he' (range_map_eq_commutator h.1 e')).symm)
    exact ⟨_, isLinkingNumberCovering_comp h φ hp hφ⟩

/-- An infinite cyclic covering of a knot complement is the covering of the linking number, for
its transformation `t` or for the inverse of `t`. -/
theorem isLinkingNumberCovering_or_inv {t : E ≃ₜ E} (h : IsInfiniteCyclicCovering p t) :
    Knot.IsLinkingNumberCovering K p t ∨ Knot.IsLinkingNumberCovering K p t⁻¹ := by
  obtain ⟨s, hs⟩ := exists_isLinkingNumberCovering_iff.2
    ⟨h.1, h.2.2.1, range_map_eq_commutator h⟩
  have := h.2.2.1
  obtain ⟨e⟩ := this.nonempty
  rcases h.1.eq_or_eq_inv_of_apply_eq_iff h.2.2.2.1
    (fun n hn => h.2.2.2.2 n e (by rw [hn]; rfl)) hs.1.2.2.2.1 with rfl | rfl
  exacts [Or.inl hs, Or.inr hs]

open ContinuousMap.infiniteCyclicCover in
/-- **The fibre product with the line is the covering of the linking number.**  For a map `φ` of
the complement of a knot to the circle `ℝ / ℤ` that is onto on fundamental groups, the cover
`knotInfiniteCyclicCover` is the covering of the linking number, and one of the two shifts is the
covering transformation of a positive meridian. -/
theorem isLinkingNumberCovering_knotInfiniteCyclicCover (x₀ : ↥(Set.range (K.toCircle 0))ᶜ) (φ) :
    Knot.IsLinkingNumberCovering K (K.complRangeToCircleHomeomorph ∘
        (knotInfiniteCyclicCover (K.toCircle 0) x₀ φ).hom) (downShift φ.1).symm ∨
      Knot.IsLinkingNumberCovering K (K.complRangeToCircleHomeomorph ∘
        (knotInfiniteCyclicCover (K.toCircle 0) x₀ φ).hom) (downShift φ.1) := by
  have := K.pathConnectedSpace_compl_range_toCircle
  have hE : PathConnectedSpace (knotInfiniteCyclicCover (K.toCircle 0) x₀ φ).left :=
    AddCircle.pathConnectedSpace_pullback φ.1
      ((AddCircle.surjective_inducedClassOfMap_comp_iff φ.1 x₀).1 φ.2)
  exact isLinkingNumberCovering_or_inv (t := (downShift φ.1).symm)
    ⟨(AddCircle.isCoveringMap_pullback_fst φ.1).homeomorph_comp K.complRangeToCircleHomeomorph,
      K.complRangeToCircleHomeomorph.surjective.comp (AddCircle.pullback_fst_surjective φ.1), hE,
      fun e e' => K.complRangeToCircleHomeomorph.injective.eq_iff.trans
        (AddCircle.pullback_fst_eq_iff φ.1 e e'),
      fun _ _ h => AddCircle.eq_zero_of_pullbackShift_zpow_apply_eq one_ne_zero φ.1 h⟩

end Checks.UniversalAbelianCover
