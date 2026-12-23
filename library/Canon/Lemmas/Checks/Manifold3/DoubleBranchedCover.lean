/-
The loops that lift to loops in the double branched cover of a knot.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Knot.BranchedCoverUnique

/-!
# The subgroup of the double branched cover of a knot

The double cyclic branched cover of a knot `K` in the 3-sphere is built from the covering of the
complement whose group is the kernel of the homomorphism to `ℤ/2` that reduces the homology class
of a loop.  Here the cover is a map `p` with given local models, and the kernel is computed: a
loop of the complement lifts to a loop exactly when its class in the first homology group, an
infinite cyclic group, is even.

## Main result

* `Checks.DoubleBranchedCover.exists_lift_iff_even`: the loops that lift to loops.
-/

open Manifold3 Metric Set
open scoped Manifold unitInterval

namespace Checks.DoubleBranchedCover

/-- **A loop in the complement of a knot lifts to a loop of the double branched cover exactly
when its homology class is even.**  The homology class is the value of a homomorphism `φ` of the
knot group onto the integers, which is the abelianisation up to sign. -/
theorem exists_lift_iff_even (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {M : Type*} [TopologicalSpace M] {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsDoubleBranchedCover p K.carrier) {a : M} {x : ↥K.complement} (ha : p a = x)
    {φ : FundamentalGroup ↥K.complement x →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    (γ : Path x x) :
    (∃ Γ : Path a a, ∀ t, p (Γ t) = γ t) ↔
      Even (φ (FundamentalGroup.fromPath (.mk γ))).toAdd := by
  have hpc : PathConnectedSpace ↥(K.carrierᶜ) := Knot.Link.pathConnectedSpace_complement_knot K
  have := BranchedCover.pathConnectedSpace_preimage_compl h
    ⟨K 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  have cov := BranchedCover.isCoveringMap_restrictPreimage h
  let e : K.carrierᶜ.restrictPreimage p ⁻¹' {x} :=
    ⟨⟨a, by rw [mem_preimage, ha]; exact x.2⟩, Subtype.ext ha⟩
  obtain ⟨χ, hχ, hχe⟩ := cov.exists_monoidHom_zmod_two
    (BranchedCover.natCard_fiber_restrictPreimage h x) e
  let r : Multiplicative ℤ →* Multiplicative (ZMod 2) := (Int.castAddHom (ZMod 2)).toMultiplicative
  have hr1 : r (.ofAdd 1) ≠ 1 := by decide
  obtain rfl := Knot.Link.monoidHom_zmod_two_eq_of_knot K x hχ (χ' := r.comp φ) fun hr => by
    obtain ⟨g, hg⟩ := hφ (.ofAdd 1)
    exact hr1 (hg ▸ DFunLike.congr_fun hr g)
  have hz : r (φ (FundamentalGroup.fromPath (.mk γ))) = 1 ↔
      Even (φ (FundamentalGroup.fromPath (.mk γ))).toAdd :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).trans even_iff_two_dvd.symm
  refine Iff.trans ⟨?_, fun hm => ?_⟩ ((hχe _).trans hz)
  · rintro ⟨Γ, hΓ⟩
    have hmem : ∀ t, Γ t ∈ p ⁻¹' K.carrierᶜ := fun t => by
      rw [mem_preimage, hΓ]
      exact (γ t).2
    have h1 := cov.monodromy_mk_eq_of_lift γ e (Γ := fun t => ⟨Γ t, hmem t⟩)
      (Γ.continuous.subtype_mk hmem) (fun t => Subtype.ext (hΓ t)) (Subtype.ext Γ.source)
    exact Subtype.ext (h1.trans (Subtype.ext Γ.target))
  · let γ' : C(I, ↥(K.carrierᶜ)) := γ.toContinuousMap
    have h0 : γ' 0 = K.carrierᶜ.restrictPreimage p e := γ.source.trans e.2.symm
    have hΓ : ∀ t, K.carrierᶜ.restrictPreimage p (cov.liftPath γ' e h0 t) = γ t :=
      congr_fun (cov.liftPath_lifts γ' e h0)
    have h1 := cov.monodromy_mk_eq_of_lift γ e (cov.liftPath γ' e h0).continuous hΓ
      (cov.liftPath_zero ..)
    exact ⟨⟨⟨fun t => (cov.liftPath γ' e h0 t).1, by fun_prop⟩,
      congrArg Subtype.val (cov.liftPath_zero ..),
      congrArg Subtype.val (h1.symm.trans (congrArg Subtype.val hm))⟩,
      fun t => congrArg Subtype.val (hΓ t)⟩

end Checks.DoubleBranchedCover
