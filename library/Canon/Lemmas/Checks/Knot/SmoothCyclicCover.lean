/-
Smooth cyclic branched covers and the coverings of the complement of the knot.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.RootCoverSmooth
import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftedKnot
import Canon.Lemmas.Checks.Knot.CyclicCovers

/-!
# Smooth cyclic branched covers come from coverings of the complement

Let `K` be a knot in the 3-sphere and `n ≥ 1`.  The fundamental group of the complement maps onto
its first homology, which is infinite cyclic, and so onto `ℤ / n`.  The covering of the complement
with the kernel of this map as its group is the part off the knot of the smooth `n`-fold cyclic
branched cover, and no other connected covering is.

## Main results

* `Checks.SmoothCyclicCover.range_eq_ker_iff`
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SmoothCyclicCover

open Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℕ}

/-- The elements whose class in an infinite cyclic abelianisation is divisible by `n` form the
kernel of the reduction modulo `n`. -/
theorem kerModPow_eq_ker {G : Type*} [Group G] (φ : Abelianization G ≃* Multiplicative ℤ) :
    Abelianization.kerModPow G n = ((Int.castAddHom (ZMod n)).toMultiplicative.comp
      (φ.toMonoidHom.comp Abelianization.of)).ker := by
  ext a
  have h : a ∈ ((Int.castAddHom (ZMod n)).toMultiplicative.comp
      (φ.toMonoidHom.comp Abelianization.of)).ker ↔
      (n : ℤ) ∣ (φ (Abelianization.of a)).toAdd := by
    rw [MonoidHom.mem_ker, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Multiplicative.toAdd.injective.eq_iff.symm
  rw [h]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(φ b).toAdd, ?_⟩
    rw [← hb, powMonoidHom_apply, map_pow, toAdd_pow, nsmul_eq_mul]
  · rintro ⟨j, hj⟩
    refine ⟨φ.symm (Multiplicative.ofAdd j), φ.injective (Multiplicative.toAdd.injective ?_)⟩
    rw [powMonoidHom_apply, map_pow, φ.apply_symm_apply, toAdd_pow, hj, toAdd_ofAdd, nsmul_eq_mul]

/-- **The definition by the covering of the complement.**  A covering map of a connected space `E`
onto the complement of the knot has as its group the kernel of the map of the knot group onto its
first homology `ℤ` and on to `ℤ / n` exactly when `E` is the part off the knot of a smooth `n`-fold
cyclic branched cover. -/
theorem range_eq_ker_iff [NeZero n] {E : Type*} [TopologicalSpace E] [ConnectedSpace E]
    {q : E → ↥K.carrierᶜ} (hq : IsCoveringMap q) (e : E)
    (φ : Abelianization (FundamentalGroup ↥K.carrierᶜ (q e)) ≃* Multiplicative ℤ) :
    (FundamentalGroup.map ⟨q, hq.continuous⟩ e).range =
        ((Int.castAddHom (ZMod n)).toMultiplicative.comp
          (φ.toMonoidHom.comp Abelianization.of)).ker ↔
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
        (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (j : E → M),
        IsSmoothCyclicBranchedCover n K o p ∧ IsOpenEmbedding j ∧ range j = p ⁻¹' K.carrierᶜ ∧
          ∀ x, p (j x) = q x := by
  rw [← kerModPow_eq_ker φ]
  have hO : IsOpen K.carrierᶜ := K.isClosed_carrier.isOpen_compl
  constructor
  · intro hr
    obtain ⟨M, _, _, _, o, p, h⟩ := K.exists_isSmoothCyclicBranchedCover n
    have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
    have : LocallyPathConnectedSpace ↥K.carrierᶜ := hO.locallyPathConnectedSpace
    have : LocallyPathConnectedSpace E := hq.locallyPathConnectedSpace
    have : PathConnectedSpace E := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have hQ := h.1.isCoveringMapOn.isCoveringMap_restrictPreimage
    have : LocallyPathConnectedSpace ↥(p ⁻¹' K.carrierᶜ) := hQ.locallyPathConnectedSpace
    have : ConnectedSpace ↥(p ⁻¹' K.carrierᶜ) :=
      isConnected_iff_connectedSpace.1 h.1.isConnected_preimage_compl
    have : PathConnectedSpace ↥(p ⁻¹' K.carrierᶜ) :=
      pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨x, hx⟩ := IsSmoothCyclicBranchedCover.surjective h (q e).1
    obtain ⟨ψ, hψ, -⟩ := hq.exists_homeomorph_of_range_eq hQ (x := q e) ⟨e, rfl⟩
      ⟨⟨x, by rw [mem_preimage, hx]; exact (q e).2⟩, Subtype.ext hx⟩
      ((CyclicCovers.range_mapOfEq ⟨q, hq.continuous⟩ _ hr).trans
        (CyclicCovers.range_mapOfEq _ _ (h.1.range_map _)).symm)
    refine ⟨M, inferInstance, inferInstance, inferInstance, o, p, fun x => (ψ x).1, h,
      (hO.preimage h.1.continuous).isOpenEmbedding_subtypeVal.comp ψ.isOpenEmbedding, ?_,
      fun x => congrArg Subtype.val (hψ x)⟩
    rw [show (fun x => (ψ x).1) = Subtype.val ∘ ψ from rfl, ψ.surjective.range_comp,
      Subtype.range_coe]
  · rintro ⟨M, _, _, _, o, p, j, hp, hj, hjr, hjp⟩
    let J : E ≃ₜ ↥(p ⁻¹' K.carrierᶜ) :=
      hj.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hjr)
    let P : C(↥(p ⁻¹' K.carrierᶜ), ↥K.carrierᶜ) :=
      ⟨K.carrierᶜ.restrictPreimage p, hp.1.continuous.restrictPreimage⟩
    obtain rfl : q = fun x => P (J x) := funext fun x => Subtype.ext (hjp x).symm
    refine Eq.trans ?_ (hp.1.range_map (J e))
    ext g
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨FundamentalGroup.map ⟨J, J.continuous⟩ e c,
        (FundamentalGroup.map_comp_apply P ⟨J, J.continuous⟩ e c).symm⟩
    · rintro ⟨d, rfl⟩
      obtain ⟨c, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective J e).2 d
      exact ⟨c, FundamentalGroup.map_comp_apply P ⟨J, J.continuous⟩ e c⟩

end Checks.SmoothCyclicCover
