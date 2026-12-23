/-
Lemmas only: the value of a curve with closed components off the chains.
-/
import Canon.Lemmas.BareCurves.BoundaryFamilies
import Canon.Lemmas.BareCurves.ReducedValue
import Canon.Lemmas.BareCurves.Value.CurveSum
import Canon.Lemmas.BareCurves.Value.Summands

/-!
# Closed components off the chains

A closed surface that does not meet the chains contributes a sign and a power of `z` to the value of
a curve.

## Main result

* `BareCurves.ChainSystem.value_sum_of_closed`: the value of the disjoint union of a curve and such
  a closed surface.
-/

open AlgebraicTopology Homfly Manifold Metric Set SkeinCount
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

namespace ChainSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {F : Set ℂ} {ι : Type} [Fintype ι] {part : R3 → ι}
  {J : ℝ → EndoField E X} {i : SkeinCount.thickening F → X} {R V : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] {a : ι → Rˣ} {z : Rˣ} {b : BareMap (∅ : Set X) → R}
  {Φ : ClosedLink F → V}

/-- **The value of a disjoint union** with a closed surface that does not meet the chains. -/
theorem value_sum_of_closed (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (C : ChainSystem part J i)
    (hΦ : IsSkeinValue part a (z : R) Φ) {t : ℝ} {u v : BareMap (range i)}
    (hw : IsClean E (u.sum v)) (hw' : IsEdgeHolomorphic (J t) (u.sum v).toFun)
    (hu : (𝓡∂ 2).boundary u.carrier = ∅) (h0 : ∀ k, C.hits k (t, 0) u univ = 0)
    (hv : v ∈ BareMap.reduced (range i))
    (hb : ∀ (p : u.carrier) (hp : Sum.inl p ∉ openPart (u.sum v).carrier),
      b (closedComponent (u.sum v) (.inl p) hp) = 0) :
    C.value a z b Φ (t, u.sum v) =
      (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K)) •
        ((z ^ (-eulerCharacteristic u.carrier) : Rˣ) : R) • C.value a z b Φ (t, v) := by
  -- a direction to which the boundary is not tangent
  obtain ⟨η, ⟨-, hη⟩, hs, -⟩ := C.exists_isSkew hi hw.1 hw.2.2.1 t (m := 0)
    (x := EuclideanSpace.single 0 1) (y := EuclideanSpace.single 1 1)
    (LinearIndependent.pair_iff.2 fun a b h => ⟨by simpa using congrArg (fun w => w 0) h,
      by simpa using congrArg (fun w => w 1) h⟩) isOpen_univ ⟨0, trivial, mem_ball_self one_pos⟩
  have hu' (p : u.carrier) : p ∈ (𝓡∂ 2).interior u.carrier := by
    rw [← ModelWithCorners.compl_boundary, hu]
    exact id
  have h1 := C.finprod_factor_mul (a := a) hi hw hw' hη hs (b := b) fun p hp => by
    obtain p | p := p
    · exact hb p hp
    · obtain ⟨q, hq, hq'⟩ := hv p
      exact absurd ⟨.inr q, continuous_inr.image_connectedComponent_subset p ⟨q, hq, rfl⟩,
        inr_mem_boundary_iff.2 hq'⟩ hp
  have h2 := C.finprod_factor_mul (a := a) (b := b) hi hw.of_sum.2 hw'.of_sum.2 hη hs.of_sum.2
    fun p hp => absurd (hv p) hp
  have h3 : C.boundaryClass Φ (t, η) (u.sum v) = C.boundaryClass Φ (t, η) v := by
    obtain ⟨D, hD, hD'⟩ := C.exists_boundaryClass_eq hi hΦ hw hs
    obtain ⟨D₁, hD₁, hD₁'⟩ := C.exists_boundaryClass_eq hi hΦ hw.of_sum.2 hs.of_sum.2
    rw [hD', hD₁']
    refine hΦ.isotopic _ _ (AnnulusLoop.isotopic_of_points_eq _ _
      ((hD.trans (boundaryPoints_sum _ _ u v)).trans ((union_eq_right.2 ?_).trans hD₁.symm)))
    rintro q ⟨p, hp, -⟩
    exact (hu ▸ hp : p ∈ (∅ : Set u.carrier)).elim
  have h4 (k) : C.hits k (t, η) (u.sum v) univ = C.hits k (t, η) v univ := by
    rw [C.hits_sum hi hw hw' hη hs k, C.hits_eq_of_notMem
      (fun p m _ h => hw.of_sum.1.2.2.2 p (hu' p) ⟨m, h.symm⟩) t hη (mem_ball_self one_pos), h0,
      zero_add]
  rw [C.value_eq_valueAt hi hpart hΦ hw hw' hη hs,
    C.value_eq_valueAt hi hpart hΦ hw.of_sum.2 hw'.of_sum.2 hη hs.of_sum.2, valueAt, valueAt, h3,
    Units.smul_def, Units.smul_def, Units.smul_def, smul_smul, smul_smul, smul_smul, Units.val_mul,
    Units.val_mul, mul_left_comm, h1, mul_mul_mul_comm, h2, ← Int.cast_smul_eq_zsmul R, smul_smul,
    finprod_closedSign_sum, eulerCharacteristic_sum, neg_add, zpow_add]
  simp only [h4, Units.val_mul, Int.cast_mul]
  congr 1
  ring

end ChainSystem

end BareCurves
