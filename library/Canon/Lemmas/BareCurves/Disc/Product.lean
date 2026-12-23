/-
The value of a curve above the plane of a circle and a curve below it.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Coefficients
import Canon.Lemmas.BareCurves.BoundaryFamilies
import Canon.Lemmas.BareCurves.Brane.Embedding
import Canon.Lemmas.BareCurves.Disc.Frame
import Canon.Lemmas.BareCurves.Disc.Hits
import Canon.Lemmas.BareCurves.PhaseLinks
import Canon.Lemmas.BareCurves.Value.CurveSum
import Canon.Lemmas.BareCurves.Value.Summands
import Canon.Lemmas.BareCurves.ValueField
import Canon.Lemmas.Homfly.Annulus.HeightProduct

/-!
# Values of curves above and below the plane of a circle

The boundary of a curve above the plane lies below the boundary of a curve below it, in the
coordinates of the shifted conormal.  So the link of both is a product in the skein of the ring.

## Main results

* `BareCurves.ChainSystem.value_eq_of_mem_reduced`: the value of a curve without closed components.
* `BareCurves.exists_value_sum`: the value of the union of two such curves.
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount SkeinsOnBranes.Flat Topology
open Homfly hiding thickening
open KnotContact
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- **The value of a curve without closed components**, in any direction to which its boundary is
not tangent. -/
theorem ChainSystem.value_eq_of_mem_reduced {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {F : Set ℂ} {ι : Type} [Fintype ι]
    {part : EuclideanSpace ℝ (Fin 3) → ι} {J : ℝ → EndoField E X} {i : thickening F → X}
    (C : ChainSystem part J i) (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p) {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] {a : ι → Rˣ} {z : Rˣ} {b : BareMap (∅ : Set X) → R}
    {Φ : ClosedLink F → V} (hΦ : IsSkeinValue part a (z : R) Φ) {u : BareMap (range i)} {t : ℝ}
    (hu : IsClean E u) (hu' : IsEdgeHolomorphic (J t) u.toFun) (hr : u ∈ BareMap.reduced (range i))
    {η : EuclideanSpace ℝ (Fin 3)} (hη : η ∈ ball 0 1) (h : C.IsSkew (t, η) u) :
    C.value a z b Φ (t, u) = (z ^ (-eulerCharacteristic u.carrier) *
      ∏ k, a k ^ C.hits k (t, η) u univ) • C.boundaryClass Φ (t, η) u := by
  have h1 : ∃ η ∈ ball 0 1, C.IsSkew (t, η) u := ⟨η, hη, h⟩
  have h2 : openPart u.carrier = univ := eq_univ_of_forall hr
  rw [ChainSystem.value, dif_pos h1, C.valueAt_eq_valueAt hi hpart hΦ hu hu' h1.choose_spec.1 hη
    h1.choose_spec.2 h, ChainSystem.valueAt, h2, finprod_eq_one_of_forall_eq_one, one_smul]
  exact fun K => dif_pos (h2 ▸ mem_univ _)

variable {β : ℝ}

/-- The heights of the covectors of the shifted conormal are those of the ring, with the other
sign. -/
private theorem height_eq (hβ : 0 < β) {m : thickening phaseRegion}
    (hm : (circleBrane β m).2 2 ≠ 0) :
    phasePart m ≠ 0 ∧ (circleBrane β m).2 2 = -(m : EuclideanSpace ℝ (Fin 3)) 2 := by
  have h := (isConormalFrame_planeCircle hβ).1
  have h0 : phasePart m ≠ 0 := fun h0 => hm (by simp [circleBrane, phaseBrane, h0])
  refine ⟨h0, ?_⟩
  have h1 := (inner_conormalPoint_zero h (torusCoord 0 m)).1
  have h2 : circleBrane β m = conormalPoint planeCircle (fun _ => β) 1 circleNormal circleRadius
      0 0 0 (torusCoord 0 m) := if_neg h0
  have h3 (y : Space) : ⟪y, circleNormal (torusCoord 0 m).1⟫ = -y 2 := by
    simp [circleNormal, PiLp.inner_apply, Fin.sum_univ_three]
  rw [h2, ← neg_eq_iff_eq_neg, ← h3, h1]
  exact one_mul _

/-- The boundary of a curve that does not meet the plane, as a link in the ring. -/
private theorem exists_ringLink (hβ : 0 < β) {u : BareMap (range (circleBrane β))}
    (hu : ∀ p, (u.toFun p).2 2 ≠ 0) {V : ∀ m : thickening phaseRegion, TangentSpace (𝓡 3) m}
    {L : ClosedLink phaseRegion}
    (hL : L.1.points = boundaryPoints (E := Phase) (circleBrane β) V u.toFun) :
    ∃ D : ClosedLink Annulus.region, L.1.points = D.1.points ∧
      ∀ q ∈ D.1.points, ∃ p, (u.toFun p).2 2 = -q.1 2 := by
  have h1 : ∀ q ∈ L.1.points, ∃ p, ∃ h : q.1 ∈ thickening phaseRegion,
      circleBrane β ⟨q.1, h⟩ = u.toFun p := by
    rw [hL]
    rintro _ ⟨p, -, m, w, a, e, b, hm, -, -, -, rfl⟩
    exact ⟨p, m.2, hm⟩
  obtain ⟨D₀, D, hD⟩ := exists_points_eq_pushUnion L
  rw [points_pushUnion_phaseInclude] at hD
  have h2 : D₀.1.points = ∅ := eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨p, h, hp⟩ := h1 _ (hD.ge (.inl (mem_image_of_mem (pushPoints discInverse) hq)))
    refine (height_eq hβ (hp ▸ hu p)).1 (if_pos ?_)
    exact (norm_shadow_discInverse_lt q.1).trans (by norm_num)
  rw [h2, image_empty, empty_union] at hD
  refine ⟨D, hD, fun q hq => ?_⟩
  obtain ⟨p, h, hp⟩ := h1 q (hD.ge hq)
  exact ⟨p, hp ▸ (height_eq hβ (hp ▸ hu p)).2⟩

/-- The threefold is an embedding. -/
private theorem isSmoothEmbedding_circleBrane (hβ : 0 < β) :
    Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, Phase) ∞ (circleBrane β) := by
  have hL := (isLagrangianEmbedding_phaseBrane (isConormalFrame_planeCircle hβ).1).1.1
  exact ⟨isImmersion_of_injective_mfderiv (by simp) hL.contMDiff hL.injective_mfderiv,
    hL.isEmbedding⟩

/-- The value of a curve that does not meet the plane. -/
private theorem exists_value_eq (hβ : 0 < β) {J : EndoField Phase Phase}
    (S : ChainSystem phasePart (fun _ => J) (circleBrane β)) {z : Scalarsˣ} {M : ℤ}
    {Φ : ClosedLink phaseRegion → CountSkein Annulus.region}
    (hΦ : IsSkeinValue phasePart ![rootVar ^ M, framingVar] (z : Scalars) Φ)
    (hΦ' : ∀ L D, L.1.points = D.1.points → Φ L = linkClass D) {u : BareMap (range (circleBrane β))}
    (hu : IsClean Phase u) (hu' : IsEdgeHolomorphic J u.toFun)
    (hr : u ∈ BareMap.reduced (range (circleBrane β))) (hy : ∀ p, (u.toFun p).2 2 ≠ 0)
    {η : EuclideanSpace ℝ (Fin 3)} (hη : η ∈ ball 0 1) (h : S.IsSkew (0, η) u) :
    ∃ D : ClosedLink Annulus.region,
      D.1.points = boundaryPoints (E := Phase) (circleBrane β) (fun m => S.direction (0, η) m)
        u.toFun ∧
      (∀ q ∈ D.1.points, ∃ p, (u.toFun p).2 2 = -q.1 2) ∧
      S.value ![rootVar ^ M, framingVar] z 1 Φ (0, u) = ((z ^ (-eulerCharacteristic u.carrier) *
        (rootVar ^ (M * S.hits 0 (0, 0) u univ) * framingVar ^ S.hits 1 (0, η) u univ) :
          Scalarsˣ) : Scalars) • linkClass D := by
  have hi := isSmoothEmbedding_circleBrane hβ
  have hpart : ∀ p ∈ Homfly.thickening phaseRegion, ∀ᶠ q in 𝓝 p, phasePart q = phasePart p := by
    intro p hp
    have h1 := (thickening phaseRegion).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨p, hp⟩
    exact h1.ge (eventually_phasePart_eq ⟨p, hp⟩)
  obtain ⟨L, hL, hL'⟩ := S.exists_boundaryClass_eq hi hΦ hu h
  obtain ⟨D, hD, hD'⟩ := exists_ringLink hβ hy hL
  refine ⟨D, hD.symm.trans hL, hD', ?_⟩
  rw [S.value_eq_of_mem_reduced hi hpart hΦ hu hu' hr hη h, hL', hΦ' L D hD, Units.smul_def,
    Fin.prod_univ_two, zpow_mul]
  rw [S.hits_eq_of_notMem (fun p m hm hp => (height_eq hβ (hp ▸ hy p)).1 hm) 0 hη
      (mem_ball_self one_pos)]
  rfl

/-- The factors of two links and of their product. -/
private theorem smul_apply_eq {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (f : V →ₗ[R] V →ₗ[R] V) (z r a : Rˣ) (χ χ' n h h' m m' : ℤ) (x y : V) :
    ((z ^ (-(χ + χ')) * (r ^ n * a ^ (h + h')) : Rˣ) : R) • f x y =
      ((r ^ n : Rˣ) : R) • f (((z ^ (-χ) * (r ^ (0 * m) * a ^ h) : Rˣ) : R) • x)
        (((z ^ (-χ') * (r ^ (0 * m') * a ^ h') : Rˣ) : R) • y) := by
  have h1 (x₁ x₂ x₃ x₄ x₅ : Rˣ) : x₁ * x₂ * (x₃ * (x₄ * x₅)) = x₃ * (x₂ * x₅) * (x₁ * x₄) := by
    ac_rfl
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul, ← Units.val_mul,
    ← Units.val_mul, neg_add, zpow_add, zpow_add, zero_mul, zero_mul, zpow_zero, one_mul, one_mul]
  exact congrArg (fun c : Rˣ => (c : R) • f x y) (h1 ..)

/-- **The value of a curve above the plane and one below it** is a product in the ring. -/
theorem exists_value_sum : ∃ ε : ℤˣ, ∀ β > 0, ∀ {J : EndoField Phase Phase}, phase.IsTamed J →
    ∀ S : ChainSystem phasePart (fun _ => J) (circleBrane β), (∀ u, S.hits 0 (0, 0) u univ =
      sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet fun _ => !₂[0, 0, 1])
        (zeroSheet (-fun _ => !₂[0, 0, 1])) u.toFun) →
    ∀ {z : Scalarsˣ}, (z : Scalars) = ↑rootVar - ↑rootVar⁻¹ →
    ∀ {Φ : ℤ → ClosedLink phaseRegion → CountSkein Annulus.region},
      (∀ M, IsSkeinValue phasePart ![rootVar ^ M, framingVar] (z : Scalars) (Φ M)) →
      (∀ M L D, L.1.points = D.1.points → Φ M L = linkClass D) →
      ∀ M u v, IsClean Phase (u.sum v) → IsEdgeHolomorphic J (u.sum v).toFun →
        u.sum v ∈ BareMap.reduced (range (circleBrane β)) → (∀ p, 0 < (u.toFun p).2 2) →
        (∀ p, (v.toFun p).2 2 < 0) → ∀ k l : ℤ, area u phase = k * (2 * Real.pi * β) →
          area v phase = l * (2 * Real.pi * β) →
            S.value ![rootVar ^ M, framingVar] z 1 (Φ M) (0, u.sum v) =
              ((rootVar ^ (ε * M * (k - l)) : Scalarsˣ) : Scalars) • Annulus.mul 1 framingVar⁻¹ _
                (S.value ![rootVar ^ (0 : ℤ), framingVar] z 1 (Φ 0) (0, u))
                (S.value ![rootVar ^ (0 : ℤ), framingVar] z 1 (Φ 0) (0, v)) := by
  obtain ⟨ε, hε⟩ := exists_sheetHits_eq_circle
  refine ⟨ε, fun β hβ J _ S hS z _ Φ hΦ hΦ' M u v hw hw' hr hu hv k l hk hl => ?_⟩
  have hi := isSmoothEmbedding_circleBrane hβ
  -- a direction to which the boundary is not tangent
  obtain ⟨η, ⟨-, hη⟩, hs, -⟩ := S.exists_isSkew hi hw.1 hw.2.2.1 0 (m := 0)
    (x := EuclideanSpace.single 0 1) (y := EuclideanSpace.single 1 1)
    (LinearIndependent.pair_iff.2 fun a b h => ⟨by simpa using congrArg (fun w => w 0) h,
      by simpa using congrArg (fun w => w 1) h⟩) isOpen_univ ⟨0, trivial, mem_ball_self one_pos⟩
  have h1 := S.hits_sum hi hw hw' hη hs 1
  have h0 := (hS (u.sum v)).trans (hε β hβ u v hw.of_sum.1.1 hw.of_sum.2.1 hu hv k l hk hl)
  obtain ⟨D₁, hD₁, hD₁', hu'⟩ := exists_value_eq hβ S (hΦ 0) (hΦ' 0) hw.of_sum.1 hw'.of_sum.1
    (mem_reduced_of_sum hr).1 (fun p => (hu p).ne') hη hs.of_sum.1
  obtain ⟨D₂, hD₂, hD₂', hv'⟩ := exists_value_eq hβ S (hΦ 0) (hΦ' 0) hw.of_sum.2 hw'.of_sum.2
    (mem_reduced_of_sum hr).2 (fun p => (hv p).ne) hη hs.of_sum.2
  obtain ⟨D, hD, -, h⟩ := exists_value_eq hβ S (hΦ M) (hΦ' M) hw hw' hr (by
    rintro (p | p)
    exacts [(hu p).ne', (hv p).ne]) hη hs
  have h2 : linkClass D = Annulus.mul 1 framingVar⁻¹ _ (linkClass D₁) (linkClass D₂) := by
    refine Annulus.mk_eq_mul_of_points_eq ?_ (fun q hq => ?_) fun q hq => ?_
    · rw [hD, hD₁, hD₂]
      exact boundaryPoints_sum _ _ u v
    · obtain ⟨p, hp⟩ := hD₁' q hq
      linarith [hu p]
    · obtain ⟨p, hp⟩ := hD₂' q hq
      linarith [hv p]
  rw [h, hu', hv', h2, h0, h1, eulerCharacteristic_sum, mul_left_comm M, ← mul_assoc (ε : ℤ)]
  exact smul_apply_eq (Annulus.mul 1 framingVar⁻¹ _) ..

end BareCurves
