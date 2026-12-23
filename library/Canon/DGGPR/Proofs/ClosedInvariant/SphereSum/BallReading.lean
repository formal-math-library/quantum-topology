/-
Surgery presentations that see balls whose centres lie off the graph.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.ChartReading
import Canon.Other.Proofs.Lemmas.Manifold.Graph.LoopAvoidance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumDescent

/-!
# A surgery presentation that sees balls holding coupons

Balls are seen in given charts by a surgery presentation whose new cores and point at infinity
avoid a graph, when each coupon of the graph lies inside the balls or is disjoint from them.  The
cores are first kept off the centres alone and pushed out of the balls; outside the balls they
are then moved off the graph one at a time, the balls and the cores already moved being fixed.

## Main results

* `DGGPR.SphereSum.exists_isIsotopicToIdIn_loops_off`: loops are moved off a graph outside a
  closed set.
* `DGGPR.SphereSum.exists_surgery_balls`: the presentation.
* `DGGPR.SphereSum.exists_periodRead`: two balls, seen in the standard chart and in the scaled
  chart of the pole.
-/

noncomputable section

open Set Function Topology Filter Metric
open Canon
open scoped Real Manifold ContDiff

namespace DGGPR.SphereSum

universe w z

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : ClosedOrientedManifold 3} {κ : Type w}
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type z}

/-- Disjoint loops off a closed set are moved off a graph by an isotopy that leaves the set alone,
when each coupon of the graph lies in the set or is disjoint from it. -/
theorem exists_isIsotopicToIdIn_loops_off
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) X.carrier) {B : Set X.carrier} (hB : IsClosed B)
    (hQ : ∀ q, T.1.coupon q '' Icc 0 1 ⊆ B ∨ Disjoint (T.1.coupon q '' Icc 0 1) B)
    {ι : Type*} [Finite ι] {k : ι → ℝ → X.carrier} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j))
    (hper : ∀ j, Periodic (k j) 1) (hd : Pairwise (Disjoint on fun j => range (k j)))
    (hkB : ∀ j, Disjoint (range (k j)) B) :
    ∃ D, IsIsotopicToIdIn (𝓡 3) Bᶜ D ∧ ∀ j t, D (k j t) ∉ T.1.image := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ D, IsIsotopicToIdIn (𝓡 3) Bᶜ D ∧
      ∀ j ∈ s, ∀ t, D (k j t) ∉ T.1.image by
    obtain ⟨D, hD, h⟩ := h Finset.univ
    exact ⟨D, hD, fun j => h j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, .id, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | @insert a s ha ih =>
    obtain ⟨D, hD, hoff⟩ := ih
    have hDB : ∀ x, x ∉ B → D x ∉ B := fun x hx => hD.mapsTo hx
    -- the loops already moved
    set M := ⋃ j ∈ s, range fun t => D (k j t)
    have hMc : IsClosed M := s.finite_toSet.isClosed_biUnion fun j _ => by
      have hp : Periodic (fun t => D (k j t)) 1 := fun t => congrArg D (hper j t)
      exact (Periodic.compact_of_continuous hp one_ne_zero
        (hD.contMDiff.continuous.comp (hk j).continuous)).isClosed
    have hMT : Disjoint M T.1.image := disjoint_iUnion₂_left.2 fun j hj =>
      disjoint_left.2 fun _ ⟨t, e⟩ hx => hoff j hj t ((show D (k j t) = _ from e) ▸ hx)
    set W := (B ∪ M)ᶜ
    have hW : IsOpen W := (hB.union hMc).isOpen_compl
    have hdW : ∀ t, D (k a t) ∈ W := fun t => by
      rintro (h | h)
      · exact hDB _ (disjoint_left.1 (hkB a) ⟨t, rfl⟩) h
      · obtain ⟨j, hj, u, e⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hd (ne_of_mem_of_not_mem hj ha)) ⟨u, rfl⟩
          ⟨t, hD.bijective.1 e.symm⟩
    obtain ⟨h, hh, hhoff⟩ := T.1.exists_isIsotopicToIdIn_loop_off hW
      (fun q => (hQ q).elim
        (fun hin => .inr (disjoint_left.2 fun x hx hxW => hxW (.inl (hin hx))))
        fun hout => .inl fun x hx => by
          rintro (h | h)
          · exact disjoint_left.1 hout hx h
          · obtain ⟨p, hp, rfl⟩ := hx
            exact disjoint_left.1 hMT h (T.1.coupon_mem_image q hp))
      (hD.contMDiff.comp (hk a)) (fun t => congrArg D (hper a t))
      fun x hx => by
        obtain ⟨t, rfl⟩ := hx.1
        exact hdW t
    refine ⟨h ∘ D, (hh.mono (compl_subset_compl.2 subset_union_left)).comp hD, fun j hj t => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hhoff t
    · show h (D (k j t)) ∉ T.1.image
      rw [hh.apply_of_notMem fun hm => hm (.inr (mem_iUnion₂.2 ⟨j, hj, t, rfl⟩))]
      exact hoff j hj t

/-- A connected manifold is surgery on a link with new cores and point at infinity off a given
finite set. -/
private theorem exists_surgery_avoiding_finite [ConnectedSpace X.carrier] {F : Set X.carrier}
    (hF : F.Finite) (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) X.carrier) :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ F) ∧ ψ SphereThree.northPole ∉ F := by
  obtain ⟨L, τ, ψ, σ, hτ, hg, -, -⟩ := exists_surgery_avoiding T
  let k : Fin L.numComponents ⊕ Unit → ℝ → X.carrier :=
    Sum.elim (fun i t => σ i (t, 0)) fun _ _ => ψ SphereThree.northPole
  have hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j) := by
    rintro (i | -)
    · exact fun t => ContMDiffAt.comp (g := σ i) t
        (hg.solid_localDiffeomorph i (t, 0)).contMDiffAt
        ((contDiff_id.prodMk contDiff_const).contMDiff t)
    · exact contMDiff_const
  have hper : ∀ j, Periodic (k j) 1 := by
    rintro (i | -) t
    · exact hg.solid_periodic i t 0
    · rfl
  have := hF.to_subtype
  obtain ⟨h, hh, hoff⟩ := exists_isIsotopicToIdIn_disjoint_periodic hF.isClosed
    (k := fun (x : F) (_ : ℝ) => (x : X.carrier)) (fun _ => contMDiff_const)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, rfl⟩) isOpen_univ (subset_univ _) hk hper
  obtain ⟨D, rfl⟩ := hh.exists_diffeomorph
  exact ⟨L, τ, _, _, hτ,
    hg.postcomp_diffeomorph D hh.isCompactlyIsotopicToId.isOrientationPreserving,
    fun i t => disjoint_left.1 (hoff (.inl i)) ⟨_, ⟨t, rfl⟩, rfl⟩,
    disjoint_left.1 (hoff (.inr ())) ⟨_, ⟨0, rfl⟩, rfl⟩⟩

/-- **A presentation that sees balls holding coupons.**  If the centres of disjoint positive balls
of a connected manifold are off a graph whose coupons lie inside the balls or are disjoint from
them, the manifold is surgery on a link that misses given disjoint balls of the sphere, which are
carried onto the balls as their charts say; the new cores avoid the graph, and so does the point
at infinity unless it lies in one of the balls. -/
theorem exists_surgery_balls [ConnectedSpace X.carrier]
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) X.carrier)
    {l : ℕ} {φ : Fin l → E3 → X.carrier}
    (hφ : ∀ j, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ j) ∧ Injective (φ j) ∧
      IsOrientationPreserving (standardOrientation 3) X.orientation (φ j))
    (hφd : Pairwise (Disjoint on fun j => φ j '' closedBall 0 4))
    (hQ : ∀ q, (∃ j, T.1.coupon q '' Icc 0 1 ⊆ φ j '' ball 0 4) ∨
      ∀ j, Disjoint (T.1.coupon q '' Icc 0 1) (φ j '' closedBall 0 4))
    {k : Fin l → E3 → SphereThree} (hk : ∀ j, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (k j) ∧
      Injective (k j) ∧
      IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3) (k j))
    (hkd : Pairwise (Disjoint on fun j => k j '' closedBall 0 4)) :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ T.1.image) ∧
      (∀ j, ∀ v ∈ closedBall (0 : E3) 4, k j v ∉ L.toLink.sphereImage ∧ ψ (k j v) = φ j v) ∧
      ((∀ j, SphereThree.northPole ∉ k j '' closedBall 0 4) →
        ψ SphereThree.northPole ∉ T.1.image) := by
  classical
  -- cores and pole off the centres, then out of the balls
  set F : Set X.carrier := range fun j => φ j 0
  have hcentre : ∀ j, ∀ v ∈ closedBall (0 : E3) 4, φ j v ∈ F → v = 0 := by
    rintro j v hv ⟨i, e⟩
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hφd hij) ⟨0, mem_closedBall_self (by norm_num), rfl⟩ ⟨v, hv, e.symm⟩
    exact (hφ i).2.1 e.symm
  obtain ⟨L₀, τ₀, ψ₀, σ₀, hτ₀, hg₀, hc₀, hp₀⟩ :=
    exists_surgery_avoiding_finite (finite_range fun j => φ j 0) T
  obtain ⟨L, τ, ψ, σ, hτ, hg, hcore, hball, hpole⟩ :=
    exists_surgery_charts (F := F) (finite_range _).isClosed hτ₀ hg₀ hc₀ hp₀ hφ
      (fun j => mem_range_self j) (fun j v hv hm s _ => by
        rw [hcentre j v hv hm, smul_zero]
        exact mem_range_self j) hφd hk hkd
  -- cores and pole off the graph, outside the balls
  set B := ⋃ j, φ j '' closedBall (0 : E3) 4
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j =>
    ((isCompact_closedBall 0 4).image (hφ j).1.contMDiff.continuous).isClosed
  have hcoreB : ∀ i t, σ i (t, 0) ∉ B := fun i t h => by
    obtain ⟨j, v, hv, e⟩ := mem_iUnion.1 h
    exact hg.core_notMem i t ⟨k j v, (hball j v hv).1, (hball j v hv).2.trans e⟩
  let U := PLift (∀ j, SphereThree.northPole ∉ k j '' closedBall (0 : E3) 4)
  let c : Fin L.numComponents ⊕ U → ℝ → X.carrier :=
    Sum.elim (fun i t => σ i (t, 0)) fun _ _ => ψ SphereThree.northPole
  have hc : ∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (c a) := by
    rintro (i | -)
    · exact fun t => ContMDiffAt.comp (g := σ i) t
        (hg.solid_localDiffeomorph i (t, 0)).contMDiffAt
        ((contDiff_id.prodMk contDiff_const).contMDiff t)
    · exact contMDiff_const
  have hcp : ∀ a, Periodic (c a) 1 := by
    rintro (i | -) t
    · exact hg.solid_periodic i t 0
    · rfl
  have hN : SphereThree.northPole ∉ L.toLink.sphereImage := L.toLink.northPole_notMem_sphereImage
  have hcd : Pairwise (Disjoint on fun a => range (c a)) := by
    rintro (i | u) (i' | u') hne <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨t, rfl⟩ ⟨t', e⟩
    · exact hne (congrArg Sum.inl (hg.core_eq_imp _ _ t' t e).1.symm)
    · exact hg.core_notMem i t ⟨_, hN, e⟩
    · exact hg.core_notMem i' t' ⟨_, hN, e.symm⟩
    · exact hne (congrArg Sum.inr (Subsingleton.elim u u'))
  have hcB : ∀ a, Disjoint (range (c a)) B := by
    rintro (i | u) <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨t, rfl⟩ h
    · exact hcoreB i t h
    · obtain ⟨j, v, hv, e⟩ := mem_iUnion.1 h
      exact u.down j ⟨v, hv,
        hg.exterior_injective (hball j v hv).1 hN ((hball j v hv).2.trans e)⟩
  have : Finite U := Finite.of_subsingleton
  obtain ⟨D, hD, hoff⟩ := exists_isIsotopicToIdIn_loops_off T hB (fun q => (hQ q).imp
    (fun ⟨j, hj⟩ x hx => mem_iUnion.2 ⟨j, image_mono ball_subset_closedBall (hj hx)⟩)
    fun hout => disjoint_iUnion_right.2 hout) hc hcp hcd hcB
  obtain ⟨D, rfl⟩ := hD.exists_diffeomorph
  refine ⟨L, τ, D ∘ ψ, fun i => D ∘ σ i, hτ,
    hg.postcomp_diffeomorph D hD.isCompactlyIsotopicToId.isOrientationPreserving,
    fun i t => hoff (.inl i) t, fun j v hv => ⟨(hball j v hv).1, ?_⟩, fun h => hoff (.inr ⟨h⟩) 0⟩
  show D (ψ (k j v)) = φ j v
  rw [(hball j v hv).2]
  exact hD.apply_of_notMem fun h => h (mem_iUnion.2 ⟨j, v, hv, rfl⟩)

/-- **Two balls holding coupons are seen in the standard chart and in the scaled chart of the
pole**, the new cores off the graph. -/
theorem exists_periodRead [ConnectedSpace X.carrier]
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) X.carrier) {φ₁ φ₂ : E3 → X.carrier}
    (h₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₁ ∧ Injective φ₁ ∧
      IsOrientationPreserving (standardOrientation 3) X.orientation φ₁)
    (h₂ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₂ ∧ Injective φ₂ ∧
      IsOrientationPreserving (standardOrientation 3) X.orientation φ₂)
    (hd : Disjoint (φ₁ '' closedBall 0 4) (φ₂ '' closedBall 0 4))
    (hQ : ∀ q, T.1.coupon q '' Icc 0 1 ⊆ φ₁ '' ball 0 4 ∨
      T.1.coupon q '' Icc 0 1 ⊆ φ₂ '' ball 0 4 ∨
      Disjoint (T.1.coupon q '' Icc 0 1) (φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4))
    (h0 : φ₂ 0 ∉ T.1.image) :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ T.1.image) ∧ ψ SphereThree.northPole ∉ T.1.image ∧
      (∀ w ∈ closedBall (0 : E3) 4,
        toSphereThree w ∉ L.toLink.sphereImage ∧ ψ (toSphereThree w) = φ₁ w) ∧
      ∀ w ∈ closedBall (0 : E3) 4,
        periodTurnChart w ∉ L.toLink.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w := by
  have hkd : Disjoint (toSphereThree '' closedBall (0 : E3) 4)
      (periodTurnChart '' closedBall (0 : E3) 4) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [periodTurnChart, smul_zero, turnChart_zero] at e
      exact toSphereThree_ne_northPole v e.symm
    · rw [periodTurnChart_eq hw0] at e
      have h := congrArg norm (toSphereThree_injective e)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_sphereTurn] at h
      have h1 : 1 ≤ 4 / ‖w‖ := (one_le_div (norm_pos_iff.2 hw0)).2 (mem_closedBall_zero_iff.1 hw)
      nlinarith [mem_closedBall_zero_iff.1 hv, seven_lt_exp_two_pi]
  obtain ⟨L, τ, ψ, σ, hτ, hg, hcore, hball, -⟩ := exists_surgery_balls T (l := 2)
    (φ := ![φ₁, φ₂]) (fun j => by fin_cases j <;> assumption)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hd, hd.symm, absurd rfl hij])
    (fun q => by
      rcases hQ q with h | h | h
      · exact .inl ⟨0, h⟩
      · exact .inl ⟨1, h⟩
      · refine .inr fun j => ?_
        fin_cases j
        exacts [(disjoint_union_right.1 h).1, (disjoint_union_right.1 h).2])
    (k := ![toSphereThree, periodTurnChart]) (fun j => by
      fin_cases j
      exacts [⟨fun x => CircleSurgery.isLocalDiffeomorphAt_toSphereThree x,
        toSphereThree_injective, preservesOrientationAt_toSphereThree⟩,
        ⟨isLocalDiffeomorph_periodTurnChart, periodTurnChart_injective,
          isOrientationPreserving_periodTurnChart⟩])
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hkd, hkd.symm, absurd rfl hij])
  refine ⟨L, τ, ψ, σ, hτ, hg, hcore, ?_, hball 0, hball 1⟩
  have h : ψ (periodTurnChart 0) = φ₂ 0 := (hball 1 0 (mem_closedBall_self (by norm_num))).2
  rw [periodTurnChart, smul_zero, turnChart_zero] at h
  rwa [h]

end DGGPR.SphereSum

end
