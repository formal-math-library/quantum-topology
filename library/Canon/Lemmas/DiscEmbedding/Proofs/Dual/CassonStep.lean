/-
The removal of two opposite crossings of thickened discs with sphere tubes.
-/
import Canon.Lemmas.DiscEmbedding.Dual.DiscChain
import Canon.Lemmas.DiscEmbedding.Dual.GenericPosition
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.CancelPair
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.EdgePosition
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.Position

/-!
# One step of the geometric Casson lemma

Two crossings of a thickened disc with a sphere tube which have opposite signs and null-homotopic
corners, as in a simply connected manifold, bound a Whitney disc.  Finger moves and the Whitney
move along it are chains of implants; the thickenings and the tubes follow, so exactly these two
crossings go away, and near the other crossings nothing changes.

## Main results

* `DiscEmbedding.exists_cassonStep`: the step.
-/

open Set Function Filter Metric Manifold HandleCalculus.Wall
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] {ι κ : Type*}

/-- If the crossings of new families are crossings of the old ones with the same germs, they are
simple when the old ones are. -/
theorem HasSimpleCrossings.of_eventuallyEq {f f' : ι → EuclideanSpace ℝ (Fin 2) → M}
    {g g' : κ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (hc : HasSimpleCrossings f g)
    (h : ∀ c ∈ crossings f' g', c ∈ crossings f g ∧
      f' c.1.1 =ᶠ[𝓝 c.1.2] f c.1.1 ∧ g' c.2.1 =ᶠ[𝓝 c.2.2] g c.2.1) :
    HasSimpleCrossings f' g' := by
  refine ⟨hc.finite.subset fun c hcm => (h c hcm).1, fun c hcm => hc.mem_ball c (h c hcm).1,
    fun c hcm => ?_, fun c hcm a x hx he => ?_, fun c hcm b y he => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h c hcm
    rw [show sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (f' c.1.1) (g' c.2.1) c.1.2 c.2.2 =
      sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (f c.1.1) (g c.2.1) c.1.2 c.2.2 by
        rw [sumDeriv, sumDeriv, h1.mfderiv_eq, h2.mfderiv_eq]]
    exact hc.transverse c h0
  · have hnew : ((a, x), c.2) ∈ crossings f' g' := ⟨hx, he.trans hcm.2⟩
    exact hc.disc_unique c (h c hcm).1 a x hx ((h _ hnew).1.2.trans (h c hcm).1.2.symm)
  · have hnew : (c.1, (b, y)) ∈ crossings f' g' := ⟨hcm.1, hcm.2.trans he.symm⟩
    exact hc.sphere_unique c (h c hcm).1 b y ((h _ hnew).1.2.symm.trans (h c hcm).1.2)

/-- The closed disc has unique differentials. -/
theorem uniqueMDiffOn_closedDisc :
    UniqueMDiffOn (𝓡 2) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_convex (convex_closedBall 0 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩))

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- A lift to the second sheet along `q` becomes one along a map which is `q` near the edges. -/
theorem exists_lift_restrict {Y : Type*} [TopologicalSpace Y] {g : Y → M}
    {q q' : ℂ × ℂ → M} {N N' : Set (ℂ × ℂ)} {U : Set Y} {ι₀ : Y → ℂ × ℂ}
    (hι : IsLiftOn q N g U ι₀) (hsheet : ∀ y ∈ U, ι₀ y ∈ sheet') (hN' : IsOpen N')
    (hpl : whitneyPlate ⊆ N')
    (hq : ∀ᶠ p in 𝓝ˢ ((bottomEdge ∪ topEdge) ×ˢ ({0} : Set ℂ)), q' p = q p) :
    ∃ U', U' ⊆ U ∧ IsLiftOn q' N' g U' ι₀ ∧
      {y | y ∈ U' ∧ ι₀ y ∈ whitneyPlate} = {y | y ∈ U ∧ ι₀ y ∈ whitneyPlate} := by
  obtain ⟨W, hW, hEW, hWq⟩ := mem_nhdsSet_iff_exists.1 hq
  refine ⟨U ∩ ι₀ ⁻¹' (W ∩ N'), inter_subset_left,
    ⟨hι.continuousOn.isOpen_inter_preimage hι.isOpen (hW.inter hN'),
      hι.continuousOn.mono inter_subset_left, fun y hy => hy.2.2,
      fun y hy => (hWq hy.2.1).trans (hι.apply_eq y hy.1)⟩,
    Subset.antisymm (fun y hy => ⟨hy.1.1, hy.2⟩) fun y hy =>
      ⟨⟨hy.1, hEW ⟨Or.inr ⟨hy.2.1, (hsheet y hy.1).1⟩, hy.2.2⟩, hpl hy.2⟩, hy.2⟩⟩

variable [T2Space M] [IsManifold (𝓡∂ 4) ∞ M]

omit [T2Space M] in
/-- The discs of a tube family are immersed. -/
theorem IsTubeFamily.contMDiffOn_disc {f : ι → EuclideanSpace ℝ (Fin 2) → M}
    {F : ι → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M}
    {g : κ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    {G : κ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → M}
    (h : IsTubeFamily f F g G) (i : ι) :
    ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ (f i) (closedBall 0 1) ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Injective (mfderivWithin (𝓡 2) (𝓡∂ 4) (f i) (closedBall 0 1) x) := by
  have hT : IsTubeOn (closedBall 0 1) (f i) (F i) :=
    ⟨(h.disc i).contMDiffOn, (h.disc i).bijective_mfderivWithin, (h.disc i).apply_zero⟩
  exact ⟨hT.contMDiffOn_core, fun x hx => hT.injective_mfderivWithin_core
    uniqueMDiffOn_closedDisc hx⟩

omit [T2Space M] in
/-- The spheres of a tube family are immersed. -/
theorem IsTubeFamily.contMDiffOn_sphere {f : ι → EuclideanSpace ℝ (Fin 2) → M}
    {F : ι → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M}
    {g : κ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    {G : κ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → M}
    (h : IsTubeFamily f F g G) (j : κ) :
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (g j) ∧
      ∀ y, Injective (mfderiv (𝓡 2) (𝓡∂ 4) (g j) y) := by
  have hT : IsTubeOn univ (g j) (G j) :=
    ⟨(h.sphere j).contMDiff.contMDiffOn, fun x _ v => by
      rw [univ_prod_univ, mfderivWithin_univ]
      exact (h.sphere j).bijective_mfderiv _, fun x _ => h.core j x⟩
  refine ⟨contMDiffOn_univ.1 hT.contMDiffOn_core, fun y => ?_⟩
  simpa only [mfderivWithin_univ] using
    hT.injective_mfderivWithin_core uniqueMDiffOn_univ (mem_univ y)

variable [Finite ι] [Finite κ]

/-- **One step of the geometric Casson lemma.** -/
theorem exists_cassonStep (o : Manifold.Orientation (𝓡∂ 4) M)
    {f : ι → EuclideanSpace ℝ (Fin 2) → M}
    {F : ι → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M}
    {g : κ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    {G : κ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → M}
    (hfam : IsTubeFamily f F g G) (hgf : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1))
    (hgg : IsGenericFamilyOn (𝓡 2) g univ) (hc : HasSimpleCrossings f g)
    {a : ι} {b : κ} {x₀ x₁ : EuclideanSpace ℝ (Fin 2)}
    {y₀ y₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h₀ : ((a, x₀), (b, y₀)) ∈ crossings f g) (h₁ : ((a, x₁), (b, y₁)) ∈ crossings f g)
    (hne : intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o (f a) (g b)
      x₁ y₁ ≠ 0)
    (hopp : intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o (f a) (g b)
      x₀ y₀ = -intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o (f a)
        (g b) x₁ y₁)
    (hnull : HasNullCorners (f a) (g b) (ball 0 1) {(x₀, y₀), (x₁, y₁)}) :
    ∃ (f' : ι → EuclideanSpace ℝ (Fin 2) → M)
      (F' : ι → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M)
      (g' : κ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M)
      (G' : κ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → M),
      IsTubeFamily f' F' g' G' ∧ (∀ i, IsRescaledNearRim (F i) (F' i)) ∧
      (∀ i, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (f i) (f' i)) ∧
      (∀ j, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ (g j) (g' j)) ∧
      HasSimpleCrossings f' g' ∧
      crossings f' g' = crossings f g \ {((a, x₀), (b, y₀)), ((a, x₁), (b, y₁))} ∧
      ∀ c ∈ crossings f' g', f' c.1.1 =ᶠ[𝓝 c.1.2] f c.1.1 ∧ g' c.2.1 =ᶠ[𝓝 c.2.2] g c.2.1 := by
  classical
  have hgeq : ∀ j, g j = fun y => G j (y, 0) := fun j => funext fun y => (hfam.core j y).symm
  have hf := fun i => hfam.contMDiffOn_disc i
  have hg := fun j => hfam.contMDiffOn_sphere j
  have hfint : ∀ i, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f i x ∈ (𝓡∂ 4).interior M := fun i x hx => by
    rw [← (hfam.disc i).apply_zero x (ball_subset_closedBall hx)]
    exact mem_interior_of_isNormalThickening (hfam.disc i) hx 0
  have hgint : ∀ j y, g j y ∈ (𝓡∂ 4).interior M := fun j y =>
    hfam.core j y ▸ (hfam.sphere j).mem_interior (y, 0)
  -- finitely many double points
  have hrim : InjOn (fun z : ι × EuclideanSpace ℝ (Fin 2) => f z.1 z.2)
      {z | z.2 ∈ sphere 0 1} := fun z hz z' hz' he =>
    Prod.ext_iff.2 (hfam.rim z.1 z.2 hz z'.1 z'.2 hz' he)
  have hDf : {z : ι × EuclideanSpace ℝ (Fin 2) | z.2 ∈ closedBall 0 1 ∧
      ∃ z', z'.2 ∈ closedBall 0 1 ∧ z' ≠ z ∧ f z'.1 z'.2 = f z.1 z.2}.Finite :=
    ((finite_doublePairs_disc hfam.disc hrim hgf).image Prod.fst).subset
      fun z ⟨hz, z', hz', hne', he⟩ => ⟨(z, z'), ⟨hz, hz', hne'.symm, he.symm⟩, rfl⟩
  have hgg' : IsGenericFamilyOn (𝓡 2) (fun j y => G j (y, 0)) univ := by
    rw [← funext hgeq]; exact hgg
  have hDg : {z : κ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ∃ z', z' ≠ z ∧ g z'.1 z'.2 = g z.1 z.2}.Finite :=
    ((finite_doublePairs_sphere hfam.sphere hgg').image Prod.fst).subset
      fun z ⟨z', hne', he⟩ => ⟨(z, z'), ⟨hne'.symm, by
        rw [hfam.core, hfam.core]; exact he.symm⟩, rfl⟩
  -- the Whitney disc
  obtain ⟨q, N, U, ι₀, hpos, hcorner, hι, hsheet, hA, hbranch⟩ := exists_edgePosition o
    (fun i => (hf i).1) (fun i => (hf i).2) hfint (fun j => (hg j).1) (fun j => (hg j).2) hgint
    hc hDf hDg h₀ h₁ hne hopp hnull
  have hqint : ∀ z ∈ N, q z ∈ (𝓡∂ 4).interior M := fun z hz =>
    ((hpos.isLocalDiffeomorphAt z hz).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  have hfrim : ∀ i, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ball 0 1,
      f i x ∉ q '' N := fun i x hx ⟨z, hz, hzx⟩ => by
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hqint z hz) ?_
    rw [hzx, ← (hfam.disc i).apply_zero x hx.1]
    exact ((hfam.disc i).mem_boundary_iff x hx.1 0).2
      (mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hx.1)
        (not_lt.1 fun h => hx.2 (mem_ball_zero_iff.2 h))))
  have hmeet : ((⋃ i, f i '' closedBall 0 1) ∩ ⋃ j, g j '' univ).Finite :=
    (hc.finite.image fun c => g c.2.1 c.2.2).subset fun p hp => by
      obtain ⟨⟨i, x, hx, hxp⟩, ⟨j, y, -, hyp⟩⟩ :=
        And.intro (mem_iUnion.1 hp.1) (mem_iUnion.1 hp.2)
      exact ⟨((i, x), (j, y)), ⟨hx, hxp.trans hyp.symm⟩, hyp⟩
  obtain ⟨q', N', hqev, -, hW, hfstray, hgstray⟩ := exists_isWhitneyPosition
    (J := 𝓡 2) (J' := 𝓡 2) (sY := (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (OY := univ) (by simp) (by simp) (by simp) hpos.isOpen hpos.isLocalDiffeomorphAt
    hpos.plate_subset (isCompact_closedBall _ _) isOpen_ball ball_subset_closedBall isCompact_univ
    isOpen_univ Subset.rfl (fun i => (hf i).1) (fun j => (hg j).1.contMDiffOn) hfrim
    (fun j y hy => absurd (mem_univ y) hy.2) hmeet hpos.bottom_mem hpos.bottom_sheet
    hpos.bottom_corner hpos.top_mem hpos.top_sheet hpos.top_corner hpos.edge_injOn
  obtain ⟨U', hU'U, hι', hAeq⟩ := exists_lift_restrict hι hsheet hW.isOpen hW.plate_subset hqev
  have hedge : ∀ w ∈ bottomEdge ∪ topEdge, q' (w, 0) = q (w, 0) := fun w hw =>
    hqev.self_of_nhdsSet _ ⟨hw, rfl⟩
  have hcorner' : q' '' (sheet ∩ sheet') = {f a x₀, f a x₁} := by
    rw [← hcorner]
    refine image_congr fun p hp => ?_
    rw [sheet_inter_sheet'] at hp
    rcases hp with rfl | rfl
    · exact hedge _ (Or.inl ⟨⟨by simp, by simp⟩, by simp⟩)
    · exact hedge _ (Or.inl ⟨⟨by simp, by simp⟩, by simp⟩)
  -- cancel, and let the thickenings follow
  obtain ⟨f', g', hf', hg', hiff⟩ := exists_cancelPair uniqueMDiffOn_closedDisc uniqueMDiffOn_univ
    (isCompact_closedBall _ _) isCompact_univ isOpen_ball ball_subset_closedBall isOpen_univ
    Subset.rfl (fun i => (hf i).1) (fun i => (hf i).2) (fun j => (hg j).1.contMDiffOn)
    (fun j y _ => by rw [mfderivWithin_univ]; exact (hg j).2 y) hW hfstray hgstray hι'
    (subset_univ _) (fun y hy => hsheet y (hU'U hy)) (hAeq ▸ hA)
    fun b' y _ hy => by
      obtain ⟨w, hw, hwy⟩ := hy
      obtain ⟨hb, hyU, hyP⟩ := hbranch b' y ⟨w, hw, (hedge w (Or.inr hw)).symm.trans hwy⟩
      exact ⟨hb, (show y ∈ {y | y ∈ U' ∧ ι₀ y ∈ whitneyPlate} from
        hAeq.symm ▸ (⟨hyU, hyP⟩ : y ∈ {y | y ∈ U ∧ ι₀ y ∈ whitneyPlate})).1, hyP⟩
  choose F' hF' hFrim using fun i => exists_thickening_of_isImplantChain (hfam.disc i) (hf' i)
  choose G' σ L hL hLO hσ hσi hσr hG' hG'b hG'i hG'0 hG'L using fun j =>
    exists_tube_of_isImplantChain (by simp) (hfam.sphere j).contMDiff
      (hfam.sphere j).bijective_mfderiv (hfam.sphere j).mem_interior (hgeq j ▸ hg' j)
  refine ⟨f', F', g', G', ⟨hF', fun j => ⟨hG' j, hG'b j, hG'i j⟩, hG'0, fun i x hx i' x' hx' he =>
      hfam.rim i x hx i' x' hx' ?_⟩, hFrim,
    fun i => (hf' i).isRegularHomotopicOn uniqueMDiffOn_closedDisc (hf i).1 (hf i).2,
    fun j => (hg' j).isRegularHomotopicOn uniqueMDiffOn_univ (hg j).1.contMDiffOn
      fun y _ => by rw [mfderivWithin_univ]; exact (hg j).2 y, ?_⟩
  · have hns : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ sphere 0 1 → x ∉ ball 0 1 := fun x hx hb => by
      linarith [mem_ball_zero_iff.1 hb, mem_sphere_zero_iff_norm.1 hx]
    rwa [(hf' i).apply_of_notMem (hns x hx), (hf' i').apply_of_notMem (hns x' hx')] at he
  have hgerm : ∀ c ∈ crossings f' g', c ∈ crossings f g ∧
      f' c.1.1 =ᶠ[𝓝 c.1.2] f c.1.1 ∧ g' c.2.1 =ᶠ[𝓝 c.2.2] g c.2.1 := fun c hcm => by
    obtain ⟨h1, h2⟩ := hiff c.1.1 c.1.2 hcm.1 c.2.1 c.2.2 (mem_univ _)
    exact ⟨⟨hcm.1, (h1.1 hcm.2).1⟩, h2 hcm.2⟩
  refine ⟨hc.of_eventuallyEq hgerm, Subset.antisymm (fun c hcm => ⟨(hgerm c hcm).1, ?_⟩) ?_,
    fun c hcm => (hgerm c hcm).2⟩
  · obtain ⟨h1, -⟩ := hiff c.1.1 c.1.2 hcm.1 c.2.1 c.2.2 (mem_univ _)
    have hnot := (h1.1 hcm.2).2
    rw [hcorner'] at hnot
    rintro (rfl | rfl)
    exacts [hnot (Or.inl rfl), hnot (Or.inr rfl)]
  · rintro ⟨⟨i, x⟩, ⟨j, y⟩⟩ ⟨hcm, hne'⟩
    refine ⟨hcm.1, ((hiff i x hcm.1 j y (mem_univ _)).1).2 ⟨hcm.2, ?_⟩⟩
    rw [hcorner']
    rintro (he | he)
    · refine hne' (Or.inl ?_)
      have h1 := hc.disc_unique _ h₀ i x hcm.1 he
      have h2 := hc.sphere_unique _ h₀ j y ((hcm.2.symm.trans he).trans h₀.2)
      exact Prod.ext h1 h2
    · refine hne' (Or.inr ?_)
      have h1 := hc.disc_unique _ h₁ i x hcm.1 he
      have h2 := hc.sphere_unique _ h₁ j y ((hcm.2.symm.trans he).trans h₁.2)
      exact Prod.ext h1 h2

end DiscEmbedding
