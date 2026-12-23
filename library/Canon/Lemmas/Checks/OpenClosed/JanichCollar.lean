/-
The faces of a compact manifold with a Jänich structure have collars.
-/
import Canon.Lemmas.Checks.OpenClosed.FaceCollar
import Canon.Lemmas.Manifold.CornerWall

/-!
# Collars of the faces of an ⟨n⟩-manifold

In a compact manifold with corners with a Jänich structure `∂₀ X, …, ∂ₙ₋₁ X`, a compact manifold
embedded onto one of the listed faces, with its boundary in the others, extends to a collar.  Near
each of its points the face is one wall of a corner box, and the other listed faces are the other
walls, so `X` can be pushed off the face along them.

## Main results

* `Checks.exists_wall_of_janich`: the listed faces near a point of one of them.
* `Checks.exists_collar_of_janich`: the collar of an embedded face.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Module ChartedSpace

namespace Checks

/-- The model of the manifolds with corners, under a short name. -/
abbrev 𝓠 (m : ℕ) := modelWithCornersEuclideanQuadrant m

section Model

variable {m : ℕ}

/-- The range of the model of a manifold with corners is the quadrant. -/
theorem mem_range_quadrant {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ range (𝓠 m) ↔ ∀ i, 0 ≤ y i := by
  change y ∈ range (Subtype.val : EuclideanQuadrant m → _) ↔ _
  rw [range_euclideanQuadrant]
  rfl

/-- The coordinate vectors point into the quadrant. -/
theorem add_smul_single_mem_range {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ range (𝓠 m)) {t : ℝ}
    (ht : 0 ≤ t) (r : Fin m) : y + t • EuclideanSpace.single r (1 : ℝ) ∈ range (𝓠 m) := by
  refine mem_range_quadrant.2 fun i => ?_
  have h := mem_range_quadrant.1 hy i
  by_cases hi : i = r
  · subst hi
    simpa using add_nonneg h ht
  · simpa [hi] using h

end Model

variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- A point of a manifold with corners is a boundary point when some coordinate vanishes there. -/
theorem isBoundaryPoint_quadrant_iff {x : X} :
    (𝓠 m).IsBoundaryPoint x ↔ ∃ i, (chartAt (EuclideanQuadrant m) x x).1 i = 0 := by
  have hI : (𝓠 m).IsInteriorPoint x ↔ ∀ i, 0 < (chartAt (EuclideanQuadrant m) x x).1 i := by
    change (chartAt (EuclideanQuadrant m) x x).1 ∈
      interior (range (Subtype.val : EuclideanQuadrant m → _)) ↔ _
    rw [range_euclideanQuadrant, interior_euclideanQuadrant]
    rfl
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hI, not_exists]
  exact forall_congr' fun i =>
    ⟨fun h => h.ne', fun h => lt_of_le_of_ne ((chartAt (EuclideanQuadrant m) x x).2 i) (Ne.symm h)⟩

/-- A differentiable map into a wall has its differentials tangent to the wall. -/
theorem mfderiv_apply_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {P : Type*} [TopologicalSpace P]
    [ChartedSpace G P] {j : P → X} {z : P} (hj : MDifferentiableAt J (𝓠 m) j z) {q : Fin m}
    (h : ∀ᶠ z' in 𝓝 z, (chartAt (EuclideanQuadrant m) (j z) (j z')).1 q = 0) (w : F) :
    EuclideanSpace.proj q (mfderiv J (𝓠 m) j z w) = 0 := by
  have h1 := (EuclideanSpace.proj q : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt
    |>.comp_hasFDerivWithinAt _ hj.hasMFDerivAt.2
  have h2 : (EuclideanSpace.proj q : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∘
      writtenInExtChartAt J (𝓠 m) z j =ᶠ[𝓝[range J] (extChartAt J z z)] fun _ => 0 := by
    have h3 : Tendsto (extChartAt J z).symm (𝓝[range J] (extChartAt J z z)) (𝓝 z) := by
      have h4 := (continuousAt_extChartAt_symm (I := J) z).tendsto
      rw [extChartAt_to_inv] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    exact h3.eventually h
  exact DFunLike.congr_fun ((J.uniqueDiffOn _ (mem_range_self _)).eq h1
    ((hasFDerivWithinAt_const (0 : ℝ) _ _).congr_of_eventuallyEq h2
      (h2.self_of_nhdsWithin (mem_range_self _)))) w

variable [IsManifold (𝓠 m) ∞ X]

/-- A change of charts sends the inward coordinate vector of a wall to an inward vector of the same
wall. -/
theorem tangentCoordChange_single_pos {S : Set X} {a x : X} {p q : Fin m}
    (hx : x ∈ (chartAt (EuclideanQuadrant m) a).source) (hxS : x ∈ S)
    (ha : ∀ᶠ y in 𝓝 x, y ∈ S ↔ (chartAt (EuclideanQuadrant m) a y).1 p = 0)
    (hxq : ∀ᶠ y in 𝓝 x, y ∈ S → (chartAt (EuclideanQuadrant m) x y).1 q = 0) :
    0 < tangentCoordChange (𝓠 m) a x x (EuclideanSpace.single p (1 : ℝ)) q := by
  have : IsManifold (𝓠 m) 1 X := .of_le (n := ∞) (by simp)
  set φ := extChartAt (𝓠 m) a with hφ
  set ψ := extChartAt (𝓠 m) x with hψ
  set b := φ x with hb
  set A := tangentCoordChange (𝓠 m) a x x with hA
  have hxs : x ∈ φ.source := by rwa [hφ, extChartAt_source]
  have hxx : x ∈ ψ.source := mem_extChartAt_source x
  have hbr : b ∈ range (𝓠 m) := extChartAt_target_subset_range a (φ.map_source hxs)
  have hd : HasFDerivWithinAt (ψ ∘ φ.symm) A (range (𝓠 m)) b :=
    hasFDerivWithinAt_tangentCoordChange ⟨hxs, hxx⟩
  -- the lines into the quadrant
  let l : Fin m → ℝ → EuclideanSpace ℝ (Fin m) := fun r t => b + t • EuclideanSpace.single r 1
  have hl0 : ∀ r, l r 0 = b := fun r => by simp [l]
  have hl : ∀ r, HasDerivWithinAt (l r) (EuclideanSpace.single r (1 : ℝ)) (Ici 0) 0 := by
    intro r
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single r (1 : ℝ))).const_add b
    rw [one_smul] at h
    exact h.hasDerivWithinAt
  have hm : ∀ r, MapsTo (l r) (Ici 0) (range (𝓠 m)) := fun r _ ht =>
    add_smul_single_mem_range hbr ht r
  have hline : ∀ r, HasDerivWithinAt (fun t => ψ (φ.symm (l r t)) q)
      (A (EuclideanSpace.single r 1) q) (Ici 0) 0 := fun r =>
    (EuclideanSpace.proj q : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
      (0 : ℝ) ((by rwa [hl0] : HasFDerivWithinAt (ψ ∘ φ.symm) A (range (𝓠 m))
        (l r 0)).comp_hasDerivWithinAt 0 (hl r) (hm r))
  have hval0 : ∀ r, ψ (φ.symm (l r 0)) q = 0 := fun r => by
    rw [hl0, hb, φ.left_inv hxs]
    exact hxq.self_of_nhds hxS
  -- along the wall the coordinate vanishes
  have hwall : ∀ r, r ≠ p → A (EuclideanSpace.single r 1) q = 0 := by
    intro r hr
    have h1 : Tendsto (l r) (𝓝[Ici 0] 0) (𝓝[range (𝓠 m)] b) :=
      hl0 r ▸ (hl r).continuousWithinAt.tendsto_nhdsWithin (hm r)
    have hc : Tendsto (fun t => φ.symm (l r t)) (𝓝[Ici 0] 0) (𝓝 x) := by
      have h2 := (continuousAt_extChartAt_symm' (I := 𝓠 m) hxs).tendsto
      rw [φ.left_inv hxs] at h2
      exact h2.comp (h1.mono_right nhdsWithin_le_nhds)
    have hev : (fun t => ψ (φ.symm (l r t)) q) =ᶠ[𝓝[Ici 0] 0] fun _ => (0 : ℝ) := by
      filter_upwards [hc.eventually (ha.and hxq),
        h1.eventually (extChartAt_target_mem_nhdsWithin' hxs)] with t h2 h3
      refine h2.2 (h2.1.2 ?_)
      have h4 : (chartAt (EuclideanQuadrant m) a (φ.symm (l r t))).1 = l r t := φ.right_inv h3
      have h5 : b p = 0 := ha.self_of_nhds.1 hxS
      rw [h4]
      simp [l, h5, hr.symm]
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hline r)
      ((hasDerivWithinAt_const (0 : ℝ) _ _).congr_of_eventuallyEq hev (hval0 r))
  -- across the wall it does not decrease
  have hnn : 0 ≤ A (EuclideanSpace.single p 1) q := by
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hasDerivWithinAt_Ioi_iff_Ici.2 (hline p))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, hval0 p, sub_zero, sub_zero]
    exact div_nonneg ((chartAt (EuclideanQuadrant m) x (φ.symm (l p t))).2 q) (le_of_lt ht)
  refine lt_of_le_of_ne hnn fun hne => ?_
  have hall : ((EuclideanSpace.proj q).comp A : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).toLinearMap =
      0 := by
    refine (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext fun r => ?_
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    by_cases hr : r = p
    · rw [hr]
      exact hne.symm
    · exact hwall r hr
  have hinv := tangentCoordChange_comp (I := 𝓠 m) (w := x) (x := a) (y := x) (z := x)
    (v := (EuclideanSpace.single q (1 : ℝ) : EuclideanSpace ℝ (Fin m))) ⟨⟨hxx, hxs⟩, hxx⟩
  rw [tangentCoordChange_self hxx] at hinv
  have h1 : A (tangentCoordChange (𝓠 m) x a x (EuclideanSpace.single q (1 : ℝ))) q = 0 :=
    DFunLike.congr_fun hall _
  rw [hA, hinv] at h1
  simp at h1

/-- **The listed faces near a point of one of them.**  In a corner box at a point of the face `∂ᵢ X`
this face is one wall, and the other listed faces together are the other walls. -/
theorem exists_wall_of_janich (𝓙 : JanichStructure (m := m) X n) (i : Fin n) {a : X} {ε : ℝ}
    (hB : IsCornerBox (chartAt (EuclideanQuadrant m) a) a ε) (ha : a ∈ 𝓙.face i) :
    ∃ p, ∀ y ∈ cornerBox (chartAt (EuclideanQuadrant m) a) a ε,
      (y ∈ 𝓙.face i ↔ (chartAt (EuclideanQuadrant m) a y).1 p = 0) ∧
      (y ∈ ⋃ k ∈ {k | k ≠ i}, 𝓙.face k ↔
        ∃ r ≠ p, (chartAt (EuclideanQuadrant m) a y).1 r = 0) := by
  obtain ⟨p, hp, hpS, hpiff⟩ := hB.exists_wall_of_isFace (𝓙.encard_connectedFaces a) (𝓙.isFace i) ha
  refine ⟨p, fun y hy => ⟨hpiff y hy, fun h => ?_, ?_⟩⟩
  · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 h
    have hak : a ∈ 𝓙.face k := by
      by_contra hcon
      exact disjoint_left.1 (hB.disjoint_of_isFace (𝓙.isFace k) hcon) hyk hy
    obtain ⟨r, hr, hrS, hriff⟩ :=
      hB.exists_wall_of_isFace (𝓙.encard_connectedFaces a) (𝓙.isFace k) hak
    refine ⟨r, ?_, (hriff y hy).1 hyk⟩
    rintro rfl
    exact 𝓙.not_subset_inter k i hk _ (hB.closure_wallComponent_mem hr).1 (subset_inter hrS hpS)
  · rintro ⟨r, hrp, hr⟩
    have hcl : IsClosed (⋃ k ∈ {k | k ≠ i}, 𝓙.face k) :=
      (toFinite _).isClosed_biUnion fun k _ => (𝓙.isFace k).isClosed
    refine hcl.closure_subset_iff.2 (fun y' hy' => ?_)
      (mem_closure_cornerStratum hB.mem_target hy (T := {r}) fun q hq => by
        rwa [Finset.mem_singleton.1 hq])
    have hb : y' ∈ (𝓠 m).boundary X := by
      refine isBoundaryPoint_quadrant_iff.2 (not_forall_not.1 fun hcon => ?_)
      have h1 := hB.cornerIndex_eq_card_of_mem hy'
      rw [Finset.card_singleton] at h1
      have h2 : cornerIndex (m := m) y' = 0 := by
        change (Finset.univ.filter fun q : Fin m => _).card = 0
        rw [Finset.filter_false_of_mem fun q _ => hcon q, Finset.card_empty]
      rw [h1] at h2
      exact one_ne_zero h2
    rw [← 𝓙.iUnion_face] at hb
    obtain ⟨k, hk⟩ := mem_iUnion.1 hb
    refine mem_biUnion (show k ≠ i from ?_) hk
    rintro rfl
    exact hrp (Finset.mem_singleton.1 ((hy'.2 p).1 ((hpiff y' hy'.1).1 hk))).symm

variable [T2Space X] [CompactSpace X]

/-- **The push off a face.**  A compact manifold with a Jänich structure can be pushed off one of
the listed faces along the others; the speed at a point of the face is measured by a coordinate
which vanishes on the face near that point. -/
theorem exists_isFacePush_of_janich (𝓙 : JanichStructure (m := m) X n) (i : Fin n) :
    ∃ (ν : X → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (Ψ : EuclideanHalfSpace 1 × X → X),
      (∀ x ∈ 𝓙.face i, ∃ q, ν x = EuclideanSpace.proj q ∧
        ∀ᶠ y in 𝓝 x, y ∈ 𝓙.face i → (chartAt (EuclideanQuadrant m) x y).1 q = 0) ∧
      IsFacePush (𝓠 m) (𝓙.face i) (⋃ k ∈ {k | k ≠ i}, 𝓙.face k) ν (𝓙.face i) Ψ := by
  classical
  choose ε hB using fun a : X => exists_isCornerBox (m := m) a
  choose p hp using fun (a : X) (ha : a ∈ 𝓙.face i) => exists_wall_of_janich 𝓙 i (hB a) ha
  set ν : X → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun x =>
    if h : x ∈ 𝓙.face i then EuclideanSpace.proj (p x h) else 0 with hν
  have hνx : ∀ x (h : x ∈ 𝓙.face i), ν x = EuclideanSpace.proj (p x h) := fun x h => dif_pos h
  have hbox : ∀ a, ∀ x ∈ cornerBox (chartAt (EuclideanQuadrant m) a) a (ε a),
      ∀ᶠ y in 𝓝 x, y ∈ cornerBox (chartAt (EuclideanQuadrant m) a) a (ε a) := fun a x hx =>
    isOpen_cornerBox.mem_nhds hx
  have hself : ∀ a, a ∈ cornerBox (chartAt (EuclideanQuadrant m) a) a (ε a) := fun a =>
    mem_cornerBox_self (hB a).mem_source (hB a).pos
  have hq : ∀ x (h : x ∈ 𝓙.face i),
      ∀ᶠ y in 𝓝 x, y ∈ 𝓙.face i → (chartAt (EuclideanQuadrant m) x y).1 (p x h) = 0 :=
    fun x h => (hbox x x (hself x)).mono fun y hy => (hp x h y hy).1.1
  obtain ⟨Ψ, hΨ⟩ := exists_isFacePush_of_isCompact (I := 𝓠 m) (S := 𝓙.face i)
    (D := ⋃ k ∈ {k | k ≠ i}, 𝓙.face k) (ν := ν) (𝓙.isFace i).isClosed.isCompact fun a ha => by
      have hsymm : ∀ y (hy : y ∈ range (𝓠 m)), dist y (chartAt (EuclideanQuadrant m) a a).1 < ε a →
          (extChartAt (𝓠 m) a).symm y ∈ cornerBox (chartAt (EuclideanQuadrant m) a) a (ε a) ∧
            (chartAt (EuclideanQuadrant m) a ((extChartAt (𝓠 m) a).symm y)).1 = y := by
        rintro _ ⟨b, rfl⟩ hb
        have hbt := (hB a).mem_target b hb
        have h1 : (extChartAt (𝓠 m) a).symm ((𝓠 m) b) =
            (chartAt (EuclideanQuadrant m) a).symm b := by
          rw [extChartAt_coe_symm, comp_apply, ModelWithCorners.left_inv]
        rw [h1]
        refine ⟨⟨(chartAt _ a).map_target hbt, ?_⟩, ?_⟩ <;> rw [(chartAt _ a).right_inv hbt]
        · exact hb
        · rfl
      refine exists_isFacePush_nhds a (e := EuclideanSpace.single (p a ha) (1 : ℝ)) (by simp)
        (fun y hy s hs => add_smul_single_mem_range hy hs _) (half_pos (hB a).pos) ?_ ?_
      · intro y hy s hs hyD
        have hyr := extChartAt_target_subset_range a hy.2
        have hyd : dist y (chartAt (EuclideanQuadrant m) a a).1 < ε a / 2 := hy.1
        obtain ⟨h1, h2⟩ := hsymm y hyr (hyd.trans (half_lt_self (hB a).pos))
        obtain ⟨r, hr, hr0⟩ := (hp a ha _ h1).2.1 hyD
        rw [h2] at hr0
        have hy'd : dist (y + s • EuclideanSpace.single (p a ha) (1 : ℝ))
            (chartAt (EuclideanQuadrant m) a a).1 < ε a := by
          have h3 : dist (y + s • EuclideanSpace.single (p a ha) (1 : ℝ)) y ≤ ε a / 2 := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one,
              mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
            exact hs.2
          linarith [dist_triangle (y + s • EuclideanSpace.single (p a ha) (1 : ℝ)) y
            (chartAt (EuclideanQuadrant m) a a).1]
        obtain ⟨h4, h5⟩ := hsymm _ (add_smul_single_mem_range hyr hs.1 (p a ha)) hy'd
        refine (hp a ha _ h4).2.2 ⟨r, hr, ?_⟩
        rw [h5]
        simp [hr0, hr]
      · intro x hx hxb hxS
        have hxbox : x ∈ cornerBox (chartAt (EuclideanQuadrant m) a) a (ε a) :=
          ⟨by rwa [extChartAt_source] at hx,
            (Metric.mem_ball.1 hxb).trans (half_lt_self (hB a).pos)⟩
        rw [hνx x hxS]
        exact tangentCoordChange_single_pos hxbox.1 hxS
          ((hbox a x hxbox).mono fun y hy => (hp a ha y hy).1) (hq x hxS)
  exact ⟨ν, Ψ, fun x hx => ⟨p x hx, hνx x hx, hq x hx⟩, hΨ⟩

/-- **The collar of a face of an ⟨n⟩-manifold.**  Let `X` be a compact manifold with a Jänich
structure and `j` a smooth injective immersion of a compact manifold `P` onto one of the listed
faces, with the boundary of `P` in the other listed faces.  Then `j` extends to an injective local
diffeomorphism of `[0, ∞) × P` into `X`. -/
theorem exists_collar_of_janich (𝓙 : JanichStructure (m := m) X n) (i : Fin n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P] [CompactSpace P]
    (hdim : m = finrank ℝ F + 1) {j : P → X} (hj : ContMDiff J (𝓠 m) ∞ j) (hji : Injective j)
    (hjd : ∀ z, Injective (mfderiv J (𝓠 m) j z)) (hjr : range j = 𝓙.face i)
    (hjb : ∀ z, J.IsBoundaryPoint z → j z ∈ ⋃ k ∈ {k | k ≠ i}, 𝓙.face k) :
    ∃ c : EuclideanHalfSpace 1 × P → X, IsLocalDiffeomorph ((𝓡∂ 1).prod J) (𝓠 m) ∞ c ∧
      Injective c ∧ ∀ z, c (halfLineMk 0, z) = j z := by
  obtain ⟨ν, Ψ, hν, hΨ⟩ := exists_isFacePush_of_janich 𝓙 i
  have hjS : ∀ z, j z ∈ 𝓙.face i := fun z => hjr ▸ mem_range_self z
  have hb : ∀ k, ∀ x ∈ 𝓙.face k, (𝓠 m).IsBoundaryPoint x := fun k x hx => by
    have h : x ∈ ⋃ k, 𝓙.face k := mem_iUnion_of_mem k hx
    rwa [𝓙.iUnion_face] at h
  rw [← hjr] at hΨ
  refine exists_collar_of_isFacePush hj hji hjd (fun z w => ?_) (fun z => hb i _ (hjS z)) hjb
    (fun x hx => ?_) hΨ (by rw [finrank_euclideanSpace_fin, hdim])
  · obtain ⟨q, hq, hev⟩ := hν (j z) (hjS z)
    rw [hq]
    exact mfderiv_apply_eq_zero (hj.mdifferentiableAt (by simp))
      ((hj.continuous.tendsto z).eventually hev |>.mono fun z' h => h (hjS z')) w
  · obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hx
    exact hb k x hk

end Checks
