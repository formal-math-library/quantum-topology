/-
Curves in three-space less a point hit a line as often as their class says.
-/
import Canon.Lemmas.BareCurves.Degree.Sheet

/-!
# Curves in three-space less a point and a line

The number of hits of a curve of nonzero covectors with the two sheets over the zero section, in the
directions `c` and `-c`, depends only on the class of the covectors in three-space less the origin.

## Main result

* `BareCurves.exists_line_hom`
-/

open AlgebraicTopology JHolomorphic KnotContact Manifold Metric Set SignedZeros SkeinCount Topology
open SkeinsOnBranes.Flat TopologicalSpace
open Homfly (shadow)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of the half-space reverse its orientation. -/
private theorem preserves_wallCoord (U : Opens R3) :
    (halfOrientation.restrictOpens (wall U)).Preserves (-Manifold.Orientation.euclidean 4)
      fun q => q.1.1 := fun q => by
  refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)), fun v => ?_, ?_⟩
  · have h := (hasMFDerivAt_wall (V := wall U) (p := q) (g := fun y => y)
      (hasFDerivAt_id q.1.1)).mfderiv
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v) h).symm
  · exact (Manifold.Orientation.reindex_finCongr_map_refl
      (E := EuclideanSpace ℝ (Fin 4)) _ _).trans rfl

/-- The coordinates of two walls. -/
private def sumCoord (U : Opens R3) : wall U ⊕ wall U → EuclideanSpace ℝ (Fin 4) :=
  Sum.elim (fun q => q.1.1) fun q => q.1.1

/-- The coordinates are smooth. -/
private theorem contMDiff_sumCoord (U : Opens R3) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (sumCoord U) := by
  have h : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun q : wall U => q.1.1 :=
    (ModelWithCorners.contMDiff (I := 𝓡∂ 4) (n := ∞)).comp contMDiff_subtype_val
  exact h.sumElim h

/-- The coordinates reverse the orientation. -/
private theorem preserves_sumCoord (U : Opens R3) :
    ((halfOrientation.restrictOpens (wall U)).sum
      (halfOrientation.restrictOpens (wall U))).Preserves (-Manifold.Orientation.euclidean 4)
        (sumCoord U) :=
  (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨preserves_wallCoord U, preserves_wallCoord U⟩

/-- The interior points of two walls. -/
private theorem mem_interior_iff {U : Opens R3} (q : wall U ⊕ wall U) :
    q ∈ (𝓡∂ 4).interior (wall U ⊕ wall U) ↔ 0 < sumCoord U q 0 := by
  have h0 : 0 ≤ sumCoord U q 0 := by
    rcases q with q | q <;> exact q.1.2
  rw [h0.lt_iff_ne', ← (𝓡∂ 4).compl_boundary, mem_compl_iff, not_iff_not,
    ← ((isBoundary_wallEdge U).sumMap (isBoundary_wallEdge U)).2.2.1]
  constructor
  · rintro ⟨m | m, rfl⟩ <;> exact congrFun (edgeLinear_apply _) 0
  · rcases q with q | q <;> intro h <;> obtain ⟨m, rfl⟩ := mem_range_wallEdge h
    exacts [⟨Sum.inl m, rfl⟩, ⟨Sum.inr m, rfl⟩]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {κ : (𝓡∂ 2).interior S →
    OpenPartialHomeomorph ((𝓡∂ 2).interior S) (EuclideanSpace ℝ (Fin 2))} {n n' : ℤ} {w : S → Space}
  {c : Space} {ρ ρ' : Space →L[ℝ] Space}

/-- The hits with one of the two sheets. -/
private theorem hasZeroNumber_side {U : Opens R3} (hU : ∀ p, p ∈ U ↔ ‖shadow p‖ < 1 / 2)
    {j : wall U → wall U ⊕ wall U} (hj : IsOpenEmbedding j) (hjψ : ∀ q, sumCoord U (j q) = q.1.1)
    {κ'} (hκ' : IsInsideAtlas ((halfOrientation.restrictOpens (wall U)).sum
      (halfOrientation.restrictOpens (wall U))) κ')
    (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ) (hρ : 0 < ρ.det)
    (hρc : ρ c = EuclideanSpace.single 2 1) (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Space) ∞ w)
    (h : HasZeroNumber κ {x | 0 < ρ (w x) 2} (fun x => axisPlane (ρ (w x))) n)
    {g : wall U ⊕ wall U → Phase} (hg : ∀ q, g (j q) = zeroSheet (fun _ => c) q) :
    HasZeroNumber (fun r => (κ r.1).prod (κ' r.2))
      ({x : (𝓡∂ 2).interior S | 0 < ρ (w x) 2} ×ˢ {y | y.1 ∈ range j})
      (fun r => phaseRoom (0, w r.1) - phaseRoom (g r.2)) n := by
  have h0 (s : ℝ) (hs : 0 < s) : ∃ y ∈ (𝓡∂ 4).interior (wall U ⊕ wall U), y ∈ range j ∧
      sumCoord U y = s • EuclideanSpace.single 0 1 := by
    let a : wall U := ⟨aboveEdge s 0, by
      show edgeInv _ ∈ U
      rw [edgeInv_aboveEdge, hU, show shadow (0 : R3) = 0 from rfl, norm_zero]
      norm_num⟩
    have ha : sumCoord U (j a) = s • EuclideanSpace.single 0 1 := by
      rw [hjψ]
      simp [a, aboveEdge, abs_of_pos hs]
    refine ⟨j a, (mem_interior_iff _).2 ?_, ⟨a, rfl⟩, ha⟩
    rw [ha]
    simpa using hs
  refine (hasZeroNumber_sheet hκ hκ' hj.isOpen_range (contMDiff_sumCoord U) (preserves_sumCoord U)
    ?_ h0 ?_ hρ hρc hw h).congr ?_
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [hjψ, hjψ] at hxy
    exact congrArg j (Subtype.ext (Subtype.ext hxy))
  · rintro _ ⟨x, rfl⟩
    rw [hjψ, floor_val]
    exact (hU _).1 x.2
  · rintro ⟨x, _, hq⟩ ⟨-, q, rfl⟩
    show phaseRoom _ - phaseRoom (_, sumCoord U (j q) 0 • c) = phaseRoom _ - phaseRoom (g (j q))
    rw [hg, hjψ, floor_val]
    rfl

/-- **The hits with the sheets** over the zero section are the crossings of the two rays. -/
theorem sheetHits_eq_add (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ)
    (hρ : 0 < ρ.det) (hρc : ρ c = EuclideanSpace.single 2 1) (hρ' : 0 < ρ'.det)
    (hρc' : ρ' (-c) = EuclideanSpace.single 2 1) (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Space) ∞ w)
    (h : HasZeroNumber κ {x | 0 < ρ (w x) 2} (fun x => axisPlane (ρ (w x))) n)
    (h' : HasZeroNumber κ {x | 0 < ρ' (w x) 2} (fun x => axisPlane (ρ' (w x))) n') :
    sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet fun _ => c) (zeroSheet fun _ => -c)
      (fun p => (0, w p)) = n + n' := by
  let U : Opens R3 := thickening (ball 0 (1 / 2))
  have hU (p : R3) : p ∈ U ↔ ‖shadow p‖ < 1 / 2 := by
    change shadow p ∈ interior (ball 0 (1 / 2)) ↔ _
    rw [isOpen_ball.interior_eq, mem_ball_zero_iff]
  let g : wall U ⊕ wall U → Phase := Sum.elim (zeroSheet fun _ => c) (zeroSheet fun _ => -c)
  obtain ⟨κ', hκ'⟩ := exists_isInsideAtlas
    ((halfOrientation.restrictOpens (wall U)).sum (halfOrientation.restrictOpens (wall U)))
  have h1 := hasZeroNumber_side hU IsOpenEmbedding.inl (fun q => rfl) hκ' hκ hρ hρc hw h (g := g)
    fun q => rfl
  have h2 := hasZeroNumber_side hU IsOpenEmbedding.inr (fun q => rfl) hκ' hκ hρ' hρc' hw h' (g := g)
    fun q => rfl
  have h3 := (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas).hasZeroNumber_iUnion
    (V := fun b => cond b _ _) (n := fun b => cond b n n')
    (pairwise_disjoint_on_bool.2 (disjoint_left.2 ?_)) (Bool.rec h2 h1)
  · rw [← union_eq_iUnion, Fintype.sum_bool] at h3
    obtain ⟨T, hT⟩ := exists_equiv_phaseRoom
    have hr : Continuous phaseRoom := hT ▸ T.continuous
    have hg : Continuous g :=
      (contMDiff_zeroSheet (fun p => (hU p).1) contDiff_const).continuous.sumElim
        (contMDiff_zeroSheet (fun p => (hU p).1) contDiff_const).continuous
    refine HasHits.hitNumber_eq isOpen_univ (f := fun p => phaseRoom (0, w p))
      (hr.comp (continuous_const.prodMk hw.continuous)).continuousOn (hr.comp hg)
      ⟨κ, κ', hκ, hκ', h3.mono (fun _ _ => trivial) ?_⟩
    rintro ⟨x, q, hq⟩ - h0
    replace h0 : phaseRoom (0, w x) - phaseRoom (g q) = 0 := h0
    rw [← hT, sub_eq_zero, T.injective.eq_iff] at h0
    have hq0 := (mem_interior_iff q).1 hq
    rcases q with q | q
    · refine Or.inl ⟨?_, q, rfl⟩
      have h4 : w x = q.1.1 0 • c := congrArg Prod.snd h0
      show 0 < ρ (w x) 2
      rw [h4, map_smul, hρc]
      simpa [sumCoord] using hq0
    · refine Or.inr ⟨?_, q, rfl⟩
      have h4 : w x = q.1.1 0 • -c := congrArg Prod.snd h0
      show 0 < ρ' (w x) 2
      rw [h4, map_smul, hρc']
      simpa [sumCoord] using hq0
  · rintro ⟨x, _, hq⟩ ⟨-, q, rfl⟩ ⟨-, q', h4⟩
    exact Sum.inr_ne_inl h4

/-- Where a ray is crossed. -/
theorem axisPlane_eq_zero_iff (hρ : 0 < ρ.det) (hρc : ρ c = EuclideanSpace.single 2 1) (y : Space) :
    axisPlane (ρ y) = 0 ↔ ∃ s : ℝ, y = s • c := by
  constructor
  · intro h
    refine ⟨ρ y 2, (ρ.toContinuousLinearEquivOfDetNeZero hρ.ne').injective ?_⟩
    show ρ y = ρ (ρ y 2 • c)
    rw [map_smul, hρc]
    have h0 : ρ y 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 : ρ y 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    ext i
    fin_cases i <;> simp [h0, h1]
  · rintro ⟨s, rfl⟩
    rw [map_smul, hρc]
    ext i
    fin_cases i <;> simp [axisPlane_apply]

/-- **The hits with a line**: the curves of covectors that are not zero have as many hits with the
sheets over the zero section in the directions `c` and `-c` as their class says.  Each of the two
rays counts with its own sign, so the sphere has two hits.  The base points `x p` do not matter. -/
theorem exists_line_hom {Q : Opens Space} (hQ : ∀ y, y ∈ Q ↔ y ≠ 0) {c : Space} (hc : c ≠ 0) :
    ∃ a : relativeHomology ℤ (univ : Set Q) {y | ∀ s : ℝ, y.1 ≠ s • c} (subset_univ _) 2 →+ ℤ,
      (∀ P : OnePoint ℂ → Q, Continuous P →
        (∀ z, (P z).1 = !₂[-sphereVector z 0, sphereVector z 1, -sphereVector z 2]) →
        a ((relativeHomology.map ℤ (ContinuousMap.id Q) (subset_univ ∅) (subset_univ _)
          (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P)) = 2) ∧
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [BorderedRiemannSurface S] [CompactSpace S] (x : S → Space) (w : S → Q) (A), Continuous x →
        HasClass _ w A → sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet fun _ => c)
          (zeroSheet fun _ => -c) (fun p => (x p, (w p).1)) = a A := by
  obtain ⟨R, hR, hR0, hRd, hRc⟩ := exists_rayTurn hc
  obtain ⟨R', hR', hR0', hRd', hRc'⟩ := exists_rayTurn (neg_ne_zero.2 hc)
  obtain ⟨a, ha, ha'⟩ := exists_ray_hom (L := {y : Q | ∀ s : ℝ, y.1 ≠ s • c}) (fun y => (hQ y).1)
    (fun y hy => hy) hR hR0 hRd hRc
  obtain ⟨b, hb, hb'⟩ := exists_ray_hom (L := {y : Q | ∀ s : ℝ, y.1 ≠ s • c}) (fun y => (hQ y).1)
    (fun y hy s => by rw [smul_neg, ← neg_smul]; exact hy (-s)) hR' hR0' hRd' hRc'
  have hρ := axisPlane_eq_zero_iff (hRd 1) hRc
  have hρ' (y) : axisPlane (R' 1 y) = 0 → axisPlane (R 1 y) = 0 := fun h => by
    obtain ⟨s, hs⟩ := (axisPlane_eq_zero_iff (hRd' 1) hRc' y).1 h
    exact (hρ y).2 ⟨-s, by rw [hs, smul_neg, neg_smul]⟩
  refine ⟨a + b, fun P hP hPz => ?_, fun S _ _ _ _ x w A hx hA => ?_⟩
  · rw [AddMonoidHom.add_apply, ha P hP hPz, hb P hP hPz]
    norm_num
  obtain ⟨v, hv, hvA, hreg, h⟩ := exists_regular_curve hQ hc (ρ := axisPlane ∘L R 1) hρ hx hA
  obtain ⟨κ, hκ⟩ := exists_isInsideAtlas (BorderedRiemannSurface.orientation S)
  rw [h, AddMonoidHom.add_apply]
  refine sheetHits_eq_add hκ (hRd 1) hRc (hRd' 1) hRc' hv (ha' S κ v A hκ hv hvA (hreg κ hκ))
    (hb' S κ v A hκ hv hvA fun p hp => ?_)
  have h1 (ρ : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      jacobianSign κ (fun p : (𝓡∂ 2).interior S => ρ (v p).1) p ≠ 0 ↔
        ∀ e : EuclideanSpace ℝ (Fin 2), ρ (mfderiv (𝓡∂ 2) 𝓘(ℝ, Space) (fun p => (v p).1) p e) = 0 →
          e = 0 := by
    refine (hκ.jacobianSign_ne_zero_iff (ψ := fun p => ρ (v p).1)
      (ρ.contMDiff.comp hv).contMDiffAt).trans ?_
    have h2 : mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun p => ρ (v p).1) p = _ :=
      (ρ.hasMFDerivAt.comp (p : S) (hv.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h2]
    exact injective_iff_map_eq_zero _
  exact (h1 (axisPlane ∘L R' 1)).2 fun e he =>
    (h1 (axisPlane ∘L R 1)).1 (hreg κ hκ p (hρ' _ hp)) e (hρ' _ he)

end BareCurves
