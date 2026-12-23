import Canon.CyclicExpansion.Proofs.Existence.SideBand
import Canon.CyclicExpansion.Proofs.Existence.WindingLift

/-!
# The regions of a curve system and the colours beside its curves

Every region of a curve system of a closed oriented surface holds a side of one of the curves, or
is the whole surface. So the regions are finitely many and so are the colourings of a level. Every
curve has two colours on its sides, which differ by one.

## Main results

* `Canon.CurveSystem.finite_regions`: the regions are finitely many.
* `Canon.CurveSystem.IsColouring.eqOn_region`: a colouring is constant on each region.
* `Canon.CurveSystem.finite_colourings`: the colourings of a level are finitely many.
* `Canon.CurveSystem.exists_sides`: the regions on the two sides of a curve.
* `Canon.CurveSystem.exists_isSideColours`: the colours on the two sides of a curve.
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.CurveSystem

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : CurveSystem X} {σ : X → ℤ}

/-- The region of a point off the curves. -/
theorem connectedComponentIn_mem_regions {x : X} (hx : x ∉ C.support) :
    connectedComponentIn C.supportᶜ x ∈ C.regions :=
  mem_image_of_mem _ hx

/-- A region is the component of each of its points. -/
theorem eq_connectedComponentIn {P : Set X} (hP : P ∈ C.regions) {x : X} (hx : x ∈ P) :
    P = connectedComponentIn C.supportᶜ x := by
  obtain ⟨y, -, rfl⟩ := hP
  exact connectedComponentIn_eq hx

/-- Different regions are disjoint. -/
theorem disjoint_regions {P Q : Set X} (hP : P ∈ C.regions) (hQ : Q ∈ C.regions) (h : P ≠ Q) :
    Disjoint P Q :=
  disjoint_left.2 fun _ hx hx' =>
    h ((eq_connectedComponentIn hP hx).trans (eq_connectedComponentIn hQ hx').symm)

/-- The regions cover the complement of the curves. -/
theorem sUnion_regions : ⋃₀ C.regions = C.supportᶜ := by
  refine Subset.antisymm (sUnion_subset fun P hP => (isConnected_region hP).2) fun x hx => ?_
  exact ⟨_, connectedComponentIn_mem_regions hx, mem_connectedComponentIn hx⟩

/-- A colouring is constant on each region. -/
theorem IsColouring.eqOn_region (hσ : C.IsColouring σ) {P : Set X} (hP : P ∈ C.regions) {x y : X}
    (hx : x ∈ P) (hy : y ∈ P) : σ x = σ y :=
  (isConnected_region hP).1.isPreconnected.constant (fun z hz =>
    (continuousAt_const.congr
      (EventuallyEq.symm (hσ.eventually_eq z ((isConnected_region hP).2 hz)))).continuousWithinAt)
    hx hy

/-- A side of a band off the curves lies in the region of each of its points. -/
theorem side_subset_region {e : Fin C.numCurves → ℝ × ℝ → X}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t)
    (hd : Pairwise (Disjoint on fun i => range (e i))) (i : Fin C.numCurves) {S : Set ℝ}
    (hS : IsConnected S) (h0 : (0 : ℝ) ∉ S) {s : ℝ} (hs : s ∈ S) :
    e i '' (univ ×ˢ S) ⊆ connectedComponentIn C.supportᶜ (e i (0, s)) := by
  refine ((he i).1.isConnected_image_prod hS).isPreconnected.subset_connectedComponentIn
    ⟨(0, s), ⟨trivial, hs⟩, rfl⟩ ?_
  rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ hc
  exact h0 ((band_mem_support_iff he hd).1 hc ▸ hq)

variable [T2Space X] [IsManifold (𝓡 2) ∞ X]

/-- The regions are finitely many. -/
theorem finite_regions [ConnectedSpace X] (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X) :
    C.regions.Finite := by
  obtain ⟨e, he, hd⟩ := C.exists_bands o
  refine ((finite_range fun k : Fin C.numCurves × Bool =>
    connectedComponentIn C.supportᶜ (e k.1 (0, bif k.2 then 1 else -1))).insert univ).subset
    fun P hP => ?_
  by_cases hc : closure P ⊆ P
  · exact .inl (IsClopen.eq_univ ⟨isClosed_of_closure_subset hc, isOpen_region hP⟩
      (isConnected_region hP).1.nonempty)
  obtain ⟨x, hx, hxP⟩ := not_subset.1 hc
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 ((closure_region_subset hP hx).resolve_left hxP)
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := mem_closure_iff.1 hx _ (he i).1.isLocalDiffeomorph.isOpen_range
    ⟨(t, 0), ((he i).2 t).trans ht⟩
  rcases lt_trichotomy q.2 0 with h | h | h
  · refine .inr ⟨(i, false), ?_⟩
    rw [eq_connectedComponentIn hP hq]
    exact connectedComponentIn_eq (side_subset_region he hd i isConnected_Iio self_notMem_Iio
      (show (-1 : ℝ) < 0 by norm_num) ⟨q, ⟨trivial, h⟩, rfl⟩)
  · exact absurd ((band_mem_support_iff he hd).2 h) ((isConnected_region hP).2 hq)
  · refine .inr ⟨(i, true), ?_⟩
    rw [eq_connectedComponentIn hP hq]
    exact connectedComponentIn_eq (side_subset_region he hd i isConnected_Ioi self_notMem_Ioi
      (show (0 : ℝ) < 1 by norm_num) ⟨q, ⟨trivial, h⟩, rfl⟩)

/-- The colourings of a level are finitely many. -/
theorem finite_colourings [ConnectedSpace X] (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X)
    (r : ℕ) : (C.colourings r).Finite := by
  have := (C.finite_regions o).to_subtype
  let f : (X → ℤ) → C.regions → ℤ := fun σ V => σ V.2.choose
  have hbox : (Set.pi univ fun _ : C.regions => Ioo (0 : ℤ) r).Finite :=
    Finite.pi fun _ => finite_Ioo _ _
  refine Finite.of_injOn (f := f) (t := Set.pi univ fun _ : C.regions => Ioo (0 : ℤ) r)
    (fun σ hσ V _ => hσ.2.2 _ V.2.choose_spec.1) (fun σ hσ σ' hσ' h => funext fun x => ?_) hbox
  by_cases hx : x ∈ C.support
  · rw [hσ.2.1 x hx, hσ'.2.1 x hx]
  have hV := connectedComponentIn_mem_regions hx
  have hz : hV.choose ∈ connectedComponentIn C.supportᶜ x :=
    hV.choose_spec.2.le (mem_connectedComponentIn hV.choose_spec.1)
  rw [hσ.1.eqOn_region hV (mem_connectedComponentIn hx) hz,
    hσ'.1.eqOn_region hV (mem_connectedComponentIn hx) hz]
  exact congrFun h ⟨_, hV⟩

/-- Every curve has a region on its left and one on its right: with the curve they fill a
neighbourhood of each of its points, and their colours are those on the sides of the curve. -/
theorem exists_sides (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X) (i : Fin C.numCurves) :
    ∃ P Q : C.regions,
      (∀ σ, C.IsColouring σ → ∀ x ∈ (P : Set X), ∀ y ∈ (Q : Set X),
        C.IsSideColours o σ i (σ x) (σ y)) ∧
      (∀ x ∈ (C.curve i).range, (P : Set X) ∪ Q ∪ (C.curve i).range ∈ 𝓝 x) ∧
      (C.curve i).range ⊆ closure (P : Set X) ∧ (C.curve i).range ⊆ closure (Q : Set X) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  -- the plane as a product, and an oriented band
  let F : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hF : ∀ p, F p = (p 0, p 1) := fun p => rfl
  obtain ⟨e₀, he₀, hcore, hor⟩ :=
    (C.curve i).exists_band o (pushOrientation F.toLinearEquiv (euclideanOrientation 2))
  -- a width at which it meets no other curve
  let U : Set X := (⋃ j : {j // j ≠ i}, (C.curve j).range)ᶜ
  have hU : IsOpen U :=
    (isClosed_iUnion_of_finite fun j => (C.curve _).isCompact_range.isClosed).isOpen_compl
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hU.preimage he₀.contMDiff.continuous) (by
      rintro ⟨t, s⟩ ⟨-, rfl : s = 0⟩ h
      obtain ⟨⟨j, hj⟩, hjt⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (C.disjoint hj) hjt ⟨t, (hcore t).symm⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  have hoff : ∀ t s : ℝ, |s| < ε → s ≠ 0 → e₀ (t, s) ∉ C.support := fun t s hs hs0 h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases hji : j = i
    · obtain ⟨t', ht'⟩ := hji ▸ hj
      exact hs0 (he₀.injective_mod _ _ ((hcore t').trans ht')).1.symm
    · have hint := he₀.apply_add_int (Int.fract t) s ⌊t⌋
      rw [Int.fract_add_floor] at hint
      exact (hint ▸ huv ⟨hu ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        hball (by simpa using hs)⟩ : e₀ (t, s) ∈ U) (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  have hside : ∀ S : Set ℝ, IsConnected S → S ⊆ Ioo (-ε) ε → (0 : ℝ) ∉ S →
      ∃ P : C.regions, e₀ '' (univ ×ˢ S) ⊆ P := fun S hS hsub h0 => by
    obtain ⟨y, hy⟩ := (he₀.isConnected_image_prod hS).nonempty
    have hsupp : e₀ '' (univ ×ˢ S) ⊆ C.supportᶜ := by
      rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
      exact hoff t s (abs_lt.2 (hsub hs)) fun h => h0 (h ▸ hs)
    exact ⟨⟨_, connectedComponentIn_mem_regions (hsupp hy)⟩,
      (he₀.isConnected_image_prod hS).isPreconnected.subset_connectedComponentIn hy hsupp⟩
  obtain ⟨P, hP⟩ := hside _ (isConnected_Ioo hε) (Ioo_subset_Ioo (by linarith) le_rfl)
    fun h => lt_irrefl _ h.1
  obtain ⟨Q, hQ⟩ := hside _ (isConnected_Ioo (neg_lt_zero.2 hε)) (Ioo_subset_Ioo le_rfl hε.le)
    fun h => lt_irrefl _ h.2
  -- the band read on the plane
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
      (ε • EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℝ))
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := F.toContinuousLinearMap.comp D
  have hL : ∀ p, L p = (p 0, ε * p 1) := fun p => by simp [L, hF, D]
  have hes : ContMDiff (𝓡 2) (𝓡 2) ∞ (e₀ ∘ L) := he₀.contMDiff.comp L.contDiff.contMDiff
  have heo : ∀ p, PreservesOrientationAt (standardOrientation 2) o (e₀ ∘ L) p := fun p => by
    refine PreservesOrientationAt.comp (hor (L p)) ?_ (he₀.contMDiff.mdifferentiableAt (by simp))
      L.differentiableAt.mdifferentiableAt
    change PreservesOrientation (differential _ _ L p).toLinearMap _ _
    rw [differential, mfderiv_eq_fderiv, L.fderiv]
    refine PreservesOrientation.comp ((preservesOrientation_self_iff_det_pos _ _).2 ?_)
      (preservesOrientation_push _ _)
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simpa [LinearMap.toMatrix_apply, D] using hε
  refine ⟨P, Q, fun σ hσ x hx y hy => ⟨_, hes, heo, fun t => ?_, fun p hp => ?_⟩, fun x hx => ?_,
    ?_, ?_⟩
  · simp [hL, hcore]
  · obtain ⟨h1, h2⟩ := hp
    refine ⟨hσ.eqOn_region P.2 (hP ⟨L p, ⟨trivial, ?_⟩, rfl⟩) hx,
      hσ.eqOn_region Q.2 (hQ ⟨L !₂[p 0, -(p 1)], ⟨trivial, ?_⟩, rfl⟩) hy⟩
    · rw [hL]
      exact ⟨mul_pos hε h1, mul_lt_of_lt_one_right hε h2⟩
    · simp only [hL, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨t, rfl⟩ := hx
    refine mem_of_superset ((he₀.isLocalDiffeomorph.isOpenMap _
      (isOpen_univ.prod isOpen_Ioo)).mem_nhds ⟨(t, 0), ⟨trivial, neg_lt_zero.2 hε, hε⟩, hcore t⟩) ?_
    rintro _ ⟨⟨t', s⟩, ⟨-, hs⟩, rfl⟩
    rcases lt_trichotomy s 0 with h | rfl | h
    · exact .inl (.inr (hQ ⟨_, ⟨trivial, hs.1, h⟩, rfl⟩))
    · exact .inr ⟨t', (hcore t').symm⟩
    · exact .inl (.inl (hP ⟨_, ⟨trivial, h, hs.2⟩, rfl⟩))
  · exact (he₀.range_core_subset_closure hcore (by simp [closure_Ioo hε.ne, hε.le])).trans
      (closure_mono hP)
  · exact (he₀.range_core_subset_closure hcore
      (by simp [closure_Ioo (neg_lt_zero.2 hε).ne, hε.le])).trans (closure_mono hQ)

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] in
/-- The colours of two regions which fill a neighbourhood of a point of a curve, up to the curves,
and have it in their closures differ by one. -/
theorem IsColouring.abs_sub_eq_one (hσ : C.IsColouring σ) {P Q : C.regions} {p : X}
    (hp : p ∈ C.support) (hnhds : (P : Set X) ∪ Q ∪ C.support ∈ 𝓝 p) (hP : p ∈ closure (P : Set X))
    (hQ : p ∈ closure (Q : Set X)) {x y : X} (hx : x ∈ (P : Set X)) (hy : y ∈ (Q : Set X)) :
    |σ x - σ y| = 1 := by
  obtain ⟨a, hev, h₀, h₁⟩ := hσ.exists_step p hp
  have hnear : ∀ᶠ z in 𝓝[C.supportᶜ] p, σ z = σ x ∨ σ z = σ y := by
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz hzC
    rcases hz with (hz | hz) | hz
    · exact .inl (hσ.eqOn_region P.2 hz hx)
    · exact .inr (hσ.eqOn_region Q.2 hz hy)
    · exact absurd hz hzC
  have hval : ∀ (R : C.regions), p ∈ closure (R : Set X) → ∀ z ∈ (R : Set X),
      σ z = a ∨ σ z = a + 1 := fun R hR z hz => by
    obtain ⟨u, hu, hu'⟩ := ((mem_closure_iff_frequently.1 hR).and_eventually
      (eventually_nhdsWithin_iff.1 hev)).exists
    rw [hσ.eqOn_region R.2 hz hu]
    exact hu' ((isConnected_region R.2).2 hu)
  have hx' := hval _ hP x hx
  have hy' := hval _ hQ y hy
  obtain ⟨u, hu, hu'⟩ := (h₀.and_eventually hnear).exists
  obtain ⟨w, hw, hw'⟩ := (h₁.and_eventually hnear).exists
  rw [abs_eq zero_le_one]
  omega

/-- Every curve has colours on its two sides, which differ by one. -/
theorem exists_isSideColours (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X) {σ : X → ℤ}
    (hσ : C.IsColouring σ) (i : Fin C.numCurves) :
    ∃ l r, C.IsSideColours o σ i l r ∧ |l - r| = 1 := by
  obtain ⟨P, Q, hside, hnhds, hP, hQ⟩ := C.exists_sides o i
  obtain ⟨x, hx⟩ := (isConnected_region P.2).1.nonempty
  obtain ⟨y, hy⟩ := (isConnected_region Q.2).1.nonempty
  exact ⟨σ x, σ y, hside σ hσ x hx y hy, hσ.abs_sub_eq_one (mem_iUnion.2 ⟨i, 0, rfl⟩)
    (mem_of_superset (hnhds _ ⟨0, rfl⟩) (union_subset_union_right _ (subset_iUnion (fun j =>
      (C.curve j).range) i))) (hP ⟨0, rfl⟩) (hQ ⟨0, rfl⟩) hx hy⟩

end Canon.CurveSystem

end
