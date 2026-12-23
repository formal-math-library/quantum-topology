/-
The value of a curve does not depend on the direction of the chains.
-/
import Canon.Lemmas.BareCurves.BoundaryClass
import Canon.Lemmas.BareCurves.FramingTurns
import Canon.Lemmas.BareCurves.HitTurns
import Canon.Lemmas.BareCurves.SkewHits

/-!
# The value of a curve and the direction of the chains

When the direction in which the chains leave the threefold turns about the boundary of a curve, the
framing of the boundary changes by these turns, and the curve loses as many hits.  So the value
stays the same.

## Main results

* `BareCurves.ChainSystem.valueAt_eq_valueAt`: the value does not depend on the direction.
* `BareCurves.ChainSystem.value_eq_valueAt`: the value of a clean curve.
-/

open AlgebraicTopology Homfly Manifold Metric Set SkeinCount SkeinStructure.BandBridge
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X}
  {i : SkeinCount.thickening F → X} (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
  (C : ChainSystem part J i)

namespace ChainSystem

/-- A path between two directions. -/
private def between (η η' : R3) (s : ℝ) : R3 :=
  η + Real.smoothTransition s • (η' - η)

private theorem between_mem {η η' : R3} (hη : η ∈ ball 0 1) (hη' : η' ∈ ball (0 : R3) 1) (s : ℝ) :
    between η η' s ∈ ball 0 1 :=
  (convex_ball _ _).add_smul_sub_mem hη hη'
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

private theorem between_zero (η η' : R3) : between η η' 0 = η := by
  simp [between]

private theorem between_one (η η' : R3) : between η η' 1 = η' := by
  simp [between]

private theorem contDiff_between (η η' : R3) : ContDiff ℝ ∞ (between η η') :=
  contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)

/-- The chains move smoothly. -/
private theorem contMDiff_between {η η' : R3} (hη : η ∈ ball 0 1) (hη' : η' ∈ ball (0 : R3) 1)
    (k : ι) (t : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Room) ∞
      fun q : ℝ × C.carrier k => C.toFun k (t, between η η' q.1) q.2 := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓘(ℝ, ℝ × R3).prod (𝓡∂ 4)) ∞
      fun q : ℝ × C.carrier k => ((t, between η η' q.1), q.2) := by
    refine ContMDiff.prodMk ?_ contMDiff_snd
    have h2 : ContDiff ℝ ∞ fun s : ℝ => (t, between η η' s) :=
      contDiff_const.prodMk (contDiff_between η η')
    exact h2.contMDiff.comp contMDiff_fst
  exact (C.contMDiffOn_toFun k).comp_contMDiff h1
    fun q => ⟨⟨trivial, between_mem hη hη' _⟩, trivial⟩

section

variable {t : ℝ} {u : BareMap (range i)} (hu : IsClean E u) (hu' : IsEdgeHolomorphic (J t) u.toFun)
  {η η' : R3} (hη : η ∈ ball 0 1) (hη' : η' ∈ ball 0 1) (h : C.IsSkew (t, η) u)
  (h' : C.IsSkew (t, η') u)
include hi hu hu' hη hη' h h'

/-- The number of hits on closed components does not depend on the direction. -/
private theorem hits_eq_hits (k : ι) {K : Set u.carrier} (hK : IsClopen K)
    (hKb : Disjoint K ((𝓡∂ 2).boundary u.carrier)) :
    C.hits k (t, η') u K = C.hits k (t, η) u K := by
  have hf := (C.contMDiff_room.comp hu'.1).continuous
  have hg := (C.contMDiff_between hη hη' k t).continuous
  obtain ⟨Y, hY, hY'⟩ := C.exists_isCompact k {t} isCompact_singleton (range (C.room ∘ u.toFun))
    (range_comp_subset_range _ _) (isCompact_range hf)
  have h1 := (C.hasHits hi hu' hu hη h k hK)
  have h2 : HasHits (C.orientation k) K (C.room ∘ u.toFun) (C.toFun k (t, η'))
      (C.hits k (t, η) u K) := by
    have h3 := HasHits.of_homotopy (o := C.orientation k) (n := C.hits k (t, η) u K) hK.isOpen
      (f := fun _ => C.room ∘ u.toFun) (g := fun s => C.toFun k (t, between η η' s))
      (hf.comp continuous_snd).continuousOn hg ?_ (by rwa [between_zero])
    · rwa [between_one] at h3
    have h4 : {q : ℝ × u.carrier × C.carrier k | q.1 ∈ Icc 0 1 ∧
        q.2 ∈ hitSet K (C.room ∘ u.toFun) (C.toFun k (t, between η η' q.1))} =
        (Icc 0 1 ×ˢ K ×ˢ Y) ∩
          {q | C.room (u.toFun q.2.1) = C.toFun k (t, between η η' q.1) q.2.2} := by
      ext ⟨s, p, w⟩
      refine ⟨fun ⟨hs, hp, hw, e⟩ => ⟨⟨hs, hp.1, hY' t rfl _ (between_mem hη hη' s) w
        (e ▸ mem_range_self p)⟩, e⟩, fun ⟨⟨hs, hp, _⟩, e⟩ => ?_⟩
      have hp' := ((𝓡∂ 2).compl_boundary (M := u.carrier)).subset (disjoint_left.1 hKb hp)
      refine ⟨hs, ⟨hp, hp'⟩, ((𝓡∂ 4).compl_boundary (M := C.carrier k)).subset fun hw => ?_, e⟩
      have hwall := C.isWall k t _ (between_mem hη hη' s)
      rw [← hwall.isBoundary.2.2.1] at hw
      obtain ⟨m, rfl⟩ := hw
      exact hu.2.2.2 p hp' ⟨_, C.isOpenEmbedding_room.injective ((hwall.apply_edge m).symm.trans
        e.symm)⟩
    rw [h4]
    exact (isCompact_Icc.prod (hK.isClosed.isCompact.prod hY)).inter_right (isClosed_eq
      (hf.comp (continuous_fst.comp continuous_snd)) (hg.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  exact (C.hasHits hi hu' hu hη' h' k hK).unique hK.isOpen hf.continuousOn
    (C.isWall k t η' hη').contMDiff.continuous h2

omit hi hu hu' hη hη' h h' in
/-- A closed curve stays in its part. -/
private theorem part_eq (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    {c : ℝ → SkeinCount.thickening F} (hc : Continuous fun s => (c s : R3)) (s : ℝ) :
    part (c s) = part (c 0) :=
  (IsLocallyConstant.iff_eventually_eq _ |>.2 fun s => hc.continuousAt.eventually
    (hpart _ (c s).2)).apply_eq_of_preconnectedSpace s 0

/-- **The number of hits of the open part** changes by the number of turns of the direction. -/
private theorem hits_openPart [DecidableEq ι]
    (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p) {n : ℕ}
    {γ : Fin n → ℝ → u.carrier} {c : Fin n → ℝ → SkeinCount.thickening F} (hγ : IsBoundaryLoops γ)
    (hc : ∀ j s, i (c j s) = u.toFun (γ j s)) (hcs : ∀ j, ContDiff ℝ ∞ fun s => (c j s : R3))
    {w : Fin n → ℤ} (hw : ∀ j, HasTurns (deriv fun s => (c j s : R3))
      (fun s => C.direction (t, η) (c j s)) (fun s => C.direction (t, η') (c j s)) (w j)) (k : ι) :
    C.hits k (t, η') u (openPart _) =
      C.hits k (t, η) u (openPart _) - ∑ j with part (c j 0) = k, w j := by
  have hf := C.contMDiff_room.comp hu'.1
  have hr := C.isOpenEmbedding_room.injective
  -- the curves in this part
  let σ := (Fintype.equivFin {j // part (c j 0) = k}).symm
  have hk (a) (s : ℝ) : (c (σ a) s : R3) ∈ C.piece k :=
    (C.mem_piece_iff _ (c (σ a) s).2 k).2 ((part_eq hpart (hcs (σ a)).continuous s).trans (σ a).2)
  have hrim : IsRim (C.core k) (openPart u.carrier) (C.room ∘ u.toFun) (fun a => γ (σ a))
      fun a s => ⟨c (σ a) s, hk a s⟩ := by
    refine ⟨fun a => (hγ.1 _).1, fun a s => ((hγ.1 _).2 s).1, fun a s =>
      ⟨⟨_, mem_connectedComponent, ((hγ.1 _).2 s).2.1⟩, ((hγ.1 _).2 s).2.1⟩,
      fun a s => ((hγ.1 _).2 s).2.2, fun p hp hp' => ?_, fun a s => congrArg C.room (hc _ s)⟩
    obtain ⟨m, hm⟩ := hp'
    obtain ⟨⟨j, s⟩, ⟨hs, rfl⟩, huniq⟩ := hγ.2 p hp.2
    have h1 : c j s = ⟨m, C.piece_le k m.2⟩ :=
      hi.isEmbedding.injective ((hc j s).trans (hr hm).symm)
    have h2 : part (c j 0) = k := by
      rw [← part_eq hpart (hcs j).continuous s, h1]
      exact (C.mem_piece_iff m (C.piece_le k m.2) k).1 m.2
    refine ⟨(σ.symm ⟨j, h2⟩, s), ⟨hs, by simp⟩, fun q hq => ?_⟩
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (huniq (σ q.1, q.2) hq)
    exact Prod.ext (σ.eq_symm_apply.2 (Subtype.ext h3)) h4
  obtain ⟨Z, hZ, hZ', hZr⟩ := exists_compact_between (isCompact_range hf.continuous)
    C.isOpenEmbedding_room.isOpen_range (range_comp_subset_range _ _)
  obtain ⟨Y, hY, hY'⟩ := C.exists_isCompact k {t} isCompact_singleton Z hZr hZ
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, R3) ∞
      fun q : ℝ × C.piece k => C.direction (t, between η η' q.1) q.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × R3) ∞
        fun q : ℝ × C.piece k => (t, (q.2 : R3)) :=
      contMDiff_const.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)
    have h2 (q : ℝ × C.piece k) : (t, (q.2 : R3)) ∈ univ ×ˢ (SkeinCount.thickening F : Set R3) :=
      ⟨trivial, C.piece_le k q.2.2⟩
    simp only [C.direction_eq t (between _ _ _)]
    exact (C.contDiffOn_direction.contMDiffOn.comp_contMDiff h1 h2).add
      ((C.contDiffOn_scale.contMDiffOn.comp_contMDiff h1 h2).smul
        ((contDiff_between η η').contMDiff.comp contMDiff_fst))
  have h1 := HasHits.sub_eq_neg_sum (C.isCore t k) (isClopen_openPart (S := u.carrier)) isOpen_univ
    (C.contMDiff_between hη hη' k t) (V := fun s m => C.direction (t, between η η' s) m)
    (edge := C.edge k t) hV (fun s _ => C.isWall k t _ (between_mem hη hη' s))
    (fun s _ m _ => C.direction_ne_zero t _ (between_mem hη hη' s) m (C.piece_le k m.2)) hf
    (fun p hp ⟨m, hm⟩ => hu.2.2.2 p hp.2 ⟨_, hr hm⟩) (fun p hp => ?_) (fun p hp m hm => ?_)
    ((image_subset_range _ _).trans hZ') hY (fun s _ => hY' t rfl _ (between_mem hη hη' s))
    hrim (w := fun a => w (σ a)) (fun a => ?_) (n₀ := C.hits k (t, η) u (openPart _))
    (n₁ := C.hits k (t, η') u (openPart _)) ?_ ?_
  · have h2 : ∑ a, w (σ a) = ∑ j with part (c j 0) = k, w j := by
      rw [σ.sum_comp fun j => w j]
      exact (Finset.sum_subtype _ (by simp) w).symm
    rw [← h2]
    linarith
  · obtain ⟨m, hm⟩ := u.mapsTo_boundary hp.2
    by_cases h2 : part m = k
    · exact .inl ⟨⟨m, (C.mem_piece_iff m m.2 k).2 h2⟩, trivial, congrArg C.room hm⟩
    · refine .inr ⟨fun ⟨m', hm'⟩ => h2 ?_, fun s _ w hw => C.notMem k t _ (between_mem hη hη' s) w m
        h2 (hw.symm.trans (congrArg C.room hm.symm))⟩
      rw [hi.isEmbedding.injective (hm.trans (hr hm').symm)]
      exact (C.mem_piece_iff m' (C.piece_le k m'.2) k).1 m'.2
  · obtain ⟨τ, h2, h3⟩ := C.exists_mfderiv_eq hi hu' hp.2 hm
    refine ⟨τ, fun h4 => ?_, h3⟩
    have h5 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 :=
      hu.2.2.1 p (h2.symm.trans ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, C.piece_le k m.2⟩)
        h4).trans ((map_zero _).trans (map_zero (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)).symm)))
    simpa using congrArg (· 1) h5
  · simpa only [between_zero, between_one] using hw (σ a)
  · rw [between_zero]
    exact C.hasHits hi hu' hu hη h k isClopen_openPart
  · rw [between_one]
    exact C.hasHits hi hu' hu hη' h' k isClopen_openPart

end

include hi

variable [IsManifold 𝓘(ℝ, E) ∞ X] {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Fintype ι] {a : ι → Rˣ} {z : Rˣ} {b : BareMap (∅ : Set X) → R} {Φ : ClosedLink F → V}

/-- **The value of a curve** does not depend on the direction of the chains. -/
theorem valueAt_eq_valueAt (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    (hΦ : IsSkeinValue part a (z : R) Φ) {t : ℝ} {u : BareMap (range i)} (hu : IsClean E u)
    (hu' : IsEdgeHolomorphic (J t) u.toFun) {η η' : R3} (hη : η ∈ ball 0 1) (hη' : η' ∈ ball 0 1)
    (h : C.IsSkew (t, η) u) (h' : C.IsSkew (t, η') u) :
    C.valueAt a z b Φ (t, η) u = C.valueAt a z b Φ (t, η') u := by
  classical
  obtain ⟨n, γ, c, hγ, hc, -, hcs, hcd⟩ := exists_boundaryCurves hi hu.1 u.mapsTo_boundary
  have hf := C.isCurvesIn hi hu h hγ hc hcs hcd
  have hf' := C.isCurvesIn hi hu h' hγ hc hcs hcd
  choose w hw using fun j => exists_hasTurns ((hcs j).continuous_deriv (by simp))
    (hf.1.contDiff_field j).continuous (hf'.1.contDiff_field j).continuous
    (fun s => (deriv_comp_add_const _ 1 s).symm.trans (congrArg (fun f => deriv f s)
      (funext (hf.1.periodic j)))) (hf.1.periodic_field j) (hf'.1.periodic_field j)
    (hf.1.indep j) (hf'.1.indep j)
  have h1 (p : u.carrier) : C.factor a b (t, η') u p = C.factor a b (t, η) u p := by
    by_cases hp : p ∈ openPart u.carrier
    · rw [factor, factor, dif_pos hp, dif_pos hp]
    · have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
      have h2 (k : ι) := hits_eq_hits hi C hu hu' hη hη' h h' k
        ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ (disjoint_left.2 fun q hq hq' =>
          hp ⟨q, hq, hq'⟩)
      rw [factor, factor, dif_neg hp, dif_neg hp]
      simp only [h2]
  have h2 : ∏ k, a k ^ C.hits k (t, η) u (openPart _) =
      (∏ k, a k ^ C.hits k (t, η') u (openPart _)) * ∏ j, a (part (c j 0)) ^ w j := by
    have h3 (k : ι) (s : Finset (Fin n)) : a k ^ ∑ j ∈ s, w j = ∏ j ∈ s, a k ^ w j := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add, ih]
    rw [← Finset.prod_fiberwise _ (fun j => part (c j 0)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h4 : ∏ j with part (c j 0) = k, a (part (c j 0)) ^ w j = ∏ j with part (c j 0) = k,
        a k ^ w j := Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
    rw [hits_openPart hi C hu hu' hη hη' h h' hpart hγ hc hcs hw k, zpow_sub, h3, h4,
      inv_mul_cancel_right]
  rw [valueAt, valueAt, C.boundaryClass_eq hi hΦ hu.1 hγ hc hf,
    C.boundaryClass_eq hi hΦ hu.1 hγ hc hf', hΦ.eq_of_hasTurns hf hf' w hw, h2]
  simp only [h1, smul_smul, mul_assoc]

/-- The value of a clean curve, for any direction that is nowhere tangent to its boundary. -/
theorem value_eq_valueAt (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    (hΦ : IsSkeinValue part a (z : R) Φ) {t : ℝ} {u : BareMap (range i)} (hu : IsClean E u)
    (hu' : IsEdgeHolomorphic (J t) u.toFun) {η : R3} (hη : η ∈ ball 0 1)
    (h : C.IsSkew (t, η) u) : C.value a z b Φ (t, u) = C.valueAt a z b Φ (t, η) u := by
  have h1 : ∃ η ∈ ball 0 1, C.IsSkew (t, η) u := ⟨η, hη, h⟩
  rw [value, dif_pos h1]
  exact C.valueAt_eq_valueAt hi hpart hΦ hu hu' h1.choose_spec.1 hη h1.choose_spec.2 h

end ChainSystem

end BareCurves
