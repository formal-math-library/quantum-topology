/-
Curves away from a set that carries the loops separate.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Finitary.CappedEnd
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The side of a curve away from the loops

Let `K` be a set of a surface such that maps constant on `K` kill all loops.  A simple closed
curve with a band off `K` separates the two sides of the band: otherwise the dual map of the band
would wind once along a loop.  So, when `K` is connected, one side of the band lies in a component
of the complement of the curve which misses `K`, and this component with the band is the piece of
a `Canon.SideBand`.

## Main results

* `Canon.IsAnnularBand.connectedComponentIn_ne_of_killsLoops`: the two sides are separated;
* `Canon.SimpleClosedCurve.exists_sideBand`: the side band of the side away from `K`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Real

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {K : Set M} {γ : SimpleClosedCurve (𝓡 2) M} {e : ℝ × ℝ → M}

omit [IsManifold (𝓡 2) ∞ M] in
/-- The two sides of a band are in different components of the complement of its core, when
maps constant on a set off the band kill all loops. -/
theorem IsAnnularBand.connectedComponentIn_ne_of_killsLoops
    (hkill : ∀ f : C(M, Circle), (∀ x ∈ K, f x = 1) → ∀ (x : M) (q : Path x x),
      (q.map f.continuous).Homotopic (Path.refl (f x)))
    (he : IsAnnularBand (𝓡 2) e) (hcore : ∀ t, e (t, 0) = γ t) (hKe : Disjoint K (range e)) :
    connectedComponentIn γ.rangeᶜ (e (0, 1)) ≠ connectedComponentIn γ.rangeᶜ (e (0, -1)) := by
  intro heq
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  set C := connectedComponentIn γ.rangeᶜ (e (0, 1))
  have hmem : ∀ s : ℝ, s ≠ 0 → e (0, s) ∈ γ.rangeᶜ := fun s hs =>
    he.image_prod_subset_compl hcore (S := {s}) (by simpa using hs.symm) ⟨(0, s), ⟨trivial, rfl⟩, rfl⟩
  have hCo : IsOpen C := γ.isCompact_range.isClosed.isOpen_compl.connectedComponentIn
  have hpc : IsPathConnected C := hCo.isConnected_iff_isPathConnected.1
    ⟨⟨_, mem_connectedComponentIn (hmem 1 one_ne_zero)⟩, isPreconnected_connectedComponentIn⟩
  have hj : JoinedIn C (e (0, 1)) (e (0, -1)) :=
    hpc.joinedIn _ (mem_connectedComponentIn (hmem 1 one_ne_zero)) _
      (heq ▸ mem_connectedComponentIn (hmem (-1) (by norm_num)))
  set η := hj.somePath
  let f : C(M, Circle) := ⟨dualMap e, continuous_induced_rng.2 he.contMDiff_dualMap.continuous⟩
  have hfK : ∀ x ∈ K, f x = 1 := fun x hx => by
    show dualMap e x = 1
    exact extend_apply' _ _ _ fun ⟨q, hq⟩ => disjoint_left.1 hKe hx ⟨q, hq⟩
  have hfe : ∀ q, f (e q) = Band.phase q.2 := fun q => he.dualMap_apply q
  have hη : ∀ t, (f (η t) : ℂ) ∈ Complex.slitPlane := fun t => by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, Circle.coe_ne_zero _⟩
    have h' : f (η t) = Circle.exp π := by rw [← h, Circle.exp_arg]
    obtain ⟨u, hu⟩ := he.dualMap_eq_exp_pi_iff.1 h'
    exact connectedComponentIn_subset _ _ (hj.somePath_mem t) ⟨u, (hcore u).symm.trans hu⟩
  have hstep : Band.step (-1) = 0 ∧ Band.step 1 = 1 := by
    constructor
    · exact Real.smoothTransition.zero_of_nonpos (by norm_num)
    · exact Real.smoothTransition.one_of_one_le (by norm_num)
  have hphase : Band.phase 1 = 1 ∧ Band.phase (-1) = 1 :=
    ⟨Band.phase_of_notMem_Icc (fun h => absurd h.2 (by norm_num)),
      Band.phase_of_notMem_Icc (fun h => absurd h.1 (by norm_num))⟩
  -- the loop across the band, and a real lift of its phase
  let seg : Path (e (0, -1)) (e (0, 1)) :=
    { toFun := fun t => e (0, 2 * (t : ℝ) - 1)
      continuous_toFun := he.contMDiff.continuous.comp (by fun_prop)
      source' := by simp
      target' := by norm_num }
  let L₁ : Path (0 : ℝ) (2 * π) :=
    { toFun := fun t => 2 * π * Band.step (2 * (t : ℝ) - 1)
      continuous_toFun := continuous_const.mul (Band.contDiff_step.continuous.comp (by fun_prop))
      source' := by simp [hstep.1]
      target' := by norm_num [hstep.2] }
  let L₂ : Path (2 * π) (2 * π) :=
    { toFun := fun t => 2 * π + Complex.arg (f (η t) : ℂ)
      continuous_toFun := continuous_const.add (continuous_iff_continuousAt.2 fun t =>
        (Complex.continuousAt_arg (hη t)).comp
          (f := fun t => (f (η t) : ℂ))
          ((continuous_subtype_val.comp (f.continuous.comp η.continuous)).continuousAt))
      source' := by simp [hfe, hphase.1]
      target' := by simp [hfe, hphase.2] }
  have hexp : ∀ t, Circle.exp ((L₁.trans L₂) t) = f ((seg.trans η) t) := fun t => by
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · exact ((hfe (0, 2 * (2 * (t : ℝ)) - 1)).trans (by rfl)).symm
    · show Circle.exp (2 * π + _) = _
      rw [Circle.exp_add, Circle.exp_two_pi, one_mul, Circle.exp_arg]
  have hcov := Circle.isCoveringMap_exp
  have h := hkill f hfK _ (seg.trans η)
  have h0 : f (e (0, -1)) = Circle.exp 0 := by rw [hfe, hphase.2, Circle.exp_zero]
  set δ : C(unitInterval, Circle) := ((seg.trans η).map f.continuous).toContinuousMap
  set ρ : C(unitInterval, Circle) := (Path.refl (f (e (0, -1)))).toContinuousMap
  have hδ0 : δ 0 = Circle.exp 0 := ((seg.trans η).map f.continuous).source.trans h0
  have hρ0 : ρ 0 = Circle.exp 0 := (Path.refl (f (e (0, -1)))).source.trans h0
  have hend := hcov.liftPath_apply_one_eq_of_homotopicRel h (0 : ℝ) hδ0 hρ0
  have e1 : (L₁.trans L₂).toContinuousMap = hcov.liftPath δ 0 hδ0 :=
    (hcov.eq_liftPath_iff' hδ0).2 ⟨funext hexp, (L₁.trans L₂).source⟩
  have e2 : ContinuousMap.const unitInterval (0 : ℝ) = hcov.liftPath ρ 0 hρ0 :=
    (hcov.eq_liftPath_iff' hρ0).2 ⟨funext fun _ => h0.symm, rfl⟩
  rw [← e1, ← e2] at hend
  have : (2 * π : ℝ) = 0 := (L₁.trans L₂).target.symm.trans hend
  linarith [Real.pi_pos]

omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
/-- A band read backwards in the height. -/
theorem IsAnnularBand.comp_neg_height (he : IsAnnularBand (𝓡 2) e) :
    IsAnnularBand (𝓡 2) fun q => e (q.1, -q.2) :=
  he.comp_height contDiff_neg neg_injective fun s => by simp

/-- **The side away from the loops.**  A simple closed curve in an open set `U` off a connected
set `K` on which maps must vary to see loops has a band in `U` and a side band whose nonpositive
part is a component of the complement of the curve missing `K`, with the curve, and whose piece
lies in this component and the band. -/
theorem SimpleClosedCurve.exists_sideBand (o : ManifoldOrientation (𝓡 2) M)
    (hkill : ∀ f : C(M, Circle), (∀ x ∈ K, f x = 1) → ∀ (x : M) (q : Path x x),
      (q.map f.continuous).Homotopic (Path.refl (f x)))
    (hK : IsPreconnected K) (γ : SimpleClosedCurve (𝓡 2) M) {U : Set M} (hU : IsOpen U)
    (hγU : γ.range ⊆ U) (hUK : Disjoint U K) :
    ∃ (c : SideBand M) (z : M), z ∉ γ.range ∧ Set.range c.band ⊆ U ∧
      (∀ t, c.band (t, 0) = γ t) ∧
      c.band '' (univ ×ˢ Iio 0) ⊆ connectedComponentIn γ.rangeᶜ z ∧
      Disjoint (connectedComponentIn γ.rangeᶜ z) K ∧
      {x | c.level x ≤ 0} = connectedComponentIn γ.rangeᶜ z ∪ γ.range ∧
      (c.piece : Set M) ⊆ connectedComponentIn γ.rangeᶜ z ∪ Set.range c.band := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  -- the band, with the side away from `K` below
  obtain ⟨e, he, hcore, heU, hdK, hne⟩ : ∃ e : ℝ × ℝ → M, IsAnnularBand (𝓡 2) e ∧
      (∀ t, e (t, 0) = γ t) ∧ Set.range e ⊆ U ∧
      Disjoint (connectedComponentIn γ.rangeᶜ (e (0, -1))) K ∧
      connectedComponentIn γ.rangeᶜ (e (0, 1)) ≠ connectedComponentIn γ.rangeᶜ (e (0, -1)) := by
    obtain ⟨e, he, hcore, heU⟩ := γ.exists_band_subset o hU hγU
    have hne := he.connectedComponentIn_ne_of_killsLoops hkill hcore (hUK.symm.mono_right heU)
    by_cases hd : Disjoint (connectedComponentIn γ.rangeᶜ (e (0, -1))) K
    · exact ⟨e, he, hcore, heU, hd, hne⟩
    refine ⟨fun q => e (q.1, -q.2), he.comp_neg_height, fun t => by simpa using hcore t, ?_, ?_,
      by simpa using hne.symm⟩
    · exact (range_comp_subset_range _ e).trans heU
    · obtain ⟨x, hx, hxK⟩ := not_disjoint_iff.1 hd
      have hKγ : K ⊆ γ.rangeᶜ := fun y hy hyγ => disjoint_left.1 hUK (hγU hyγ) hy
      simp only [neg_neg]
      refine disjoint_left.2 fun y hy hyK => hne ?_
      rw [connectedComponentIn_eq hy, connectedComponentIn_eq hx]
      exact connectedComponentIn_eq (hK.subset_connectedComponentIn hyK hKγ hxK)
  set z := e (0, -1)
  set Q := connectedComponentIn γ.rangeᶜ z
  have hmem : ∀ {S : Set ℝ}, (0 : ℝ) ∉ S → e '' (univ ×ˢ S) ⊆ γ.rangeᶜ := fun h =>
    he.image_prod_subset_compl hcore h
  have hz : z ∉ γ.range := hmem (S := Iio 0) self_notMem_Iio
    ⟨(0, -1), ⟨trivial, show (-1 : ℝ) < 0 by norm_num⟩, rfl⟩
  have hlow : e '' (univ ×ˢ Iio 0) ⊆ Q :=
    (he.isConnected_image_prod isConnected_Iio).isPreconnected.subset_connectedComponentIn
      ⟨(0, -1), ⟨trivial, show (-1 : ℝ) < 0 by norm_num⟩, rfl⟩ (hmem self_notMem_Iio)
  have hup : Disjoint Q (e '' (univ ×ˢ Ioi 0)) := by
    refine disjoint_left.2 fun x hx hx' => hne ?_
    show _ = Q
    rw [show Q = connectedComponentIn γ.rangeᶜ x from connectedComponentIn_eq hx]
    exact connectedComponentIn_eq ((he.isConnected_image_prod isConnected_Ioi).isPreconnected
      |>.subset_connectedComponentIn ⟨(0, 1), ⟨trivial, show (0 : ℝ) < 1 by norm_num⟩, rfl⟩
      (hmem self_notMem_Ioi) hx')
  have hQ : ∀ t s, e (t, s) ∈ Q → s < 0 := fun t s h => by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact hs
    · exact absurd (connectedComponentIn_subset _ _ h) (not_not.2 ⟨t, (hcore t).symm⟩)
    · exact absurd ⟨(t, s), ⟨trivial, hs⟩, rfl⟩ (disjoint_left.1 hup h)
  have hQc : IsClosed (Q ∪ γ.range) := γ.isClosed_connectedComponentIn_union z
  have hQo : IsOpen Q := γ.isCompact_range.isClosed.isOpen_compl.connectedComponentIn
  have hγe : γ.range ⊆ Set.range e := by
    rw [IsAnnularBand.range_core hcore]
    exact image_subset_range _ _
  have heo : IsOpen (Set.range e) := he.isLocalDiffeomorph.isOpen_range
  let g : ℝ × ℝ → ℝ := fun q => max (-1) (min 1 q.2)
  let l : M → ℝ := extend e g fun x => if x ∈ Q then -1 else 1
  have hle : ∀ q, l (e q) = g q := fun q =>
    (he.factorsThrough (g := g) fun _ _ _ => rfl).extend_apply _ q
  have hout : ∀ x ∉ Set.range e, l x = if x ∈ Q then -1 else 1 := fun x hx => extend_apply' _ _ _ hx
  set C := e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hC : IsClosed C :=
    ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
  have hfar : ∀ q : ℝ × ℝ, e q ∉ C → 1 < |q.2| := fun q hq => by
    refine lt_of_not_ge fun hs => hq ⟨(Int.fract q.1, q.2),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hs⟩, ?_⟩
    rw [← he.apply_add_int (Int.fract q.1) q.2 ⌊q.1⌋, Int.fract_add_floor]
  have hneg : ∀ x ∈ Q, x ∉ C → l x = -1 := fun x hx hxC => by
    by_cases hxe : x ∈ Set.range e
    · obtain ⟨⟨t, s⟩, rfl⟩ := hxe
      have hs := hQ t s hx
      have h1 := hfar _ hxC
      rw [abs_of_neg hs] at h1
      rw [hle]
      simp only [g]
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · rw [hout x hxe, if_pos hx]
  have hpos : ∀ x, x ∉ Q ∪ γ.range → x ∉ C → l x = 1 := fun x hx hxC => by
    rw [mem_union, not_or] at hx
    by_cases hxe : x ∈ Set.range e
    · obtain ⟨⟨t, s⟩, rfl⟩ := hxe
      have hs : 0 < s := by
        rcases lt_trichotomy s 0 with hs | rfl | hs
        · exact absurd (hlow ⟨(t, s), ⟨trivial, hs⟩, rfl⟩) hx.1
        · exact absurd ⟨t, (hcore t).symm⟩ hx.2
        · exact hs
      have h1 := hfar _ hxC
      rw [abs_of_pos hs] at h1
      rw [hle]
      simp only [g]
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    · rw [hout x hxe, if_neg hx.1]
  have hcont : Continuous l := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hxe : x ∈ Set.range e
    · obtain ⟨q, rfl⟩ := hxe
      have hgc : ContinuousAt g q := by
        simp only [g]
        fun_prop
      rw [ContinuousAt, ← (he.isLocalDiffeomorph.isLocalHomeomorph.map_nhds_eq q), tendsto_map'_iff,
        hle]
      exact Tendsto.congr (fun a => (hle a).symm) hgc
    have hxC : x ∉ C := fun h => hxe (image_subset_range _ _ h)
    by_cases hxQ : x ∈ Q
    · exact continuousAt_const.congr (mem_of_superset ((hQo.sdiff hC).mem_nhds ⟨hxQ, hxC⟩)
        fun y hy => (hneg y hy.1 hy.2).symm)
    · have hx' : x ∉ Q ∪ γ.range := not_or.2 ⟨hxQ, fun h => hxe (hγe h)⟩
      exact continuousAt_const.congr (mem_of_superset ((hQc.isOpen_compl.sdiff hC).mem_nhds
        ⟨hx', hxC⟩) fun y hy => (hpos y hy.1 hy.2).symm)
  let c : SideBand M :=
    { band := e
      level := ⟨l, hcont⟩
      isAnnularBand_band := he
      level_band := fun t s hs => by
        show l (e (t, s)) = s
        rw [hle]
        simp only [g]
        rw [min_eq_right (abs_le.1 hs).2, max_eq_right (abs_le.1 hs).1]
      exists_eq := fun x hx => by
        by_cases hxe : x ∈ Set.range e
        · obtain ⟨⟨t, s⟩, rfl⟩ := hxe
          change |l (e (t, s))| < 1 at hx
          rw [hle] at hx
          refine ⟨t, ?_⟩
          show e (t, l (e (t, s))) = _
          rw [hle]
          simp only [g] at hx ⊢
          rcases le_or_gt 1 s with h1 | h1
          · rw [min_eq_left h1, max_eq_right (by norm_num)] at hx
            norm_num at hx
          rcases le_or_gt s (-1) with h2 | h2
          · rw [min_eq_right h1.le, max_eq_left h2] at hx
            norm_num at hx
          rw [min_eq_right h1.le, max_eq_right h2.le]
        · change |l x| < 1 at hx
          rw [hout x hxe] at hx
          split_ifs at hx <;> norm_num at hx }
  refine ⟨c, z, hz, heU, hcore, hlow, hdK, ?_, ?_⟩
  · ext x
    show l x ≤ 0 ↔ _
    by_cases hxe : x ∈ Set.range e
    · obtain ⟨⟨t, s⟩, rfl⟩ := hxe
      rw [hle]
      simp only [g, max_le_iff, min_le_iff, mem_union]
      constructor
      · rintro ⟨-, h | h⟩
        · norm_num at h
        rcases lt_or_eq_of_le h with h | rfl
        · exact .inl (hlow ⟨(t, s), ⟨trivial, h⟩, rfl⟩)
        · exact .inr ⟨t, (hcore t).symm⟩
      · rintro (h | ⟨u, hu⟩)
        · exact ⟨by norm_num, .inr (hQ t s h).le⟩
        · refine ⟨by norm_num, .inr ?_⟩
          rw [← hcore u] at hu
          exact le_of_eq (he.injective_mod _ _ hu).1.symm
    · rw [hout x hxe]
      have hxγ : x ∉ γ.range := fun h => hxe (hγe h)
      show _ ↔ x ∈ Q ∪ γ.range
      by_cases hxQ : x ∈ Q <;> simp [hxQ, hxγ]
  · intro x hx
    by_cases hxe : x ∈ Set.range e
    · exact .inr hxe
    change l x < 1 at hx
    rw [hout x hxe] at hx
    by_cases hxQ : x ∈ Q
    · exact .inl hxQ
    · rw [if_neg hxQ] at hx
      exact absurd hx (lt_irrefl 1)

end Canon

end
