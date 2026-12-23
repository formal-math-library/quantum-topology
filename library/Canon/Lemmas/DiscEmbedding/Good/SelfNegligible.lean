import Canon.Lemmas.DiscEmbedding.Good.DualSystem
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Moves
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleDiscs

/-!
# Discs negligible inside an open set, with dual tori

Plumbed discs with dual tori in an open set `W` become negligible there by finger moves inside a
compact subset of `W`, whichever discs meet `W`, and the moves may avoid other plumbed discs: their
small meridians generate what is lost by removing them, and bound off the moved part.  Let plumbed
discs move inside a compact subset of `W` and become negligible there.
Low levels of tori which met the discs in their punctures alone miss the moved part, and their
curves, null-homotopic in `W`, are then null-homotopic off the new discs: the tori form a dual
system in the complement of the new discs.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_negligibleMove`: the finger moves.
* `DiscEmbedding.PlumbedDiscs.exists_negligibleMove_of_disjoint`: moves avoiding other discs.
-/

open Set Metric Filter Topology
open FundamentalGroup (RepresentsLoop circleLoop circleClass fundamentalGroupMulEquivOfPath
  fromPath)
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι κ : Type*}
  {D D' : PlumbedDiscs J M ι} {W K : Set M}

/-- A loop of a torus at a low level of `W`, off a negligible set, is null-homotopic off it when
the loop at level `0` is null-homotopic in `W`. -/
theorem IsNullIn.diff_of_isNegligible {C : Set M} (hneg : IsNegligible W C) {R : ℂ × ℂ → M}
    (hR : IsTube J gaussLattice R) (hRW : ∀ z w, w.re ≤ 0 → R (z, w) ∈ W) {c d w : ℂ}
    (hd : d ∈ gaussLattice) (hw : w.re ≤ 0) (h : IsNullIn W R c d 0)
    (hC : ∀ s : ℝ, R (c + s * d, w) ∉ C) : IsNullIn (W \ C) R c d w := by
  obtain ⟨γ, hγ, hnull⟩ := h
  obtain ⟨γ', hγ', hhom⟩ := exists_loop_of_homotopy (R' := R) (c' := c) (d' := d) (w' := w)
    hγ
    (fun q => R (c + q.2 * d, (q.1 : ℂ) * w))
    ((hR.contMDiff.continuous.comp (by fun_prop)).continuousOn)
    (fun t ht s => hRW _ _ (by
      rw [Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1 hw))
    (fun t _ s => by
      rw [show c + ((s + 1 : ℝ) : ℂ) * d = c + (s : ℂ) * d + d by push_cast; ring]
      exact hR.apply_add hd _ _)
    (fun s => by simp) (fun s => by simp)
  have hmem : ∀ z : Circle, (γ' z : M) ∉ C := fun z => by
    have hz : Circle.exp (2 * Real.pi * (Complex.arg (z : ℂ) / (2 * Real.pi))) = z := by
      rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
    rw [← hz, hγ']
    exact hC _
  let δ : C(Circle, ↥(W \ C)) := ⟨fun z => ⟨γ' z, (γ' z).2, hmem z⟩, by fun_prop⟩
  refine ⟨δ, hγ', hneg δ ?_⟩
  obtain ⟨y, hy⟩ := hnull
  exact ⟨y, hhom.symm.trans hy⟩

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M]
  [LocallyPathConnectedSpace M] [Finite ι]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation J M}

omit [FiniteDimensional ℝ EM] [IsManifold J 1 M] [LocallyPathConnectedSpace M] in
/-- A meridian class in an open set comes from one in a smaller open set holding its point, when
the groups of the complements map onto each other. -/
theorem PlumbedDiscs.IsMeridianClass.exists_lift {V : Set M} {i : ι} {x : ℂ}
    {y : ↥(V \ D.support)} (hV : IsOpen V) (hVW : V ⊆ W)
    (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∉ W) (hx : D.IsSimple i x)
    (hxV : D.toFun i (x, 0) ∈ V) (hS : IsPathConnected (V \ D.support))
    (hsurj : Function.Surjective
      (FundamentalGroup.map
        (ContinuousMap.inclusion (sdiff_subset_sdiff_left (t := D.support) hVW)) y))
    {a : FundamentalGroup ↥(W \ D.support)
      (ContinuousMap.inclusion (sdiff_subset_sdiff_left (t := D.support) hVW) y)}
    (ha : D.IsMeridianClass W i x a) :
    ∃ g, FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset_sdiff_left hVW)) y g = a ∧
      D.IsMeridianClass V i x g := by
  have := isPathConnected_iff_pathConnectedSpace.1 hS
  obtain ⟨ε', hε', hmer⟩ := D.exists_isMeridian_of_isOpen hV
    (fun j z hz h => hrim j z hz (hVW h)) hx.1 hxV
    fun z hz => ⟨(hx.2 z hz).1.symm, (hx.2 z hz).2.symm⟩
  obtain ⟨-, ε, hε, hγ⟩ := ha
  obtain ⟨γ, hγe, hrep⟩ := hγ (min ε ε') (lt_min hε hε') (min_le_left _ _)
  have hm := hmer _ (lt_min hε hε') (min_le_right _ _)
  let δ : C(Circle, ↥(V \ D.support)) :=
    ⟨fun z => ⟨γ z, hγe z ▸ not_not.1 (hm.notMem _ (by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_pos (lt_min hε hε')])), (γ z).2.2⟩, by fun_prop⟩
  let q := PathConnectedSpace.somePath (δ 1) y
  set g₀ := fundamentalGroupMulEquivOfPath q (circleClass δ)
  have hg₀ : D.IsMeridianClass V i x g₀ := hm.isMeridianClass (μ := circleLoop δ) (fun t => by
    show (γ (Circle.exp (2 * Real.pi * t)) : M) = _
    rw [hγe, Circle.coe_exp]
    push_cast
    ring_nf) q (IsConj.refl _)
  have hg₀' : RepresentsLoop g₀ δ :=
    (FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2
      (FundamentalGroup.representsLoop_circleClass δ)
  obtain ⟨c, hc⟩ := isConj_iff.1 ((hg₀'.map _).isConj hrep)
  obtain ⟨c, rfl⟩ := hsurj c
  refine ⟨c * g₀ * c⁻¹, by rw [map_mul, map_mul, map_inv]; exact hc, hg₀.1, ?_⟩
  obtain ⟨-, r, hr, hr'⟩ := hg₀
  exact ⟨r, hr, fun r₁ h1 h2 => by
    obtain ⟨η, hη, h⟩ := hr' r₁ h1 h2
    exact ⟨η, hη, h.conj c⟩⟩

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M]
  [LocallyPathConnectedSpace M] [Finite ι] in
/-- A meridian class in an open set is one in every larger set. -/
theorem PlumbedDiscs.IsMeridianClass.map_inclusion {V : Set M} {i : ι} {x : ℂ}
    {y : ↥(V \ D.support)} {g : FundamentalGroup ↥(V \ D.support) y}
    (hg : D.IsMeridianClass V i x g) (hVW : V ⊆ W) :
    D.IsMeridianClass W i x
      (FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset_sdiff_left hVW)) y g) := by
  obtain ⟨hxV, r, hr, hr'⟩ := hg
  exact ⟨hVW hxV, r, hr, fun r₁ h1 h2 => by
    obtain ⟨η, hη, h⟩ := hr' r₁ h1 h2
    exact ⟨_, hη, h.map _⟩⟩

/-- **Finger moves in part of an open set make discs negligible in all of it.**  The rims miss
`W`, the traces are connected, and each disc meeting `W` has a torus in `W` with null-homotopic
curves crossing the discs only in that disc.  The open part `V` holds the traces and, off the
discs, its group maps onto that of `W`; after any move inside `V` which keeps loops, the kernel
still dies in `W`. -/
theorem PlumbedDiscs.exists_negligibleMove_subset (hdim : Module.finrank ℝ EM = 4)
    (hD : D.PreservesOrientation ν o) (hW : IsOpen W) {V : Set M} (hV : IsOpen V) (hVW : V ⊆ W)
    (hVJ : V ⊆ J.interior M) (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∉ W)
    (hc : IsPathConnected W)
    (htrace : ∀ i, IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ W})
    (htraceV : ∀ i x, ‖x‖ < 1 → D.toFun i (x, 0) ∈ W → D.toFun i (x, 0) ∈ V)
    (hS : IsPathConnected (V \ D.support))
    (hsurj : ∀ y, Function.Surjective
      (FundamentalGroup.map
        (ContinuousMap.inclusion (sdiff_subset_sdiff_left (t := D.support) hVW)) y))
    (hker : ∀ {D' : PlumbedDiscs J M ι} {K : Set M}, D.IsMovedIn D' K → IsCompact K → K ⊆ V →
      ∀ {y : ↥(V \ D.support)} {y' : ↥(V \ D'.support)}
        (φ : FundamentalGroup ↥(V \ D.support) y →* FundamentalGroup ↥(V \ D'.support) y'),
        PlumbedDiscs.KeepsLoops K φ →
          (FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset_sdiff_left hVW)) y).ker ≤
            ((FundamentalGroup.map
              (ContinuousMap.inclusion (sdiff_subset_sdiff_left hVW)) y').comp φ).ker)
    (R : D.Meeting W → ℂ × ℂ → M) (hR : ∀ i, IsTube J gaussLattice (R i))
    (hRW : ∀ i z w, w.re ≤ 0 → R i (z, w) ∈ W)
    (hmem : ∀ i z w, w.re ≤ 0 → R i (z, w) ∈ D.support → z ∈ gaussLattice)
    (hdisc : ∀ i w, w.re ≤ 0 → R i (0, w) ∈ D.disc i.1)
    (hfst : ∀ i, IsNullIn W (R i) (Complex.I / 2) 1 0)
    (hsnd : ∀ i, IsNullIn W (R i) (1 / 2) Complex.I 0) :
    ∃ (D' : PlumbedDiscs J M ι) (K : Set M), IsCompact K ∧ K ⊆ V ∧ D.IsMovedIn D' K ∧
      D'.PreservesOrientation ν o ∧ (∀ i, D'.selfCount i = D.selfCount i) ∧
      IsPathConnected (V \ D'.support) ∧ IsNegligible W D'.support := by
  classical
  obtain ⟨y₀, hy₀, -⟩ := id hS
  set y : ↥(V \ D.support) := ⟨y₀, hy₀⟩
  set f := FundamentalGroup.map
    (ContinuousMap.inclusion (sdiff_subset_sdiff_left (t := D.support) hVW)) y
  obtain ⟨x, F, hx, hF, hneg⟩ := D.exists_meridianClasses hW hrim hc htrace R hR hRW hmem hdisc
    hfst hsnd (ContinuousMap.inclusion (sdiff_subset_sdiff_left hVW) y)
  have hxV : ∀ i, D.toFun i.1 (x i, 0) ∈ V := fun i => htraceV _ _ (hx i).1.1 (hx i).2
  have hlift : ∀ i a, D.IsMeridianClass W i.1 (x i) a →
      ∃ g, f g = a ∧ D.IsMeridianClass V i.1 (x i) g := fun i a ha =>
    ha.exists_lift hV hVW hrim (hx i).1 (hxV i) hS (hsurj y)
  choose g hg hgm using fun a : F => hlift _ _ (hF a a.2).choose_spec
  have hsimple : ∀ i, ∃ z, D.IsSimple i z := fun i => by
    obtain ⟨z, hz, hzs⟩ := (infinite_of_mem_nhds (0 : ℂ)
      (ball_mem_nhds _ one_pos)).exists_notMem_finset
        (D.pairs.image (fun pq => pq.1.2) ∪ D.pairs.image fun pq => pq.2.2)
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hzs
    exact ⟨z, mem_ball_zero_iff.1 hz, fun pq hpq =>
      ⟨fun h => hzs.1 pq hpq (congrArg Prod.snd h),
        fun h => hzs.2 pq hpq (congrArg Prod.snd h)⟩⟩
  choose z hz using hsimple
  set x' : ι → ℂ := fun i =>
    if h : ∃ u, ‖u‖ < 1 ∧ D.toFun i (u, 0) ∈ W then x ⟨i, h⟩ else z i
  have hx' : ∀ i : D.Meeting W, x' i.1 = x i := fun i => dif_pos i.2
  obtain ⟨D', K, hK, hKV, hxK, hmove, hD', hcount, -, hS', y', φ, -, hkeep, hcomm⟩ :=
    D.exists_fingerMoves hdim hD hV hVJ hS x' (fun i => by
      simp only [x']
      split_ifs with h
      exacts [(hx ⟨i, h⟩).1, hz i]) finite_empty (finite_range g)
      (fun a ha => by
        obtain ⟨b, rfl⟩ := ha
        exact ⟨_, by rw [hx']; exact hgm b⟩)
  have hKV' : K ⊆ V := hKV.trans sdiff_subset
  set f' := FundamentalGroup.map
    (ContinuousMap.inclusion (sdiff_subset_sdiff_left (t := D'.support) hVW)) y'
  set ψ := f.liftOfSurjective (hsurj y) ⟨f'.comp φ, hker hmove hK hKV' φ hkeep⟩
  have hψ : ∀ g, ψ (f g) = f' (φ g) := fun g =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨D', K, hK, hKV', hmove, hD', hcount, hS', hneg hmove hK.isClosed
    (inter_subset_left.trans (hKV'.trans hVW)) (fun i => hx' i ▸ hxK i.1) ψ (fun i a ha => ?_)
    fun a ha b hb => ?_⟩
  · obtain ⟨a', rfl, ha'⟩ := hlift i a ha
    rw [hψ]
    exact (ha'.map hmove hK.isClosed (hx i).1.1.le (hx' i ▸ hxK i.1) hkeep).map_inclusion hVW
  · have h := (hcomm _ ⟨⟨a, ha⟩, rfl⟩ _ ⟨⟨b, hb⟩, rfl⟩).map f'
    rwa [← hψ, ← hψ, hg, hg] at h

omit [FiniteDimensional ℝ EM] [IsManifold J 1 M] in
/-- Removing plumbed discs from an open set keeps it path connected and its group surjects; the
kernel is generated by loops off a closed set `K`, missing the discs, which bound off `K`. -/
theorem PlumbedDiscs.surjective_and_ker_le_normalClosure {κ' ι' : Type*} [Finite ι']
    {O : κ' → PlumbedDiscs J M ι'} (hW : IsOpen W) (hc : IsPathConnected W)
    (hrim : ∀ k i x, ‖x‖ = 1 → (O k).toFun i (x, 0) ∉ W) (hK : IsClosed K)
    (hKO : ∀ k, Disjoint (W ∩ K) (O k).support) (t : Finset κ') :
    ∀ (S : Set M), S = W \ ⋃ k ∈ t, (O k).support → IsPathConnected S ∧
      ∀ (hsub : S ⊆ W) (y : ↥S),
        Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hsub) y) ∧
          (FundamentalGroup.map (ContinuousMap.inclusion hsub) y).ker ≤
            Subgroup.normalClosure {g | ∃ δ : C(Circle, ↥S), RepresentsLoop g δ ∧
              ∃ δ' : C(Circle, ↥(W \ K)), δ'.Nullhomotopic ∧ ∀ u, (δ' u : M) = δ u} := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro S hS
    obtain rfl : S = W := by simpa using hS
    refine ⟨hc, fun hsub y => ?_⟩
    have hid : ∀ g, FundamentalGroup.map (ContinuousMap.inclusion hsub) y g = g := fun g =>
      FundamentalGroup.map_id_apply y g
    refine ⟨fun g => ⟨g, hid g⟩, fun g hg => ?_⟩
    rw [show g = 1 from (hid g).symm.trans hg]
    exact one_mem _
  | @insert k t hk ih =>
    intro S hS
    set S₁ := W \ ⋃ l ∈ t, (O l).support
    obtain rfl : S = S₁ \ (O k).support := by
      rw [hS, Finset.set_biUnion_insert, Set.sdiff_sdiff, union_comm]
    obtain ⟨hc₁, ih⟩ := ih S₁ rfl
    have hS₁ : IsOpen S₁ :=
      hW.sdiff (isClosed_biUnion_finset fun l _ => (O l).isClosed_support)
    have hrim₁ : ∀ i z, ‖z‖ = 1 → (O k).toFun i (z, 0) ∉ S₁ := fun i z hz h' =>
      hrim k i z hz h'.1
    have hc₂ := (O k).isPathConnected_diff_support_of_isOpen hS₁ hrim₁ hc₁
    have := isPathConnected_iff_pathConnectedSpace.1 hc₂
    refine ⟨hc₂, fun hsub y => ?_⟩
    set f := FundamentalGroup.map
      (ContinuousMap.inclusion (sdiff_subset : S₁ \ (O k).support ⊆ S₁)) y
    obtain ⟨hs', hker'⟩ := ih sdiff_subset
      (ContinuousMap.inclusion (sdiff_subset : S₁ \ (O k).support ⊆ S₁) y)
    obtain ⟨hs, hker⟩ := (O k).surjective_map_diff_support_and_ker_le hS₁ hrim₁ hc₁ hK
      (disjoint_left.2 fun p hp hq => disjoint_left.1 (hKO k) ⟨hp.1.1, hq⟩ hp.2) y
    have hfac : ∀ g, FundamentalGroup.map (ContinuousMap.inclusion hsub) y g =
        FundamentalGroup.map (ContinuousMap.inclusion sdiff_subset) _ (f g) := fun g =>
      FundamentalGroup.map_comp_apply (ContinuousMap.inclusion (sdiff_subset : S₁ ⊆ W))
        (ContinuousMap.inclusion (sdiff_subset : S₁ \ (O k).support ⊆ S₁)) y g
    refine ⟨fun a => ?_, fun g hg => ?_⟩
    · obtain ⟨b, rfl⟩ := hs' a
      obtain ⟨c, rfl⟩ := hs b
      exact ⟨c, hfac c⟩
    set N : Subgroup (FundamentalGroup ↥(S₁ \ (O k).support) y) :=
      Subgroup.normalClosure {g | ∃ δ : C(Circle, ↥(S₁ \ (O k).support)), RepresentsLoop g δ ∧
        ∃ δ' : C(Circle, ↥(W \ K)), δ'.Nullhomotopic ∧ ∀ u, (δ' u : M) = δ u}
    -- the kernel of one removal
    have hkerN : f.ker ≤ N := by
      refine hker.trans (Subgroup.normalClosure_le_normal ?_)
      rintro g ⟨i, z, ρ, δ, hz, hρ, hρr, hball, hδ, hg⟩
      have hn : ∀ u : Circle, ‖(ρ : ℂ) * u‖ = ρ := fun u => by
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
          abs_of_pos hρ]
      have hfib : ContinuousOn (fun v => (O k).toFun i (z, v)) (closedBall 0 ρ) :=
        ((O k).contMDiffOn i).continuousOn.comp (f := fun v : ℂ => (z, v)) (by fun_prop)
          fun v hv => ⟨mem_ball_zero_iff.2 (hz.trans one_lt_two),
            mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).trans_lt hρr)⟩
      have hle : ∀ q : unitInterval × Circle,
          ‖((1 - (q.1 : ℝ) : ℝ) : ℂ) * ((ρ : ℂ) * q.2)‖ ≤ ρ := fun q => by
        rw [norm_mul, hn, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [q.1.2.2])]
        exact mul_le_of_le_one_left hρ.le (by linarith [q.1.2.1])
      have hWK : ∀ v : ℂ, ‖v‖ ≤ ρ → (O k).toFun i (z, v) ∈ W \ K := fun v hv =>
        ⟨(hball v hv).1.1, (hball v hv).2⟩
      let H : C(unitInterval × Circle, ↥(W \ K)) :=
        ⟨fun q => ⟨(O k).toFun i (z, ((1 - (q.1 : ℝ) : ℝ) : ℂ) * ((ρ : ℂ) * q.2)),
          hWK _ (hle q)⟩,
          (hfib.comp_continuous (by fun_prop)
            fun q => mem_closedBall_zero_iff.2 (hle q)).subtype_mk _⟩
      exact Subgroup.subset_normalClosure ⟨δ, hg,
        H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)),
        ⟨⟨_, hWK 0 (by simpa using hρ.le)⟩, ⟨{
          toContinuousMap := H
          map_zero_left := fun u => rfl
          map_one_left := fun u => Subtype.ext (by simp [H]) }⟩⟩,
        fun u => by simp [H]; exact (hδ u).symm⟩
    -- generators of the larger complement move off `O k` in its part off `K`
    have := Subgroup.Normal.map (inferInstance : N.Normal) f hs
    have hfg : f g ∈ N.map f := by
      refine Subgroup.normalClosure_le_normal ?_ (hker' ((hfac g).symm.trans hg))
      rintro a ⟨δa, ha, δ', hnull, hδ'⟩
      set C := pathComponentIn (S₁ \ K) (δa 1 : M)
      have hmem : ∀ u, (δa u : M) ∈ S₁ \ K := fun u => ⟨(δa u).2, hδ' u ▸ (δ' u).2.2⟩
      have hCsub : C ⊆ S₁ \ K := pathComponentIn_subset
      have hCo : IsOpen C := (hS₁.sdiff hK).pathComponentIn _
      have hCc : IsPathConnected C := isPathConnected_pathComponentIn (hmem 1)
      have hinC : ∀ u, (δa u : M) ∈ C := fun u =>
        (isPathConnected_range (f := fun u => (δa u : M)) (by fun_prop)).subset_pathComponentIn
          ⟨1, rfl⟩ (range_subset_iff.2 hmem) ⟨u, rfl⟩
      have hrimC : ∀ i z, ‖z‖ = 1 → (O k).toFun i (z, 0) ∉ C := fun i z hz h' =>
        hrim₁ i z hz (hCsub h').1
      obtain ⟨p₀, hp₀, -⟩ := (O k).isPathConnected_diff_support_of_isOpen hCo hrimC hCc
      have := isPathConnected_iff_pathConnectedSpace.1 hCc
      obtain ⟨b₁, hb₁⟩ := FundamentalGroup.exists_representsLoop
        (ContinuousMap.inclusion (sdiff_subset : C \ (O k).support ⊆ C) ⟨p₀, hp₀⟩)
        ⟨fun u => ⟨δa u, hinC u⟩, by fun_prop⟩
      obtain ⟨b, rfl⟩ := ((O k).surjective_map_diff_support_and_ker_le hCo hrimC hCc
        isClosed_empty (disjoint_empty _) ⟨p₀, hp₀⟩).1 b₁
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath b)
      obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap p
      have hb := FundamentalGroup.representsLoop_fromPath p ℓ hℓ
      have hCW : C ⊆ W \ K := fun q hq => ⟨(hCsub hq).1.1, (hCsub hq).2⟩
      have hsub₂ : C \ (O k).support ⊆ W \ K := sdiff_subset.trans hCW
      let δ₂ : C(Circle, ↥(S₁ \ (O k).support)) :=
        (ContinuousMap.inclusion (fun q hq => ⟨(hCsub hq.1).1, hq.2⟩ :
          C \ (O k).support ⊆ S₁ \ (O k).support)).comp ℓ
      -- it bounds off `K` as `δa` does
      have hnull₂ : ((ContinuousMap.inclusion hsub₂).comp ℓ).Nullhomotopic := by
        refine ((hb.map (ContinuousMap.inclusion (sdiff_subset : C \ (O k).support ⊆ C))).map
          (ContinuousMap.inclusion hCW)).eq_one_iff_nullhomotopic.1 ?_
        refine ((hb₁.map (ContinuousMap.inclusion hCW)).eq_one_iff_nullhomotopic).2 ?_
        convert hnull using 1
        exact ContinuousMap.ext fun u => Subtype.ext (hδ' u).symm
      set g₀ := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (δ₂ 1) y)
        (circleClass δ₂)
      have hg₀ : RepresentsLoop g₀ δ₂ := (FundamentalGroup.representsLoop_mulEquivOfPath_iff _).2
        (FundamentalGroup.representsLoop_circleClass δ₂)
      set incl := ContinuousMap.inclusion (fun q hq => (hCsub hq).1 : C ⊆ S₁)
      have := isPathConnected_iff_pathConnectedSpace.1 hc₁
      have hj : Joined (incl (ContinuousMap.inclusion (sdiff_subset :
          C \ (O k).support ⊆ C) ⟨p₀, hp₀⟩))
          (ContinuousMap.inclusion (sdiff_subset : S₁ \ (O k).support ⊆ S₁) y) :=
        PathConnectedSpace.joined _ _
      obtain ⟨q⟩ := hj
      set e := fundamentalGroupMulEquivOfPath q
      have h₁ : RepresentsLoop (e (FundamentalGroup.map incl _ (FundamentalGroup.map
          (ContinuousMap.inclusion (sdiff_subset : C \ (O k).support ⊆ C)) _
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))))
          ((ContinuousMap.inclusion sdiff_subset).comp δ₂) :=
        (FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 ((hb.map _).map incl)
      have h₂ := (FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 (hb₁.map incl)
      obtain ⟨c, hc'⟩ := isConj_iff.1
        ((((hg₀.map (ContinuousMap.inclusion sdiff_subset)).isConj h₁).trans (h₂.isConj ha)))
      obtain ⟨c, rfl⟩ := hs c
      exact ⟨c * g₀ * c⁻¹, Subgroup.subset_normalClosure
        ⟨δ₂, hg₀.conj c, _, hnull₂, fun u => rfl⟩, by rw [map_mul, map_mul, map_inv]; exact hc'⟩
    obtain ⟨n, hn, he⟩ := hfg
    have : g * n⁻¹ ∈ f.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
    have h := mul_mem (hkerN this) hn
    rwa [inv_mul_cancel_right] at h

/-- **Discs become negligible by finger moves which avoid other discs.**  Plumbed discs `O k`,
each disjoint in `W` from the discs, are left alone: the moved part lies in `W` off them. -/
theorem PlumbedDiscs.exists_negligibleMove_of_disjoint {κ' ι' : Type*} [Finite κ']
    [Finite ι'] {O : κ' → PlumbedDiscs J M ι'} (hdim : Module.finrank ℝ EM = 4)
    (hD : D.PreservesOrientation ν o) (hW : IsOpen W) (hWJ : W ⊆ J.interior M)
    (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∉ W) (hc : IsPathConnected W)
    (htrace : ∀ i, IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ W})
    (hOrim : ∀ k i x, ‖x‖ = 1 → (O k).toFun i (x, 0) ∉ W)
    (hdisj : ∀ k, Disjoint (W ∩ D.support) (O k).support)
    (R : D.Meeting W → ℂ × ℂ → M) (hR : ∀ i, IsTube J gaussLattice (R i))
    (hRW : ∀ i z w, w.re ≤ 0 → R i (z, w) ∈ W)
    (hmem : ∀ i z w, w.re ≤ 0 → R i (z, w) ∈ D.support → z ∈ gaussLattice)
    (hdisc : ∀ i w, w.re ≤ 0 → R i (0, w) ∈ D.disc i.1)
    (hfst : ∀ i, IsNullIn W (R i) (Complex.I / 2) 1 0)
    (hsnd : ∀ i, IsNullIn W (R i) (1 / 2) Complex.I 0) :
    ∃ (D' : PlumbedDiscs J M ι) (K : Set M), IsCompact K ∧ K ⊆ W \ ⋃ k, (O k).support ∧
      D.IsMovedIn D' K ∧ D'.PreservesOrientation ν o ∧
      (∀ i, D'.selfCount i = D.selfCount i) ∧
      IsPathConnected ((W \ ⋃ k, (O k).support) \ D'.support) ∧ IsNegligible W D'.support := by
  have := Fintype.ofFinite κ'
  have hWo : IsOpen (W \ D.support) := hW.sdiff D.isClosed_support
  have hcD := D.isPathConnected_diff_support_of_isOpen hW hrim hc
  have hall := fun {K : Set M} (hK : IsClosed K)
      (hKO : ∀ k, Disjoint ((W \ D.support) ∩ K) (O k).support) =>
    PlumbedDiscs.surjective_and_ker_le_normalClosure hWo hcD
      (fun k i z hz h' => hOrim k i z hz h'.1) hK hKO
      Finset.univ ((W \ ⋃ k, (O k).support) \ D.support) (by simp [sdiff_right_comm])
  refine D.exists_negligibleMove_subset hdim hD hW
    (hW.sdiff (isClosed_iUnion_of_finite fun k => (O k).isClosed_support)) sdiff_subset
    (sdiff_subset.trans hWJ) hrim hc htrace (fun i z hz h => ⟨h, fun hs => ?_⟩)
    (hall isClosed_empty fun k => by simp).1
    (fun y => ((hall isClosed_empty fun k => by simp).2 _ y).1)
    (fun {D' K} h hK hKV {y y'} φ hφ => ?_) R hR hRW hmem hdisc hfst hsnd
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hs
    exact disjoint_left.1 (hdisj k)
      ⟨h, mem_iUnion.2 ⟨i, z, mem_closedBall_zero_iff.2 hz.le, rfl⟩⟩ hk
  refine (((hall hK.isClosed fun k => ?_).2 _ y).2).trans (Subgroup.normalClosure_le_normal ?_)
  · exact disjoint_left.2 fun p hp hk => (hKV hp.2).2 (mem_iUnion.2 ⟨k, hk⟩)
  rintro g ⟨δ, hg, δ', hnull, hδ'⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  have hoff : ∀ u, (δ u : M) ∉ K ∧ (δ u : M) ∉ D'.support := fun u => by
    have hK' : (δ u : M) ∉ K := hδ' u ▸ (δ' u).2.2
    exact ⟨hK', fun hs => (δ u).2.2 ((Set.ext_iff.1 h.support_diff _).1 ⟨hs, hK'⟩).1⟩
  let δ₁ : C(Circle, ↥((W \ ⋃ k, (O k).support) \ D'.support)) :=
    ⟨fun u => ⟨δ u, (δ u).2.1, (hoff u).2⟩, by fun_prop⟩
  refine ((hφ g δ δ₁ (fun u => rfl) (fun u => (hoff u).1) hg).map _).eq_one_iff_nullhomotopic.2 ?_
  have hsub : (W \ D.support) \ K ⊆ W \ D'.support := fun p hp =>
    ⟨hp.1.1, fun hs => hp.1.2 ((Set.ext_iff.1 h.support_diff _).1 ⟨hs, hp.2⟩).1⟩
  have h₂ := hnull.comp_right (ContinuousMap.inclusion hsub)
  convert h₂ using 1
  exact ContinuousMap.ext fun u => Subtype.ext (hδ' u).symm

/-- **Discs with dual tori in an open set become negligible there by finger moves.**  The rims
miss `W`, the traces are connected, and each disc meeting `W` has a torus in `W` with
null-homotopic curves crossing the discs only in that disc.  The moved part lies in `W`, so discs
missing `W` do not move. -/
theorem PlumbedDiscs.exists_negligibleMove (hdim : Module.finrank ℝ EM = 4)
    (hD : D.PreservesOrientation ν o) (hW : IsOpen W) (hWJ : W ⊆ J.interior M)
    (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∉ W) (hc : IsPathConnected W)
    (htrace : ∀ i, IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ W})
    (R : D.Meeting W → ℂ × ℂ → M) (hR : ∀ i, IsTube J gaussLattice (R i))
    (hRW : ∀ i z w, w.re ≤ 0 → R i (z, w) ∈ W)
    (hmem : ∀ i z w, w.re ≤ 0 → R i (z, w) ∈ D.support → z ∈ gaussLattice)
    (hdisc : ∀ i w, w.re ≤ 0 → R i (0, w) ∈ D.disc i.1)
    (hfst : ∀ i, IsNullIn W (R i) (Complex.I / 2) 1 0)
    (hsnd : ∀ i, IsNullIn W (R i) (1 / 2) Complex.I 0) :
    ∃ (D' : PlumbedDiscs J M ι) (K : Set M), IsCompact K ∧ K ⊆ W ∧ D.IsMovedIn D' K ∧
      D'.PreservesOrientation ν o ∧ IsPathConnected (W \ D'.support) ∧
      IsNegligible W D'.support := by
  obtain ⟨D', K, hK, hKW, hmove, hor, -, hc', hneg⟩ :=
    D.exists_negligibleMove_of_disjoint (O := fun k : Empty => (k.elim :
    PlumbedDiscs J M ι)) hdim hD hW hWJ hrim hc htrace (fun k => k.elim)
    (fun k => k.elim) R hR hRW hmem hdisc hfst hsnd
  rw [iUnion_of_empty, sdiff_empty] at hKW hc'
  exact ⟨D', K, hK, hKW, hmove, hor, hc', hneg⟩

end DiscEmbedding
