/-
Finger moves of a dual disc which make the curves of the tori null off it.
-/
import Canon.Lemmas.DiscEmbedding.Good.DualFingers.Component
import Canon.Lemmas.DiscEmbedding.Good.SquareKill
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Moves
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleDiscs
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# A dual disc after finger moves

If at one level the curves of the tori lie in the commutator subgroup of the kernel of removing
the open dual disc, finitely many finger moves of the disc with itself make them null-homotopic
off it at all lower levels: only finitely many conjugates of one meridian occur, and the moves
which make these commute stay off the rim, the small disc and all low tori.

## Main results

* `DiscEmbedding.DualDisc.exists_fingers`.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff commutatorElement unitInterval
open FundamentalGroup (RepresentsLoop fromPath circleClass representsLoop_circleClass)

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace PlumbedDiscs

/-- Some point of the open disc is simple. -/
theorem exists_isSimple (D : PlumbedDiscs J M Unit) : ∃ x, D.IsSimple () x := by
  classical
  obtain ⟨x, hx, hne⟩ :=
    (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 one_pos)).exists_notMem_finset
    (D.pairs.image (fun z => z.1.2) ∪ D.pairs.image fun z => z.2.2)
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hne
  exact ⟨x, mem_ball_zero_iff.1 hx, fun z hz =>
    ⟨fun h => hne.1 z hz (congrArg Prod.snd h), fun h => hne.2 z hz (congrArg Prod.snd h)⟩⟩

/-- A meridian bounds a based loop round it. -/
theorem IsMeridian.exists_loop {ι : Type*} {D : PlumbedDiscs J M ι} {X : Set M} {i : ι} {x : ℂ}
    {ρ : ℝ} (hm : D.IsMeridian X i x ρ) :
    ∃ (b : ↥((J.interior M \ X) \ D.support)) (μ : Path b b), D.IsMeridianLoop i x ρ μ := by
  set c : ℝ → ℂ := fun t => (ρ : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)
  have hn : ∀ t, ‖c t‖ = ρ := fun t => by
    simp [c, Complex.norm_exp, abs_of_pos hm.radius_mem.1]
  have hdom : ∀ t, (x, c t) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius := fun t =>
    ⟨mem_ball_zero_iff.2 (hm.norm_lt.trans one_lt_two),
      mem_ball_zero_iff.2 ((hn t).trans_lt hm.radius_mem.2)⟩
  have hmem : ∀ t, D.toFun i (x, c t) ∈ (J.interior M \ X) \ D.support := fun t =>
    ⟨⟨D.mem_interior i _ (hdom t), hm.notMem _ (hn t).le⟩,
      hm.notMem_support _ (hn t).le (norm_pos_iff.1 ((hn t).symm ▸ hm.radius_mem.1))⟩
  have hc : Continuous fun t : I => D.toFun i (x, c t) :=
    (D.contMDiffOn i).continuousOn.comp_continuous
      (f := fun t : I => (x, c t)) (by fun_prop) fun t => hdom t
  refine ⟨⟨_, hmem 0⟩, ⟨⟨fun t => ⟨_, hmem t⟩, hc.subtype_mk _⟩, ?_, ?_⟩, fun t => rfl⟩
  · exact Subtype.ext (by simp [c])
  · exact Subtype.ext (by simp [c])

/-- Discs moved in a compact set keep preserving orientations: near the rims they are the old
ones. -/
theorem PreservesOrientation.of_isMovedIn [FiniteDimensional ℝ EM] [IsManifold J 1 M] {ι : Type*}
    {D D' : PlumbedDiscs J M ι} {K : Set M}
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
    {o : Manifold.Orientation J M} (hD : D.PreservesOrientation ν o) (h : D.IsMovedIn D' K) :
    D'.PreservesOrientation ν o := fun i p hp => by
  obtain ⟨δ, hδ, hr⟩ := h.rim
  refine hD.of_eventuallyEq (i := i) D'.radius_pos (D'.contMDiffOn i) (D'.bijective_mfderiv i) ?_ hp
  filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
    (show 1 - δ < ‖((3 / 2 : ℂ), (0 : ℂ)).1‖ by norm_num; linarith)] with q hq
  exact hr i q.1 q.2 hq

/-- A single disc preserves one of an orientation and its opposite. -/
theorem exists_preservesOrientation [FiniteDimensional ℝ EM] [IsManifold J 1 M]
    (D : PlumbedDiscs J M Unit)
    (ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ))))
    (o : Manifold.Orientation J M) : ∃ o', D.PreservesOrientation ν o' := by
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    ⟨mem_ball_self two_pos, mem_ball_self D.radius_pos⟩
  obtain ⟨o', ho'⟩ : ∃ o', (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o'
      (D.toFun ()) (0, 0) :=
    (Manifold.Orientation.preservesAt_or_neg _ o (D.bijective_mfderiv () _ h0)).elim
      (fun h => ⟨o, h⟩) fun h => ⟨-o, h⟩
  exact ⟨o', fun _ p hp => ho'.of_isPreconnected
    ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
    (fun q hq => ((D.contMDiffOn ()).contMDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hq)).of_le (by simp))
    (D.bijective_mfderiv ()) h0 hp⟩

end PlumbedDiscs

namespace DualDisc

variable {W : Set M} {ι : Type*} {S : DualSystem J W ι} {i : ι}

/-- The rim of a dual disc is in its hole. -/
theorem rim_mem_hole (δ : DualDisc S i) {x : ℂ} (hx : ‖x‖ = 1) :
    δ.disc.toFun () (x, 0) ∈ δ.hole := by
  obtain ⟨r', hr', hg⟩ := δ.germ
  refine ⟨(δ.holeRadius : ℂ) / x, ?_, ?_⟩
  · simp [hx, abs_of_pos δ.holeRadius_mem.1]
  · rw [hg x 0 (by linarith) (by linarith) (by simpa using δ.disc.radius_pos)]
    simp

/-- The open dual disc lies in `W` off the hole. -/
theorem toFun_mem_iff (δ : DualDisc S i) {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) :
    δ.disc.toFun () (x, 0) ∈ W \ δ.hole ↔ ‖x‖ < 1 := by
  refine ⟨fun h => (mem_closedBall_zero_iff.1 hx).lt_of_ne fun hx1 => h.2 (δ.rim_mem_hole hx1),
    fun hlt => ⟨δ.support_subset (mem_iUnion.2 ⟨(), x, hx, rfl⟩), fun ⟨z, hz, hzx⟩ => ?_⟩⟩
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz | hz
  · exact δ.torus_mem z hz (mem_iUnion.2 ⟨(), x, hx, hzx.symm⟩)
  have hh := δ.holeRadius_mem.1
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hz.symm ▸ hh)
  set u : ℂ := (δ.holeRadius : ℂ) / z with hu
  have hu1 : ‖u‖ = 1 := by simp [u, hz, abs_of_pos hh, hh.ne']
  obtain ⟨r', hr', hg⟩ := δ.germ
  have hr : ‖(0 : ℂ)‖ < δ.disc.radius := by simpa using δ.disc.radius_pos
  have hue : δ.disc.toFun () (u, 0) = δ.disc.toFun () (x, 0) := by
    refine (hg u 0 (hu1 ▸ hr') (hu1 ▸ one_lt_two) hr).trans (Eq.trans ?_ hzx)
    rw [hu, add_zero, div_div_cancel₀ (by exact_mod_cast hh.ne')]
  rcases δ.disc.eq_cases (mem_closedBall_zero_iff.2 hu1.le) hx hr hr hue with
    ⟨-, hux, -⟩ | ⟨pq, hpq, ⟨-, -, hp, -⟩ | ⟨-, -, -, hp⟩⟩
  · exact hlt.ne (hux ▸ hu1)
  · have := (δ.disc.norm_pairs pq hpq).1
    rw [hp, sheetFlip_zero, add_zero] at hu1
    linarith [δ.disc.radius_pos]
  · have := (δ.disc.norm_pairs pq hpq).2
    rw [hp, sheetFlip_zero, add_zero] at hu1
    linarith [δ.disc.radius_pos]

/-- Discs moved in a compact set of `W` off the hole are a dual disc again. -/
theorem exists_of_isMovedIn (δ : DualDisc S i) {D' : PlumbedDiscs J M Unit} {K : Set M}
    (h : δ.disc.IsMovedIn D' K) (hKW : K ⊆ W) (hK : Disjoint K δ.hole) :
    ∃ δ' : DualDisc S i, δ'.disc = D' ∧ δ'.hole = δ.hole := by
  have hsupp : D'.support ⊆ δ.disc.support ∪ K := fun y hy => by
    by_cases hyK : y ∈ K
    · exact Or.inr hyK
    · exact Or.inl (h.support_diff.subset ⟨hy, hyK⟩).1
  obtain ⟨r', hr', hg⟩ := δ.germ
  obtain ⟨η, hη, hrim⟩ := h.rim
  exact ⟨⟨δ.level, δ.holeRadius, D', δ.level_nonpos, δ.holeRadius_mem,
    ⟨max r' (1 - η), max_lt hr' (by linarith), fun x v hx hx2 hv => by
      rw [hrim () x v ((le_max_right _ _).trans_lt hx)]
      exact hg x v ((le_max_left _ _).trans_lt hx) hx2 (hv.trans_le h.radius_le)⟩,
    hsupp.trans (union_subset δ.support_subset hKW),
    fun z hz hmem => (hsupp hmem).elim (δ.torus_mem z hz) fun hzK =>
      disjoint_left.1 hK hzK ⟨z, mem_closedBall_zero_iff.2 hz.le, rfl⟩⟩, rfl, rfl⟩

variable [FiniteDimensional ℝ EM] [T2Space M] [IsManifold J ∞ M] [IsManifold J 1 M] [Finite ι]

/-- **Finger moves of a dual disc.**  Curves in the commutator subgroup of the kernel of removing
the open disc become null-homotopic off the moved disc at all low levels; the signed self count
is kept. -/
theorem exists_fingers (hdim : Module.finrank ℝ EM = 4) (o : Manifold.Orientation J M)
    (hW : IsOpen W) (hWi : W ⊆ J.interior M) (δ : DualDisc S i) {N₁ : ℝ} (hN₁ : N₁ ≤ 0)
    (hdeep : ∀ k z w, w.re ≤ N₁ → z ∉ gaussLattice → S.torus k (z, w) ∉ δ.block)
    (hker : ∀ k,
      IsInCommutatorKer (sdiff_subset_sdiff_right subset_union_right : W \ δ.block ⊆ W \ δ.hole)
          (S.torus k) (Complex.I / 2) 1 N₁ ∧
        IsInCommutatorKer (sdiff_subset_sdiff_right subset_union_right : W \ δ.block ⊆ W \ δ.hole)
          (S.torus k) (1 / 2) Complex.I N₁) :
    ∃ δ' : DualDisc S i, (∀ ν o', δ.disc.PreservesOrientation ν o' →
        δ'.disc.PreservesOrientation ν o') ∧ δ'.disc.selfCount () = δ.disc.selfCount () ∧
      ∃ N₂ ≤ (0 : ℝ), ∀ k w, w.re ≤ N₂ →
      IsNullIn (W \ δ'.block) (S.torus k) (Complex.I / 2) 1 w ∧
        IsNullIn (W \ δ'.block) (S.torus k) (1 / 2) Complex.I w := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J M
  set D := δ.disc
  -- the component of the open disc
  set W₀ := W \ δ.hole with hW₀
  have hW₀o : IsOpen W₀ := hW.sdiff δ.isCompact_hole.isClosed
  obtain ⟨x₀, hx₀⟩ := D.exists_isSimple
  have hx₀W : D.toFun () (x₀, 0) ∈ W₀ :=
    (δ.toFun_mem_iff (mem_closedBall_zero_iff.2 hx₀.1.le)).2 hx₀.1
  set V := connectedComponentIn W₀ (D.toFun () (x₀, 0)) with hV
  have hVW : V ⊆ W₀ := connectedComponentIn_subset _ _
  have hVo : IsOpen V := hW₀o.connectedComponentIn
  have hVin : ∀ C ⊆ W₀, IsPreconnected C → ∀ p ∈ C, p ∈ V → C ⊆ V := fun C hC hCc p hp hpV => by
    rw [hV, connectedComponentIn_eq hpV]
    exact hCc.subset_connectedComponentIn hp hC
  have hdisc : ∀ z ∈ D.support, z ∈ W₀ → z ∈ V := fun z hz hzW => by
    obtain ⟨u, x, hx, rfl⟩ := mem_iUnion.1 hz
    refine hVin ((fun x => D.toFun () (x, 0)) '' ball 0 1) (image_subset_iff.2 fun y hy =>
      (δ.toFun_mem_iff (ball_subset_closedBall hy)).2 (mem_ball_zero_iff.1 hy))
      ((convex_ball (0 : ℂ) 1).isPreconnected.image _ ((D.contMDiffOn ()).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun y hy =>
          ⟨ball_subset_ball one_le_two hy, mem_ball_self D.radius_pos⟩))
      _ ⟨x₀, mem_ball_zero_iff.2 hx₀.1, rfl⟩ (mem_connectedComponentIn hx₀W)
      ⟨x, mem_ball_zero_iff.2 ((δ.toFun_mem_iff hx).1 hzW), rfl⟩
  have hVeq : J.interior M \ Vᶜ = V := by
    rw [Set.sdiff_compl, inter_eq_right]
    exact hVW.trans (sdiff_subset.trans hWi)
  have hatt : D.AttachedTo Vᶜ := fun _ x hx =>
    ⟨fun hxV => (mem_closedBall_zero_iff.1 hx).antisymm (not_lt.1 fun hlt => hxV
        (hdisc _ (mem_iUnion.2 ⟨(), x, hx, rfl⟩) ((δ.toFun_mem_iff hx).2 hlt))),
      fun hx1 hxV => (hVW hxV).2 (δ.rim_mem_hole hx1)⟩
  have hVc : IsPathConnected (J.interior M \ Vᶜ) := by
    rw [hVeq]
    exact hVo.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hx₀W)
  have hopen : IsOpen (J.interior M) := J.isOpen_interior (n := ∞) (by simp)
  have hSc := D.isPathConnected_diff_support hopen hVo.isClosed_compl hatt hVc
  have := isPathConnected_iff_pathConnectedSpace.1 hSc
  obtain ⟨ε, hε, hmer⟩ := D.exists_isMeridian hVo.isClosed_compl hatt hx₀.1
    fun z hz => ⟨fun h => (hx₀.2 z hz).1 h.symm, fun h => (hx₀.2 z hz).2 h.symm⟩
  have hm := hmer ε hε le_rfl
  obtain ⟨y, μ, hμ⟩ := hm.exists_loop
  obtain ⟨-, hkereq⟩ := D.surjective_map_diff_support_and_ker hopen hVo.isClosed_compl hatt hVc y
    (fun _ => hm) (b := fun _ => y) (fun _ => μ) (fun _ => hμ) fun _ => Path.refl y
  -- the curves
  let c : Bool → ℂ := fun b => if b then Complex.I / 2 else 1 / 2
  let d : Bool → ℂ := fun b => if b then 1 else Complex.I
  have hd : ∀ b, d b ∈ gaussLattice := fun b => by
    cases b <;> exact AddSubgroup.subset_closure (by simp [d])
  have hcd : ∀ b (s : ℝ), c b + s * d b ∉ gaussLattice := fun b s hl => by
    obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
    have hhalf : ∀ n : ℤ, (1 / 2 : ℝ) ≠ n := fun n h => by
      have : (1 : ℤ) = 2 * n := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * n)
      omega
    cases b
    · exact hhalf m (by simpa [c, d] using hm)
    · exact hhalf n (by simpa [c, d] using hn)
  have hker' : ∀ j : ι × Bool, IsInCommutatorKer
      (sdiff_subset_sdiff_right subset_union_right : W \ δ.block ⊆ W₀)
      (S.torus j.1) (c j.2) (d j.2) N₁ := by
    rintro ⟨k, b⟩
    cases b
    exacts [(hker k).2, (hker k).1]
  choose γN hγN hall using hker'
  have hSsub : (J.interior M \ Vᶜ) \ D.support ⊆ W \ δ.block := fun z hz =>
    have h := hVW (hVeq.subset hz.1)
    ⟨h.1, fun hb => hb.elim hz.2 h.2⟩
  have hSmem : ∀ {z}, z ∈ W \ δ.block → z ∈ V → z ∈ (J.interior M \ Vᶜ) \ D.support :=
    fun hz hzV => ⟨hVeq.symm ▸ hzV, fun h => hz.2 (Or.inl h)⟩
  have hblock : ∀ C ⊆ W \ δ.block, IsPreconnected C → ∀ p ∈ C, p ∈ V →
      C ⊆ (J.interior M \ Vᶜ) \ D.support := fun C hC hCc p hp hpV z hz =>
    hSmem (hC hz) (hVin C (hC.trans (sdiff_subset_sdiff_right subset_union_right)) hCc p hp hpV hz)
  -- their classes in the component
  set K₀ := (inclusionHom (sdiff_subset : (J.interior M \ Vᶜ) \ D.support ⊆ J.interior M \ Vᶜ)
    y).ker with hK₀
  have hclass : ∀ j, ∃ g ∈ ⁅K₀, K₀⁆, (γN j 1 : M) ∈ V →
      ∀ γ : C(Circle, ↥((J.interior M \ Vᶜ) \ D.support)), (∀ z, (γ z : M) = γN j z) →
        RepresentsLoop g γ := fun j => by
    by_cases h1 : (γN j 1 : M) ∈ V
    swap
    · exact ⟨1, one_mem _, fun h => absurd h h1⟩
    let γ₁ : C(Circle, ↥((J.interior M \ Vᶜ) \ D.support)) :=
      ⟨fun z => ⟨γN j z, hblock (range fun z => (γN j z : M))
        (range_subset_iff.2 fun z => (γN j z).2)
        (isPreconnected_range (by fun_prop)) _ (mem_range_self 1) h1 (mem_range_self z)⟩,
        by fun_prop⟩
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop y γ₁
    refine ⟨g, mem_commutator_ker_of_swallows hSsub sdiff_subset
      (sdiff_subset_sdiff_right subset_union_right) (hVeq.trans_subset hVW) y
      (fun C hC hCc hy => hblock C hC hCc _ hy (hVeq.subset y.2.1))
      (fun C hC hCc hy => hVeq.symm ▸ hVin C hC hCc _ hy (hVeq.subset y.2.1))
      (hall j _ _ (hg.map _)), fun _ γ hγ => ?_⟩
    rwa [show γ = γ₁ from ContinuousMap.ext fun z => Subtype.ext (hγ z)]
  choose g hgK hgrep using hclass
  have hK₀eq : K₀ = Subgroup.normalClosure {fromPath (Path.Homotopic.Quotient.mk μ)} :=
    hkereq.trans (by
      simp [Set.range_unique, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl])
  obtain ⟨F, hFS, hFg⟩ := exists_finite_conjugates_mem_commutator
    (S := {fromPath (Path.Homotopic.Quotient.mk μ)}) g fun j => hK₀eq ▸ hgK j
  have hF : ∀ a ∈ F, ∃ u : Unit, D.IsMeridianClass (J.interior M \ Vᶜ) u x₀ a := fun a ha => by
    obtain ⟨_, rfl, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 (hFS ha)
    refine ⟨(), (show D.IsMeridian (J.interior M \ Vᶜ)ᶜ () x₀ ε by
      rwa [hVeq]).isMeridianClass hμ (Path.refl y) ?_⟩
    simpa [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] using hconj
  -- the moves
  obtain ⟨o', ho'⟩ := D.exists_preservesOrientation (Module.finBasis ℝ (ℂ × ℂ)).orientation o
  obtain ⟨D', K, hK, hKV, -, hmove, -, hcount, -, -, y', φ, -, hkeep, hcomm⟩ :=
    D.exists_fingerMoves hdim ho' (hopen.sdiff hVo.isClosed_compl) sdiff_subset hSc
      (fun _ => x₀) (fun _ => hx₀) finite_empty F.finite_toSet hF
  have hKV' : K ⊆ V := fun z hz => hVeq.subset (hKV hz).1
  have hKW : K ⊆ W := hKV'.trans (hVW.trans sdiff_subset)
  obtain ⟨δ', rfl, hhole⟩ := δ.exists_of_isMovedIn hmove hKW
    (disjoint_left.2 fun z hz h => (hVW (hKV' hz)).2 h)
  obtain ⟨N, hN⟩ := S.thin K hKW hK
  refine ⟨δ', fun ν o'' h => h.of_isMovedIn hmove, hcount (), min N N₁ - 1,
    by linarith [min_le_right N N₁], fun k w hw => ?_⟩
  suffices key : ∀ b, IsNullIn (W \ δ'.block) (S.torus k) (c b) (d b) w from
    ⟨key true, key false⟩
  intro b
  have hwN₁ : w.re ≤ N₁ := by linarith [min_le_right N N₁]
  have hwN : w.re < N := by linarith [min_le_left N N₁]
  -- the curve at the level `w`
  have hlev : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t : ℝ) * (N₁ : ℂ) + t * w).re ≤ N₁ := fun t ht => by
    have h := mul_le_mul_of_nonneg_left hwN₁ ht.1
    simp
    linarith
  obtain ⟨γw, hγw, ⟨H⟩⟩ := exists_loop_of_homotopy (hγN (k, b))
    (fun q => S.torus k (c b + q.2 * d b, (1 - q.1 : ℝ) * (N₁ : ℂ) + q.1 * w))
    ((S.isTube k).contMDiff.continuous.comp (by fun_prop)).continuousOn
    (fun t ht s => ⟨(S.mem_iff k _ _ ((hlev t ht).trans hN₁)).2 (hcd b s),
      hdeep k _ _ (hlev t ht) (hcd b s)⟩)
    (fun t _ s => by
      rw [← (S.isTube k).apply_add (hd b) (c b + s * d b)]
      congr 2
      push_cast
      ring)
    (fun s => by simp) (fun s => (by simp : _ = S.torus k (c b + s * d b, w)))
  have hoff : ∀ z, (γw z : M) ∉ K := fun z => by
    obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    rw [hγw]
    exact hN k _ w hwN
  by_cases h1 : (γN (k, b) 1 : M) ∈ V
  · -- in the component of the disc the moves kill it
    have hHmem : ∀ q, (H q : M) ∈ (J.interior M \ Vᶜ) \ D.support := fun q =>
      hblock (range fun q => (H q : M)) (range_subset_iff.2 fun q => (H q).2)
        (isPreconnected_range (by fun_prop)) _ ⟨(0, 1), congrArg Subtype.val (H.apply_zero 1)⟩ h1
        (mem_range_self q)
    let γ₀ : C(Circle, ↥((J.interior M \ Vᶜ) \ D.support)) :=
      ⟨fun z => ⟨H (0, z), hHmem _⟩, by fun_prop⟩
    let γ₁ : C(Circle, ↥((J.interior M \ Vᶜ) \ D.support)) :=
      ⟨fun z => ⟨H (1, z), hHmem _⟩, by fun_prop⟩
    have hg₁ : RepresentsLoop (g (k, b)) γ₁ :=
      (hgrep (k, b) h1 γ₀ fun z => congrArg Subtype.val (H.apply_zero z)).of_homotopic
        ⟨{ toFun := fun q => ⟨H q, hHmem q⟩
           continuous_toFun := by fun_prop
           map_zero_left := fun z => rfl
           map_one_left := fun z => rfl }⟩
    have he : ∀ z, (γ₁ z : M) = γw z := fun z => congrArg Subtype.val (H.apply_one z)
    have hmem' : ∀ z, (γ₁ z : M) ∈ (J.interior M \ Vᶜ) \ δ'.disc.support := fun z =>
      ⟨(γ₁ z).2.1, fun hs => (γ₁ z).2.2
        (hmove.support_diff.subset ⟨hs, he z ▸ hoff z⟩).1⟩
    let γ₂ : C(Circle, ↥((J.interior M \ Vᶜ) \ δ'.disc.support)) :=
      ⟨fun z => ⟨γ₁ z, hmem' z⟩, by fun_prop⟩
    have hrep := hkeep (g (k, b)) γ₁ γ₂ (fun z => rfl) (fun z => he z ▸ hoff z) hg₁
    rw [map_eq_one_of_mem_commutator_closure φ hcomm (hFg (k, b))] at hrep
    have hsub : (J.interior M \ Vᶜ) \ δ'.disc.support ⊆ W \ δ'.block := fun z hz =>
      have h := hVW (hVeq.subset hz.1)
      ⟨h.1, fun hb => hb.elim hz.2 fun hh => h.2 (hhole ▸ hh)⟩
    exact ⟨(ContinuousMap.inclusion hsub).comp γ₂, fun s => (he _).trans (hγw s),
      (hrep.eq_one_iff_nullhomotopic.1 rfl).comp_right _⟩
  · -- elsewhere it is null-homotopic away from the discs
    have hnull : ((ContinuousMap.inclusion (sdiff_subset_sdiff_right subset_union_right :
        W \ δ.block ⊆ W₀)).comp (γN (k, b))).Nullhomotopic :=
      ((representsLoop_circleClass _).map _).eq_one_iff_nullhomotopic.1 (MonoidHom.mem_ker.1
        (Subgroup.commutator_le_left _ _ (hall (k, b) _ _ (representsLoop_circleClass _))))
    obtain ⟨p, hp⟩ := hnull
    obtain ⟨G⟩ := ((ContinuousMap.Homotopic.refl (ContinuousMap.inclusion
      (sdiff_subset_sdiff_right subset_union_right : W \ δ.block ⊆ W₀))).comp
        ⟨H.symm⟩).trans hp
    have hstart : (γw 1 : M) ∉ V := fun hwV => h1 (hVin (range fun q => (H q : M))
      (range_subset_iff.2 fun q => ⟨(H q).2.1, fun h => (H q).2.2 (Or.inr h)⟩)
      (isPreconnected_range (by fun_prop)) _ ⟨(1, 1), congrArg Subtype.val (H.apply_one 1)⟩ hwV
      ⟨(0, 1), congrArg Subtype.val (H.apply_zero 1)⟩)
    have hG : ∀ q, (G q : M) ∉ V := fun q hq => hstart (hVin (range fun q => (G q : M))
      (range_subset_iff.2 fun q => (G q).2) (isPreconnected_range (by fun_prop)) _
      (mem_range_self q) hq ⟨(0, 1), congrArg Subtype.val (G.apply_zero 1)⟩)
    have hGmem : ∀ q, (G q : M) ∈ W \ δ'.block := fun q => ⟨(G q).2.1, fun hb => by
      rcases hb with hs | hh
      · by_cases hK' : (G q : M) ∈ K
        · exact hG q (hKV' hK')
        · exact hG q (hdisc _ (hmove.support_diff.subset ⟨hs, hK'⟩).1 (G q).2)
      · rw [hhole] at hh
        exact (G q).2.2 hh⟩
    exact ⟨⟨fun z => ⟨G (0, z), hGmem _⟩, by fun_prop⟩,
      fun s => (congrArg Subtype.val (G.apply_zero _)).trans (hγw s), ⟨(G (1, 1) : M), hGmem _⟩,
      ⟨{ toFun := fun q => ⟨G q, hGmem q⟩
         continuous_toFun := by fun_prop
         map_zero_left := fun z => rfl
         map_one_left := fun z => Subtype.ext (show (G (1, z) : M) = G (1, 1) from
           congrArg Subtype.val ((G.apply_one z).trans (G.apply_one 1).symm)) }⟩⟩

end DualDisc

end DiscEmbedding
