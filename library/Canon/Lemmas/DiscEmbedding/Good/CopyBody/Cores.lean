/-
The cores of a capped body: their lifts, and closed sets they avoid.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.DiscEmbedding.Good.CopyBody
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCollar

/-!
# The cores of a capped body

A cap bounds its line, so the loops of a child stage die; so the lines of the root die, and with
them the loops of the root stages: all cores lift to every covering.  A closed set which meets the
body only in the circles of the root, with real fibre coordinates there, is met by the coordinates
of small size only on the collar of the root, with real fibre coordinates.

## Main results

* `DiscEmbedding.CappedBody.Radii.loopNullPiece_child`.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {X : Type*} [TopologicalSpace X]

/-- A loop null in a space is null in its whole set. -/
theorem homotopic_refl_univ {x : ↥(univ : Set X)} {γ : Path x x}
    (h : (γ.map continuous_subtype_val).Homotopic (Path.refl x.1)) :
    γ.Homotopic (Path.refl x) := by
  have h' := h.map ⟨fun y => (⟨y, mem_univ y⟩ : ↥(univ : Set X)), continuous_id.subtype_mk _⟩
  exact h'

/-- A loop through a map under which all loops die, dies. -/
theorem homotopic_refl_of_map_null {D : Type*} [TopologicalSpace D] (f : C(D, X))
    (hD : ∀ (u : D) (l : Path u u), (l.map f.continuous).Homotopic (Path.refl (f u))) {x : X}
    (γ : Path x x) {L : unitInterval → D} (hL : Continuous L) (hL1 : L 1 = L 0)
    (h : ∀ t, γ t = f (L t)) :
    γ.Homotopic (Path.refl x) := by
  let l : Path (L 0) (L 0) := ⟨⟨L, hL⟩, rfl, hL1⟩
  have hx : x = f (L 0) := γ.source.symm.trans (h 0)
  have h' := (hD _ l).pathCast hx hx
  convert h' using 1
  · exact Path.ext (funext h)
  · exact Path.ext (funext fun t => hx)

variable {E : Type*} [TopologicalSpace E] {p : E → X}

/-- **A piece whose loops die lifts.** -/
theorem exists_lift_of_loopNullPiece (hp : IsCoveringMap p) (hs : Surjective p) {S : Set X}
    (hS : LoopNullPiece (Subtype.val ⁻¹' S : Set ↥(univ : Set X))) :
    ∃ ℓ : ↥S → E, Continuous ℓ ∧ ∀ y, p (ℓ y) = y := by
  let e : ↥(Subtype.val ⁻¹' S : Set ↥(univ : Set X)) ≃ₜ ↥S :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, mem_univ _⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have := isPathConnected_iff_pathConnectedSpace.1 hS.isPathConnected
  have := hS.locallyPathConnected
  have : PathConnectedSpace ↥S := e.surjective.pathConnectedSpace e.continuous
  have : LocallyPathConnectedSpace ↥S := e.isQuotientMap.locallyPathConnectedSpace
  obtain ⟨a₀⟩ : Nonempty ↥S := PathConnectedSpace.nonempty
  obtain ⟨e₀, he₀⟩ := hs (a₀ : X)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le
    (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, X))) he₀ (by
      rintro _ ⟨γ, rfl⟩
      induction γ using Quotient.inductionOn with | _ γ =>
      have h := (hS.null ((γ.map e.symm.continuous).map continuous_subtype_val) fun t =>
        ((γ.map e.symm.continuous) t).2).map
        ⟨Subtype.val, continuous_subtype_val⟩
      have h1 : FundamentalGroup.map (⟨(↑), continuous_subtype_val⟩ : C(↥S, X)) a₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 :=
        congrArg FundamentalGroup.fromPath (Quotient.sound h)
      exact h1.symm ▸ Subgroup.one_mem _)
  exact ⟨F, F.continuous, congrFun hF⟩

/-- Coordinates which meet a closed set only in an open set of cores meet it, at small size, only
over that open set. -/
theorem eventually_mem_of_zero {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {Z : Set X}
    (hZ : IsClosed Z) {f : Y × ℂ → X} {η : ℝ} (hη : 0 < η)
    (hf : ContinuousOn f {u | squareNorm u.2 < η}) {U : Set Y} (hU : IsOpen U)
    (hfU : ∀ y, f (y, 0) ∈ Z → y ∈ U) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u, squareNorm u.2 < δ → f u ∈ Z → u.1 ∈ U := by
  obtain ⟨δ₀, hδ₀, hP⟩ := exists_forall_squareNorm_lt (X := Y) (Y := PUnit.{1})
    (P := fun u _ => f u ∈ Z → u.1 ∈ U) fun y _ => by
    by_cases he : f (y, 0) ∈ Z
    · filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (hfU y he))] with q hq _
      exact hq
    · have hfy : ContinuousAt f (y, 0) := hf.continuousAt
        ((isOpen_lt (continuous_squareNorm.comp continuous_snd) continuous_const).mem_nhds
          (show squareNorm (0 : ℂ) < η by simpa [squareNorm] using hη))
      filter_upwards [(hfy.comp
        (f := fun q : (Y × PUnit.{1}) × ℂ × ℂ => (q.1.1, q.2.1))
        (Continuous.continuousAt (by fun_prop))).preimage_mem_nhds
          (hZ.isOpen_compl.mem_nhds he)] with q hq hq'
      exact absurd hq' hq
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ u hu
  exact hP u (PUnit.unit, 0) (hu.trans hδ.2) (by simpa [squareNorm] using hδ₀)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

variable (M) in
/-- Small loops of a manifold with boundary die in it. -/
theorem exists_nhds_univ_loops_null (J : ModelWithCorners ℝ EM HM) (x : ↥(univ : Set M)) :
    ∃ V ∈ 𝓝 x, ∀ (a : ↥(univ : Set M)) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a) := by
  obtain ⟨U, hU, h⟩ := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners J M x.1
  refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt hU, fun a l hl => ?_⟩
  exact homotopic_refl_univ (h (l.map continuous_subtype_val) (Path.refl a.1) hl
    fun _ => by simpa using hl 0)

/-- The line of a torus at half a period is the circle of what leaves its socket. -/
theorem TubedDiscs.torus_line_eq {ι κ : Type*} (T : TubedDiscs J M ι) {D : PlumbedDiscs J M κ}
    {k : κ} {s : Bool} {pq : {pq // pq ∈ T.pairs}} (hC : D.HasCollar k (T.socket s pq)) (t : ℝ) :
    T.torus pq.1 (-(1 + I) / 2 + (t : ℂ) * (if s then 1 else I), 0) =
      D.toFun k (collarPoint t 0, 0) := by
  obtain ⟨η, hη, hC⟩ := hC
  have h : D.toFun k (collarPoint t 0, 0) = T.socket s pq ((t : ℂ), 0) :=
    hC t 0 0 (by simpa using hη) (by simpa using hη)
  rw [h, T.socket_core_apply]
  have hl : -(1 + I) ∈ gaussLattice :=
    mem_gaussLattice.2 ⟨⟨-1, by simp⟩, -1, by simp⟩
  rw [← (T.isTube_torus pq.1 pq.2).apply_add hl ((1 + I) / 2 + (if s then 1 else I) * t)]
  congr 2
  ring

namespace CappedBody.Radii

variable [T2Space M] {κ : Type} {B : CappedBody J M κ} (R : B.Radii)

/-- **The loops of a child stage die**: the caps bound its lines. -/
theorem loopNullPiece_child (c : B.Pair × Bool) :
    LoopNullPiece (Subtype.val ⁻¹' (R.childDiscs c.2).stage c.1 : Set ↥(univ : Set M)) := by
  refine (R.childDiscs c.2).loopNullPiece_stage (exists_nhds_univ_loops_null M J) c.1
    (subset_univ _) fun q hq _ x γ w hw hγ => ?_
  obtain ⟨s, rfl⟩ : ∃ s : Bool, w = if s then 1 else I :=
    hw.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  have hC := B.hasCollar_cap c.2 (!s) ⟨q, hq⟩
  rw [Bool.not_not] at hC
  set D := B.cap c.2 (!s)
  have : ContractibleSpace ↥(closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : SimplyConnectedSpace ↥(closedBall (0 : ℂ) 1) := inferInstance
  let f : C(↥(closedBall (0 : ℂ) 1), ↥(univ : Set M)) :=
    ⟨fun y => ⟨D.toFun ⟨q, hq⟩ (y.1, 0), mem_univ _⟩,
      ((D.contMDiffOn _).continuousOn.comp_continuous (by fun_prop) fun y =>
        ⟨closedBall_subset_ball one_lt_two y.2, mem_ball_self D.radius_pos⟩).subtype_mk _⟩
  refine homotopic_refl_of_map_null f (fun u l => ?_) γ
    (L := fun t => ⟨collarPoint t 0, by rw [mem_closedBall_zero_iff, norm_collarPoint _ zero_le_one,
      sub_zero]⟩) ?_ ?_ fun t => Subtype.ext ?_
  · exact (SimplyConnectedSpace.paths_homotopic l (Path.refl u)).map f
  · refine Continuous.subtype_mk ?_ _
    unfold collarPoint
    fun_prop
  · exact Subtype.ext (by simpa using collarPoint_add_int 0 0 1)
  · exact (hγ t).trans ((B.child c.2).torus_line_eq hC t)

variable {E : Type*} [TopologicalSpace E] {p : E → M}

/-- **The children lift** to every covering. -/
theorem exists_lift_child (hp : IsCoveringMap p) (hs : Surjective p) (c : B.Pair × Bool) :
    ∃ ℓ : R.ChildSpace c → E, Continuous ℓ ∧ ∀ y, p (ℓ y) = R.childMap c (y, 0) := by
  obtain ⟨ℓ, hℓ, hpℓ⟩ := exists_lift_of_loopNullPiece hp hs (R.loopNullPiece_child c)
  exact ⟨ℓ, hℓ, fun y => (hpℓ y).trans (childMap_zero (R := R) c y).symm⟩

/-- **A closed set missing the children and caps** is missed by their coordinates at small
size. -/
theorem eventually_avoiding_upper [Finite κ] {Z : Set M} (hZ : IsClosed Z)
    (hchild : ∀ h i, Disjoint ((R.childDiscs h).stage i) Z)
    (hcap : ∀ h h', Disjoint (B.cap h h').support Z) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ c (u : R.ChildSpace c × ℂ), squareNorm u.2 < δ → R.childMap c u ∉ Z) ∧
      ∀ k (u : ℂ × ℂ), ‖u.1‖ ≤ 1 → squareNorm u.2 < δ → R.capMap k u ∉ Z := by
  have := finite_childPair (B := B)
  obtain ⟨a, ha⟩ := R.eventually_isSmall.exists
  have h2 : ∀ c, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u : R.ChildSpace c × ℂ, squareNorm u.2 < δ →
      R.childMap c u ∉ Z := by
    intro c
    have := isCompact_iff_compactSpace.1 ((R.childDiscs c.2).isCompact_stage c.1)
    filter_upwards [eventually_mem_of_zero hZ ha.pos (continuousOn_childMap ha c)
      isOpen_empty fun y hy => by
      rw [childMap_zero (R := R)] at hy
      exact (disjoint_left.1 (hchild c.2 c.1) y.2 hy).elim] with δ hδ u hu huZ
    exact hδ u hu huZ
  have h3 : ∀ k, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u : ℂ × ℂ, ‖u.1‖ ≤ 1 → squareNorm u.2 < δ →
      R.capMap k u ∉ Z := by
    intro k
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
    filter_upwards [eventually_mem_of_zero hZ ha.pos (continuousOn_capMap_disc ha k)
      isOpen_empty fun x hx => by
      simp only [capMap_zero] at hx
      exact (disjoint_left.1 (hcap k.1.2 k.2.2) (mem_iUnion.2 ⟨_, x, x.2, rfl⟩) hx).elim]
      with δ hδ u hn hu huZ
    exact hδ (⟨u.1, mem_closedBall_zero_iff.2 hn⟩, u.2) hu huZ
  exact (eventually_all.2 h2).and (eventually_all.2 h3)

/-- **A closed set meeting the body only in the circles of the root**, with real fibre
coordinates at them, is met by the coordinates only on the collar of the root, at real heights,
off the tori. -/
theorem eventually_avoiding [Finite κ] {Z : Set M} (hZ : IsClosed Z) {C : κ → ℂ × ℂ → M}
    (hC : ∀ i, B.root.HasCollar i (C i)) (hZC : ∀ i, MeetsInRealFibres (C i) Z)
    (hroot : ∀ i, R.rootDiscs.stage i ∩ Z ⊆ B.root.rim i)
    (hchild : ∀ h i, Disjoint ((R.childDiscs h).stage i) Z)
    (hcap : ∀ h h', Disjoint (B.cap h h').support Z) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ u : R.RootSpace × ℂ, squareNorm u.2 < δ → R.rootMap u ∈ Z →
        u.2.im = 0 ∧ ∀ pq z, u.1 ≠ R.rootTorus pq z) ∧
      (∀ c (u : R.ChildSpace c × ℂ), squareNorm u.2 < δ → R.childMap c u ∉ Z) ∧
      ∀ k (u : ℂ × ℂ), ‖u.1‖ ≤ 1 → squareNorm u.2 < δ → R.capMap k u ∉ Z := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u : R.RootSpace × ℂ, squareNorm u.2 < δ → R.rootMap u ∈ Z →
      u.2.im = 0 ∧ ∀ pq z, u.1 ≠ R.rootTorus pq z := by
    choose η hη hCη using hC
    choose ζ hζ hZζ using hZC
    have hroom : ∀ᶠ b in 𝓝[>] (0 : ℝ),
        20 * b ≤ B.root.normalBound R.root ∧ b ≤ B.root.collarDepth / 2 ∧
          ∀ i, 20 * b ≤ η i ∧ 20 * b ≤ ζ i := by
      have small : ∀ {r : ℝ}, 0 < r → ∀ᶠ b in 𝓝[>] (0 : ℝ), 20 * b ≤ r := fun {r} hr => by
        filter_upwards [Ioo_mem_nhdsGT (div_pos hr (by norm_num : (0 : ℝ) < 20))] with b hb
        linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 20)).1 hb.2]
      filter_upwards [small (B.root.normalBound_pos R.root_mem),
        small (half_pos B.root.collarDepth_pos), eventually_all.2 fun i => small (hη i),
        eventually_all.2 fun i => small (hζ i), self_mem_nhdsWithin] with b h1 h2 h3 h4 h5
      have hb : 0 < b := h5
      exact ⟨h1, by linarith, fun i => ⟨h3 i, h4 i⟩⟩
    obtain ⟨b, ⟨hbn, hbd, hbi⟩, hb⟩ := (hroom.and self_mem_nhdsWithin).exists
    have hb' : (0 : ℝ) < b := hb
    have hle : B.root.collarDepth ≤ R.rootDiscs.collarDepth :=
      min_le_min_left _ (sub_le_sub_left R.root_mem.2.le _)
    have hb2 : b ≤ R.rootDiscs.collarDepth := by linarith [B.root.collarDepth_pos]
    have : CompactSpace R.RootSpace := by
      have := fun i => isCompact_iff_compactSpace.1 (R.rootDiscs.isCompact_stage i)
      infer_instance
    set U : Set R.RootSpace := {q | q.2 ∈ (fun u : ℝ × ℝ => R.rootDiscs.stageRim q.1 u.1 u.2) ''
      (Ioc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico 0 b)}
    have hU : IsOpen U :=
      isOpen_sigma_iff.2 fun i => TubedDiscs.isOpen_stageRim (T := R.rootDiscs) hb2
    filter_upwards [Ioo_mem_nhdsGT hb', eventually_mem_of_zero hZ hb'
      continuous_rootMap.continuousOn hU fun q hq => by
      rw [rootMap_zero (R := R)] at hq
      obtain ⟨x, hx, he⟩ := hroot q.1 ⟨q.2.2, hq⟩
      show q.2 ∈ (fun u : ℝ × ℝ => R.rootDiscs.stageRim q.1 u.1 u.2) ''
        (Ioc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico 0 b)
      rw [TubedDiscs.image_stageRim_eq (T := R.rootDiscs) hb2]
      exact ⟨x, R.rootDiscs.mem_kept_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hx),
        by linarith [mem_sphere_zero_iff_norm.1 hx], he⟩] with δ hδ hcol u hu huZ
    obtain ⟨⟨s, ρ⟩, ⟨-, hρ⟩, he⟩ := hcol u hu huZ
    obtain ⟨⟨i, y⟩, v⟩ := u
    dsimp only at he hu huZ ⊢
    subst he
    have hρ' : ρ ∈ Icc 0 R.rootDiscs.collarDepth := ⟨hρ.1, hρ.2.le.trans hb2⟩
    refine ⟨?_, fun pq z he => ?_⟩
    · have hv : ‖v‖ ≤ 2 * b := (norm_le_two_mul_squareNorm v).trans (by linarith [hδ.2])
      have hfar : 1 - (B.root.radius - B.root.tubeRadius) ≤ ‖collarPoint s ρ‖ := by
        rw [norm_collarPoint s (by linarith [hρ.2, B.root.collarDepth_le.1])]
        linarith [hρ.2, B.root.collarDepth_le.2, B.root.collarDepth_pos]
      have hp : B.root.toFun i (collarPoint s ρ, 0) ∈ R.rootDiscs.stage i :=
        R.rootDiscs.mem_stage_iff.2
          (Or.inl ⟨_, R.rootDiscs.collarPoint_mem_kept hρ' s, rfl⟩)
      have hey : R.rootDiscs.stageRim i s ρ = ⟨_, hp⟩ :=
        Subtype.ext (TubedDiscs.coe_stageRim (T := R.rootDiscs) hρ' s)
      rw [rootMap] at huZ
      dsimp only at huZ
      rw [hey, B.root.stageNormal_kept R.root_mem (R.rootDiscs.collarPoint_mem_kept hρ' s)
        (B.root.tubeRadius_le_of_collar hfar) (by
          rw [squareNorm_neg]; linarith [hδ.2]) hp,
        collarPoint, hCη i s ρ (-v) (by rw [abs_of_nonneg hρ.1]; linarith [hρ.2, hbi i])
          (by rw [norm_neg]; linarith [hbi i])] at huZ
      have h := hZζ i _ _ (by
        show |(-v).re| < ζ i
        linarith [abs_re_le_norm (-v), norm_neg v, (hbi i).2]) (by
        refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
        show |ρ| + |(-v).im| < ζ i
        rw [abs_of_nonneg hρ.1]
        linarith [abs_im_le_norm (-v), norm_neg v, (hbi i).2, hρ.2]) huZ
      simpa using h
    · have hi : pq.1.1.1 = i := (congrArg Sigma.fst he).symm
      subst hi
      exact TubedDiscs.stageRim_ne_stageTorus (T := R.rootDiscs) pq.2 rfl hρ' s z
        (eq_of_heq (Sigma.mk.inj_iff.1 he).2)
  filter_upwards [h1, R.eventually_avoiding_upper hZ hchild hcap] with δ h1 h2
  exact ⟨h1, h2.1, h2.2⟩

end CappedBody.Radii

end DiscEmbedding
