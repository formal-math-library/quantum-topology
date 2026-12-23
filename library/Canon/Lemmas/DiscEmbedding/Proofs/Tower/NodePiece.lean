/-
The piece of a node from a model of its storeys and a squeeze.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.RoomStep
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.InteriorSqueeze
import Canon.Lemmas.DiscEmbedding.Grope.StoreyMove
import Canon.Lemmas.DiscEmbedding.Tower.TubeShrink
import Canon.Lemmas.DiscEmbedding.Tower.RootRoom

/-!
# The piece of a node

A node model in an open set `Y` is a map of the model of a block which agrees with the attaching
map on the edge, together with a closed core in `Y` and, for each child, a framed circle at some
level with a part hanging on it off the core and off the model, whose loops die off the core. One
isotopy supported off the core carries the parts into small disjoint balls; before it, radial
shrinkings near the circles make the edges of the children thin and linear. The moved model with
the closures of the balls as regions, and the balls less the model as rooms, is the piece: the
children and the part of the piece below its levels are states again.

## Main definitions

* `DiscEmbedding.levelBox`: thin boxes round a circle at a level of a framed circle.
* `DiscEmbedding.NodeModel`: node models.

## Main results

* `DiscEmbedding.NodeModel.exists_piece`: the piece of a node model.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

attribute [local instance] ChartedPattern.finite BingWhitehead.Tower.finite

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The points of fibre radius at most `r` within `δ` of the level `σ` of a framed circle. -/
def levelBox (C : ℂ × ℂ → M) (r σ δ : ℝ) : Set M :=
  (fun q : ℝ × ℝ × ℂ => stateCollar C 1 q.1 q.2.1 q.2.2) ''
    (univ ×ˢ Icc (σ - δ) (σ + δ) ×ˢ closedBall 0 r)

/-- The circle at level `σ` of a framed circle. -/
def levelCircle (C : ℂ × ℂ → M) (σ : ℝ) : Set M :=
  range fun s : ℝ => shiftCircle C σ ((s : ℂ), 0)

/-- **A model of a node** of the word `v` on the attaching map `β` in `Y`, before its squeeze. -/
structure NodeModel (k : ℕ) (v : List Bool) (β : ℂ × ℂ → M) (Y : Set M) where
  /-- The block. -/
  block : Block Unit k
  /-- Its handles. -/
  handles : block.Handles
  /-- The map of its model. -/
  map : ℂ × ℂ → M
  /-- What the squeeze keeps fixed. -/
  core : Set M
  /-- What hangs on a child. -/
  part : block.Child → Set M
  /-- The framed circle of a child. -/
  circle : block.Child → ℂ × ℂ → M
  /-- The sign of its fibre coordinates. -/
  sign : block.Child → ℝ
  /-- The level of the children on their circles. -/
  level : block.Child → ℝ
  /-- The width of their boxes. -/
  width : block.Child → ℝ
  /-- The radius of their boxes. -/
  radius : block.Child → ℝ
  /-- The radius at which a fibre radius of a long child is read. -/
  profile : block.Child → ℝ → ℝ
  width_pos : ∀ c, 0 < width c
  radius_pos : ∀ c, 0 < radius c
  continuousOn_profile : ∀ c, ContinuousOn (profile c) (Icc 0 (topRadius v))
  strictMonoOn_profile : ∀ c, StrictMonoOn (profile c) (Icc 0 (topRadius v))
  profile_zero : ∀ c, profile c 0 = 0
  profile_top : ∀ c, profile c (topRadius v) < radius c
  isTube_circle : ∀ c, IsTube (𝓡∂ 4) circlePeriods (circle c)
  abs_sign : ∀ c, |sign c| = 1
  isOpen_diff_core : IsOpen (Y \ core)
  continuousOn : ContinuousOn map (blockDom (cellRadius v) (topRadius v) handles.map)
  injOn : InjOn map (blockDom (cellRadius v) (topRadius v) handles.map)
  eqOn_edge : EqOn map β (edge (topRadius v))
  edge_notMem : ∀ z ∈ edge (topRadius v), β z ∉ Y
  mapsTo : MapsTo map (blockDom (cellRadius v) (topRadius v) handles.map ∩ {z | ‖z.1‖ < 1}) Y
  map_child : ∀ c (s : ℝ) (w : ℂ), ‖w‖ ≤ topRadius v →
    map (longMap (cellRadius v) (handles.map c) (edgePoint s w)) = stateCollar (circle c) 1 s
      (level c) ((profile c ‖w‖ / ‖w‖) • StageEmbedding.stageFibre (sign c) w)
  box_subset : ∀ c, levelBox (circle c) (radius c) (level c) (width c) ⊆ Y \ core
  disjoint_box : Pairwise fun c d =>
    Disjoint (levelBox (circle c) (radius c) (level c) (width c))
      (levelBox (circle d) (radius d) (level d) (width d))
  part_inter_box : ∀ c d, part c ∩ levelBox (circle d) (radius d) (level d) (width d) ⊆
    range fun q : ℝ × ℝ => stateCollar (circle d) 1 q.1 q.2 0
  upper_notMem : ∀ c (s ρ : ℝ) (u : ℂ), ‖u‖ ≤ radius c →
    ρ ∈ Ioc (level c) (level c + width c) →
    stateCollar (circle c) 1 s ρ u ∉ map '' blockDom (cellRadius v) (topRadius v) handles.map
  part_subset : ∀ c, part c ⊆ Y \ core
  levelCircle_subset : ∀ c, levelCircle (circle c) (level c) ⊆ part c
  part_inter_map : ∀ c, part c ∩ map '' blockDom (cellRadius v) (topRadius v) handles.map ⊆
    levelCircle (circle c) (level c)
  disjoint_part : Pairwise (Disjoint on part)
  loopNullPiece : ∀ c, LoopNullPiece (Subtype.val ⁻¹' part c : Set ↥(Y \ core))
  isGraphCollapsible : ∀ c,
    IsGraphCollapsible (𝓡∂ 4) (part c) (levelCircle (circle c) (level c))
  child_state : ∀ c (R : Set M), IsOpen R → R ⊆ Y →
    part c \ levelCircle (circle c) (level c) ⊆ R → Disjoint (levelCircle (circle c) (level c)) R →
    HasNullCaps (𝓡∂ 4) Rᶜ fun _ : Unit => shiftCircle (circle c) (level c)
  low_state : ∀ t < bottomRadius v, ∀ R : Set M, IsOpen R → R ⊆ Y →
    core ∩ map '' blockLow (cellRadius v) (bottomRadius v) handles.map ⊆ R →
    (∃ N, IsOpen N ∧ β '' edge (topRadius v) ⊆ N ∧
      map '' blockLow (cellRadius v) (bottomRadius v) handles.map ∩ N ⊆ R) →
    IsNodeState t β R

theorem exists_edgePoint_eq {t : ℝ} {z : ℂ × ℂ} (hz : z ∈ edge t) :
    ∃ s : ℝ, edgePoint s z.2 = z := by
  refine ⟨Complex.arg z.1 / (2 * Real.pi), Prod.ext ?_ rfl⟩
  have h := Complex.norm_mul_exp_arg_mul_I z.1
  rw [hz.1, Complex.ofReal_one, one_mul] at h
  refine Eq.trans ?_ h
  show Complex.exp _ = _
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- A continuous increasing profile is linearised by a radial change of coordinates. -/
theorem exists_linearizing_profile {f : ℝ → ℝ} {t r l : ℝ} (ht : 0 < t) (hl : 0 < l)
    (hf : ContinuousOn f (Icc 0 t)) (hmono : StrictMonoOn f (Icc 0 t)) (hf0 : f 0 = 0)
    (hft : f t < r) (hlt : l * t < r) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 r) ∧ StrictMonoOn φ (Icc 0 r) ∧ φ 0 = 0 ∧ φ r = r ∧
      ∀ s ∈ Icc 0 t, φ (f s) = l * s := by
  classical
  have him : f '' Icc 0 t = Icc 0 (f t) := by
    rw [hf.image_Icc_of_monotoneOn ht.le hmono.monotoneOn, hf0]
  set g := invFunOn f (Icc 0 t)
  have hg : ∀ y ∈ Icc 0 (f t), g y ∈ Icc 0 t ∧ f (g y) = y := fun y hy =>
    ⟨invFunOn_mem (him.symm.subset hy), invFunOn_eq (him.symm.subset hy)⟩
  have hgc : ContinuousOn g (Icc 0 (f t)) := by
    have := continuousOn_comp_invFunOn (g := id) isCompact_Icc Subset.rfl hf hmono.injOn
      continuousOn_id
    rwa [him] at this
  have hgf : ∀ s ∈ Icc 0 t, g (f s) = s := fun s hs => hmono.injOn.leftInvOn_invFunOn hs
  have hgm : StrictMonoOn g (Icc 0 (f t)) := fun a ha b hb hab => by
    obtain ⟨ha1, ha2⟩ := hg a ha
    obtain ⟨hb1, hb2⟩ := hg b hb
    by_contra hne
    rw [not_lt] at hne
    exact absurd hab (not_lt.2 (ha2 ▸ hb2 ▸ hmono.monotoneOn hb1 ha1 hne))
  have hft0 : 0 < f t := hf0 ▸ hmono (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht
  have hrf : (0 : ℝ) < r - f t := by linarith
  refine ⟨fun x => if x ≤ f t then l * g x else l * t + (x - f t) * ((r - l * t) / (r - f t)),
    ?_, ?_, ?_, ?_, fun s hs => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hft0.le hft.le]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hgc.const_mul l).congr fun x hx => if_pos hx.2
    · refine (show Continuous fun x : ℝ => l * t + (x - f t) * ((r - l * t) / (r - f t)) by
        fun_prop).continuousOn.congr fun x hx => ?_
      rcases hx.1.lt_or_eq with h | h
      · exact if_neg (not_le.2 h)
      · subst h
        simp [hgf t (right_mem_Icc.2 ht.le)]
  · intro a ha b hb hab
    have hk : 0 < (r - l * t) / (r - f t) := div_pos (by linarith) hrf
    dsimp only
    split_ifs with h1 h2 h2
    · exact mul_lt_mul_of_pos_left (hgm ⟨ha.1, h1⟩ ⟨hb.1, h2⟩ hab) hl
    · rw [not_le] at h2
      nlinarith [(hg a ⟨ha.1, h1⟩).1.2, mul_pos (sub_pos.2 h2) hk]
    · exact absurd (hab.le.trans h2) h1
    · nlinarith [mul_lt_mul_of_pos_right (sub_lt_sub_right hab (f t)) hk]
  · simp [hft0.le, show g 0 = 0 by simpa [hf0] using hgf 0 (left_mem_Icc.2 ht.le)]
  · dsimp only
    rw [if_neg (not_le.2 hft), mul_div_cancel₀ _ hrf.ne']
    ring
  · simp [hmono.monotoneOn hs (right_mem_Icc.2 ht.le) hs.2, hgf s hs]

omit [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- Homeomorphisms supported on disjoint sets are one homeomorphism. -/
theorem exists_homeomorph_glue {μ : Type*} [Finite μ] {B : μ → Set M}
    (hB : Pairwise (Disjoint on B)) (g : μ → M ≃ₜ M) (hg : ∀ c, ∀ y ∉ B c, g c y = y) :
    ∃ G : M ≃ₜ M, (∀ c, EqOn G (g c) (B c)) ∧ ∀ y, (∀ c, y ∉ B c) → G y = y := by
  classical
  cases nonempty_fintype μ
  have hmem : ∀ c, ∀ y ∈ B c, g c y ∈ B c := fun c y hy => by
    by_contra h
    exact h (((g c).injective (hg c _ h)).symm ▸ hy)
  suffices h : ∀ s : Finset μ, ∃ G : M ≃ₜ M, (∀ c ∈ s, EqOn G (g c) (B c)) ∧
      ∀ y, (∀ c ∈ s, y ∉ B c) → G y = y by
    obtain ⟨G, h1, h2⟩ := h Finset.univ
    exact ⟨G, fun c => h1 c (Finset.mem_univ c), fun y hy => h2 y fun c _ => hy c⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl M, by simp, fun _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨G, h1, h2⟩ := ih
    refine ⟨G.trans (g a), fun c hc y hy => ?_, fun y hy => ?_⟩
    · show g a (G y) = g c y
      rcases Finset.mem_insert.1 hc with rfl | hc
      · rw [h2 y fun d hd hyd => disjoint_left.1 (hB fun e : c = d => ha (e.symm ▸ hd)) hy hyd]
      · rw [h1 c hc hy]
        exact hg a _ (disjoint_left.1 (hB (ne_of_mem_of_not_mem hc ha)) (hmem c y hy))
    · show g a (G y) = y
      rw [h2 y fun c hc => hy c (Finset.mem_insert_of_mem hc)]
      exact hg a y (hy a (Finset.mem_insert_self a s))

theorem continuous_stateCollar {C : ℂ × ℂ → M} (hC : IsTube (𝓡∂ 4) circlePeriods C) (η : ℝ) :
    Continuous fun q : ℝ × ℝ × ℂ => stateCollar C η q.1 q.2.1 q.2.2 := by
  refine hC.contMDiff.continuous.comp (Continuous.prodMk ?_ ?_)
  · simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  · simp only [Complex.mk_eq_add_mul_I]
    fun_prop

theorem stateCollar_eq_iff {C : ℂ × ℂ → M} (hC : IsTube (𝓡∂ 4) circlePeriods C) {s s' ρ ρ' : ℝ}
    {u u' : ℂ} :
    stateCollar C 1 s ρ u = stateCollar C 1 s' ρ' u' ↔
      (∃ n : ℤ, (n : ℝ) = s' - s) ∧ ρ = ρ' ∧ u = u' := by
  rw [stateCollar, stateCollar, hC.eq_iff, circlePeriods, AddSubgroup.mem_zmultiples_iff]
  simp only [one_mul, Complex.ext_iff, zsmul_one, Complex.sub_re, Complex.sub_im,
    Complex.intCast_re, Complex.intCast_im]
  constructor
  · rintro ⟨⟨h1, h2⟩, n, hn, hn'⟩
    exact ⟨⟨n, hn⟩, h1, by linarith, h2⟩
  · rintro ⟨⟨n, hn⟩, h1, h2, h3⟩
    exact ⟨⟨h1, h3⟩, n, hn, by linarith⟩

theorem isCompact_levelBox {C : ℂ × ℂ → M} (hC : IsTube (𝓡∂ 4) circlePeriods C) (r σ δ : ℝ) :
    IsCompact (levelBox C r σ δ) := by
  have he : levelBox C r σ δ = (fun q : ℝ × ℝ × ℂ => stateCollar C 1 q.1 q.2.1 q.2.2) ''
      (Icc 0 1 ×ˢ Icc (σ - δ) (σ + δ) ×ˢ closedBall 0 r) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
    rintro _ ⟨⟨s, ρ, u⟩, ⟨-, hρu⟩, rfl⟩
    exact ⟨(Int.fract s, ρ, u), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hρu⟩,
      (stateCollar_eq_iff hC).2 ⟨⟨⌊s⌋, by rw [← Int.self_sub_fract]⟩, rfl, rfl⟩⟩
  rw [he]
  exact (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 r))).image
    (continuous_stateCollar hC 1)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] in
theorem mem_levelBox {C : ℂ × ℂ → M} {r σ δ s ρ : ℝ} {u : ℂ} (hρ : |ρ - σ| ≤ δ) (hu : ‖u‖ ≤ r) :
    stateCollar C 1 s ρ u ∈ levelBox C r σ δ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hρ
  exact ⟨(s, ρ, u), ⟨mem_univ _, ⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.2 hu⟩, rfl⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] in
theorem stateCollar_shiftCircle (C : ℂ × ℂ → M) (σ η s ρ : ℝ) (w : ℂ) :
    stateCollar (shiftCircle C σ) η s ρ w = stateCollar C 1 s (σ + ρ) (η • w) := by
  simp only [stateCollar, shiftCircle, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, one_mul]
  congr 1
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [add_comm]

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] in
/-- The points of the level circle. -/
theorem stateCollar_mem_levelCircle (C : ℂ × ℂ → M) (σ s : ℝ) :
    stateCollar C 1 s σ 0 ∈ levelCircle C σ :=
  ⟨s, by simp [stateCollar, shiftCircle, show (⟨s, 0⟩ : ℂ) = (s : ℂ) from rfl,
    show (⟨σ, 0⟩ : ℂ) = (σ : ℂ) from rfl]⟩

namespace NodeModel

variable [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ 4) ∞ M] {k : ℕ} 
  {v : List Bool} {β : ℂ × ℂ → M} {Y : Set M}

/-- **The piece of a node model.** -/
theorem exists_piece (N : NodeModel k v β Y) (hYi : Y ⊆ (𝓡∂ 4).interior M)
    {𝒰 : Set (Set M)} (h𝒰 : IsOpenCover Y 𝒰) :
    ∃ P : BlockPiece M k, P.IsExtension v β Y 𝒰 ∧
      (∀ c, IsNodeState (topRadius v) (P.attach v c) (P.room c)) ∧
      ∀ t < bottomRadius v, IsNodeState t β (P.lowRoom v) := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 4)
  set D := blockDom (cellRadius v) (topRadius v) N.handles.map with hD
  set low := blockLow (cellRadius v) (bottomRadius v) N.handles.map with hlow
  have ht : 0 < topRadius v := (cellRadius_pos v).trans (cellRadius_lt_topRadius v)
  have hcirc := N.isTube_circle
  -- small balls about points of the parts
  set x : N.block.Child → M := fun c => stateCollar (N.circle c) 1 0 (N.level c) 0
  have hx : ∀ c, x c ∈ N.part c := fun c =>
    N.levelCircle_subset c (stateCollar_mem_levelCircle _ _ 0)
  have hxi : Injective x := fun c d h => by
    by_contra hne
    exact disjoint_left.1 (N.disjoint_part hne) (hx c) (h ▸ hx d)
  obtain ⟨O, hO, hOd⟩ := (finite_range x).t2_separation
  choose U hU𝒰 hxU using fun c => h𝒰.2 ((N.part_subset c (hx c)).1)
  choose Q hQ hxQ hQsub using fun c => exists_compact_subset
    ((((hO (x c)).2).inter N.isOpen_diff_core).inter (h𝒰.1 _ (hU𝒰 c)))
    (⟨⟨(hO (x c)).1, N.part_subset c (hx c)⟩, hxU c⟩ :
      x c ∈ O (x c) ∩ (Y \ N.core) ∩ U c)
  have hQW : ∀ c, Q c ⊆ Y \ N.core := fun c y hy => (hQsub c hy).1.2
  have hQd : Pairwise (Disjoint on Q) := fun c d hcd =>
    (hOd (mem_range_self c) (mem_range_self d) (hxi.ne hcd)).mono
      (fun y hy => (hQsub c hy).1.1) fun y hy => (hQsub d hy).1.1
  -- the squeeze
  obtain ⟨h, ⟨L, hL, hLW, hfix⟩, hmaps⟩ := exists_isotopy_mapsTo_balls_halfSpace N.isOpen_diff_core
    (sdiff_subset.trans hYi) N.disjoint_part N.part_subset N.loopNullPiece N.isGraphCollapsible
    (fun c => ⟨x c, stateCollar_mem_levelCircle _ _ 0, 
      stateCollar (N.circle c) 1 (1 / 2) (N.level c) 0,
      stateCollar_mem_levelCircle _ _ _,
      fun he => by
        obtain ⟨⟨n, hn⟩, -⟩ := (stateCollar_eq_iff (hcirc c)).1 he
        have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; rw [hn]; norm_num
        have := Int.cast_inj.1 h2
        omega⟩)
    (fun c => isOpen_interior) (fun c d hcd => (hQd hcd).mono interior_subset interior_subset)
    fun c => ⟨x c, hx c, x c, hxQ c, JoinedIn.refl (N.part_subset c (hx c))⟩
  -- the shrinking
  have hnear : ∀ c, ∀ᶠ l in 𝓝[>] (0 : ℝ), l * topRadius v < (N.radius c) ∧ l ≤ (N.width c) ∧
      ∀ (s ρ : ℝ) (u : ℂ), |ρ| ≤ l → ‖u‖ ≤ l * topRadius v →
        h (stateCollar (N.circle c) 1 s ((N.level c) + ρ) u) ∈ interior (Q c) := fun c => by
    have hev := ((hcirc c).shiftCircle (N.level c)).eventually_mem
      (U := h ⁻¹' interior (Q c)) (isOpen_interior.preimage h.continuous) fun s => by
        exact hmaps c (N.levelCircle_subset c ⟨s, rfl⟩)
    obtain ⟨δ, hδ, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
    have h1 : Tendsto (fun l : ℝ => l * (1 + topRadius v)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_mul_const _).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually_lt_const (lt_min hδ0 (N.radius_pos c)),
      nhdsWithin_le_nhds (eventually_le_nhds (N.width_pos c)), self_mem_nhdsWithin]
      with l hl hlw (hl0 : 0 < l)
    obtain ⟨hld, hlr⟩ := lt_min_iff.1 hl
    refine ⟨by nlinarith, hlw, fun s ρ u hρ hu => ?_⟩
    have := hδ ⟨s, u.re⟩ ⟨ρ, u.im⟩ ((Complex.abs_re_le_norm u).trans_lt (by nlinarith))
      ((Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
        show |ρ| + |u.im| < δ
        nlinarith [Complex.abs_im_le_norm u]))
    have h2 := stateCollar_shiftCircle (N.circle c) (N.level c) 1 s ρ u
    rw [one_smul] at h2
    rw [← h2]
    simpa [stateCollar] using this
  have htop : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ c, l * topRadius v < N.radius c :=
    eventually_all.2 fun c =>
      (((continuous_mul_const (topRadius v)).tendsto' 0 0 (zero_mul _)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const (N.radius_pos c)
  obtain ⟨l, ⟨hl, hlr⟩, hl0 : 0 < l⟩ :=
    (((eventually_all.2 hnear).and htop).and self_mem_nhdsWithin).exists
  choose φ hφc hφm hφ0 hφr hφ using fun c => exists_linearizing_profile ht hl0
    (N.continuousOn_profile c) (N.strictMonoOn_profile c) (N.profile_zero c) (N.profile_top c)
    (hlr c)
  choose g hgid hgbox hgedge using fun c => (hcirc c).exists_homeomorph_radial (σ := N.level c)
    (N.width_pos c) (N.radius_pos c) (hφc c) (hφm c) (hφ0 c) (hφr c)
  have hgline : ∀ c (s ρ : ℝ), g c (stateCollar (N.circle c) 1 s ρ 0) =
      stateCollar (N.circle c) 1 s ρ 0 := fun c s ρ => by
    obtain ⟨u, hu, -, h0⟩ := hgbox c s ρ 0
    simpa [stateCollar, h0 rfl] using hu
  set B := fun c => levelBox (N.circle c) (N.radius c) (N.level c) (N.width c)
  have hgB : ∀ c, ∀ y ∉ B c, g c y = y := fun c y hy => hgid c y fun s ρ u hu hρ he => hy
    (by rw [he]; simpa [stateCollar] using mem_levelBox (C := N.circle c) (s := s) hρ hu)
  obtain ⟨G, hG, hGid⟩ := exists_homeomorph_glue N.disjoint_box g hgB
  have hGfix : ∀ y, y ∉ Y \ N.core → G y = y := fun y hy =>
    hGid y fun c hc => hy (N.box_subset c hc)
  have hhfix : ∀ y, y ∉ Y \ N.core → h y = y := fun y hy => hfix y fun hc => hy (hLW hc)
  have hY' : ∀ y ∈ Y, h (G y) ∈ Y := fun y hy => by
    have h1 : G y ∈ Y := by
      by_contra hn
      exact hn ((G.injective (hGfix _ fun hc => hn hc.1)).symm ▸ hy)
    by_contra hn
    exact hn ((h.injective (hhfix _ fun hc => hn hc.1)).symm ▸ h1)
  have hGpart : ∀ c, ∀ y ∈ N.part c, G y = y := fun c y hy => by
    by_cases hb : ∃ d, y ∈ B d
    · obtain ⟨d, hd⟩ := hb
      obtain ⟨⟨s, ρ⟩, rfl⟩ := N.part_inter_box c d ⟨hy, hd⟩
      rw [hG d hd]
      exact hgline d s ρ
    · exact hGid y fun d hd => hb ⟨d, hd⟩
  set P : BlockPiece M k :=
    { block := N.block
      handles := N.handles
      map := fun z => h (G (N.map z))
      region := Q
      room := fun c => interior (Q c) \ (fun z => h (G (N.map z))) '' D } with hP
  have hchild : ∀ c, ∀ z ∈ edge (topRadius v),
      longMap (cellRadius v) (N.handles.map c) z ∈ D := fun c z hz =>
    N.handles.longMap_mem_blockDom (cellRadius_pos v) (cellRadius_lt_topRadius v).le c hz
  have hattach : ∀ c (s : ℝ) (w : ℂ), ‖w‖ ≤ topRadius v → P.attach v c (edgePoint s w) =
      h (stateCollar (N.circle c) 1 s (N.level c) (l • StageEmbedding.stageFibre (N.sign c) w)) :=
    fun c s w hw => by
      show h (G (N.map (longMap (cellRadius v) (N.handles.map c) (edgePoint s w)))) = _
      rw [N.map_child c s w hw]
      set u := ((N.profile c) ‖w‖ / ‖w‖) • StageEmbedding.stageFibre (N.sign c) w with hu
      have hfnn : 0 ≤ (N.profile c) ‖w‖ := (N.profile_zero c) ▸
        (N.strictMonoOn_profile c).monotoneOn (left_mem_Icc.2 ht.le) ⟨norm_nonneg w, hw⟩
          (norm_nonneg w)
      have hun : ‖u‖ = (N.profile c) ‖w‖ := by
        rcases eq_or_ne w 0 with rfl | h0
        · simp [hu, (N.profile_zero c)]
        · rw [hu, norm_smul, norm_stageFibre (N.abs_sign c), Real.norm_of_nonneg
            (div_nonneg hfnn (norm_nonneg w)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]
      have hur : ‖u‖ ≤ (N.radius c) := hun ▸
        (((N.strictMonoOn_profile c).monotoneOn ⟨norm_nonneg w, hw⟩
        (right_mem_Icc.2 ht.le) hw).trans (N.profile_top c).le)
      rw [hG c (mem_levelBox (by simp [(N.width_pos c).le]) hur)]
      congr 1
      have h2 : (φ c ‖u‖ / ‖u‖) • u = l • StageEmbedding.stageFibre (N.sign c) w := by
        rcases eq_or_ne w 0 with rfl | h0
        · simp [hu, StageEmbedding.stageFibre, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
        · have hp : 0 < (N.profile c) ‖w‖ := (N.profile_zero c) ▸ (N.strictMonoOn_profile c)
            (left_mem_Icc.2 ht.le) ⟨norm_nonneg w, hw⟩ (norm_pos_iff.2 h0)
          rw [hun, hφ c _ ⟨norm_nonneg w, hw⟩, hu, smul_smul]
          congr 1
          field_simp
      rw [← h2]
      simpa [stateCollar] using hgedge c s u hur
  have hattach_mem : ∀ c, MapsTo (P.attach v c) (edge (topRadius v)) (interior (Q c)) :=
    fun c z hz => by
      obtain ⟨s, hs⟩ := exists_edgePoint_eq hz
      rw [← hs, hattach c s z.2 hz.2]
      have hm := (hl c).2.2 s 0 (l • StageEmbedding.stageFibre (N.sign c) z.2)
        (by simpa using hl0.le) (by
          rw [norm_smul, norm_stageFibre (N.abs_sign c), Real.norm_of_nonneg hl0.le]
          exact mul_le_mul_of_nonneg_left hz.2 hl0.le)
      simpa using hm
  have hPc : ContinuousOn P.map D :=
    h.continuous.comp_continuousOn (G.continuous.comp_continuousOn N.continuousOn)
  have hPi : InjOn P.map D := h.injective.comp_injOn (G.injective.comp_injOn N.injOn)
  have hcomp : IsCompact (P.map '' D) :=
    (isCompact_blockDom (cellRadius_pos v) N.handles.isHandleMap).image_of_continuousOn hPc
  have hedgefix : ∀ z ∈ edge (topRadius v), h (G (β z)) = β z := fun z hz => by
    rw [hGfix _ fun hc => N.edge_notMem z hz hc.1, hhfix _ fun hc => N.edge_notMem z hz hc.1]
  have hExt : P.IsExtension v β Y 𝒰 :=
    { continuousOn := hPc
      injOn := hPi
      eqOn_edge := fun z hz => by
        show h (G (N.map z)) = β z
        rw [N.eqOn_edge hz, hedgefix z hz]
      mapsTo_room := fun z hz => hY' _ (N.mapsTo hz)
      isCompact_region := hQ
      region_subset := fun c y hy => (hQW c hy).1
      exists_region_subset := fun c => ⟨U c, hU𝒰 c, fun y hy => (hQsub c hy).2⟩
      mapsTo_region := fun c z hz => interior_subset (hattach_mem c hz)
      disjoint_region := hQd
      isOpen_room := fun c => isOpen_interior.sdiff hcomp.isClosed
      room_subset := fun c y hy => interior_subset hy.1
      disjoint_room := fun c => disjoint_left.2 fun y hy hy' => hy.2 hy' }
  refine ⟨P, hExt, fun c => ?_, fun t ht' => ?_⟩
  · refine ⟨fun _ => h ∘ shiftCircle (N.circle c) (N.level c), l, N.sign c, hl0, N.abs_sign c,
      ((hcirc c).shiftCircle (N.level c)).map h,
      fun s w hw => ?_,
      ⟨l, hl0, fun s ρ w hρ hw => ⟨?_, ?_⟩⟩, ?_⟩
    · have he : stateCollar (h ∘ shiftCircle (N.circle c) (N.level c)) l s 0
          (StageEmbedding.stageFibre (N.sign c) w) = P.attach v c (edgePoint s w) := by
        rw [hattach c s w hw]
        show h (stateCollar (shiftCircle (N.circle c) (N.level c)) l s 0 _) = _
        rw [stateCollar_shiftCircle, add_zero]
      exact ⟨he.symm, fun hm => hm.2 (he ▸ mem_image_of_mem _ (hchild c _ (edgePoint_mem hw)))⟩
    · show h (stateCollar (shiftCircle (N.circle c) (N.level c)) l s ρ _) ∈ _
      rw [stateCollar_shiftCircle]
      refine (hl c).2.2 s ρ _ (by rw [abs_of_pos hρ.1]; exact hρ.2) ?_
      rw [norm_smul, norm_stageFibre (N.abs_sign c), Real.norm_of_nonneg hl0.le]
      exact mul_le_mul_of_nonneg_left hw hl0.le
    · show h (stateCollar (shiftCircle (N.circle c) (N.level c)) l s ρ _) ∉ _
      rw [stateCollar_shiftCircle]
      rintro ⟨q, hq, he⟩
      have he' := h.injective he
      set p := stateCollar (N.circle c) 1 s ((N.level c) + ρ)
        (l • StageEmbedding.stageFibre (N.sign c) w) with hp
      have hpB : p ∈ B c := mem_levelBox (by
          rw [add_sub_cancel_left, abs_of_pos hρ.1]; exact hρ.2.trans (hl c).2.1) (by
        rw [norm_smul, norm_stageFibre (N.abs_sign c), Real.norm_of_nonneg hl0.le]
        exact ((mul_le_mul_of_nonneg_left hw hl0.le).trans_lt (hl c).1).le)
      by_cases hy : N.map q ∈ B c
      · obtain ⟨⟨s', ρ', u'⟩, ⟨-, hρ', hu'⟩, hy'⟩ := hy
        obtain ⟨u'', hu'', -⟩ := hgbox c s' ρ' u'
        have hGy : G (N.map q) = stateCollar (N.circle c) 1 s' ρ' u'' := by
          rw [hG c ⟨_, ⟨mem_univ _, hρ', hu'⟩, hy'⟩, ← hy']
          simpa [stateCollar] using hu''
        obtain ⟨-, hρeq, -⟩ := (stateCollar_eq_iff (hcirc c)).1 (hGy.symm.trans he')
        exact N.upper_notMem c s' ρ' u' (mem_closedBall_zero_iff.1 hu')
          ⟨by rw [hρeq]; linarith [hρ.1], by rw [hρeq]; linarith [hρ.2, (hl c).2.1]⟩
          ⟨q, hq, hy'.symm⟩
      · refine hy ?_
        by_cases hb : ∃ d, N.map q ∈ B d
        · obtain ⟨d, hd⟩ := hb
          have hdc : d = c := by
            by_contra hne
            refine disjoint_left.1 (N.disjoint_box hne) ?_ hpB
            rw [← he', hG d hd]
            by_contra hn
            exact hn (((g d).injective (hgB d _ hn)).symm ▸ hd)
          exact hdc ▸ hd
        · rw [← hGid _ fun d hd => hb ⟨d, hd⟩, he']
          exact hpB
    · set R := h ⁻¹' P.room c with hR
      have hm := (N.child_state c R ((hExt.isOpen_room c).preimage h.continuous) (fun y hy => by
        have hY : h y ∈ Y := hExt.region_subset c (hExt.room_subset c hy)
        by_contra hn
        exact hn (hhfix y (fun hc => hn hc.1) ▸ hY)) (fun y hy => by
        refine ⟨hmaps c hy.1, ?_⟩
        rintro ⟨q, hq, he⟩
        have he' : G (N.map q) = G y := (h.injective he).trans (hGpart c y hy.1).symm
        exact hy.2 (N.part_inter_map c ⟨hy.1, q, hq, G.injective he'⟩))
        (disjoint_left.2 fun y hy hyR => by
          obtain ⟨s, rfl⟩ := hy
          refine hyR.2 ⟨longMap (cellRadius v) (N.handles.map c) (edgePoint s 0),
            hchild c _ (edgePoint_mem (by simpa using ht.le)), ?_⟩
          refine (hattach c s 0 (by simpa using ht.le)).trans (congrArg h ?_)
          simp [stateCollar, shiftCircle, StageEmbedding.stageFibre,
            show (⟨0, 0⟩ : ℂ) = 0 from rfl, show (⟨s, 0⟩ : ℂ) = (s : ℂ) from rfl,
            show (⟨N.level c, 0⟩ : ℂ) = (N.level c : ℂ) from rfl])).map h
      rwa [hR, show ⇑h '' (⇑h ⁻¹' P.room c)ᶜ = (P.room c)ᶜ by
        rw [← preimage_compl]
        exact image_preimage_eq _ h.surjective] at hm
  · have hsub : low ⊆ D := blockLow_subset_blockDom (bottomRadius_lt_topRadius v).le N.handles.map
    have hkeep : ∀ y, y ∉ L → (∀ c, y ∉ B c) → h (G y) = y := fun y h1 h2 => by
      rw [hGid y h2, hfix y h1]
    have hinlow : ∀ y ∈ N.map '' low, y ∉ L → (∀ c, y ∉ B c) → (∀ c, y ∉ Q c) →
        y ∈ P.lowRoom v := fun y ⟨q, hq, hqy⟩ h1 h2 h3 =>
      ⟨⟨q, hq, by show h (G (N.map q)) = y; rw [hqy, hkeep y h1 h2]⟩,
        fun hy => by obtain ⟨c, hc⟩ := mem_iUnion.1 hy; exact h3 c hc⟩
    refine N.low_state t ht' _ ((isOpen_image_of_injOn_halfSpace
      (BlockPiece.blockLow_isOpen (cellRadius_pos v) N.handles.isHandleMap) (hPc.mono hsub)
      (hPi.mono hsub)).sdiff (isClosed_iUnion_of_finite fun c => (hQ c).isClosed))
      hExt.lowRoom_subset (fun y hy => ?_) ⟨(L ∪ (⋃ c, B c) ∪ ⋃ c, Q c)ᶜ, ?_, ?_, fun y hy => ?_⟩
    · exact hinlow y hy.2 (fun hc => (hLW hc).2 hy.1) (fun c hc => (N.box_subset c hc).2 hy.1)
        fun c hc => (hQW c hc).2 hy.1
    · exact (((hL.union (isCompact_iUnion fun c => isCompact_levelBox (hcirc c) _ _ _)).union
        (isCompact_iUnion hQ)).isClosed).isOpen_compl
    · rintro _ ⟨z, hz, rfl⟩ ((hc | hc) | hc)
      · exact N.edge_notMem z hz (hLW hc).1
      · obtain ⟨c, hc⟩ := mem_iUnion.1 hc
        exact N.edge_notMem z hz (N.box_subset c hc).1
      · obtain ⟨c, hc⟩ := mem_iUnion.1 hc
        exact N.edge_notMem z hz (hQW c hc).1
    · simp only [mem_inter_iff, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hy
      exact hinlow y hy.1 hy.2.1.1 hy.2.1.2 hy.2.2

end NodeModel

end DiscEmbedding
