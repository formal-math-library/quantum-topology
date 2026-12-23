/-
The coordinates of a capped body for the static construction.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Band
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Radii
import Canon.Lemmas.DiscEmbedding.Good.HoledDisc

/-!
# The coordinates of a capped body

The root carries its normal coordinates with the fibre turned by a half turn, a child those with
the fibre of its socket near its circle and the reflected one beyond a band of the collar, a cap
those of its socket near the circle and its own beyond a band.  With these, for every small size,
children and caps are glued to their curves as the static construction asks.

## Main definitions

* `DiscEmbedding.CappedBody.Radii.rootMap`, `childMap`, `capMap`: the coordinates.
* `DiscEmbedding.CappedBody.Radii.rootTorus`, `childTorus`, `childRim`: tori and collars.
* `DiscEmbedding.CappedBody.Radii.IsSmall`: the bounds on the size.

## Main results

* `DiscEmbedding.CappedBody.Radii.childMap_rim`, `capMap_collarPoint`: the gluing.
* `DiscEmbedding.CappedBody.Radii.eventually_isSmall`.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

theorem squareNorm_negRe (w : ℂ) : squareNorm (negRe w) = squareNorm w := by
  simp [squareNorm, negRe_re, negRe_im]

theorem squareNorm_neg (w : ℂ) : squareNorm (-w) = squareNorm w := by
  simp [squareNorm]

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι)

open Classical in
/-- The level at a point of a stage: the level in the disc, and `1` beyond it. -/
def stageLevel (i : ι) (p : ↥(T.stage i)) : ℝ :=
  if h : ∃ x ∈ T.kept i, T.toFun i (x, 0) = p then collarLevel (T.collarDepth / 2) h.choose else 1

variable {T} {i : ι}

theorem stageLevel_kept {x : ℂ} (hx : x ∈ T.kept i) {p : ↥(T.stage i)}
    (he : T.toFun i (x, 0) = p) : T.stageLevel i p = collarLevel (T.collarDepth / 2) x := by
  have h : ∃ x ∈ T.kept i, T.toFun i (x, 0) = p := ⟨x, hx, he⟩
  rw [stageLevel, dif_pos h,
    (T.eq_of_kept h.choose_spec.1 hx (h.choose_spec.2.trans he.symm)).2]

theorem stageLevel_bulge {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) {p : ↥(T.stage i)}
    (hp : (p : M) ∈ T.tube pq ∨ (p : M) ∈ T.punctured pq) : T.stageLevel i p = 1 := by
  rw [stageLevel]
  split
  · rename_i hx
    obtain ⟨hx, he⟩ := hx.choose_spec
    obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, hae⟩ | ⟨z, hz, hze⟩ := hp
    · obtain ⟨-, hxa, -⟩ :=
        T.eq_of_kept_tube h hx (mem_sphere_zero_iff_norm.1 ha) ht (he.trans hae.symm)
      refine collarLevel_eq_one (half_pos T.collarDepth_pos) ?_
      rw [hxa]
      linarith [norm_add_le pq.1.2 a, mem_sphere_zero_iff_norm.1 ha, (T.norm_pairs pq h).1,
        T.collarDepth_le.2]
    · exact absurd (he.trans hze.symm) (T.kept_ne_punctured h hx hz)
  · rfl

theorem stageLevel_stageRim {ρ : ℝ} (hρ : ρ ∈ Icc 0 (T.collarDepth / 2)) (s : ℝ) :
    T.stageLevel i (T.stageRim i s ρ) = 0 := by
  have hd := T.collarDepth_pos
  have hρ' : ρ ∈ Icc 0 T.collarDepth := ⟨hρ.1, hρ.2.trans (by linarith)⟩
  rw [stageLevel_kept (T.collarPoint_mem_kept hρ' s) (coe_stageRim hρ' s).symm]
  refine collarLevel_eq_zero (half_pos hd) ?_
  rw [norm_collarPoint s (by linarith [hρ'.2, T.collarDepth_le.1])]
  linarith [hρ.2]

theorem stageLevel_stageTorus {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) (hi : pq.1.1 = i)
    (z : ℂ) : T.stageLevel i (T.stageTorus h hi z) = 1 := by
  refine stageLevel_bulge h (Or.inr ?_)
  rw [stageTorus]
  split
  · rename_i hz
    exact ⟨_, hz, rfl⟩
  · exact ⟨_, fun _ hl => T.tubeRadius_le_norm_self_sub hl, rfl⟩

theorem stageLevel_mem (p : ↥(T.stage i)) : T.stageLevel i p ∈ Icc (0 : ℝ) 1 := by
  rw [stageLevel]
  split
  · exact collarLevel_mem _ _
  · exact ⟨zero_le_one, le_rfl⟩

theorem continuous_stageLevel [T2Space M] : Continuous (T.stageLevel i) := by
  classical
  set P := T.pairs.filter fun pq => pq.1.1 = i
  set K : Set M := ⋃ pq ∈ P, T.tube pq ∪ T.punctured pq
  have hK : IsCompact K := P.isCompact_biUnion fun q hq =>
    (T.isCompact_tube (Finset.mem_filter.1 hq).1).union
      (T.isCompact_punctured (Finset.mem_filter.1 hq).1)
  have hKs : ∀ y ∈ K, y ∈ T.stage i := fun y hy => by
    obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨hq, hqi⟩ := Finset.mem_filter.1 hq
    exact T.mem_stage_iff.2 (Or.inr ⟨q, hq, hqi, hy⟩)
  have := isCompact_iff_compactSpace.1 (T.isCompact_kept i)
  have := isCompact_iff_compactSpace.1 hK
  set g : ↥(T.kept i) ⊕ ↥K → ↥(T.stage i) :=
    Sum.elim (fun x => ⟨T.toFun i (x, 0), T.mem_stage_iff.2 (Or.inl ⟨x, x.2, rfl⟩)⟩)
      fun y => ⟨y, hKs y y.2⟩
  have hg : Continuous g := by
    refine Continuous.sumElim (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk (by fun_prop) _)
    exact (T.continuousOn_kept i).domRestrict
  have hs : Surjective g := by
    intro p
    obtain ⟨x, hx, he⟩ | ⟨q, hq, hqi, hy⟩ := T.mem_stage_iff.1 p.2
    · exact ⟨.inl ⟨x, hx⟩, Subtype.ext he⟩
    · exact ⟨.inr ⟨p, mem_iUnion₂.2 ⟨q, Finset.mem_filter.2
        (show q ∈ T.pairs ∧ q.1.1 = i from ⟨hq, hqi⟩), hy⟩⟩, rfl⟩
  refine (hg.isClosedMap.isQuotientMap hg hs).continuous_iff.2 ?_
  refine Continuous.congr (f := Sum.elim
    (fun x : ↥(T.kept i) => collarLevel (T.collarDepth / 2) x) fun _ : ↥K => 1)
    (Continuous.sumElim ((continuous_collarLevel _).comp continuous_subtype_val)
      continuous_const) ?_
  rintro (x | y)
  · exact (stageLevel_kept x.2 rfl).symm
  · obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 y.2
    exact (stageLevel_bulge (Finset.mem_filter.1 hq).1 (p := g (.inr y)) hy).symm

/-- The point on a socket at given coordinates of the torus. -/
theorem socket_offInv (pq : {pq // pq ∈ T.pairs}) (h : Bool) {z : ℂ}
    (hz : |acrossCoord h z| < 1 / 4) (w : ℂ) :
    T.socket (!h) pq (⟨alongCoord h z,
        (if h then -1 else 1) * offInv (acrossCoord h z)⟩, w) =
      T.torus pq.1 (z + (1 + I) / 2, if h then -w else w) := by
  cases h
  · simp only [socket, gridCircle, Bool.not_false, if_true, Bool.false_eq_true, if_false, one_mul]
    rw [univBall_offInv hz]
    congr 2
    apply Complex.ext <;> simp [alongCoord, acrossCoord] <;> ring
  · simp only [socket, gridCircle, Bool.not_true, if_true, Bool.false_eq_true, if_false,
      neg_one_mul]
    rw [← offInv_neg, univBall_offInv (by rwa [abs_neg])]
    congr 2
    apply Complex.ext <;> simp [alongCoord, acrossCoord] <;> ring

end TubedDiscs

namespace CappedBody

variable {κ : Type} (B : CappedBody J M κ)

/-- The curve pairs of the root. -/
abbrev Pair : Type _ := {pq // pq ∈ B.root.pairs}

/-- The curve pairs of a child. -/
abbrev ChildPair (c : B.Pair × Bool) : Type _ :=
  {q // q ∈ (B.child c.2).pairs ∧ q.1.1 = c.1}

/-- The disc of the cap on a curve of a child. -/
abbrev capIndex (k : Σ c, B.ChildPair c × Bool) : {q // q ∈ (B.child k.1.2).pairs} :=
  ⟨k.2.1.1, k.2.1.2.1⟩

/-- The width of the band of a cap. -/
def capWidth (h h' : Bool) : ℝ := min (1 / 4) ((B.cap h h').radius / 4)

theorem capWidth_pos (h h' : Bool) : 0 < B.capWidth h h' :=
  lt_min (by norm_num) (by linarith [(B.cap h h').radius_pos])

namespace Radii

variable {B} (R : B.Radii)

/-- The narrowed root. -/
abbrev rootDiscs : TubedDiscs J M κ := B.root.narrow R.root_mem

/-- The narrowed children. -/
abbrev childDiscs (h : Bool) : TubedDiscs J M B.Pair := (B.child h).narrow (R.child_mem h)

/-- The root surface. -/
abbrev RootSpace : Type _ := Σ i, ↥(R.rootDiscs.stage i)

/-- A child stage. -/
abbrev ChildSpace (c : B.Pair × Bool) : Type _ := ↥((R.childDiscs c.2).stage c.1)

/-- The coordinates of the root surface. -/
def rootMap (u : R.RootSpace × ℂ) : M := B.root.stageNormal R.root_mem u.1.1 (u.1.2, -u.2)

/-- The coordinates of a child. -/
def childMap (c : B.Pair × Bool) (u : R.ChildSpace c × ℂ) : M :=
  (B.child c.2).stageNormal (R.child_mem c.2) c.1
    (u.1, negRe (bandFibre (!c.2) ((R.childDiscs c.2).stageLevel c.1 u.1) u.2))

/-- The coordinates of a cap. -/
def capMap (_R : B.Radii) (k : Σ c, B.ChildPair c × Bool) (u : ℂ × ℂ) : M :=
  (B.cap k.1.2 k.2.2).toFun (B.capIndex k)
    (u.1, bandFibre k.2.2 (collarLevel (B.capWidth k.1.2 k.2.2) u.1) u.2)

/-- The tori of the root surface. -/
def rootTorus (pq : B.Pair) (z : ℂ) : R.RootSpace :=
  ⟨pq.1.1.1, R.rootDiscs.stageTorus pq.2 rfl z⟩

/-- The tori of a child. -/
def childTorus (c : B.Pair × Bool) (j : B.ChildPair c) (z : ℂ) : R.ChildSpace c :=
  (R.childDiscs c.2).stageTorus j.2.1 j.2.2 z

/-- The collar of a child. -/
def childRim (c : B.Pair × Bool) (s ρ : ℝ) : R.ChildSpace c :=
  (R.childDiscs c.2).stageRim c.1 s ρ

/-- The bounds on a size within which the gluing holds. -/
structure IsSmall (δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 16
  le_root : 20 * δ ≤ B.root.normalBound R.root
  le_child : ∀ h, 20 * δ ≤ (B.child h).normalBound (R.child h)
  le_depth : ∀ h, δ ≤ (B.child h).collarDepth / 2
  le_width : ∀ h h', δ ≤ B.capWidth h h'
  le_cap : ∀ h h', 20 * δ ≤ (B.cap h h').radius
  collar_child : ∀ h pq (s ρ : ℝ) (v : ℂ), |ρ| ≤ δ → ‖v‖ ≤ 10 * δ →
    (B.child h).toFun pq (collarPoint s ρ, v) = B.root.socket (!h) pq (⟨s, v.re⟩, ⟨ρ, v.im⟩)
  collar_cap : ∀ h h' q (s ρ : ℝ) (v : ℂ), |ρ| ≤ δ → ‖v‖ ≤ 10 * δ →
    (B.cap h h').toFun q (collarPoint s ρ, v) =
      (B.child h).socket (!h') q (⟨s, v.re⟩, ⟨ρ, v.im⟩)

theorem collarDepth_le_childDiscs (h : Bool) :
    (B.child h).collarDepth ≤ (R.childDiscs h).collarDepth :=
  min_le_min_left _ (sub_le_sub_left (R.child_mem h).2.le _)

/-- **Small sizes are within the bounds.** -/
theorem eventually_isSmall [Finite κ] : ∀ᶠ δ in 𝓝[>] (0 : ℝ), R.IsSmall δ := by
  have key : ∀ {c r : ℝ}, 0 < c → 0 < r → ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * δ ≤ r := by
    intro c r hc hr
    filter_upwards [Ioo_mem_nhdsGT (div_pos hr hc)] with δ hδ
    exact ((lt_div_iff₀' hc).1 hδ.2).le
  have hcol : ∀ {ι' : Type} (D : PlumbedDiscs J M ι') (i : ι') {C : ℂ × ℂ → M},
      D.HasCollar i C → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s ρ : ℝ) (v : ℂ), |ρ| ≤ δ → ‖v‖ ≤ 10 * δ →
        D.toFun i (collarPoint s ρ, v) = C (⟨s, v.re⟩, ⟨ρ, v.im⟩) := by
    intro ι' D i C ⟨η, hη, hD⟩
    filter_upwards [self_mem_nhdsWithin, key (by norm_num : (0 : ℝ) < 20) hη] with δ hδ hδη
    have hδ' : 0 < δ := hδ
    exact fun s ρ v hρ hv => hD s ρ v (by linarith) (by linarith)
  filter_upwards [self_mem_nhdsWithin, key zero_lt_one (by norm_num : (0 : ℝ) < 1 / 16),
    key (by norm_num : (0 : ℝ) < 20) (B.root.normalBound_pos R.root_mem),
    eventually_all.2 fun h => key (by norm_num : (0 : ℝ) < 20)
      ((B.child h).normalBound_pos (R.child_mem h)),
    eventually_all.2 fun h => key zero_lt_one (half_pos (B.child h).collarDepth_pos),
    eventually_all.2 fun h => eventually_all.2 fun h' => key zero_lt_one (B.capWidth_pos h h'),
    eventually_all.2 fun h => eventually_all.2 fun h' =>
      key (by norm_num : (0 : ℝ) < 20) (B.cap h h').radius_pos,
    eventually_all.2 fun h => eventually_all.2 fun pq => hcol _ _ (B.hasCollar_child h pq),
    eventually_all.2 fun h => eventually_all.2 fun h' => eventually_all.2 fun q =>
      hcol _ _ (B.hasCollar_cap h h' q)] with δ h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, by simpa using h1, h2, h3, fun h => by simpa using h4 h,
    fun h h' => by simpa using h5 h h', h6, h7, h8⟩

variable {R} {δ : ℝ}

theorem IsSmall.norm_bandFibre_le (hs : R.IsSmall δ) {turn : Bool} {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : squareNorm w < δ) :
    ‖bandFibre turn l w‖ ≤ 10 * δ :=
  (DiscEmbedding.norm_bandFibre_le hl (by linarith [hs.le])).trans (by linarith)

theorem continuous_rootMap [T2Space M] : Continuous R.rootMap := by
  have h : Continuous fun w : Σ i, ↥(R.rootDiscs.stage i) × ℂ =>
      B.root.stageNormal R.root_mem w.1 (w.2.1, -w.2.2) :=
    continuous_sigma fun i => (B.root.continuous_stageNormal R.root_mem i).comp
      (continuous_fst.prodMk continuous_snd.neg)
  exact (h.comp (Homeomorph.sigmaProdDistrib (X := fun i => ↥(R.rootDiscs.stage i))
    (Y := ℂ)).continuous).congr fun u => rfl

theorem continuousOn_childMap [T2Space M] (hs : R.IsSmall δ) (c : B.Pair × Bool) :
    ContinuousOn (R.childMap c) {u | squareNorm u.2 < δ} := by
  refine ((B.child c.2).continuous_stageNormal (R.child_mem c.2) c.1).comp_continuousOn
    (continuousOn_fst.prodMk (negRe.continuous.comp_continuousOn
      ((continuousOn_bandFibre (!c.2)).comp (f := fun u : R.ChildSpace c × ℂ =>
        ((R.childDiscs c.2).stageLevel c.1 u.1, u.2)) ?_ fun u hu => ?_)))
  · exact ((TubedDiscs.continuous_stageLevel.comp continuous_fst).prodMk
      continuous_snd).continuousOn
  · exact ((le_max_left _ _).trans_lt (show squareNorm u.2 < δ from hu)).trans_le
      (by linarith [hs.le])

theorem continuousOn_capMap (hs : R.IsSmall δ) (k : Σ c, B.ChildPair c × Bool) :
    ContinuousOn (R.capMap k) {u | ‖u.1‖ ≤ 1 ∧ squareNorm u.2 < δ} := by
  refine ((B.cap k.1.2 k.2.2).contMDiffOn (B.capIndex k)).continuousOn.comp
    (continuousOn_fst.prodMk ((continuousOn_bandFibre k.2.2).comp (f := fun u : ℂ × ℂ =>
      (collarLevel (B.capWidth k.1.2 k.2.2) u.1, u.2)) ?_ fun u hu => ?_)) fun u hu => ⟨?_, ?_⟩
  · exact (((continuous_collarLevel _).comp continuous_fst).prodMk continuous_snd).continuousOn
  · exact ((le_max_left _ _).trans_lt hu.2).trans_le (by linarith [hs.le])
  · exact closedBall_subset_ball one_lt_two (mem_closedBall_zero_iff.2 hu.1)
  · exact mem_ball_zero_iff.2 ((hs.norm_bandFibre_le (collarLevel_mem _ _) hu.2).trans_lt
      (by linarith [hs.le_cap k.1.2 k.2.2, hs.pos]))

theorem IsSmall.mem_Icc_collarDepth (hs : R.IsSmall δ) {h : Bool} {ρ : ℝ} (hρ : ρ ∈ Ico 0 δ) :
    ρ ∈ Icc 0 ((R.childDiscs h).collarDepth / 2) :=
  ⟨hρ.1, by linarith [hρ.2, hs.le_depth h, R.collarDepth_le_childDiscs h]⟩

theorem abs_across_lt_quarter (hs : R.IsSmall δ) {h : Bool} {z : ℂ}
    (hz : |acrossCoord h z| < δ) : |acrossCoord h z| < 1 / 4 ∧ z ∈ nearCurves (1 / 4) := by
  have hz' : |acrossCoord h z| < 1 / 4 := hz.trans_le (by linarith [hs.le])
  refine ⟨hz', ?_⟩
  cases h
  exacts [Or.inr hz', Or.inl hz']

/-- Over a torus, away from its puncture, the root has the torus' coordinates. -/
theorem rootMap_rootTorus (hs : R.IsSmall δ) (pq : B.Pair) {z : ℂ} (hz : z ∈ nearCurves (1 / 4))
    {w : ℂ} (hw : squareNorm w ≤ δ) :
    R.rootMap (R.rootTorus pq z, w) = B.root.torus pq.1 (z + (1 + I) / 2, negRe (-w)) := by
  have hfar : ∀ l ∈ gaussLattice, B.root.tubeRadius ≤ ‖z + (1 + I) / 2 - l‖ := fun l hl =>
    B.root.tubeRadius_pos.2.2.le.trans (le_norm_corner_sub hz hl)
  have hp : B.root.torus pq.1 (z + (1 + I) / 2, 0) ∈ R.rootDiscs.stage pq.1.1.1 :=
    R.rootDiscs.torus_mem_stage pq.2 rfl fun l hl => R.root_mem.2.le.trans (hfar l hl)
  have he : R.rootDiscs.stageTorus pq.2 rfl z = ⟨_, hp⟩ :=
    Subtype.ext (TubedDiscs.coe_stageTorus (T := R.rootDiscs) pq.2 rfl hz)
  show B.root.stageNormal R.root_mem pq.1.1.1 (R.rootDiscs.stageTorus pq.2 rfl z, -w) = _
  rw [he]
  exact B.root.stageNormal_torus R.root_mem pq.2 rfl hfar
    (by rw [squareNorm_neg]; linarith [hs.le_root, hs.pos]) hp

/-- Over a torus, away from its puncture, a child has the torus' coordinates. -/
theorem childMap_childTorus (hs : R.IsSmall δ) {c : B.Pair × Bool} (j : B.ChildPair c) {z : ℂ}
    (hz : z ∈ nearCurves (1 / 4)) {w : ℂ} (hw : squareNorm w ≤ δ) :
    R.childMap c (R.childTorus c j z, w) = (B.child c.2).torus j.1 (z + (1 + I) / 2, w) := by
  have hfar : ∀ l ∈ gaussLattice, (B.child c.2).tubeRadius ≤ ‖z + (1 + I) / 2 - l‖ := fun l hl =>
    (B.child c.2).tubeRadius_pos.2.2.le.trans (le_norm_corner_sub hz hl)
  have hp : (B.child c.2).torus j.1 (z + (1 + I) / 2, 0) ∈ (R.childDiscs c.2).stage c.1 :=
    (R.childDiscs c.2).torus_mem_stage j.2.1 j.2.2 fun l hl =>
      (R.child_mem c.2).2.le.trans (hfar l hl)
  have he : R.childTorus c j z = ⟨_, hp⟩ :=
    Subtype.ext (TubedDiscs.coe_stageTorus (T := R.childDiscs c.2) j.2.1 j.2.2 hz)
  have hl : (R.childDiscs c.2).stageLevel c.1 (R.childTorus c j z) = 1 :=
    TubedDiscs.stageLevel_stageTorus (T := R.childDiscs c.2) j.2.1 j.2.2 z
  rw [childMap, hl, bandFibre_one, he,
    (B.child c.2).stageNormal_torus (R.child_mem c.2) j.2.1 j.2.2 hfar
      (by rw [squareNorm_negRe]; linarith [hs.le_child c.2, hs.pos]) hp]
  refine congrArg (fun v => (B.child c.2).torus j.1 (z + (1 + I) / 2, v)) ?_
  exact Complex.ext (by rw [negRe_re, negRe_re, neg_neg]) (by rw [negRe_im, negRe_im])

/-- **A child is glued to its curve.** -/
theorem childMap_rim (hs : R.IsSmall δ) (c : B.Pair × Bool) {z : ℂ}
    (hz : |acrossCoord c.2 z| < δ) {ρ t : ℝ} (hρ : ρ ∈ Ico 0 δ) (ht : |t| < δ) :
    R.childMap c (R.childRim c (alongCoord c.2 z) ρ, ⟨acrossCoord c.2 z, t⟩) =
      R.rootMap (R.rootTorus c.1 z, sideFlip c.2 ⟨ρ, t⟩) := by
  obtain ⟨pq, h⟩ := c
  simp only at hz ⊢
  obtain ⟨hz4, hnear⟩ := abs_across_lt_quarter hs hz
  have hd := hs.mem_Icc_collarDepth (h := h) hρ
  have hd' : ρ ∈ Icc 0 (R.childDiscs h).collarDepth :=
    ⟨hd.1, hd.2.trans (half_le_self (R.childDiscs h).collarDepth_pos.le)⟩
  set x := collarPoint (alongCoord h z) ρ
  have hw : squareNorm (⟨acrossCoord h z, t⟩ : ℂ) < δ := max_lt hz ht
  have hv : squareNorm (negRe (bandFibre (!h) 0 ⟨acrossCoord h z, t⟩)) ≤ 10 * δ := by
    rw [squareNorm_negRe]
    exact (squareNorm_le_norm' _).trans (hs.norm_bandFibre_le ⟨le_rfl, zero_le_one⟩ hw)
  have hfar : 1 - ((B.child h).radius - (B.child h).tubeRadius) ≤ ‖x‖ := by
    rw [norm_collarPoint _ (by linarith [hρ.2, hs.le])]
    linarith [hρ.2, hs.le_depth h, (B.child h).collarDepth_le.2, hs.pos]
  have hp : (B.child h).toFun pq (x, 0) ∈ (R.childDiscs h).stage pq :=
    (R.childDiscs h).mem_stage_iff.2
      (Or.inl ⟨x, (R.childDiscs h).collarPoint_mem_kept hd' _, rfl⟩)
  have he : R.childRim (pq, h) (alongCoord h z) ρ = ⟨_, hp⟩ :=
    Subtype.ext (TubedDiscs.coe_stageRim (T := R.childDiscs h) hd' _)
  have hl : (R.childDiscs h).stageLevel pq (R.childRim (pq, h) (alongCoord h z) ρ) = 0 :=
    TubedDiscs.stageLevel_stageRim (T := R.childDiscs h) hd _
  rw [rootMap_rootTorus hs pq hnear (by
    rw [squareNorm_sideFlip]; exact max_le (by rw [abs_of_nonneg hρ.1]; exact hρ.2.le) ht.le)]
  show (B.child h).stageNormal (R.child_mem h) pq
    (R.childRim (pq, h) (alongCoord h z) ρ, negRe (bandFibre (!h)
      ((R.childDiscs h).stageLevel pq (R.childRim (pq, h) (alongCoord h z) ρ)) _)) = _
  rw [hl, he, (B.child h).stageNormal_kept (R.child_mem h)
      ((R.childDiscs h).collarPoint_mem_kept hd' _)
      ((B.child h).tubeRadius_le_of_collar hfar) (hv.trans (by linarith [hs.le_child h, hs.pos])) hp,
    hs.collar_child h pq _ _ _ (by rw [abs_of_nonneg hρ.1]; exact hρ.2.le)
      (by
        simpa [negRe] using hs.norm_bandFibre_le ⟨le_rfl, zero_le_one⟩ hw)]
  have := B.root.socket_offInv pq h hz4 (⟨ρ, if h then t else -t⟩ : ℂ)
  cases h <;> simp [bandFibre_zero, negRe_re, negRe_im, sideFlip] at this ⊢ <;>
    rw [this] <;> congr 2 <;> apply Complex.ext <;> simp [negRe_re, negRe_im]

/-- **A cap is glued to its curve.** -/
theorem capMap_collarPoint (hs : R.IsSmall δ) (k : Σ c, B.ChildPair c × Bool) {z : ℂ}
    (hz : |acrossCoord k.2.2 z| < δ) {ρ t : ℝ} (hρ : ρ ∈ Ico 0 δ) (ht : |t| < δ) :
    R.capMap k (collarPoint (alongCoord k.2.2 z) ρ, ⟨acrossCoord k.2.2 z, t⟩) =
      R.childMap k.1 (R.childTorus k.1 k.2.1 z, sideFlip k.2.2 ⟨ρ, t⟩) := by
  obtain ⟨⟨pq, h⟩, j, h'⟩ := k
  simp only at hz ⊢
  obtain ⟨hz4, hnear⟩ := abs_across_lt_quarter hs hz
  have hw : squareNorm (⟨acrossCoord h' z, t⟩ : ℂ) < δ := max_lt hz ht
  have hl : collarLevel (B.capWidth h h') (collarPoint (alongCoord h' z) ρ) = 0 := by
    refine collarLevel_eq_zero (B.capWidth_pos h h') ?_
    rw [norm_collarPoint _ (by linarith [hρ.2, hs.le])]
    linarith [hρ.2, hs.le_width h h']
  rw [childMap_childTorus hs j hnear (by
    rw [squareNorm_sideFlip]; exact max_le (by rw [abs_of_nonneg hρ.1]; exact hρ.2.le) ht.le)]
  show (B.cap h h').toFun _ (_, bandFibre h' (collarLevel (B.capWidth h h') _) _) = _
  rw [hl, hs.collar_cap h h' _ _ _ _ (by rw [abs_of_nonneg hρ.1]; exact hρ.2.le)
    (hs.norm_bandFibre_le ⟨le_rfl, zero_le_one⟩ hw)]
  have := (B.child h).socket_offInv ⟨j.1, j.2.1⟩ h' hz4
    (⟨ρ, if h' then -t else t⟩ : ℂ)
  cases h'
  · simp [bandFibre_zero, sideFlip] at this ⊢
    rw [this]
  · simp [bandFibre_zero, sideFlip] at this ⊢
    rw [this]
    congr 2
    apply Complex.ext <;> simp

end Radii

end CappedBody

end DiscEmbedding
