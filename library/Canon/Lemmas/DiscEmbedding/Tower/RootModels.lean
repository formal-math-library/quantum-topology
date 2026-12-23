/-
The model of one first stage with halved children, embedded with linear readings.
-/
import Canon.Lemmas.DiscEmbedding.Tower.RootCollars

/-!
# The embedded model of a first stage

In a frame of a stage the stage model, pulled back by the shrink of the long handle, reads the rim
and the children with radially distorted fibres.  The rim gets a collar in the disc and each child,
being halved, leaves the annulus outside half of it to a collar of its socket; along these collars
the readings become linear.  So the long handle less the halved open children goes into any
neighbourhood of the stage, the rim onto the rim of the disc and each child onto the socket pushed
out by twice the thickness, and nothing else comes near them from outside.

The disc is taken continuous and one to one near its rim; a frame does not record this.

## Main results

* `DiscEmbedding.exists_rootModel`: the embedding.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

open StageEmbedding StageHandle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {n : ℕ} {D : ℂ × ℂ → M} {e : ℝ} {C : Fin n → Bool → ℂ × ℂ → M} {c : Bool → ℝ}
  {φ : Bool → ℝ → ℝ} {S : Set M} {N : M × ℂ → M} {κ η R T : ℝ} {Φ : ℂ × ℂ → M}

/-- What is used of the stage map of thickness `η` whose fibre sign opposes that of the frame. -/
structure IsRootStageMap (n : ℕ) (D : ℂ × ℂ → M) (e : ℝ) (C : Fin n → Bool → ℂ × ℂ → M)
    (κ η : ℝ) (Φ : ℂ × ℂ → M) : Prop where
  pos : 0 < η
  small : 4 * η ≤ κ
  lt_one : η < 1
  continuousOn : ContinuousOn Φ (stageRoom n)
  injOn : InjOn Φ (stageRoom n)
  rim_eq : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ ≤ 1 →
    Φ (a, b) = D ((1 - η : ℝ) • a, η • stageFibre (-1) b)
  child_eq : ∀ j ε s b, ‖b‖ ≤ 1 → Φ (child n (j, ε) (circlePoint s, b)) =
    C j ε (⟨s, η * (stageFibre e b).re⟩, ⟨η, η * (stageFibre e b).im⟩)
  socket_le : ∀ j ε, ∀ p : ℂ × ℂ, |p.1.im| ≤ κ → ‖p.2‖ ≤ κ → C j ε p ∈ Φ '' stageRoom n →
    p.2.re ≤ η
  rim_le : ∀ x v : ℂ, |‖x‖ - 1| ≤ κ → ‖v‖ ≤ κ → ∀ w ∈ stageRoom n, Φ w = D (x, v) →
    ‖x‖ ≤ 1 - η ∧ (‖x‖ = 1 - η → ‖w.1‖ = 1)

/-- A point of the model over the stage with its place in the manifold. -/
def roomPair (Φ : ℂ × ℂ → M) (R T : ℝ) (z : ℂ × ℂ) : (ℂ × ℂ) × M :=
  (z, Φ (handleShrink R T z))

/-- A point of the annulus of a child with its place in the collar of the socket. -/
def socketPair (C : Fin n → Bool → ℂ × ℂ → M) (e η R T : ℝ) (i : Fin n × Bool)
    (x : ℝ × ℝ × ℂ) : (ℂ × ℂ) × M :=
  (childCollar R i x, C i.1 i.2 (socketAnnulus η e R T x))

/-- A point of the ring with its place in the collar of the rim. -/
def rimPair (D : ℂ × ℂ → M) (η R T : ℝ) (x : ℂ × ℝ × ℂ) : (ℂ × ℂ) × M :=
  (rimRing x, D (rimAnnulus η R T x))

/-- The graph of the model. -/
def modelGraph (Φ D : ℂ × ℂ → M) (C : Fin n → Bool → ℂ × ℂ → M) (e η R T : ℝ) :
    Set ((ℂ × ℂ) × M) :=
  roomPair Φ R T '' shrunkRoom R T n ∪
    ((⋃ i, socketPair C e η R T i '' annulusBox T) ∪ rimPair D η R T '' rimBox T)

theorem rimAnnulus_mem (hR : 0 < R) (hT : R ≤ T) (hΦ : IsRootStageMap n D e C κ η Φ)
    {x : ℂ × ℝ × ℂ} (hx : x ∈ rimBox T) :
    |‖(rimAnnulus η R T x).1‖ - 1| ≤ κ ∧
      (1 - κ ≤ ‖(rimAnnulus η R T x).1‖ ∧ ‖(rimAnnulus η R T x).1‖ ≤ 1) ∧
      ‖(rimAnnulus η R T x).2‖ ≤ η ∧ ‖(rimAnnulus η R T x).1‖ = 1 - η + η * x.2.1 := by
  obtain ⟨h1, h2⟩ := norm_rimAnnulus hR hT hΦ.pos.le hΦ.lt_one.le
    (mem_sphere_zero_iff_norm.1 hx.1) hx.2.1 (mem_closedBall_zero_iff.1 hx.2.2)
  have h3 := mul_nonneg hΦ.pos.le hx.2.1.1
  have h4 := mul_le_of_le_one_right hΦ.pos.le hx.2.1.2
  refine ⟨?_, ⟨?_, ?_⟩, h2, h1⟩
  · rw [abs_le]
    constructor <;> linarith [hΦ.small, hΦ.pos]
  all_goals linarith [hΦ.small, hΦ.pos]

theorem socketAnnulus_mem (hF : IsStageFrame J D e C c φ S N κ) (hR : 0 < R) (hT : R ≤ T)
    (hΦ : IsRootStageMap n D e C κ η Φ) {x : ℝ × ℝ × ℂ} (hx : x ∈ annulusBox T) :
    |(socketAnnulus η e R T x).1.im| ≤ κ ∧ ‖(socketAnnulus η e R T x).2‖ ≤ κ := by
  obtain ⟨h1, h2⟩ := norm_socketAnnulus (η := η) hR hT hΦ.pos.le hF.abs_sign hx.2.1
    (mem_closedBall_zero_iff.1 hx.2.2)
  exact ⟨by linarith [hΦ.small, hΦ.pos], by linarith [hΦ.small, hΦ.pos]⟩

theorem isCompact_modelGraph [T2Space M] (hF : IsStageFrame J D e C c φ S N κ)
    (hDc : ContinuousOn (fun x => D (x, 0)) {x | 1 - κ ≤ ‖x‖ ∧ ‖x‖ ≤ 1}) (hR : 0 < R) (hT : R ≤ T)
    (hΦ : IsRootStageMap n D e C κ η Φ) : IsCompact (modelGraph Φ D C e η R T) := by
  have hκ := hΦ.small
  refine ((isCompact_shrunkRoom hR).image_of_continuousOn ?_).union
    ((isCompact_iUnion fun i => ?_).union ?_)
  · exact continuousOn_id.prodMk (hΦ.continuousOn.comp (continuous_handleShrink hR).continuousOn
      fun z hz => hz.2)
  · refine (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _)))
      |>.image_of_continuousOn ?_
    exact (continuousOn_childCollar hR).prodMk (((hF.crossing i.1).isTube i.2).contMDiff.continuous
      |>.comp (continuous_socketAnnulus hR)).continuousOn
  refine ((isCompact_sphere _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _)))
    |>.image_of_continuousOn ?_
  refine ((((continuous_const.add continuous_snd.fst).smul continuous_fst).prodMk
    continuous_snd.snd).continuousOn).prodMk ?_
  have hr := continuous_rimAnnulus (η := η) (T := T) hR
  have hflip : Continuous fun v : ℂ => (⟨v.re, e * v.im⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hn : ∀ x ∈ rimBox T,
      ‖(⟨(rimAnnulus η R T x).2.re, e * (rimAnnulus η R T x).2.im⟩ : ℂ)‖ ≤ κ := fun x hx => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [abs_mul, hF.abs_sign, one_mul]
    linarith [Complex.abs_re_le_norm (rimAnnulus η R T x).2, hΦ.pos,
      Complex.abs_im_le_norm (rimAnnulus η R T x).2, (rimAnnulus_mem hR hT hΦ hx).2.2.1]
  -- the disc near the rim is read in the neighbourhood of the stage
  refine ((hF.continuousOn.comp (f := fun x : ℂ × ℝ × ℂ =>
    (D ((rimAnnulus η R T x).1, 0),
      (⟨(rimAnnulus η R T x).2.re, e * (rimAnnulus η R T x).2.im⟩ : ℂ))) ?_ ?_).congr ?_)
  · exact (hDc.comp hr.fst.continuousOn fun x hx => (rimAnnulus_mem hR hT hΦ hx).2.1).prodMk
      (hflip.comp hr.snd).continuousOn
  · intro x hx
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := rimAnnulus_mem hR hT hΦ hx
    exact ⟨(hF.rim_eq _ h1 h2).1, mem_closedBall_zero_iff.2 (hn x hx)⟩
  · intro x hx
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := rimAnnulus_mem hR hT hΦ hx
    show D (rimAnnulus η R T x) = N _
    rw [(hF.rim_eq _ h1 h2).2 _ (hn x hx)]
    refine congrArg D (Prod.ext rfl (Complex.ext rfl ?_))
    show _ = e * (e * _)
    rw [← mul_assoc, ← abs_mul_abs_self e, hF.abs_sign, one_mul, one_mul]

theorem socketPair_zero (hR : 0 < R) (hT : R ≤ T) (hΦ : IsRootStageMap n D e C κ η Φ)
    {i : Fin n × Bool} {x : ℝ × ℝ × ℂ} (hx : x ∈ annulusBox T) (hl : x.2.1 = 0) :
    childCollar R i x ∈ shrunkRoom R T n ∧
      roomPair Φ R T (childCollar R i x) = socketPair C e η R T i x := by
  obtain ⟨he, -, h4⟩ := handleShrink_childCollar (i := i) hR hT hx
  refine ⟨(childCollar_mem_shrunkRoom_iff hR hT hx).2 hl, Prod.ext rfl ?_⟩
  show Φ (handleShrink R T (childCollar R i x)) = C i.1 i.2 _
  rw [he, show handleShrink R T (childAnnulus x) =
      (circlePoint x.1, handleShrinkFactor R T ‖x.2.2‖ • x.2.2) by
    simp [handleShrink, childAnnulus, hl],
    hΦ.child_eq i.1 i.2 x.1 _ (by simpa [handleShrink, childAnnulus] using h4)]
  refine congrArg (C i.1 i.2) ?_
  simp [socketAnnulus, socketAnnulusFibre, hl, shrinkBlend_zero]

theorem rimPair_zero (hR : 0 < R) (hT : R ≤ T) (hΦ : IsRootStageMap n D e C κ η Φ)
    {x : ℂ × ℝ × ℂ} (hx : x ∈ rimBox T) (hl : x.2.1 = 0) :
    rimRing x ∈ shrunkRoom R T n ∧ roomPair Φ R T (rimRing x) = rimPair D η R T x := by
  have ha := mem_sphere_zero_iff_norm.1 hx.1
  have hb := mem_closedBall_zero_iff.1 hx.2.2
  obtain ⟨-, h4⟩ := handle_bound (mapsTo_handleShrink (z := (x.1, x.2.2)) hR hT ha.le hb)
  refine ⟨(rimRing_mem_shrunkRoom_iff hR hT hx).2 hl, Prod.ext rfl ?_⟩
  show Φ (handleShrink R T (rimRing x)) = D _
  rw [show rimRing x = (x.1, x.2.2) by simp [rimRing, hl], handleShrink,
    hΦ.rim_eq _ _ ha (by simpa [handleShrink] using h4)]
  refine congrArg D (Prod.ext (by simp [rimAnnulus, hl]) ?_)
  simp only [rimAnnulus, hl, shrinkBlend_zero]
  rw [zero_sub, circlePoint_neg_quarter]
  refine congrArg (η • ·) (Complex.ext ?_ ?_) <;> simp [stageFibre]

/-- Both projections of the graph are one to one. -/
theorem modelGraph_fst_iff_snd (hF : IsStageFrame J D e C c φ S N κ)
    (hDi : InjOn (fun x => D (x, 0)) {x | 1 - κ ≤ ‖x‖ ∧ ‖x‖ ≤ 1}) (hR : 0 < R) (hT : R ≤ T)
    (hΦ : IsRootStageMap n D e C κ η Φ) {a₀ : ℝ} (ha₁ : a₀ < 1)
    (hbound : ∀ i, ∀ u : ℂ × ℂ, ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 → ‖(child n i u).1‖ ≤ a₀) :
    ∀ y ∈ modelGraph Φ D C e η R T, ∀ y' ∈ modelGraph Φ D C e η R T,
      (y.1 = y'.1 ↔ y.2 = y'.2) := by
  have hκ := hΦ.small
  have hη := hΦ.pos
  have hff : ∀ z ∈ shrunkRoom R T n, ∀ z' ∈ shrunkRoom R T n,
      ((roomPair Φ R T z).1 = (roomPair Φ R T z').1 ↔
        (roomPair Φ R T z).2 = (roomPair Φ R T z').2) :=
    fun z hz z' hz' => ⟨fun (he : z = z') => by rw [he], fun he =>
      injective_handleShrink hR hT (hΦ.injOn hz.2 hz'.2 he)⟩
  have hfg : ∀ z ∈ shrunkRoom R T n, ∀ i, ∀ x ∈ annulusBox T,
      ((roomPair Φ R T z).1 = (socketPair C e η R T i x).1 ↔
        (roomPair Φ R T z).2 = (socketPair C e η R T i x).2) := by
    intro z hz i x hx
    constructor
    · intro (he : z = childCollar R i x)
      subst he
      exact congrArg Prod.snd
        (socketPair_zero hR hT hΦ hx ((childCollar_mem_shrunkRoom_iff hR hT hx).1 hz)).2
    · intro he
      obtain ⟨h1, h2⟩ := socketAnnulus_mem hF hR hT hΦ hx
      have hle := hΦ.socket_le i.1 i.2 _ h1 h2 ⟨_, hz.2, he⟩
      change η * (1 + x.2.1) ≤ η at hle
      have hl : x.2.1 = 0 := le_antisymm (le_of_mul_le_mul_left (a := η) (by linarith) hη) hx.2.1.1
      obtain ⟨hm, h5⟩ := socketPair_zero (i := i) hR hT hΦ hx hl
      exact (hff z hz _ hm).2 (he.trans (congrArg Prod.snd h5).symm)
  have hfh : ∀ z ∈ shrunkRoom R T n, ∀ x ∈ rimBox T,
      ((roomPair Φ R T z).1 = (rimPair D η R T x).1 ↔
        (roomPair Φ R T z).2 = (rimPair D η R T x).2) := by
    intro z hz x hx
    constructor
    · intro (he : z = rimRing x)
      subst he
      exact congrArg Prod.snd
        (rimPair_zero hR hT hΦ hx ((rimRing_mem_shrunkRoom_iff hR hT hx).1 hz)).2
    · intro he
      obtain ⟨h1, -, h2, h3⟩ := rimAnnulus_mem hR hT hΦ hx
      obtain ⟨hle, -⟩ := hΦ.rim_le _ _ h1 (h2.trans (by linarith)) _ hz.2 he
      have hl : x.2.1 = 0 := le_antisymm (le_of_mul_le_mul_left (a := η) (by linarith) hη) hx.2.1.1
      obtain ⟨hm, h5⟩ := rimPair_zero hR hT hΦ hx hl
      exact (hff z hz _ hm).2 (he.trans (congrArg Prod.snd h5).symm)
  have hgh : ∀ i, ∀ x ∈ annulusBox T, ∀ x' ∈ rimBox T,
      (socketPair C e η R T i x).1 ≠ (rimPair D η R T x').1 ∧
        (socketPair C e η R T i x).2 ≠ (rimPair D η R T x').2 := by
    intro i x hx x' hx'
    refine ⟨fun he => ?_, ?_⟩
    · have := norm_childCollar_fst_le (i := i) hR hT hbound hx
      change childCollar R i x = rimRing x' at he
      rw [he] at this
      linarith [(norm_rimRing hx').2, hx'.2.1.1]
    · obtain ⟨h1, h2⟩ := socketAnnulus_mem hF hR hT hΦ hx
      obtain ⟨h3, -, h4, -⟩ := rimAnnulus_mem hR hT hΦ hx'
      exact hF.rimAnnulus_ne_socket h1 h2 h3 (h4.trans (by linarith))
  rintro _ (⟨z, hz, rfl⟩ | hy | ⟨x, hx, rfl⟩) _ (⟨z', hz', rfl⟩ | hy' | ⟨x', hx', rfl⟩)
  · exact hff z hz z' hz'
  · obtain ⟨i', x', hx', rfl⟩ := mem_iUnion.1 hy'
    exact hfg z hz i' x' hx'
  · exact hfh z hz x' hx'
  · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    exact eq_comm.trans ((hfg z' hz' i x hx).trans eq_comm)
  · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨i', x', hx', rfl⟩ := mem_iUnion.1 hy'
    exact (childCollar_eq_iff hR hT hx hx').trans
      (hF.socketAnnulus_eq_iff hR hT hη (by linarith) hx hx').symm
  · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    exact iff_of_false (hgh i x hx x' hx').1 (hgh i x hx x' hx').2
  · exact eq_comm.trans ((hfh z' hz' x hx).trans eq_comm)
  · obtain ⟨i', x', hx', rfl⟩ := mem_iUnion.1 hy'
    exact iff_of_false (hgh i' x' hx' x hx).1.symm (hgh i' x' hx' x hx).2.symm
  · exact (rimRing_injOn.eq_iff hx hx').trans
      (hF.rimAnnulus_eq_iff hDi hR hT hη (by linarith) hΦ.lt_one hx hx').symm

/-- **The embedded model of a first stage with halved children.** -/
theorem exists_rootModel [T2Space M] [IsManifold J ∞ M] (hF : IsStageFrame J D e C c φ S N κ)
    (hDc : ContinuousOn (fun x => D (x, 0)) {x | 1 - κ ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
    (hDi : InjOn (fun x => D (x, 0)) {x | 1 - κ ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
    {U : Set M} (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ η₁ > 0, η₁ ≤ topRadius [] * κ ∧ ∀ η, 0 < η → η ≤ η₁ →
      ∀ (L : Bool → ℝ → ℝ) (β : Fin n → ℝ × ℝ × ℝ → M) (θ : ℂ → M),
      (∀ ε, IsTurn (c ε) (φ ε) η (L ε)) →
      (∀ j, ContinuousOn (β j) SaddleBlock.surface ∧ InjOn (β j) SaddleBlock.surface ∧
        ∀ ε t y, |y| ≤ 1 → β j (bandPoint L ε t y) = C j ε (⟨t, holeLevel ε * (η * y)⟩, 0)) →
      IsPlanarMap D S κ η β θ →
      ∃ ψ : ℂ × ℂ → M,
        ContinuousOn ψ (blockDom (cellRadius []) (topRadius []) (rootHandle n)) ∧
        InjOn ψ (blockDom (cellRadius []) (topRadius []) (rootHandle n)) ∧
        MapsTo ψ (blockDom (cellRadius []) (topRadius []) (rootHandle n)) U ∧
        (∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ ≤ topRadius [] →
          ψ (a, b) = D (a, (η / topRadius []) • b)) ∧
        (∀ (i : Fin n × Bool) (s : ℝ) (w : ℂ), ‖w‖ ≤ topRadius [] →
          ψ (longMap (cellRadius []) (rootHandle n i) (edgePoint s w)) =
            stateCollar (shiftCircle (C i.1 i.2) (2 * η)) (η / topRadius []) s 0
              (stageFibre e w)) ∧
        (∀ j ε, ∀ p : ℂ × ℂ, |p.1.im| ≤ κ → ‖p.2‖ ≤ κ →
          C j ε p ∈ ψ '' blockDom (cellRadius []) (topRadius []) (rootHandle n) →
          p.2.re ≤ 2 * η) ∧
        ∀ x v : ℂ, |‖x‖ - 1| ≤ κ → ‖v‖ ≤ κ →
          ∀ z ∈ blockDom (cellRadius []) (topRadius []) (rootHandle n), ψ z = D (x, v) →
            ‖x‖ ≤ 1 ∧ (‖x‖ = 1 → ‖z.1‖ = 1) := by
  set R := cellRadius []
  set T := topRadius []
  have hR : 0 < R := cellRadius_pos []
  have hT : R ≤ T := (cellRadius_lt_topRadius []).le
  have hT0 : 0 < T := hR.trans_le hT
  have he2 : e * e = 1 := by rw [← abs_mul_abs_self, hF.abs_sign, one_mul]
  obtain ⟨η₀, hη₀, -, hmodel⟩ := exists_stageMap hF hU hSU (μ := -e)
    (by rw [abs_neg, hF.abs_sign])
  obtain ⟨δ, hδ, hNU, hCU⟩ := exists_thinImage hF hU hSU
  refine ⟨min η₀ (min (min κ δ / 4) (min (T * κ) (1 / 2))),
    lt_min hη₀ (lt_min (div_pos (lt_min hF.pos hδ) (by norm_num))
      (lt_min (mul_pos hT0 hF.pos) (by norm_num))),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    fun η hη hη₁ L β θ hL hβ hθ => ?_⟩
  simp only [le_min_iff] at hη₁
  obtain ⟨hη₁, hηm, -, hη2⟩ := hη₁
  have hηκ : 4 * η ≤ κ := by linarith [min_le_left κ δ]
  have hηδ : 4 * η ≤ δ := by linarith [min_le_right κ δ]
  obtain ⟨Φ, hΦc, hΦi, hΦU, hΦrim, hΦch, hΦsock, hΦrimx, -⟩ :=
    hmodel η hη hη₁ L β θ η hL hβ hη.le (by linarith) hθ
  simp only [mul_neg, he2] at hΦrim
  simp only [neg_neg] at hΦch
  have hΦ : IsRootStageMap n D e C κ η Φ :=
    ⟨hη, hηκ, by linarith, hΦc, hΦi, hΦrim, hΦch, hΦsock, hΦrimx⟩
  obtain ⟨a₀, ⟨ha₀, ha₁⟩, hbound⟩ := exists_norm_child_fst_le n
  have hall := modelGraph_fst_iff_snd hF hDi hR hT hΦ ha₁ hbound
  have : Nonempty M := ⟨θ 1⟩
  obtain ⟨Ψ, hΨc, hΨb, hΨv⟩ := exists_bijOn_of_graph (isCompact_modelGraph hF hDc hR hT hΦ)
    (fun y hy y' hy' he => Prod.ext he ((hall y hy y' hy').1 he))
    (fun y hy y' hy' he => Prod.ext ((hall y hy y' hy').2 he) he)
  set G := modelGraph Φ D C e η R T
  -- the stretched model lies in the domain of the glued map
  let σ : ℂ × ℂ → ℂ × ℂ := fun z => (rimStretch a₀ z.1, z.2)
  have hσ : ∀ z ∈ blockDom R T (rootHandle n), σ z ∈ Prod.fst '' G := fun z hz => by
    rcases rimStretch_mem_parts hR hT ha₀ ha₁ hbound hz with h | ⟨i, x, hx, h⟩ | ⟨x, hx, h⟩
    · exact ⟨_, Or.inl ⟨_, h, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr (Or.inl (mem_iUnion.2 ⟨i, x, hx, rfl⟩)), h⟩
    · exact ⟨_, Or.inr (Or.inr ⟨x, hx, rfl⟩), h⟩
  -- every value is that of a point of the graph
  have hval : ∀ z ∈ blockDom R T (rootHandle n), ∃ y ∈ G, y.1 = σ z ∧ Ψ (σ z) = y.2 :=
    fun z hz => by
      obtain ⟨y, hy, hye⟩ := hσ z hz
      exact ⟨y, hy, hye, hye ▸ hΨv y hy⟩
  refine ⟨Ψ ∘ σ, hΨc.comp
      (((continuous_rimStretch ha₀ ha₁).comp continuous_fst).prodMk
        continuous_snd).continuousOn hσ,
    fun z hz z' hz' he => ?_, fun z hz => ?_, fun a b ha hb => ?_, fun i s w hw => ?_,
    fun j ε p hp1 hp2 hm => ?_, fun x v hx hv z hz he => ?_⟩
  · have h1 := hΨb.injOn (hσ z hz) (hσ z' hz') he
    simp only [σ, Prod.mk.injEq] at h1
    exact Prod.ext (rimStretch_injective ha₀ ha₁ h1.1) h1.2
  · obtain ⟨y, hy, -, hye⟩ := hval z hz
    show Ψ (σ z) ∈ U
    rw [hye]
    rcases hy with ⟨w, hw, rfl⟩ | hy | ⟨x, hx, rfl⟩
    · exact hΦU hw.2
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨h1, h2⟩ := norm_socketAnnulus (η := η) hR hT hη.le hF.abs_sign hx.2.1
        (mem_closedBall_zero_iff.1 hx.2.2)
      exact hCU i.1 i.2 _ (by linarith) (by linarith)
    · obtain ⟨-, ⟨h1, h1'⟩, h2, -⟩ := rimAnnulus_mem hR hT hΦ hx
      show D (rimAnnulus η R T x) ∈ U
      set p := rimAnnulus η R T x
      obtain ⟨hS, hN⟩ := hF.rim_eq p.1 h1 h1'
      have hv : ‖(⟨p.2.re, e * p.2.im⟩ : ℂ)‖ ≤ 2 * η := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [abs_mul, hF.abs_sign, one_mul]
        linarith [Complex.abs_re_le_norm p.2, Complex.abs_im_le_norm p.2]
      have := hNU _ hS _ (hv.trans (by linarith)) (hv.trans (by linarith))
      rw [hN _ (hv.trans (by linarith))] at this
      simpa [← mul_assoc, he2] using this
  · -- the rim
    have hst : rimStretch a₀ a = (2 : ℝ) • a := by
      rw [rimStretch, ha, max_eq_right (sub_nonneg.2 ha₁.le), max_eq_right ha₁.le, mul_one,
        div_self (sub_pos.2 ha₁).ne']
      norm_num
    have hx : (a, (1 : ℝ), b) ∈ rimBox T :=
      ⟨mem_sphere_zero_iff_norm.2 ha, ⟨zero_le_one, le_rfl⟩, mem_closedBall_zero_iff.2 hb⟩
    show Ψ (σ (a, b)) = _
    rw [show σ (a, b) = (rimPair D η R T (a, 1, b)).1 from
        Prod.ext (hst.trans (by norm_num [rimPair, rimRing])) rfl,
      hΨv _ (Or.inr (Or.inr ⟨_, hx, rfl⟩))]
    refine congrArg D (Prod.ext (by simp [rimAnnulus]) ?_)
    simp [rimAnnulus, shrinkBlend_one, circlePoint, div_eq_mul_inv, mul_assoc]
  · -- the children
    have hx : (Int.fract s, (1 : ℝ), w) ∈ annulusBox T :=
      ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ⟨zero_le_one, le_rfl⟩,
        mem_closedBall_zero_iff.2 hw⟩
    have hcp : circlePoint (Int.fract s) = circlePoint s :=
      circlePoint_eq_circlePoint_iff.2 ⟨⌊s⌋, Int.self_sub_fract s⟩
    have hg1 : childCollar R i (Int.fract s, 1, w) =
        longMap R (rootHandle n i) (edgePoint s w) := by
      rw [longMap_rootHandle hR hT i (z := edgePoint s w) (norm_circlePoint s).le hw]
      refine congrArg (longMap R (child n i)) (Prod.ext ?_ rfl)
      show (1 - 1 / 2 : ℝ) • circlePoint (Int.fract s) = (1 / 2 : ℝ) • circlePoint s
      rw [hcp]
      norm_num
    show Ψ (σ (longMap R (rootHandle n i) (edgePoint s w))) = _
    rw [show σ (longMap R (rootHandle n i) (edgePoint s w)) =
        (socketPair C e η R T i (Int.fract s, 1, w)).1 from by
          rw [← hg1]
          exact Prod.ext (rimStretch_of_le (norm_childCollar_fst_le hR hT hbound hx)) rfl,
      hΨv _ (Or.inr (Or.inl (mem_iUnion.2 ⟨i, _, hx, rfl⟩)))]
    show C i.1 i.2 _ = C i.1 i.2 _
    refine (((hF.crossing i.1).isTube i.2).eq_iff _ _).2 ⟨?_, ?_⟩
    · apply Complex.ext <;>
        simp [socketAnnulus, socketAnnulusFibre, shrinkBlend_one, stageFibre] <;> ring
    · refine AddSubgroup.mem_zmultiples_iff.2 ⟨⌊s⌋, ?_⟩
      apply Complex.ext <;>
        simp [socketAnnulus, socketAnnulusFibre, shrinkBlend_one, stageFibre]
      ring
  · -- nothing crosses the sockets
    obtain ⟨z, hz, he⟩ := hm
    obtain ⟨y, hy, -, hye⟩ := hval z hz
    change Ψ (σ z) = _ at he
    rw [hye] at he
    rcases hy with ⟨w, hw, rfl⟩ | hy | ⟨x, hx, rfl⟩
    · exact (hΦsock j ε p hp1 hp2 ⟨_, hw.2, he⟩).trans (by linarith)
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨h1, h2⟩ := socketAnnulus_mem hF hR hT hΦ hx
      obtain ⟨-, hsame, hdiff⟩ := hF.socket_cases h1 h2 hp1 hp2 he
      by_cases hεε : i.2 = ε
      · rw [← (hsame hεε).1]
        show η * (1 + x.2.1) ≤ 2 * η
        nlinarith [hx.2.1.2]
      · have hd := hdiff hεε
        change η * (1 + x.2.1) = -p.2.re at hd
        nlinarith [hx.2.1.1]
    · obtain ⟨h1, -, h2, -⟩ := rimAnnulus_mem hR hT hΦ hx
      exact absurd he.symm (hF.rimAnnulus_ne_socket hp1 hp2 h1 (h2.trans (by linarith)))
  · -- nothing crosses the rim
    obtain ⟨y, hy, hy1, hye⟩ := hval z hz
    change Ψ (σ z) = _ at he
    rw [hye] at he
    rcases hy with ⟨w, hw, rfl⟩ | hy | ⟨x', hx', rfl⟩
    · obtain ⟨h1, -⟩ := hΦrimx x v hx hv _ hw.2 he
      exact ⟨by linarith, fun h2 => absurd h2 (by linarith)⟩
    · obtain ⟨i, x', hx', rfl⟩ := mem_iUnion.1 hy
      obtain ⟨h1, h2⟩ := socketAnnulus_mem hF hR hT hΦ hx'
      exact absurd he (hF.rimAnnulus_ne_socket h1 h2 hx hv)
    · obtain ⟨-, h0, h2, h1⟩ := rimAnnulus_mem hR hT hΦ hx'
      obtain ⟨hxx, -⟩ := hF.rim_injective hDi hx hv h0 (h2.trans (by linarith)) he.symm
      refine ⟨hxx ▸ h0.2, fun hx1 => ?_⟩
      rw [hxx, h1] at hx1
      have hl : x'.2.1 = 1 := mul_left_cancel₀ hη.ne' (by linarith)
      have h2' : ‖rimStretch a₀ z.1‖ = 2 := by
        rw [← show (rimRing x').1 = rimStretch a₀ z.1 from congrArg Prod.fst hy1,
          (norm_rimRing hx').2, hl]
        norm_num
      rw [norm_rimStretch ha₀ ha₁] at h2'
      refine le_antisymm hz.1.1 ?_
      by_contra hlt
      have : max 0 (‖z.1‖ - a₀) / (1 - a₀) ≤ 1 := by
        rw [div_le_one (sub_pos.2 ha₁)]
        exact max_le (by linarith) (by linarith)
      linarith

end DiscEmbedding
