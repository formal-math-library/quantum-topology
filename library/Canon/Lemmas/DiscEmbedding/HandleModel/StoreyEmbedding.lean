/-
Trees of stage models along a storey.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCollar
import Canon.Lemmas.DiscEmbedding.Grope.StoreyTrim
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Frame
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Transport
import Canon.Lemmas.DiscEmbedding.HandleModel.StageModels

/-!
# Storeys as trees of stage models

Models in thin neighbourhoods of a compact set on framed circles are read on the circles at a
level along the positive ray and lie off what is below that level near the circles; their low parts
cover the compact set above that level up to what the leaves take over. If the stages
of a storey have thin models whose children are read on the sockets, and the caps thin models
together with what stands on them, then so has the storey: the sub-storeys meet the stages and
each other only in the sockets, where the levels keep the models apart.

## Main definitions

* `DiscEmbedding.socketReading`, `DiscEmbedding.lowBox`: the levels along a framed circle.
* `DiscEmbedding.HasThinModels`, `DiscEmbedding.HasChildModels`, `DiscEmbedding.HasStageMaps`:
  thin models.

## Main results

* `DiscEmbedding.IsStorey.hasThinModels`: storeys have thin models.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open BingWhitehead (StageKind)
open StageEmbedding (stageFibre)

/-- Two compact sets have neighbourhoods meeting only in a given neighbourhood of their common
part. -/
theorem exists_nhds_inter_subset {Y : Type*} [TopologicalSpace Y] [T2Space Y] {K L O : Set Y}
    (hK : IsCompact K) (hL : IsCompact L) (hO : IsOpen O) (h : K ∩ L ⊆ O) :
    ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ U ∩ V ⊆ O := by
  obtain ⟨U, V, hU, hV, hKU, hLV, hd⟩ := SeparatedNhds.of_isCompact_isCompact (hK.diff hO) hL
    (disjoint_left.2 fun _ hy hy' => hy.2 (h ⟨hy.1, hy'⟩))
  refine ⟨U ∪ O, V, hU.union hO, hV, fun y hy => ?_, hLV, ?_⟩
  · by_cases hy' : y ∈ O
    · exact Or.inr hy'
    · exact Or.inl (hKU ⟨hy, hy'⟩)
  · rintro y ⟨hy | hy, hy'⟩
    exacts [absurd hy' (disjoint_left.1 hd hy), hy]

/-- Finitely many compact sets which are apart have disjoint neighbourhoods. -/
theorem exists_pairwise_disjoint_nhds {Y ι : Type*} [TopologicalSpace Y] [T2Space Y] [Finite ι]
    {K : ι → Set Y} (hK : ∀ k, IsCompact (K k)) (hKd : Pairwise (Disjoint on K)) :
    ∃ O : ι → Set Y, (∀ k, IsOpen (O k) ∧ K k ⊆ O k) ∧ Pairwise (Disjoint on O) := by
  choose A B hA hB hKA hKB hAB using fun k l (hkl : k ≠ l) =>
    SeparatedNhds.of_isCompact_isCompact (hK k) (hK l) (hKd hkl)
  refine ⟨fun k => ⋂ l : {l // k ≠ l}, A k l l.2 ∩ B l k l.2.symm, fun k =>
    ⟨isOpen_iInter_of_finite fun l => (hA k l l.2).inter (hB l k l.2.symm),
      subset_iInter fun l => subset_inter (hKA k l l.2) (hKB l k l.2.symm)⟩, fun k l hkl => ?_⟩
  exact (hAB k l hkl).mono ((iInter_subset _ ⟨l, hkl⟩).trans inter_subset_left)
    ((iInter_subset _ ⟨k, hkl.symm⟩).trans inter_subset_right)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The reading of a framed circle at level `σ`, of scale `η` and sense `ν`. -/
def socketReading (C : ℂ × ℂ → M) (η σ ν : ℝ) (z : ℂ × ℂ) : M :=
  C (⟨z.1.arg / (2 * Real.pi), η * (stageFibre ν z.2).re⟩, ⟨σ, η * (stageFibre ν z.2).im⟩)

/-- The thin tube of a framed circle. -/
def tubeBox (C : ℂ × ℂ → M) (κ : ℝ) : Set M := C '' {p | |p.1.im| ≤ κ ∧ ‖p.2‖ ≤ κ}

/-- The part of the thin tube up to a level along the positive ray. -/
def lowBox (C : ℂ × ℂ → M) (κ σ : ℝ) : Set M :=
  C '' {p | |p.1.im| ≤ κ ∧ ‖p.2‖ ≤ κ ∧ p.2.re ≤ σ}

omit [TopologicalSpace M] in
theorem lowBox_subset_tubeBox (C : ℂ × ℂ → M) (κ σ : ℝ) : lowBox C κ σ ⊆ tubeBox C κ :=
  image_mono fun _ hp => ⟨hp.1, hp.2.1⟩

omit [TopologicalSpace M] in
theorem tubeBox_mono (C : ℂ × ℂ → M) {κ κ' : ℝ} (h : κ ≤ κ') : tubeBox C κ ⊆ tubeBox C κ' :=
  image_mono fun _ hp => ⟨hp.1.trans h, hp.2.trans h⟩

omit [TopologicalSpace M] in
/-- The edge read at a level up to `η` lies in the thin tube up to that level. -/
theorem socketReading_mem_lowBox (C : ℂ × ℂ → M) {κ η σ ν : ℝ} (hσ : σ ∈ Icc 0 (2 * η))
    (hκ : 3 * η ≤ κ) (hν : |ν| = 1) {z : ℂ × ℂ} (hz : z ∈ handleEdge) :
    socketReading C η σ ν z ∈ lowBox C κ σ := by
  obtain ⟨hσ0, hσ1⟩ := hσ
  have hη : 0 ≤ η := by linarith
  have hb := (handle_bound hz.1).2
  have h1 : |η * (stageFibre ν z.2).re| ≤ η := by
    rw [abs_mul, abs_of_nonneg hη]
    exact mul_le_of_le_one_right hη ((Complex.abs_im_le_norm z.2).trans hb)
  have h2 : |η * (stageFibre ν z.2).im| ≤ η := by
    rw [abs_mul, abs_of_nonneg hη]
    refine mul_le_of_le_one_right hη ?_
    show |ν * z.2.re| ≤ 1
    rw [abs_mul, hν, one_mul]
    exact (Complex.abs_re_le_norm z.2).trans hb
  refine ⟨_, ⟨h1.trans (by linarith), ?_, le_refl σ⟩, rfl⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [abs_of_nonneg hσ0]
  linarith

/-- The core of a framed circle is compact. -/
theorem IsTube.isCompact_core {C : ℂ × ℂ → M} (h : IsTube J circlePeriods C) :
    IsCompact (range fun s : ℝ => C ((s : ℂ), 0)) := by
  convert h.isCompact_image_box 0 using 1
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨((s : ℂ), 0), ⟨by simp, by simp⟩, rfl⟩
  · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    refine ⟨z.re, ?_⟩
    show C ((z.re : ℂ), 0) = C (z, w)
    rw [show w = 0 from norm_le_zero_iff.1 hw,
      show z = (z.re : ℂ) from Complex.ext rfl (abs_nonpos_iff.1 hz)]
    simp

/-- A tube takes open sets to open sets. -/
theorem IsTube.isOpen_image [CompleteSpace EM] [IsManifold J ∞ M] {Λ : AddSubgroup ℂ}
    {C : ℂ × ℂ → M} (h : IsTube J Λ C) {O : Set (ℂ × ℂ)} (hO : IsOpen O) : IsOpen (C '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Φ, hpΦ, hΦ⟩ := (h.isLocalDiffeomorphAt p)
  exact Filter.mem_of_superset
    ((Φ.toOpenPartialHomeomorph.isOpen_image_source_inter hO).mem_nhds
      ⟨p, ⟨hpΦ, hp⟩, (hΦ hpΦ).symm⟩)
    (by rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩; exact ⟨q, hq', hΦ hq⟩)

/-- The thin tubes of two disjoint framed circles are disjoint. -/
theorem exists_disjoint_tubeBox [T2Space M] {C C' : ℂ × ℂ → M} (hC : IsTube J circlePeriods C)
    (hC' : IsTube J circlePeriods C') (h : ∀ s t : ℝ, C ((s : ℂ), 0) ≠ C' ((t : ℂ), 0)) :
    ∃ κ₀ > (0 : ℝ), Disjoint (tubeBox C κ₀) (tubeBox C' κ₀) := by
  obtain ⟨U, V, hU, hV, hCU, hCV, hd⟩ :=
    SeparatedNhds.of_isCompact_isCompact hC.isCompact_core hC'.isCompact_core
    (disjoint_left.2 fun y ⟨s, hs⟩ ⟨t, ht⟩ => h s t (hs.trans ht.symm))
  obtain ⟨δ, hδ, hin⟩ := hC.exists_circle_mem hU fun s => hCU ⟨s, rfl⟩
  obtain ⟨δ', hδ', hin'⟩ := hC'.exists_circle_mem hV fun s => hCV ⟨s, rfl⟩
  refine ⟨min δ δ' / 2, half_pos (lt_min hδ hδ'), hd.mono ?_ ?_⟩
  · rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    exact hin p.1 p.2 (by linarith [min_le_left δ δ']) (by linarith [min_le_left δ δ'])
  · rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    exact hin' p.1 p.2 (by linarith [min_le_right δ δ']) (by linarith [min_le_right δ δ'])

/-- A thin tube misses a closed set off its circle. -/
theorem exists_disjoint_tubeBox_of_isClosed {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C)
    {K : Set M} (hK : IsClosed K) (h : ∀ s : ℝ, C ((s : ℂ), 0) ∉ K) :
    ∃ κ₀ > (0 : ℝ), Disjoint (tubeBox C κ₀) K := by
  obtain ⟨δ, hδ, hin⟩ := hC.exists_circle_mem hK.isOpen_compl h
  refine ⟨δ / 2, half_pos hδ, disjoint_left.2 ?_⟩
  rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
  exact hin p.1 p.2 (by linarith) (by linarith)

/-- On the framed circles `C` trees of kinds `L` have models as thin about `K` as wished, read
on the circles at any small level and off what is below, with what is above in `K` to be
covered. -/
def HasThinModels (End : LeafCondition M) (L : List StageKind)
    {ι : Type} (C : ι → ℂ × ℂ → M) (K : Set M) : Prop :=
  ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ W : Set M, IsOpen W → K ⊆ W →
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀, ∀ σ ∈ Icc 0 (2 * η), ∀ ν : ι → ℝ, (∀ k, |ν k| = 1) →
      HasStageModels End L ι (fun k => socketReading (C k) η σ (ν k))
        (W \ ⋃ k, lowBox (C k) κ σ) (K \ ⋃ k, lowBox (C k) κ σ)

/-- The framed circles `C` have thin models of a stage of kind `K`, children as `shape` says, read
on the circles `sock` at the level of the thickness, above which the models do not reach there;
their low parts cover `A` above the level and the rays of `sock` up to the thickness. -/
def HasChildModels (K : StageKind) {ι κ' : Type}
    (shape : (κ' → ι) → (κ' → ℂ × ℂ → ℂ × ℂ) → Prop) (C : ι → ℂ × ℂ → M)
    (sock : κ' → ℂ × ℂ → M) (A : Set M) : Prop :=
  ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ U : Set M, IsOpen U → A ⊆ U →
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀, ∀ σ ∈ Icc 0 (2 * η), ∀ ν : ι → ℝ, (∀ k, |ν k| = 1) →
      ∃ (S : StageModels κ' (fun k => socketReading (C k) η σ (ν k))
          (U \ ⋃ k, lowBox (C k) κ σ)) (ν' : κ' → ℝ),
        (∀ c, |ν' c| = 1) ∧
        shape S.parent S.child ∧
        (∀ c, K.Allows (S.back c) ∧ ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖(S.child c z).1‖ < 1) ∧
        (∀ c, EqOn (S.attach c) (socketReading (sock c) η η (ν' c)) handleEdge) ∧
        (∀ (k : ι) (c : κ'),
          S.map k '' (handleModel (S.family k) ∩ {z | ‖z.1‖ < 1}) ∩
          tubeBox (sock c) κ ⊆ lowBox (sock c) κ η) ∧
        (A \ ⋃ k, lowBox (C k) κ σ) ⊆ S.lowImage ∧
        ∀ (c : κ') (t : ℝ), ∀ ρ ∈ Icc 0 η, sock c ((t : ℂ), (ρ : ℂ)) ∈ S.lowImage

/-- Stages on the framed circles `C` have thin models, their children those of stage models, read
on the sockets. -/
def HasStageMaps {ι : Type} (T : TubedDiscs J M ι) (C : ι → ℂ × ℂ → M) : Prop :=
  HasChildModels StageKind.bing
    (fun par ch => ∃ (m : ι → ℕ) (f : (Σ i, Fin (m i) × Bool) ≃ {pq // pq ∈ T.pairs} × Bool),
      ∀ x, par (f x) = x.1 ∧ ch (f x) = StageHandle.child (m x.1) x.2)
    C (fun c => T.socket c.2 c.1) (⋃ k, T.stage k)

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
/-- The two sockets of a torus lie on opposite sides of it. -/
theorem TubedDiscs.socket_fibre_eq {ι : Type*} (T : TubedDiscs J M ι)
    (pq : {pq // pq ∈ T.pairs}) {p q : ℂ × ℂ} (h : T.socket true pq p = T.socket false pq q) :
    p.2 = -q.2 := by
  obtain ⟨z, w⟩ := p
  obtain ⟨z', w'⟩ := q
  rw [T.socket_apply, T.socket_apply] at h
  simpa using (((T.isTube_torus _ pq.2).eq_iff _ _).1 h).1

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
/-- Sockets of different tori are disjoint. -/
theorem TubedDiscs.socket_core_ne {ι : Type*} (T : TubedDiscs J M ι) {b b' : Bool}
    {pq pq' : {pq // pq ∈ T.pairs}} (h : pq ≠ pq') (s t : ℝ) :
    T.socket b pq ((s : ℂ), 0) ≠ T.socket b' pq' ((t : ℂ), 0) := fun he =>
  h (Subtype.ext (T.eq_of_mem_tube_or_punctured pq.2 pq'.2
    (Or.inr (T.core_socket_subset b pq ⟨s, rfl⟩).1)
    (Or.inr (T.core_socket_subset b' pq' ⟨t, he.symm⟩).1)))

/-- **Storeys have thin models**: Bing stages of the height, then what the caps have, with what
stands on the caps. -/
theorem IsStorey.hasThinModels {End : LeafCondition M}
    {L : List StageKind} (hEnd : IsSigmaClosed End)
    (hstage : ∀ {X : Set M} {ι : Type} [Finite ι] (T : TubedDiscs J M ι) (C : ι → ℂ × ℂ → M),
      T.StagesAttachedTo X → (∀ k, IsTube J circlePeriods (C k)) → (∀ k, T.HasCollar k (C k)) →
      (∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X) → HasStageMaps T C)
    {X : Set M} {ι : Type} {C : ι → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    (Z : (Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1) → Set M)
    (hC : ∀ k, IsTube J circlePeriods (C k))
    (hZ : ∀ s, s.1 ∈ P → IsCompact (Z s) ∧
      Z s ∩ (S ∪ X) ⊆ (fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1)
    (hZd : ∀ s t, s.1 ∈ P → t.1 ∈ P → s ≠ t → Disjoint (Z s) (Z t))
    (hcap : ∀ {X' : Set M} {κ' : Type} {C' : κ' → ℂ × ℂ → M} (D : PlumbedDiscs J M κ'),
      (⟨κ', D⟩ : Σ ι : Type, PlumbedDiscs J M ι) ∈ P → D.AttachedTo X' →
      (∀ k, IsTube J circlePeriods (C' k)) → (∀ k, D.HasCollar k (C' k)) → D.IsBalancedSelf →
      HasThinModels End L C' (D.support ∪ ⋃ i, Z ⟨⟨κ', D⟩, i⟩)) :
    HasThinModels End (List.replicate n StageKind.bing ++ L) C
      (S ∪ ⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 | s.1 ∈ P}, Z s) := by
  induction h with
  | @caps X ι _ C D hX hcol hD =>
    refine cast (congrArg (HasThinModels End L C) ?_) (hcap D rfl hX hC hcol hD)
    refine congrArg (D.support ∪ ·) (Set.ext fun y => ?_)
    simp only [mem_iUnion, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ => ⟨⟨⟨ι, D⟩, i⟩, rfl, hi⟩, fun ⟨⟨d, i⟩, hd, hi⟩ => ?_⟩
    obtain rfl : d = ⟨ι, D⟩ := hd
    exact ⟨i, hi⟩
  | @stage X ι _ C n A B PA PB T hX hcol hoff hself hA hB ihA ihB =>
    classical
    obtain ⟨KA, -, -, -, -, hPAd, -, hPAf, hPA, -⟩ :=
      IsStorey.exists_components_hung.{0, _, _, _, 0} hA
    obtain ⟨KB, -, -, -, -, hPBd, -, hPBf, hPB, -⟩ :=
      IsStorey.exists_components_hung.{0, _, _, _, 0} hB
    -- the sub-storeys with what stands on their caps
    set K : Bool → Set M := fun b => (bif b then A else B) ∪
      ⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 |
        s.1 ∈ bif b then PA else PB}, Z s with hKdef
    let core : Bool → Set M := fun b =>
      ⋃ pq : {pq // pq ∈ T.pairs}, range fun t : ℝ => T.socket b pq ((t : ℂ), 0)
    have hcore_stage : ∀ b, core b ⊆ ⋃ k, T.stage k := fun b => iUnion_subset fun pq => by
      intro y hy
      exact T.mem_iUnion_stage_iff.2 (Or.inr ⟨pq, pq.2, Or.inr (T.core_socket_subset b pq hy).1⟩)
    have hcoreX : ∀ b, Disjoint (core b) X := fun b => disjoint_iUnion_left.2 fun pq =>
      (hoff pq pq.2).mono_left fun y hy => Or.inr (T.core_socket_subset b pq hy).1
    have hAstage : A ∩ (X ∪ ⋃ k, T.stage k) ⊆ core true := hA.inter_eq_cores.subset
    have hBstage : B ∩ ((X ∪ ⋃ k, T.stage k) ∪ A) ⊆ core false := hB.inter_eq_cores.subset
    have hAB : A ∩ B ⊆ core true ∩ core false := fun y hy =>
      have hF : y ∈ core false := hBstage ⟨hy.2, Or.inr hy.1⟩
      ⟨hAstage ⟨hy.1, Or.inr (hcore_stage false hF)⟩, hF⟩
    -- two sockets of different tori are apart, so the two families meet in finitely many points
    have hfin : (core true ∩ core false).Finite := by
      refine (finite_iUnion fun pq : {pq // pq ∈ T.pairs} => T.socket_inter pq).subset ?_
      intro y ⟨h1, h2⟩
      obtain ⟨pq, hy1⟩ := mem_iUnion.1 h1
      obtain ⟨pq', hy2⟩ := mem_iUnion.1 h2
      obtain ⟨u, hu⟩ := hy1
      obtain ⟨v, hv⟩ := hy2
      obtain rfl : pq = pq' := by_contra fun hne => T.socket_core_ne hne u v (hu.trans hv.symm)
      exact mem_iUnion.2 ⟨pq, ⟨u, hu⟩, v, hv⟩
    have hdisc : ∀ b, ∀ s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1,
        (s.1 ∈ bif b then PA else PB) → s.1.2.disc s.2 ⊆ bif b then A else B := by
      rintro (_ | _) s hs
      · exact (subset_iUnion s.1.2.disc s.2).trans (hPB s.1 hs).2
      · exact (subset_iUnion s.1.2.disc s.2).trans (hPA s.1 hs).2
    have hmemP : ∀ b, ∀ d : Σ ι : Type, PlumbedDiscs J M ι,
        (d ∈ bif b then PA else PB) → d ∈ PA ∪ PB := by
      rintro (_ | _) d hd
      exacts [Or.inr hd, Or.inl hd]
    have hint : ∀ b, ∀ s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1,
        (s.1 ∈ bif b then PA else PB) →
          Disjoint ((fun x : ℂ => s.1.2.toFun s.2 (x, 0)) '' ball 0 1)
            (X ∪ ⋃ k, T.stage k) := by
      rintro (_ | _) s hs <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨x, hx, rfl⟩ hm
      exacts [hB.toFun_cap_notMem s.1 hs s.2 x hx (Or.inl hm),
        hA.toFun_cap_notMem s.1 hs s.2 x hx hm]
    -- what stands on the caps meets the storey only in them
    have hZsub : ∀ b, ∀ s, (s.1 ∈ bif b then PA else PB) →
        Z s ∩ ((⋃ k, T.stage k) ∪ A ∪ B ∪ X) ⊆ bif b then A else B := fun b s hs =>
      (hZ s (hmemP b _ hs)).2.trans ((image_mono ball_subset_closedBall).trans (hdisc b s hs))
    have hKstage : ∀ b, K b ∩ (X ∪ ⋃ k, T.stage k) ⊆ core b := by
      intro b y ⟨hy, hy'⟩
      have hyb : y ∈ bif b then A else B := by
        rcases hy with hy | hy
        · exact hy
        · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
          refine hZsub b s hs ⟨hys, ?_⟩
          rcases hy' with h | h
          exacts [Or.inr h, Or.inl (Or.inl (Or.inl h))]
      cases b
      · exact hBstage ⟨hyb, Or.inl hy'⟩
      · exact hAstage ⟨hyb, hy'⟩
    have hZcore : ∀ b, ∀ s, (s.1 ∈ bif b then PA else PB) → Disjoint (Z s) (core b) :=
      fun b s hs => disjoint_left.2 fun y hy hyc =>
        disjoint_left.1 (hint b s hs)
          ((hZ s (hmemP b _ hs)).2 ⟨hy, Or.inl (Or.inl (Or.inl (hcore_stage b hyc)))⟩)
          (Or.inr (hcore_stage b hyc))
    have hKX : ∀ b, Disjoint (K b) X := fun b => disjoint_left.2 fun y hy hyX =>
      disjoint_left.1 (hcoreX b) (hKstage b ⟨hy, Or.inl hyX⟩) hyX
    have hKK : K true ∩ K false ⊆ core true ∩ core false := by
      intro y ⟨hy, hy'⟩
      refine hAB ?_
      rcases hy with hy | hy <;> rcases hy' with hy' | hy'
      · exact ⟨hy, hy'⟩
      · obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy'
        exact ⟨hy, hZsub false t ht ⟨hyt, Or.inl (Or.inl (Or.inr hy))⟩⟩
      · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
        exact ⟨hZsub true s hs ⟨hys, Or.inl (Or.inr hy')⟩, hy'⟩
      · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
        obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy'
        obtain rfl : s = t := by_contra fun hst =>
          disjoint_left.1 (hZd s t (hmemP true _ hs) (hmemP false _ ht) hst) hys hyt
        exact absurd (hfin.subset ((subset_inter (hdisc true s hs) (hdisc false s ht)).trans hAB))
          (s.1.2.infinite_disc s.2)
    have hsfin : ∀ b, {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 |
        s.1 ∈ bif b then PA else PB}.Finite := by
      intro b
      have hf : {d | d ∈ bif b then PA else PB}.Finite := by cases b <;> assumption
      refine hf.preimage' (f := Sigma.fst) fun d hd => ?_
      have : Finite d.1 := by
        cases b
        exacts [(hPBd d hd).1, (hPAd d hd).1]
      exact (finite_range fun i : d.1 => (⟨d, i⟩ : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1))
        |>.subset fun s hs => by
          obtain ⟨d', i⟩ := s
          obtain rfl : d' = d := hs
          exact ⟨i, rfl⟩
    have hZc : ∀ b, IsCompact (⋃ s ∈ {s : Σ d : (Σ ι : Type, PlumbedDiscs J M ι), d.1 |
        s.1 ∈ bif b then PA else PB}, Z s) := fun b =>
      (hsfin b).isCompact_biUnion fun s hs => (hZ s (hmemP b _ hs)).1
    have hKc : ∀ b, IsCompact (K b) := fun b =>
      IsCompact.union (by cases b <;> simp [hA.isCompact, hB.isCompact]) (hZc b)
    have hcoreC : ∀ k (t : ℝ), C k ((t : ℂ), 0) ∈ X := fun k t => by
      have := (hcol k).rim_eq.superset ⟨t, rfl⟩
      rw [← T.stage_inter_eq_rim hX hoff k] at this
      exact this.2
    -- the thin sizes
    obtain ⟨κT, hκT, hmodT⟩ := hstage T C hX hC hcol hoff
    obtain ⟨κA, hκA, hmodA⟩ := ihA (fun pq => T.isTube_socket true pq)
      (fun s hs => ⟨(hZ s (Or.inl hs)).1, fun y hy => (hZ s (Or.inl hs)).2 ⟨hy.1, by
        rcases hy.2 with h | h | h
        exacts [Or.inl (Or.inl (Or.inr h)), Or.inr h, Or.inl (Or.inl (Or.inl h))]⟩⟩)
      (fun s t hs ht => hZd s t (Or.inl hs) (Or.inl ht)) fun D hD => hcap D (Or.inl hD)
    obtain ⟨κB, hκB, hmodB⟩ := ihB (fun pq => T.isTube_socket false pq)
      (fun s hs => ⟨(hZ s (Or.inr hs)).1, fun y hy => (hZ s (Or.inr hs)).2 ⟨hy.1, by
        rcases hy.2 with h | (h | h) | h
        exacts [Or.inl (Or.inr h), Or.inr h, Or.inl (Or.inl (Or.inl h)),
          Or.inl (Or.inl (Or.inr h))]⟩⟩)
      (fun s t hs ht => hZd s t (Or.inr hs) (Or.inr ht)) fun D hD => hcap D (Or.inr hD)
    have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ∈ Ioc 0 κT ∧ κ ∈ Ioc 0 κA ∧ κ ∈ Ioc 0 κB ∧
        (∀ k b, Disjoint (tubeBox (C k) κ) (K b)) ∧ (∀ pq pq' : {pq // pq ∈ T.pairs}, pq ≠ pq' →
          Disjoint (tubeBox (T.socket true pq) κ) (tubeBox (T.socket false pq') κ)) ∧
        ∀ b pq, ∀ p : ℂ × ℂ, |p.1.im| ≤ κ → ‖p.2‖ ≤ κ → T.socket b pq p ∈ K b →
          p.1.im = 0 ∧ p.2.im = 0 ∧ 0 ≤ p.2.re := by
      refine Filter.Eventually.and (Ioc_mem_nhdsGT hκT) (Filter.Eventually.and
        (Ioc_mem_nhdsGT hκA) (Filter.Eventually.and (Ioc_mem_nhdsGT hκB)
          (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))))
      · refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun b => ?_
        obtain ⟨δ, hδ, hd⟩ := exists_disjoint_tubeBox_of_isClosed (hC k) (hKc b).isClosed
          fun t ht => disjoint_left.1 (hKX b) ht (hcoreC k t)
        filter_upwards [Ioc_mem_nhdsGT hδ] with κ hκ using hd.mono_left (tubeBox_mono _ hκ.2)
      · refine Filter.eventually_all.2 fun pq => Filter.eventually_all.2 fun pq' => ?_
        by_cases he : pq = pq'
        · exact .of_forall fun _ hne => (hne he).elim
        obtain ⟨δ, hδ, hd⟩ := exists_disjoint_tubeBox (T.isTube_socket true pq)
          (T.isTube_socket false pq') (T.socket_core_ne he)
        filter_upwards [Ioc_mem_nhdsGT hδ] with κ hκ
        exact fun _ => hd.mono (tubeBox_mono _ hκ.2) (tubeBox_mono _ hκ.2)
      · refine Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun pq => ?_
        obtain ⟨δ, hδ, hd⟩ := exists_disjoint_tubeBox_of_isClosed (T.isTube_socket b pq)
          (hZc b).isClosed fun t ht => by
            obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 ht
            exact disjoint_left.1 (hZcore b s hs) hys (mem_iUnion.2 ⟨pq, t, rfl⟩)
        obtain ⟨δ', hδ', hcol'⟩ : ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
            T.socket b pq (z, w) ∈ (bif b then A else B) → z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re := by
          cases b
          exacts [hB.exists_collar (fun q => T.isTube_socket false q) pq,
            hA.exists_collar (fun q => T.isTube_socket true q) pq]
        filter_upwards [Ioc_mem_nhdsGT hδ, Ioo_mem_nhdsGT hδ'] with κ hκ hκ' p h1 h2 hp
        refine hcol' p.1 p.2 (h1.trans_lt hκ'.2) (h2.trans_lt hκ'.2) ?_
        rcases hp with hp | hp
        · exact hp
        · exact absurd hp (disjoint_left.1 (hd.mono_left (tubeBox_mono _ hκ.2)) ⟨p, ⟨h1, h2⟩, rfl⟩)
    obtain ⟨κ₀, hκ₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
    refine ⟨κ₀, hκ₀, fun κ hκ W hW hKW => ?_⟩
    obtain ⟨hκT', hκA', hκB', hroot, hapart, hcollar⟩ := hsmall hκ
    -- neighbourhoods meeting only at the sockets
    let O : Bool → Set M := fun b =>
      ⋃ pq : {pq // pq ∈ T.pairs}, T.socket b pq '' {p | |p.1.im| < κ ∧ ‖p.2‖ < κ}
    have hO : ∀ b, IsOpen (O b) := fun b => isOpen_iUnion fun pq =>
      (T.isTube_socket b pq).isOpen_image
        ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
          (isOpen_lt continuous_snd.norm continuous_const))
    have hcoreO : ∀ b, core b ⊆ O b := fun b => iUnion_mono fun pq => by
      rintro _ ⟨t, rfl⟩
      exact ⟨_, ⟨by simpa using hκ.1, by simpa using hκ.1⟩, rfl⟩
    have hObox : ∀ b, ∀ y ∈ O b, ∃ pq, y ∈ tubeBox (T.socket b pq) κ := fun b y hy => by
      obtain ⟨pq, p, hp, rfl⟩ := mem_iUnion.1 hy
      exact ⟨pq, p, ⟨hp.1.le, hp.2.le⟩, rfl⟩
    have hstages : IsCompact (⋃ k, T.stage k) := isCompact_iUnion fun k => T.isCompact_stage k
    obtain ⟨U₁, V₁, hU₁, hV₁, hTU₁, hAV₁, hI₁⟩ := exists_nhds_inter_subset hstages (hKc true)
      (hO true) fun y hy => hcoreO true (hKstage true ⟨hy.2, Or.inr hy.1⟩)
    obtain ⟨U₂, V₂, hU₂, hV₂, hTU₂, hBV₂, hI₂⟩ := exists_nhds_inter_subset hstages (hKc false)
      (hO false) fun y hy => hcoreO false (hKstage false ⟨hy.2, Or.inr hy.1⟩)
    obtain ⟨U₃, V₃, hU₃, hV₃, hAU₃, hBV₃, hI₃⟩ := exists_nhds_inter_subset (hKc true) (hKc false)
      ((hO true).inter (hO false)) fun y hy => inter_subset_inter (hcoreO true) (hcoreO false)
        (hKK hy)
    set F := ⋃ k, tubeBox (C k) κ
    have hF : IsClosed F :=
      isClosed_iUnion_of_finite fun k => ((hC k).isCompact_image_box κ).isClosed
    have hFK : ∀ b, Disjoint F (K b) := fun b => disjoint_iUnion_left.2 fun k => hroot k b
    have hKW' : ∀ b, K b ⊆ W := fun b y hy => hKW (by
      rcases hy with hy | hy
      · cases b
        exacts [Or.inl (Or.inr hy), Or.inl (Or.inl (Or.inr hy))]
      · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
        exact Or.inr (mem_iUnion₂.2 ⟨s, hmemP b _ hs, hys⟩))
    obtain ⟨ηT, hηT, hT'⟩ := hmodT κ hκT' (W ∩ U₁ ∩ U₂) ((hW.inter hU₁).inter hU₂)
      fun y hy => ⟨⟨hKW (Or.inl (Or.inl (Or.inl hy))), hTU₁ hy⟩, hTU₂ hy⟩
    obtain ⟨ηA, hηA, hA'⟩ := hmodA κ hκA' (W ∩ V₁ ∩ U₃ ∩ Fᶜ)
      (((hW.inter hV₁).inter hU₃).inter hF.isOpen_compl) fun y hy =>
        ⟨⟨⟨hKW' true hy, hAV₁ hy⟩, hAU₃ hy⟩, fun h => disjoint_left.1 (hFK true) h hy⟩
    obtain ⟨ηB, hηB, hB'⟩ := hmodB κ hκB' (W ∩ V₂ ∩ V₃ ∩ Fᶜ)
      (((hW.inter hV₂).inter hV₃).inter hF.isOpen_compl) fun y hy =>
        ⟨⟨⟨hKW' false hy, hBV₂ hy⟩, hBV₃ hy⟩, fun h => disjoint_left.1 (hFK false) h hy⟩
    refine ⟨min (min ηT ηA) (min ηB (κ / 3)),
      lt_min (lt_min hηT hηA) (lt_min hηB (by linarith [hκ.1])), fun η hη σ hσ ν hν => ?_⟩
    simp only [mem_Ioc, le_min_iff] at hη
    obtain ⟨hη0, ⟨hηT', hηA'⟩, hηB', hηκ⟩ := hη
    obtain ⟨S, ν', hν', -, hallow, hatt, hlow, hcover, hray⟩ :=
      hT' η ⟨hη0, hηT'⟩ σ hσ ν hν
    let R : Bool → Set M := fun b => (bif b then W ∩ V₁ ∩ U₃ ∩ Fᶜ else W ∩ V₂ ∩ V₃ ∩ Fᶜ) \
      ⋃ pq : {pq // pq ∈ T.pairs}, lowBox (T.socket b pq) κ η
    set S' := S.widen (U' := W \ ⋃ k, lowBox (C k) κ σ)
      (sdiff_subset_sdiff (inter_subset_left.trans inter_subset_left) subset_rfl) with hS'
    have hRrest : ∀ b, R b ⊆ S'.rest := by
      intro b y ⟨hy, hlowy⟩
      have hyW : y ∈ W ∧ y ∈ (bif b then V₁ else V₂) ∧ y ∉ F := by
        cases b <;> exact ⟨hy.1.1.1, hy.1.1.2, hy.2⟩
      have hnot : ∀ k, y ∉ S.map k '' handleModel (S.family k) := by
        rintro k ⟨z, hz, rfl⟩
        rcases handleModel_cases hz with hze | hzn
        · rw [S.eqOn_edge k hze] at hyW
          exact hyW.2.2 (mem_iUnion.2 ⟨k, lowBox_subset_tubeBox _ _ _
            (socketReading_mem_lowBox _ hσ (by linarith) (hν k) hze)⟩)
        · have hyU := (S.mapsTo k hzn).1
          have hyO : S.map k z ∈ O b := by
            cases b
            exacts [hI₂ ⟨hyU.2, hyW.2.1⟩, hI₁ ⟨hyU.1.2, hyW.2.1⟩]
          obtain ⟨pq, hpq⟩ := hObox b _ hyO
          exact hlowy (mem_iUnion.2 ⟨pq, hlow k (pq, b) ⟨mem_image_of_mem _ hzn, hpq⟩⟩)
      refine ⟨⟨hyW.1, fun hm => ?_⟩, fun hm => ?_⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
        exact hyW.2.2 (mem_iUnion.2 ⟨k, lowBox_subset_tubeBox _ _ _ hk⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
        exact hnot k hk
    have hRd : Pairwise (Disjoint on R) := by
      have key : Disjoint (R true) (R false) := by
        refine disjoint_left.2 fun y hy hy' => ?_
        obtain ⟨hyA, hyB⟩ : y ∈ O true ∧ y ∈ O false := hI₃ ⟨hy.1.1.2, hy'.1.1.2⟩
        obtain ⟨pq, hp⟩ := hObox true y hyA
        obtain ⟨pq', hq⟩ := hObox false y hyB
        obtain rfl : pq = pq' := by_contra fun hne => disjoint_left.1 (hapart pq pq' hne) hp hq
        obtain ⟨p, hp, hpy⟩ := hp
        obtain ⟨q, hq, hqy⟩ := hq
        have hpq := congrArg Complex.re (T.socket_fibre_eq pq (hpy.trans hqy.symm))
        simp only [Complex.neg_re] at hpq
        have h1 : η < p.2.re := not_le.1 fun h =>
          hy.2 (mem_iUnion.2 ⟨pq, p, ⟨hp.1, hp.2, h⟩, hpy⟩)
        have h2 : η < q.2.re := not_le.1 fun h =>
          hy'.2 (mem_iUnion.2 ⟨pq, q, ⟨hq.1, hq.2, h⟩, hqy⟩)
        linarith
      rintro (_ | _) (_ | _) hne
      exacts [absurd rfl hne, key.symm, key, absurd rfl hne]
    have hread : ∀ b (pq : {pq // pq ∈ T.pairs}),
        EqOn (socketReading (T.socket b pq) η η (ν' (pq, b))) (S'.attach (pq, b)) handleEdge :=
      fun b pq => (hatt (pq, b)).symm
    refine ⟨{pq // pq ∈ T.pairs} × Bool, inferInstance, S', hallow,
      isSigmaClosed_hasStageModels hEnd _ Bool (fun _ => {pq // pq ∈ T.pairs}) _
        ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _))
        (fun b pq => socketReading (T.socket b pq) η η (ν' (pq, b))) _ _ _ R
        (fun b => K b \ ⋃ pq : {pq // pq ∈ T.pairs}, lowBox (T.socket b pq) κ η) inferInstance
        (fun _ => inferInstance) hread hRd hRrest
        (fun b b' pq => ?_) ?_ ?_⟩
    · rw [(hread b pq).image_eq]
      exact (S'.disjoint_attach _).mono_right (hRrest b')
    · rintro y ⟨⟨hy, hyr⟩, hyl⟩
      have key : ∀ b, y ∈ K b →
          y ∈ K b \ ⋃ pq : {pq // pq ∈ T.pairs}, lowBox (T.socket b pq) κ η := by
        refine fun b hyb => ⟨hyb, fun h => hyl ?_⟩
        obtain ⟨pq, ⟨z, w⟩, ⟨h1, h2, h3⟩, rfl⟩ := mem_iUnion.1 h
        obtain ⟨hz, hw, hw0⟩ := hcollar b pq (z, w) h1 h2 hyb
        have h' := hray (pq, b) z.re w.re ⟨hw0, h3⟩
        rwa [show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl hz.symm,
          show ((w.re : ℝ) : ℂ) = w from Complex.ext rfl hw.symm] at h'
      refine mem_iUnion.2 ?_
      rcases hy with ((hy | hy) | hy) | hy
      · exact absurd (hcover ⟨hy, hyr⟩) hyl
      · exact ⟨true, key true (Or.inl hy)⟩
      · exact ⟨false, key false (Or.inl hy)⟩
      · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
        rcases hs with hs | hs
        · exact ⟨true, key true (Or.inr (mem_iUnion₂.2 ⟨s, hs, hys⟩))⟩
        · exact ⟨false, key false (Or.inr (mem_iUnion₂.2 ⟨s, hs, hys⟩))⟩
    · rintro (_ | _)
      · exact hB' η ⟨hη0, hηB'⟩ η ⟨hη0.le, by linarith⟩ _ fun pq => hν' _
      · exact hA' η ⟨hη0, hηA'⟩ η ⟨hη0.le, by linarith⟩ _ fun pq => hν' _

end DiscEmbedding
