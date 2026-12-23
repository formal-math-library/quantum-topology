/-
One capped body of a storey body as a node of the sectioned region.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.LiftRoutes
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.PlumbingList
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.RootTubes
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Smooth
import Canon.Lemmas.DiscEmbedding.Good.CopyColours
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Node
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Region
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Sockets
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph

/-!
# One capped body as a node

Let a compact set in the interior with a section of a quotient covering hold the root of a capped
body and meet it otherwise only at the rims, with real fibre coordinates, and let a closed set
miss the body.  For thin radii and a small size the lifted body is an input of the static
construction, so its node gives null homotopies of pushed sockets of the root which lift on one
sheet, miss the closed set and meet the first set only in the sockets.

## Main results

* `DiscEmbedding.isLocalDiffeomorph_smul`: deck transformations are local diffeomorphisms.
* `DiscEmbedding.CappedBody.exists_radii_node`: thin radii for a node.
* `DiscEmbedding.CappedBody.exists_bodyNode`: the node of a capped body.
-/

open Set Metric Function Filter Complex Topology Module
open scoped Manifold ContDiff Pointwise

noncomputable section

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}

/-- **Deck transformations are local diffeomorphisms.** -/
theorem isLocalDiffeomorph_smul {M E G : Type*} [TopologicalSpace M] [ChartedSpace HM M] [Group G]
    [TopologicalSpace E] [ChartedSpace HM E] [MulAction G E] {p : E → M}
    (hp : IsQuotientCoveringMap p G) (hloc : IsLocalDiffeomorph J J ∞ p) (g : G) :
    IsLocalDiffeomorph J J ∞ fun y : E => g • y := fun x =>
  (hloc (g • x)).of_comp' (hp.toContinuousConstSMul.continuous_const_smul g).continuousAt
    ((hloc x).congr_of_eventuallyEq (Eventually.of_forall fun _ => hp.map_smul g))

variable {M : Type} [TopologicalSpace M] [ChartedSpace HM M] {κ : Type} {B : CappedBody J M κ}

namespace CappedBody

/-- The rims of the root miss its tubes and tori. -/
theorem notMem_rim_of_mem_bulge {i : κ} {pq : (κ × ℂ) × (κ × ℂ)} (h : pq ∈ B.root.pairs) {y : M}
    (hy : y ∈ B.root.tube pq ∨ y ∈ B.root.punctured pq) : y ∉ B.root.rim i := by
  rintro ⟨x, hx, rfl⟩
  have hxn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, he⟩ | ⟨z, hz, he⟩ := hy
  · obtain ⟨-, hxa, -⟩ := B.root.eq_of_kept_tube h (B.root.mem_kept_of_norm_eq_one hxn)
      (mem_sphere_zero_iff_norm.1 ha) ht he.symm
    linarith [hxa ▸ norm_add_le pq.1.2 a, mem_sphere_zero_iff_norm.1 ha,
      (B.root.norm_pairs pq h).1, B.root.tubeRadius_lt_radius]
  · exact B.root.kept_ne_punctured h (B.root.mem_kept_of_norm_eq_one hxn) hz he.symm

/-- A point on the circle of a child is on no tube of the root. -/
theorem notMem_tube_of_mem_rim_child {h : Bool} {i : B.Pair} {y : M} (hy : y ∈ (B.child h).rim i)
    {pq : (κ × ℂ) × (κ × ℂ)} (hpq : pq ∈ B.root.pairs) : y ∉ B.root.tube pq := by
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨z, hz, he⟩ :=
    B.root.exists_circle_eq_torus (B.hasCollar_child h i) (mem_sphere_zero_iff_norm.1 hx)
  exact fun hy => B.root.torus_notMem_tube i.2 hpq hz (he ▸ hy)

variable [T2Space M] [Finite κ]

/-- **Thin radii for a node**: the root in a given open set which holds its stages, root and upper
part off a closed set, meeting a second one only at the rims, and the children off the root
tubes. -/
theorem exists_radii_node (B : CappedBody J M κ) {U Z G₁ : Set M} (hU : IsOpen U)
    (hrootU : B.root.stages ⊆ U) (hZ : IsClosed Z) (hG₁ : IsClosed G₁)
    (hZr : Disjoint Z B.root.stages) (hZu : Disjoint Z B.upper)
    (hrim : ∀ i, B.root.stage i ∩ G₁ ⊆ B.root.rim i) (hup : Disjoint B.upper G₁) :
    ∃ R : B.Radii, (∀ i, R.rootDiscs.stage i ⊆ U \ Z) ∧
      (∀ i, R.rootDiscs.stage i ∩ G₁ ⊆ B.root.rim i) ∧
      ∀ h i, Disjoint ((R.childDiscs h).stage i)
        (Z ∪ G₁ ∪ ⋃ pq ∈ B.root.pairs, B.root.tube pq) := by
  obtain ⟨R, h0, h1⟩ := B.exists_radii (Z := Uᶜ ∪ Z ∪ G₁) (Z' := Z ∪ G₁ ∪ B.root.stages)
    ((hU.isClosed_compl.union hZ).union hG₁) ((hZ.union hG₁).union B.root.isClosed_stages)
    (fun pq hpq => by
      refine disjoint_left.2 fun y hy hy' => ?_
      have hys := B.root.tube_subset_stages hpq hy
      rcases hy' with (hy' | hy') | hy'
      · exact hy' (hrootU hys)
      · exact disjoint_left.1 hZr hy' hys
      · exact B.notMem_rim_of_mem_bulge hpq (Or.inl hy)
          (hrim pq.1.1 ⟨B.root.tube_subset_stage hpq hy, hy'⟩))
    fun h pq hpq => by
      refine disjoint_left.2 fun y hy hy' => ?_
      have hyu : y ∈ B.upper :=
        Or.inl (mem_iUnion.2 ⟨h, (B.child h).tube_subset_stages hpq hy⟩)
      rcases hy' with (hy' | hy') | hy'
      · exact disjoint_left.1 hZu hy' hyu
      · exact disjoint_left.1 hup hyu hy'
      · exact disjoint_left.1 (B.bulges_root h) ((B.child h).tube_subset_bulges hpq hy) hy'
  refine ⟨R, fun i y hy => ⟨?_, fun hyZ => ?_⟩, fun i y hy => hrim i ⟨h0 i ⟨hy.1, Or.inr hy.2⟩, hy.2⟩,
    fun h i => disjoint_left.2 fun y hy hy' => ?_⟩
  · by_contra hyU
    exact hyU (hrootU (B.root.stage_subset_stages i (h0 i ⟨hy, Or.inl (Or.inl hyU)⟩)))
  · exact disjoint_left.1 hZr hyZ
      (B.root.stage_subset_stages i (h0 i ⟨hy, Or.inl (Or.inr hyZ)⟩))
  · have hu : ∀ {y'}, y' ∈ (B.child h).stage i → y' ∈ B.upper := fun hy =>
      Or.inl (mem_iUnion.2 ⟨h, (B.child h).stage_subset_stages i hy⟩)
    rcases hy' with (hy' | hy') | hy'
    · exact disjoint_left.1 hZu hy' (hu (h1 h i ⟨hy, Or.inl (Or.inl hy')⟩))
    · exact disjoint_left.1 hup (hu (h1 h i ⟨hy, Or.inl (Or.inr hy')⟩)) hy'
    · obtain ⟨pq, hpq, hy'⟩ := mem_iUnion₂.1 hy'
      have hys := B.root.tube_subset_stages hpq hy'
      exact B.notMem_tube_of_mem_rim_child
        (B.stage_child_inter_root h i ⟨h1 h i ⟨hy, Or.inr hys⟩, hys⟩) hpq hy'

namespace Radii

variable {R : B.Radii} {δ : ℝ}

omit [T2Space M] [Finite κ] in
/-- The segments in the fibres over the curves of the root lie on smooth surfaces. -/
theorem exists_contMDiff_segments (hs : R.IsSmall δ) (pq : B.Pair) (h : Bool) :
    ∃ F : ℂ → M, ContMDiff 𝓘(ℝ, ℂ) J ∞ F ∧ ∀ y, ∀ t ∈ Ico 0 δ,
      F ⟨y, t⟩ = R.rootMap (R.rootTorus pq (torusPoint h y 0), diagPoint t) := by
  have hpoint : ContDiff ℝ ∞ fun z : ℂ =>
      (torusPoint h z.re 0 + (1 + I) / 2, negRe (-diagPoint z.im)) := by
    refine (ContDiff.add ?_ contDiff_const).prodMk ((conjCLE.contDiff.neg).comp (ContDiff.neg ?_))
    · cases h
      exacts [equivRealProdCLM.symm.contDiff.comp (reCLM.contDiff.prodMk contDiff_const),
        equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk reCLM.contDiff)]
    · exact equivRealProdCLM.symm.contDiff.comp (imCLM.contDiff.prodMk imCLM.contDiff)
  refine ⟨fun z => B.root.torus pq.1 (torusPoint h z.re 0 + (1 + I) / 2, negRe (-diagPoint z.im)),
    (B.root.isTube_torus pq.1 pq.2).contMDiff.comp hpoint.contMDiff, fun y t ht => ?_⟩
  rw [rootMap_rootTorus hs pq (by cases h <;> simp [torusPoint, nearCurves])
    (by rw [squareNorm_diagPoint ht.1]; exact ht.2.le)]

variable {hδ : R.IsFit δ} {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {p : E → M}
  {hp : IsQuotientCoveringMap p G}
  {Φ₀ : (R.input hδ).Ω₀ × ℂ → E} {Φ₁ : ∀ c, (R.input hδ).Ω₁ c × ℂ → E}
  {Φ₂ : (Σ c, (R.input hδ).J c × Bool) → ℂ × ℂ → E}
  (h : (R.input hδ).IsLift p Φ₀ Φ₁ Φ₂)

/-- The plumbings of a lift can be listed. -/
theorem nonempty_plumbingList_lift : Nonempty (PlumbingList (h.input hp)) := by
  refine (h.input hp).exists_plumbingList ?_ fun s hs he => ?_
  · refine Set.Finite.of_finite_image (f := fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, (1 : Unit),
      s.2.2.2.2.2)) (R.finite_capSites.subset ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact hs.1
    · rintro ⟨k, x, k', y, g, b⟩ ⟨-, hg⟩ ⟨k₁, x₁, k₁', y₁, g₁, b₁⟩ ⟨-, hg'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, -, rfl⟩ := he
      have hgg : g = g₁ := CopyInput.IsLift.eq_of_smul_eq hp (hg.symm.trans hg')
      rw [hgg]
  · obtain ⟨k, x, k', y, g, b⟩ := s
    refine revSite_ne (R := R) hs.1 ?_
    simp only [revSite, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    rfl

variable [ChartedSpace HM E]

include h in
omit [Group G] [MulAction G E] in
/-- The segments of a lift are covered by surfaces. -/
theorem isSurfaceCovered_segments (hloc : IsLocalDiffeomorph J J ∞ p) :
    IsSurfaceCovered J (⋃ c : B.Pair × Bool,
      (fun u : ℝ × ℝ => Φ₀ (R.rootTorus c.1 (torusPoint c.2 u.1 0), diagPoint u.2)) ''
        (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico 0 δ)) := by
  have hpos := hδ.small.pos
  have hcont : ∀ c : B.Pair × Bool, ContinuousOn
      (fun u : ℝ × ℝ => Φ₀ (R.rootTorus c.1 (torusPoint c.2 u.1 0), diagPoint u.2))
      (univ ×ˢ Ico 0 δ) := fun c => by
    have ht : Continuous fun u : ℝ × ℝ => torusPoint c.2 u.1 0 := by
      cases c.2
      exacts [equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk continuous_const),
        equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_fst)]
    have hσ : ContinuousOn (R.rootTorus c.1) {z | ∃ l ∈ gaussLattice, z - l ∈ nearCurves δ} :=
      (R.input hδ).continuous_σ c.1
    refine h.continuous_root.comp ((hσ.comp ht.continuousOn fun u _ => ?_).prodMk
      (equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk continuous_snd)).continuousOn)
      fun u hu => ?_
    · exact mem_nearCurves_torusPoint c.2 (by simpa using hpos) u.1
    · show squareNorm (diagPoint u.2) < δ
      rw [squareNorm_diagPoint hu.2.1]
      exact hu.2.2
  have key : ∀ (c : B.Pair × Bool) (n : ℕ), IsSurfaceCovered J
      ((fun u : ℝ × ℝ => Φ₀ (R.rootTorus c.1 (torusPoint c.2 u.1 0), diagPoint u.2)) ''
        (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc 0 (δ - δ / (n + 1)))) := fun c n => by
    have hlt : δ - δ / (n + 1) < δ := sub_lt_self _ (by positivity)
    refine .of_image hloc ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((hcont c).mono fun u hu => ⟨trivial, hu.2.1, hu.2.2.trans_lt hlt⟩)) ?_
    obtain ⟨F, hF, hFeq⟩ := exists_contMDiff_segments hδ.small c.1 c.2
    refine ⟨{(F, univ)}, countable_singleton _,
      by rintro _ rfl; exact ⟨isOpen_univ, hF.contMDiffOn⟩, ?_⟩
    rintro _ ⟨_, ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩, rfl⟩
    have ht' : t ∈ Ico 0 δ := ⟨ht.1, ht.2.trans_lt hlt⟩
    refine mem_iUnion₂.2 ⟨_, rfl, ⟨y, t⟩, trivial, (hFeq y t ht').trans ?_⟩
    exact (h.map_root (R.rootTorus c.1 (torusPoint c.2 y 0), diagPoint t)
      (by rw [squareNorm_diagPoint ht'.1]; exact ht'.2)).symm
  refine (IsSurfaceCovered.iUnion fun c => IsSurfaceCovered.iUnion (key c)).mono
    (iUnion_mono fun c => ?_)
  rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (δ / (δ - t))
  refine mem_iUnion.2 ⟨n, (y, t), ⟨hy, ht.1, ?_⟩, rfl⟩
  have h1 : 0 < δ - t := sub_pos.2 ht.2
  rw [div_lt_iff₀ h1] at hn
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  nlinarith

end Radii

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] {G : Type*} [CommGroup G]
  {E : Type*} [TopologicalSpace E] [ChartedSpace HM E] [IsManifold J ∞ E] [T2Space E]
  [LocallyPathConnectedSpace E] [MulAction G E] {p : E → M}

/-- **The node of a capped body.** -/
theorem exists_bodyNode (B : CappedBody J M κ) (hp : IsQuotientCoveringMap p G)
    (hloc : IsLocalDiffeomorph J J ∞ p) (hdim : 3 < finrank ℝ EM) {G₀ : Set M}
    (hG₀ : IsCompact G₀) (hGi : G₀ ⊆ J.interior M) {s : M → E} (hs : ContinuousOn s G₀)
    (hps : ∀ a ∈ G₀, p (s a) = a) (hroot : B.root.stages ⊆ G₀) {G₁ : Set M} (hG₁ : IsClosed G₁)
    (hG : G₀ ⊆ B.root.stages ∪ G₁) {C : κ → ℂ × ℂ → M} (hC : ∀ i, B.root.HasCollar i (C i))
    (hGC : ∀ i, MeetsInRealFibres (C i) G₁) (hrim : ∀ i, B.root.stage i ∩ G₁ ⊆ B.root.rim i)
    (hup : Disjoint B.upper G₁) {Z : Set M} (hZ : IsClosed Z) (hZr : Disjoint Z B.root.stages)
    (hZu : Disjoint Z B.upper) :
    ∃ K : Set E, IsCompact K ∧ InjOn p K ∧ p '' K ⊆ J.interior M ∧ Disjoint (p '' K) Z ∧
      (∀ e ∈ K, p e ∈ G₀ → p e ∈ B.socketCores ∧ e = s (p e)) ∧
      B.HasNullPushes G₀ (p '' K) := by
  classical
  have hJM : IsOpen (J.interior M) := J.isOpen_interior (n := ∞) (by simp)
  have := finite_childPair (B := B)
  rcases isEmpty_or_nonempty B.Pair with hP | hP
  · exact ⟨∅, isCompact_empty, injOn_empty _, by simp, by simp, fun e he => absurd he id,
      fun _ pq => (hP.false pq).elim⟩
  have : Nonempty E := ⟨s (B.root.socket true (Classical.arbitrary _) (0, 0))⟩
  -- an open set round the first set with a section
  have hinj : InjOn p (s '' G₀) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
    rw [hps a ha, hps b hb] at he
    rw [he]
  have hpimg : p '' (s '' G₀) = G₀ := by
    rw [image_image]
    exact (image_congr hps).trans (image_id' G₀)
  obtain ⟨U, s', hU, hGU, hUi, hs', hps', hs's⟩ := exists_section_of_disjoint_translates hp
    (hG₀.image_of_continuousOn hs) (fun x hx => disjoint_smul_of_injOn hp hinj hx) hJM
    (hpimg.subset.trans hGi)
  rw [hpimg] at hGU
  have heqs : ∀ a ∈ G₀, s' a = s a := fun a ha => by
    simpa [hps a ha] using hs's (s a) (mem_image_of_mem s ha)
  -- radii and size
  set Zw := Z ∪ (J.interior M)ᶜ
  have hZw : IsClosed Zw := hZ.union hJM.isClosed_compl
  have hupi : B.upper ⊆ J.interior M := by
    refine union_subset (iUnion_subset fun h => iUnion_subset fun i =>
      (B.child h).stage_subset_interior i) (iUnion₂_subset fun h h' => iUnion_subset fun i => ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact (B.cap h h').mem_interior i _
      ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self (B.cap h h').radius_pos⟩
  have hZwu : Disjoint Zw B.upper :=
    disjoint_union_left.2 ⟨hZu, disjoint_left.2 fun y hy hy' => hy (hupi hy')⟩
  obtain ⟨R, hR0, hR1, hR2⟩ := B.exists_radii_node hU (hroot.trans hGU) hZw hG₁
    (disjoint_union_left.2 ⟨hZr, disjoint_left.2 fun y hy hy' => hy (hGi (hroot hy'))⟩) hZwu
    hrim hup
  set T := ⋃ pq ∈ B.root.pairs, B.root.tube pq
  have hT : IsClosed T :=
    (B.root.pairs.finite_toSet.isCompact_biUnion fun pq hpq => B.root.isCompact_tube hpq).isClosed
  set Z' := Zw ∪ G₁ ∪ T
  have hZ' : IsClosed Z' := (hZw.union hG₁).union hT
  have hcapu : ∀ h h', (B.cap h h').support ⊆ B.upper := fun h h' y hy =>
    Or.inr (mem_iUnion₂.2 ⟨h, h', hy⟩)
  have hcap : ∀ h h', Disjoint (B.cap h h').support Z' := fun h h' =>
    disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨(hZwu.mono_right (hcapu h h')).symm,
      hup.mono_left (hcapu h h')⟩, (B.cap_root h h').mono_right
        (iUnion₂_subset fun pq hpq => B.root.tube_subset_stages hpq)⟩
  have : CompactSpace R.RootSpace := by
    have := fun i => isCompact_iff_compactSpace.1 (R.rootDiscs.isCompact_stage i)
    infer_instance
  have hchildc : ∀ c, CompactSpace (R.ChildSpace c) := fun c =>
    isCompact_iff_compactSpace.1 ((R.childDiscs c.2).isCompact_stage c.1)
  obtain ⟨δ, hfit, hcollar, htube, hupper, hrootw⟩ := (R.eventually_isFit.and
    ((R.eventually_avoiding hG₁ hC hGC hR1
      (fun h i => (hR2 h i).mono_right fun y hy => Or.inl (Or.inr hy))
      fun h h' => (hcap h h').mono_right fun y hy => Or.inl (Or.inr hy)).and
    (R.eventually_tube.and ((R.eventually_avoiding_upper hZ' hR2 hcap).and
      (eventually_mem_of_zero hZw one_pos (Radii.continuous_rootMap (R := R)).continuousOn
        isOpen_empty fun y hy => by
          rw [Radii.rootMap_zero (R := R)] at hy
          exact (hR0 y.1 y.2.2).2 hy))))).exists
  have hδ := hfit.small
  -- the lifted input
  have hin : ∀ ν : R.RootSpace, R.rootMap (ν, 0) ∈ U := fun ν => by
    rw [Radii.rootMap_zero (R := R)]
    exact (hR0 ν.1 ν.2.2).1
  have hcont : Continuous fun ν : R.RootSpace => s' (R.rootMap (ν, 0)) :=
    hs'.comp_continuous
      (Radii.continuous_rootMap.comp (continuous_id.prodMk continuous_const)) hin
  obtain ⟨Φ₀, Φ₁, Φ₂, h, hℓ⟩ := (R.input hfit).exists_isLift hp hcont (fun ν => hps' _ (hin ν))
    fun c => R.exists_lift_child hp.isCoveringMap hp.surjective c
  set A := h.input hp
  have : CompactSpace A.Ω₀ := ‹CompactSpace R.RootSpace›
  have : ∀ c, CompactSpace (A.Ω₁ c) := hchildc
  have : Finite A.ι := inferInstanceAs (Finite B.Pair)
  have : ∀ c, Finite (A.J c) := inferInstanceAs (∀ c, Finite (B.ChildPair c))
  obtain ⟨P⟩ := Radii.nonempty_plumbingList_lift (hp := hp) h
  obtain ⟨R', hthin⟩ := Radii.exists_copyRoutes h P
  obtain ⟨k, -, hk⟩ := P.exists_card_colours_lt
  have := hp.toContinuousConstSMul
  -- what the body misses
  have hline : ∀ pq, ∀ z ∈ nearCurves (1 / 4), ∀ q ∈ B.root.pairs,
      R.rootMap (R.rootTorus pq z, 0) ∉ B.root.tube q := fun pq z hz q hq => by
    rw [Radii.rootMap_rootTorus hδ pq hz (by simpa [squareNorm] using hδ.pos.le)]
    simpa [show negRe 0 = 0 by simp [negRe]] using
      B.root.torus_notMem_tube pq.2 hq fun l hl => le_norm_corner_sub hz hl
  have hmeet : ∀ u : R.RootSpace × ℂ, squareNorm u.2 < δ → R.rootMap u ∈ Z' →
      u.2.im = 0 ∧ ∀ pq, ∀ z ∈ nearCurves δ, u.1 ≠ R.rootTorus pq z := by
    rintro u hu ((he | he) | he)
    · exact absurd (hrootw u hu he) id
    · obtain ⟨him, hoff⟩ := hcollar.1 u hu he
      exact ⟨him, fun pq z _ => hoff pq z⟩
    · obtain ⟨q, hq, he⟩ := mem_iUnion₂.1 he
      obtain ⟨him, hq'⟩ := htube u hu q hq he
      exact ⟨him, fun pq z hz hu1 => hline pq z
        (hz.imp (fun h => h.trans_le (by linarith [hδ.le])) fun h => h.trans_le (by linarith [hδ.le]))
        q hq (hu1 ▸ hq')⟩
  have hmis : (R.input hfit).Misses Z' :=
    { cap := fun g c u h₁ h₂ he => hupper.2 c u h₁ h₂ (by rwa [unit_smul_eq] at he)
      child := fun g c u hu he => absurd (by rwa [unit_smul_eq] at he) (hupper.1 c u hu)
      root := fun g u hu he => Or.inr ⟨(hmeet u hu (by rwa [unit_smul_eq] at he)).1,
        fun i z _ hz => (hmeet u hu (by rwa [unit_smul_eq] at he)).2 i z hz⟩ }
  have hint : ∀ {e : E}, p e ∉ Zw → e ∈ J.interior E := fun {e} he =>
    ((hloc e).isInteriorPoint_iff (by simp)).2 (by_contra fun hn => he (Or.inr hn))
  have hmap₀ : ∀ u : R.RootSpace × ℂ, squareNorm u.2 < δ → p (Φ₀ u) = R.rootMap u := h.map_root
  have hsmall : ∀ {t}, t ∈ Ico 0 δ → squareNorm (diagPoint t) < δ := fun ht => by
    rw [squareNorm_diagPoint ht.1]; exact ht.2
  have hacross : ∀ (b : Bool) (y : ℝ), torusPoint b y 0 ∈ nearCurves δ := fun b y => by
    cases b <;> simp [torusPoint, nearCurves, hδ.pos]
  have hφ : ∀ c, ∀ u : ℂ × ℂ, ‖u.1‖ < 1 - A.δ → squareNorm u.2 < A.δ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (A.φ₂ c) u := fun c u hu hu' => by
    have hu1 : ‖u.1‖ < 1 := hu.trans_le (by linarith [A.δ_pos.1])
    have hopen : IsOpen {v : ℂ × ℂ | ‖v.1‖ < 1 ∧ squareNorm v.2 < δ} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_squareNorm.comp continuous_snd) continuous_const)
    have hnhds := hopen.mem_nhds (show ‖u.1‖ < 1 ∧ squareNorm u.2 < δ from ⟨hu1, hu'⟩)
    refine (hloc _).of_comp'
      (((A.continuous_φ₂ c).mono fun v hv => ⟨hv.1.le, hv.2⟩).continuousAt hnhds)
      ((R.isLocalDiffeomorphAt_capMap hδ c hu1.le hu').congr_of_eventuallyEq ?_)
    filter_upwards [hnhds] with v hv
    exact h.map_cap c v hv.1.le hv.2
  obtain ⟨t₀, ht₀, K, hK, hKinj, hKi, hKZ, hfeet, hseg, hnull⟩ :=
    R'.exists_node k hp hdim (Radii.rimInLines_lift h) (isLocalDiffeomorph_smul hp hloc) hφ
      (fun u hu => by
        refine hint ?_
        rw [show p (A.φ₀ u) = _ from hmap₀ u hu]
        exact fun he => absurd (hrootw u hu he) id)
      (fun c u hu => hint (by rw [show p (A.φ₁ c u) = _ from h.map_child c u hu]; exact fun he => hupper.1 c u hu (Or.inl (Or.inl he))))
      (fun c u h₁ h₂ => hint (by rw [show p (A.φ₂ c u) = _ from h.map_cap c u h₁ h₂]; exact fun he => hupper.2 c u h₁ h₂ (Or.inl (Or.inl he)))) hk
      (CopyRoutes.isSurfaceCovered_support_of_isLocalDiffeomorph hthin (fun g e => hp.map_smul g)
        hloc k)
      (Radii.isSurfaceCovered_segments h hloc) hZ' (h.misses hp hmis)
      fun c y _ t ht he => (hmeet (R.rootTorus c.1 (torusPoint c.2 y 0), diagPoint t) (hsmall ht)
        (Set.mem_of_eq_of_mem (hmap₀ (R.rootTorus c.1 (torusPoint c.2 y 0), diagPoint t) (hsmall ht)).symm he)).2 c.1 _ (hacross c.2 y) rfl
  have hfoot : ∀ (c : B.Pair × Bool) (y : ℝ),
      p (Φ₀ (R.rootTorus c.1 (torusPoint c.2 y 0), 0)) = B.root.socket (!c.2) c.1 ((y : ℂ), 0) ∧
        Φ₀ (R.rootTorus c.1 (torusPoint c.2 y 0), 0) =
          s' (B.root.socket (!c.2) c.1 ((y : ℂ), 0)) := fun c y => by
    have hval : R.rootMap (R.rootTorus c.1 (torusPoint c.2 y 0), 0) =
        B.root.socket (!c.2) c.1 ((y : ℂ), 0) := by
      rw [Radii.rootMap_rootTorus_line hδ c.1 c.2 y (by simpa [squareNorm] using hδ.pos.le)]
      simp
    exact ⟨(hmap₀ _ (by simpa [squareNorm] using hδ.pos)).trans hval,
      (hℓ (R.rootTorus c.1 (torusPoint c.2 y 0))).trans (congrArg s' hval)⟩
  set core := range fun ν => p (A.φ₀ (ν, 0))
  have hcore : ∀ ν : R.RootSpace, p (A.φ₀ (ν, 0)) = R.rootMap (ν, 0) := fun ν =>
    hmap₀ (ν, 0) (by simpa [squareNorm] using hδ.pos)
  have hKG : ∀ e ∈ K, p e ∈ G₀ → p e ∈ core := fun e he heG => by
    have hnZ := disjoint_left.1 hKZ (mem_image_of_mem p he)
    rcases hG heG with hr | hr
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hr
      rcases B.root.stage_subset_narrow_union_tube R.root_mem i hi with hy | hy
      · exact ⟨⟨i, ⟨p e, hy⟩⟩, (hcore _).trans (Radii.rootMap_zero (R := R) _)⟩
      · exact absurd (Or.inr hy) hnZ
    · exact absurd (Or.inl (Or.inr hr)) hnZ
  refine ⟨K, hK, hKinj, ?_, hKZ.mono_right fun y hy => Or.inl (Or.inl (Or.inl hy)),
    fun e he heG => ?_, fun σ pq => ?_⟩
  · exact fun y hy => by_contra fun hn => disjoint_left.1 hKZ hy (Or.inl (Or.inl (Or.inr hn)))
  · obtain ⟨ν, hν⟩ := hKG e he heG
    obtain ⟨c, y, rfl⟩ := hfeet e he ν hν.symm
    have h0 : diagPoint 0 = 0 := rfl
    obtain ⟨h1, h2⟩ := hfoot c y
    refine ⟨Set.mem_of_eq_of_mem ((congrArg (fun w => p (A.φ₀ (_, w))) h0).trans h1)
      (mem_iUnion₂.2 ⟨_, _, mem_range_self y⟩), ?_⟩
    rw [← heqs _ heG]
    exact ((congrArg (fun w => A.φ₀ (_, w)) h0).trans h2).trans
      (congrArg s' ((congrArg (fun w => p (A.φ₀ (_, w))) h0).trans h1).symm)
  · set c : A.ι × Bool := (pq, !σ)
    have hq : ∀ y, ∀ t ∈ Icc 0 t₀,
        p (A.φ₀ (A.σ c.1 (torusPoint c.2 y 0), diagPoint t)) =
          R.rootMap (R.rootTorus pq (torusPoint (!σ) y 0), diagPoint t) := fun y t ht =>
      hmap₀ _ (hsmall ⟨ht.1, ht.2.trans_lt ht₀.2⟩)
    have hoff : ∀ y, ∀ t ∈ Ioc 0 t₀, R.rootMap (R.rootTorus pq (torusPoint (!σ) y 0),
        diagPoint t) ∈ p '' K \ core := fun y t ht => by
      have hmem := hseg c y t ⟨ht.1.le, ht.2⟩
      rw [← hq y t ⟨ht.1.le, ht.2⟩]
      refine ⟨mem_image_of_mem p hmem, fun ⟨ν, hν⟩ => ?_⟩
      obtain ⟨c', y', he⟩ := hfeet _ hmem ν hν.symm
      obtain ⟨-, heq⟩ := A.eq_root_root 1 _ (A.σ c'.1 (torusPoint c'.2 y' 0), diagPoint 0)
        (hsmall ⟨ht.1.le, ht.2.trans_lt ht₀.2⟩) (hsmall ⟨le_rfl, hδ.pos⟩)
        (he.trans (one_smul G _).symm)
      exact ht.1.ne' (congrArg (fun u => u.2.re) heq)
    obtain ⟨w, hw0, -, hwnull, hwseg⟩ := Radii.exists_isNullIn_socket hδ pq (!σ)
      (t := t₀) ⟨ht₀.1, ht₀.2.le⟩ (T := p '' K \ core) (fun y => hoff y t₀ ⟨ht₀.1, le_rfl⟩) fun γ hγ =>
        hnull c γ fun y _ => (hγ y).trans (hq y t₀ ⟨ht₀.1.le, le_rfl⟩).symm
    rw [Bool.not_not] at hwnull hwseg
    refine ⟨w, hw0, fun t r hr => ?_, fun t r hr hG' => ?_, hwnull.mono fun y hy => ⟨hy.1, ?_⟩⟩
    · have hrt : r * t₀ ∈ Icc 0 t₀ :=
        ⟨mul_nonneg hr.1 ht₀.1.le, mul_le_of_le_one_left ht₀.1.le hr.2⟩
      rw [hwseg t r hr, ← hq t _ hrt]
      exact mem_image_of_mem p (hseg c t _ hrt)
    · obtain ⟨⟨e, he, hpe⟩, hnc⟩ := hoff t (r * t₀)
        ⟨mul_pos hr.1 ht₀.1, mul_le_of_le_one_left ht₀.1.le hr.2⟩
      rw [hwseg t r (Ioc_subset_Icc_self hr), ← hpe] at hG'
      exact hnc (hpe ▸ hKG e he hG')
    · obtain ⟨e, he, rfl⟩ := hy.1
      exact fun hyG => hy.2 (hKG e he hyG)

end CappedBody

end DiscEmbedding

end
