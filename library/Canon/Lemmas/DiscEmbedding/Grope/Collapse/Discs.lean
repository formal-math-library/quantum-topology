/-
Plumbed discs squeeze onto an arc union through their double points.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Collapse.Stage

/-!
# Plumbed discs squeeze onto a graph

Each of a family of plumbed discs, which may meet themselves and one another, squeezes from its
free edge onto an arc union through its double points and any given points of it.  The squeeze of one
disc is read off in its thickening, cut down to a region where the thickening is injective: near
a preimage of a double point that is the region less steep than the other sheet.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_squeezesOnto_discImage`.
* `DiscEmbedding.PlumbedDiscs.exists_squeezesOnto_discImage_arcs`: the squeeze of a disc onto
  given arcs.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace PlumbedDiscs

variable {ι : Type*} (D : PlumbedDiscs J M ι)

/-- The preimages of double points on the disc `i`. -/
private def preimages (i : ι) : Finset ℂ :=
  open Classical in
  ((D.pairs.filter fun pq => pq.1.1 = i).image fun pq => pq.1.2) ∪
    (D.pairs.filter fun pq => pq.2.1 = i).image fun pq => pq.2.2

private theorem fst_mem_preimages {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ D.pairs) :
    pq.1.2 ∈ D.preimages pq.1.1 := by
  simp only [preimages, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  exact Or.inl ⟨pq, ⟨h, rfl⟩, rfl⟩

private theorem snd_mem_preimages {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ D.pairs) :
    pq.2.2 ∈ D.preimages pq.2.1 := by
  simp only [preimages, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  exact Or.inr ⟨pq, ⟨h, rfl⟩, rfl⟩

private theorem norm_lt_one_of_mem_preimages {i : ι} {p : ℂ} (hp : p ∈ D.preimages i) :
    ‖p‖ < 1 := by
  simp only [preimages, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hp
  rcases hp with ⟨pq, ⟨h, -⟩, rfl⟩ | ⟨pq, ⟨h, -⟩, rfl⟩
  · linarith [(D.norm_pairs pq h).1, D.radius_pos]
  · linarith [(D.norm_pairs pq h).2, D.radius_pos]

/-- Two points of the discs with one image are equal or are two preimages of a double point. -/
private theorem eq_or_mem_preimages {i j : ι} {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (he : D.toFun i (x, 0) = D.toFun j (y, 0)) :
    (i = j ∧ x = y) ∨ (x ∈ D.preimages i ∧ y ∈ D.preimages j) := by
  have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
  obtain ⟨hij, hxy, -⟩ | ⟨pq, h, ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩⟩ :=
    PlumbedDiscs.eq_cases (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hy) h0 h0 he
  · exact Or.inl ⟨hij, hxy⟩
  · rw [sheetFlip_zero, add_zero] at h1 h2
    exact Or.inr ⟨h1 ▸ D.fst_mem_preimages h, h2 ▸ D.snd_mem_preimages h⟩
  · rw [sheetFlip_zero, add_zero] at h1 h2
    exact Or.inr ⟨h2 ▸ D.snd_mem_preimages h, h1 ▸ D.fst_mem_preimages h⟩

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- Near the disc the thickening makes no identifications but the plumbings: some neighbourhood
of it holds any two points with one image equal or in the boxes of a pair. -/
private theorem exists_nhd (i : ι) : ∃ U : Set (ℂ × ℂ), IsOpen U ∧
    closedBall 0 1 ×ˢ {0} ⊆ U ∧ U ⊆ ball 0 2 ×ˢ ball 0 D.radius ∧
    ∀ z ∈ U, ∀ z' ∈ U, D.toFun i z = D.toFun i z' → z = z' ∨
      (z.1 ∈ closedBall (0 : ℂ) 1 ∧ z'.1 ∈ closedBall (0 : ℂ) 1) := by
  set q := D.toFun i
  set S : Set (ℂ × ℂ) := closedBall 0 1 ×ˢ {0}
  have hS : IsCompact S := (isCompact_closedBall 0 1).prod isCompact_singleton
  set Ω : Set (ℂ × ℂ) := ball 0 2 ×ˢ ball 0 D.radius with hΩ
  have hΩo : IsOpen Ω := isOpen_ball.prod isOpen_ball
  have hSΩ : S ⊆ Ω := fun z hz => ⟨closedBall_subset_ball one_lt_two hz.1, by
    rw [show z.2 = 0 from hz.2]; simpa using D.radius_pos⟩
  set K : Set (ℂ × ℂ) := closedBall 0 (3 / 2) ×ˢ closedBall 0 (D.radius / 2) with hK
  have hKΩ : K ⊆ Ω := prod_mono (closedBall_subset_ball (by norm_num))
    (closedBall_subset_ball (by linarith [D.radius_pos]))
  choose O hzO hOo hOinj using fun z : Ω => show ∃ O : Set (ℂ × ℂ),
      (z : ℂ × ℂ) ∈ O ∧ IsOpen O ∧ InjOn q O by
    obtain ⟨Φ, hΦz, hΦq⟩ := D.isLocalDiffeomorphAt_toFun i z.2
    exact ⟨Φ.source, hΦz, Φ.open_source,
      fun a ha b hb h => Φ.toPartialEquiv.injOn ha hb ((hΦq ha).symm.trans (h.trans (hΦq hb)))⟩
  set G : Set ((ℂ × ℂ) × (ℂ × ℂ)) := (⋃ z, O z ×ˢ O z) ∪
    {zz | zz.1.1 ∈ ball (0 : ℂ) 1 ∧ zz.2.1 ∈ ball (0 : ℂ) 1} with hG
  have hGo : IsOpen G := (isOpen_iUnion fun z => (hOo z).prod (hOo z)).union
    ((isOpen_ball.preimage (continuous_fst.comp continuous_fst)).inter
      (isOpen_ball.preimage (continuous_fst.comp continuous_snd)))
  set B : Set ((ℂ × ℂ) × (ℂ × ℂ)) := ((K ×ˢ K) ∩ {zz | q zz.1 = q zz.2}) \ G with hB
  have hKc : IsCompact K := (isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _)
  have hqc : ContinuousOn q K := (D.contMDiffOn i).continuousOn.mono hKΩ
  have hBc : IsClosed B := by
    have hc : ContinuousOn (fun zz : (ℂ × ℂ) × (ℂ × ℂ) => (q zz.1, q zz.2)) (K ×ˢ K) :=
      (hqc.comp continuous_fst.continuousOn fun zz h => h.1).prodMk
        (hqc.comp continuous_snd.continuousOn fun zz h => h.2)
    exact (hc.preimage_isClosed_of_isClosed (hKc.prod hKc).isClosed isClosed_diagonal).sdiff hGo
  have hBS : S ×ˢ S ⊆ Bᶜ := by
    rintro ⟨⟨x, v⟩, y, w⟩ ⟨hz, hz'⟩ ⟨⟨-, he⟩, hnG⟩
    obtain ⟨hx, rfl : v = 0⟩ := hz
    obtain ⟨hy, rfl : w = 0⟩ := hz'
    dsimp only at hx hy
    rcases D.eq_or_mem_preimages (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hy) he
      with ⟨-, rfl⟩ | ⟨hpx, hpy⟩
    · exact hnG (Or.inl (mem_iUnion.2 ⟨⟨(x, 0), hSΩ ⟨hx, rfl⟩⟩, hzO _, hzO _⟩))
    · exact hnG (Or.inr ⟨mem_ball_zero_iff.2 (D.norm_lt_one_of_mem_preimages hpx),
        mem_ball_zero_iff.2 (D.norm_lt_one_of_mem_preimages hpy)⟩)
  obtain ⟨U₁, U₂, hU₁, hU₂, hSU₁, hSU₂, hU⟩ :=
    generalized_tube_lemma hS hS hBc.isOpen_compl hBS
  refine ⟨U₁ ∩ U₂ ∩ (ball 0 (3 / 2) ×ˢ ball 0 (D.radius / 2)),
    (hU₁.inter hU₂).inter (isOpen_ball.prod isOpen_ball),
    fun z hz => ⟨⟨hSU₁ hz, hSU₂ hz⟩, closedBall_subset_ball (by norm_num) hz.1, by
      rw [show z.2 = 0 from hz.2]; simpa using D.radius_pos⟩,
    fun z hz => hKΩ (prod_mono ball_subset_closedBall ball_subset_closedBall hz.2),
    fun z hz z' hz' he => ?_⟩
  by_cases hg : (z, z') ∈ G
  · rcases hg with hg | hg
    · obtain ⟨w, hw⟩ := mem_iUnion.1 hg
      exact Or.inl (hOinj w hw.1 hw.2 he)
    · exact Or.inr ⟨ball_subset_closedBall hg.1, ball_subset_closedBall hg.2⟩
  · exact absurd ⟨⟨⟨prod_mono ball_subset_closedBall ball_subset_closedBall hz.2,
      prod_mono ball_subset_closedBall ball_subset_closedBall hz'.2⟩, he⟩, hg⟩
      (hU (mk_mem_prod hz.1.1 hz'.1.2))

/-- A planar squeeze onto a set through all preimages of double points squeezes the disc onto
its image. -/
private theorem squeezesOnto_disc (i : ι) {L : Set ℂ} (hLk : L ⊆ closedBall 0 1)
    (hLs : ∀ p ∈ D.preimages i, p ∈ L)
    (hsq : SqueezesOnto 𝓘(ℝ, ℂ × ℂ) (closedBall 0 1 ×ˢ ({0} : Set ℂ)) (L ×ˢ ({0} : Set ℂ))) :
    SqueezesOnto J (D.disc i) ((fun x => D.toFun i (x, 0)) '' L) := by
  set P := D.preimages i
  obtain ⟨U, hUo, hSU, hUΩ, hUeq⟩ := D.exists_nhd i
  set W : Set (ℂ × ℂ) := U ∩ {z | ∀ p ∈ P, ‖z.2‖ < ‖z.1 - p‖} with hW
  have hWo : IsOpen W := by
    refine hUo.inter ?_
    have : {z : ℂ × ℂ | ∀ p ∈ P, ‖z.2‖ < ‖z.1 - p‖} = ⋂ p ∈ P, {z | ‖z.2‖ < ‖z.1 - p‖} := by
      ext z; simp
    rw [this]
    exact isOpen_biInter_finset fun p _ => isOpen_lt (by fun_prop) (by fun_prop)
  have hflat : ∀ z ∈ U, ∀ z' ∈ U, D.toFun i z = D.toFun i z' → z = z' ∨
      ∃ p ∈ P, ∃ p' ∈ P, ‖z.1 - p‖ = ‖z'.2‖ ∧ ‖z'.1 - p'‖ = ‖z.2‖ := by
    rintro ⟨x, v⟩ hz ⟨y, w⟩ hz' he
    rcases hUeq _ hz _ hz' he with h | ⟨hx, hy⟩
    · exact Or.inl h
    obtain ⟨-, rfl, rfl⟩ | ⟨pq, h, ⟨h1, h2, hxp, hyp⟩ | ⟨h1, h2, hyp, hxp⟩⟩ :=
      PlumbedDiscs.eq_cases hx hy (mem_ball_zero_iff.1 (hUΩ hz).2)
        (mem_ball_zero_iff.1 (hUΩ hz').2) he
    · exact Or.inl rfl
    · refine Or.inr ⟨_, h1 ▸ D.fst_mem_preimages h, _, h2 ▸ D.snd_mem_preimages h, ?_, ?_⟩
      · rw [hxp, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]
      · rw [hyp, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]
    · refine Or.inr ⟨_, h1 ▸ D.snd_mem_preimages h, _, h2 ▸ D.fst_mem_preimages h, ?_, ?_⟩
      · rw [hxp, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]
      · rw [hyp, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]
  have hinj : InjOn (D.toFun i) W := fun z hz z' hz' he => by
    rcases hflat z hz.1 z' hz'.1 he with h | ⟨p, hp, p', hp', h1, h2⟩
    · exact h
    · linarith [hz.2 p hp, hz'.2 p' hp']
  have := hsq.image (isOpen_ball.prod isOpen_ball) hWo
    (fun z hz => D.isLocalDiffeomorphAt_toFun i hz) (inter_subset_left.trans hUΩ) hinj
    (prod_mono hLk subset_rfl)
    (fun z hz => hUΩ (hSU ⟨hz.1, hz.2⟩))
    (fun z hz => ⟨hSU ⟨hz.1.1, hz.1.2⟩, fun p hp => by
      rw [show z.2 = 0 from hz.1.2, norm_zero, norm_pos_iff, sub_ne_zero]
      exact fun he => hz.2 ⟨he ▸ hLs p hp, hz.1.2⟩⟩)
    (fun z hz hzL => by
      obtain ⟨z', ⟨hz'L, hz'0⟩, he⟩ := hzL
      rcases hflat z hz.1 z' (hSU ⟨hLk hz'L, hz'0⟩) he.symm with h | ⟨p, hp, p', hp', h1, h2⟩
      · rw [h]
        exact ⟨hz'L, hz'0⟩
      · rw [show z'.2 = 0 from hz'0, norm_zero] at h1
        linarith [hz.2 p hp, norm_nonneg z.2])
  rw [prod_singleton, prod_singleton, image_image, image_image] at this
  exact this

/-- One disc squeezes onto an arc union through its double points and given points. -/
private theorem exists_squeezesOnto_disc (i : ι) (F : Finset ℂ) :
    ∃ L : Set ℂ, IsArcUnion 𝓘(ℝ, ℂ) L ∧ L ⊆ closedBall 0 1 ∧ (∀ p ∈ D.preimages i, p ∈ L) ∧
      (∀ f ∈ F, ‖f‖ ≤ 1 → f ∈ L) ∧
      SqueezesOnto J (D.disc i) ((fun x => D.toFun i (x, 0)) '' L) := by
  set P := D.preimages i
  have hk : keptDisc P 0 = closedBall 0 1 := by ext x; simp [keptDisc]
  obtain ⟨L, ⟨-, hLk, hLs, hLF, A, hA, hL, -⟩, hsq⟩ := exists_isDiscSpine (P := P) F le_rfl
    (fun p hp => by simpa using D.norm_lt_one_of_mem_preimages (i := i) hp)
    (fun p _ p' _ hne => by simpa using sub_ne_zero.2 hne)
  have hLP : (⋃ p ∈ P, sphere p (0 : ℝ)) = (P : Set ℂ) := by ext x; simp
  have hLu : IsArcUnion 𝓘(ℝ, ℂ) L := by
    rw [hL, hLP]
    exact (IsArcUnion.of_finite P.finite_toSet).union hA (P.finite_toSet.inter_of_left A)
  exact ⟨L, hLu, hk ▸ hLk, fun p hp => hLs p hp (by simp),
    fun f hf hf1 => hLF f hf (hk ▸ mem_closedBall_zero_iff.2 hf1),
    D.squeezesOnto_disc i (hk ▸ hLk) (fun p hp => hLs p hp (by simp)) (hk ▸ hsq)⟩

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
/-- The image on a disc of an arc union in the closed unit disc is an arc union. -/
private theorem isArcUnion_image_disc (i : ι) {L : Set ℂ} (hL : IsArcUnion 𝓘(ℝ, ℂ) L)
    (hL1 : L ⊆ closedBall 0 1) : IsArcUnion J ((fun x => D.toFun i (x, 0)) '' L) :=
  hL.image
    (fun x hx => (D.contMDiffAt_disc i
      ((mem_closedBall_zero_iff.1 (hL1 hx)).trans_lt one_lt_two)).1)
    (fun x hx => (D.contMDiffAt_disc i
      ((mem_closedBall_zero_iff.1 (hL1 hx)).trans_lt one_lt_two)).2)
    ((D.preimages i).finite_toSet.subset fun x ⟨hx, y, hy, hne, he⟩ => by
      rcases D.eq_or_mem_preimages (mem_closedBall_zero_iff.1 (hL1 hy))
        (mem_closedBall_zero_iff.1 (hL1 hx)) he with ⟨-, h⟩ | ⟨-, h⟩
      exacts [(hne h).elim, h])

/-- One disc of plumbed discs squeezes onto an arc union through given points of it. -/
theorem exists_squeezesOnto_discImage (i : ι) (F : Finset ℂ) :
    ∃ A : Set M, IsArcUnion J A ∧ A ⊆ D.disc i ∧
      (∀ f ∈ F, ‖f‖ ≤ 1 → D.toFun i (f, 0) ∈ A) ∧ SqueezesOnto J (D.disc i) A := by
  obtain ⟨L, hL, hL1, -, hLF, hsq⟩ := D.exists_squeezesOnto_disc i F
  exact ⟨_, D.isArcUnion_image_disc i hL hL1, image_mono hL1,
    fun f hf hf1 => mem_image_of_mem _ (hLF f hf hf1), hsq⟩

/-- **A disc squeezes onto given arcs** and an arc union through given points of its rim, when
a diffeomorphism of the plane fixed outside the disc carries real intervals to the arcs and real
numbers to all preimages of double points on the disc. -/
theorem exists_squeezesOnto_discImage_arcs (i : ι) (φ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
    (hφ : ∀ x : ℂ, 1 ≤ ‖x‖ → φ x = x)
    (hreal : ∀ pq ∈ D.pairs, (pq.1.1 = i → (φ.symm pq.1.2).im = 0) ∧
      (pq.2.1 = i → (φ.symm pq.2.2).im = 0))
    {μ : Type*} [Finite μ] (a b : μ → ℝ) (hab : ∀ c, -1 ≤ a c ∧ b c ≤ 1)
    {F : Set M} (hF : F.Finite) (hFR : F ⊆ D.rim i) :
    ∃ A : Set M, IsArcUnion J A ∧ A ⊆ D.disc i ∧ F ⊆ A ∧
      (∀ c, (A ∩ (fun x => D.toFun i (x, 0)) ''
        (φ '' (Complex.ofReal '' Icc (a c) (b c)))).Finite) ∧
      SqueezesOnto J (D.disc i) ((⋃ c, (fun x => D.toFun i (x, 0)) ''
        (φ '' (Complex.ofReal '' Icc (a c) (b c)))) ∪ A) := by
  classical
  set q : ℂ → M := fun x => D.toFun i (x, 0)
  have hball : ∀ x, ‖φ x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun x => by
    refine ⟨fun h => le_of_not_gt fun hx => ?_, fun h => le_of_not_gt fun hx => ?_⟩
    · rw [hφ x hx.le] at h
      exact hx.not_ge h
    · rw [φ.injective (hφ (φ x) hx.le)] at hx
      exact hx.not_ge h
  obtain ⟨F₀, hF₀, hF₀fin, rfl⟩ : ∃ F₀ ⊆ sphere (0 : ℂ) 1, F₀.Finite ∧ q '' F₀ = F := by
    choose f hf hfq using fun y : F => hFR y.2
    have := hF.to_subtype
    exact ⟨range f, range_subset_iff.2 hf, finite_range f, by
      rw [← range_comp, show q ∘ f = Subtype.val from funext hfq, Subtype.range_coe]⟩
  have hunit : ∀ f ∈ hF₀fin.toFinset, ‖f‖ = 1 := fun f hf =>
    mem_sphere_zero_iff_norm.1 (hF₀ (hF₀fin.mem_toFinset.1 hf))
  obtain ⟨A, hA, hA1, hFA, hAI, haxis, hsq⟩ :=
    exists_squeezesOnto_intervals a b hab (F := hF₀fin.toFinset) hunit
  set I : μ → Set ℂ := fun c => Complex.ofReal '' Icc (a c) (b c)
  have hI1 : ∀ c, I c ⊆ closedBall 0 1 := by
    rintro c _ ⟨x, hx, rfl⟩
    simpa [abs_le] using (⟨(hab c).1.trans hx.1, hx.2.trans (hab c).2⟩ : -1 ≤ x ∧ x ≤ 1)
  have himg : φ '' closedBall (0 : ℂ) 1 = closedBall 0 1 := by
    ext y
    simp only [mem_image, mem_closedBall_zero_iff]
    exact ⟨fun ⟨x, hx, he⟩ => he ▸ (hball x).2 hx,
      fun hy => ⟨φ.symm y, (hball _).1 (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply y⟩⟩
  have hmaps : φ '' A ⊆ closedBall 0 1 := (image_mono hA1).trans himg.subset
  have hφA : IsArcUnion 𝓘(ℝ, ℂ) (φ '' A) := hA.image
    (fun x _ => φ.contMDiff x)
    (fun x _ => (φ.mfderivToContinuousLinearEquiv (by simp) x).injective)
    (finite_empty.subset fun x ⟨_, y, _, hne, he⟩ => (hne (φ.injective he)).elim)
  have hreal' : ∀ p ∈ D.preimages i, p ∈ φ '' ((⋃ c, I c) ∪ A) := fun p hp => by
    refine ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩
    have h1 : ‖φ.symm p‖ ≤ 1 :=
      (hball _).1 (by rw [φ.apply_symm_apply]; exact (D.norm_lt_one_of_mem_preimages hp).le)
    have him : (φ.symm p).im = 0 := by
      simp only [preimages, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hp
      rcases hp with ⟨pq, ⟨h, he⟩, rfl⟩ | ⟨pq, ⟨h, he⟩, rfl⟩
      exacts [(hreal pq h).1 he, (hreal pq h).2 he]
    exact haxis ⟨(φ.symm p).re, abs_le.1 ((Complex.abs_re_le_norm _).trans h1),
      Complex.ext rfl (by simp [him])⟩
  refine ⟨q '' (φ '' A), D.isArcUnion_image_disc i hφA hmaps, image_mono hmaps, ?_,
    fun c => ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact mem_image_of_mem _ ⟨f, hFA (hF₀fin.mem_toFinset.2 hf),
      hφ f (mem_sphere_zero_iff_norm.1 (hF₀ hf)).ge⟩
  · refine ((((hAI c).image φ).union (D.preimages i).finite_toSet).image q).subset ?_
    rintro _ ⟨⟨x, hx, rfl⟩, y, hy, he⟩
    refine mem_image_of_mem q ?_
    rcases D.eq_or_mem_preimages (mem_closedBall_zero_iff.1 (hmaps hx))
      (mem_closedBall_zero_iff.1 ((image_mono (hI1 c)).trans himg.subset hy)) he.symm
      with ⟨-, rfl⟩ | ⟨hp, -⟩
    · exact Or.inl (by rw [image_inter (f := φ) φ.injective]; exact ⟨hx, hy⟩)
    · exact Or.inr hp
  · have hφs : ContDiff ℝ ∞ φ := φ.contMDiff.contDiff
    have hψs : ContDiff ℝ ∞ φ.symm := φ.symm.contMDiff.contDiff
    let e : (ℂ × ℂ) ≃ₘ⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ (ℂ × ℂ) :=
      { toFun := fun z => (φ z.1, z.2), invFun := fun z => (φ.symm z.1, z.2)
        left_inv := fun z => by simp, right_inv := fun z => by simp
        contMDiff_toFun := ((hφs.comp contDiff_fst).prodMk contDiff_snd).contMDiff
        contMDiff_invFun := ((hψs.comp contDiff_fst).prodMk contDiff_snd).contMDiff }
    have hpre : ∀ S : Set ℂ, e '' (S ×ˢ ({0} : Set ℂ)) = (φ '' S) ×ˢ ({0} : Set ℂ) := fun S => by
      rw [prod_singleton, prod_singleton, image_image, image_image]
      rfl
    have hLb : (⋃ c, I c) ∪ A ⊆ closedBall 0 1 := union_subset (iUnion_subset hI1) hA1
    have := hsq.image_of_injOn (q := e) ((isCompact_closedBall 0 1).prod isCompact_singleton)
      e.injective.injOn isOpen_univ (subset_univ _) (fun z _ => e.isLocalDiffeomorph z)
      (prod_mono hLb subset_rfl)
    rw [hpre, hpre, himg] at this
    have h := D.squeezesOnto_disc i ((image_mono hLb).trans himg.subset) hreal' this
    rwa [image_union, image_union, image_iUnion, image_iUnion] at h

end PlumbedDiscs

end DiscEmbedding
