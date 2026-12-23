/-
Embeddings of half-open cylinders are straightened at axes.
-/
import Canon.Lemmas.DefectTQFT.Bord.Proofs.BareEdge
import Canon.Lemmas.DefectTQFT.Bord.StarEmbedding
import Canon.Lemmas.Topology.EndProduct.Remainder

/-!
# Axes of half-open cylinders

Let an embedding of half-open cylinders on surfaces keep the lines over finitely many points.  A
homeomorphism that keeps these lines makes its image, near them, the part below one height.

## Main results

* `EndProduct.IsEndEmbedding.exists_axis`: the line in the source over a point.
* `EndProduct.exists_isotopy_straight`: the isotopy near one line.
* `EndProduct.exists_homeomorph_straight`: the homeomorphism.
-/

open Set Topology Filter Metric DefectTQFT DecompositionSpace
open scoped unitInterval

namespace EndProduct

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {k : Y × Ioo (0 : ℝ) 2 → X × Ioc (0 : ℝ) 1}

/-- The lines over the points of a finite set that the embedding keeps come from lines. -/
theorem IsEndEmbedding.exists_axis [CompactSpace X] [T1Space X] (hk : IsOpenEmbedding k)
    (hj : IsEndEmbedding (k ∘ inclusion)) {B : Set X} {B' : Set Y} (hB : B.Finite)
    (hkB : ∀ q, (k q).1 ∈ B ↔ q.1 ∈ B') {x : X} (hx : x ∈ B) :
    ∃ y, (∀ q, (k q).1 = x ↔ q.1 = y) ∧ StrictMono fun t => (k (y, t)).2 := by
  have : PreconnectedSpace (Ioo (0 : ℝ) 2) := Subtype.preconnectedSpace isPreconnected_Ioo
  let one : Ioo (0 : ℝ) 2 := ⟨1, one_pos, one_lt_two⟩
  have hc (y : Y) : Continuous fun t => k (y, t) := hk.continuous.comp (by fun_prop)
  have hconst {q : Y × Ioo (0 : ℝ) 2} (hq : (k q).1 = x) (t) : (k (q.1, t)).1 = x := by
    by_contra h
    refine (isPreconnected_range (continuous_fst.comp (hc q.1))).infinite_of_nontrivial
      ⟨_, ⟨t, rfl⟩, _, ⟨q.2, rfl⟩, h.comp (Eq.trans · hq)⟩ (hB.subset ?_)
    rintro _ ⟨t, rfl⟩
    exact (hkB _).2 ((hkB q).1 (hq ▸ hx))
  have hlt (q : Y × Ioo (0 : ℝ) 2) {c : ℝ} (h0 : 0 < c) :
      ∃ t : Ioc (0 : ℝ) 1, ((k (inclusion (q.1, t))).2 : ℝ) < c :=
    (hj.exists_forall_apply_lt h0).imp fun t h => h (q.1, t) le_rfl
  obtain ⟨ε, hε, h⟩ := hj.exists_mem_range
  obtain ⟨q, hq⟩ := h (x, ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _⟩)
    ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hq1 : (k (inclusion q)).1 = x := congrArg Prod.fst hq
  have hfst (t) : (k (q.1, t)).1 = x := hconst hq1 t
  refine ⟨q.1, fun p => ⟨fun hp => ?_, fun hp => ?_⟩, ?_⟩
  · obtain ⟨t, ht⟩ := hlt p (k (q.1, one)).2.2.1
    obtain ⟨s, hs⟩ := hlt (inclusion q) (k (inclusion (p.1, t))).2.2.1
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge (continuous_snd.comp (hc q.1))
      ⟨_, hs.le⟩ ⟨one, ht.le⟩
    have h1 : k (q.1, u) = k (inclusion (p.1, t)) :=
      Prod.ext ((hfst u).trans (hconst hp _).symm) hu
    exact (congrArg Prod.fst (hk.injective h1)).symm
  · rw [← hfst p.2, ← hp]
  · have : Inhabited (Ioo (0 : ℝ) 2) := ⟨one⟩
    refine ((continuous_snd.comp (hc q.1)).strictMono_of_inj fun t t' h => ?_).resolve_right
      fun h => ?_
    · exact congrArg Prod.snd (hk.injective (Prod.ext ((hfst t).trans (hfst t').symm) h))
    · obtain ⟨t, ht⟩ := hlt (inclusion q) (k (q.1, one)).2.2.1
      exact ht.not_ge (h.antitone (show (inclusion (q.1, t)).2 ≤ one from t.2.2))

/-- A solid cylinder around a line, given by a plane chart and heights. -/
def axisCylinder (ψ : ℂ → X) (α : I → Ioc (0 : ℝ) 1) (w : closedBall (0 : ℂ) 1 × I) :
    X × Ioc (0 : ℝ) 1 :=
  (ψ w.1, α w.2)

theorem isOpen_axisCylinder {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ) {α : I → Ioc (0 : ℝ) 1}
    (hα : Continuous α) (hm : StrictMono α) : IsOpen (axisCylinder ψ α '' cylinderInterior) := by
  convert (hψ.isOpenMap _ (isOpen_ball (x := (0 : ℂ)) (ε := 1))).prod
    (isOpen_Ioo (a := α 0) (b := α 1)) using 1
  ext p
  constructor
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨w.1, mem_ball_zero_iff.2 h1, rfl⟩, hm (unitInterval.pos_iff_ne_zero.2 h2),
      hm (unitInterval.lt_one_iff_ne_one.2 h3)⟩
  · rintro ⟨⟨z, hz, hzp⟩, h1, h2⟩
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hα ⟨0, h1.le⟩ ⟨1, h2.le⟩
    refine ⟨(⟨z, ball_subset_closedBall hz⟩, s), ⟨mem_ball_zero_iff.1 hz, ?_, ?_⟩,
      Prod.ext hzp hs⟩
    · rintro rfl
      exact h1.ne hs
    · rintro rfl
      exact h2.ne' hs

/-- An isotopy of a solid cylinder makes an embedding of half-open cylinders straight near a point
of a line. -/
theorem exists_isotopy_straight (hk : IsOpenEmbedding k) {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ)
    {φ : ℂ → Y} (hφ : IsOpenEmbedding φ) (hax : ∀ q, (k q).1 = ψ 0 ↔ q.1 = φ 0)
    (hmono : StrictMono fun t => (k (φ 0, t)).2) {r : ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₀ < 1)
    (hr0 : ((k (φ 0, ⟨t₀, ht₀, ht₁.trans one_lt_two⟩)).2 : ℝ) < r)
    (hr1 : r ≤ (k (φ 0, ⟨1, one_pos, one_lt_two⟩)).2) :
    ∃ (α : I → Ioc (0 : ℝ) 1) (Φ : SupportedIsotopy (closedBall (0 : ℂ) 1 × I) cylinderInterior),
      Continuous α ∧ StrictMono α ∧ (α cylinderMiddle.2 : ℝ) = r ∧ (α 1 : ℝ) < 1 ∧
      (∀ t w, ((Φ.slice t w).1 : ℂ) = 0 ↔ (w.1 : ℂ) = 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ w in 𝓝 cylinderMiddle, ∃ w' q, axisCylinder ψ α w' = k q ∧
        Φ.slice 1 w' = w ∧ (q.2 : ℝ) = 1 + c * (w.2 - 1 / 2) := by
  have hc : 0 < 2 * (1 - t₀) := by linarith
  let β (s : I) : Ioo (0 : ℝ) 2 := ⟨1 + 2 * (1 - t₀) * (s - 1 / 2),
    by nlinarith [mul_nonneg hc.le s.2.1], by nlinarith [mul_le_mul_of_nonneg_left s.2.2 hc.le]⟩
  have hβ : Continuous β := by fun_prop
  have hβm : StrictMono β := fun s s' h => Subtype.mk_lt_mk.2 (by
    have h1 : (s : ℝ) < s' := h
    nlinarith)
  have hβ0 : β 0 = ⟨t₀, ht₀, ht₁.trans one_lt_two⟩ := Subtype.ext (by simp [β]; ring)
  have hβ2 : β cylinderMiddle.2 = ⟨1, one_pos, one_lt_two⟩ :=
    Subtype.ext (by simp [β, cylinderMiddle])
  let a (t : Ioo (0 : ℝ) 2) : Ioc (0 : ℝ) 1 := (k (φ 0, t)).2
  have ha : Continuous a := continuous_snd.comp (hk.continuous.comp (by fun_prop))
  have hm0 : cylinderMiddle.2 < 1 := Subtype.mk_lt_mk.2 (by norm_num)
  have hr2 : r < a (β 1) := by
    have h1 := hmono (hβm hm0)
    rw [hβ2] at h1
    exact hr1.trans_lt h1
  -- the heights
  obtain ⟨g, hg, hg0, hg1, hg2⟩ := StratifiedComplex.exists_radius (sub_pos.2 (hβ0 ▸ hr0))
    (sub_lt_sub_right hr2 (a (β 0) : ℝ))
  let α (s : I) : Ioc (0 : ℝ) 1 := ⟨a (β 0) + g (2 * s),
    add_pos_of_pos_of_nonneg (a (β 0)).2.1 (hg0.symm.trans_le (hg.monotone (by linarith [s.2.1]))),
    by linarith [hg.monotone (show 2 * (s : ℝ) ≤ 2 by linarith [s.2.2]), (a (β 1)).2.2]⟩
  have hα : Continuous α := by fun_prop
  have hαm : StrictMono α := fun s s' h => Subtype.mk_lt_mk.2 (by
    have h1 : (s : ℝ) < s' := h
    linarith [hg (show 2 * (s : ℝ) < 2 * s' by linarith)])
  have hα0 : α 0 = a (β 0) := Subtype.ext (by simp [α, hg0])
  have hα1 : α 1 = a (β 1) := Subtype.ext (by simp [α, hg2])
  have hα2 : (α cylinderMiddle.2 : ℝ) = r := by simp [α, cylinderMiddle, hg1]
  obtain ⟨μ, hμ⟩ := exists_orderIso_of_forall_mem_range (γ := fun s => a (β s)) (γ' := α)
    (ha.comp hβ) (hmono.injective.comp hβm.injective) hα hαm.injective hα0.symm hα1.symm
    fun s => mem_range_of_exists_le_of_exists_ge hα
      ⟨0, hα0.trans_le (hmono.monotone (hβm.monotone s.2.1))⟩
      ⟨1, (hmono.monotone (hβm.monotone s.2.2)).trans_eq hα1.symm⟩
  -- the embedding read in two solid cylinders
  let e (w : closedBall (0 : ℂ) 1 × I) : Y × Ioo (0 : ℝ) 2 := (φ w.1, β w.2)
  have he : Continuous e := (hφ.continuous.comp (by fun_prop)).prodMk (hβ.comp continuous_snd)
  have hei : Function.Injective e := fun w w' h => Prod.ext
    (Subtype.ext (hφ.injective (congrArg Prod.fst h))) (hβm.injective (congrArg Prod.snd h))
  have he' : IsEmbedding (axisCylinder ψ α) := (hψ.isEmbedding.comp .subtypeVal).prodMap
    (hα.isClosedEmbedding hαm.injective).isEmbedding
  have : Nonempty (closedBall (0 : ℂ) 1 × I) := ⟨cylinderMiddle⟩
  let U : Set (closedBall (0 : ℂ) 1 × I) := {w | k (e w) ∈ axisCylinder ψ α '' cylinderInterior}
  let f := Function.invFun (axisCylinder ψ α) ∘ k ∘ e
  have hf {w} (hw : w ∈ U) : axisCylinder ψ α (f w) = k (e w) :=
    Function.invFun_eq (image_subset_range _ _ hw)
  have hU : IsOpen U := (isOpen_axisCylinder hψ hα hαm).preimage (hk.continuous.comp he)
  let ax (s : I) : closedBall (0 : ℂ) 1 × I := (⟨0, mem_closedBall_self zero_le_one⟩, s)
  have hax' (s : I) : axisCylinder ψ α (ax (μ.symm s)) = k (e (ax s)) := by
    refine Prod.ext ((hax (e (ax s))).2 rfl).symm ?_
    exact (hμ (μ.symm s)).symm.trans (congrArg (fun s => a (β s)) (μ.apply_symm_apply s))
  have hmid : cylinderMiddle ∈ U := by
    refine ⟨_, ⟨by simp [ax], fun h => ?_, fun h => ?_⟩, hax' cylinderMiddle.2⟩
    · have h1 := (μ.symm_apply_eq.1 h).trans μ.map_bot
      exact absurd (congrArg Subtype.val h1) (by norm_num [cylinderMiddle])
    · exact hm0.ne ((μ.symm_apply_eq.1 h).trans μ.map_top)
  obtain ⟨Φ, hΦ, -, κ, -, hΦκ⟩ := exists_cylinder_isotopy hU (he'.isInducing.continuousOn_iff.2
    ((hk.continuous.comp he).continuousOn.congr fun w hw => hf hw)) (fun w hw w' hw' h =>
      hei (hk.injective (by rw [← hf hw, h, hf hw']))) μ hmid fun w hw hw0 => by
    have h1 : f w = ax (μ.symm w.2) := he'.injective (by
      rw [hf hw, hax']
      exact congrArg (k ∘ e) (Prod.ext (Subtype.ext hw0) rfl))
    exact ⟨by rw [h1], by rw [h1]; exact μ.apply_symm_apply _⟩
  refine ⟨α, Φ, hα, hαm, hα2, ?_, hΦ, _, hc, ?_⟩
  · obtain ⟨t, ht⟩ := exists_gt (β 1)
    rw [hα1]
    exact (Subtype.coe_lt_coe.2 (hmono ht)).trans_le (a t).2.2
  · let T (w : closedBall (0 : ℂ) 1 × I) : closedBall (0 : ℂ) 1 × I :=
      (⟨κ.symm w.1, by simpa using mem_closedBall_zero_iff.1 w.1.2⟩, w.2)
    have hT : Continuous T := by fun_prop
    have hTm : Tendsto T (𝓝 cylinderMiddle) (𝓝 cylinderMiddle) :=
      hT.tendsto' _ _ (by simp [T, cylinderMiddle])
    filter_upwards [hTm.eventually (hΦκ.and (hU.mem_nhds hmid))] with w ⟨⟨h1, h2⟩, h3⟩
    exact ⟨f (T w), e (T w), hf h3,
      Prod.ext (Subtype.ext (h1.trans (κ.apply_symm_apply _))) h2, rfl⟩

/-- An embedding that is straight near a point of a line is straight near the whole line. -/
theorem IsEndEmbedding.eventually_mem_iff [CompactSpace X] [T2Space X] [CompactSpace Y]
    (hk : IsOpenEmbedding k) (hj : IsEndEmbedding (k ∘ inclusion)) {x : X} {y : Y}
    (hax : ∀ q, (k q).1 = x ↔ q.1 = y) (hmono : StrictMono fun t => (k (y, t)).2) {p₀}
    (hp₀ : k (y, ⟨1, one_pos, one_lt_two⟩) = p₀) (hloc : ∀ᶠ p in 𝓝 p₀,
      p ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔ (p.2 : ℝ) < p₀.2) :
    ∀ᶠ x' in 𝓝 x, ∀ t, (x', t) ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < p₀.2 := by
  subst hp₀
  have : PreconnectedSpace (Ioo (0 : ℝ) 2) := Subtype.preconnectedSpace isPreconnected_Ioo
  set one : Ioo (0 : ℝ) 2 := ⟨1, one_pos, one_lt_two⟩
  set A := (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1}
  obtain ⟨N, hN, hNo, h0⟩ := eventually_nhds_iff.1 hloc
  have hc : Continuous fun p : X × Ioc (0 : ℝ) 1 => (p.2 : ℝ) := by fun_prop
  let r : ℝ := (k (y, one)).2
  have h1 : IsCompact (Aᶜ ∩ {p | (p.2 : ℝ) ≤ r} ∩ Nᶜ) :=
    (hj.isCompact_compl.inter_right (isClosed_le hc continuous_const)).inter_right
      hNo.isClosed_compl
  have h2 : IsCompact (range (k ∘ inclusion) ∩ {p | r ≤ (p.2 : ℝ)} ∩ Nᶜ) := by
    refine IsCompact.inter_right ?_ hNo.isClosed_compl
    refine (isCompact_univ.prod (isCompact_setOf_le (k (y, one)).2.2.1)).of_isClosed_subset
      (hj.isClosedEmbedding.isClosed_range.inter (isClosed_le continuous_const hc))
      fun p hp => ⟨trivial, hp.2⟩
  have h3 : x ∉ Prod.fst '' (Aᶜ ∩ {p | (p.2 : ℝ) ≤ r} ∩ Nᶜ ∪
      range (k ∘ inclusion) ∩ {p | r ≤ (p.2 : ℝ)} ∩ Nᶜ) := by
    have hx {p : X × Ioc (0 : ℝ) 1} (hp : p.1 = x) (hr : (p.2 : ℝ) = r) : p ∈ N := by
      rwa [show p = k (y, one) from Prod.ext (hp.trans ((hax _).2 rfl).symm) (Subtype.ext hr)]
    rintro ⟨p, ⟨⟨hpA, hpr⟩, hpN⟩ | ⟨⟨⟨q, rfl⟩, hpr⟩, hpN⟩, hp⟩
    · refine hpN (hx hp (hpr.antisymm (not_lt.1 fun hlt => hpA ?_)))
      obtain ⟨s, hs⟩ := hj.exists_forall_apply_lt p.2.2.1
      obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge
        (continuous_snd.comp (hk.continuous.comp (by fun_prop : Continuous fun t => (y, t))))
        ⟨_, (hs (y, s) le_rfl).le⟩ ⟨one, hlt.le⟩
      have h4 : u < one := hmono.lt_iff_lt.1 (show (k (y, u)).2 < (k (y, one)).2 from
        hu.trans_lt hlt)
      exact ⟨(y, ⟨u, u.2.1, le_of_lt h4⟩), h4, Prod.ext (((hax _).2 rfl).trans hp.symm) hu⟩
    · refine hpN (hx hp (le_antisymm ?_ hpr))
      have h4 : q.1 = y := (hax (inclusion q)).1 hp
      rw [show (k ∘ inclusion) q = k (y, (inclusion q).2) from congrArg k (Prod.ext h4 rfl)]
      exact hmono.monotone (show (inclusion q).2 ≤ one from q.2.2.2)
  filter_upwards [(h1.union h2).image continuous_fst |>.isClosed.isOpen_compl.mem_nhds h3]
    with x' hx' t
  by_contra h
  refine hx' ⟨(x', t), ?_, rfl⟩
  have hN' : (x', t) ∉ N := fun h' => h (hN _ h')
  by_cases hA : (x', t) ∈ A
  · exact .inr ⟨⟨image_subset_range _ _ hA, not_lt.1 fun h' => h (iff_of_true hA h')⟩, hN'⟩
  · exact .inl ⟨⟨hA, (not_le.1 fun h' => h (iff_of_false hA h'.not_gt)).le⟩, hN'⟩

/-- **Straightening at lines**: a homeomorphism that moves points in disjoint discs only makes the
embedding straight near the lines over their centres. -/
theorem exists_homeomorph_straight [CompactSpace X] [T2Space X] [CompactSpace Y]
    (hk : IsOpenEmbedding k) (hj : IsEndEmbedding (k ∘ inclusion)) {B : Set X} {B' : Set Y}
    (hB : B.Finite) (hkB : ∀ q, (k q).1 ∈ B ↔ q.1 ∈ B') {ψ : B → ℂ → X}
    (hψ : ∀ x, IsOpenEmbedding (ψ x)) (hψ0 : ∀ x, ψ x 0 = x)
    (hd : Pairwise fun x x' => Disjoint (range (ψ x)) (range (ψ x')))
    (hφ : ∀ y ∈ B', ∃ φ : ℂ → Y, IsOpenEmbedding φ ∧ φ 0 = y) :
    ∃ (G : X × Ioc (0 : ℝ) 1 ≃ₜ X × Ioc (0 : ℝ) 1) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 ∧
      (∀ x, G (x, ⟨1, one_pos, le_rfl⟩) = (x, ⟨1, one_pos, le_rfl⟩)) ∧
      (∀ p, (G p).1 = p.1 ∨ ∃ x z z', p.1 = ψ x z ∧ (G p).1 = ψ x z' ∧ (z = 0 ↔ z' = 0)) ∧
      IsEndEmbedding (G ∘ k ∘ inclusion) ∧ ∀ x ∈ B, ∀ᶠ x' in 𝓝 x, ∀ t : Ioc (0 : ℝ) 1,
        (x', t) ∈ (G ∘ k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} ↔ (t : ℝ) < r := by
  have := hB.to_subtype
  let one : Ioo (0 : ℝ) 2 := ⟨1, one_pos, one_lt_two⟩
  choose y hy hm using fun x : B => hj.exists_axis hk hB hkB x.2
  choose φ hφ hφ0 using fun x => hφ (y x) ((hkB (y x, one)).1 (by rw [(hy x _).2 rfl]; exact x.2))
  obtain ⟨r, hr01, hr⟩ : ∃ r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ ∀ x, r < (k (y x, one)).2 :=
    (Eventually.and (Ioo_mem_nhdsGT one_pos) (eventually_all.2 fun x =>
      mem_of_superset (Ioo_mem_nhdsGT (k (y x, one)).2.2.1) fun r hr => hr.2)).exists
  obtain ⟨t₀, ht₀⟩ := hj.exists_forall_apply_lt hr01.1
  rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨.refl _, r, hr01, fun x => rfl, fun p => .inl rfl, hj, fun x hx => absurd hx (by simp)⟩
  have ht₁ : (t₀ : ℝ) < 1 := t₀.2.2.lt_of_ne fun h => (hr ⟨x₀, hx₀⟩).not_gt (by
    have h1 := ht₀ (y ⟨x₀, hx₀⟩, t₀) le_rfl
    rwa [show (k ∘ inclusion) (y ⟨x₀, hx₀⟩, t₀) = k (y ⟨x₀, hx₀⟩, one) from
      congrArg k (Prod.ext rfl (Subtype.ext h))] at h1)
  choose α Φ hα hαm hα2 hα1 hΦ c hc hΦc using fun x => exists_isotopy_straight hk (hψ x) (hφ x)
    (fun q => by rw [hψ0, hφ0]; exact hy x q) (by rw [hφ0]; exact hm x) t₀.2.1 ht₁
    (by rw [hφ0]; exact ht₀ (y x, t₀) le_rfl) (by rw [hφ0]; exact (hr x).le)
  have hcy (x) : Continuous (axisCylinder (ψ x) (α x)) :=
    ((hψ x).continuous.comp (by fun_prop)).prodMk ((hα x).comp continuous_snd)
  have hcyi (x) : Function.Injective (axisCylinder (ψ x) (α x)) := fun w w' h => Prod.ext
    (Subtype.ext ((hψ x).injective (congrArg Prod.fst h))) ((hαm x).injective (congrArg Prod.snd h))
  have ho (x) := isOpen_axisCylinder (hψ x) (hα x) (hαm x)
  obtain ⟨Ψ, hΨ, hΨ'⟩ := SupportedIsotopy.exists_glue hcy hcyi (fun x x' h => disjoint_left.2 (by
    rintro _ ⟨w, rfl⟩ ⟨w', h'⟩
    exact disjoint_left.1 (hd h) ⟨w.1, rfl⟩ ⟨w'.1, congrArg Prod.fst h'⟩)) ho Φ (P := univ)
    fun x => subset_univ _
  let G := Ψ.slice 1
  have hG {p} (hp : ∀ x w, axisCylinder (ψ x) (α x) w ≠ p) : G p = p :=
    hΨ' 1 p fun x ⟨w, _, hw⟩ => hp x w hw
  have hG1 (x : X) : G (x, ⟨1, one_pos, le_rfl⟩) = (x, ⟨1, one_pos, le_rfl⟩) := hG fun x w h => by
    have h1 := (hαm x).monotone (unitInterval.le_one' (t := w.2))
    exact ((Subtype.coe_le_coe.2 h1).trans_lt (hα1 x)).ne (congrArg (fun p => (p.2 : ℝ)) h)
  have hGd (p) : (G p).1 = p.1 ∨ ∃ x z z', p.1 = ψ x z ∧ (G p).1 = ψ x z' ∧ (z = 0 ↔ z' = 0) := by
    by_cases h : ∀ x w, axisCylinder (ψ x) (α x) w ≠ p
    · exact .inl (congrArg Prod.fst (hG h))
    · push Not at h
      obtain ⟨x, w, rfl⟩ := h
      exact .inr ⟨x, _, _, rfl, congrArg Prod.fst (hΨ x 1 w), (hΦ x 1 w).symm⟩
  have hψB {x z} : ψ x z ∈ B ↔ z = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [h, hψ0]; exact x.2⟩
    have hx : x = ⟨_, h⟩ := by_contra fun hx => disjoint_left.1 (hd hx) ⟨z, rfl⟩ ⟨0, hψ0 _⟩
    exact (hψ x).injective ((congrArg Subtype.val hx).symm.trans (hψ0 x).symm)
  have hGB (p) : (G p).1 ∈ B ↔ p.1 ∈ B := by
    obtain h | ⟨x, z, z', h1, h2, h3⟩ := hGd p
    · rw [h]
    · rw [h1, h2, hψB, hψB, h3]
  have hjG : IsEndEmbedding (G ∘ k ∘ inclusion) := by
    obtain ⟨ε, hε, h⟩ := hj.exists_mem_range
    obtain ⟨δ, hδ, hδα⟩ : ∃ δ : ℝ, δ ∈ Ioo 0 ε ∧ ∀ x, δ < α x 0 :=
      (Eventually.and (Ioo_mem_nhdsGT hε) (eventually_all.2 fun x =>
        mem_of_superset (Ioo_mem_nhdsGT (α x 0).2.1) fun r hr => hr.2)).exists
    refine ⟨G.isClosedEmbedding.comp hj.isClosedEmbedding, ?_, fun q => ?_, δ, hδ.1, fun p hp => ?_⟩
    · rw [image_comp]
      exact G.isOpenMap _ hj.isOpen_image
    · refine (G _).2.2.2.lt_of_ne fun h1 => (hj.lt_one q).ne ?_
      have h2 : G ((k ∘ inclusion) q) = ((G ((k ∘ inclusion) q)).1, ⟨1, one_pos, le_rfl⟩) :=
        Prod.ext rfl (Subtype.ext h1)
      exact congrArg (fun p => (p.2 : ℝ)) (G.injective (h2.trans (hG1 _).symm))
    · obtain ⟨q, rfl⟩ := h p (hp.trans hδ.2)
      refine ⟨q, hG fun x w h1 => (hp.trans (hδα x)).not_ge ?_⟩
      rw [← h1]
      exact (hαm x).monotone unitInterval.nonneg'
  refine ⟨G, r, hr01, hG1, hGd, hjG, fun x hx => ?_⟩
  let x' : B := ⟨x, hx⟩
  have hkG : IsOpenEmbedding (G ∘ k) := G.isOpenEmbedding.comp hk
  obtain ⟨y', hy', hm'⟩ := IsEndEmbedding.exists_axis hkG hjG hB
    (fun q => (hGB _).trans (hkB q)) hx
  -- the embedding near the middle of the cylinder
  have hloc : ∀ᶠ w in 𝓝 cylinderMiddle, ∃ q, G (k q) = axisCylinder (ψ x') (α x') w ∧
      (q.2 : ℝ) = 1 + c x' * (w.2 - 1 / 2) := by
    filter_upwards [hΦc x'] with w ⟨w', q, h1, h2, h3⟩
    exact ⟨q, by rw [← h1, hΨ, h2], h3⟩
  have he : IsEmbedding (axisCylinder (ψ x') (α x')) :=
    ((hψ x').isEmbedding.comp .subtypeVal).prodMap
      ((hα x').isClosedEmbedding (hαm x').injective).isEmbedding
  refine hα2 x' ▸ IsEndEmbedding.eventually_mem_iff hkG hjG hy' hm'
    (p₀ := axisCylinder (ψ x') (α x') cylinderMiddle) ?_ ?_
  · obtain ⟨q, hq, hq2⟩ := hloc.self_of_nhds
    rw [← hq]
    refine congrArg (G ∘ k) (Prod.ext ((hy' q).1 ?_).symm (Subtype.ext ?_))
    · exact (congrArg Prod.fst hq).trans (hψ0 x')
    · simp [hq2, cylinderMiddle]
  · rw [← he.isInducing.map_nhds_of_mem _ (mem_of_superset ((ho x').mem_nhds
      (mem_image_of_mem _ ?_)) (image_subset_range _ _)), eventually_map]
    · filter_upwards [hloc] with w ⟨q, hq, hq2⟩
      have h1 : axisCylinder (ψ x') (α x') w ∈ (G ∘ k) ∘ inclusion '' {q | (q.2 : ℝ) < 1} ↔
          (q.2 : ℝ) < 1 := by
        rw [← hq, image_comp]
        exact (inclusion_image (T := Iio 1) Iio_subset_Iic_self).symm ▸ hkG.injective.mem_set_image
      refine h1.trans (Iff.trans ?_ (hαm x').lt_iff_lt.symm)
      rw [hq2, add_lt_iff_neg_left, ← smul_eq_mul, smul_neg_iff_of_pos_left (hc x'), sub_neg]
      rfl
    · exact cylinderMiddle_mem

end EndProduct
