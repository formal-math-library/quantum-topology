/-
The germs of the two sides in a product sheet.
-/
import Canon.KnotFloer.Proofs.Fibred.SheetEntryGerm
import Canon.KnotFloer.Proofs.Fibred.SlabFlows
import Canon.Lemmas.FloerApplications.FibredDetection.SideGerm
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerPattern
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.AnnulusRim

/-!
# The germs of a product sheet

A product sheet meets a small germ of either part of the edge in a connected set, which is onto in
the open sheet on fundamental groupoids: the points of the germ flow to the arc or circle of the rim
in that part, next to which the open sheet is connected, and the open sheet is a disc or an annulus
that is pushed into a collar of that circle.

## Main results

* `FarFloer.FibredDetection.eventually_isGroupoidOnto_openSheet`
-/

noncomputable section

open Set Metric Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff unitInterval Real

namespace FarFloer.FibredDetection

section General

variable {X : Type*} [TopologicalSpace X] {A C R : Set X}

/-- A set is path connected when each of its points is joined in it to points next to a connected
set, next to each point of which the ambient part is joined in it. -/
private theorem isPathConnected_of_ends (hR : IsConnected R) (hclos : R ⊆ closure C)
    (hloc : ∀ q ∈ R, ∃ V, IsOpen V ∧ q ∈ V ∧ ∀ y ∈ V ∩ C, ∀ y' ∈ V ∩ C, JoinedIn A y y')
    (hend : ∀ x ∈ A, ∃ q ∈ R, ∀ V, IsOpen V → q ∈ V → ∃ y ∈ V ∩ C, JoinedIn A x y) :
    IsPathConnected A := by
  choose V hVo hqV hV using hloc
  obtain ⟨q₀, hq₀⟩ := hR.nonempty
  obtain ⟨y₀, hy₀⟩ := mem_closure_iff.1 (hclos hq₀) _ (hVo q₀ hq₀) (hqV q₀ hq₀)
  let good : X → Prop := fun q => ∀ hq : q ∈ R, ∀ y ∈ V q hq ∩ C, JoinedIn A y₀ y
  have hgood : ∀ q ∈ R, good q := by
    by_contra! hcon
    obtain ⟨q₁, hq₁, hb⟩ := hcon
    obtain ⟨r, hr, hr₁, hr₂⟩ := hR.isPreconnected
      (⋃ q : {q // q ∈ R ∧ good q}, V q.1 q.2.1) (⋃ q : {q // q ∈ R ∧ ¬ good q}, V q.1 q.2.1)
      (isOpen_iUnion fun q => hVo _ _) (isOpen_iUnion fun q => hVo _ _)
      (fun q hq => by
        by_cases hg : good q
        · exact Or.inl (mem_iUnion.2 ⟨⟨q, hq, hg⟩, hqV q hq⟩)
        · exact Or.inr (mem_iUnion.2 ⟨⟨q, hq, hg⟩, hqV q hq⟩))
      ⟨q₀, hq₀, mem_iUnion.2 ⟨⟨q₀, hq₀, fun _ y hy => hV q₀ hq₀ y₀ ⟨hy₀.1, hy₀.2⟩ y hy⟩,
        hqV q₀ hq₀⟩⟩
      ⟨q₁, hq₁, mem_iUnion.2 ⟨⟨q₁, hq₁, hb⟩, hqV q₁ hq₁⟩⟩
    obtain ⟨⟨q, hq, hg⟩, hrq⟩ := mem_iUnion.1 hr₁
    obtain ⟨⟨q', hq', hg'⟩, hrq'⟩ := mem_iUnion.1 hr₂
    obtain ⟨y, hy, hyC⟩ := mem_closure_iff.1 (hclos hr) _ ((hVo q hq).inter (hVo q' hq'))
      ⟨hrq, hrq'⟩
    exact hg' fun _ z hz => (hg hq y ⟨hy.1, hyC⟩).trans (hV q' hq' y ⟨hy.2, hyC⟩ z hz)
  refine ⟨y₀, (hV q₀ hq₀ y₀ hy₀ y₀ hy₀).source_mem, fun {x} hx => ?_⟩
  obtain ⟨q, hq, hqx⟩ := hend x hx
  obtain ⟨y, hy, hxy⟩ := hqx _ (hVo q hq) (hqV q hq)
  exact (hgood q hq hq y hy).trans hxy.symm

/-- A path connected part is onto in a simply connected set. -/
private theorem isGroupoidOnto_of_isSimplyConnected (hAC : A ⊆ C) (hA : IsPathConnected A)
    (hC : IsSimplyConnected C) : IsGroupoidOnto A C := by
  refine ⟨hAC, fun b hb => ?_, fun {a a'} ha ha' p hp => ?_⟩
  · obtain ⟨a, ha⟩ := hA.nonempty
    have h := hC.isPathConnected.joinedIn b hb a (hAC ha)
    exact ⟨a, ha, h.somePath, h.somePath_mem⟩
  · have h := hA.joinedIn a ha a' ha'
    have := hC.simplyConnectedSpace
    exact ⟨h.somePath, h.somePath_mem, hp, fun t => hAC (h.somePath_mem t),
      SimplyConnectedSpace.paths_homotopic _ _⟩

/-- A function on the circle with two zeros that is positive somewhere is negative on a
preconnected set. -/
private theorem isPreconnected_neg_of_two_zeros {g : Circle → ℝ} (hg : Continuous g)
    (hz : {u | g u = 0}.ncard = 2) (hpos : ∃ u, 0 < g u) : IsPreconnected {u | g u < 0} := by
  obtain ⟨p, q, hpq, hset⟩ := ncard_eq_two.1 hz
  set e : ℝ → Circle := fun t => p * Circle.exp π * Circle.exp t
  have he : Continuous e := continuous_const.mul Circle.exp.continuous
  have hge : Continuous fun t => g (e t) := hg.comp he
  have hπ : e π = p := by
    simp only [e, mul_assoc, ← Circle.exp_add]
    rw [← two_mul, Circle.exp_two_pi, mul_one]
  have hcov : ∀ u, u ≠ p → ∃ t ∈ Ioo (-π) π, e t = u := fun u hu => by
    set z : Circle := (p * Circle.exp π)⁻¹ * u
    have hez : e (Complex.arg z) = u := by simp only [e, Circle.exp_arg, z, mul_inv_cancel_left]
    exact ⟨_, ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne fun h =>
      hu (by rw [← hez, h, hπ])⟩, hez⟩
  have hinj : ∀ t ∈ Ioc (-π) π, ∀ t' ∈ Ioc (-π) π, e t = e t' → t = t' :=
    fun t ht t' ht' h => by
      have h' := congrArg (fun u : Circle => Complex.arg u) (mul_left_cancel h)
      simpa only [Circle.arg_exp ht.1 ht.2, Circle.arg_exp ht'.1 ht'.2] using h'
  obtain ⟨b, hb, hbq⟩ := hcov q hpq.symm
  have hnz : ∀ t ∈ Ioo (-π) π, g (e t) = 0 → t = b := fun t ht h0 => by
    have h : e t ∈ ({p, q} : Set Circle) := hset.subset h0
    rcases h with h | h
    · exact absurd (hinj t (Ioo_subset_Ioc_self ht) π ⟨by linarith [Real.pi_pos], le_rfl⟩
        (h.trans hπ.symm)) ht.2.ne
    · exact hinj t (Ioo_subset_Ioc_self ht) b (Ioo_subset_Ioc_self hb) (h.trans hbq.symm)
  have hp0 : g p = 0 := hset.superset (Or.inl rfl)
  have hq0 : g q = 0 := hset.superset (Or.inr rfl)
  -- one sign on each arc
  have hsign : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Ioo (-π) π → b ∉ J →
      (∀ t ∈ J, g (e t) < 0) ∨ ∀ t ∈ J, 0 < g (e t) := fun J hJ hJs hbJ => by
    by_contra! hcon
    obtain ⟨⟨t, ht, h1⟩, t', ht', h2⟩ := hcon
    obtain ⟨r, hr, hr0⟩ := hJ.intermediate_value ht' ht hge.continuousOn ⟨h2, h1⟩
    exact hbJ (hnz r (hJs hr) hr0 ▸ hr)
  have hsub₁ : Ioo (-π) b ⊆ Ioo (-π) π := Ioo_subset_Ioo le_rfl hb.2.le
  have hsub₂ : Ioo b π ⊆ Ioo (-π) π := Ioo_subset_Ioo hb.1.le le_rfl
  have hout : ∀ u, g u ≠ 0 → u ∈ e '' Ioo (-π) b ∨ u ∈ e '' Ioo b π := fun u hu => by
    obtain ⟨t, ht, rfl⟩ := hcov u fun h => hu (by rw [h, hp0])
    rcases lt_trichotomy t b with h | h | h
    · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
    · exact absurd (by rw [h, hbq, hq0]) hu
    · exact Or.inr ⟨t, ⟨h, ht.2⟩, rfl⟩
  obtain ⟨v, hv⟩ := hpos
  rcases hsign _ isPreconnected_Ioo hsub₁ (fun h => h.2.false) with h₁ | h₁ <;>
    rcases hsign _ isPreconnected_Ioo hsub₂ (fun h => h.1.false) with h₂ | h₂
  · rcases hout v hv.ne' with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    exacts [absurd (h₁ t ht) hv.not_gt, absurd (h₂ t ht) hv.not_gt]
  · convert isPreconnected_Ioo.image e he.continuousOn
    refine Subset.antisymm (fun u hu => ?_) (by rintro _ ⟨t, ht, rfl⟩; exact h₁ t ht)
    rcases hout u (ne_of_lt hu) with h | ⟨t, ht, rfl⟩
    exacts [h, absurd (h₂ t ht) (lt_asymm hu)]
  · convert isPreconnected_Ioo.image e he.continuousOn
    refine Subset.antisymm (fun u hu => ?_) (by rintro _ ⟨t, ht, rfl⟩; exact h₂ t ht)
    rcases hout u (ne_of_lt hu) with ⟨t, ht, rfl⟩ | h
    exacts [absurd (h₁ t ht) (lt_asymm hu), h]
  · convert isPreconnected_empty
    refine eq_empty_of_forall_notMem fun u hu => ?_
    rcases hout u (ne_of_lt hu) with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    exacts [lt_asymm hu (h₁ t ht), lt_asymm hu (h₂ t ht)]

end General

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- The open sheet next to the germ of `R₋` flows into every neighbourhood of a rim point
in `R₋`. -/
private theorem exists_joinedIn_rim (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ η ∈ Ioo 0 e, ∀ x ∈ openSheet P φ ∩ sideGerm P.height P.sign η,
      ∃ q ∈ {q ∈ P.rim φ | P.sign q < 0}, ∀ V, IsOpen V → q ∈ V → ∃ y ∈ V ∩ openSheet P φ,
        JoinedIn (openSheet P φ ∩ sideGerm P.height P.sign η) x y := by
  obtain ⟨Φ, hΦc, hΦ0, e₁, he₁, hΦ⟩ := exists_sutureFlow hφ
  obtain ⟨Ψ, hΨc, hΨ0, e₂, he₂, hΨ⟩ := exists_heightFlow hφ
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun η hη x ⟨⟨hx0, hx1⟩, _, hxh, hxs⟩ => ?_⟩
  set A := openSheet P φ ∩ sideGerm P.height P.sign η
  have hη₁ : η < e₁ := hη.2.trans_le (min_le_left _ _)
  have hη₂ : η < e₂ := hη.2.trans_le (min_le_right _ _)
  have hnear : ∀ {z : N} {e : ℝ}, 0 < e → φ z = 1 → |(φ z).im| < e ∧ 0 < (φ z).re :=
    fun he hz => by simp [hz, he]
  -- first below the sutures, then down to the edge
  obtain ⟨y, hy0, hy1, hyh, hys, hxy⟩ : ∃ y, 0 < P.height y ∧ φ y = 1 ∧ P.height y < η ∧
      P.sign y ≤ -(e₁ / 2) ∧ JoinedIn A x y := by
    by_cases h : P.sign x ≤ -(e₁ / 2)
    · exact ⟨x, hx0, hx1, hxh, h, JoinedIn.refl ⟨⟨hx0, hx1⟩, hx0, hxh, hxs⟩⟩
    rw [not_le] at h
    have habs : |P.sign x| ≤ e₁ := abs_le.2 ⟨by linarith, (hxs.trans hη₁).le⟩
    have hmem : ∀ r ∈ Icc 0 (P.sign x + e₁ / 2),
        P.height (Φ r x) = P.height x ∧ P.sign (Φ r x) = P.sign x - r ∧ φ (Φ r x) = 1 := by
      intro r hr
      obtain ⟨h1, h2, h3⟩ := hΦ x hx0.le (hxh.trans hη₁).le habs r
        ⟨hr.1, hr.2.trans (by linarith)⟩
      exact ⟨h1, h2, (h3 (Or.inl (hnear he₁ hx1))).trans hx1⟩
    have hr₀ : 0 ≤ P.sign x + e₁ / 2 := by linarith
    obtain ⟨h1, h2, h3⟩ := hmem _ (right_mem_Icc.2 hr₀)
    refine ⟨Φ (P.sign x + e₁ / 2) x, h1 ▸ hx0, h3, h1 ▸ hxh, by rw [h2]; linarith, ?_⟩
    have hpc := ((convex_Icc 0 (P.sign x + e₁ / 2)).isPathConnected (nonempty_Icc.2 hr₀)).image
      (f := fun r => Φ r x) (hΦc.comp (continuous_id.prodMk continuous_const))
    refine (hpc.joinedIn x ⟨0, left_mem_Icc.2 hr₀, hΦ0 x⟩ _
      (mem_image_of_mem _ (right_mem_Icc.2 hr₀))).mono ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hmem r hr
    exact ⟨⟨h1 ▸ hx0, h3⟩, h1 ▸ hx0, h1 ▸ hxh, by rw [h2]; linarith [hr.1]⟩
  have hys0 : P.sign y ≤ 0 := hys.trans (by linarith)
  have hmem : ∀ r ∈ Icc 0 (P.height y), P.height (Ψ r y) = P.height y - r ∧
      P.sign (Ψ r y) < 0 ∧ φ (Ψ r y) = 1 := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := hΨ y (hyh.trans hη₂).le hys0 r hr
    refine ⟨h1, ?_, (h3 (Or.inl (hnear he₂ hy1))).trans hy1⟩
    rcases h2 with h2 | ⟨-, h2⟩ <;> linarith
  obtain ⟨h1, h2, h3⟩ := hmem _ (right_mem_Icc.2 hy0.le)
  refine ⟨Ψ (P.height y) y, ⟨⟨by rw [h1, sub_self], h3⟩, h2⟩, fun V hV hqV => ?_⟩
  have hΨy : Continuous fun r => Ψ r y := hΨc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r, hrV, hr⟩ := ((hΨy.continuousAt.continuousWithinAt.eventually_mem
    (hV.mem_nhds hqV)).and (Ioo_mem_nhdsLT hy0)).exists
  have hin : ∀ r' ∈ Icc 0 r, Ψ r' y ∈ A := fun r' hr' => by
    obtain ⟨h1, h2, h3⟩ := hmem r' ⟨hr'.1, hr'.2.trans hr.2.le⟩
    have hpos : 0 < P.height (Ψ r' y) := by rw [h1]; linarith [hr'.2, hr.2]
    exact ⟨⟨hpos, h3⟩, hpos, by rw [h1]; linarith [hr'.1], h2.trans hη.1⟩
  refine ⟨Ψ r y, ⟨hrV, (hin r (right_mem_Icc.2 hr.1.le)).1⟩, hxy.trans ?_⟩
  refine (((convex_Icc 0 r).isPathConnected (nonempty_Icc.2 hr.1.le)).image hΨy).joinedIn y
    ⟨0, left_mem_Icc.2 hr.1.le, hΨ0 y⟩ _ (mem_image_of_mem _ (right_mem_Icc.2 hr.1.le)) |>.mono ?_
  rintro _ ⟨r', hr', rfl⟩
  exact hin r' hr'

/-- The germ of `R₋` in a disc sheet that crosses the sutures twice is onto. -/
private theorem eventually_isGroupoidOnto_of_disc (hφ : P.IsSheet φ)
    (hD : Nonempty (P.sheet φ ≃ₜ closedBall (0 : ℂ) 1))
    (htwo : (P.rim φ ∩ P.sutures).ncard = 2) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto (openSheet P φ ∩ sideGerm P.height P.sign η) (openSheet P φ) := by
  obtain ⟨d⟩ := hD
  obtain ⟨e, he, hend⟩ := exists_joinedIn_rim hφ
  obtain ⟨-, hB⟩ := hφ.isTopologicalManifoldWithBoundary_sheet
  set ι : closedBall (0 : ℂ) 1 → N := fun w => d.symm w
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp d.symm.isEmbedding
  have hbd : ∀ w, P.height (ι w) = 0 ↔ ‖(w : ℂ)‖ = 1 := fun w => by
    rw [← mem_manifoldBoundary_closedDisc_iff, ← d.symm.injective.mem_set_image,
      image_manifoldBoundary, hB]
    rfl
  set f : ℂ → N := fun z => ι ⟨Chartwise.discRetraction z, Chartwise.discRetraction_mem z⟩
  have hfc : Continuous f :=
    hι.continuous.comp (Chartwise.continuous_discRetraction.subtype_mk _)
  have hf : ∀ w : closedBall (0 : ℂ) 1, f w = ι w := fun w => by
    simp only [f, Chartwise.discRetraction_of_mem w.2]
  have hin : ∀ x ∈ P.sheet φ, ∃ w, ι w = x := fun x hx => ⟨d ⟨x, hx⟩, by simp [ι]⟩
  have hopen : openSheet P φ = ι '' (Subtype.val ⁻¹' ball (0 : ℂ) 1) := by
    ext x
    constructor
    · rintro ⟨hx0, hx1⟩
      obtain ⟨w, rfl⟩ := hin x ⟨hx0.le, hx1⟩
      refine ⟨w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 w.2).lt_of_ne fun h => ?_), rfl⟩
      exact hx0.ne' ((hbd w).2 h)
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(d.symm w).2.1.lt_of_ne fun h => (mem_ball_zero_iff.1 hw).ne ((hbd w).1 h.symm),
        (d.symm w).2.2⟩
  have hfball : f '' ball 0 1 = openSheet P φ := by
    rw [hopen]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, ball_subset_closedBall hz⟩, hz, (hf ⟨z, ball_subset_closedBall hz⟩).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, hf w⟩
  have hC : IsSimplyConnected (openSheet P φ) := by
    rw [hopen, hι.isSimplyConnected_image, ← IsEmbedding.subtypeVal.isSimplyConnected_image,
      image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact ball_subset_closedBall)]
    have := (convex_ball (0 : ℂ) 1).contractibleSpace (nonempty_ball.2 one_pos)
    exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) 1))
  -- the part of the rim in `R₋` is one arc
  set c : Circle → N := fun u => f u
  have hc : ∀ u : Circle, c u = ι ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ :=
    fun u => hf ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hcinj : Injective c := fun u v h => by
    rw [hc, hc] at h
    exact Subtype.ext (Subtype.mk.inj (hι.injective h) :)
  have hrim : range c = P.rim φ := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      rw [hc]
      exact ⟨(hbd _).2 (Circle.norm_coe u), (d.symm _).2.2⟩
    · intro hx
      obtain ⟨w, rfl⟩ := hin x ⟨hx.1.ge, hx.2⟩
      exact ⟨⟨w, mem_sphere_zero_iff_norm.2 ((hbd w).1 hx.1)⟩, hc _⟩
  obtain ⟨l, hl⟩ := nonempty_of_ncard_ne_zero (htwo.trans_ne two_ne_zero)
  obtain ⟨ρ, -, -, hρ⟩ := hφ.exists_rimArc_sign (l := ⟨l, hl.1⟩) hl.2.2
  have hR : IsConnected {q ∈ P.rim φ | P.sign q < 0} := by
    refine ⟨⟨ρ (-1), (ρ (-1)).2, ?_⟩, ?_⟩
    · refine (not_lt.1 fun h => ?_).lt_of_ne fun h => ?_
      · linarith [(hρ (-1)).1.1 h]
      · linarith [(hρ (-1)).2.1 h]
    have hset : {q ∈ P.rim φ | P.sign q < 0} = c '' {u | P.sign (c u) < 0} := by
      rw [← hrim]
      ext x
      constructor
      · rintro ⟨⟨u, rfl⟩, hu⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨mem_range_self u, hu⟩
    rw [hset]
    refine (isPreconnected_neg_of_two_zeros
      (P.continuous_sign.comp (hfc.comp continuous_subtype_val)) ?_ ?_).image c
      (hfc.comp continuous_subtype_val).continuousOn
    · rw [← htwo, ← ncard_image_of_injective _ hcinj, ← hrim]
      congr 1
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨mem_range_self u, (hrim.subset (mem_range_self u)).1, hu⟩
      · rintro ⟨⟨u, rfl⟩, -, hu⟩
        exact ⟨u, hu, rfl⟩
    · obtain ⟨u, hu⟩ := hrim.superset (ρ 1).2
      exact ⟨u, ((hρ 1).1.2 one_pos).trans_eq (congrArg P.sign hu.symm)⟩
  have hclos : {q ∈ P.rim φ | P.sign q < 0} ⊆ closure (openSheet P φ) := fun q hq => by
    obtain ⟨u, rfl⟩ := hrim.superset hq.1
    rw [← hfball]
    refine image_closure_subset_closure_image hfc ⟨u, ?_, rfl⟩
    rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  filter_upwards [Ioo_mem_nhdsGT he] with η hη
  refine isGroupoidOnto_of_isSimplyConnected inter_subset_left
    (isPathConnected_of_ends hR hclos (fun q hq => ?_) (hend η hη)) hC
  -- next to a rim point in `R₋` the germ is a convex part of the disc
  obtain ⟨w, rfl⟩ := hin q ⟨hq.1.1.ge, hq.1.2⟩
  have hW : IsOpen (ι ⁻¹' {x | P.height x < η ∧ P.sign x < η}) :=
    ((isOpen_lt P.continuous_height continuous_const).inter
      (isOpen_lt P.continuous_sign continuous_const)).preimage hι.continuous
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW w ⟨hq.1.1 ▸ hη.1, hq.2.trans hη.1⟩
  obtain ⟨V, hV, hVe⟩ := hι.isInducing.isOpen_iff.1 (isOpen_ball (x := w) (ε := r))
  refine ⟨V, hV, hVe.superset (mem_ball_self hr), fun y hy y' hy' => ?_⟩
  have hback : ∀ y ∈ V ∩ openSheet P φ, y ∈ f '' (ball (w : ℂ) r ∩ ball 0 1) := by
    rintro y ⟨hyV, hyC⟩
    rw [hopen] at hyC
    obtain ⟨v, hv, rfl⟩ := hyC
    exact ⟨v, ⟨hVe.subset hyV, hv⟩, hf v⟩
  have hK : IsPathConnected (ball (w : ℂ) r ∩ ball 0 1) := by
    obtain ⟨v, hv, -⟩ := hback y hy
    exact ((convex_ball _ _).inter (convex_ball _ _)).isPathConnected ⟨v, hv⟩
  refine ((hK.image hfc).joinedIn y (hback y hy) y' (hback y' hy')).mono ?_
  rintro _ ⟨v, ⟨hvw, hv⟩, rfl⟩
  have hx : f v ∈ openSheet P φ := hfball.subset (mem_image_of_mem f hv)
  rw [hf ⟨v, ball_subset_closedBall hv⟩] at hx ⊢
  exact ⟨hx, hx.1, hrW (show (⟨v, _⟩ : closedBall (0 : ℂ) 1) ∈ ball w r from hvw)⟩

/-- The germ of `R₋` in an annulus sheet from `R₊` to `R₋` is onto. -/
private theorem eventually_isGroupoidOnto_of_annulus (hφ : P.IsSheet φ)
    (hA : Nonempty (P.sheet φ ≃ₜ Circle × Icc (0 : ℝ) 1)) (hd : Disjoint (P.rim φ) P.sutures)
    (hp : (P.rim φ ∩ P.rPlus).Nonempty) (hm : (P.rim φ ∩ P.rMinus).Nonempty) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto (openSheet P φ ∩ sideGerm P.height P.sign η) (openSheet P φ) := by
  classical
  obtain ⟨g, hg, hgr, hgrim, hgs, -⟩ := hφ.exists_annulus_ends hA hd hp hm
  obtain ⟨e, he, hend⟩ := exists_joinedIn_rim hφ
  filter_upwards [Ioo_mem_nhdsGT he] with η hη
  set A := openSheet P φ ∩ sideGerm P.height P.sign η
  set R := range fun u => g (u, 1)
  have hR : {q ∈ P.rim φ | P.sign q < 0} = R := by
    rw [hgrim]
    ext x
    constructor
    · rintro ⟨⟨u, rfl⟩ | h, hx⟩
      exacts [absurd hx (hgs u).1.not_gt, h]
    · rintro ⟨u, rfl⟩
      exact ⟨Or.inr ⟨u, rfl⟩, (hgs u).2⟩
  rw [hR] at hend
  set T : Set (Circle × I) := {p | (p.2 : ℝ) ∈ Ioo 0 1}
  have hopen : openSheet P φ = g '' T := by
    ext x
    constructor
    · rintro ⟨hx0, hx1⟩
      obtain ⟨⟨u, t⟩, rfl⟩ := hgr.superset (show x ∈ P.sheet φ from ⟨hx0.le, hx1⟩)
      refine ⟨(u, t), ⟨t.2.1.lt_of_ne fun h => hx0.ne' ?_, t.2.2.lt_of_ne fun h => hx0.ne' ?_⟩,
        rfl⟩
      · exact (hgrim.superset (Or.inl ⟨u, by rw [show (0 : I) = t from Subtype.ext h]⟩)).1
      · exact (hgrim.superset (Or.inr ⟨u, by rw [show (1 : I) = t from Subtype.ext h.symm]⟩)).1
    · rintro ⟨⟨u, t⟩, ht, rfl⟩
      have hs := hgr.subset (mem_range_self (u, t))
      refine ⟨hs.1.lt_of_ne fun h => ?_, hs.2⟩
      rcases hgrim.subset ⟨h.symm, hs.2⟩ with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact ht.1.ne (congrArg (fun p : Circle × I => (p.2 : ℝ)) (hg.injective hv))
      · exact ht.2.ne' (congrArg (fun p : Circle × I => (p.2 : ℝ)) (hg.injective hv))
  -- a collar of the end in `R₋` lies in the germ
  obtain ⟨c, ⟨hc0, hc1⟩, hcA⟩ : ∃ c ∈ Ico (0 : ℝ) 1, ∀ p : Circle × I, c < (p.2 : ℝ) →
      P.height (g p) < η ∧ P.sign (g p) < η := by
    have hW : IsOpen (g ⁻¹' {x | P.height x < η ∧ P.sign x < η}) :=
      ((isOpen_lt P.continuous_height continuous_const).inter
        (isOpen_lt P.continuous_sign continuous_const)).preimage hg.continuous
    obtain ⟨U, W, -, hWo, hU, hW1, hUW⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_singleton (x := (1 : I))) hW fun p ⟨_, hp⟩ => by
        obtain ⟨u, t⟩ := p
        obtain rfl : t = 1 := hp
        have h := (hgrim.superset (Or.inr ⟨u, rfl⟩)).1
        exact ⟨h.symm ▸ hη.1, (hgs u).2.trans hη.1⟩
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hWo 1 (hW1 rfl)
    refine ⟨max 0 (1 - r), ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩, fun p hp =>
      hUW ⟨hU (mem_univ _), hrW ?_⟩⟩
    have h := (le_max_right 0 (1 - r)).trans_lt hp
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 p.2.2.2)]
    linarith
  set A₁ := g '' {p | (p.2 : ℝ) ∈ Ioo c 1}
  have hA₁C : A₁ ⊆ openSheet P φ :=
    hopen ▸ image_mono fun p hp => ⟨hc0.trans_lt hp.1, hp.2⟩
  have hA₁A : A₁ ⊆ A := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hA₁C (mem_image_of_mem g hp), (hA₁C (mem_image_of_mem g hp)).1, hcA p hp.1⟩
  have hcol : IsPathConnected A₁ := by
    have hcirc : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    have hproj : Continuous fun t : ℝ => projIcc 0 1 zero_le_one t := continuous_projIcc
    have := ((pathConnectedSpace_iff_univ.1 hcirc).prod ((convex_Ioo c 1).isPathConnected
      (nonempty_Ioo.2 hc1))).image (hg.continuous.comp (continuous_id.prodMap hproj))
    convert this using 1
    ext x
    constructor
    · rintro ⟨⟨u, t⟩, ht, rfl⟩
      exact ⟨(u, (t : ℝ)), ⟨mem_univ u, ht⟩, by simp⟩
    · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      have ht' : t ∈ I := ⟨hc0.trans ht.1.le, ht.2.le⟩
      exact ⟨(u, ⟨t, ht'⟩), ht, by simp [projIcc_of_mem _ ht']⟩
  obtain ⟨V, hV, hVe⟩ := hg.isInducing.isOpen_iff.1
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd) :
      IsOpen {p : Circle × I | c < (p.2 : ℝ)})
  have hVC : V ∩ openSheet P φ ⊆ A₁ := by
    rintro x ⟨hxV, hxC⟩
    rw [hopen] at hxC
    obtain ⟨p, hp, rfl⟩ := hxC
    exact ⟨p, ⟨hVe.subset hxV, hp.2⟩, rfl⟩
  have hRV : R ⊆ V := by
    rintro _ ⟨u, rfl⟩
    exact hVe.superset (show c < ((1 : I) : ℝ) by simpa using hc1)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hclos : R ⊆ closure (openSheet P φ) := by
    rintro _ ⟨u, rfl⟩
    rw [hopen]
    refine image_closure_subset_closure_image hg.continuous ⟨(u, 1), ?_, rfl⟩
    refine mem_closure_of_tendsto (f := fun t : ℝ => (u, projIcc 0 1 zero_le_one t))
      (b := 𝓝[<] (1 : ℝ)) ?_ ?_
    · have h : Tendsto (fun t : ℝ => (u, projIcc 0 1 zero_le_one t)) (𝓝 1)
          (𝓝 (u, projIcc 0 1 zero_le_one 1)) :=
        (Continuous.prodMk continuous_const continuous_projIcc).tendsto _
      rw [projIcc_right] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      show ((projIcc 0 1 zero_le_one t : I) : ℝ) ∈ Ioo 0 1
      rwa [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
  have hpc : IsPathConnected A := isPathConnected_of_ends
    (isConnected_range (hg.continuous.comp (Continuous.prodMk_left 1))) hclos
    (fun q hq => ⟨V, hV, hRV hq, fun y hy y' hy' =>
      (hcol.joinedIn y (hVC hy) y' (hVC hy')).mono hA₁A⟩) (hend η hη)
  -- the open annulus is pushed into the collar
  set c₂ := (c + 1) / 2
  set push : I × (Circle × I) → Circle × I := fun z =>
    (z.2.1, ⟨max (z.2.2 : ℝ) ((z.1 : ℝ) * c₂), le_max_of_le_left z.2.2.2.1,
      max_le z.2.2.2.2 (mul_le_one₀ z.1.2.2 (by simp only [c₂]; linarith)
        (by simp only [c₂]; linarith))⟩) with hpush
  have hpushc : Continuous push := continuous_snd.fst.prodMk (Continuous.subtype_mk (by fun_prop) _)
  set inv : N → Circle × I := fun x => if hx : x ∈ range g then hg.toHomeomorph.symm ⟨x, hx⟩
    else (1, 0) with hinv
  have hinvg : ∀ p, inv (g p) = p := fun p => by
    simp only [hinv, dif_pos (mem_range_self p)]
    exact hg.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)
  have hinvc : ContinuousOn inv (range g) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hg.toHomeomorph.symm.continuous.congr fun x => ?_
    simp only [domRestrict_apply, hinv, dif_pos x.2]
  refine IsGroupoidOnto.of_between ?_ hA₁A inter_subset_left fun b hb => ?_
  · refine (IsGroupoidEquiv.of_push hA₁C (fun z => g (push (z.1, inv z.2))) ?_ ?_ ?_ ?_ ?_
      ).toIsGroupoidOnto
    · refine hg.continuous.comp_continuousOn (hpushc.comp_continuousOn
        (continuousOn_fst.prodMk (hinvc.comp continuousOn_snd fun z hz => ?_)))
      exact hgr.superset ⟨hz.2.1.le, hz.2.2⟩
    · rw [hopen]
      rintro _ ⟨p, hp, rfl⟩
      simp [hinvg, hpush, hp.1.le]
    · rw [hopen]
      rintro v _ ⟨p, hp, rfl⟩
      rw [hinvg]
      refine mem_image_of_mem g ⟨lt_max_of_lt_left hp.1, max_lt hp.2 ?_⟩
      calc (v : ℝ) * c₂ ≤ 1 * c₂ := mul_le_mul_of_nonneg_right v.2.2 (by simp only [c₂]; linarith)
        _ < 1 := by simp only [c₂]; linarith
    · rintro v _ ⟨p, hp, rfl⟩
      rw [hinvg]
      refine mem_image_of_mem g ⟨lt_max_of_lt_left hp.1, max_lt hp.2 ?_⟩
      calc (v : ℝ) * c₂ ≤ 1 * c₂ := mul_le_mul_of_nonneg_right v.2.2 (by simp only [c₂]; linarith)
        _ < 1 := by simp only [c₂]; linarith
    · rw [hopen]
      rintro _ ⟨p, hp, rfl⟩
      rw [hinvg]
      refine mem_image_of_mem g ⟨lt_max_of_lt_right ?_, max_lt hp.2 ?_⟩ <;>
        simp only [Set.Icc.coe_one, one_mul, c₂] <;> linarith
  · obtain ⟨a, ha⟩ := hcol.nonempty
    have h := hpc.joinedIn b hb a (hA₁A ha)
    exact ⟨a, ha, h.somePath, h.somePath_mem⟩

/-- Either germ of a product sheet is onto in the open sheet on fundamental groupoids. -/
theorem eventually_isGroupoidOnto_openSheet (h : IsProductSheet P φ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto (openSheet P φ ∩ sideGerm P.height P.sign η) (openSheet P φ) ∧
        IsGroupoidOnto (openSheet P φ ∩ sideGerm P.height (-P.sign) η) (openSheet P φ) := by
  have hone : ∀ x, (starRingEnd ℂ ∘ φ) x = 1 ↔ φ x = 1 := fun x => by
    rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
  have hC : openSheet P.neg (starRingEnd ℂ ∘ φ) = openSheet P φ :=
    Set.ext fun x => and_congr Iff.rfl (hone x)
  have hrim : P.neg.rim (starRingEnd ℂ ∘ φ) = P.rim φ :=
    Set.ext fun x => and_congr Iff.rfl (hone x)
  have hsheet : P.neg.sheet (starRingEnd ℂ ∘ φ) = P.sheet φ :=
    Set.ext fun x => and_congr Iff.rfl (hone x)
  have hsut : P.neg.sutures = P.sutures := Set.ext fun _ => and_congr Iff.rfl neg_eq_zero
  rcases h.2 with ⟨hs, -, -, hA, hd, hp, hm, -⟩ | ⟨hs, -, -, hD, hcard⟩
  · have h₁ := eventually_isGroupoidOnto_of_annulus hs hA hd hp hm
    have h₂ := eventually_isGroupoidOnto_of_annulus hs.neg (by rwa [hsheet])
      (by rwa [hrim, hsut]) (by
        obtain ⟨x, hx, hx'⟩ := hm
        exact ⟨x, hrim.superset hx, hx'.1, neg_nonneg.2 hx'.2⟩) (by
        obtain ⟨x, hx, hx'⟩ := hp
        exact ⟨x, hrim.superset hx, hx'.1, neg_nonpos.2 hx'.2⟩)
    rw [hC] at h₂
    exact h₁.and h₂
  · have h₁ := eventually_isGroupoidOnto_of_disc hs hD hcard
    have h₂ := eventually_isGroupoidOnto_of_disc hs.neg (by rwa [hsheet]) (by rwa [hrim, hsut])
    rw [hC] at h₂
    exact h₁.and h₂

end FarFloer.FibredDetection
