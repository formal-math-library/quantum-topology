/-
Orientations along products over links of vertices.
-/
import Canon.Lemmas.DefectTQFT.Bord.TopIsoOfEqOn
import Canon.Lemmas.DefectTQFT.SmoothBord.LinkCylinder
import Canon.Lemmas.DefectTQFT.SmoothBord.RayCharts

/-!
# Orientations along products over links

Two complexes may have a common open part in which a vertex of the one is a vertex of the other.  A
small cylinder on the link of the one vertex then lies in the cylinder on the link of the other.  If
what is left is a product, the homeomorphism of the links along the lines of the product keeps the
orientations of the strata.

## Main results

* `DefectTQFT.StratifiedComplex.IsOpenPart.isTopIso_of_rays`: the same for lines that begin as rays
  of the one complex and end as rays of the other.
* `DefectTQFT.StratifiedComplex.IsLinkEmbedding.isTopIso`
-/

open Set Function Filter SignedModel OrientedStratified MaximalAtlas EndProduct
open scoped unitInterval

universe u v

namespace DefectTQFT.StratifiedComplex

variable {n c d : ℕ} {L : Fin (n + 1) → Type u} {K Q : StratifiedComplex L c} {v w : ℕ}
  {Z : Type v} [TopologicalSpace Z] {R : Stratification fullSpace d Z} {l : Z → Σ i, L i}
  {f : Z → K.Space} {f' : Z → Q.Space}

/-- The topological charts of the strata of an open part are oriented. -/
theorem IsOpenPart.isOriented_topological (hf : K.IsOpenPart R l f) {j : ℕ}
    {e : OpenPartialHomeomorph (R.stratum j) (SignedModel (fullSpace j))}
    (he : e ∈ (R.strataAtlas j).topological.charts) :
    K.IsOriented (fun y : R.stratum j => f y) e :=
  .of_compatible fun z _ =>
    let ⟨e', he', hz⟩ := (R.strataAtlas j).exists_mem_source z
    ⟨e', hz, hf.isOriented_stratum he', (R.strataAtlas j).topological.compatible e he e'
      ((R.strataAtlas j).subset_topological he')⟩

/-- A homeomorphism of the links of two vertices keeps labels and orientations if rays over
corresponding points are joined by lines in a common open part. -/
theorem IsOpenPart.isTopIso_of_rays (hf : K.IsOpenPart R l f) (hf' : Q.IsOpenPart R l f')
    {θ : (K.link v).Space ≃ₜ (Q.link w).Space} {h : (K.link v).Space × ℝ → Z} (hc : Continuous h)
    (hi : Injective h) (hl : ∀ p, K.labelAt (f (h p)) = (K.link v).labelAt p.1) {ρ ρ' : ℝ → ℝ}
    (hρ : ∀ t, 0 < deriv ρ t) (h01 : ∀ t, ρ t ∈ Ioo 0 1) (hρ' : ∀ t, 0 < deriv ρ' t)
    (h01' : ∀ t, ρ' t ∈ Ioo 0 1) (h1 : ∀ x t, 1 < t → (f (h (x, t))).1 = ray v (ρ t) x.1)
    (h0 : ∀ x t, t < 0 → (f' (h (x, t))).1 = ray w (ρ' t) (θ x).1) : IsTopIso θ := by
  have hθl : ∀ x, (Q.link w).labelAt (θ x) = (K.link v).labelAt x := fun x => by
    rw [← hl (x, -1), hf.labelAt_eq, ← hf'.labelAt_eq]
    exact (labelAt_ray (θ x) (h01' _).1 (h01' _).2 _ (h0 x (-1) (by norm_num))).symm
  let X := (K.link v).reverse
  let Y := (Q.link w).reverse
  have key : IsTopIso (P := X) (Q := Y) θ := .of_isOriented hθl fun {j s} hs hsT e he => by
    have hpart := hsT.isPart hs
    have hcharts (z) : ∃ e : OpenPartialHomeomorph _ (SignedModel (fullSpace j)),
        z ∈ e.source ∧ X.IsOriented Subtype.val e :=
      (hsT.exists_isOriented hs).imp fun e he => ⟨(he.2 z).1, he.1⟩
    let A := orientedAtlas (k := j) rfl hpart hcharts
    let a : MaximalAtlas (degreeGroupoid (fullSpace (j + 1)))
        ({x : X.Space // X.support x.1 = s} × (univ : Set ℝ)) :=
      A.prod univ (G' := degreeGroupoid (lastIn j univ)) fun _ =>
        liftPartial_mem_degreeGroupoid univ
    let b := (R.strataAtlas (j + 1)).topological
    have hidx : ∀ z : {x : X.Space // X.support x.1 = s} × (univ : Set ℝ),
        h (z.1.1, z.2) ∈ R.stratum (j + 1) := fun z => hf.mem_stratum_iff.2 <| by
      obtain ⟨y, hy, hyc⟩ := hpart.mem_indexSet z.1
      exact ⟨y, (hl _).trans hy, by omega⟩
    let φ : {x : X.Space // X.support x.1 = s} × (univ : Set ℝ) → R.stratum (j + 1) :=
      fun z => ⟨_, hidx z⟩
    have hφ : Continuous φ := (hc.comp (by fun_prop)).subtype_mk _
    have hφi : Injective φ := fun z z' hz => by
      have h := hi (congrArg Subtype.val hz)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    -- the rays of the first complex
    have hρc : Continuous ρ := continuous_iff_continuousAt.2 fun t =>
      (differentiableAt_of_deriv_ne_zero (hρ t).ne').continuousAt
    let F : {x : X.Space // X.support x.1 = s} × (univ : Set ℝ) → K.Space := fun z =>
      ⟨_, ray_mem_points z.1.1 (h01 z.2).1.le (h01 z.2).2.le⟩
    have hF : ∀ e ∈ a.charts, K.IsOriented F e := fun e he => .of_compatible fun z _ => by
      obtain ⟨e', he', hz⟩ := A.exists_mem_source z.1
      have h := prodChart_mem_prod (G' := degreeGroupoid (lastIn j univ)) A
        (fun _ => liftPartial_mem_degreeGroupoid univ) he'
      refine ⟨prodChart univ e', ⟨⟨hz, trivial⟩, trivial⟩, isOriented_ray
        ((mem_orientedAtlas rfl hpart hcharts).1 he') ?_ hρ h01 ?_ fun _ => rfl,
        a.compatible e he _ h⟩
      · intro z y hy
        obtain ⟨y', hy', h⟩ := hpart.mem_indexSet z
        exact (Option.some_inj.1 (hy.symm.trans hy') ▸ h).le
      · refine Continuous.subtype_mk ?_ _
        unfold ray
        fun_prop
    have hT : IsClopen {z | a.IsIsoAt b φ z} :=
      ⟨isClosed_iff_frequently.2 fun z hz => isIsoAt_of_frequently hφ hφi hz,
        isOpen_iff_mem_nhds.2 fun z ⟨e, he, e', he', hz, h⟩ =>
          mem_of_superset (e.open_source.mem_nhds hz) fun y hy => ⟨e, he, e', he', hy, h⟩⟩
    have hiso : ∀ z, a.IsIsoAt b φ z := fun z => by
      refine (isPreconnected_range (f := fun t : ℝ => (z.1, (⟨t, trivial⟩ : (univ : Set ℝ))))
        (by fun_prop)).subset_isClopen hT ⟨(z.1, ⟨2, trivial⟩), ⟨2, rfl⟩, ?_⟩ ⟨z.2, rfl⟩
      have hFs : K.support (F (z.1, ⟨2, trivial⟩)).1 = insert v s :=
        (support_ray z.1.1 (h01 2).1 (h01 2).2).trans (congrArg _ z.1.2)
      have hFφ : ∀ y, 1 < (y.2 : ℝ) → f (φ y) = F y := fun y hy => Subtype.ext (h1 _ _ hy)
      have hvs : (insert v s).card = j + 1 + 1 := by
        rw [Finset.card_insert_of_notMem (mem_faces_link.1 hsT.mem_faces).1, hs]
      have hvT : K.IsTop (insert v s) := (isTop_link hsT.mem_faces).1 hsT
      refine isIsoAt_of_hasLocalDegree hF (fun _ => hf.isOriented_topological) hφ hφi hvs hvs hvT
        hvT hFs (by rwa [hFφ _ one_lt_two]) (F := id) ?_ ?_
      · rw [Int.units_mul_self]
        exact hasLocalDegree_id _
      · filter_upwards [(isOpen_lt continuous_const (continuous_subtype_val.comp
          continuous_snd)).mem_nhds (one_lt_two (α := ℝ))] with y hy
        rw [hFφ y hy, id]
    have hQ : Q.IsOriented (fun z => f' (φ z)) (prodChart univ e) :=
      isOriented_of_isIsoAt (a := a) le_rfl (prodChart_mem_prod _ _
        ((mem_orientedAtlas rfl hpart hcharts).2 he)) fun z _ =>
          ⟨_, _, b, _, φ, fun _ => hf'.isOriented_topological, hiso z, .rfl⟩
    refine isOriented_of_ray (K := univ) (t := ⟨-1, trivial⟩) (hpart.comp θ hθl) (by simp)
      (.of_forall hρ') (h01' _)
      (hf'.isOpenEmbedding.continuous.comp (continuous_subtype_val.comp hφ)) ?_ hQ
    filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds
      (neg_one_lt_zero (R := ℝ))] with t ht z using h0 _ _ ht
  refine ⟨hθl, fun hs ht hsT htT x hx hy => ?_⟩
  have h := key.orientation hs ht hsT htT x hx hy
  rwa [orient_reverse hsT, orient_reverse htT, neg_mul_neg] at h

/-- **The lines of a product keep the orientations**: if a small cylinder on the link of the one
vertex leaves a product in the cylinder on the link of the other, the homeomorphism of the links
along its lines keeps labels and orientations. -/
theorem IsLinkEmbedding.isTopIso (hf : K.IsOpenPart R l f) (hf' : Q.IsOpenPart R l f')
    {k : (Q.link w).Space × Ioo (0 : ℝ) 2 → (K.link v).Space × Ioc (0 : ℝ) 1}
    (hk : IsLinkEmbedding f f' v w k) {Φ : (K.link v).Space × I → (K.link v).Space × Ioc (0 : ℝ) 1}
    (hΦ : IsProductAbove (k ∘ inclusion) univ Φ)
    (hl : ∀ q, (K.link v).labelAt (Φ q).1 = (K.link v).labelAt q.1)
    (θ : (K.link v).Space ≃ₜ (Q.link w).Space)
    (hθ : ∀ x, Φ (x, 0) = k (inclusion (θ x, ⟨1, one_pos, le_rfl⟩))) : IsTopIso θ := by
  obtain ⟨a, b, ha, ha1, hb, hb1, hbf, hkf⟩ := hk.exists_eq
  have hΦc : Continuous Φ := by simpa using hΦ.continuousOn
  have hΦi : Injective Φ := by simpa [injOn_univ] using hΦ.injOn
  have hσ : ∀ t, 2 * Real.sigmoid t ∈ Ioo (0 : ℝ) 2 := fun t =>
    ⟨by linarith [Real.sigmoid_pos t], by linarith [Real.sigmoid_lt_one t]⟩
  have hd : ∀ {r : ℝ}, 0 < r → 2 * r < 1 → ∀ c t,
      0 < deriv (fun t => r * (2 * Real.sigmoid (t - c))) t ∧
        r * (2 * Real.sigmoid (t - c)) ∈ Ioo (0 : ℝ) 1 := fun {r} hr hr1 c t => by
    have h := (((Real.hasDerivAt_sigmoid (t - c)).comp_sub_const t c).const_mul 2).const_mul r
    rw [h.deriv]
    have h0 := Real.sigmoid_pos (t - c)
    have h1 := Real.sigmoid_lt_one (t - c)
    exact ⟨mul_pos hr (mul_pos two_pos (mul_pos h0 (sub_pos.2 h1))), by positivity, by nlinarith⟩
  let q : (K.link v).Space × ℝ → (Q.link w).Space × Ioo (0 : ℝ) 2 := fun p => (θ p.1, ⟨_, hσ p.2⟩)
  let g : (K.link v).Space × ℝ → (K.link v).Space × Ioc (0 : ℝ) 1 := fun p =>
    Φ (p.1, projIcc 0 1 zero_le_one p.2)
  have hq : Continuous q := by fun_prop
  have hg : Continuous g := hΦc.comp (by fun_prop)
  have hs0 : 2 * Real.sigmoid 0 = 1 := by norm_num [Real.sigmoid_zero]
  have hg0 : ∀ p : (K.link v).Space × ℝ, p.2 = 0 → g p = k (q p) := fun p hp => by
    have hq0 : q p = inclusion (θ p.1, ⟨1, one_pos, le_rfl⟩) :=
      Prod.ext rfl (Subtype.ext ((congrArg (2 * Real.sigmoid ·) hp).trans hs0))
    rw [hq0, ← hθ]
    exact congrArg (fun t => Φ (p.1, t)) (projIcc_of_le_left _ hp.le)
  have hg1 : ∀ p : (K.link v).Space × ℝ, 1 ≤ p.2 → g p = (p.1, ⟨1, one_pos, le_rfl⟩) :=
    fun p hp => (congrArg (fun t => Φ (p.1, t)) (projIcc_of_right_le _ hp)).trans
      (hΦ.apply_one _ trivial)
  have hgk : ∀ p p' : (K.link v).Space × ℝ, p'.2 < 0 → g p ≠ k (q p') := fun p p' hp h => by
    have h1 : 2 * Real.sigmoid p'.2 < 1 := by linarith [Real.sigmoid_lt hp]
    have h2 := hΦ.image_eq.le (mem_image_of_mem Φ
      (show (p.1, projIcc 0 1 zero_le_one p.2) ∈ univ ×ˢ univ from ⟨trivial, trivial⟩))
    exact h2.2 ⟨(θ p'.1, ⟨_, (hσ p'.2).1, h1.le⟩), h1, h.symm⟩
  -- the lines
  let m : (K.link v).Space × ℝ → (K.link v).Space × ℝ := fun p =>
    if p.2 ≤ 0 then ((k (q p)).1, b * (k (q p)).2)
    else ((g p).1, b * (g p).2 + (b * (2 * Real.sigmoid (max p.2 1 - 1)) - b))
  have hm0 : ∀ p : (K.link v).Space × ℝ, p.2 ≤ 0 → m p = ((k (q p)).1, b * (k (q p)).2) :=
    fun p hp => if_pos hp
  have hm1 : ∀ p : (K.link v).Space × ℝ, 0 ≤ p.2 → p.2 ≤ 1 → m p = ((g p).1, b * (g p).2) :=
    fun p hp hp1 => by
      rcases hp.eq_or_lt with h | h
      · rw [hm0 p h.ge, hg0 p h.symm]
      · refine (if_neg h.not_ge).trans ?_
        rw [max_eq_right hp1, sub_self, hs0, mul_one, sub_self, add_zero]
  have hm2 : ∀ p : (K.link v).Space × ℝ, 1 ≤ p.2 →
      m p = (p.1, b * (2 * Real.sigmoid (p.2 - 1))) := fun p hp => by
    refine (if_neg (zero_lt_one.trans_le hp).not_ge).trans ?_
    rw [max_eq_left hp, hg1 p hp, mul_one, add_sub_cancel]
  have hmc : Continuous m := by
    have hk' := hk.isOpenEmbedding.continuous
    refine Continuous.if_le (by fun_prop) ?_ continuous_snd continuous_const fun p hp => ?_
    · fun_prop
    · rw [hg0 p hp, hp, max_eq_right zero_le_one, sub_self, hs0, mul_one, sub_self, add_zero]
  have hmi : Injective m := by
    intro p p' h
    wlog hpp : p.2 ≤ p'.2 generalizing p p'
    · exact (this h.symm (le_of_not_ge hpp)).symm
    have hle : ∀ u : Ioc (0 : ℝ) 1, b * u ≤ b := fun u => mul_le_of_le_one_right hb.le u.2.2
    have htop : ∀ u : Ioc (0 : ℝ) 1, 1 < p'.2 → b * u ≠ b * (2 * Real.sigmoid (p'.2 - 1)) :=
      fun u h1 h => by
        have := Real.sigmoid_lt (sub_pos.2 h1)
        nlinarith [hle u]
    have hcancel : ∀ {z z' : (K.link v).Space × Ioc (0 : ℝ) 1},
        (z.1, b * (z.2 : ℝ)) = (z'.1, b * (z'.2 : ℝ)) → z = z' := fun {_ _} h =>
      Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (mul_left_cancel₀ hb.ne' (Prod.ext_iff.1 h).2))
    rcases lt_or_ge p.2 0 with h0 | h0
    · rw [hm0 p h0.le] at h
      rcases le_total p'.2 0 with h0' | h0'
      · rw [hm0 p' h0'] at h
        have h1 := Prod.ext_iff.1 (hk.isOpenEmbedding.injective (hcancel h))
        exact Prod.ext (θ.injective h1.1) (Real.sigmoid_injective (mul_left_cancel₀ two_ne_zero
          (congrArg Subtype.val h1.2)))
      rcases le_or_gt p'.2 1 with h1' | h1'
      · rw [hm1 p' h0' h1'] at h
        exact absurd (hcancel h).symm (hgk p' p h0)
      · rw [hm2 p' h1'.le] at h
        exact absurd (congrArg Prod.snd h) (htop _ h1')
    · have h0' := h0.trans hpp
      rcases le_or_gt p'.2 1 with h1' | h1'
      · rw [hm1 p h0 (hpp.trans h1'), hm1 p' h0' h1'] at h
        have h1 := Prod.ext_iff.1 (hΦi (hcancel h))
        exact Prod.ext h1.1 ((strictMonoOn_projIcc zero_le_one).injOn ⟨h0, hpp.trans h1'⟩
          ⟨h0', h1'⟩ h1.2)
      · rw [hm2 p' h1'.le] at h
        rcases le_total p.2 1 with h1 | h1
        · rw [hm1 p h0 h1] at h
          exact absurd (congrArg Prod.snd h) (htop _ h1')
        · rw [hm2 p h1] at h
          exact Prod.ext (Prod.ext_iff.1 h).1 (sub_left_injective (Real.sigmoid_injective
            (mul_left_cancel₀ two_ne_zero (mul_left_cancel₀ hb.ne' (Prod.ext_iff.1 h).2))))
  have hmb : ∀ p, (m p).2 ∈ Ioo 0 (2 * b) := fun p => by
    have h1 : ∀ u : Ioc (0 : ℝ) 1, b * u ∈ Ioo 0 (2 * b) := fun u =>
      ⟨mul_pos hb u.2.1, by nlinarith [u.2.2]⟩
    rcases le_total p.2 0 with h0 | h0
    · rw [hm0 p h0]
      exact h1 _
    rcases le_total p.2 1 with h2 | h2
    · rw [hm1 p h0 h2]
      exact h1 _
    · rw [hm2 p h2]
      exact ⟨mul_pos hb (hσ _).1, by nlinarith [(hσ (p.2 - 1)).2]⟩
  have hml : ∀ p, (K.link v).labelAt (m p).1 = (K.link v).labelAt p.1 := fun p => by
    rcases le_total p.2 0 with h0 | h0
    · rw [hm0 p h0, hk.labelAt_eq, ← hl (p.1, 0), hθ, hk.labelAt_eq]
      rfl
    rcases le_total p.2 1 with h2 | h2
    · rw [hm1 p h0 h2]
      exact hl _
    · rw [hm2 p h2]
  choose h hh using show ∀ p, ∃ z, (f z).1 = ray v (m p).2 (m p).1.1 from fun p => by
    obtain ⟨h0, h1⟩ := hmb p
    obtain ⟨z, hz⟩ := hbf ⟨_, ray_mem_points (m p).1 h0.le (h1.trans hb1).le⟩
      ((sub_lt_sub_left h1 1).trans_eq (ray_self (apply_eq_zero_of_link _) _).symm)
    exact ⟨z, congrArg Subtype.val hz⟩
  refine hf.isTopIso_of_rays hf' (h := h) ?_ (fun p p' hp => ?_) (fun p => ?_)
    (fun t => (hd hb hb1 1 t).1) (fun t => (hd hb hb1 1 t).2) (fun t => (hd ha ha1 0 t).1)
    (fun t => (hd ha ha1 0 t).2) (fun x t ht => ?_) fun x t ht => ?_
  · refine hf.isOpenEmbedding.isInducing.continuous_iff.2 (continuous_induced_rng.2 ?_)
    rw [show Subtype.val ∘ f ∘ h = _ from funext hh]
    unfold ray
    fun_prop
  · obtain ⟨h1, h2⟩ := eq_of_ray_eq (hmb p).1.ne' ((hh p).symm.trans
      ((congrArg (fun z => (f z).1) hp).trans (hh p')))
    exact hmi (Prod.ext h2 h1)
  · rw [← hml p]
    exact labelAt_ray _ (hmb p).1 ((hmb p).2.trans hb1) _ (hh p)
  · rw [hh, hm2 (x, t) ht.le]
  · obtain ⟨z, hz', hz⟩ := hkf (q (x, t))
    have h1 : h (x, t) = z := hf.isOpenEmbedding.injective (Subtype.ext (by
      rw [hh, hz, hm0 (x, t) ht.le]))
    rw [h1, hz', sub_zero]

end DefectTQFT.StratifiedComplex
