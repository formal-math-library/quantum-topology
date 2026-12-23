/-
The crossing of a surface by the trajectories through a region of the middle level.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Along
import Canon.Lemmas.Manifold.IntegralCurve.DependenceOnStart
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Sutured.DecomposingSurface

/-!
# Crossings

When the trajectories through an open part of the middle level cross a surface once and meet it
nowhere else in the interior, the crossing depends continuously on the point of the level, by
invariance of domain.  Near a point whose trajectory begins at the surface, and near which the
part is connected, the crossings are below the level.

## Main definitions

* `Sutured.Nice.CrossedOnce w f ι S P`.

## Main results

* `Sutured.Nice.CrossedOnce.eventually_crossing`: continuity.
* `Sutured.Nice.CrossedOnce.eventually_time_neg`: below the level near a beginning.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {X : Type*} [TopologicalSpace X]

/-- The trajectories through the open set `P` cross the surface once, and no others meet its
interior; no curve of the field meets it twice. -/
structure CrossedOnce (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (ι : X → M)
    (S : DecomposingSurface γ) (P : Set X) : Prop where
  /-- The field and its height. -/
  field : IsHeightField w f
  /-- The level. -/
  level : IsLevel ι f
  /-- The part of the level is open. -/
  isOpen : IsOpen P
  /-- Interior points are on trajectories through the part. -/
  exists_path : ∀ q ∈ S.carrier ∩ (𝓡∂ 3).interior M, ∃ p ∈ P, ∃ t, (t, q) ∈ path w ι p
  /-- Those cross once. -/
  existsUnique : ∀ p ∈ P, ∃! a, a ∈ path w ι p ∧ a.2 ∈ S.carrier ∩ (𝓡∂ 3).interior M
  /-- No curve meets the surface twice. -/
  eq_of_mem : ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → IsMIntegralCurveOn c w (Icc a b) →
    c a ∈ S.carrier → c b ∈ S.carrier → a = b

namespace CrossedOnce

variable {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {ι : X → M}
  {S : DecomposingSurface γ} {P : Set X} (H : CrossedOnce w f ι S P)

include H

/-- The same surface seen from the other side. -/
theorem neg : CrossedOnce (fun q => -w q) (fun q => -f q) ι S P where
  field := H.field.neg
  level := H.level.neg
  isOpen := H.isOpen
  exists_path q hq := by
    obtain ⟨p, hp, t, ht⟩ := H.exists_path q hq
    exact ⟨p, hp, -t, mem_path_neg.2 (by rwa [neg_neg])⟩
  existsUnique p hp := by
    obtain ⟨⟨t, q⟩, ⟨ha, hq⟩, hu⟩ := H.existsUnique p hp
    refine ⟨(-t, q), ⟨mem_path_neg.2 (by rwa [neg_neg]), hq⟩, ?_⟩
    rintro ⟨t', q'⟩ ⟨ha', hq'⟩
    have := hu (-t', q') ⟨mem_path_neg.1 ha', hq'⟩
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨by linarith [this.1], this.2⟩
  eq_of_mem c a b hab hc ha hb := by
    have h1 := IsHeightField.isMIntegralCurveOn_neg hc
    simp only [neg_neg] at h1
    have := H.eq_of_mem _ (-b) (-a) (neg_le_neg hab) h1 (by simpa using hb) (by simpa using ha)
    linarith

/-- A trajectory does not meet the surface at two times. -/
theorem time_eq {p : X} {t t' : ℝ} {q q' : M} (hq : (t, q) ∈ path w ι p)
    (hq' : (t', q') ∈ path w ι p) (hS : q ∈ S.carrier) (hS' : q' ∈ S.carrier) : t = t' := by
  have key : ∀ {t t' : ℝ} {q q' : M}, (t, q) ∈ path w ι p → (t', q') ∈ path w ι p →
      q ∈ S.carrier → q' ∈ S.carrier → t ≤ t' → t = t' := by
    rintro t t' q q' ⟨c, hc, hc0, hc1⟩ ⟨d, hd, hd0, hd1⟩ hS hS' hle
    obtain ⟨e, he, hec, hed⟩ := exists_curve_union H.field hc hd (s := 0)
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩ (hc0.trans hd0.symm)
    exact H.eq_of_mem e t t' hle
      (he.mono (Icc_subset_Icc ((min_le_left _ _).trans (min_le_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))))
      (by rw [hec right_mem_uIcc, show c t = q from hc1]; exact hS)
      (by rw [hed right_mem_uIcc, show d t' = q' from hd1]; exact hS')
  rcases le_total t t' with h | h
  · exact key hq hq' hS hS' h
  · exact (key hq' hq hS' hS h).symm

variable [ChartedSpace ℂ X]

/-- **The crossing depends continuously on the point of the level.** -/
theorem eventually_crossing {p : X} {t : ℝ} {q : M} (hp : (t, q) ∈ path w ι p)
    (hq : q ∈ S.carrier ∩ (𝓡∂ 3).interior M) {O : Set M} (hO : O ∈ 𝓝 q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p' in 𝓝 p, ∀ t' q', (t', q') ∈ path w ι p' → q' ∈ S.carrier ∩ (𝓡∂ 3).interior M →
      q' ∈ O ∧ |t' - t| < η := by
  classical
  have hι := H.level
  have h := H.field
  have hlt : |f q| < 1 := h.abs_lt_one hq.2
  have : Nonempty X := ⟨p⟩
  obtain ⟨⟨⟨x₀, r⟩, hr, hx₀⟩, hqi⟩ := hq
  obtain rfl : r = 0 := hr
  have hx₀i : S.tube (x₀, 0) ∈ (𝓡∂ 3).interior M := hx₀ ▸ hqi
  set j : S.Surface → M := fun x => S.tube (x, 0)
  have hj : Continuous j :=
    S.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hjinj : Injective j := fun a b e => congrArg Prod.fst (S.isDecomposingTube.2.1.injective e)
  have hint : ∀ x, j x ∈ (𝓡∂ 3).interior M → (𝓡∂ 2).IsInteriorPoint x := fun x hx =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb =>
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
        ((S.isDecomposingTube.2.2.2.1 (x, 0)).2 hb)
  obtain ⟨e, he⟩ :=
    (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 2) x₀).1 (hint x₀ hx₀i)
  -- the foot
  have hfoot : ∀ x, j x ∈ (𝓡∂ 3).interior M → ∃ a : ℝ × X, (a.1, j x) ∈ path w ι a.2 := fun x hx =>
    let ⟨p', _, t', ht'⟩ := H.exists_path (j x) ⟨⟨(x, 0), rfl, rfl⟩, hx⟩
    ⟨(t', p'), ht'⟩
  choose! F hF using hfoot
  have hFc : ∀ x, j x ∈ (𝓡∂ 3).interior M → ContinuousAt (fun y => (F y).2) x := fun x hx U hU => by
    show ∀ᶠ y in 𝓝 x, (F y).2 ∈ U
    filter_upwards [hj.continuousAt.eventually (hι.eventually_mem_of_path h (hF x hx)
      (h.abs_lt_one hx) hU one_pos),
      hj.continuousAt.preimage_mem_nhds ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds hx)]
      with y hy hyi
    exact (hy _ _ (hF y hyi)).1
  set W := {x | x ∈ e.source ∧ j x ∈ (𝓡∂ 3).interior M ∧ j x ∈ interior O ∧
    (F x).2 ∈ (chartAt ℂ p).source} ∩ interior {x | |(F x).1 - t| < η}
  have hp₀ : (F x₀).1 = t ∧ (F x₀).2 = p :=
    hι.path_unique h (hF x₀ hx₀i) (show (t, j x₀) ∈ path w ι p by
      rw [show j x₀ = q from hx₀]; exact hp)
  have hWo : IsOpen W := by
    refine IsOpen.inter (isOpen_iff_mem_nhds.2 fun x ⟨hxe, hxi, hxO, hxc⟩ => ?_) isOpen_interior
    filter_upwards [e.open_source.mem_nhds hxe,
      hj.continuousAt.preimage_mem_nhds ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds hxi),
      hj.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hxO),
      (hFc x hxi).preimage_mem_nhds ((chartAt ℂ p).open_source.mem_nhds hxc)] with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hx₀W : x₀ ∈ W := by
    refine ⟨⟨he, hx₀i, ?_, by rw [hp₀.2]; exact mem_chart_source ℂ p⟩, ?_⟩
    · show S.tube (x₀, 0) ∈ interior O
      rw [hx₀]
      exact mem_interior_iff_mem_nhds.2 hO
    · refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [hj.continuousAt.eventually (hι.eventually_mem_of_path h (hF x₀ hx₀i)
        (h.abs_lt_one hx₀i) univ_mem hη),
        hj.continuousAt.preimage_mem_nhds ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds hx₀i)]
        with y hy hyi
      show |(F y).1 - t| < η
      have h1 := (hy _ _ (hF y hyi)).2
      rwa [hp₀.1] at h1
  -- the image of a neighbourhood of the crossing
  have hopen : IsOpen ((fun v => chartAt ℂ p (F (e.symm v)).2) '' (e '' W)) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq
      (by rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex])
      (e.isOpen_image_of_subset_source hWo fun x hx => hx.1.1) ?_ ?_
    · rintro _ ⟨x, ⟨⟨hxe, hxi, -, hxc⟩, -⟩, rfl⟩
      refine ((chartAt ℂ p).continuousAt (by rw [e.left_inv hxe]; exact hxc)).comp_continuousWithinAt
        (f := fun v => (F (e.symm v)).2) ?_
      refine (ContinuousAt.comp (g := fun y => (F y).2) ?_
        (e.continuousAt_symm (e.map_source hxe))).continuousWithinAt
      rw [e.left_inv hxe]
      exact hFc x hxi
    · rintro _ ⟨x, ⟨⟨hxe, hxi, -, hxc⟩, -⟩, rfl⟩ _ ⟨y, ⟨⟨hye, hyi, -, hyc⟩, -⟩, rfl⟩ heq
      simp only [e.left_inv hxe, e.left_inv hye] at heq
      have hfe : (F x).2 = (F y).2 := (chartAt ℂ p).injOn hxc hyc heq
      obtain ⟨p'', hp'', t'', ht''⟩ := H.exists_path (j x) ⟨⟨(x, 0), rfl, rfl⟩, hxi⟩
      have hFP : (F x).2 ∈ P := (hι.path_unique h (hF x hxi) ht'').2 ▸ hp''
      have := (H.existsUnique _ hFP).unique (y₁ := ((F x).1, j x)) (y₂ := ((F y).1, j y))
        ⟨hF x hxi, ⟨(x, 0), rfl, rfl⟩, hxi⟩ ⟨hfe ▸ hF y hyi, ⟨(y, 0), rfl, rfl⟩, hyi⟩
      exact congrArg e (hjinj (congrArg Prod.snd this))
  have hnhd : (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹'
      ((fun v => chartAt ℂ p (F (e.symm v)).2) '' (e '' W)) ∈ 𝓝 p := by
    refine inter_mem (chart_source_mem_nhds ℂ p) ?_
    refine ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).preimage_mem_nhds
      (hopen.mem_nhds ⟨e x₀, ⟨x₀, hx₀W, rfl⟩, ?_⟩)
    simp only [e.left_inv he, hp₀.2]
  filter_upwards [hnhd] with p' ⟨hp's, _, ⟨x, hxW, rfl⟩, hxe⟩ t' q' hpath hq'
  obtain ⟨⟨hxs, hxi, hxO, hxc⟩, hxη⟩ := hxW
  simp only [e.left_inv hxs] at hxe
  obtain rfl : (F x).2 = p' := (chartAt ℂ p).injOn hxc hp's hxe
  obtain ⟨p'', hp'', t'', ht''⟩ := H.exists_path (j x) ⟨⟨(x, 0), rfl, rfl⟩, hxi⟩
  have hFP : (F x).2 ∈ P := (hι.path_unique h (hF x hxi) ht'').2 ▸ hp''
  obtain ⟨rfl, rfl⟩ : t' = (F x).1 ∧ q' = j x := Prod.mk.injEq .. ▸
    (H.existsUnique _ hFP).unique (y₁ := (t', q')) (y₂ := ((F x).1, j x))
      ⟨hpath, hq'⟩ ⟨hF x hxi, ⟨(x, 0), rfl, rfl⟩, hxi⟩
  exact ⟨interior_subset hxO, interior_subset (s := {x | |(F x).1 - t| < η}) hxη⟩

/-- **Near a point whose trajectory begins at the surface the crossings are below the level.** -/
theorem eventually_time_neg {p : X} {tb : ℝ} {qb : M} (htb : tb < 0)
    (hqb : (tb, qb) ∈ path w ι p) (hS : qb ∈ S.carrier)
    (hdense : S.carrier ⊆ closure (S.carrier ∩ (𝓡∂ 3).interior M))
    (hclosed : IsClosed S.carrier)
    (hconn : ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ IsPreconnected (V ∩ P)) :
    ∀ᶠ p' in 𝓝 p, p' ∈ P → ∀ t q, (t, q) ∈ path w ι p' →
      q ∈ S.carrier ∩ (𝓡∂ 3).interior M → t < 0 := by
  have hι := H.level
  have h := H.field
  have h0 : ι p ∉ S.carrier := fun hp0 =>
    htb.ne (H.time_eq hqb ⟨fun _ => ι p, by
      rw [uIcc_self]; exact Manifold.isMIntegralCurveOn_singleton _ _ _, rfl, rfl⟩ hS hp0)
  obtain ⟨U, hU, hUsub, hUc⟩ := hconn {p' | ι p' ∉ S.carrier}
    ((hclosed.isOpen_compl.preimage hι.isEmbedding.continuous).mem_nhds h0)
  have hne : ∀ p' ∈ U, ∀ t q, (t, q) ∈ path w ι p' → q ∈ S.carrier → t ≠ 0 := by
    rintro p' hp' t q ⟨c, -, hc0, hc1⟩ hq rfl
    exact hUsub hp' ((hc0.symm.trans hc1) ▸ hq)
  set N := {p' | p' ∈ P ∧ ∃ t q, (t, q) ∈ path w ι p' ∧ q ∈ S.carrier ∩ (𝓡∂ 3).interior M ∧ t < 0}
  set N' := {p' | p' ∈ P ∧ ∃ t q, (t, q) ∈ path w ι p' ∧ q ∈ S.carrier ∩ (𝓡∂ 3).interior M ∧ 0 < t}
  have hopen : ∀ (σ : ℝ → Prop), IsOpen {t | σ t} → IsOpen {p' | p' ∈ P ∧ ∃ t q,
      (t, q) ∈ path w ι p' ∧ q ∈ S.carrier ∩ (𝓡∂ 3).interior M ∧ σ t} := by
    refine fun σ hσ => isOpen_iff_mem_nhds.2 fun p' ⟨hp', t, q, hpath, hq, hσt⟩ => ?_
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hσ t hσt
    filter_upwards [H.eventually_crossing hpath hq univ_mem hη, H.isOpen.mem_nhds hp']
      with p'' hev hp''
    obtain ⟨⟨t', q'⟩, ⟨hpath', hq'⟩, -⟩ := H.existsUnique p'' hp''
    exact ⟨hp'', t', q', hpath', hq', hball (Metric.mem_ball.2 (by
      rw [Real.dist_eq]; exact (hev t' q' hpath' hq').2))⟩
  have hN : IsOpen N := hopen _ isOpen_Iio
  have hN' : IsOpen N' := hopen _ isOpen_Ioi
  have hdisj : Disjoint N N' := Set.disjoint_left.2
    fun p' ⟨hp', t, q, hpath, hq, ht⟩ ⟨_, t', q', hpath', hq', ht'⟩ => by
      linarith [H.time_eq hpath hpath' hq.1 hq'.1]
  have hcover : U ∩ P ⊆ N ∪ N' := fun p' ⟨hp'U, hp'⟩ => by
    obtain ⟨⟨t, q⟩, ⟨hpath, hq⟩, -⟩ := H.existsUnique p' hp'
    rcases (hne p' hp'U t q hpath hq.1).lt_or_gt with ht | ht
    exacts [Or.inl ⟨hp', t, q, hpath, hq, ht⟩, Or.inr ⟨hp', t, q, hpath, hq, ht⟩]
  -- a crossing below the level near the beginning
  obtain ⟨p₁, hp₁, hp₁N⟩ : ∃ p₁ ∈ U, p₁ ∈ N := by
    have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
    have hw1 : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent 1
        fun x => (⟨x, w x⟩ : TangentBundle (𝓡∂ 3) M) := h.contMDiff_field.of_le (by simp)
    obtain ⟨c, hc, hc0, hc1⟩ := id hqb
    change IsMIntegralCurveOn c w (uIcc 0 tb) at hc
    change c tb = qb at hc1
    rw [uIcc_of_ge htb.le] at hc
    have hfq : f qb < 0 := hι.height_neg h hqb htb
    obtain ⟨δ₁, hδ₁, hstay⟩ := Manifold.exists_eventually_curve_mem hw1 qb
      ((isOpen_lt h.contMDiff_height.continuous continuous_const).mem_nhds hfq)
    obtain ⟨δ₂, hδ₂, hend⟩ := Manifold.exists_eventually_curve_endpoint_mem hw1 qb
    set δ := min (min δ₁ δ₂) (-tb / 2)
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
    have hδt : δ ≤ -tb / 2 := min_le_right _ _
    obtain ⟨s, hs, hslt⟩ := h.exists_abs_lt c tb (tb + δ) (by linarith)
      (hc.mono (Icc_subset_Icc_right (by linarith)))
    have hspath : (s, c s) ∈ path w ι p := by
      simpa using mem_path_of_curve (p := p) hc (s := 0) (t := s) ⟨htb.le, le_rfl⟩
        ⟨hs.1, by linarith [hs.2]⟩ hc0
    have hc' : IsMIntegralCurveOn (fun u => c (u + tb)) w (Icc 0 (s - tb)) :=
      (hc.comp_add tb).mono fun u hu => show u + tb ∈ Icc tb 0 from
        ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
    have hW : {z | ∀ t' p', (t', z) ∈ path w ι p' → p' ∈ U} ∈
        𝓝 ((fun u => c (u + tb)) (s - tb)) := by
      show _ ∈ 𝓝 (c (s - tb + tb))
      rw [sub_add_cancel]
      exact (hι.eventually_mem_of_path h hspath hslt hU one_pos).mono
        fun z hz t' p' hp' => (hz t' p' hp').1
    have hev := (hstay.and (hend (s - tb) (fun u => c (u + tb)) (by linarith [hs.1])
      (((by linarith [hs.2] : s - tb ≤ δ)).trans
        ((min_le_left _ _).trans (min_le_right _ _))) hc' (by simpa using hc1) _ hW)).and
      (h.contMDiff_height.continuous.continuousAt.eventually (eventually_lt_nhds hfq))
    obtain ⟨y, hyS, ⟨hy1, hy2⟩, hyf⟩ :=
      ((mem_closure_iff_frequently.1 (hdense hS)).and_eventually hev).exists
    obtain ⟨p₁, hp₁, t, ht⟩ := H.exists_path y hyS
    have ht0 : t < 0 := (hι.time_neg_iff h ht).2 hyf
    refine ⟨p₁, ?_, hp₁, t, y, ht, hyS, ht0⟩
    obtain ⟨d, hd, hd0, hd1⟩ := id ht
    change IsMIntegralCurveOn d w (uIcc 0 t) at hd
    change d t = y at hd1
    rw [uIcc_of_ge ht0.le] at hd
    have hd' : ∀ T ≤ -t, IsMIntegralCurveOn (fun u => d (u + t)) w (Icc 0 T) := fun T hT =>
      (hd.comp_add t).mono fun u hu => show u + t ∈ Icc t 0 from
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rcases lt_or_ge (-t) (s - tb) with hlt | hge
    · have h1 := hy1 (-t) (fun u => d (u + t))
        (by linarith [hs.2, min_le_left δ₁ δ₂, min_le_left (min δ₁ δ₂) (-tb / 2)])
        (hd' _ le_rfl) (by simpa using hd1) (-t) ⟨by linarith, le_rfl⟩
      simp [hd0, hι.height_eq] at h1
    · have hpath := mem_path_of_curve (p := p₁) hd (s := 0) (t := s - tb + t)
        ⟨ht0.le, le_rfl⟩ ⟨by linarith [hs.1], by linarith⟩ hd0
      rw [sub_zero] at hpath
      exact hy2 (fun u => d (u + t)) (hd' _ hge) (by simpa using hd1) _ p₁ hpath
  filter_upwards [hU] with p' hp'U hp'
  have hsub : U ∩ P ⊆ N := hUc.subset_left_of_subset_union hN hN' hdisj hcover
    ⟨p₁, ⟨hp₁, hp₁N.1⟩, hp₁N⟩
  intro t q hpath hq
  obtain ⟨-, t', q', hpath', hq', ht'⟩ := hsub ⟨hp'U, hp'⟩
  rwa [H.time_eq hpath hpath' hq.1 hq'.1]

end CrossedOnce

end Sutured.Nice
