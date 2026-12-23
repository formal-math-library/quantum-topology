/-
Sections of late curves on the parts of their sources near one level.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenNeck
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.NearbySection
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Sections of late curves near one level

Late curves that live on parts of the source of a level, which exhaust it up to punctures at one
end, and whose values converge there to those of the curve of the level, are on smaller parts the
maps of sections of a model of the level that tend to the section of its curve: in the flat charts
at the crossings beyond the smaller parts the values are led over to those of the curve by a
cut-off function.

## Main results

* `BorderedFloer.Strips.IsCurveLikeAt.congr_of_eventuallyEq`: it is a local property.
* `BorderedFloer.Strips.CurveModel.exists_cut_maps`: maps equal to late curves on the parts.
* `BorderedFloer.Strips.CurveModel.exists_cut_sections`: **the sections**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {v : X → ℂ} {Pm Pp E : Set X}

/-- **The properties of a curve at a point are local.** -/
theorem IsCurveLikeAt.congr_of_eventuallyEq {f g : X → H.Surface} {q : X}
    (hf : IsCurveLikeAt v Pm Pp E f q) (h : g =ᶠ[𝓝 q] f) : IsCurveLikeAt v Pm Pp E g q where
  smooth hq := (hf.smooth hq).congr_of_eventuallyEq h
  puncture := by rw [h.eq_of_nhds]; exact hf.puncture
  boundary hq := by rw [h.eq_of_nhds]; exact hf.boundary hq
  continuousAt hq := (hf.continuousAt hq).congr h.symm
  decay hq c hc hcv ε hε hhigh hside b' hb' hqb := by
    intro g'
    rw [h.eq_of_nhds] at hqb ⊢
    obtain ⟨h0, R, δ, hδ, K, hK⟩ := hf.decay hq c hc hcv ε hε hhigh hside b' hb' hqb
    obtain ⟨R', hR'⟩ := hhigh _ h
    refine ⟨h0, max R R', δ, hδ, K, fun a ha haR => ?_⟩
    have hsame : ∀ z ∈ HeegaardFloer.strip, R' < ε * z.2 →
        g (c.invFun (toC z)) = f (c.invFun (toC z)) := fun z hz hzR =>
      (hR' (toC z)
        (by simpa [StripCover.closedStrip, Complex.equivRealProdCLM_symm_apply] using hz.1)
        (by simpa [Complex.equivRealProdCLM_symm_apply] using hzR)).2
    have hev : g' =ᶠ[𝓝[HeegaardFloer.strip] a]
        fun a => b' (f (c.invFun (toC a))) := by
      filter_upwards [inter_mem_nhdsWithin HeegaardFloer.strip
        ((isOpen_lt continuous_const (by fun_prop)).mem_nhds haR :
          {z : ℝ × ℝ | max R R' < ε * z.2} ∈ 𝓝 a)] with z hz
      exact congrArg b' (hsame z hz.1 ((le_max_right _ _).trans_lt hz.2))
    have hg' : g' a = b' (f (c.invFun (toC a))) := hev.self_of_nhdsWithin ha
    obtain ⟨h1, h2, h3, h4⟩ := hK a ha ((le_max_left _ _).trans_lt haR)
    rw [hsame a ha ((le_max_right _ _).trans_lt haR)]
    refine ⟨h1, h2.congr_of_eventuallyEq hev hg', by rw [hg']; exact h3, ?_⟩
    rw [hev.fderivWithin_eq_of_mem ha]
    exact h4

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- **Values near those of the curve** on parts converge to them where one is in the parts. -/
theorem eventually_mem_of_near {u : X → H.Surface} (hu : Continuous u) {A : ℕ → Set X}
    {g : ℕ → X → H.Surface}
    (hW : ∀ W : Set (H.Surface × H.Surface), IsOpen W → (∀ z, (z, z) ∈ W) →
      ∀ᶠ n in atTop, ∀ r ∈ A n, (u r, g n r) ∈ W)
    {r : X} {G : Set H.Surface} (hG : G ∈ 𝓝 (u r)) :
    ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r, a.2 ∈ A a.1 → g a.1 a.2 ∈ G := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have : LocallyCompactSpace H.Surface := ChartedSpace.locallyCompactSpace ℂ H.Surface
  obtain ⟨F, hF, hFc, hFG⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hG)
  filter_upwards [tendsto_fst.eventually (hW ((Fᶜ ×ˢ univ) ∪ (univ ×ˢ interior G))
      ((hFc.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod isOpen_interior))
      fun z => (em (z ∈ F)).elim (fun hz => .inr ⟨mem_univ _, hFG hz⟩)
        fun hz => .inl ⟨hz, mem_univ _⟩),
    tendsto_snd.eventually (hu.continuousAt.eventually hF)] with a h1 h2 ha
  rcases h1 a.2 ha with h | h
  · exact absurd h2 h.1
  · exact interior_subset h.2

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {ι κ : Type} [Fintype ι] [Fintype κ]
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

namespace CurveModel

variable (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) [CompactSpace X] [BorderedRiemannSurface X]
  {Jn : ℕ → H.StructureFamily} {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {xn yn : ℕ → H.Generator}
  {ρn : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {b : ℕ → M.data.Parameter}
  {Φ : ∀ n, X → Xn n}
  (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
  (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
    (closedBall (M.data.centre l') (M.data.bump l').rOut))
  (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
  (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (hn : ∀ n, IsSimpleCurve H (Jn n) (xn n) (yn n) (ρn n) (Pmn n) (Ppn n) (En n) (un n) (vn n))
  (hb : Tendsto b atTop (𝓝 0)) {Q : Set X} (hQ : Q ⊆ Pm ∪ Pp) {O T S : ℕ → Set X}
  (hparts : ∀ᶠ n in atTop, IsOpen (O n) ∧ IsClosed (T n) ∧ IsClosed (S n) ∧
    Disjoint (S n) (T n) ∧ closure (S n)ᶜ ⊆ O n ∧ ∀ q ∈ Q, S n ∈ 𝓝 q)
  (hΦ : ∀ᶠ n in atTop, ContinuousOn (Φ n) (O n) ∧ InjOn (Φ n) (O n) ∧
    (∀ A ⊆ O n, IsOpen A → IsOpen (Φ n '' A)) ∧
    ∀ r ∈ O n, (Φ n r ∈ Pmn n ↔ r ∈ Pm) ∧ (Φ n r ∈ Ppn n ↔ r ∈ Pp) ∧ (Φ n r ∈ En n ↔ r ∈ E) ∧
      (Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
      (r ∉ Pm ∪ Pp → vn n (Φ n r) = M.data.deform (b n) r))
  (hexhaust : ∀ r ∉ Q, ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r, a.2 ∈ T a.1)
  (hnear : ∀ W : Set (H.Surface × H.Surface), IsOpen W → (∀ z, (z, z) ∈ W) →
    ∀ᶠ n in atTop, ∀ r ∈ O n, (u r, un n (Φ n r)) ∈ W)
include h hV hJ hsep hE hJn hn hb hQ hparts hΦ hexhaust hnear

/-- **Cut maps.**  There are maps with the properties of curves that converge to the curve, have
holomorphic readings at its punctures at east infinity and are the late curves on the smaller
parts. -/
theorem exists_cut_maps :
    ∃ f : ℕ → X → H.Surface, (∀ᶠ n in atTop, ∀ q, IsCurveLikeAt v Pm Pp E (f n) q) ∧
      (∀ r, Tendsto (fun a : ℕ × X => f a.1 a.2) (atTop ×ˢ 𝓝 r) (𝓝 (u r))) ∧
      (∀ j, ∀ q ∈ E, q ∈ M.cover.nbhd j → M.HasEastReadings f j q) ∧
      ∀ᶠ n in atTop, ∀ r ∈ T n, f n r = un n (Φ n r) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have := fun n => (hn n).source.1
  have := fun n => (hn n).source.2
  have hv := h.isStripMap
  have hbad : (Pm ∪ Pp ∪ E).Finite := h.punctures.1
  -- the charts at the crossings
  choose i hi using fun q : Q => mem_iUnion.1 (M.cover.covers.symm.subset (mem_univ (q : X)))
  set c : Q → OpenPartialHomeomorph H.Surface ℂ := fun q => M.cover.readingChart (i q)
  have hc : ∀ q : Q, IsFlatChart H (c q) ∧ u q ∈ (c q).source ∧ c q (u q) = 0 := fun q => by
    have hqP := hQ q.2
    have hiE : Disjoint (M.cover.nbhd (i q)) E := disjoint_left.2 fun a ha haE => by
      obtain rfl : a = q := M.cover.puncture_single (i q) ⟨.inr haE, ha⟩ ⟨.inl hqP, hi q⟩
      exact disjoint_left.1 h.punctures.2.2.2 hqP haE
    have hbc := M.cover.isFlatChart_readingChart hiE
    have hus := M.cover.mapsTo_readingChart (i q) (hi q)
    obtain ⟨ε, hε, -, hhigh, -⟩ := M.cover.exists_end_side hv hqP (hi q)
    exact ⟨hbc, hus, (h.exists_reading_bounds hJ hqP (M.cover.chart (i q))
      (M.cover.disjoint_source _) (M.cover.coord_eq _ ⟨q, hi q, hv.subset_boundary hqP⟩) hε hhigh
      hbc hus).1⟩
  have hball : ∀ q : Q, ∃ ρ > (0 : ℝ), ball (0 : ℂ) ρ ⊆ (c q).target := fun q =>
    Metric.isOpen_iff.1 (c q).open_target 0 ((hc q).2.2 ▸ (c q).map_source (hc q).2.1)
  choose ρ hρ hρt using hball
  obtain ⟨U, hU, hUd⟩ := (hbad.subset (hQ.trans subset_union_left)).t2_separation
  set N : Q → Set X := fun q => U q ∩ ((Pm ∪ Pp ∪ E) \ {(q : X)})ᶜ ∩
    u ⁻¹' ((c q).source ∩ c q ⁻¹' ball 0 (ρ q / 2))
  have hN : ∀ q : Q, IsOpen (N q) ∧ (q : X) ∈ N q := fun q =>
    ⟨((hU q).2.inter (hbad.subset sdiff_subset).isClosed.isOpen_compl).inter
      (((c q).isOpen_inter_preimage isOpen_ball).preimage h.continuous.1),
    ⟨(hU q).1, fun hq => hq.2 rfl⟩, (hc q).2.1, by
      rw [mem_preimage, (hc q).2.2]
      exact mem_ball_self (half_pos (hρ q))⟩
  have hNd : ∀ {q q' : Q} {r : X}, r ∈ N q → r ∈ N q' → q = q' := fun {q q' r} h1 h2 =>
    by_contra fun hne => disjoint_left.1 (hUd q.2 q'.2 fun e => hne (Subtype.ext e)) h1.1.1 h2.1.1
  have hfin : Finite Q := (hbad.subset (hQ.trans subset_union_left)).to_subtype
  -- near a crossing the late values are in its chart
  have hclose : ∀ᶠ n in atTop, ∀ q : Q, ∀ r ∈ N q ∩ O n,
      un n (Φ n r) ∈ (c q).source ∧ ‖c q (un n (Φ n r))‖ < ρ q := eventually_all.2 fun q => by
    have hsub : closedBall (0 : ℂ) (ρ q / 2) ⊆ (c q).target :=
      (closedBall_subset_ball (half_lt_self (hρ q))).trans (hρt q)
    have hK : IsClosed ((c q).symm '' closedBall 0 (ρ q / 2)) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        ((c q).continuousOn_symm.mono hsub)).isClosed
    filter_upwards [hnear (((c q).symm '' closedBall 0 (ρ q / 2))ᶜ ×ˢ univ ∪
      univ ×ˢ ((c q).source ∩ c q ⁻¹' ball 0 (ρ q)))
      ((hK.isOpen_compl.prod isOpen_univ).union
        (isOpen_univ.prod ((c q).isOpen_inter_preimage isOpen_ball)))
      fun z => (em (z ∈ (c q).symm '' closedBall 0 (ρ q / 2))).elim (fun hz => by
          obtain ⟨w, hw, rfl⟩ := hz
          refine .inr ⟨mem_univ _, (c q).map_target (hsub hw), ?_⟩
          rw [mem_preimage, (c q).right_inv (hsub hw)]
          exact closedBall_subset_ball (half_lt_self (hρ q)) hw)
        fun hz => .inl ⟨hz, mem_univ _⟩] with n hn r hr
    rcases hn r hr.2 with h' | h'
    · exact absurd ⟨_, ball_subset_closedBall hr.1.2.2, (c q).left_inv hr.1.2.1⟩ h'.1
    · exact ⟨h'.2.1, mem_ball_zero_iff.1 h'.2.2⟩
  -- the cut-off functions
  have hχ : ∀ n, ∃ χ : C^∞⟮𝓡∂ 2, X; 𝓘(ℝ), ℝ⟯, IsClosed (S n) → IsClosed (T n) →
      Disjoint (S n) (T n) →
        EqOn χ 0 (S n) ∧ EqOn χ 1 (T n) ∧ ∀ r, χ r ∈ Icc (0 : ℝ) 1 := fun n => by
    by_cases hh : IsClosed (S n) ∧ IsClosed (T n) ∧ Disjoint (S n) (T n)
    · obtain ⟨χ, h1, h2, h3⟩ :=
        exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 2) (n := ⊤) hh.1 hh.2.1 hh.2.2
      exact ⟨χ, fun _ _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ hh⟩
  choose χ hχ using hχ
  let blend : ℕ → Q → X → ℂ := fun n q r =>
    c q (u r) + χ n r • (c q (un n (Φ n r)) - c q (u r))
  let f : ℕ → X → H.Surface := fun n r =>
    if hr : ∃ q : Q, r ∈ N q then (c hr.choose).symm (blend n hr.choose r) else un n (Φ n r)
  have hfN : ∀ n q, ∀ r ∈ N q, f n r = (c q).symm (blend n q r) := fun n q r hr => by
    have hex : ∃ q : Q, r ∈ N q := ⟨q, hr⟩
    simp only [f, dif_pos hex, hNd hex.choose_spec hr]
  have hall : ∀ᶠ n in atTop, (∀ r, χ n r ∈ Icc (0 : ℝ) 1) ∧ (tsupport (χ n) ⊆ O n) ∧
      (∀ r ∈ S n, χ n r = 0) ∧ (∀ q : Q, ∀ r ∈ N q, ‖blend n q r‖ < ρ q) ∧
      (∀ r ∈ T n, r ∈ O n ∧ f n r = un n (Φ n r)) := by
    filter_upwards [hparts, hclose] with n ⟨_, hT, hS, hd, hSO, _⟩ hcl
    obtain ⟨h0, h1, h01⟩ := hχ n hS hT hd
    have hsupp : Function.support (χ n) ⊆ (S n)ᶜ := fun r hr hrS => hr (h0 hrS)
    have hts : tsupport (χ n) ⊆ O n := (closure_mono hsupp).trans hSO
    refine ⟨h01, hts, fun r hr => h0 hr, fun q r hr => ?_, fun r hr => ?_⟩
    · have hsmall : c q (u r) ∈ ball (0 : ℂ) (ρ q) :=
        ball_subset_ball (half_le_self (hρ q).le) hr.2.2
      rw [← mem_ball_zero_iff]
      by_cases hr0 : χ n r = 0
      · simpa [blend, hr0] using hsmall
      · exact (convex_ball _ _).add_smul_sub_mem hsmall
          (mem_ball_zero_iff.2 (hcl q r ⟨hr, hts (subset_tsupport _ hr0)⟩).2) (h01 r)
    have hrO : r ∈ O n := hts (subset_tsupport _ (by
      rw [Function.mem_support, h1 hr]; exact one_ne_zero))
    refine ⟨hrO, ?_⟩
    by_cases hex : ∃ q : Q, r ∈ N q
    · obtain ⟨q, hq⟩ := hex
      rw [hfN n q r hq]
      have : χ n r = 1 := h1 hr
      simp only [blend, this, one_smul, add_sub_cancel]
      exact (c q).left_inv (hcl q r ⟨hq, hrO⟩).1
    · simp only [f, dif_neg hex]
  -- outside the charts the parts cover
  have hcompl : ∀ᶠ n in atTop, ∀ r ∈ (⋃ q, N q)ᶜ, T n ∈ 𝓝 r := by
    refine eventually_forall_of_local (Q := fun n r => T n ∈ 𝓝 r)
      (isOpen_iUnion fun q => (hN q).1).isClosed_compl.isCompact fun r hr => ?_
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hexhaust r fun hrQ =>
      hr (mem_iUnion.2 ⟨⟨r, hrQ⟩, (hN ⟨r, hrQ⟩).2⟩))
    exact eventually_prod_iff.2 ⟨pa, hpa, fun r' => ∀ᶠ r'' in 𝓝 r', pb r'',
      hpb.eventually_nhds, fun hn r' hr' => hr'.mono fun r'' hr'' => hab hn hr''⟩
  refine ⟨f, ?_, fun r => ?_, fun j q hqE hqj => ?_, hall.mono fun n hn r hr => (hn.2.2.2.2 r hr).2⟩
  · -- curves at every point
    have hself : ∀ r, IsCurveLikeAt v Pm Pp E u r := fun r => h.isCurveLikeAt_of_lift hJ hv M.data
      ((M.data.eventually_exists_adapted hv).self_of_nhds.imp fun _ hC => hC.1) isOpen_univ
      continuousOn_id Function.injective_id.injOn (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun r _ _ => by rw [M.data.deform_zero]; rfl)
      (fun _ _ => rfl) (mem_univ r)
    filter_upwards [hall, hcompl, hparts, hΦ, hclose,
      hb.eventually (M.data.eventually_exists_adapted hv)]
      with n ⟨h01, hts, h0, hbl, hT⟩ hout ⟨hOo, _, _, _, _, hSQ⟩ ⟨hΦc, hΦi, _, hiff⟩ hcl hada r
    have hlift : r ∈ O n → IsCurveLikeAt v Pm Pp E (fun a => un n (Φ n a)) r :=
      (hn n).isCurveLikeAt_of_lift (hJn n) hv M.data (hada.imp fun _ hC => hC.1) hOo hΦc hΦi
        (fun a ha => ⟨(hiff a ha).1, (hiff a ha).2.1⟩) (fun a ha => (hiff a ha).2.2.1)
        (fun a ha => (hiff a ha).2.2.2.1) (fun a ha => (hiff a ha).2.2.2.2) (fun _ _ => rfl)
    by_cases hrN : r ∈ ⋃ q, N q
    swap
    · have hrT := hout r hrN
      exact (hlift (hT r (mem_of_mem_nhds hrT)).1).congr_of_eventuallyEq
        (eventually_of_mem hrT fun a ha => (hT a ha).2)
    obtain ⟨q, hrq⟩ := mem_iUnion.1 hrN
    by_cases hsup : r ∈ tsupport (χ n)
    swap
    · refine (hself r).congr_of_eventuallyEq ?_
      filter_upwards [(hN q).1.mem_nhds hrq,
        (isClosed_tsupport _).isOpen_compl.mem_nhds hsup] with a ha ha'
      rw [hfN n q a ha]
      simp only [blend, image_eq_zero_of_notMem_tsupport ha', zero_smul, add_zero]
      exact (c q).left_inv ha.2.1
    have hne : r ≠ q := by
      rintro rfl
      obtain ⟨G, hG, hGo, hrG⟩ := _root_.mem_nhds_iff.1 (hSQ q q.2)
      obtain ⟨a, haG, ha⟩ := mem_closure_iff.1 hsup G hGo hrG
      exact ha (h0 a (hG haG))
    have hfree : r ∉ Pm ∪ Pp ∪ E := fun h' => hrq.1.2 ⟨h', hne⟩
    have hP : r ∉ Pm ∪ Pp := fun h' => hfree (.inl h')
    have hsrc : u r ∈ (c q).source ∧ un n (Φ n r) ∈ (c q).source :=
      ⟨hrq.2.1, (hcl q r ⟨hrq, hts hsup⟩).1⟩
    have htgt : blend n q r ∈ (c q).target := hρt q (mem_ball_zero_iff.2 (hbl q r hrq))
    have hev : f n =ᶠ[𝓝 r] fun a => (c q).symm (blend n q a) :=
      eventually_of_mem ((hN q).1.mem_nhds hrq) fun a ha => hfN n q a ha
    obtain ⟨hflat, -, -⟩ := hc q
    refine ⟨fun _ => ?_, ?_, fun hbr => ?_, fun h' => absurd h' hP, fun h' => absurd h' hP⟩
    · have hread : ∀ {g : X → H.Surface}, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g r →
          g r ∈ (c q).source → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun a => c q (g a)) r :=
        fun {g} hg hgs => ContMDiffAt.comp (g := c q) r
          (hflat.smooth.contMDiffAt ((c q).open_source.mem_nhds hgs)) hg
      have h1 := hread ((hself r).smooth hfree) hsrc.1
      have h2 := hread ((hlift (hts hsup)).smooth hfree) hsrc.2
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      exact ContMDiffAt.comp (g := (c q).symm) r
        (hflat.smooth_symm.contMDiffAt ((c q).open_target.mem_nhds htgt))
        (h1.add (((χ n).contMDiff.contMDiffAt).smul (h2.sub h1)))
    · rw [hev.eq_of_nhds]
      exact ⟨fun e => absurd (e ▸ (c q).map_target htgt) hflat.puncture_notMem,
        fun h' => absurd (.inr h') hfree⟩
    · rw [hev.eq_of_nhds]
      rcases (hself r).boundary hbr with ⟨hre, hu'⟩ | ⟨hre, hu'⟩ <;>
        rcases (hlift (hts hsup)).boundary hbr with ⟨hre', hz'⟩ | ⟨hre', hz'⟩
      · have hα := hflat.alpha.resolve_left (not_disjoint_iff.2 ⟨u r, hsrc.1, hu'⟩)
        refine .inl ⟨hre, (hα _ ((c q).map_target htgt)).2 ?_⟩
        rw [(c q).right_inv htgt]
        simp [blend, (hα _ hsrc.1).1 hu', (hα _ hsrc.2).1 hz']
      · exact absurd (hre.symm.trans hre') one_ne_zero
      · exact absurd (hre.symm.trans hre') zero_ne_one
      · have hβ := hflat.beta.resolve_left (not_disjoint_iff.2 ⟨u r, hsrc.1, hu'⟩)
        refine .inr ⟨hre, (hβ _ ((c q).map_target htgt)).2 ?_⟩
        rw [(c q).right_inv htgt]
        simp [blend, (hβ _ hsrc.1).1 hu', (hβ _ hsrc.2).1 hz']
  · -- values
    refine tendsto_def.2 fun G hG => ?_
    by_cases hrQ : r ∈ Q
    swap
    · filter_upwards [tendsto_fst.eventually hall, hexhaust r hrQ,
        eventually_mem_of_near h.continuous.1 hnear hG] with a ha h1 h2
      rw [mem_preimage, (ha.2.2.2.2 a.2 h1).2]
      exact h2 (ha.2.2.2.2 a.2 h1).1
    set q : Q := ⟨r, hrQ⟩
    obtain ⟨hflat, hus, h0⟩ := hc q
    have hpre : (c q).symm ⁻¹' G ∈ 𝓝 (0 : ℂ) := by
      rw [← h0]
      refine ((c q).continuousAt_symm ((c q).map_source hus)).preimage_mem_nhds ?_
      rwa [(c q).left_inv hus]
    obtain ⟨σ, hσ, hσG⟩ := Metric.mem_nhds_iff.1 hpre
    have hG' : (c q).source ∩ c q ⁻¹' ball 0 σ ∈ 𝓝 (u r) :=
      ((c q).isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨hus, by rw [mem_preimage, h0]; exact mem_ball_self hσ⟩
    filter_upwards [tendsto_fst.eventually hall, tendsto_snd.eventually
      ((((hN q).1.eventually_mem (hN q).2)).and
        (h.continuous.1.continuousAt.eventually hG')),
      eventually_mem_of_near h.continuous.1 hnear hG'] with a ⟨h01, hts, _⟩ ⟨ha, hau⟩ ha'
    rw [mem_preimage, hfN a.1 q a.2 ha]
    refine hσG ?_
    by_cases ha0 : χ a.1 a.2 = 0
    · simpa [blend, ha0] using hau.2
    · exact (convex_ball _ _).add_smul_sub_mem hau.2 (ha' (hts (subset_tsupport _ ha0))).2
        (h01 _)
  -- the readings at east infinity
  have hqQ : q ∉ Q := fun h' => disjoint_left.1 h.punctures.2.2.2 (hQ h') hqE
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hexhaust q hqQ)
  obtain ⟨G, hGsub, hGo, hqG⟩ := _root_.mem_nhds_iff.1 hpb
  have hGT : ∀ᶠ n in atTop, G ⊆ T n := hpa.mono fun n hn a ha => hab hn (hGsub ha)
  have hGO : ∀ᶠ n in atTop, G ⊆ O n ∧ ∀ a ∈ G, f n a = un n (Φ n a) :=
    (hall.and hGT).mono fun n hn =>
      ⟨fun a ha => (hn.1.2.2.2.2 a (hn.2 ha)).1, fun a ha => (hn.1.2.2.2.2 a (hn.2 ha)).2⟩
  have hlimG : ∀ r ∈ G,
      Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)) := fun r hr =>
    tendsto_def.2 fun W hW => by
      filter_upwards [eventually_mem_of_near h.continuous.1 hnear hW, tendsto_fst.eventually hGO,
        tendsto_snd.eventually (hGo.mem_nhds hr : ∀ᶠ a in 𝓝 r, a ∈ G)] with a h1 h2 h3
      exact h1 (h2.1 h3)
  have hΦG : ∀ᶠ n in atTop, ContinuousOn (Φ n) G ∧ InjOn (Φ n) G ∧
      (∀ A ⊆ G, IsOpen A → IsOpen (Φ n '' A)) ∧
      ∀ r ∈ G, (Φ n r ∈ Pmn n ↔ r ∈ Pm) ∧ (Φ n r ∈ Ppn n ↔ r ∈ Pp) ∧ (Φ n r ∈ En n ↔ r ∈ E) ∧
        (r ∉ Pm ∪ Pp → vn n (Φ n r) = M.data.deform (b n) r) := by
    filter_upwards [hΦ, hGO] with n ⟨h1, h2, h3, h4⟩ ⟨hG, _⟩
    exact ⟨h1.mono hG, h2.mono hG, fun A hA => h3 A (hA.trans hG), fun r hr =>
      ⟨(h4 r (hG hr)).1, (h4 r (hG hr)).2.1, (h4 r (hG hr)).2.2.1, (h4 r (hG hr)).2.2.2.2⟩⟩
  obtain ⟨r₁, hr₁, d, hd, hform⟩ :=
    M.exists_east_values (vn := vn) (b := b) h hV hJ hsep hE hJn hn hGo hΦG hlimG hqE hqG hqj
      (f := fun n a => un n (Φ n a)) (Eventually.of_forall fun _ _ _ => rfl)
  set cj := M.cover.chart j
  have hcv : EqOn cj.toFun v cj.source :=
    M.cover.coord_eq j ⟨q, hqj, h.punctures.2.1 (.inr hqE)⟩
  have hqs : q ∈ cj.source := (M.cover.source_eq j).symm.subset
    ⟨hqj, fun hP => disjoint_left.1 h.punctures.2.2.2 hP hqE⟩
  have hpre : cj.invFun ⁻¹' G ∈ 𝓝[cj.target] (v q) := by
    refine (cj.continuousOn_invFun (v q) (hcv hqs ▸ cj.map_source' hqs)).preimage_mem_nhdsWithin ?_
    rw [← hcv hqs, cj.left_inv' hqs]
    exact hGo.mem_nhds hqG
  obtain ⟨σ, hσ, hσG⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  refine ⟨min r₁ σ, lt_min hr₁ hσ, d, hd.mono (closedBall_subset_closedBall (min_le_left _ _)), ?_⟩
  filter_upwards [hform, hGO] with n ⟨h1, h2, h3⟩ hG
  refine ⟨h1.mono (ball_subset_ball (min_le_left _ _)),
    fun z hz => h2 z (ball_subset_ball (min_le_left _ _) hz), fun p hp hlt => ?_⟩
  have hpG : p ∈ G := by
    have hdist : v p ∈ ball (v q) σ := by
      rw [mem_ball, dist_eq_norm]
      simpa [levelCoord] using hlt.trans_le (min_le_right _ _)
    have hmem := hσG ⟨hdist, hcv hp ▸ cj.map_source' hp⟩
    rwa [mem_preimage, ← hcv hp, cj.left_inv' hp] at hmem
  rw [hG.2 p hpG]
  exact h3 p hp (hlt.trans_le (min_le_left _ _))

set_option maxHeartbeats 400000 in
/-- **The sections of late curves near one level.**  On the smaller parts they stand for the late
curves, everywhere their maps are uniformly near the curve, and their readings are small and tend
uniformly to those of the section of the curve. -/
theorem exists_cut_sections {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp : p ≠ ⊤)
    (ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p)
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q)) :
    ∃ η : ℕ → (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      (∀ᶠ n in atTop, (∀ r ∈ T n, M.curve (η n).1 r = un n (Φ n r)) ∧
        ∀ i, ∀ q ∈ (M.cover.chart i).source,
          ‖M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q‖ < δ ∧
          (q ∉ E → M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q =
              M.cover.fibreReading M.system M.centre i q (M.curve (η n).1 q) ∧
            M.point i q (M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q) =
              M.curve (η n).1 q)) ∧
      (∀ W : Set (H.Surface × H.Surface), IsOpen W → (∀ z, (z, z) ∈ W) →
        ∀ᶠ n in atTop, ∀ r, (u r, M.curve (η n).1 r) ∈ W) ∧
      ∀ m > (0 : ℝ), ∀ᶠ n in atTop, ∀ i,
        (∀ q ∈ (M.cover.chart i).source,
          ‖M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q -
            M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ m) ∧
        ∀ z ∈ HeegaardFloer.strip,
          ‖CR.rep (combine (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) p
            ((η n).1 - ξ.1) i) z‖ ≤ m := by
  obtain ⟨f, hf, hlim, hdf, hfT⟩ :=
    M.exists_cut_maps h hV hJ hsep hE hJn hn hb hQ hparts hΦ hexhaust hnear
  obtain ⟨η, hη, hsup⟩ :=
    M.exists_nearby_sections_of_maps (f := f) h hJ hf hlim hdf hδ hη₀ hclose hp2 hp ξ hξ
  refine ⟨η, ?_, fun W hW hd => ?_, hsup⟩
  · filter_upwards [hη, hfT] with n ⟨hcu, hval⟩ hT
    refine ⟨fun r hr => (congrFun hcu r).trans (hT r hr), fun i q hq =>
      ⟨(hval i q hq).1, fun hqE => ⟨?_, ((hval i q hq).2 hqE).2.trans (congrFun hcu q).symm⟩⟩⟩
    exact ((hval i q hq).2 hqE).1.trans
      (congrArg (M.cover.fibreReading M.system M.centre i q) (congrFun hcu q)).symm
  have hev := eventually_forall_of_local (Q := fun n r => (u r, f n r) ∈ W) isCompact_univ
    fun r _ => (((h.continuous.1.tendsto r).comp tendsto_snd).prodMk_nhds (hlim r)).eventually
      (hW.mem_nhds (hd (u r)))
  filter_upwards [hη, hev] with n hn' hn'' r
  exact (congrFun hn'.1 r).symm ▸ hn'' r (mem_univ r)

end CurveModel

end BorderedFloer.Strips
