/-
Lifts of the deformed projections on pieces of the source.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Glue

/-!
# Lifts on pieces of the source

A lift of the deformed projections to nearby curves on a closed piece of the source has values that
converge to those of the limit curve.  Lifts on two pieces that the limit curve tells apart by its
two projections have, late, different values, so lifts on such pieces make a lift on their union.
Off the centres of the deformation discs the limit projection is simple.

## Main definitions

* `BorderedFloer.Strips.IsLift`.

## Main results

* `BorderedFloer.Strips.IsLift.eventually_ne`: different values.
* `BorderedFloer.Strips.exists_isLift_iUnion`: the union.
* `BorderedFloer.Strips.DeformationData.isSimplePoint_of_ne_centre`: simple points.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Strips

section

variable {S X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace S] {v : X → ℂ} {ι κ : Type*} [Fintype κ] {Xn : ℕ → Type*}
  [∀ n, TopologicalSpace (Xn n)]

/-- Late maps on a piece are injective lifts of the deformed completed projection with values
converging to those of `u`. -/
structure IsLift (Pm Pp : Set X) (u : X → S) (D : DeformationData v ι κ) (b : ℕ → D.Parameter)
    (Pmn Ppn : ∀ n, Set (Xn n)) (un : ∀ n, Xn n → S) (vn : ∀ n, Xn n → ℂ) (K : Set X)
    (F : ∀ n, X → Xn n) : Prop where
  /-- Late they are continuous injective lifts. -/
  lifts : ∀ᶠ n in atTop, ContinuousOn (F n) K ∧ InjOn (F n) K ∧ ∀ r ∈ K,
    completion (vn n) (Pmn n) (Ppn n) (F n r) = completion (D.deform (b n)) Pm Pp r
  /-- Their values converge. -/
  tendsto : ∀ r ∈ K,
    Tendsto (fun a : ℕ × X => un a.1 (F a.1 a.2)) (atTop ×ˢ 𝓝[K] r) (𝓝 (u r))

end

namespace DeformationData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type*} (D : DeformationData v ι κ)

/-- Inside, off the centres of the discs, the completed projection is simple. -/
theorem isSimplePoint_of_ne_centre {P Q : Set X} (hv : IsStripMap v P Q) {q : X}
    (hq : q ∉ (𝓡∂ 2).boundary X) (hc : ∀ i, q ∈ (D.disc i).source → D.disc i q ≠ 0) :
    IsSimplePoint (completion v P Q) q := by
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ q
  have hqe : q ∈ e.source := mem_chart_source _ q
  set z := coord e q
  have hz : 0 < z.im := (coord_im_nonneg e q).lt_of_ne' fun h =>
    hq ((coord_im_eq_zero_iff he hqe).1 h)
  have hd : deriv (fun w => v (param e w)) z ≠ 0 := fun h0 => by
    obtain ⟨i, hi, hi0⟩ := D.critical e he z hz (coord_mem_half e hqe).2 h0
    rw [param_coord e hqe] at hi hi0
    exact hc i hi hi0
  have hf : AnalyticAt ℂ (fun w => v (param e w)) z := (hv.holomorphic e he).analyticAt
    (((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_preimage_target e)).mem_nhds ⟨hz, (coord_mem_half e hqe).2⟩)
  set T := (hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph
    (fun w => v (param e w))
  have hT : (T : ℂ → ℂ) = fun w => v (param e w) :=
    (hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph_coe
  have hzT : z ∈ T.source :=
    (hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
  refine ⟨e.source ∩ coord e ⁻¹' T.source ∩ (P ∪ Q)ᶜ, inter_mem
    (((continuousOn_coord e).isOpen_inter_preimage e.open_source T.open_source).mem_nhds
      ⟨hqe, hzT⟩)
    (hv.finite.isClosed.isOpen_compl.mem_nhds fun h => hq (hv.subset_boundary h)),
    fun a ha a' ha' h => ?_⟩
  rw [IsStripMap.completion_of_notMem ha.2, IsStripMap.completion_of_notMem ha'.2] at h
  have h1 := toDisc_inj (hv.strip a ha.2) (hv.strip a' ha'.2) h
  have h2 : coord e a = coord e a' := T.injOn ha.1.2 ha'.1.2 (by
    simp only [hT]
    rwa [param_coord e ha.1.1, param_coord e ha'.1.1])
  rw [← param_coord e ha.1.1, h2, param_coord e ha'.1.1]

end DeformationData

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {b : ℕ → D.Parameter}

/-- **Different values.** Lifts on pieces that the two projections of the curve tell apart have
late different values. -/
theorem IsLift.eventually_ne
    (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (hb : Tendsto b atTop (𝓝 0))
    {K K' : Set X} (hK : IsCompact K) (hK' : IsCompact K')
    {F F' : ∀ n, X → Xn n} (hF : IsLift Pm Pp u D b Pmn Ppn un vn K F)
    (hF' : IsLift Pm Pp u D b Pmn Ppn un vn K' F')
    (hsep : ∀ p ∈ K, ∀ p' ∈ K', completion v Pm Pp p = completion v Pm Pp p' → u p ≠ u p') :
    ∀ᶠ n in atTop, ∀ p ∈ K, ∀ p' ∈ K', F n p ≠ F' n p' := by
  have hloc : ∀ a ∈ K ×ˢ K', ∀ᶠ c : ℕ × X × X in atTop ×ˢ (𝓝[K] a.1 ×ˢ 𝓝[K'] a.2),
      F c.1 c.2.1 ≠ F' c.1 c.2.2 := by
    rintro ⟨p, p'⟩ ⟨hp, hp'⟩
    have h1 : Tendsto (fun c : ℕ × X × X => (c.1, c.2.1)) (atTop ×ˢ (𝓝[K] p ×ˢ 𝓝[K'] p'))
        (atTop ×ˢ 𝓝[K] p) := tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
    have h2 : Tendsto (fun c : ℕ × X × X => (c.1, c.2.2)) (atTop ×ˢ (𝓝[K] p ×ˢ 𝓝[K'] p'))
        (atTop ×ˢ 𝓝[K'] p') := tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)
    have hmem := (tendsto_snd (f := (atTop : Filter ℕ))).eventually
      ((eventually_mem_nhdsWithin (s := K) (a := p)).prod_mk
        (eventually_mem_nhdsWithin (s := K') (a := p')))
    by_cases hf : completion v Pm Pp p = completion v Pm Pp p'
    · have hu : u p ≠ u p' := hsep p hp p' hp' hf
      filter_upwards [(((hF.tendsto p hp).comp h1).prodMk_nhds
        ((hF'.tendsto p' hp').comp h2)).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
            (show (u p, u p') ∈ {a : H.Surface × H.Surface | a.1 ≠ a.2} from hu))] with c hc h
      exact hc (congrArg (un c.1) h)
    · have hlim := fun q : X => (hA.tendsto_completion D hb q).1
      filter_upwards [(((hlim p).comp (h1.mono_right
        (prod_mono_right _ nhdsWithin_le_nhds))).prodMk_nhds ((hlim p').comp (h2.mono_right
        (prod_mono_right _ nhdsWithin_le_nhds)))).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
            (show (_, _) ∈ {a : ℂ × ℂ | a.1 ≠ a.2} from hf)),
        hmem, tendsto_fst.eventually (hF.lifts.and hF'.lifts)] with c hc hcm ⟨hc1, hc2⟩ h
      exact hc ((hc1.2.2 _ hcm.1).symm.trans ((congrArg _ h).trans (hc2.2.2 _ hcm.2)))
  refine ((hK.prod hK').induction_on (p := fun A => ∀ᶠ n in atTop, ∀ a ∈ A,
    a ∈ K ×ˢ K' → F n a.1 ≠ F' n a.2) (.of_forall fun n a ha => ha.elim)
    (fun A B hAB hB => hB.mono fun n hn a ha => hn a (hAB ha))
    (fun A B h h' => (h.and h').mono fun n hn a ha => ha.elim (hn.1 a) (hn.2 a))
    fun a ha => ?_).mono fun n hn p hp p' hp' => hn (p, p') ⟨hp, hp'⟩ ⟨hp, hp'⟩
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hloc a ha)
  refine ⟨{c | pb c}, ?_, hpa.mono fun n hn c hc _ => hab hn hc⟩
  rwa [nhdsWithin_prod_eq]

omit [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] [Fintype ι] in
/-- **The union.** Lifts on disjoint closed pieces with late different values make a lift on the
union. -/
theorem exists_isLift_iUnion {α : Type*} [Finite α] (hne : ∀ n, X → Nonempty (Xn n))
    {K : α → Set X} (hK : ∀ a, IsClosed (K a)) (hd : Pairwise fun a a' => Disjoint (K a) (K a'))
    {F : α → ∀ n, X → Xn n} (hF : ∀ a, IsLift Pm Pp u D b Pmn Ppn un vn (K a) (F a))
    (hdiff : Pairwise fun a a' => ∀ᶠ n in atTop, ∀ p ∈ K a, ∀ p' ∈ K a', F a n p ≠ F a' n p') :
    ∃ Ψ : ∀ n, X → Xn n, IsLift Pm Pp u D b Pmn Ppn un vn (⋃ a, K a) Ψ ∧
      ∀ a n, EqOn (Ψ n) (F a n) (K a) := by
  classical
  set Ψ : ∀ n, X → Xn n := fun n p =>
    if h : ∃ a, p ∈ K a then F h.choose n p else (hne n p).some
  have heq : ∀ a n, EqOn (Ψ n) (F a n) (K a) := fun a n p hp => by
    have hex : ∃ a, p ∈ K a := ⟨a, hp⟩
    have hca : hex.choose = a := by
      by_contra h
      exact disjoint_left.1 (hd h) hex.choose_spec hp
    simp only [Ψ, dif_pos hex, hca]
  refine ⟨Ψ, ⟨?_, fun r hr => ?_⟩, heq⟩
  · have hdiff' : ∀ᶠ n in atTop, ∀ a a', a ≠ a' → ∀ p ∈ K a, ∀ p' ∈ K a', F a n p ≠ F a' n p' :=
      eventually_all.2 fun a => eventually_all.2 fun a' => by
        by_cases h : a = a'
        · exact .of_forall fun n h' => absurd h h'
        · exact (hdiff h).mono fun n hn _ => hn
    filter_upwards [eventually_all.2 fun a => (hF a).lifts, hdiff'] with n hn hdn
    refine ⟨(locallyFinite_of_finite K).continuousOn_iUnion hK fun a =>
      (hn a).1.congr (heq a n), fun p hp p' hp' h => ?_, fun p hp => ?_⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hp
      obtain ⟨a', ha'⟩ := mem_iUnion.1 hp'
      rw [heq a n ha, heq a' n ha'] at h
      by_cases haa : a = a'
      · subst haa
        exact (hn a).2.1 ha ha' h
      · exact absurd h (hdn a a' haa p ha p' ha')
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hp
      rw [heq a n ha]
      exact (hn a).2.2 p ha
  obtain ⟨a, ha⟩ := mem_iUnion.1 hr
  have hothers : (⋃ a' ∈ {a' | a' ≠ a}, K a')ᶜ ∈ 𝓝 r := by
    refine ((toFinite {a' | a' ≠ a}).isClosed_biUnion fun a' _ => hK a').isOpen_compl.mem_nhds ?_
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun a' h h' => disjoint_left.1 (hd h) h' ha
  have hmem : K a ∈ 𝓝[⋃ a, K a] r := by
    filter_upwards [nhdsWithin_le_nhds hothers, self_mem_nhdsWithin] with p hp hp'
    obtain ⟨a', ha'⟩ := mem_iUnion.1 hp'
    by_contra h
    exact hp (mem_biUnion (show a' ∈ {a' | a' ≠ a} from fun e => h (e ▸ ha')) ha')
  have hle : 𝓝[⋃ a, K a] r ≤ 𝓝[K a] r :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.2 hmem)
  refine ((hF a).tendsto r ha).mono_left (prod_mono_right _ hle) |>.congr' ?_
  filter_upwards [tendsto_snd.eventually hmem] with c hc
  rw [heq a c.1 hc]

end BorderedFloer.Strips
