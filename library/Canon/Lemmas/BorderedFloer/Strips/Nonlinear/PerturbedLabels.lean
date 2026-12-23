/-
The curves of the diagram met by late terms of a perturbation along the boundary.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedInjective
import Canon.Lemmas.BorderedFloer.DomainFiniteness

/-!
# Late terms of a perturbation are strongly boundary monotone

Over the two lines a deformed projection is the projection followed by a change of height, so it
has the same fibres there.  Away from the punctures at east infinity a late map to the surface
meets along the boundary the same curves of the diagram as the limit.  So late terms are strongly
boundary monotone, if they are so near two points of one height of which one is a puncture at east
infinity.

## Main results

* `BorderedFloer.Strips.DeformationData.eventually_exists_height`: the fibres over the lines.
* `BorderedFloer.Strips.IsPerturbationFamily.eventually_monotone`: monotonicity.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface StripCover

/-- Among the points near one that lies on at most one of finitely many closed sets, two that lie
on some of them lie on the same. -/
theorem eventually_mem_iff_of_isClosed {S : Type*} [TopologicalSpace S] {α : Type*} [Finite α]
    {K : α → Set S} (hK : ∀ a, IsClosed (K a)) {x : S}
    (hx : ∀ a a', x ∈ K a → x ∈ K a' → a = a') :
    ∀ᶠ p : S × S in 𝓝 (x, x), (∃ a, p.1 ∈ K a) → (∃ a, p.2 ∈ K a) →
      ∀ a, (p.1 ∈ K a ↔ p.2 ∈ K a) := by
  have h : ∀ᶠ s in 𝓝 x, ∀ a, s ∈ K a → x ∈ K a := eventually_all.2 fun a => by
    by_cases ha : x ∈ K a
    · exact .of_forall fun _ _ => ha
    · filter_upwards [(hK a).isOpen_compl.mem_nhds ha] with s hs h using absurd h hs
  filter_upwards [h.prod_inl_nhds x, h.prod_inr_nhds x] with p h1 h2 ⟨b, hb⟩ ⟨c, hc⟩ a
  obtain rfl : b = c := hx b c (h1 b hb) (h2 c hc)
  exact ⟨fun ha => hx a b (h1 a ha) (h1 b hb) ▸ hc, fun ha => hx a b (h2 a ha) (h2 b hc) ▸ hb⟩

/-- **The fibres over the lines**: for small parameters the deformed projection has over a point of
a line the fibre of the projection over another one. -/
theorem DeformationData.eventually_exists_height {X : Type*} [TopologicalSpace X]
    [cs : ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] {v : X → ℂ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] (D : DeformationData v ι κ) {P Q : Set X}
    (hv : IsStripMap v P Q) :
    ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ c : ℝ, c = 0 ∨ c = 1 → ∀ t : ℝ, ∃ t' : ℝ, ∀ p ∉ P ∪ Q,
      (D.deform b p = c + t * Complex.I ↔ v p = c + t' * Complex.I) := by
  filter_upwards [D.eventually_exists_adapted hv, (continuous_snd.tendsto' (0 : D.Parameter) 0
    rfl).eventually (eventually_isHomeomorph_heightShift D.bump)] with b hb hhom c hc t
  have hint : ∀ p ∉ (𝓡∂ 2).boundary X, (D.deform b p).re ∈ Ioo (0 : ℝ) 1 := by
    intro p hpb
    obtain ⟨C, hC, hCv⟩ := hb
    exact @IsStripMap.re_mem_Ioo X _ C _ _ _ hCv
      (@IsAdapted.surface X _ C cs _ hC) p
      ((@IsAdapted.mem_boundary_iff X _ C cs _ _ hC p).not.2 hpb)
  obtain ⟨w', hw'⟩ := hhom.surjective ((c : ℂ) + t * Complex.I)
  have hre : w'.re = c := by simpa using congrArg Complex.re hw'
  have hline : (c : ℂ) + w'.im * Complex.I = w' := by rw [← hre, Complex.re_add_im]
  refine ⟨w'.im, fun p hp => ?_⟩
  by_cases hpb : p ∈ (𝓡∂ 2).boundary X
  · rw [D.deform_of_mem_boundary b hpb, hline, ← hw', hhom.injective.eq_iff]
  · have h1 := hint p hpb
    have h2 := hv.re_mem_Ioo hpb
    constructor <;> intro h <;> [rw [h] at h1; rw [h] at h2]
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero, mem_Ioo] at h1
      rcases hc with rfl | rfl <;> linarith [h1.1, h1.2]
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero, mem_Ioo] at h2
      rcases hc with rfl | rfl <;> linarith [h2.1, h2.2]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

namespace IsPerturbationFamily

variable [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {E' : ℕ → Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hU : IsPerturbationFamily H D V P₀ u Pm Pp E' P b U)
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
include hU hR

omit [Fintype κ] [BorderedRiemannSurface X] in
/-- Near a point the two maps to the surface take nearby values. -/
theorem tendsto_pair (p : X) :
    Tendsto (fun a : ℕ × X => (U a.1 a.2, u a.2)) (atTop ×ˢ 𝓝 p) (𝓝 (u p, u p)) :=
  (hU.tendsto p).prodMk_nhds ((hR.continuous.tendsto p).comp tendsto_snd)

omit [Fintype κ] [BorderedRiemannSurface X] in
/-- Near a point that does not go to the puncture a late map and the limit meet the same α-curves
over the line at one. -/
theorem eventually_label {p : X} (hp : u p ≠ H.puncture) :
    ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 p, a.2 ∈ (𝓡∂ 2).boundary X → a.2 ∉ Pm ∪ Pp → (v a.2).re = 1 →
      a.2 ∉ E ∧ a.2 ∉ E' a.1 ∧ (∀ i, U a.1 a.2 ∈ range (H.alpha i) ↔ u a.2 ∈ range (H.alpha i)) ∧
        ∀ i, U a.1 a.2 ∈ range (H.arc i) ↔ u a.2 ∈ range (H.arc i) := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  filter_upwards [(hU.tendsto_pair hR p).eventually
      (eventually_mem_iff_of_isClosed (K := fun s => range (DomainFiniteness.alphaCurve H s))
        (fun s => (isCompact_range (DomainFiniteness.alphaCurve_spec H s).1.continuous).isClosed)
        fun _ _ => DomainFiniteness.eq_of_mem_range_alphaCurve H hp),
    (hU.tendsto_pair hR p).eventually ((eventually_ne_nhds hp).prod_inl_nhds (u p)),
    (hU.tendsto_pair hR p).eventually ((eventually_ne_nhds hp).prod_inr_nhds (u p))]
    with a hlab hUne hune hb hP hre
  have hE : a.2 ∉ E := fun h => hune ((hR.eq_puncture_iff _).2 h)
  have hE' : a.2 ∉ E' a.1 := fun h => hUne ((hU.eq_puncture_iff _ _).2 h)
  have h1 : U a.1 a.2 ∈ H.alphaSet := by
    rcases hU.boundary a.1 a.2 ⟨hb, fun h => h.elim hP hE'⟩ with h | h
    · exact h.2
    · exact absurd (h.1.symm.trans hre) (by norm_num)
  have h2 : u a.2 ∈ H.alphaSet := by
    rcases hR.boundary a.2 ⟨hb, fun h => h.elim hP hE⟩ with h | h
    · exact h.2
    · exact absurd (h.1.symm.trans hre) (by norm_num)
  have := hlab (DomainFiniteness.exists_alphaCurve H h1 hUne)
    (DomainFiniteness.exists_alphaCurve H h2 hune)
  exact ⟨hE, hE', fun i => this (.inl i), fun i => this (.inr i)⟩

omit [Fintype κ] in
/-- Over their lines a late map and the limit meet the same circles. -/
theorem eventually_circle_labels :
    ∀ᶠ n in atTop, ∀ r ∈ (𝓡∂ 2).boundary X, r ∉ Pm ∪ Pp →
      ((v r).re = 0 → ∀ j, (U n r ∈ range (H.beta j) ↔ u r ∈ range (H.beta j))) ∧
      ((v r).re = 1 → ∀ i, (U n r ∈ range (H.alpha i) ↔ u r ∈ range (H.alpha i))) := by
  have := hR.source.1
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hβ : ∀ j, IsClosed (range (H.beta j)) := fun j =>
    (isCompact_range (H.circle_spec.1 j).1.contMDiff.continuous).isClosed
  refine eventually_forall_of_compactSpace fun p => ?_
  have hev : ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 p, a.2 ∈ (𝓡∂ 2).boundary X → a.2 ∉ Pm ∪ Pp →
      (v a.2).re = 1 → ∀ i, (U a.1 a.2 ∈ range (H.alpha i) ↔ u a.2 ∈ range (H.alpha i)) := by
    by_cases hp : u p = H.puncture
    · have hsrc := (hU.tendsto_pair hR p).eventually (prod_mem_nhds
        (H.endChart.open_source.mem_nhds (hp ▸ H.endChart_spec.1))
        (H.endChart.open_source.mem_nhds (hp ▸ H.endChart_spec.1)))
      filter_upwards [hsrc] with a ha _ _ _ i
      exact iff_of_false (fun h => disjoint_left.1 (H.circle_spec.2.1 i).2 h ha.1)
        fun h => disjoint_left.1 (H.circle_spec.2.1 i).2 h ha.2
    · filter_upwards [hU.eventually_label hR hp] with a ha hb hP hre
      exact (ha hb hP hre).2.2.1
  have hne : ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 p,
      a.2 ∉ Pm ∪ Pp → (v a.2).re = 0 → a.2 ∉ E ∧ a.2 ∉ E' a.1 := by
    by_cases hp : u p = H.puncture
    · have hpE := (hR.eq_puncture_iff p).1 hp
      obtain ⟨t, lab, -, -, hch⟩ := hR.chords
      have hP : p ∉ Pm ∪ Pp := fun h => disjoint_left.1 hR.punctures.2.2.2 h hpE
      filter_upwards [tendsto_snd.eventually ((Complex.continuous_re.continuousAt.comp
        (hR.isStripMap.continuousOn.continuousAt
          (hR.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hP))).eventually_ne
            (show (v p).re ≠ 0 by simp [(hch ⟨p, hpE⟩).1]))] with a ha _ h
      exact absurd h ha
    · filter_upwards [(hU.tendsto_pair hR p).eventually
        ((eventually_ne_nhds hp).prod_inl_nhds (u p)),
        (hU.tendsto_pair hR p).eventually ((eventually_ne_nhds hp).prod_inr_nhds (u p))]
        with a h1 h2 _ _
      exact ⟨fun h => h2 ((hR.eq_puncture_iff _).2 h), fun h => h1 ((hU.eq_puncture_iff _ _).2 h)⟩
  filter_upwards [hev, hne, (hU.tendsto_pair hR p).eventually
    (eventually_mem_iff_of_isClosed hβ fun j j' h h' => by
      by_contra hne
      exact disjoint_left.1 (H.circle_spec.2.2.1 hne) h h')] with a hα hne hlab hb hP
  refine ⟨fun hre => hlab ?_ ?_, fun hre => hα hb hP hre⟩
  · rcases hU.boundary a.1 a.2 ⟨hb, fun h => h.elim hP (hne hP hre).2⟩ with h | h
    · exact absurd (h.1.symm.trans hre) (by norm_num)
    · exact mem_iUnion.1 h.2
  · rcases hR.boundary a.2 ⟨hb, fun h => h.elim hP (hne hP hre).1⟩ with h | h
    · exact absurd (h.1.symm.trans hre) (by norm_num)
    · exact mem_iUnion.1 h.2

omit [Fintype κ] in
/-- Near two ends of one side, of different values, no arc is met twice; near an end and a point
that is not one on that side the heights differ. -/
theorem eventually_ends_apart {p p' : X} (hne : p ≠ p') (hP : p ∈ Pm ∪ Pp) (i : Fin (2 * k)) :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (p, p'), a.2.1 ∉ Pm ∪ Pp → a.2.2 ∉ Pm ∪ Pp →
      v a.2.1 = v a.2.2 → U a.1 a.2.1 ∈ range (H.arc i) → U a.1 a.2.2 ∉ range (H.arc i) := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hfst : Tendsto (fun a : ℕ × X × X => (a.1, a.2.1)) (atTop ×ˢ 𝓝 (p, p'))
      (atTop ×ˢ 𝓝 p) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto' (p, p') p rfl).comp tendsto_snd)
  have hsnd : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2)) (atTop ×ˢ 𝓝 (p, p'))
      (atTop ×ˢ 𝓝 p') :=
    tendsto_fst.prodMk ((continuous_snd.tendsto' (p, p') p' rfl).comp tendsto_snd)
  have hclosed : IsClosed (range (H.arc i)) :=
    (isCompact_range (H.arc_spec.1 i).1.continuous).isClosed
  have hval : ∀ q, ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q,
      U a.1 a.2 ∈ range (H.arc i) → u q ∈ range (H.arc i) := fun q => by
    by_cases h : u q ∈ range (H.arc i)
    · exact .of_forall fun _ _ => h
    · filter_upwards [(hU.tendsto q).eventually (hclosed.isOpen_compl.mem_nhds h)] with a ha h'
      exact absurd h' ha
  have hlow : ∀ {q}, q ∈ Pm → ∀ R, ∀ᶠ r in 𝓝 q, r ∉ Pm ∪ Pp → (v r).im < R :=
    fun {q} hq R => (eventually_nhdsWithin_iff.1
      ((hR.isStripMap.tendsto_bot q hq).eventually_lt_atBot R)).mono
      fun r hr h => hr fun e => h (.inl (e ▸ hq))
  have hhigh : ∀ {q}, q ∈ Pp → ∀ R, ∀ᶠ r in 𝓝 q, r ∉ Pm ∪ Pp → R < (v r).im :=
    fun {q} hq R => (eventually_nhdsWithin_iff.1
      ((hR.isStripMap.tendsto_top q hq).eventually_gt_atTop R)).mono
      fun r hr h => hr fun e => h (.inr (e ▸ hq))
  have hbd : ∀ {q}, q ∉ Pm ∪ Pp → ∀ᶠ r in 𝓝 q, |(v r).im - (v q).im| < 1 := fun {q} hq =>
    ((Complex.continuous_im.continuousAt.comp (hR.isStripMap.continuousOn.continuousAt
      (hR.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hq))).sub continuousAt_const).abs
        |>.eventually_lt continuousAt_const (by simp)
  have happ : ∀ {Q : X × X → Prop}, (∀ᶠ r in 𝓝 p ×ˢ 𝓝 p', Q r) →
      ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (p, p'), Q a.2 := fun h => by
    rw [← nhds_prod_eq] at h
    exact tendsto_snd.eventually h
  obtain ⟨hinjm, hinjp⟩ : InjOn u Pm ∧ InjOn u Pp := ⟨hR.asymptotic.1.1, hR.asymptotic.2.1⟩
  by_cases hsame : (p ∈ Pm ∧ p' ∈ Pm) ∨ (p ∈ Pp ∧ p' ∈ Pp)
  · filter_upwards [hfst.eventually (hval p), hsnd.eventually (hval p')] with a h1 h2 _ _ _ h h'
    rcases hsame with ⟨hp, hp'⟩ | ⟨hp, hp'⟩
    · exact hne (hinjm hp hp' (x.2.2.2.2 i ⟨hR.asymptotic.1.2 ▸ mem_image_of_mem u hp, h1 h⟩
        ⟨hR.asymptotic.1.2 ▸ mem_image_of_mem u hp', h2 h'⟩))
    · exact hne (hinjp hp hp' (y.2.2.2.2 i ⟨hR.asymptotic.2.2 ▸ mem_image_of_mem u hp, h1 h⟩
        ⟨hR.asymptotic.2.2 ▸ mem_image_of_mem u hp', h2 h'⟩))
  rcases hP with hp | hp
  · rcases em (p' ∈ Pp) with hp' | hp'
    · filter_upwards [happ ((hlow hp 0).prod_mk (hhigh hp' 0))] with a ha h1 h2 hv
      linarith [ha.1 h1, ha.2 h2, congrArg Complex.im hv]
    · have hp'' : p' ∉ Pm ∪ Pp := fun h => h.elim (fun h => hsame (.inl ⟨hp, h⟩)) hp'
      filter_upwards [happ ((hlow hp ((v p').im - 1)).prod_mk (hbd hp''))] with a ha h1 _ hv
      linarith [ha.1 h1, (abs_lt.1 ha.2).1, congrArg Complex.im hv]
  · rcases em (p' ∈ Pm) with hp' | hp'
    · filter_upwards [happ ((hhigh hp 0).prod_mk (hlow hp' 0))] with a ha h1 h2 hv
      linarith [ha.1 h1, ha.2 h2, congrArg Complex.im hv]
    · have hp'' : p' ∉ Pm ∪ Pp := fun h => h.elim hp' (fun h => hsame (.inr ⟨hp, h⟩))
      filter_upwards [happ ((hhigh hp ((v p').im + 1)).prod_mk (hbd hp''))] with a ha h1 _ hv
      linarith [ha.1 h1, (abs_lt.1 ha.2).2, congrArg Complex.im hv]

variable [Fintype ι]

/-- **Late terms are strongly boundary monotone**, if near a puncture at east infinity and another
point of its height no arc is met twice at one height. -/
theorem eventually_monotone
    (hd : ∀ᶠ n in atTop, ∀ q ∈ D.inner, SolvesAt H D (P n) (b n) (U n) q)
    (hmono : ∀ i, ∀ q ∈ E, ∀ q', q' ∉ Pm ∪ Pp → q ≠ q' → v q = v q' →
      ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E' a.1 → a.2.2 ∉ E' a.1 →
        (v a.2.1).re = 1 → D.deform (b a.1) a.2.1 = D.deform (b a.1) a.2.2 →
          U a.1 a.2.1 ∈ range (H.arc i) → U a.1 a.2.2 ∉ range (H.arc i)) :
    ∀ᶠ n in atTop, ∀ t : ℝ,
      (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ D.deform (b n) q = t * Complex.I ∧
        U n q ∈ range (H.beta j)) ∧
      (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ D.deform (b n) q = 1 + t * Complex.I ∧
        U n q ∈ range (H.alpha i)) ∧
      ∀ i, {q | q ∉ Pm ∪ Pp ∪ E' n ∧ D.deform (b n) q = 1 + t * Complex.I ∧
        U n q ∈ range (H.arc i)}.Subsingleton := by
  have := hR.source.1
  have hv := hR.isStripMap
  have hbdy : ∀ {r : X}, (v r).re = 0 ∨ (v r).re = 1 → r ∈ (𝓡∂ 2).boundary X := fun {r} h => by
    by_contra hr
    obtain ⟨h1, h2⟩ := hv.re_mem_Ioo hr
    rcases h with h | h <;> linarith
  -- no two points of one height on an arc
  have harc : ∀ᶠ n in atTop, ∀ i, ∀ a : X × X, a.1 ∉ Pm ∪ Pp ∪ E' n → a.2 ∉ Pm ∪ Pp ∪ E' n →
      (v a.1).re = 1 → v a.1 = v a.2 → D.deform (b n) a.1 = D.deform (b n) a.2 →
        U n a.1 ∈ range (H.arc i) → U n a.2 ∈ range (H.arc i) → a.1 = a.2 := by
    refine eventually_all.2 fun i => eventually_forall_of_compactSpace fun ⟨p, p'⟩ => ?_
    have hswap : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2, a.2.1)) (atTop ×ˢ 𝓝 (p, p'))
        (atTop ×ˢ 𝓝 (p', p)) :=
      tendsto_fst.prodMk ((continuous_swap.tendsto' (p, p') (p', p) rfl).comp tendsto_snd)
    rcases eq_or_ne p p' with rfl | hne
    · obtain ⟨N, hN, hev⟩ := hU.exists_nhds_injOn hR hd p
      filter_upwards [tendsto_fst.eventually hev, tendsto_snd.eventually
        (prod_mem_nhds hN hN)] with a ha hmem h1 h2 hre _ hd _ _
      rcases ha with ha | ⟨-, l, hsub, -⟩
      · exact ha ⟨hmem.1, fun h => h1 (.inl h)⟩ ⟨hmem.2, fun h => h2 (.inl h)⟩ hd
      · exact absurd (hbdy (.inr hre)) (D.inside l _ (hsub hmem.1).1)
    by_cases hP : p ∈ Pm ∪ Pp
    · filter_upwards [hU.eventually_ends_apart hR hne hP i] with a ha h1 h2 _ hv _ hi hi'
      exact absurd hi' (ha (fun h => h1 (.inl h)) (fun h => h2 (.inl h)) hv hi)
    by_cases hP' : p' ∈ Pm ∪ Pp
    · filter_upwards [hswap.eventually (hU.eventually_ends_apart hR hne.symm hP' i)]
        with a ha h1 h2 _ hv _ hi hi'
      exact absurd hi (ha (fun h => h2 (.inl h)) (fun h => h1 (.inl h)) hv.symm hi')
    have hcont : ∀ {q}, q ∉ Pm ∪ Pp → ContinuousAt v q := fun {q} hq =>
      hv.continuousOn.continuousAt (hv.finite.isClosed.isOpen_compl.mem_nhds hq)
    by_cases hvv : v p = v p'
    swap
    · filter_upwards [tendsto_snd.eventually
        (((hcont hP).comp' continuousAt_fst).ne_iff_eventually_ne
          ((hcont hP').comp' continuousAt_snd) |>.1 (show v (p, p').1 ≠ v (p, p').2 from hvv))]
        with a ha _ _ _ h
      exact absurd h ha
    by_cases hE : p ∈ E
    · filter_upwards [hmono i p hE p' hP' hne hvv] with a ha h1 h2 hre _ hd hi hi'
      exact absurd hi' (ha (fun h => h1 (.inr h)) (fun h => h2 (.inr h)) hre hd hi)
    by_cases hE' : p' ∈ E
    · filter_upwards [hswap.eventually (hmono i p' hE' p hP hne.symm hvv.symm)]
        with a ha h1 h2 hre hv' hd hi hi'
      exact absurd hi (ha (fun h => h2 (.inr h)) (fun h => h1 (.inr h)) (hv' ▸ hre) hd.symm hi')
    have hfst : Tendsto (fun a : ℕ × X × X => (a.1, a.2.1)) (atTop ×ˢ 𝓝 (p, p'))
        (atTop ×ˢ 𝓝 p) :=
      tendsto_fst.prodMk ((continuous_fst.tendsto' (p, p') p rfl).comp tendsto_snd)
    have hsnd : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2)) (atTop ×ˢ 𝓝 (p, p'))
        (atTop ×ˢ 𝓝 p') :=
      tendsto_fst.prodMk ((continuous_snd.tendsto' (p, p') p' rfl).comp tendsto_snd)
    filter_upwards [hfst.eventually
        (hU.eventually_label hR fun h => hE ((hR.eq_puncture_iff p).1 h)),
      hsnd.eventually (hU.eventually_label hR fun h => hE' ((hR.eq_puncture_iff p').1 h))]
      with a ha ha' h1 h2 hre hv _ hi hi'
    have hre' : (v a.2.2).re = 1 := hv ▸ hre
    obtain ⟨hE1, -, -, hl⟩ := ha (hbdy (.inr hre)) (fun h => h1 (.inl h)) hre
    obtain ⟨hE2, -, -, hl'⟩ := ha' (hbdy (.inr hre')) (fun h => h2 (.inl h)) hre'
    have heq : v a.2.1 = 1 + (v a.2.1).im * Complex.I := Complex.ext (by simp [hre]) (by simp)
    exact (hR.monotone (v a.2.1).im).2.2 i
      ⟨fun h => h.elim (fun h => h1 (.inl h)) hE1, heq, (hl i).1 hi⟩
      ⟨fun h => h.elim (fun h => h2 (.inl h)) hE2, hv ▸ heq, (hl' i).1 hi'⟩
  filter_upwards [harc, hU.eventually_circle_labels hR,
    hU.tendsto_param.eventually (D.eventually_exists_height hv)] with n harc hlab hht t
  refine ⟨fun j => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨t', ht'⟩ := hht 0 (.inl rfl) t
    simp only [Complex.ofReal_zero, zero_add] at ht'
    refine (existsUnique_congr fun q => ?_).1 ((hR.monotone t').1 j)
    by_cases hq : q ∈ Pm ∪ Pp
    · simp [hq]
    rw [ht' q hq]
    refine and_congr_right fun _ => and_congr_right fun h => ?_
    have hre : (v q).re = 0 := by simp [h]
    exact ((hlab q (hbdy (.inl hre)) hq).1 hre j).symm
  · obtain ⟨t', ht'⟩ := hht 1 (.inr rfl) t
    simp only [Complex.ofReal_one] at ht'
    refine (existsUnique_congr fun q => ?_).1 ((hR.monotone t').2.1 i)
    by_cases hq : q ∈ Pm ∪ Pp
    · simp [hq]
    rw [ht' q hq]
    refine and_congr_right fun _ => and_congr_right fun h => ?_
    have hre : (v q).re = 1 := by simp [h]
    exact ((hlab q (hbdy (.inr hre)) hq).2 hre i).symm
  · obtain ⟨t', ht'⟩ := hht 1 (.inr rfl) t
    simp only [Complex.ofReal_one] at ht'
    rintro q ⟨hq, hd, hi⟩ q' ⟨hq', hd', hi'⟩
    have h1 := (ht' q fun h => hq (.inl h)).1 hd
    have h2 := (ht' q' fun h => hq' (.inl h)).1 hd'
    exact harc i (q, q') hq hq' (by simp [h1]) (h1.trans h2.symm) (hd.trans hd'.symm) hi hi'

end IsPerturbationFamily

end BorderedFloer.Strips
