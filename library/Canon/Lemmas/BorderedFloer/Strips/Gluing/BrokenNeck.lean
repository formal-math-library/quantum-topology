/-
The single points of late curves over a long neck.
-/
import Canon.Lemmas.BorderedFloer.CurvePunctures
import Canon.Lemmas.BorderedFloer.Strips.Ramification.Basic
import Canon.Lemmas.BorderedFloer.Strips.Source.Transfer

/-!
# Over the neck

Where a curve has over a point of the strip a value near each of the crossings of a generator it
has exactly one near each and no other point.  The parts of a source below and above a height of
the deformed projection are closed, and near a puncture at an end the deformed projection is as
high or as low as wanted.

## Main definitions

* `BorderedFloer.Strips.DeformationData.lowerPart`, `upperPart`: the parts.

## Main results

* `StripCover.norm_one_add_toDisc`: heights in the disc.
* `BorderedFloer.Strips.IsSimpleCurve.existsUnique_over_crossing`: one point near each crossing.
* `BorderedFloer.Strips.DeformationData.eventually_isClosed_parts`: the closed parts.
* `BorderedFloer.Strips.exists_nhds_existsUnique_at_end`: single points near the ends.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer Metric DiscBranchedCover StripCover

noncomputable section

namespace StripCover

/-- The distances to the two ends have as quotient the exponential of the height. -/
theorem norm_one_add_toDisc {c : ℂ} (hc : c.re ∈ Icc (0 : ℝ) 1) :
    ‖1 + toDisc c‖ = Real.exp (-(π * c.im)) * ‖1 - toDisc c‖ := by
  have h0 := exp_add_I_ne_zero hc
  have h1 : 1 + toDisc c = 2 * Complex.exp (Complex.I * π * c) /
      (Complex.exp (Complex.I * π * c) + Complex.I) := by
    rw [toDisc]
    field_simp
    ring
  have h2 : 1 - toDisc c = 2 * Complex.I / (Complex.exp (Complex.I * π * c) + Complex.I) := by
    rw [toDisc]
    field_simp
    ring
  rw [h1, h2, norm_div, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp,
    show (Complex.I * π * c).re = -(π * c.im) by simp]
  ring

/-- Heights at most `h` in the disc. -/
theorem im_le_iff_toDisc {c : ℂ} (hc : c.re ∈ Icc (0 : ℝ) 1) (h : ℝ) :
    c.im ≤ h ↔ Real.exp (-(π * h)) * ‖1 - toDisc c‖ ≤ ‖1 + toDisc c‖ := by
  rw [norm_one_add_toDisc hc, mul_le_mul_iff_of_pos_right
    (norm_pos_iff.2 (sub_ne_zero.2 (toDisc_ne hc).1.symm)), Real.exp_le_exp, neg_le_neg_iff,
    mul_le_mul_iff_of_pos_left Real.pi_pos]

/-- Heights at least `h` in the disc. -/
theorem le_im_iff_toDisc {c : ℂ} (hc : c.re ∈ Icc (0 : ℝ) 1) (h : ℝ) :
    h ≤ c.im ↔ ‖1 + toDisc c‖ ≤ Real.exp (-(π * h)) * ‖1 - toDisc c‖ := by
  rw [norm_one_add_toDisc hc, mul_le_mul_iff_of_pos_right
    (norm_pos_iff.2 (sub_ne_zero.2 (toDisc_ne hc).1.symm)), Real.exp_le_exp, neg_le_neg_iff,
    mul_le_mul_iff_of_pos_left Real.pi_pos]

end StripCover

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y z : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **One point near each crossing.**  A curve with values over a point of the strip in disjoint
sets about the crossings of a generator, one in each at least, has exactly one in each. -/
theorem IsSimpleCurve.existsUnique_over_crossing (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {O : H.Surface → Set H.Surface} (hO : z.1.PairwiseDisjoint O) {c : ℂ}
    (hc : c.re ∈ Icc (0 : ℝ) 1) (hex : ∀ a ∈ z.1, ∃ q, q ∉ Pm ∪ Pp ∧ v q = c ∧ u q ∈ O a) :
    ∀ a ∈ z.1, ∃! q, completion v Pm Pp q = toDisc c ∧ u q ∈ O a := by
  have := h.source.1
  have := h.source.2
  obtain ⟨hle, -, -⟩ := h.fibre_bounds
  have hfib : ∀ q, completion v Pm Pp q = toDisc c ↔ q ∉ Pm ∪ Pp ∧ v q = c := fun q =>
    Set.ext_iff.1 (h.isStripMap.completion_fibre hc) q
  rcases isEmpty_or_nonempty X with hX | hX
  · exact fun a ha => isEmptyElim (hex a ha).choose
  choose! f hfP hfv hfO using hex
  have hinj : InjOn f z.1 := fun a ha a' ha' he => by
    by_contra hne
    exact disjoint_left.1 (hO ha ha' hne) (hfO a ha) (he ▸ hfO a' ha')
  have heq : f '' z.1 = {q | q ∉ Pm ∪ Pp ∧ v q = c} := by
    refine eq_of_subset_of_ncard_le (image_subset_iff.2 fun a ha => ⟨hfP a ha, hfv a ha⟩) ?_
      (hle c hc).1
    rw [hinj.ncard_image, CurveProjection.ncard_generator]
    exact (hle c hc).2
  refine fun a ha => ⟨f a, ⟨(hfib _).2 ⟨hfP a ha, hfv a ha⟩, hfO a ha⟩, fun q hq => ?_⟩
  obtain ⟨a', ha', rfl⟩ := heq.ge ((hfib q).1 hq.1)
  by_contra hne
  exact disjoint_left.1 (hO ha' ha fun e => hne (e ▸ rfl)) (hfO a' ha') hq.2

variable [BorderedRiemannSurface X] [CompactSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]
  (D : DeformationData v ι κ)

/-- The points with deformed projection no higher than `h`, with the lower punctures. -/
def DeformationData.lowerPart (b : D.Parameter) (Pm Pp : Set X) (h : ℝ) : Set X :=
  {r | r ∈ Pm ∨ r ∉ Pp ∧ (D.deform b r).im ≤ h}

/-- The points with deformed projection no lower than `h`, with the upper punctures. -/
def DeformationData.upperPart (b : D.Parameter) (Pm Pp : Set X) (h : ℝ) : Set X :=
  {r | r ∈ Pp ∨ r ∉ Pm ∧ h ≤ (D.deform b r).im}

/-- **The closed parts.**  For small parameters the parts of the source below and above a height of
the deformed projection, with the punctures at that end, are closed. -/
theorem DeformationData.eventually_isClosed_parts (hv : IsStripMap v Pm Pp) :
    ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ h : ℝ,
      IsClosed (D.lowerPart b Pm Pp h) ∧ IsClosed (D.upperPart b Pm Pp h) := by
  filter_upwards [D.eventually_continuous_completion_deform hv, D.eventually_re_deform_mem hv]
    with b hb hre h
  set g := completion (D.deform b) Pm Pp
  have hg : Continuous g := hb.1
  have hcases : ∀ r, r ∈ Pm ∧ r ∉ Pp ∧ g r = 1 ∨ r ∈ Pp ∧ r ∉ Pm ∧ g r = -1 ∨
      r ∉ Pm ∧ r ∉ Pp ∧ g r = toDisc (D.deform b r) ∧ (D.deform b r).re ∈ Icc (0 : ℝ) 1 := by
    intro r
    by_cases hP : r ∈ Pm
    · exact .inl ⟨hP, fun h => disjoint_left.1 hv.disjoint hP h, by simp [g, completion, hP]⟩
    by_cases hQ : r ∈ Pp
    · exact .inr (.inl ⟨hQ, hP, by simp [g, completion, hP, hQ]⟩)
    · exact .inr (.inr ⟨hP, hQ, by simp [g, completion, hP, hQ],
        hre r fun h' => h'.elim hP hQ⟩)
  constructor
  · convert (isClosed_le (f := fun ζ : ℂ => Real.exp (-(π * h)) * ‖1 - ζ‖)
      (g := fun ζ : ℂ => ‖1 + ζ‖) (by fun_prop) (by fun_prop)).preimage hg using 1
    ext r
    simp only [DeformationData.lowerPart, mem_ofPred_eq, mem_preimage]
    rcases hcases r with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h3]
    · simp [h1]
    · simp [h1, h2, Real.exp_pos]
    · rw [← im_le_iff_toDisc h4 h]
      simp [h1, h2]
  · convert (isClosed_le (f := fun ζ : ℂ => ‖1 + ζ‖)
      (g := fun ζ : ℂ => Real.exp (-(π * h)) * ‖1 - ζ‖) (by fun_prop) (by fun_prop)).preimage hg
        using 1
    ext r
    simp only [DeformationData.upperPart, mem_ofPred_eq, mem_preimage]
    rcases hcases r with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h3]
    · simp [h1, h2]
    · simp [h1, Real.exp_pos]
    · rw [← le_im_iff_toDisc h4 h]
      simp [h1, h2]

variable {α : Type*} {l : Filter α} {b : α → D.Parameter} {p : α → X}

omit [CompactSpace X] in
/-- Near an upper puncture the deformed projection is high. -/
theorem DeformationData.eventually_le_im_deform (hv : IsStripMap v Pm Pp) (hb : Tendsto b l (𝓝 0))
    {r₀ : X} (hr₀ : r₀ ∈ Pp) (hp : Tendsto p l (𝓝 r₀)) (R : ℝ) :
    ∀ᶠ a in l, p a ∉ Pm ∧ (p a ∉ Pp → R ≤ (D.deform (b a) (p a)).im) := by
  have hc := (D.tendsto_completion_deform hv r₀).comp (hb.prodMk_nhds hp)
  rw [(hv.completion_eq_neg_one_iff).2 hr₀] at hc
  have hopen : {ζ : ℂ | ‖1 + ζ‖ < Real.exp (-(π * R)) * ‖1 - ζ‖} ∈ 𝓝 (-1 : ℂ) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp [Real.exp_pos])
  filter_upwards [hc.eventually hopen, hb.eventually (D.eventually_re_deform_mem hv),
    hp.eventually ((hv.finite.subset subset_union_left).isClosed.isOpen_compl.mem_nhds
      (disjoint_right.1 hv.disjoint hr₀))] with a ha hre hm
  refine ⟨hm, fun hq => ?_⟩
  have hn : p a ∉ Pm ∪ Pp := fun h => h.elim hm hq
  simp only [Function.comp_apply, IsStripMap.completion_of_notMem hn] at ha
  exact (le_im_iff_toDisc (hre _ hn) R).2 ha.le

omit [CompactSpace X] in
/-- Near a lower puncture the deformed projection is low. -/
theorem DeformationData.eventually_im_deform_le (hv : IsStripMap v Pm Pp) (hb : Tendsto b l (𝓝 0))
    {r₀ : X} (hr₀ : r₀ ∈ Pm) (hp : Tendsto p l (𝓝 r₀)) (R : ℝ) :
    ∀ᶠ a in l, p a ∉ Pp ∧ (p a ∉ Pm → (D.deform (b a) (p a)).im ≤ R) := by
  have hc := (D.tendsto_completion_deform hv r₀).comp (hb.prodMk_nhds hp)
  rw [(hv.completion_eq_one_iff).2 hr₀] at hc
  have hopen : {ζ : ℂ | Real.exp (-(π * R)) * ‖1 - ζ‖ < ‖1 + ζ‖} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp)
  filter_upwards [hc.eventually hopen, hb.eventually (D.eventually_re_deform_mem hv),
    hp.eventually ((hv.finite.subset subset_union_right).isClosed.isOpen_compl.mem_nhds
      (disjoint_left.1 hv.disjoint hr₀))] with a ha hre hm
  refine ⟨hm, fun hq => ?_⟩
  have hn : p a ∉ Pm ∪ Pp := fun h => h.elim hq hm
  simp only [Function.comp_apply, IsStripMap.completion_of_notMem hn] at ha
  exact (im_le_iff_toDisc (hre _ hn) R).2 ha.le

omit [CompactSpace X] in
/-- The height of the deformed projection at a point of the source stays near that of the
projection. -/
theorem DeformationData.eventually_abs_im_deform_le (hv : IsStripMap v Pm Pp)
    {b : ℕ → D.Parameter} (hb : Tendsto b atTop (𝓝 0)) {q : X} (hq : q ∉ Pm ∪ Pp) :
    ∀ᶠ n in atTop, |(D.deform (b n) q).im| ≤ |(v q).im| + 1 := by
  have hc := (D.tendsto_completion_deform hv q).comp (hb.prodMk_nhds tendsto_const_nhds)
  rw [IsStripMap.completion_of_notMem hq] at hc
  have hre := hv.strip q hq
  set M := |(v q).im| + 1
  have hbelow : {ζ : ℂ | Real.exp (-(π * M)) * ‖1 - ζ‖ < ‖1 + ζ‖} ∈ 𝓝 (toDisc (v q)) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (not_le.1 fun h => by
      linarith [(le_im_iff_toDisc hre M).2 h, le_abs_self (v q).im])
  have habove : {ζ : ℂ | ‖1 + ζ‖ < Real.exp (-(π * -M)) * ‖1 - ζ‖} ∈ 𝓝 (toDisc (v q)) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (not_le.1 fun h => by
      linarith [(im_le_iff_toDisc hre (-M)).2 h, neg_abs_le (v q).im])
  filter_upwards [hc.eventually (inter_mem hbelow habove),
    hb.eventually (D.eventually_re_deform_mem hv)] with n hn hren
  simp only [Function.comp_apply, IsStripMap.completion_of_notMem hq] at hn
  exact abs_le.2 ⟨(le_im_iff_toDisc (hren q hq) (-M)).2 hn.2.le,
    (im_le_iff_toDisc (hren q hq) M).2 hn.1.le⟩

omit [Fintype ι] [BorderedRiemannSurface X] [CompactSpace X] in
/-- **Single points near an end.**  If near an end puncture on the parts `A n` the deformed
projection lands, for each bound, in the windows `Q` in which the late curves have values near
every crossing of a generator, they have single points near the crossing of the puncture. -/
theorem exists_nhds_existsUnique_at_end {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
    [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Jn : ℕ → H.StructureFamily}
    {x' y' : H.Generator} {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
    (hc : ∀ n, IsSimpleCurve H (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {b : ℕ → D.Parameter} {Q : ℝ → ℕ → ℂ → Prop}
    (hneck : ∀ O : H.Surface → Set H.Surface, (∀ a ∈ z.1, O a ∈ 𝓝 a) →
      ∃ R, ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → Q R n c →
        ∀ a ∈ z.1, ∃ q, q ∉ Pmn n ∪ Ppn n ∧ vn n q = c ∧ un n q ∈ O a)
    {A : ℕ → Set X} {r₀ : X} (hr₀ : u r₀ ∈ z.1)
    (hin : ∀ R, ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀, a.2 ∈ A a.1 → a.2 ∉ Pm ∪ Pp ∧
      (D.deform (b a.1) a.2).re ∈ Icc (0 : ℝ) 1 ∧ Q R a.1 (D.deform (b a.1) a.2))
    {N : Set H.Surface} (hN : N ∈ 𝓝 (u r₀)) :
    ∃ N' ⊆ N, IsOpen N' ∧ u r₀ ∈ N' ∧ ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀, a.2 ∈ A a.1 → ∃! q,
      completion (vn a.1) (Pmn a.1) (Ppn a.1) q = completion (D.deform (b a.1)) Pm Pp a.2 ∧
        un a.1 q ∈ N' := by
  classical
  have hfin : z.1.Finite := CurvePunctures.finite_generator z
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  set O : H.Surface → Set H.Surface := fun a => if a = u r₀ then U a ∩ interior N else U a
  have hOsub : ∀ a, O a ⊆ U a := fun a => by
    simp only [O]
    split_ifs
    · exact inter_subset_left
    · exact subset_rfl
  have hOnhds : ∀ a ∈ z.1, O a ∈ 𝓝 a := fun a _ => by
    simp only [O]
    split_ifs with h
    · subst h
      exact inter_mem ((hU _).2.mem_nhds (hU _).1) (interior_mem_nhds.2 hN)
    · exact (hU _).2.mem_nhds (hU _).1
  obtain ⟨R, hR⟩ := hneck O hOnhds
  have hOr : O (u r₀) = U (u r₀) ∩ interior N := if_pos rfl
  refine ⟨O (u r₀), hOr.trans_subset (inter_subset_right.trans interior_subset),
    hOr ▸ (hU _).2.inter isOpen_interior, mem_of_mem_nhds (hOnhds _ hr₀), ?_⟩
  filter_upwards [hin R, tendsto_fst.eventually hR] with a ha hex haA
  obtain ⟨hP, hre, hQ⟩ := ha haA
  rw [IsStripMap.completion_of_notMem hP]
  exact (hc a.1).existsUnique_over_crossing
    (fun a ha b hb h => (hUd ha hb h).mono (hOsub a) (hOsub b)) hre (hex _ hre hQ) _ hr₀

end BorderedFloer.Strips
