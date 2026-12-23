/-
Perturbations of an embedded curve are told apart by their tautological maps.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.ZeroTautological
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedEast
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.StructureZeros
import Canon.Lemmas.BorderedFloer.Strips.Source.Approximation
import Canon.Lemmas.BorderedFloer.Strips.Source.Glue
import Canon.Lemmas.BorderedFloer.Strips.Source.Uniqueness

/-!
# Nearby curves with one tautological map

Let two perturbations of an embedded curve, near each puncture at east infinity the curve times
exponentials of something small, have curves with the same tautological maps as late terms.  Over
each point of the strip late terms have the same values, so their sources correspond; the
correspondence tends to the identity, as the curve is embedded and keeps its punctures of one
height apart.  So the parameters of deformation agree, the correspondence is the identity and the
maps to the surface are equal.

In a model the map to the surface determines a small section.  So near the curve the tautological
map is an injective continuous function of the zeros, for every structure near that of the curve.

## Main results

* `BorderedFloer.Strips.IsPerturbation.eventually_eq_of_tautological`: the uniqueness.
* `BorderedFloer.Strips.CurveModel.eq_of_curve_eq`: small sections with one map are equal.
* `BorderedFloer.Strips.CurveModel.exists_tautological_chartMap`: the tautological maps of the
  zeros near a curve.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis DiscBranchedCover StripCover

noncomputable section

namespace BorderedFloer.Strips

open BorderedRiemannSurface StripCover.IsStripMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ P₀' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {P P' : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b b' : ℕ → D.Parameter}
  {U U' : ℕ → X → H.Surface} {x y x' y' x'' y'' : H.Generator}
  {ρs ρs' ρs'' : List (Finset (Fin (4 * k) × Fin (4 * k)))}

omit [BorderedRiemannSurface X] [Fintype ι] in
/-- A deformation moves a boundary point at a centre by the height of the centre. -/
theorem DeformationData.deform_centre (D : DeformationData v ι κ)
    (hsep : Pairwise fun c c' => Disjoint (closedBall (D.centre c) (D.bump c).rOut)
      (closedBall (D.centre c') (D.bump c').rOut))
    (β : D.Parameter) {q : X} (hb : q ∈ (𝓡∂ 2).boundary X) {c : κ} (hq : v q = D.centre c) :
    D.deform β q = v q + Complex.I * β.2 c := by
  rw [D.deform_of_mem_boundary β hb]
  refine heightShift_of_dist_le D.bump β.2 ?_ fun c' hc' => ?_
  · rw [hq, dist_self]
    exact (D.bump c).rIn_pos.le
  · rw [hq]
    by_contra hlt
    exact disjoint_left.1 (hsep hc'.symm) (mem_closedBall_self (D.bump c).rOut_pos.le)
      (mem_closedBall.2 (not_le.1 hlt).le)

omit cs [BorderedRiemannSurface X] in
/-- Closeness at east infinity passes to later terms. -/
theorem IsExpNear.shift (h : IsExpNear H E u U) (m : ℕ) :
    IsExpNear H E u fun n => U (n + m) := fun q hq ε hε =>
  (((tendsto_add_atTop_nat m).comp tendsto_fst).prodMk tendsto_snd).eventually (h q hq ε hε)

namespace IsPerturbation

omit [BorderedRiemannSurface X] [Fintype ι] in
/-- The later terms of a perturbation form one. -/
theorem shift {E' : ℕ → Set X} (h : IsPerturbation H D V P₀ u Pm Pp E' P b U) (m : ℕ) :
    IsPerturbation H D V P₀ u Pm Pp (fun n => E' (n + m)) (fun n => P (n + m))
      (fun n => b (n + m)) fun n => U (n + m) where
  split := ⟨h.split.1, h.split.2.1, fun _ => h.split.2.2 _⟩
  tendsto_structure := h.tendsto_structure.comp (tendsto_add_atTop_nat m)
  tendsto_param := h.tendsto_param.comp (tendsto_add_atTop_nat m)
  tendsto q := (h.tendsto q).comp
    (((tendsto_add_atTop_nat m).comp tendsto_fst).prodMk tendsto_snd)
  continuous _ := h.continuous _
  eq_of_puncture _ := h.eq_of_puncture _
  eq_puncture_iff _ := h.eq_puncture_iff _
  subset_boundary _ := h.subset_boundary _
  boundary _ := h.boundary _
  holomorphic _ := h.holomorphic _

variable (hU : IsPerturbation H D V P₀ u Pm Pp (fun _ => E) P b U)
  (hU' : IsPerturbation H D V P₀' u Pm Pp (fun _ => E) P' b' U')
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
include hU hU' hR

omit [BorderedRiemannSurface X] in
/-- Late corresponding points of two perturbations with the same heights are near each other. -/
theorem eventually_not_corresponding [CompactSpace X] (hexp : IsExpNear H E u U)
    (hexp' : IsExpNear H E u U')
    (hh : ∀ᶠ n in atTop, (b n).2 = (b' n).2) {p p' : X} (hne : p ≠ p') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (p, p'), a.2.1 ∉ E → a.2.2 ∉ E →
      completion (D.deform (b' a.1)) Pm Pp a.2.2 = completion (D.deform (b a.1)) Pm Pp a.2.1 →
        U' a.1 a.2.2 ≠ U a.1 a.2.1 := by
  have := hR.source.2
  have hv := hR.isStripMap
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hfst : Tendsto (fun a : ℕ × X × X => (a.1, a.2.1)) (atTop ×ˢ 𝓝 (p, p'))
      (atTop ×ˢ 𝓝 p) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto' (p, p') p rfl).comp tendsto_snd)
  have hsnd : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2)) (atTop ×ˢ 𝓝 (p, p'))
      (atTop ×ˢ 𝓝 p') :=
    tendsto_fst.prodMk ((continuous_snd.tendsto' (p, p') p' rfl).comp tendsto_snd)
  have hc1 : Tendsto (fun a : ℕ × X × X => completion (D.deform (b a.1)) Pm Pp a.2.1)
      (atTop ×ˢ 𝓝 (p, p')) (𝓝 (completion v Pm Pp p)) :=
    ((D.tendsto_completion_deform hv p).comp
      ((hU.tendsto_param.comp tendsto_fst).prodMk_nhds tendsto_snd)).comp hfst
  have hc2 : Tendsto (fun a : ℕ × X × X => completion (D.deform (b' a.1)) Pm Pp a.2.2)
      (atTop ×ˢ 𝓝 (p, p')) (𝓝 (completion v Pm Pp p')) :=
    ((D.tendsto_completion_deform hv p').comp
      ((hU'.tendsto_param.comp tendsto_fst).prodMk_nhds tendsto_snd)).comp hsnd
  by_cases hc : completion v Pm Pp p' = completion v Pm Pp p
  swap
  · filter_upwards [(hc2.prodMk_nhds hc1).eventually ((isOpen_ne_fun continuous_fst
      continuous_snd).mem_nhds hc)] with a ha _ _ he
    exact absurd he ha
  by_cases hu : u p' = u p
  swap
  · filter_upwards [(((hU'.tendsto p').comp hsnd).prodMk_nhds ((hU.tendsto p).comp hfst)).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hu)] with a ha _ _ _
    exact ha
  -- now both are punctures at east infinity of one height
  have hpE : p ∈ E := by
    by_contra hE
    refine hne ?_
    by_cases hm : p ∈ Pm
    · rw [IsStripMap.completion_of_mem_bot hm] at hc
      exact hR.asymptotic.1.1 hm (hv.completion_eq_one_iff.1 hc) hu.symm
    by_cases hp : p ∈ Pp
    · rw [hv.completion_eq_neg_one_iff.2 hp] at hc
      exact hR.asymptotic.2.1 hp (hv.completion_eq_neg_one_iff.1 hc) hu.symm
    have hP : p ∉ Pm ∪ Pp := fun h => h.elim hm hp
    have hre := hv.strip p hP
    rw [completion_of_notMem hP] at hc
    obtain ⟨hP', hv'⟩ := (Set.ext_iff.1 (hv.completion_fibre hre) p').1 hc
    exact hR.embedded (fun h => h.elim hP hE) (fun h => h.elim hP' fun h' =>
      hE ((hR.eq_puncture_iff p).1 (hu.symm.trans ((hR.eq_puncture_iff p').2 h'))))
      (Prod.ext hu.symm hv'.symm)
  have hp'E : p' ∈ E := (hR.eq_puncture_iff p').1 (hu.trans ((hR.eq_puncture_iff p).2 hpE))
  have hnP : ∀ {q}, q ∈ E → q ∉ Pm ∪ Pp := fun hq h =>
    disjoint_left.1 hR.punctures.2.2.2 h hq
  have hvv : v p = v p' := by
    rw [completion_of_notMem (hnP hpE), completion_of_notMem (hnP hp'E)] at hc
    exact (toDisc_inj (hv.strip _ (hnP hp'E)) (hv.strip _ (hnP hpE)) hc).symm
  obtain ⟨c, hcpos, hapart⟩ := hR.apart p hpE p' hp'E hne hvv
  have hfree : ∀ {q}, q ∈ E → ∀ᶠ r in 𝓝 q, r ∉ Pm ∪ Pp ∧ ∀ i, r ∉ D.core i := fun {q} hq => by
    filter_upwards [hv.finite.isClosed.isOpen_compl.mem_nhds (hnP hq),
      D.isClosed_iUnion_core.isOpen_compl.mem_nhds
        (show q ∈ (⋃ i, D.core i)ᶜ from fun h => let ⟨i, hi⟩ := mem_iUnion.1 h
          D.inside i q (D.core_subset i hi) (hR.punctures.2.1 (.inr hq)))] with r hr hr'
    exact ⟨hr, fun i hi => hr' (mem_iUnion.2 ⟨i, hi⟩)⟩
  filter_upwards [hfst.eventually (hexp p hpE (c / 2) (half_pos hcpos)),
    hsnd.eventually (hexp' p' hp'E (c / 2) (half_pos hcpos)), tendsto_snd.eventually hapart,
    tendsto_fst.eventually (hh.and ((hU.tendsto_param.eventually (((continuous_snd).tendsto'
      (0 : D.Parameter) 0 rfl).eventually (eventually_isHomeomorph_heightShift D.bump))).and
      ((hU.tendsto_param.eventually (D.eventually_re_deform_mem hv)).and
        (hU'.tendsto_param.eventually (D.eventually_re_deform_mem hv))))),
    tendsto_snd.eventually (((hfree hpE).prod_inl_nhds p').and ((hfree hp'E).prod_inr_nhds p))]
    with a ⟨w, hw, _, he⟩ ⟨w', hw', _, he'⟩ hap ⟨hheq, hhom, hre, hre'⟩ ⟨⟨hP1, hK1⟩, hP2, hK2⟩
      h1 h2 hd hUU
  rw [completion_of_notMem hP1, completion_of_notMem hP2] at hd
  have hd' := toDisc_inj (hre' _ hP2) (hre _ hP1) hd
  rw [D.deform_of_notMem_core _ hK1, D.deform_of_notMem_core _ hK2, ← hheq] at hd'
  refine hap h1 h2 (hhom.injective hd').symm (w - w')
    ((norm_sub_le _ _).trans_lt (by linarith)) ?_
  rw [hUU, he] at he'
  rw [Complex.exp_sub, mul_div_assoc', he', mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

/-- **Uniqueness.**  Perturbations near the curve at east infinity whose late terms are curves with
the same tautological maps have late the same parameters and the same maps to the surface. -/
theorem eventually_eq_of_tautological [CompactSpace X] (hexp : IsExpNear H E u U)
    (hexp' : IsExpNear H E u U') (hEl : ∀ c, ∃ q ∈ E, v q = D.centre c)
    (hsep : Pairwise fun c c' => Disjoint (closedBall (D.centre c) (D.bump c).rOut)
      (closedBall (D.centre c') (D.bump c').rOut))
    (hcur : ∀ᶠ n in atTop, ∃ (C C' : ChartedSpace (EuclideanHalfSpace 2) X)
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      @AnalyticBorderedDiagram.IsEmbeddedCurve k Z H X _ C (P n) x' y' ρs' Pm Pp E (U n)
          (@DeformationData.deform X _ cs v ι κ _ D (b n)) ∧
        @AnalyticBorderedDiagram.IsEmbeddedCurve k Z H X _ C' (P' n) x'' y'' ρs'' Pm Pp E (U' n)
          (@DeformationData.deform X _ cs v ι κ _ D (b' n)) ∧
        IsTautological H Pm Pp (U n) (@DeformationData.deform X _ cs v ι κ _ D (b n)) w ∧
        IsTautological H Pm Pp (U' n) (@DeformationData.deform X _ cs v ι κ _ D (b' n)) w) :
    ∀ᶠ n in atTop, b n = b' n ∧ U n = U' n := by
  classical
  have hv := hR.isStripMap
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hEfin : E.Finite := hR.punctures.1.subset subset_union_right
  have hEb : E ⊆ (𝓡∂ 2).boundary X := subset_union_right.trans hR.punctures.2.1
  have hnP : ∀ {q}, q ∈ E → q ∉ Pm ∪ Pp := fun hq h =>
    disjoint_left.1 hR.punctures.2.2.2 h hq
  set F := fun n r => completion (D.deform (b n)) Pm Pp r
  set F' := fun n r => completion (D.deform (b' n)) Pm Pp r
  -- corresponding points exist, and are unique off east infinity
  have hrel : ∀ᶠ n in atTop, (∀ r, ∃ r', F' n r' = F n r ∧ U' n r' = U n r) ∧
      (∀ r₁ r₂, r₁ ∉ E → F n r₁ = F n r₂ → U n r₁ = U n r₂ → r₁ = r₂) ∧
      ∀ r₁ r₂, r₁ ∉ E → F' n r₁ = F' n r₂ → U' n r₁ = U' n r₂ → r₁ = r₂ := by
    filter_upwards [hcur, hU.tendsto_param.eventually (D.eventually_norm_completion_deform_le hv)]
      with n ⟨C, C', w, hc, hc', hw, hw'⟩ hle
    refine ⟨fun r => ?_, fun r₁ r₂ h1 hF hUU => @eq_of_completion_eq k Z H X _ C _ _ _ _ _ _ _ _ _
        hc r₁ r₂ hUU hF h1,
      fun r₁ r₂ h1 hF hUU => @eq_of_completion_eq k Z H X _ C' _ _ _ _ _ _ _ _ _
        hc' r₁ r₂ hUU hF h1⟩
    exact (@IsSimpleCurve.mem_fibreValues_iff k Z H X _ C' _ _ _ _ _ _ _ _ _ w
      (@isSimpleCurve_of_isCurve k Z H X _ C' _ _ _ _ _ _ _ _ _ hc') hw' _ (hle r) (U n r)).1
      ((@IsSimpleCurve.mem_fibreValues_iff k Z H X _ C _ _ _ _ _ _ _ _ _ w
        (@isSimpleCurve_of_isCurve k Z H X _ C _ _ _ _ _ _ _ _ _ hc) hw _ (hle r) (U n r)).2
        ⟨r, rfl, rfl⟩)
  -- the heights agree
  have hh : ∀ᶠ n in atTop, (b n).2 = (b' n).2 := by
    have hall : ∀ c, ∀ᶠ n in atTop, (b n).2 c = (b' n).2 c := fun c => by
      obtain ⟨q, hq, hvq⟩ := hEl c
      have hfar : ∀ q' ∈ E, ∀ᶠ n in atTop, F' n q' = F n q → v q' = v q := fun q' hq' => by
        by_cases hvv : v q' = v q
        · exact .of_forall fun _ _ => hvv
        have hne : completion v Pm Pp q' ≠ completion v Pm Pp q := fun h => hvv (by
          rw [completion_of_notMem (hnP hq'), completion_of_notMem (hnP hq)] at h
          exact toDisc_inj (hv.strip _ (hnP hq')) (hv.strip _ (hnP hq)) h)
        have ht : ∀ {β : ℕ → D.Parameter}, Tendsto β atTop (𝓝 0) → ∀ p,
            Tendsto (fun n => completion (D.deform (β n)) Pm Pp p) atTop
              (𝓝 (completion v Pm Pp p)) := fun hβ p =>
          (D.tendsto_completion_deform hv p).comp (hβ.prodMk_nhds tendsto_const_nhds)
        filter_upwards [((ht hU'.tendsto_param q').prodMk_nhds (ht hU.tendsto_param q)).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)] with n hn he
        exact absurd he hn
      filter_upwards [hrel, hEfin.eventually_all.2 hfar,
        hU.tendsto_param.eventually (D.eventually_re_deform_mem hv),
        hU'.tendsto_param.eventually (D.eventually_re_deform_mem hv)]
        with n ⟨hex, _, _⟩ hfar hre hre'
      obtain ⟨q', hF, hUU⟩ := hex q
      have hq' : q' ∈ E := (hU'.eq_puncture_iff n q').1 (hUU.trans ((hU.eq_puncture_iff n q).2 hq))
      have hvv := hfar q' hq' hF
      simp only [F, F', completion_of_notMem (hnP hq'), completion_of_notMem (hnP hq)] at hF
      have h1 := toDisc_inj (hre' _ (hnP hq')) (hre _ (hnP hq)) hF
      rw [D.deform_centre hsep _ (hEb hq) hvq, D.deform_centre hsep _ (hEb hq') (hvv.trans hvq),
        hvv] at h1
      exact_mod_cast (mul_left_cancel₀ Complex.I_ne_zero (add_left_cancel h1)).symm
    exact (eventually_all.2 hall).mono fun n hn => funext hn
  -- late corresponding points are near each other
  have hnear : ∀ p, ∀ O ∈ 𝓝 p, ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 p, a.2 ∉ E → ∀ r', r' ∉ E →
      F' a.1 r' = F a.1 a.2 → U' a.1 r' = U a.1 a.2 → r' ∈ O := fun p O hO => by
    have hK : IsCompact (interior O)ᶜ := isOpen_interior.isClosed_compl.isCompact
    have hloc : ∀ p' ∈ (interior O)ᶜ, {a : (ℕ × X) × X | a.1.2 ∉ E → a.2 ∉ E →
        F' a.1.1 a.2 = F a.1.1 a.1.2 → U' a.1.1 a.2 ≠ U a.1.1 a.1.2} ∈
          (atTop ×ˢ 𝓝 p) ×ˢ 𝓝 p' := fun p' hp' => by
      have hne : p ≠ p' := fun h => hp' (h ▸ mem_interior_iff_mem_nhds.2 hO)
      have ht : Tendsto (fun a : (ℕ × X) × X => (a.1.1, a.1.2, a.2)) ((atTop ×ˢ 𝓝 p) ×ˢ 𝓝 p')
          (atTop ×ˢ 𝓝 (p, p')) :=
        (tendsto_fst.comp tendsto_fst).prodMk
          ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
      exact ht.eventually (hU.eventually_not_corresponding hU' hR hexp hexp' hh hne)
    filter_upwards [Eventually.curry (hK.mem_prod_nhdsSet_of_forall hloc)]
      with a ha hE r' hr' hF hUU
    by_contra hr
    exact ha.self_of_nhdsSet r' (fun h => hr (interior_subset h)) hE hr' hF hUU
  -- closed neighbourhoods separating the punctures at east infinity
  have hN : ∀ q, ∃ N ∈ 𝓝 q, IsClosed N ∧ ∀ p ∈ N, p ∈ E → p = q := fun q => by
    obtain ⟨N, hN, hNc, hNsub⟩ := exists_mem_nhds_isClosed_subset
      ((hEfin.sdiff (t := {q})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    exact ⟨N, hN, hNc, fun p hp hpE => by_contra fun h => hNsub hp ⟨hpE, h⟩⟩
  choose N hNq hNc hNE using hN
  set Θ : ℕ → X → X := fun n r =>
    if r ∈ E then r else if h : ∃ r', F' n r' = F n r ∧ U' n r' = U n r then h.choose else r
  -- the correspondence
  have hΘ : ∀ᶠ n in atTop, ∀ r, F' n (Θ n r) = F n r ∧ U' n (Θ n r) = U n r ∧
      (Θ n r ∈ E ↔ r ∈ E) := by
    filter_upwards [hrel, hh] with n ⟨hex, _, _⟩ hheq r
    by_cases hr : r ∈ E
    · simp only [Θ, if_pos hr]
      refine ⟨?_, ?_, trivial⟩
      · simp only [F, F', completion_of_notMem (hnP hr), D.deform_of_mem_boundary _ (hEb hr), hheq]
      · rw [(hU.eq_puncture_iff n r).2 hr, (hU'.eq_puncture_iff n r).2 hr]
    · simp only [Θ, if_neg hr, dif_pos (hex r), iff_false, hr]
      obtain ⟨h1, h2⟩ := (hex r).choose_spec
      exact ⟨h1, h2, fun h => hr ((hU.eq_puncture_iff n r).1
        (h2.symm.trans ((hU'.eq_puncture_iff n _).2 h)))⟩
  have hfix : ∀ n r, r ∈ E → Θ n r = r := fun n r hr => if_pos hr
  have hlimΘ : ∀ r, Tendsto (fun a : ℕ × X => Θ a.1 a.2) (atTop ×ˢ 𝓝 r) (𝓝 r) := fun p => by
    intro O hO
    rw [mem_map]
    filter_upwards [hnear p O hO, tendsto_fst.eventually hΘ, tendsto_snd.eventually hO]
      with a hn hspec ha
    show Θ a.1 a.2 ∈ O
    by_cases hE : a.2 ∈ E
    · rw [hfix _ _ hE]
      exact ha
    · obtain ⟨h1, h2, h3⟩ := hspec a.2
      exact hn hE _ (fun h => hE (h3.1 h)) h1 h2
  have hcont : ∀ᶠ n in atTop, Continuous (Θ n) := by
    have hev : ∀ᶠ n in atTop, ∀ q ∈ E, ∀ᶠ r in 𝓝 q, Θ n r ∈ N q :=
      hEfin.eventually_all.2 fun q _ => Eventually.curry ((hlimΘ q).eventually (hNq q))
    filter_upwards [hΘ, hrel, hev,
      hU.tendsto_param.eventually (D.eventually_continuous_completion_deform hv),
      hU'.tendsto_param.eventually (D.eventually_continuous_completion_deform hv)]
      with n hspec ⟨_, _, huniq⟩ hev hFc hFc'
    refine continuous_iff_continuousAt.2 fun r₀ =>
      (tendsto_iff_ultrafilter _ _ _).2 fun G hG => ?_
    obtain ⟨p, -, hp⟩ := isCompact_univ.ultrafilter_le_nhds (G.map (Θ n)) (by simp)
    have hG' : Tendsto (Θ n) G (𝓝 p) := hp
    have h1 : F' n p = F n r₀ := tendsto_nhds_unique
      (((hFc'.1.tendsto p).comp hG').congr fun r => (hspec r).1)
      ((hFc.1.tendsto r₀).mono_left hG)
    have h2 : U' n p = U n r₀ := tendsto_nhds_unique
      ((((hU'.continuous n).tendsto p).comp hG').congr fun r => (hspec r).2.1)
      (((hU.continuous n).tendsto r₀).mono_left hG)
    suffices hpr : p = Θ n r₀ by rwa [← hpr]
    by_cases hr : r₀ ∈ E
    · have hpN : p ∈ N r₀ := (hNc r₀).mem_of_tendsto hG' ((hev r₀ hr).filter_mono hG)
      rw [hfix n r₀ hr]
      exact hNE r₀ p hpN ((hU'.eq_puncture_iff n p).1
        (h2.trans ((hU.eq_puncture_iff n r₀).2 hr)))
    · obtain ⟨h3, h4, h5⟩ := hspec r₀
      refine huniq p _ (fun h => hr ((hU.eq_puncture_iff n r₀).1
        (h2.symm.trans ((hU'.eq_puncture_iff n p).2 h)))) (h1.trans h3.symm) (h2.trans h4.symm)
  have heq : ∀ᶠ n in atTop, Continuous (Θ n) ∧ Function.Injective (Θ n) ∧ MapsTo (Θ n) E E ∧
      ∀ r, F' n (Θ n r) = F n r := by
    filter_upwards [hcont, hΘ, hrel] with n hc hspec ⟨_, huniq, _⟩
    refine ⟨hc, fun r₁ r₂ h => ?_, fun r hr => (hfix n r hr).symm ▸ hr, fun r => (hspec r).1⟩
    obtain ⟨a1, a2, a3⟩ := hspec r₁
    obtain ⟨c1, c2, c3⟩ := hspec r₂
    by_cases hr : r₁ ∈ E
    · have h₂ : r₂ ∈ E := c3.1 (h ▸ a3.2 hr)
      rwa [hfix n _ hr, hfix n _ h₂] at h
    · exact huniq r₁ r₂ hr (a1.symm.trans ((congrArg (F' n) h).trans c1))
        (a2.symm.trans ((congrArg (U' n) h).trans c2))
  filter_upwards [D.eventually_eq_of_completion_comp_eq hv hEfin hEb hR.punctures.2.2.2.symm hEl
    hsep hU.tendsto_param hU'.tendsto_param hlimΘ heq, hΘ] with n ⟨hb, hid⟩ hspec
  refine ⟨hb, funext fun r => ?_⟩
  have := (hspec r).2.1
  rw [hid] at this
  exact this.symm

end IsPerturbation

namespace CurveModel

open MeasureTheory Linear

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {J : Q → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set Q} {p₀ : Q}
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **Small sections with one map are equal**: those with readings below a change radius. -/
theorem eq_of_curve_eq {δ δ' : ℝ} (hδ : M.IsChangeRadius δ) (hlt : δ' < δ) (hE : E.Finite)
    (hp : 2 < p) (hp' : p ≠ ⊤) {η η' : (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η.1 i) x‖ ≤ δ')
    (hη' : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η'.1 i) x‖ ≤ δ')
    (he : M.curve η.1 = M.curve η'.1) : η = η' := by
  have hsmall : ∀ ξ : Fin M.cover.size → TR.StripSections 1 p,
      (∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ξ i) x‖ ≤ δ') →
      ∀ l, ∀ a ∈ (M.cover.chart l).source, M.cover.psi l a ≠ 0 →
        ‖M.cover.patch (M.cover.frameChange M.centre) ξ l a‖ < δ := fun ξ hξ l a ha hψ => by
    rw [← M.patch_eq_rep hv hp' (M.isFrame hbd hv) ξ ha (subset_tsupport _ hψ)]
    exact (hξ l _).trans_lt hlt
  refine Subtype.ext (funext fun i => GLUB.eq_of_rep_eqOn hp hp' fun x hx => ?_)
  refine CR.rep_eqOn _ (CR.continuousOn_rep (η'.1 i)) ?_ hx
  let B := (fun q => Complex.equivRealProdCLM ((M.cover.chart i).toFun q)) '' E
  have hnull : ∀ᵐ y ∂volume.restrict strip, y ∉ B :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 ((hE.image _).measure_zero volume))
  filter_upwards [CR.rep_ae_eq (η.1 i), hnull, ae_restrict_mem CR.measurableSet_strip]
    with y h1 hyB hy
  refine h1.trans ?_
  by_cases hyt : Complex.equivRealProdCLM.symm y ∈ (M.cover.chart i).target
  · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (M.cover.chart i).source,
        Complex.equivRealProdCLM ((M.cover.chart i).toFun q) = y :=
      ⟨_, (M.cover.chart i).map_target' hyt, by
        rw [(M.cover.chart i).right_inv' hyt]; simp⟩
    rw [M.cover.rep_section hv _ hp hp' η i hq, M.cover.rep_section hv _ hp hp' η' i hq]
    by_cases hψ : M.cover.psi i q = 0
    · simp [hψ]
    have hqE : q ∉ E := fun h => hyB ⟨q, h, rfl⟩
    have l1 := (hsmall η.1 hη i q hq hψ).trans_le hδ.le_radius
    have l2 := (hsmall η'.1 hη' i q hq hψ).trans_le hδ.le_radius
    congr 1
    rw [← M.fibreReading_point hq hqE l1, ← hδ.curve_eq hv hbd (hsmall η.1 hη) i hq, he,
      hδ.curve_eq hv hbd (hsmall η'.1 hη') i hq, M.fibreReading_point hq hqE l2]
  · have hzero : ∀ ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p,
        CR.rep (ξ.1 i) y = 0 := fun ξ => by
      rw [show ξ.1 i = combine (M.cover.system hv (M.isFrame hbd hv)).glue p ξ.1 i from
        congrFun (((GluingSystem.mem_sections_iff _ hp hp').1 ξ.2).symm) i,
        rep_combine hp' _ _ _ hy]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [show ((M.cover.system hv (M.isFrame hbd hv)).glue i j).mult y = 0 from
        (M.cover.transfer_mult hv (M.isFrame hbd hv) M.cover.isWeight_psi
          M.cover.isWeight_plateau i j hy).trans (chartField_of_notMem _ _ hyt)]
      rfl
    rw [hzero η, hzero η']

include hbd in
/-- **Nearby zeros with one tautological map are equal**, for all structures near that of the
curve. -/
theorem eventually_eq_of_tautological (hV : V ∈ 𝓝 H.puncture)
    (hR : IsEmbeddedReference H M.data x y ρs Pm Pp E u)
    (hEl : ∀ c, ∃ q ∈ E, v q = M.data.centre c)
    (hsep : Pairwise fun c c' => Disjoint (closedBall (M.data.centre c) (M.data.bump c).rOut)
      (closedBall (M.data.centre c') (M.data.bump c').rOut))
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
      ∀ᶠ a : H.structuresSplitOver V ×
          (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) ×
          (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) in
        𝓝 (⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩, (0, η₀), (0, η₀)),
        ∀ w, a.2.1.2 ∈ (M.cover.system hv (M.isFrame hbd hv)).sections p →
          a.2.2.2 ∈ (M.cover.system hv (M.isFrame hbd hv)).sections p →
          M.SolvesPathEquations hv hbd a.1.1 a.2.1 → M.SolvesPathEquations hv hbd a.1.1 a.2.2 →
          IsTautological H Pm Pp (M.curve a.2.1.2) (M.data.deform a.2.1.1) w →
          IsTautological H Pm Pp (M.curve a.2.2.2) (M.data.deform a.2.2.1) w →
          a.2.1 = a.2.2 := by
  have := secondCountableTopology_structuresSplitOver (H := H) (V := V)
  have := hR.source.1
  have hEfin : E.Finite := hR.punctures.1.subset subset_union_right
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  by_contra hnot
  obtain ⟨a, ha, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  simp only [not_forall, exists_prop] at hbad
  choose w hm hm' hs hs' hw hw' hne using hbad
  have hK : Tendsto (fun n => (a n).1.1) atTop (𝓝 (J p₀)) :=
    ((continuous_subtype_val.comp continuous_fst).tendsto _).comp ha
  have hz : Tendsto (fun n => (a n).2.1) atTop (𝓝 (0, η₀)) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp ha
  have hz' : Tendsto (fun n => (a n).2.2) atTop (𝓝 (0, η₀)) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp ha
  obtain ⟨N, hP, he⟩ := M.exists_isPerturbation_path hv hbd (fun q hq => hR.punctures.2.1 (.inr hq))
    hR.punctures.2.2.2 hV hp hp' hδ hc hη₀ hu (fun n => (a n).1) (fun n => (a n).2.1) hK hz hs
  obtain ⟨N', hP', he'⟩ := M.exists_isPerturbation_path hv hbd
    (fun q hq => hR.punctures.2.1 (.inr hq)) hR.punctures.2.2.2 hV hp hp' hδ hc hη₀ hu
    (fun n => (a n).1) (fun n => (a n).2.2) hK hz' hs'
  have hPs := hP.shift N'
  have hPs' := hP'.shift N
  have hes := he.shift N'
  have hes' := he'.shift N
  have hidx : ∀ n, n + N + N' = n + N' + N := fun n => by omega
  simp only [hidx] at hPs' hes'
  have hshift : Tendsto (fun n => n + N' + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp (tendsto_add_atTop_nat N')
  have hsmall : ∀ {f : ℕ → M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)},
      Tendsto f atTop (𝓝 (0, η₀)) → ∀ᶠ n in atTop, ∀ i x,
        ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p (f n).2 i) x‖ ≤ c' :=
    fun hf => ((continuous_snd.tendsto _).comp hf).eventually
      (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
        fun i x => (hη₀ i x).trans (le_max_left c 0))
  have hfin := hPs.eventually_eq_of_tautological hPs' hR hes hes' hEl hsep
    (x' := x) (y' := y) (ρs' := ρs) (x'' := x) (y'' := y) (ρs'' := ρs) <| by
    filter_upwards [hPs.eventually_isCurve_of_isExpNear hR hes,
      hPs'.eventually_isCurve_of_isExpNear hR hes',
      hPs.tendsto_param.eventually (M.data.eventually_exists_adapted hv),
      hPs'.tendsto_param.eventually (M.data.eventually_exists_adapted hv)]
      with n hc hc' ⟨C, hC, _⟩ ⟨C', hC', _⟩
    exact ⟨C, C', w _, hc C hC, hc' C' hC', hw _, hw' _⟩
  obtain ⟨n, ⟨hb, hU⟩, h1, h2⟩ := (hfin.and ((hshift.eventually (hsmall hz)).and
    (hshift.eventually (hsmall hz')))).exists
  exact hne _ (Prod.ext hb (congrArg Subtype.val (M.eq_of_curve_eq hv hbd
    hδ hc'δ hEfin hp hp'
    (η := ⟨_, hm _⟩) (η' := ⟨_, hm' _⟩) h1 h2 hU)))

include hbd in
/-- **The tautological maps of the zeros near an embedded curve.**  Parameters and families near
the section of the curve have tautological maps, which depend continuously on them and, on the
zeros of the equations of every structure near that of the curve, injectively. -/
theorem exists_tautological_chartMap (hV : V ∈ 𝓝 H.puncture)
    (hR : IsEmbeddedReference H M.data x y ρs Pm Pp E u)
    (hEl : ∀ c, ∃ q ∈ E, v q = M.data.centre c)
    (hsep : Pairwise fun c c' => Disjoint (closedBall (M.data.centre c) (M.data.bump c).rOut)
      (closedBall (M.data.centre c') (M.data.bump c').rOut))
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
      ∃ N ∈ 𝓝 (⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ : H.structuresSplitOver V),
      ∃ O ∈ 𝓝 ((0 : M.data.Parameter), η₀),
      ∃ Φ : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p) →
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
        (∀ z ∈ O, IsTautological H Pm Pp (M.curve z.2) (M.data.deform z.1) (Φ z)) ∧
        ContinuousOn Φ O ∧
        ∀ K ∈ N, InjOn Φ {z ∈ O | z.2 ∈ (M.cover.system hv (M.isFrame hbd hv)).sections p ∧
          M.SolvesPathEquations hv hbd K.1 z} := by
  have := hR.source.1
  have hPm : Pm.ncard = H.genus := by
    rw [← hR.asymptotic.1.1.ncard_image, hR.asymptotic.1.2, CurveProjection.ncard_generator]
  obtain ⟨W, hW, Φ, hΦc, hΦ⟩ :=
    M.exists_continuousOn_tautological hv hbd hPm hp hp' hδ hc hη₀
  have h := M.eventually_eq_of_tautological hv hbd hV hR hEl hsep hp hp' hδ hc hη₀ hu
  rw [nhds_prod_eq] at h
  obtain ⟨pN, hN, pO, hO, hNO⟩ := eventually_prod_iff.1 h
  rw [nhds_prod_eq] at hO
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hO
  let O := ({z | A z} ∩ {z | B z}) ∩ W
  have hO' : O ∈ 𝓝 ((0 : M.data.Parameter), η₀) := inter_mem (inter_mem hA hB) hW
  have hinj : ∀ K ∈ {K | pN K}, InjOn Φ {z ∈ O |
      z.2 ∈ (M.cover.system hv (M.isFrame hbd hv)).sections p ∧
        M.SolvesPathEquations hv hbd (Subtype.val K) z} := fun K hK z hz z' hz' he => by
    have hAz : A z := hz.1.1.1
    have hBz : B z' := hz'.1.1.2
    have hw' := hΦ z' hz'.1.2
    rw [← he] at hw'
    exact hNO hK (hAB hAz hBz) (Φ z) hz.2.1 hz'.2.1 hz.2.2 hz'.2.2 (hΦ z hz.1.2) hw'
  exact ⟨{K | pN K}, hN, O, hO', Φ, fun z hz => hΦ z hz.2, hΦc.mono inter_subset_right, hinj⟩

end CurveModel

end BorderedFloer.Strips
