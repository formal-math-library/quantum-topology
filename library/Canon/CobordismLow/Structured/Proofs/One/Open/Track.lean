import Canon.CobordismLow.DimensionOne.Proofs.Open.Constancy

/-!
# Contracting the members of an open family along its framing

In a family without compact pieces every component of a member is an arc, met by one of finitely
many sections of crossings. Moving each point back along the flow of the framing to such a section
contracts all components at once, continuously in the parameter.

## Main results

* `CobordismLow.DimensionOne.IsTangentField.exists_track`: the contraction onto one section.
* `CobordismLow.DimensionOne.exists_isCrossing_mem_component`: every component has a crossing.
* `CobordismLow.DimensionOne.exists_track`: the contraction of all components of an open family.
-/

open Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

section Field

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [MetricSpace P] {S : Set (E × P)} {v : E × P → E}

/-- The opposite of a tangent field is a tangent field. -/
theorem IsTangentField.neg (hv : IsTangentField S v) : IsTangentField S (-v) where
  submanifold := hv.submanifold
  continuousOn := hv.continuousOn.neg
  mem_tangent q hq := Submodule.neg_mem _ (hv.mem_tangent q hq)
  ne_zero q hq := neg_ne_zero.2 (hv.ne_zero q hq)

omit [FiniteDimensional ℝ E] [MetricSpace P] in
/-- A path of the opposite field is a path of the field run backwards. -/
theorem IsFlowPath.reverse {s : P} {γ : ℝ → E} {X : Set ℝ}
    (h : IsFlowPath S (-v) s γ X) :
    IsFlowPath S v s (fun x ↦ γ (-x)) ((fun x ↦ -x) ⁻¹' X) := fun x hx ↦
  ⟨(h (-x) hx).1, by
    simpa [Function.comp_def] using (h (-x) hx).2.scomp x
      (hasDerivWithinAt_id x ((fun x ↦ -x) ⁻¹' X)).neg (mapsTo_preimage _ X)⟩

omit [FiniteDimensional ℝ E] [MetricSpace P] in
/-- A path run backwards is a path of the opposite field. -/
theorem IsFlowPath.reverse' {s : P} {γ : ℝ → E} {X : Set ℝ}
    (h : IsFlowPath S v s γ X) :
    IsFlowPath S (-v) s (fun x ↦ γ (-x)) ((fun x ↦ -x) ⁻¹' X) :=
  IsFlowPath.reverse (v := -v) (by rwa [neg_neg])

/-- A path on a segment around zero which starts on a section is followed from the nearby values
of the section, in both directions. -/
theorem IsTangentField.exists_follow_section (hv : IsTangentField S v) (a : C(P, E))
    (ha : ∀ s, (a s, s) ∈ S) {s₀ : P} {γ : ℝ → E} {c d : ℝ} (hc : c ≤ 0) (hd : 0 ≤ d)
    (hγ : IsFlowPath S v s₀ γ (Icc c d)) (h0 : γ 0 = a s₀) :
    ∃ (V : Set P) (Γ : ℝ × P → E), IsOpen V ∧ s₀ ∈ V ∧ ContinuousOn Γ (Icc c d ×ˢ V) ∧
      ∀ s ∈ V, Γ (0, s) = a s ∧ IsFlowPath S v s (fun x ↦ Γ (x, s)) (Icc c d) := by
  obtain ⟨V₁, Γ₁, hV₁, hp₁, hΓ₁, hpath₁, -⟩ :=
    hv.exists_follow hd (hγ.mono (Icc_subset_Icc hc le_rfl))
  obtain ⟨V₂, Γ₂, hV₂, hp₂, hΓ₂, hpath₂, -⟩ := hv.neg.exists_follow (neg_nonneg.2 hc)
    (hγ.reverse'.mono (show Icc 0 (-c) ⊆ (fun x ↦ -x) ⁻¹' Icc c d from fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩))
  have hsec : Continuous fun s ↦ (a s, s) := a.continuous.prodMk continuous_id
  let Γ : ℝ × P → E := fun z ↦
    if 0 ≤ z.1 then Γ₁ (z.1, (a z.2, z.2)) else Γ₂ (-z.1, (a z.2, z.2))
  set V := (fun s ↦ (a s, s)) ⁻¹' (V₁ ∩ V₂)
  have hmem : ∀ s ∈ V, (a s, s) ∈ V₁ ∩ S ∧ (a s, s) ∈ V₂ ∩ S := fun s hs ↦
    ⟨⟨hs.1, ha s⟩, hs.2, ha s⟩
  have hright : ∀ s, EqOn (fun x ↦ Γ (x, s)) (fun x ↦ Γ₁ (x, (a s, s))) (Icc 0 d) :=
    fun s x hx ↦ if_pos hx.1
  have hleft : ∀ s ∈ V, EqOn (fun x ↦ Γ (x, s)) (fun x ↦ Γ₂ (-x, (a s, s))) (Icc c 0) := by
    intro s hs x hx
    rcases hx.2.eq_or_lt with rfl | hlt
    · simp [Γ, (hpath₁ _ (hmem s hs).1).1, (hpath₂ _ (hmem s hs).2).1]
    · simp [Γ, not_le.2 hlt]
  refine ⟨V, Γ, (hV₁.inter hV₂).preimage hsec, ⟨?_, ?_⟩, ?_, fun s hs ↦ ⟨?_, ?_⟩⟩
  · rwa [h0] at hp₁
  · simpa [h0] using hp₂
  · refine ContinuousOn.if (p := fun z : ℝ × P ↦ 0 ≤ z.1) ?_ ?_ ?_
    · rintro z ⟨hz, hzf⟩
      have hz0 : (0 : ℝ) = z.1 :=
        frontier_le_subset_eq (f := fun _ ↦ (0 : ℝ)) (g := fun z : ℝ × P ↦ z.1)
          continuous_const continuous_fst hzf
      rw [← hz0, neg_zero, (hpath₁ _ (hmem z.2 hz.2).1).1, (hpath₂ _ (hmem z.2 hz.2).2).1]
    · refine hΓ₁.comp (continuous_fst.prodMk (hsec.comp continuous_snd)).continuousOn fun z hz ↦ ?_
      rw [closure_eq_iff_isClosed.2 (isClosed_le continuous_const continuous_fst)] at hz
      exact ⟨⟨hz.2, hz.1.1.2⟩, (hmem z.2 hz.1.2).1⟩
    · refine hΓ₂.comp (continuous_fst.neg.prodMk (hsec.comp continuous_snd)).continuousOn
        fun z hz ↦ ?_
      have hz' : z.1 ≤ 0 := by
        have : closure {z : ℝ × P | ¬ 0 ≤ z.1} ⊆ {z | z.1 ≤ 0} :=
          closure_minimal (fun z hz ↦ (lt_of_not_ge hz).le)
            (isClosed_le continuous_fst continuous_const)
        exact this hz.2
      exact ⟨⟨neg_nonneg.2 hz', neg_le_neg hz.1.1.1⟩, (hmem z.2 hz.1.2).2⟩
  · simp [Γ, (hpath₁ _ (hmem s hs).1).1]
  · refine IsFlowPath.union_Icc hc hd ?_ ((hpath₁ _ (hmem s hs).1).2.congr (hright s))
    refine ((hpath₂ _ (hmem s hs).2).2.reverse.mono ?_).congr (hleft s hs)
    exact fun x hx ↦ ⟨neg_nonneg.2 hx.2, neg_le_neg hx.1⟩

/-- A choice of maximal paths of the field from a section: on open intervals around zero, from the
values of the section, containing all other paths through their points. -/
structure IsMaximalFlow (S : Set (E × P)) (v : E × P → E) (a : P → E) (I : P → Set ℝ)
    (γ : P → ℝ → E) : Prop where
  /-- The times are open. -/
  isOpen : ∀ s, IsOpen (I s)
  /-- They form intervals. -/
  isPreconnected : ∀ s, IsPreconnected (I s)
  /-- They contain zero. -/
  zero_mem : ∀ s, (0 : ℝ) ∈ I s
  /-- The paths start at the section. -/
  apply_zero : ∀ s, γ s 0 = a s
  /-- They are paths of the field. -/
  isFlowPath : ∀ s, IsFlowPath S v s (γ s) (I s)
  /-- They are maximal. -/
  maximal : ∀ s (J : Set ℝ) (η : ℝ → E), IsOpen J → IsPreconnected J → IsFlowPath S v s η J →
    ∀ t ∈ I s, t ∈ J → η t = γ s t → J ⊆ I s ∧ EqOn η (γ s) J

namespace IsMaximalFlow

variable {a : C(P, E)} {I : P → Set ℝ} {γ : P → ℝ → E} (hF : IsMaximalFlow S v a I γ)
  (hv : IsTangentField S v) (ha : ∀ s, (a s, s) ∈ S)
include hF hv ha

/-- The maximal paths from a section depend continuously on their starting points. -/
theorem continuousAt {z : ℝ × P} (hz : z.1 ∈ I z.2) :
    {w : ℝ × P | w.1 ∈ I w.2} ∈ 𝓝 z ∧ ContinuousAt (fun w : ℝ × P ↦ γ w.2 w.1) z := by
  obtain ⟨hI, hIc, h0, hγ0, hγ, hmax⟩ := hF
  obtain ⟨t, s₀⟩ := z
  rename' hz => ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hI s₀) _ (h0 s₀)
  obtain ⟨η, hη, hball'⟩ := Metric.isOpen_iff.1 (hI s₀) t ht
  set c := min (-(ε / 2)) (t - η / 2)
  set d := max (ε / 2) (t + η / 2)
  have hcI : c ∈ I s₀ := by
    rcases min_choice (-(ε / 2)) (t - η / 2) with e | e <;> simp only [c, e]
    · exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    · exact hball' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hdI : d ∈ I s₀ := by
    rcases max_choice (ε / 2) (t + η / 2) with e | e <;> simp only [d, e]
    · exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    · exact hball' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hc0 : c < 0 := (min_le_left _ _).trans_lt (by linarith)
  have hd0 : 0 < d := (show (0 : ℝ) < ε / 2 by linarith).trans_le (le_max_left _ _)
  have htcd : t ∈ Ioo c d :=
    ⟨(min_le_right _ _).trans_lt (by linarith),
      (show t < t + η / 2 by linarith).trans_le (le_max_right _ _)⟩
  obtain ⟨V, Γ, hV, hsV, hΓ, hpath⟩ := hv.exists_follow_section a ha hc0.le hd0.le
    ((hγ s₀).mono ((hIc s₀).ordConnected.out hcI hdI)) (hγ0 s₀)
  have hin : ∀ s ∈ V, Ioo c d ⊆ I s ∧ EqOn (fun x ↦ Γ (x, s)) (γ s) (Ioo c d) := fun s hs ↦
    hmax s _ _ isOpen_Ioo isPreconnected_Ioo ((hpath s hs).2.mono Ioo_subset_Icc_self) 0 (h0 s)
      ⟨hc0, hd0⟩ ((hpath s hs).1.trans (hγ0 s).symm)
  have hnhds : Ioo c d ×ˢ V ∈ 𝓝 (t, s₀) := (isOpen_Ioo.prod hV).mem_nhds ⟨htcd, hsV⟩
  refine ⟨mem_of_superset hnhds fun z hz ↦ (hin z.2 hz.2).1 hz.1, ?_⟩
  exact ((hΓ.mono (prod_mono Ioo_subset_Icc_self le_rfl)).congr
    fun z hz ↦ ((hin z.2 hz.2).2 hz.1).symm).continuousAt hnhds

/-- In members without compact piece the maximal paths from a section parametrise their components
injectively. -/
theorem image_eq_and_injOn
    (hopen : ∀ s, ∀ U : Set E, IsOpen U → IsCompact (U ∩ {y | (y, s) ∈ S}) →
      U ∩ {y | (y, s) ∈ S} = ∅) (s : P) :
    γ s '' I s = connectedComponentIn {e | (e, s) ∈ S} (a s) ∧ InjOn (γ s) (I s) := by
  obtain ⟨hI, hIc, h0, hγ0, hγ, hmax⟩ := hF
  obtain ⟨J, η, hJ, hJc, hJ0, hη0, hη, himg, ⟨U, hU, hUA⟩, -, hd⟩ :=
    hv.exists_componentPath (ha s)
  obtain ⟨hJI, heq⟩ := hmax s J η hJ hJc hη 0 (h0 s) hJ0 (hη0.trans (hγ0 s).symm)
  obtain ⟨hinj, hprop⟩ := hd.resolve_left fun hc ↦ by
    have h := hopen s U hU (hUA ▸ hc)
    rw [hUA] at h
    exact h.subset (show a s ∈ η '' J from ⟨0, hJ0, hη0⟩)
  -- the two paths have the same times, as the times of a compact part of the path are compact
  have hIJ : I s ⊆ J := fun x hx ↦ by
    have hsub : uIcc 0 x ⊆ I s := (hIc s).ordConnected.uIcc_subset (h0 s) hx
    have hK : IsCompact (J ∩ η ⁻¹' (γ s '' uIcc 0 x)) := hprop _
      (by rintro _ ⟨y, hy, rfl⟩; exact (hγ s y (hsub hy)).1)
      (isCompact_uIcc.image_of_continuousOn ((hγ s).continuousOn.mono hsub))
    by_contra hxJ
    obtain ⟨y, hy, hyJ, hyK⟩ := isPreconnected_uIcc J (J ∩ η ⁻¹' (γ s '' uIcc 0 x))ᶜ hJ
      hK.isClosed.isOpen_compl
      (fun y hy ↦ (em (y ∈ J)).imp id fun h hK ↦ h hK.1)
      ⟨0, left_mem_uIcc, hJ0⟩ ⟨x, right_mem_uIcc, fun h ↦ hxJ h.1⟩
    exact hyK ⟨hyJ, y, hy, (heq hyJ).symm⟩
  obtain rfl : J = I s := hJI.antisymm hIJ
  exact ⟨(image_congr fun x hx ↦ (heq hx).symm).trans himg,
    fun x hx y hy e ↦ hinj hx hy ((heq hx).trans (e.trans (heq hy).symm))⟩

/-- The flow time from the section is continuous near each point of the components. -/
theorem exists_nhds_flowTime
    (hopen : ∀ s, ∀ U : Set E, IsOpen U → IsCompact (U ∩ {y | (y, s) ∈ S}) →
      U ∩ {y | (y, s) ∈ S} = ∅) {u : E × P → ℝ}
    (hu : ∀ q ∈ {q ∈ S | q.1 ∈ connectedComponentIn {e | (e, q.2) ∈ S} (a q.2)},
      u q ∈ I q.2 ∧ γ q.2 (u q) = q.1) {q₀ : E × P}
    (hq₀ : q₀ ∈ {q ∈ S | q.1 ∈ connectedComponentIn {e | (e, q.2) ∈ S} (a q.2)}) :
    ∃ W, IsOpen W ∧ q₀ ∈ W ∧
      W ∩ S ⊆ {q ∈ S | q.1 ∈ connectedComponentIn {e | (e, q.2) ∈ S} (a q.2)} ∧
      ContinuousWithinAt u
        {q ∈ S | q.1 ∈ connectedComponentIn {e | (e, q.2) ∈ S} (a q.2)} q₀ := by
  have hΦloc := fun (z : ℝ × P) (hz : z.1 ∈ I z.2) ↦ hF.continuousAt hv ha hz
  have hcomp := hF.image_eq_and_injOn hv ha hopen
  obtain ⟨hI, hIc, h0, hγ0, hγ, hmax⟩ := hF
  set C : Set (E × P) := {q ∈ S | q.1 ∈ connectedComponentIn {e | (e, q.2) ∈ S} (a q.2)}
  let Φ : ℝ × P → E := fun z ↦ γ z.2 z.1
  obtain ⟨e₀, s₀⟩ := q₀
  obtain ⟨ht₀, he₀⟩ := hu _ hq₀
  set t₀ := u (e₀, s₀)
  replace he₀ : γ s₀ t₀ = e₀ := he₀
  obtain ⟨W, δ, τ, F, hW, hqW, hδ, hτ, -, hF, hpairs, -⟩ := hv.exists_flowBox hq₀.1
  obtain ⟨hDn, hΦc⟩ := hΦloc (t₀, s₀) ht₀
  have hbase : ContinuousAt (fun s ↦ (Φ (t₀, s), s)) s₀ :=
    (hΦc.comp (x := s₀) (Continuous.prodMk_right t₀).continuousAt).prodMk continuousAt_id
  have hev : ∀ᶠ s in 𝓝 s₀, (Φ (t₀, s), s) ∈ W ∧ t₀ ∈ I s :=
    (hbase.eventually (hW.mem_nhds (show (γ s₀ t₀, s₀) ∈ W by rwa [he₀]))).and
      ((Continuous.prodMk_right t₀).continuousAt.eventually hDn)
  obtain ⟨V, hVsub, hV, hsV⟩ := mem_nhds_iff.1 hev
  have key : ∀ q ∈ W ∩ univ ×ˢ V, q ∈ S →
      q ∈ C ∧ u q = t₀ + (τ q - τ (Φ (t₀, q.2), q.2)) := by
    rintro ⟨e, s⟩ ⟨heW, -, hsV'⟩ heS
    obtain ⟨hΦW, htI⟩ := hVsub hsV'
    have hΦS : (Φ (t₀, s), s) ∈ W ∩ S := ⟨hΦW, (hγ s t₀ htI).1⟩
    obtain ⟨hlt, hval⟩ := hpairs _ hΦS (e, s) ⟨heW, heS⟩ rfl
    set dt := τ (e, s) - τ (Φ (t₀, s), s)
    obtain ⟨h₀, hpath⟩ := hF _ hΦS
    obtain ⟨hsub, heq⟩ := hmax s ((fun x ↦ x + -t₀) ⁻¹' Ioo (-δ) δ)
      (fun x ↦ F (x + -t₀, (Φ (t₀, s), s))) (isOpen_Ioo.preimage (continuous_add_const _))
      (ordConnected_Ioo.preimage_mono (monotone_id.add_const (-t₀))).isPreconnected
      (hpath.comp_add (-t₀)) t₀ htI (by simp [hδ]) (by simpa using h₀)
    have hmem : t₀ + dt ∈ (fun x ↦ x + -t₀) ⁻¹' Ioo (-δ) δ := by
      simpa [add_comm t₀ dt] using abs_lt.1 hlt
    have hγe : γ s (t₀ + dt) = e := (heq hmem).symm.trans (by simpa [add_comm t₀ dt] using hval)
    have heC : (e, s) ∈ C := ⟨heS, (hcomp s).1 ▸ ⟨_, hsub hmem, hγe⟩⟩
    exact ⟨heC, (hcomp s).2 (hu _ heC).1 (hsub hmem) ((hu _ heC).2.trans hγe.symm)⟩
  have hq : (e₀, s₀) ∈ W ∩ univ ×ˢ V := ⟨hqW, trivial, hsV⟩
  refine ⟨W ∩ univ ×ˢ V, hW.inter (isOpen_univ.prod hV), hq,
    fun q h ↦ (key q h.1 h.2).1, ?_⟩
  have hnear : ContinuousAt (fun q : E × P ↦ t₀ + (τ q - τ (Φ (t₀, q.2), q.2))) (e₀, s₀) :=
    continuousAt_const.add ((hτ.continuousAt (hW.mem_nhds hqW)).sub
      ((hτ.continuousAt (hW.mem_nhds (show (γ s₀ t₀, s₀) ∈ W by rwa [he₀]))).comp
        (f := fun q : E × P ↦ (Φ (t₀, q.2), q.2))
        (hbase.comp (x := ((e₀, s₀) : E × P)) continuousAt_snd)))
  exact hnear.continuousWithinAt.congr_of_eventuallyEq
    (eventually_of_mem (inter_mem_nhdsWithin C ((hW.inter (isOpen_univ.prod hV)).mem_nhds hq))
      fun q hq ↦ (key q hq.2 hq.1.1).2) (key _ hq hq₀.1).2

end IsMaximalFlow

/-- In members without compact piece the components through a section contract onto it along the
field, continuously in the parameter. -/
theorem IsTangentField.exists_track (hv : IsTangentField S v)
    (hopen : ∀ s, ∀ U : Set E, IsOpen U → IsCompact (U ∩ {y | (y, s) ∈ S}) →
      U ∩ {y | (y, s) ∈ S} = ∅)
    (a : C(P, E)) (ha : ∀ s, (a s, s) ∈ S) :
    ∃ (U : Set (E × P)) (H : ℝ × (E × P) → E), IsOpen U ∧
      U ∩ S = {q ∈ S | q.1 ∈ connectedComponentIn {e | (e, q.2) ∈ S} (a q.2)} ∧
      ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ (U ∩ S)) ∧
      ∀ q ∈ U ∩ S, H (0, q) = q.1 ∧ H (1, q) = a q.2 ∧
        ∀ r ∈ Icc (0 : ℝ) 1, (H (r, q), q.2) ∈ S ∧ (H (r, q) = q.1 ∨
          ∃ γ c d, c < d ∧ IsFlowPath S v q.2 γ (Icc c d) ∧
            ((γ c = q.1 ∧ γ d = H (r, q)) ∨ (γ c = H (r, q) ∧ γ d = q.1))) := by
  classical
  have hmaximal := fun s ↦ hv.exists_maximalPath (ha s)
  choose I γ hI hIc h0 hγ0 hγ hmax using hmaximal
  have hFlow : IsMaximalFlow S v a I γ := ⟨hI, hIc, h0, hγ0, hγ, hmax⟩
  let Φ : ℝ × P → E := fun z ↦ γ z.2 z.1
  have hΦ : ContinuousOn Φ {z | z.1 ∈ I z.2} := fun z hz ↦
    (hFlow.continuousAt hv ha hz).2.continuousWithinAt
  -- the flow time from the section
  let u : E × P → ℝ := fun q ↦ Function.invFunOn (γ q.2) (I q.2) q.1
  let C : Set (E × P) := {q ∈ S | q.1 ∈ connectedComponentIn {e | (e, q.2) ∈ S} (a q.2)}
  have hu : ∀ q ∈ C, u q ∈ I q.2 ∧ γ q.2 (u q) = q.1 := fun q hq ↦
    have hq' : q.1 ∈ γ q.2 '' I q.2 := (hFlow.image_eq_and_injOn hv ha hopen q.2).1 ▸ hq.2
    ⟨Function.invFunOn_mem hq', Function.invFunOn_eq hq'⟩
  have huloc : ∀ q₀ ∈ C, ∃ W, IsOpen W ∧ q₀ ∈ W ∧ W ∩ S ⊆ C ∧ ContinuousWithinAt u C q₀ :=
    fun _ hq₀ ↦ hFlow.exists_nhds_flowTime hv ha hopen hu hq₀
  choose W hW hqW hWC huc using huloc
  set U : Set (E × P) := ⋃ q, ⋃ h : q ∈ C, W q h
  have hUC : U ∩ S = C := Subset.antisymm
    (fun q ⟨hq, hqS⟩ ↦ by
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
      exact hWC p hp ⟨hqp, hqS⟩)
    fun q hq ↦ ⟨mem_iUnion₂.2 ⟨q, hq, hqW q hq⟩, hq.1⟩
  have hmul : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ C, (1 - r) * u q ∈ I q.2 := fun r hr q hq ↦
    (hIc q.2).ordConnected.uIcc_subset (h0 q.2) (hu q hq).1 (by
      rcases le_total 0 (u q) with h | h
      · rw [uIcc_of_le h]
        exact ⟨mul_nonneg (by linarith [hr.2]) h, by nlinarith [hr.1]⟩
      · rw [uIcc_of_ge h]
        exact ⟨by nlinarith [hr.1], mul_nonpos_of_nonneg_of_nonpos (by linarith [hr.2]) h⟩)
  refine ⟨U, fun z ↦ Φ ((1 - z.1) * u z.2, z.2.2),
    isOpen_iUnion fun q ↦ isOpen_iUnion fun h ↦ hW q h, hUC, ?_, fun q hq ↦ ?_⟩
  · rw [hUC]
    refine hΦ.comp ?_ fun z hz ↦ hmul _ hz.1 _ hz.2
    exact ((continuousOn_const.sub continuousOn_fst).mul
      (ContinuousOn.comp (fun q hq ↦ huc q hq) continuousOn_snd fun z hz ↦ hz.2)).prodMk
        (continuous_snd.comp continuous_snd).continuousOn
  have hqC : q ∈ C := hUC ▸ hq
  obtain ⟨huI, huγ⟩ := hu q hqC
  refine ⟨by simpa [Φ] using huγ, by simpa [Φ] using hγ0 q.2, fun r hr ↦ ?_⟩
  have hrI := hmul r hr q hqC
  refine ⟨(hγ q.2 _ hrI).1, ?_⟩
  rcases lt_trichotomy ((1 - r) * u q) (u q) with hlt | he | hlt
  · exact Or.inr ⟨γ q.2, _, _, hlt, (hγ q.2).mono ((hIc q.2).ordConnected.out hrI huI),
      Or.inr ⟨rfl, huγ⟩⟩
  · exact Or.inl ((congrArg (γ q.2) he).trans huγ)
  · exact Or.inr ⟨γ q.2, _, _, hlt, (hγ q.2).mono ((hIc q.2).ordConnected.out huI hrI),
      Or.inl ⟨huγ, rfl⟩⟩

end Field

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {σ : BordismFamily 1 m k a.len}
  {φ : Framing σ.total} {s : Canon.TopologicalSimplex a.len}

/-- Points of a member are in one component exactly when they are equal or the framing flows from
one to the other. -/
theorem mem_connectedComponentIn_iff_flows (hσ : HasNoCompactPiece σ) (φ : Framing σ.total)
    {e e' : Canon.Bordism.Ambient 1} (he : e ∈ memberAt σ s) :
    e' ∈ connectedComponentIn (memberAt σ s) e ↔
      e = e' ∨ Flows φ s e e' ∨ Flows φ s e' e := by
  have hsub : ∀ {x y}, Flows φ s x y →
      y ∈ connectedComponentIn (memberAt σ s) x ∧ x ∈ connectedComponentIn (memberAt σ s) y := by
    rintro x y ⟨γ, c, d, hcd, hγ, rfl, rfl⟩
    have h := fun z (hz : z ∈ Icc c d) ↦ (isPreconnected_Icc.image γ hγ.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem γ hz)
        (show γ '' Icc c d ⊆ memberAt σ s by rintro _ ⟨w, hw, rfl⟩; exact hγ.mem hw)
    exact ⟨h c (left_mem_Icc.2 hcd.le) ⟨d, right_mem_Icc.2 hcd.le, rfl⟩,
      h d (right_mem_Icc.2 hcd.le) ⟨c, left_mem_Icc.2 hcd.le, rfl⟩⟩
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨I, γ, hI, hIc, h0, hγ0, hγ, himg, -, -, -⟩ := exists_arc φ hσ he
    obtain ⟨z, hz, rfl⟩ := himg.symm.subset h
    rcases lt_trichotomy z 0 with hlt | rfl | hlt
    · exact Or.inr (Or.inr
        ⟨γ, z, 0, hlt, hγ.mono (hIc.ordConnected.out hz h0), rfl, hγ0⟩)
    · exact Or.inl hγ0.symm
    · exact Or.inr (Or.inl
        ⟨γ, 0, z, hlt, hγ.mono (hIc.ordConnected.out h0 hz), hγ0, rfl⟩)
  · rintro (rfl | h | h)
    · exact mem_connectedComponentIn he
    · exact (hsub h).1
    · exact (hsub h).2

/-- Every component of a member without compact piece has a crossing. -/
theorem exists_isCrossing_mem_component (hσ : HasNoCompactPiece σ) (φ : Framing σ.total)
    {e : Canon.Bordism.Ambient 1} (he : e ∈ memberAt σ s) :
    ∃ q, IsCrossing σ φ s q ∧
      (crossingPos σ s q).1 ∈ connectedComponentIn (memberAt σ s) e := by
  obtain ⟨C, x₀, hC, hx₀⟩ := exists_isMemberCurve (φ := φ) hσ he
  obtain ⟨I, γ, hI, hIc, h0, hγ0, hγ, himg, -, -, hprop⟩ := exists_arc φ hσ he
  set lo := (σ.intervals 0).midTime 0 s
  set hi := (σ.intervals 0).midTime (Fin.last (k 0)) s
  have hlo := (σ.intervals 0).midTime_mem_Ioo 0 s
  have hhi := (σ.intervals 0).midTime_mem_Ioo (Fin.last (k 0)) s
  have hle : lo ≤ hi := (σ.intervals 0).monotone_midTime s (Fin.zero_le _)
  -- the component reaches the times between the outer centres, and leaves them
  obtain ⟨z, hz, hzt⟩ := exists_time_mem_Icc φ hI hIc ⟨0, h0⟩ hγ hprop hlo.1 hlo.2.le hle
    hhi.1.le hhi.2
  have hcomp : ∀ w, C w ∈ connectedComponentIn (memberAt σ s) e := fun w ↦ by
    rw [mem_connectedComponentIn_iff_flows hσ φ he, ← hx₀]
    rcases lt_trichotomy x₀ w with h | rfl | h
    exacts [Or.inr (Or.inl (hC.flows h)), Or.inl rfl, Or.inr (Or.inr (hC.flows h))]
  obtain ⟨x, hx⟩ : ∃ x, C x = γ z := by
    rcases (mem_connectedComponentIn_iff_flows hσ φ he).1 (himg.subset ⟨z, hz, rfl⟩) with h | h | h
    · exact ⟨x₀, hx₀.trans h⟩
    · obtain ⟨y, -, hy⟩ := hC.exists_of_flows_left (hx₀.symm ▸ h)
      exact ⟨y, hy⟩
    · obtain ⟨y, -, hy⟩ := hC.exists_of_flows_right (hx₀.symm ▸ h)
      exact ⟨y, hy⟩
  have hxt : (C x).2 0 ∈ Icc lo hi := hx ▸ hzt
  obtain ⟨y, hxy, hy⟩ := hC.isTimeCurve.exists_gt_notMem hlo.1 hhi.2 x
  obtain ⟨w, j, hw⟩ : ∃ w j, (C w).2 0 = (σ.intervals 0).midTime j s := by
    rcases hy with hy | hy
    · obtain ⟨w, -, hw⟩ := intermediate_value_Icc' hxy.le hC.isTimeCurve.continuous.continuousOn
        (show lo ∈ Icc ((C y).2 0) ((C x).2 0) from ⟨hy.le, hxt.1⟩)
      exact ⟨w, 0, hw⟩
    · obtain ⟨w, -, hw⟩ := intermediate_value_Icc hxy.le hC.isTimeCurve.continuous.continuousOn
        (show hi ∈ Icc ((C x).2 0) ((C y).2 0) from ⟨hxt.2, hy.le⟩)
      exact ⟨w, _, hw⟩
  obtain ⟨r, hr, -, hCr⟩ := hC.exists_crossing w j hw
  exact ⟨r, hr, hCr ▸ hcomp w⟩

/-- Whether two crossings carried to a parameter lie in one component does not depend on the
parameter. -/
theorem mem_component_transportPt_iff (hσ : HasNoCompactPiece σ)
    {p q : Lists.Pt (k 0)} (hp : IsCrossing σ φ s p) (hq : IsCrossing σ φ s q)
    (t : Canon.TopologicalSimplex a.len) :
    (crossingPos σ t (transportPt σ φ s t q)).1 ∈
        connectedComponentIn (memberAt σ t) (crossingPos σ t (transportPt σ φ s t p)).1 ↔
      (crossingPos σ s q).1 ∈ connectedComponentIn (memberAt σ s) (crossingPos σ s p).1 := by
  have key : ∀ {u p q}, IsCrossing σ φ u p → IsCrossing σ φ u q →
      ((crossingPos σ u q).1 ∈ connectedComponentIn (memberAt σ u) (crossingPos σ u p).1 ↔
        p = q ∨ Before σ φ u p q ∨ Before σ φ u q p) := by
    intro u p q hp hq
    have hpm : (crossingPos σ u p).1 ∈ memberAt σ u := hp.1
    rw [mem_connectedComponentIn_iff_flows hσ φ hpm]
    constructor
    · rintro (h | h | h)
      · obtain ⟨C, x, hC, hx⟩ := exists_isMemberCurve (φ := φ) hσ hpm
        exact hC.comparable hp hq hx (hx.trans h)
      · exact Or.inr (Or.inl ⟨hp, hq, Or.inl h⟩)
      · exact Or.inr (Or.inr ⟨hq, hp, Or.inl h⟩)
    · rintro (rfl | ⟨-, -, h | ⟨h, -⟩⟩ | ⟨-, -, h | ⟨h, -⟩⟩)
      exacts [Or.inl rfl, Or.inr (Or.inl h), Or.inl (congrArg Prod.fst h), Or.inr (Or.inr h),
        Or.inl (congrArg Prod.fst h).symm]
  rw [key hp.transportPt hq.transportPt, key hp hq, before_transportPt_iff hσ t hp hq,
    before_transportPt_iff hσ t hq hp]
  refine or_congr ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩ Iff.rfl
  have := congrArg (transportPt σ φ t s) h
  rwa [hp.transportPt_trans, hq.transportPt_trans, transportPt_self, transportPt_self] at this

/-- The components of a family without compact pieces which meet a section of crossings contract
onto it along the framing. -/
theorem exists_track_section (hσ : HasNoCompactPiece σ) (φ : Framing σ.total)
    (c : C(Canon.TopologicalSimplex a.len, Point 1 a.len))
    (hc : ∀ t, c t ∈ σ.total) (hc' : ∀ t, (c t).2 = t) :
    ∃ (W : Set σ.total) (H : unitInterval × σ.total → σ.total), IsOpen W ∧
      (∀ p : σ.total, p ∈ W ↔
        p.1.1 ∈ connectedComponentIn (memberAt σ p.1.2) (c p.1.2).1) ∧
      ContinuousOn H (univ ×ˢ W) ∧
      ∀ r, ∀ p ∈ W, (H (r, p)).1.2 = p.1.2 ∧ H (0, p) = p ∧ (H (1, p)).1 = c p.1.2 ∧
        ((H (r, p)).1.1 = p.1.1 ∨ Flows φ p.1.2 p.1.1 (H (r, p)).1.1 ∨
          Flows φ p.1.2 (H (r, p)).1.1 p.1.1) := by
  classical
  obtain ⟨N, hN, hS⟩ := σ.isBordismFamily_total.exists_chart
  set MN : Canon.TopologicalSimplex a.len → Set ((Fin N → ℝ) × (Fin 1 → ℝ)) :=
    fun t ↦ {y | (y, t) ∈ inclPoint N ⁻¹' σ.total}
  have hincl : ∀ t y, y ∈ MN t ↔ inclLinear 1 N y ∈ memberAt σ t := fun t y ↦ by
    change inclPoint N (y, t) ∈ σ.total ↔ _
    rw [inclPoint_eq]
    rfl
  have hproj : ∀ t, ∀ e ∈ memberAt σ t, projLinear 1 N e ∈ MN t ∧
      inclLinear 1 N (projLinear 1 N e) = e := fun t e he ↦
    ⟨mem_preimage_inclPoint_iff hN (show (e, t) ∈ σ.total from he),
      inclLinear_projLinear_of_mem hN (show (e, t) ∈ σ.total from he)⟩
  have hopen : ∀ t, ∀ U : Set ((Fin N → ℝ) × (Fin 1 → ℝ)), IsOpen U → IsCompact (U ∩ MN t) →
      U ∩ MN t = ∅ := fun t U hU hK ↦ by
    have heq : projLinear 1 N ⁻¹' U ∩ memberAt σ t = inclLinear 1 N '' (U ∩ MN t) := by
      refine Subset.antisymm (fun e he ↦ ⟨_, ⟨he.1, (hproj t e he.2).1⟩, (hproj t e he.2).2⟩) ?_
      rintro _ ⟨y, ⟨hyU, hy⟩, rfl⟩
      exact ⟨show projLinear 1 N (inclLinear 1 N y) ∈ U by rwa [projLinear_inclLinear],
        (hincl t y).1 hy⟩
    have h := hσ t _ (hU.preimage (projLinear 1 N).continuous)
      (by rw [heq]; exact hK.image (inclLinear 1 N).continuous)
    rw [heq, image_eq_empty] at h
    exact h
  have hcm : ∀ t, (c t).1 ∈ memberAt σ t := fun t ↦ by
    have := hc t
    rwa [← Prod.mk.eta (p := c t), hc'] at this
  obtain ⟨U, H₀, hU, hUS, hH, hval⟩ :=
    (isTangentField_coordField (φ := φ) hN hS).exists_track hopen
      ⟨fun t ↦ projLinear 1 N (c t).1,
        (projLinear 1 N).continuous.comp (continuous_fst.comp c.continuous)⟩
      fun t ↦ (hproj t _ (hcm t)).1
  -- components in coordinates are those of the members
  have hcomp : ∀ t, ∀ e ∈ memberAt σ t,
      (projLinear 1 N e ∈ connectedComponentIn (MN t) (projLinear 1 N (c t).1) ↔
        e ∈ connectedComponentIn (memberAt σ t) (c t).1) := fun t e he ↦ by
    constructor <;> intro h
    · rw [← (hproj t e he).2, ← (hproj t _ (hcm t)).2]
      exact (isPreconnected_connectedComponentIn.image _
        (inclLinear 1 N).continuous.continuousOn).subset_connectedComponentIn
          ⟨_, mem_connectedComponentIn (hproj t _ (hcm t)).1, rfl⟩
          (by rintro _ ⟨y, hy, rfl⟩; exact (hincl t y).1 (connectedComponentIn_subset _ _ hy))
          ⟨_, h, rfl⟩
    · exact (isPreconnected_connectedComponentIn.image _
        (projLinear 1 N).continuous.continuousOn).subset_connectedComponentIn
          ⟨_, mem_connectedComponentIn (hcm t), rfl⟩
          (by rintro _ ⟨y, hy, rfl⟩; exact (hproj t y (connectedComponentIn_subset _ _ hy)).1)
          ⟨_, h, rfl⟩
  let pr : σ.total → ((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex a.len :=
    fun p ↦ (projLinear 1 N p.1.1, p.1.2)
  have hpr : Continuous pr := ((projLinear 1 N).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hprS : ∀ p, pr p ∈ inclPoint N ⁻¹' σ.total := fun p ↦ (hproj _ _ p.2).1
  let H : unitInterval × σ.total → σ.total := fun z ↦
    if h : inclLinear 1 N (H₀ (z.1, pr z.2)) ∈ memberAt σ z.2.1.2 then
      ⟨(inclLinear 1 N (H₀ (z.1, pr z.2)), z.2.1.2), h⟩ else z.2
  have hWiff : ∀ p : σ.total, p ∈ pr ⁻¹' U ↔
      p.1.1 ∈ connectedComponentIn (memberAt σ p.1.2) (c p.1.2).1 := fun p ↦ by
    rw [← hcomp _ _ p.2]
    exact ⟨fun h ↦ (hUS.subset ⟨h, hprS p⟩).2, fun h ↦ (hUS.symm.subset ⟨hprS p, h⟩).1⟩
  have hH' : ∀ r : unitInterval, ∀ p ∈ pr ⁻¹' U,
      (H (r, p)).1 = (inclLinear 1 N (H₀ (r, pr p)), p.1.2) := fun r p hp ↦ by
    have hm := ((hval _ ⟨hp, hprS p⟩).2.2 r r.2).1
    exact congrArg Subtype.val (dif_pos ((hincl _ _).1 hm))
  refine ⟨pr ⁻¹' U, H, hU.preimage hpr, hWiff, ?_, fun r p hp ↦ ?_⟩
  · refine (IsInducing.subtypeVal).continuousOn_iff.2 ?_
    refine ContinuousOn.congr (f := fun z : unitInterval × σ.total ↦
      ((inclLinear 1 N (H₀ ((z.1 : ℝ), pr z.2)), z.2.1.2) : Point 1 a.len)) ?_
      fun z hz ↦ hH' z.1 z.2 hz.2
    exact ((inclLinear 1 N).continuous.comp_continuousOn (hH.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (hpr.comp continuous_snd)).continuousOn
      fun z hz ↦ ⟨z.1.2, hz.2, hprS z.2⟩)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).continuousOn
  obtain ⟨h₀, h₁, hr⟩ := hval _ ⟨hp, hprS p⟩
  simp only [ContinuousMap.coe_mk] at h₁
  have hback := (hproj _ _ p.2).2
  have hr0 : H (0, p) = p := by
    refine Subtype.ext ((hH' 0 p hp).trans (Prod.ext ?_ rfl))
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, h₀]
    exact hback
  refine ⟨(congrArg Prod.snd (hH' r p hp) :), hr0, (hH' 1 p hp).trans ?_, ?_⟩
  · refine Prod.ext ?_ (hc' _).symm
    change inclLinear 1 N (H₀ ((1 : unitInterval), pr p)) = (c p.1.2).1
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, h₁]
    exact (hproj _ _ (hcm _)).2
  · rw [show (H (r, p)).1.1 = inclLinear 1 N (H₀ (r, pr p)) from congrArg Prod.fst (hH' r p hp)]
    rcases (hr r r.2).2 with h | ⟨γ, c', d, hcd, hγ, h⟩
    · exact Or.inl ((congrArg (inclLinear 1 N) h).trans hback)
    · refine Or.inr (h.imp (fun h ↦ ⟨_, c', d, hcd, hγ.isFramingPath hN, ?_, ?_⟩)
        fun h ↦ ⟨_, c', d, hcd, hγ.isFramingPath hN, ?_, ?_⟩) <;> simp only [h.1, h.2]
      exacts [hback, hback]

/-- Near a point whose component contains a crossing, the crossing carried to the parameter lies in
the component of the nearby point. -/
theorem eventually_mem_component (hσ : HasNoCompactPiece σ) (φ : Framing σ.total) (p : σ.total)
    {q : Lists.Pt (k 0)} (hq : IsCrossing σ φ p.1.2 q)
    (h : (crossingPos σ p.1.2 q).1 ∈ connectedComponentIn (memberAt σ p.1.2) p.1.1) :
    ∀ᶠ r in 𝓝 p, (crossingPos σ r.1.2 (transportPt σ φ p.1.2 r.1.2 q)).1 ∈
      connectedComponentIn (memberAt σ r.1.2) r.1.1 := by
  obtain ⟨W, -, hW, hWiff, -⟩ := exists_track_section hσ φ
    ⟨fun t ↦ crossingPos σ t (transportPt σ φ p.1.2 t q), continuous_crossingPos_transportPt hq⟩
    (fun t ↦ hq.transportPt.1) fun t ↦ rfl
  refine eventually_of_mem (hW.mem_nhds ((hWiff p).2 ?_)) fun r hr ↦ ?_
  · simp only [ContinuousMap.coe_mk, transportPt_self]
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn p.2
  · have h' := (hWiff r).1 hr
    simp only [ContinuousMap.coe_mk] at h'
    rw [← connectedComponentIn_eq h']
    exact mem_connectedComponentIn hq.transportPt.1

/-- The members of an open framed family contract, component by component, along the framing and
continuously in the parameter: at the end all points of one component have one image. -/
theorem exists_track (hσ : HasNoCompactPiece σ) (φ : Framing σ.total) :
    ∃ G : C(unitInterval × σ.total, σ.total),
      (∀ z, (G z).1.2 = z.2.1.2) ∧ (∀ p, G (0, p) = p) ∧
      (∀ r p, (G (r, p)).1.1 = p.1.1 ∨ Flows φ p.1.2 p.1.1 (G (r, p)).1.1 ∨
        Flows φ p.1.2 (G (r, p)).1.1 p.1.1) ∧
      (∀ r p, (G (r, p)).1.1 ∈ connectedComponentIn (memberAt σ p.1.2) p.1.1) ∧
      ∀ p q : σ.total, p.1.2 = q.1.2 →
        q.1.1 ∈ connectedComponentIn (memberAt σ p.1.2) p.1.1 → G (1, p) = G (1, q) := by
  classical
  set s₀ : Canon.TopologicalSimplex a.len := stdSimplex.vertex 0
  set pts := (crossingPts σ φ s₀).toList
  have hpts : ∀ i : Fin pts.length, IsCrossing σ φ s₀ pts[i] := fun i ↦
    (mem_crossingPts σ φ s₀).1 (Finset.mem_toList.1 (List.getElem_mem _))
  let c : Fin pts.length → C(Canon.TopologicalSimplex a.len, Point 1 a.len) := fun i ↦
    ⟨fun t ↦ crossingPos σ t (transportPt σ φ s₀ t pts[i]),
      continuous_crossingPos_transportPt (hpts i)⟩
  choose W H hW hWiff hH hprop using fun i ↦
    exists_track_section hσ φ (c i) (fun t ↦ (hpts i).transportPt.1) fun t ↦ rfl
  have hcover : ∀ p : σ.total, ∃ i, p ∈ W i := fun p ↦ by
    obtain ⟨q, hq, hqc⟩ := exists_isCrossing_mem_component hσ φ p.2
    obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem (Finset.mem_toList.2
      ((mem_crossingPts σ φ s₀).2 hq.transportPt))
    refine ⟨⟨i, hi⟩, (hWiff _ p).2 ?_⟩
    have e : (crossingPos σ p.1.2 (transportPt σ φ s₀ p.1.2 pts[i])) = crossingPos σ p.1.2 q := by
      rw [hiq, hq.transportPt_trans, transportPt_self]
    change p.1.1 ∈ connectedComponentIn _ (crossingPos σ p.1.2 _).1
    rw [show pts[(⟨i, hi⟩ : Fin pts.length)] = pts[i] from rfl, e, ← connectedComponentIn_eq hqc]
    exact mem_connectedComponentIn p.2
  -- two sections meeting one component meet the same ones
  have hsame : ∀ i j (p : σ.total), p ∈ W i → p ∈ W j → ∀ q, q ∈ W i → q ∈ W j := by
    intro i j p hpi hpj q hqi
    rw [hWiff] at hpi hpj hqi ⊢
    have hm : (c j p.1.2).1 ∈ connectedComponentIn (memberAt σ p.1.2) (c i p.1.2).1 := by
      rw [connectedComponentIn_eq hpi, ← connectedComponentIn_eq hpj]
      exact mem_connectedComponentIn (hpts j).transportPt.1
    have hq : (c j q.1.2).1 ∈ connectedComponentIn (memberAt σ q.1.2) (c i q.1.2).1 :=
      (mem_component_transportPt_iff hσ (hpts i) (hpts j) _).2
        ((mem_component_transportPt_iff hσ (hpts i) (hpts j) _).1 hm)
    rwa [← connectedComponentIn_eq hq]
  choose idx hidx using fun p ↦ hcover p
  let first : σ.total → Fin pts.length := fun p ↦
    (Finset.univ.filter fun i ↦ p ∈ W i).min' ⟨idx p, by simp [hidx p]⟩
  have hfirst : ∀ p, p ∈ W (first p) := fun p ↦
    (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter fun i ↦ p ∈ W i)
      ⟨idx p, by simp [hidx p]⟩)).2
  have hconst : ∀ p q, q ∈ W (first p) → first q = first p := fun p q hq ↦ by
    have hset : (Finset.univ.filter fun i ↦ q ∈ W i) = Finset.univ.filter fun i ↦ p ∈ W i := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ hsame _ i q hq h p (hfirst p), fun h ↦ hsame _ i p (hfirst p) h q hq⟩
    simp only [first, hset]
  refine ⟨⟨fun z ↦ H (first z.2) z, continuous_iff_continuousAt.2 fun z ↦ ?_⟩,
    fun z ↦ (hprop _ z.1 _ (hfirst z.2)).1, fun p ↦ (hprop _ 0 _ (hfirst p)).2.1,
    fun r p ↦ (hprop _ r _ (hfirst p)).2.2.2, fun r p ↦
      (mem_connectedComponentIn_iff_flows hσ φ p.2).2
        ((hprop _ r _ (hfirst p)).2.2.2.imp Eq.symm id),
    fun p q hpq hq ↦ ?_⟩
  · have hn : univ ×ˢ W (first z.2) ∈ 𝓝 z :=
      (isOpen_univ.prod (hW _)).mem_nhds ⟨trivial, hfirst z.2⟩
    exact ((hH (first z.2)).continuousAt hn).congr
      (eventually_of_mem hn fun y hy ↦ by simp only [hconst z.2 y.2 hy.2])
  · have hqW : q ∈ W (first p) := (hWiff _ q).2 (by
      rw [← hpq, connectedComponentIn_eq ((hWiff _ p).1 (hfirst p))]
      exact hq)
    refine Subtype.ext ?_
    change (H (first p) (1, p)).1 = (H (first q) (1, q)).1
    rw [hconst p q hqW, (hprop _ 1 _ (hfirst p)).2.2.1, (hprop _ 1 _ hqW).2.2.1, hpq]

end CobordismLow.DimensionOne
