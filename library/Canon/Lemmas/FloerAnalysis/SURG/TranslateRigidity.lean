/-
The triangle classes of a triple beside the translates with one difference of multiplicities at
the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.SURG.TranslateDomains
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# Rigidity of the classes of one line bundle

Let the middle family of a triple lie beside the translates of a winding frame, the basepoint be
`w` and the periodic domains of the first pair that avoid `z` vanish.  Two classes of triangles
with the same corners and one difference of multiplicities at the two basepoints differ by a
multiple of the surface and chains in the bands of the translates, so they have one jump across
the curve beside them.  Adding a periodic class at the second corner makes all their jumps equal;
so if `μ - 2 n` vanishes on the loops at the third corner, the index less twice the multiplicity at
`w` is the same for both.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsTranslateTriple.eq_zero_near`: domains near the curve.
* `FloerAnalysis.Surgery.WindingFrame.IsTranslateTriple.hasJump_unique_of_sub_eq`: the jump.
* `FloerAnalysis.Surgery.WindingFrame.IsTranslateTriple.degree_eq_of_sub_eq`: rigidity.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

namespace FloerAnalysis.Surgery.WindingFrame

variable {T : MultiDiagram 3} {F : WindingFrame T.Surface T.d} {ν : ℝ × ℝ}
  (hT : IsTranslateTriple T F ν)
  (hnull : ∀ f : T.Surface → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet (T.curve 1))
    (range fun _ : Fin 1 => F.zPoint) f →
      ∀ q ∉ circleSet F.lower ∪ circleSet (T.curve 1), f q = 0)
  (hTw : ∀ m, T.w m = F.wPoint)

include hT hnull

/-- A multi-periodic domain that vanishes at both basepoints vanishes near a point of the curve
beside the translates that is off the two other families. -/
theorem IsTranslateTriple.eq_zero_near {φ : T.Surface → ℤ} (hφ : T.IsMultiPeriodicDomain φ)
    (hw : φ F.wPoint = 0) (hz : φ F.zPoint = 0) {p : T.Surface}
    (hpμ : p ∈ range (T.curve 1 F.μ)) (hp0 : p ∉ circleSet F.lower) (hp2 : p ∉ circleSet F.core) :
    ∀ᶠ q in 𝓝 p, q ∉ range (T.curve 1 F.μ) → φ q = 0 := by
  classical
  obtain ⟨c, ψ, hcμ, hψ, hval⟩ := hT.exists_isSplit_add_chainSum hφ hw hz
  have hG := F.isBandSystem_shearBand hT.small
  have hψz : ∀ q ∈ range (fun _ : Fin 1 => F.zPoint), ψ q = 0 := by
    rintro _ ⟨m, rfl⟩
    change ψ F.zPoint = 0
    have hs : F.chainSum ν c F.zPoint = 0 := F.chainSum_eq_zero fun j hj => by
      rw [bandWeight, dif_neg]
      rintro ⟨q, hq, h⟩
      obtain rfl := F.band_disjoint j F.μ _ _ (F.abs_midHeight_add_lt hT.small j hq) (by norm_num) h
      exact hj hcμ
    linarith [hval F.zPoint (F.notMem_lower (by norm_num)) (hT.segment _ (by norm_num))
      (F.notMem_core (by norm_num) (by norm_num))]
  have hψ0 := hnull ψ (isPeriodicDomain_of_isSplit hψ hψz)
  have hcurves := T.isCurveFamily_curve
  have : T2Space T.Surface := F.isOfType.t2Space
  have hbox : p ∉ ⋃ j ∈ {j | j ≠ F.μ},
      F.shearBand ν j '' Icc 0 (2 * π) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    intro h
    obtain ⟨j, hj, q, hq, rfl⟩ := mem_iUnion₂.1 h
    obtain ⟨u, hu⟩ := hpμ
    obtain ⟨h1, h2⟩ := abs_le.1 ((Isotopy.abs_wave_le ν q.1).trans hT.small)
    refine hT.band_only j hj _ u ?_ hu
    simp only [midHeight, if_neg hj]
    exact abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hother : p ∉ ⋃ i ∈ {i | i ≠ F.μ}, range (T.curve 1 i) := by
    intro h
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 ((hcurves 1).disjoint hi) hpi hpμ
  have hclosed : IsClosed (⋃ j ∈ {j | j ≠ F.μ},
      F.shearBand ν j '' Icc 0 (2 * π) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    (Set.toFinite _).isClosed_biUnion fun j _ =>
      ((isCompact_Icc.prod isCompact_Icc).image (hG.continuous j)).isClosed
  have hclosed' : IsClosed (⋃ i ∈ {i | i ≠ F.μ}, range (T.curve 1 i)) :=
    (Set.toFinite _).isClosed_biUnion fun i _ =>
      (isCompact_range ((hcurves 1).continuous i)).isClosed
  filter_upwards [hclosed.isOpen_compl.eventually_mem hbox,
    hclosed'.isOpen_compl.eventually_mem hother,
    (DomainBoundary.isClosed_curves F.isCurveFamily_lower).isOpen_compl.eventually_mem hp0,
    (DomainBoundary.isClosed_curves F.isCurveFamily_core).isOpen_compl.eventually_mem hp2]
    with q hq₁ hq₂ hq₀ hq₃ hqμ
  have hqb : q ∉ circleSet (T.curve 1) := by
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    by_cases hiμ : i = F.μ
    · exact hqμ (hiμ ▸ hi)
    · exact hq₂ (mem_biUnion (show i ∈ {i | i ≠ F.μ} from hiμ) hi)
  rw [hval q hq₀ hqb hq₃, hψ0 q (fun e => e.elim hq₀ hqb), zero_add]
  exact F.chainSum_eq_zero fun j hj => F.bandWeight_eq_zero_of_notMem hT.small
    (fun e : j = F.μ => hj (e ▸ hcμ)) fun h => hq₁ (mem_biUnion
      (show j ∈ {j | j ≠ F.μ} from fun e => hj (e ▸ hcμ)) h)

include hTw

/-- **One jump.**  Two domains with one alternating sum at every crossing and one difference at
the basepoints jump alike across the curve beside the translates at a point off the two other
families. -/
theorem IsTranslateTriple.hasJump_unique_of_sub_eq {N N' : T.Surface → ℤ}
    (hNc : ContinuousOn N (⋃ i, familySet T.curve i)ᶜ)
    (hNc' : ContinuousOn N' (⋃ i, familySet T.curve i)ᶜ)
    (halt : ∀ i j p κ δ Ψ, i ≠ j → IsCrossingData T.curve i j p κ δ Ψ →
      N (pencilPoint p κ) - N (pencilPoint p (Complex.I * κ)) + N (pencilPoint p (-κ)) -
          N (pencilPoint p (-(Complex.I * κ))) =
        N' (pencilPoint p κ) - N' (pencilPoint p (Complex.I * κ)) + N' (pencilPoint p (-κ)) -
          N' (pencilPoint p (-(Complex.I * κ))))
    (he : N F.zPoint - N F.wPoint = N' F.zPoint - N' F.wPoint) {θ₁ : ℝ}
    (h0 : T.curve 1 F.μ (Circle.exp θ₁) ∉ circleSet F.lower)
    (h2 : T.curve 1 F.μ (Circle.exp θ₁) ∉ circleSet F.core) {j j' : ℤ}
    (hj : HasJump N (T.curve 1 F.μ) θ₁ j) (hj' : HasJump N' (T.curve 1 F.μ) θ₁ j') :
    j = j' := by
  set φ : T.Surface → ℤ := fun p => N p - N' p - (N F.wPoint - N' F.wPoint) with hφdef
  have hφc : ContinuousOn φ (⋃ i, familySet T.curve i)ᶜ := (hNc.sub hNc').sub continuousOn_const
  have hφ : T.IsMultiPeriodicDomain φ :=
    T.isMultiPeriodicDomain_of_alternating hφc
      (fun m => by simp only [hφdef, hTw m, sub_self])
      fun i j p κ δ Ψ hij hd => by
        have key : ∀ A B C D A' B' C' D' k : ℤ, A - B + C - D = A' - B' + C' - D' →
            A - A' - k - (B - B' - k) + (C - C' - k) - (D - D' - k) = 0 := by
          intro A B C D A' B' C' D' k h; omega
        exact key _ _ _ _ _ _ _ _ _ (halt i j p κ δ Ψ hij hd)
  have hzero := hT.eq_zero_near hnull hφ (sub_self _)
    (show N F.zPoint - N' F.zPoint - (N F.wPoint - N' F.wPoint) = 0 by omega)
    (mem_range_self (Circle.exp θ₁)) h0 h2
  have hb := T.isCurveFamily_curve 1
  obtain ⟨n, hn0, hn⟩ := exists_eventually_hasJump (hb.injective F.μ) (hb.contMDiff F.μ)
    (hb.velocity_ne_zero F.μ) (mem_chart_source ℂ _) (f := φ) (θ := θ₁) (by
      filter_upwards [hzero.eventually_nhds] with q hq hqμ
      have hopen : IsOpen (range (T.curve 1 F.μ))ᶜ := by
        have : T2Space T.Surface := F.isOfType.t2Space
        exact (isCompact_range (hb.continuous F.μ)).isClosed.isOpen_compl
      filter_upwards [hq, hopen.mem_nhds hqμ] with z hz hzμ
      rw [hz hzμ, hq.self_of_nhds hqμ])
  obtain rfl := hn0 hzero
  have hconst : HasJump (fun _ => N F.wPoint - N' F.wPoint) (T.curve 1 F.μ) θ₁ 0 :=
    Eventually.of_forall fun _ => sub_self _
  have := hn.self_of_nhds.1.unique (show HasJump φ _ _ _ from (hj.sub hj').sub hconst)
  omega

/-- **Rigidity.**  Two classes with the same corners and one difference of multiplicities at the
basepoints agree on the index less twice the multiplicity at `w`, when the loops at the third
corner have none. -/
theorem IsTranslateTriple.degree_eq_of_sub_eq [Nonempty T.Surface]
    {x : T.Generator 0 1} {y : T.Generator 1 2} {v : T.Generator 0 2}
    (hloop : ∀ (φ : WhitneyClass (torus (range ∘ T.curve 0)) (torus (range ∘ T.curve 2)) v.1 v.1)
      (μ n : ℤ), IsMaslovIndex (range ∘ T.curve 0) (range ∘ T.curve 2) φ μ →
        IsClassMultiplicity (range ∘ T.curve 0) (range ∘ T.curve 2) F.wPoint φ n → μ - 2 * n = 0)
    {ψ ψ' : TriangleClass (torus (range ∘ T.curve 0)) (torus (range ∘ T.curve 1))
      (torus (range ∘ T.curve 2)) x.1 y.1 v.1} {μ μ' m m' n n' : ℤ}
    (hμ : IsTriangleIndex (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2) ψ' μ')
    (hm : IsTriangleMultiplicity F.wPoint ψ m) (hm' : IsTriangleMultiplicity F.wPoint ψ' m')
    (hn : IsTriangleMultiplicity F.zPoint ψ n) (hn' : IsTriangleMultiplicity F.zPoint ψ' n')
    (he : n - m = n' - m') : μ - 2 * m = μ' - 2 * m' := by
  classical
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨N, hNc, halt, hN⟩ := T.exists_triangleDomain_of_class h01 h12 h02
    (x := x) (y := y) (v := v) ψ
  obtain ⟨N', hNc', halt', hN'⟩ := T.exists_triangleDomain_of_class h01 h12 h02
    (x := x) (y := y) (v := v) ψ'
  have hoff : ∀ {p : T.Surface}, (∀ k, p ∉ range (T.curve 0 k)) →
      (∀ k, p ∉ range (T.curve 1 k)) → (∀ k, p ∉ range (T.curve 2 k)) →
      p ∉ ⋃ i, familySet T.curve i := by
    intro p h₁ h₂ h₃ h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨k, hk⟩ := mem_iUnion.1 hi
    fin_cases i
    exacts [h₁ k hk, h₂ k hk, h₃ k hk]
  have hf : HS.IsTriangleMultiplicities (T.curve 0) (T.curve 1) (T.curve 2) ψ N :=
    fun p h₁ h₂ h₃ => (hN p (hoff h₁ h₂ h₃) _).2 rfl
  have hf' : HS.IsTriangleMultiplicities (T.curve 0) (T.curve 1) (T.curve 2) ψ' N' :=
    fun p h₁ h₂ h₃ => (hN' p (hoff h₁ h₂ h₃) _).2 rfl
  have hseg : ∀ r : ℝ, |r| ≤ 1 / 4 → r ≠ 0 →
      (∀ k, F.band F.μ (F.s₀, r) ∉ range (T.curve 0 k)) ∧
      (∀ k, F.band F.μ (F.s₀, r) ∉ range (T.curve 1 k)) ∧
      ∀ k, F.band F.μ (F.s₀, r) ∉ range (T.curve 2 k) := fun r hr hr0 => by
    rw [hT.lower, hT.core]
    exact ⟨fun k h => F.notMem_lower (hr.trans_lt (by norm_num)) (mem_iUnion.2 ⟨k, h⟩),
      fun k h => hT.segment r hr (mem_iUnion.2 ⟨k, h⟩),
      fun k h => F.notMem_core (hr.trans_lt (by norm_num)) hr0 (mem_iUnion.2 ⟨k, h⟩)⟩
  obtain ⟨hw₁, hw₂, hw₃⟩ : (∀ k, F.wPoint ∉ range (T.curve 0 k)) ∧
      (∀ k, F.wPoint ∉ range (T.curve 1 k)) ∧ ∀ k, F.wPoint ∉ range (T.curve 2 k) :=
    hseg _ (by norm_num) (by norm_num)
  obtain ⟨hz₁, hz₂, hz₃⟩ : (∀ k, F.zPoint ∉ range (T.curve 0 k)) ∧
      (∀ k, F.zPoint ∉ range (T.curve 1 k)) ∧ ∀ k, F.zPoint ∉ range (T.curve 2 k) :=
    hseg _ (by norm_num) (by norm_num)
  have em := (hN _ (hoff hw₁ hw₂ hw₃) m).1 hm
  have em' := (hN' _ (hoff hw₁ hw₂ hw₃) m').1 hm'
  have en := (hN _ (hoff hz₁ hz₂ hz₃) n).1 hn
  have en' := (hN' _ (hoff hz₁ hz₂ hz₃) n').1 hn'
  have hfam := T.isCurveFamily_curve
  have hc : ∀ i j : Fin 3, i ≠ j → CurveFamily.Crosses (T.curve i) (T.curve j) :=
    fun i j hij k l s u e => T.transverse i j hij k l s u e
  choose s hs₁ hs₂ using fun j => HS.exists_angle_notMem_two (hfam 0) (hfam 1) (hfam 2)
    (hc 1 0 h01.symm) (hc 1 2 h12) j
  choose j hj using fun i => HS.exists_hasJump_second (hfam 0) (hfam 1) (hfam 2) hf (k := i)
    (hs₁ i) (hs₂ i)
  choose j' hj' using fun i => HS.exists_hasJump_second (hfam 0) (hfam 1) (hfam 2) hf' (k := i)
    (hs₁ i) (hs₂ i)
  have hjμ : j F.μ = j' F.μ :=
    hT.hasJump_unique_of_sub_eq hnull hTw hNc hNc'
      (fun i j p κ δ Ψ hij hd => mul_left_cancel₀ two_ne_zero
        ((halt i j p κ δ Ψ hij hd).trans (halt' i j p κ δ Ψ hij hd).symm))
      (by rw [← en, ← em, ← en', ← em']; exact he)
      (fun h => (mem_iUnion.1 h).elim fun k hk => hs₁ F.μ k (by rwa [hT.lower]))
      (fun h => (mem_iUnion.1 h).elim fun k hk => hs₂ F.μ k (by rwa [hT.core]))
      (hj F.μ) (hj' F.μ)
  -- a periodic class at the second corner makes the jumps equal
  obtain ⟨ψ'', f'', hμ'', hf'', hw'', hjump⟩ : ∃ (ψ'' : TriangleClass (torus (range ∘ T.curve 0))
      (torus (range ∘ T.curve 1)) (torus (range ∘ T.curve 2)) x.1 y.1 v.1) (f'' : T.Surface → ℤ),
      IsTriangleIndex (range ∘ T.curve 0) (range ∘ T.curve 1) (range ∘ T.curve 2) ψ'' μ' ∧
      HS.IsTriangleMultiplicities (T.curve 0) (T.curve 1) (T.curve 2) ψ'' f'' ∧
      f'' F.wPoint = m' ∧ ∀ i, HasJump f'' (T.curve 1 i) (s i) (j i) := by
    obtain ⟨φ, g, hφ, hg, hgw, -, hgj⟩ := hT.exists_periodicClass
      (y := y.1) (by simpa only [hT.core] using y.2) (n := fun i => j i - j' i)
      (sub_eq_zero.2 hjμ)
    rw [← hT.core] at hgj
    revert φ g
    rw [← hT.core]
    intro φ g hφ hg hgw hgj
    refine ⟨spliceSecond φ ψ', fun p => g p + N' p, ?_, fun p h₁ h₂ h₃ => ?_, ?_, fun i => ?_⟩
    · have := Polygon.isTriangleIndex_spliceSecond (hfam 0) (hfam 1) (hfam 2) (hc 0 1 h01)
        (hc 1 2 h12) (hc 0 2 h02) hφ hμ'
      rwa [zero_add] at this
    · refine isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ ((hg p ?_ _).2 rfl) (hf' p h₁ h₂ h₃)
      simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      exact ⟨h₂, h₃⟩
    · show g F.wPoint + N' F.wPoint = m'
      rw [hgw, ← em', zero_add]
    · have h := (hgj i (s i) (hs₂ i)).add (hj' i)
      simp only [sub_add_cancel] at h
      exact h
  obtain ⟨φ, hφ, hnφ⟩ := HS.exists_class_difference_second (hfam 0) (hfam 1) (hfam 2)
    (hc 0 1 h01) (hc 1 2 h12) (hc 0 2 h02) x.2.1 x.2.2 y.2.1 y.2.2
    v.2.1 v.2.2 v.2.1 v.2.2 hμ hμ'' hf hf'' fun i =>
      ⟨s i, j i, hs₁ i, hs₂ i, hjump i, hj i⟩
  have := hloop φ _ _ hφ (hnφ F.wPoint hw₁ hw₂ hw₃)
  omega

end FloerAnalysis.Surgery.WindingFrame
