/-
Families over rectangles on bounded domains of the strip as families for compactness.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePerturbation

/-!
# Compact families of families over rectangles on bounded domains

A compact family of families over rectangles with jointly continuous derivatives of all orders,
read through a smooth map of the rectangles into themselves and in the strip at heights of a
compact interval, is on a bounded domain of the strip that avoids the two punctures a family for
compactness, whatever happens in the ends: a cut off on the edge and a clamp of the time carry
the strip into a compact part of the rectangles.  The perturbed families, continued to all
rectangles, are such families.

## Main results

* `FloerAnalysis.MultiAnalyticData.isLocalStructureFamily_boundedDomain`: the families.
* `FloerAnalysis.continuousOn_jet_extendFamily`: the perturbed families have continuous
  derivatives.
-/

open Complex Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- A smooth cut off of the line, zero on the points deep in an open set and one outside. -/
theorem exists_cut_deep_in {O : Set ℝ} (hO : IsOpen O) {r : ℝ} (hr : 0 < r) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, σ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, σ t = 0 → t ∈ O) ∧
      ∀ t, closedBall t r ⊆ O → σ t = 0 := by
  set F : Set ℝ := closure {t | closedBall t r ⊆ O}
  have hFO : F ⊆ O := fun t ht => by
    obtain ⟨t', ht', hd⟩ := Metric.mem_closure_iff.1 ht r hr
    exact ht' (mem_closedBall.2 hd.le)
  obtain ⟨f, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_of_isClosed (I := 𝓘(ℝ)) (n := ⊤)
    isClosed_closure hO.isClosed_compl (disjoint_compl_right.mono_left hFO)
  refine ⟨f, f.contMDiff.contDiff, h01, fun t ht => ?_, fun t ht => h0 (subset_closure ht)⟩
  by_contra hn
  have h := h1 (show t ∈ Oᶜ from hn)
  simp [ht] at h

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {κ : Type*} [TopologicalSpace κ]
  [CompactSpace κ] {G : κ → RectangleFields D.Surface D.d}
  (hsm : ∀ m (x₀ : SymmetricProductSpace D.Surface D.d), ContDiffOn ℝ ∞
    (fun a : (ℝ × ℂ) × (Fin D.d → ℂ) =>
      PathCoefficients.coefficients (fun _ => G m a.1) x₀ (0, a.2))
    (rectangleDomain ×ˢ (chartAt (Fin D.d → ℂ) x₀).target))
  (hjet : ∀ (x₀ : SymmetricProductSpace D.Surface D.d) (n : ℕ), ContinuousOn
    (fun a : κ × ((ℝ × ℂ) × (Fin D.d → ℂ)) => iteratedFDerivWithin ℝ n
      (fun b : (ℝ × ℂ) × (Fin D.d → ℂ) =>
        PathCoefficients.coefficients (fun _ => G a.1 b.1) x₀ (0, b.2))
      (rectangleDomain ×ˢ (chartAt (Fin D.d → ℂ) x₀).target) a.2)
    (univ ×ˢ (rectangleDomain ×ˢ (chartAt (Fin D.d → ℂ) x₀).target)))
  (hns : ∀ m, ∀ q ∈ rectangleDomain,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => G m q)
  {τ : ℝ × ℂ → ℝ × ℂ} (hτ : ContDiffOn ℝ ∞ τ rectangleDomain)
  (hτm : MapsTo τ rectangleDomain rectangleDomain)

include hsm hjet hns hτ hτm in
/-- **On a bounded domain off the punctures a compact family of families over rectangles is a
family for compactness**, at all heights of a compact interval. -/
theorem isLocalStructureFamily_boundedDomain {ι : Type*} (mem : ι → κ) {h : ι → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hh : ∀ n, h n ∈ Icc a b) {E : Set (ℝ × ℝ)} (hE : IsOpen E) {T : ℝ}
    (hET : E ⊆ {p | |p.2| < T})
    (hEv : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ E → t ≠ 0 ∧ ∀ c ∈ Icc a b, t ≠ c) (i j : Fin N) :
    IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) E
      fun n (p : ℝ × ℝ) => G (mem n) (τ (h n, discChart 1 (p.1 + p.2 * I))) := by
  intro r hr
  obtain ⟨σ, hσ, hσ01, hgood, hdeep⟩ :=
    exists_cut_deep_in (O := (fun t : ℝ => ((0 : ℝ), t)) ⁻¹' E) (hE.preimage (by fun_prop)) hr
  obtain ⟨c, hc, hcR, hmid, -, -⟩ := exists_timeClamp ι (le_max_right T 0)
  set ε := min r (1 / 4)
  obtain ⟨ρ, Q, hQ, hQS, hQσ, -, hρm, hρ, hρz⟩ := exists_edgeRetraction ι hσ hσ01 hc hcR
    (lt_min hr (by norm_num) : 0 < ε) (min_le_right _ _)
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_closedStrip
  set f : ℝ × ℝ × ℝ → ℝ × ℂ := fun q => (q.1, discChart 1 (q.2.1 + q.2.2 * I))
  have hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ S) := contDiff_fst.contDiffOn.prodMk fun q hq =>
    ((contDiffAt_discChart_coord (r := 1) hq.2.1).comp q contDiffAt_snd).contDiffWithinAt
  obtain ⟨R, hR⟩ := (hQ.image continuous_snd).isBounded.subset_closedBall 0
  set Q' : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(|R| + 1)) (|R| + 1)
  have hQQ' : Q ⊆ Q' := fun p hp => by
    have hpR := hR ⟨p, hp, rfl⟩
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hpR
    exact ⟨(hQS hp).1, abs_le.1 (hpR.trans (by linarith [le_abs_self R]))⟩
  have hQ'u : UniqueDiffOn ℝ (Icc a b ×ˢ Q') := (uniqueDiffOn_Icc hab).prod
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by linarith [abs_nonneg R])))
  have hsub : Icc a b ×ˢ Q' ⊆ Icc a b ×ˢ S :=
    prod_mono subset_rfl (prod_mono subset_rfl (subset_univ _))
  obtain ⟨L, U, hL, hLd, hUL, hKU, hUu⟩ := exists_uniqueDiff_nhds_rectangleDomain
    ((isCompact_Icc.prod hQ).image_of_continuousOn
      (hf.continuousOn.mono (prod_mono subset_rfl hQS)))
    (by
      rintro _ ⟨⟨x, p⟩, ⟨hx, hp⟩, rfl⟩
      refine discChart_mem_rectangleDomain (ha.trans_le hx.1) (hQS hp) fun h0 => ?_
      obtain ⟨n0, nh⟩ := hEv _ (hgood _ (hQσ p hp h0))
      exact ⟨n0, nh x hx⟩)
  obtain ⟨L', U', hL', hLd', hUL', hKU', hUu'⟩ := exists_uniqueDiff_nhds_rectangleDomain
    (hL.image_of_continuousOn (hτ.continuousOn.mono hLd))
    (image_subset_iff.2 fun q hq => hτm (hLd hq))
  have hmem : ∀ n, MapsTo (fun z => f (h n, ρ z)) S U := fun n z hz =>
    hKU ⟨(h n, ρ z), ⟨hh n, hρm hz⟩, rfl⟩
  have hh1 : HasUniformDerivBounds ⊤ (fun n (_ : ℝ × ℝ) => h n) S :=
    HasUniformDerivBounds.of_const (C := |a| + |b|) fun n => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;>
        linarith [(hh n).1, (hh n).2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  have hpar : HasUniformDerivBounds ⊤ (fun n z => τ (f (h n, ρ z))) S :=
    (HasUniformDerivBounds.of_contDiffOn_isCompact hτ uniqueDiffOn_rectangleDomain hL hLd hUL
      hUu).comp ((HasUniformDerivBounds.of_contDiffOn_isCompact hf
        ((uniqueDiffOn_Icc hab).prod hSu) (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
        hsub subset_rfl hQ'u).comp (hh1.prodMk hρ hSu) hQ'u hSu
          fun n z hz => ⟨hh n, hQQ' (hρm hz)⟩) hUu hSu hmem
  refine ⟨fun n z => G (mem n) (τ (f (h n, ρ z))),
    isStructureFamily_comp_parameters mem hsm hjet uniqueDiffOn_rectangleDomain hL' hLd' hUL' hUu'
      hpar (fun n z hz => hKU' ⟨_, hUL (hmem n hz), rfl⟩)
      (fun m q hq x v => (hns m q hq).1.1 0 (left_mem_Icc.2 zero_le_one) x v) ?_,
    fun n z hzS hzE => ?_⟩
  · rintro T' (rfl | rfl) φ L'' hφ m q hq y hy hyL v hv hmem'
    · exact Δ.totallyReal_curve (hns m q hq) i hφ hy hyL hv hmem'
    · exact Δ.totallyReal_curve (hns m q hq) j hφ hy hyL hv hmem'
  obtain ⟨h2, h1⟩ := hρz z hzS
  have hzT : c z.2 = z.2 := hmid _
    (((hET (hzE (mem_closedBall_self hr.le))) : |z.2| < T).le.trans (le_max_left _ _))
  have hs : (ρ z).1 = z.1 := h1 (by
    rcases le_or_gt r z.1 with hz1 | hz1
    · exact Or.inl ((min_le_left _ _).trans hz1)
    refine Or.inr (hzT.symm ▸ hdeep _ fun t ht => hzE (mem_closedBall.2 ?_))
    rw [mem_closedBall, Real.dist_eq] at ht
    simp only [Prod.dist_eq, Real.dist_eq, zero_sub, abs_neg]
    exact max_le ((abs_of_nonneg hzS.1.1).trans_le hz1.le) ht)
  show G (mem n) (τ (h n, discChart 1 ((ρ z).1 + (ρ z).2 * I))) = _
  rw [hs, h2, hzT]

end MultiAnalyticData

/-! ### The perturbed families -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J₀ : RectangleFields S d} {l u : ℝ}

/-- **The perturbed families have jointly continuous derivatives of all orders**, as families over
all rectangles. -/
theorem continuousOn_jet_extendFamily (hl : 0 < l) (hlu : l ≤ u)
    (hJ₀ : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun a : (ℝ × ℂ) × (Fin d → ℂ) =>
        PathCoefficients.coefficients (fun _ => J₀ a.1) x₀ (0, a.2))
      (rectangleDomain ×ˢ (chartAt (Fin d → ℂ) x₀).target))
    (x₀ : SymmetricProductSpace S d) (n : ℕ) :
    ContinuousOn (fun a : PerturbedSpace V g J₀ l u × ((ℝ × ℂ) × (Fin d → ℂ)) =>
      iteratedFDerivWithin ℝ n (fun b : (ℝ × ℂ) × (Fin d → ℂ) =>
        PathCoefficients.coefficients (fun _ => extendFamily J₀ a.1.1 b.1) x₀ (0, b.2))
        (rectangleDomain ×ˢ (chartAt (Fin d → ℂ) x₀).target) a.2)
      (univ ×ˢ (rectangleDomain ×ˢ (chartAt (Fin d → ℂ) x₀).target)) := by
  classical
  obtain ⟨hB, hconv, hint⟩ := rectangleBody_spec hl hlu
  set Dom : Set ((ℝ × ℂ) × (Fin d → ℂ)) := rectangleDomain ×ˢ (chartAt (Fin d → ℂ) x₀).target
  have htgt : (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target = (chartAt (Fin d → ℂ) x₀).target := by simp
  rintro ⟨J, q⟩ ⟨-, hq⟩
  set co : RectangleFields S d → (ℝ × ℂ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun F b => PathCoefficients.coefficients (fun _ => F b.1) x₀ (0, b.2)
  have hagree : ∀ (F F' : RectangleFields S d) (Z : Set ((ℝ × ℂ) × (Fin d → ℂ))) (b),
      (∀ c ∈ Z, F c.1 = F' c.1) → b ∈ Z →
      iteratedFDerivWithin ℝ n (co F) Z b = iteratedFDerivWithin ℝ n (co F') Z b :=
    fun F F' Z b hFF hb => iteratedFDerivWithin_congr (fun c hc => by simp only [co, hFF c hc]) hb n
  rcases body_or_outside (a := l) (b := u) hl (q := q.1) with hev | hev
  · obtain ⟨O, hOq, hO, hOs⟩ : ∃ O, q.1 ∈ O ∧ IsOpen O ∧ O ∩ rectangleDomain ⊆ rectangleBody l u :=
      let ⟨O, hO, hqO, hOs⟩ := mem_nhdsWithin.1 hev
      ⟨O, hqO, hO, hOs⟩
    have key : ∀ a : PerturbedSpace V g J₀ l u × ((ℝ × ℂ) × (Fin d → ℂ)), a.2.1 ∈ O →
        a.2 ∈ Dom → iteratedFDerivWithin ℝ n (co (extendFamily J₀ a.1.1)) Dom a.2 =
          FamilyOn.coeffDeriv a.1.1 x₀ n a.2 := fun a haO haD => by
      have hset : Dom =ᶠ[𝓝 a.2] FamilyOn.domain (Fin d → ℂ) (rectangleBody l u) x₀ := by
        filter_upwards [(hO.preimage continuous_fst).mem_nhds haO] with b hb
        exact propext ⟨fun h => ⟨hOs ⟨hb, h.1⟩, htgt.symm ▸ h.2⟩,
          fun h => ⟨rectangleBody_subset hl h.1, htgt ▸ h.2⟩⟩
      rw [iteratedFDerivWithin_congr_set hset n]
      exact hagree _ _ _ _ (fun c hc => if_pos hc.1) ⟨hOs ⟨haO, haD.1⟩, htgt.symm ▸ haD.2⟩
    have hc := FamilyOn.continuousOn_coeffDeriv (X := SymmetricProductSpace S d)
      (E := Fin d → ℂ) hB (uniqueDiffOn_convex hconv hint)
      (Q := {F | F ∈ FamilyOn.smoothFamilies (Fin d → ℂ) (rectangleBody l u)
          (rectangleValues V J₀ l u) ∧
        ∀ p ∈ rectangleBody l u, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F p})
      (fun F hF => hF.1.1) x₀ n
    have hmem : (fun a : PerturbedSpace V g J₀ l u × ((ℝ × ℂ) × (Fin d → ℂ)) => a.2.1) ⁻¹' O ∈
        𝓝 (J, q) := (hO.preimage (continuous_fst.comp continuous_snd)).mem_nhds hOq
    refine (continuousWithinAt_inter hmem).1 ?_
    refine (((hc (J, q) ⟨mem_univ _, hOs ⟨hOq, hq.1⟩, htgt.symm ▸ hq.2⟩).mono
      fun a ha => ⟨mem_univ _, hOs ⟨ha.2, ha.1.2.1⟩, htgt.symm ▸ ha.1.2.2⟩).congr
        (fun a ha => key a ha.2 ha.1.2) (key (J, q) hOq hq))
  · obtain ⟨O, hOq, hO, hOs⟩ :
        ∃ O, q.1 ∈ O ∧ IsOpen O ∧ ∀ p ∈ O ∩ rectangleDomain, p ∉ rectangleCore l u :=
      let ⟨O, hO, hqO, hOs⟩ := mem_nhdsWithin.1 hev
      ⟨O, hqO, hO, fun p hp => hOs hp⟩
    have key : ∀ a : PerturbedSpace V g J₀ l u × ((ℝ × ℂ) × (Fin d → ℂ)), a.2.1 ∈ O →
        a.2 ∈ Dom → iteratedFDerivWithin ℝ n (co (extendFamily J₀ a.1.1)) Dom a.2 =
          iteratedFDerivWithin ℝ n (co J₀) Dom a.2 := fun a haO haD => by
      have hOo : IsOpen ((fun b : (ℝ × ℂ) × (Fin d → ℂ) => b.1) ⁻¹' O) :=
        hO.preimage continuous_fst
      rw [← iteratedFDerivWithin_inter_open hOo haO,
        ← iteratedFDerivWithin_inter_open (f := co J₀) hOo haO]
      exact hagree _ _ _ _
        (fun c hc => extendFamily_eq_of_notMem a.1 (hOs _ ⟨hc.2, hc.1.1⟩)) ⟨haD, haO⟩
    have hmem : (fun a : PerturbedSpace V g J₀ l u × ((ℝ × ℂ) × (Fin d → ℂ)) => a.2.1) ⁻¹' O ∈
        𝓝 (J, q) := (hO.preimage (continuous_fst.comp continuous_snd)).mem_nhds hOq
    refine (continuousWithinAt_inter hmem).1 ?_
    have hjc : ContinuousOn (fun a : PerturbedSpace V g J₀ l u × ((ℝ × ℂ) × (Fin d → ℂ)) =>
        iteratedFDerivWithin ℝ n (co J₀) Dom a.2) (univ ×ˢ Dom) :=
      ((hJ₀ x₀).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        (uniqueDiffOn_rectangleDomain.prod (chartAt (Fin d → ℂ) x₀).open_target.uniqueDiffOn)).comp
        continuous_snd.continuousOn fun a ha => ha.2
    exact ((hjc (J, q) ⟨mem_univ J, hq⟩).mono inter_subset_left).congr
      (fun a ha => key a ha.2 ha.1.2) (key (J, q) hOq hq)

end FloerAnalysis
