/-
Functions of two points of the domain of a bare map which depend continuously on the map.
-/
import Canon.Lemmas.BareCurves.Family

/-!
# Stable functions on the domains of bare maps

The areas of nearly holomorphic maps tend to a measure on the domain of their limit.  A function of
two points of the domain which is given for all bare maps may depend continuously on the map, too.
Integrals of such functions over one of the points have the same property.

## Main definitions

* `BareCurves.HasLimits σ J μ`: measures on the domains which depend continuously on the map.
* `BareCurves.IsStable σ J F`: functions which depend continuously on the map.

## Main result

* `BareCurves.IsStable.integral`: integrals of stable functions are stable.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X}

/-- The finite measures `μ` on the domains of all maps **depend continuously on the map**, like the
areas of `exists_areaMeasures`: the integrals of functions that converge off finitely many points
converge. -/
def HasLimits (σ : ℝ → SymplecticForm 𝓘(ℝ, E) X) (J : ℝ → EndoField E X)
    (μ : ℝ → ∀ u : BareMap L, Measure u.carrier) : Prop :=
  (∀ t u, IsFiniteMeasure (μ t u)) ∧ ∀ (t : ℝ) (u : BareMap L) (P : Finset u.carrier) {ι : Type 1}
    {l : Filter ι} {a : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier},
    Tendsto a l (𝓝 t ×ˢ nearly (σ t) (J t) u P) →
    ∀ (f : ∀ k, (a k).2.1.carrier → ℝ) (g : u.carrier → ℝ) (B : ℝ), (∀ k, Measurable (f k)) →
      (∀ k x, |f k x| ≤ B) → (∀ p, |g p| ≤ B) → ContinuousOn g (↑P)ᶜ →
      (∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0, ∀ᶠ k in l, ∀ p ∉ O, |f k ((a k).2.2 p) - g p| ≤ ε) →
        Tendsto (fun k => ∫ x, f k x ∂μ (a k).1 (a k).2.1) l (𝓝 (∫ p, g p ∂μ t u))

/-- The functions `F t v` of two points of the domain of `v` depend continuously on the map `v`. -/
structure IsStable (σ : ℝ → SymplecticForm 𝓘(ℝ, E) X) (J : ℝ → EndoField E X)
    (F : ℝ → ∀ v : BareMap L, v.carrier → v.carrier → ℝ) : Prop where
  continuous : ∀ t v, Continuous fun x : v.carrier × v.carrier => F t v x.1 x.2
  exists_abs_le : ∀ (t : ℝ) (u : BareMap L) (P : Finset u.carrier), ∃ B,
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∀ x y, |F q.1 q.2.1 x y| ≤ B
  tendsto : ∀ (t : ℝ) (u : BareMap L) (P : Finset u.carrier) (O : Set u.carrier), IsOpen O →
    ↑P ⊆ O → ∀ ε > 0, ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∀ p ∉ O, ∀ p' ∉ O,
      |F q.1 q.2.1 (q.2.2 p) (q.2.2 p') - F t u p p'| ≤ ε

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- Functions converge uniformly off an open set if they converge along points there. -/
theorem eventually_forall_abs_sub_le {S ι : Type*} [TopologicalSpace S] [CompactSpace S]
    {L : Filter ι} {O : Set S} {f : ι → S → ℝ} {g : S → ℝ}
    (h : ∀ l : Ultrafilter ι, ↑l ≤ L → ∀ a : ι → S, (∀ i, a i ∉ O) → ∀ a₀, Tendsto a l (𝓝 a₀) →
      Tendsto (fun i => f i (a i) - g (a i)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, ∀ p ∉ O, |f i p - g p| ≤ ε := by
  by_contra hcon
  have h1 : ∃ᶠ i in L, ∃ p ∉ O, ε < |f i p - g p| := by
    simpa only [not_forall, exists_prop, not_le] using not_eventually.1 hcon
  obtain ⟨i₀, p₀, hp₀, -⟩ := h1.exists
  have h2 (i : ι) : ∃ p ∉ O, (∃ p ∉ O, ε < |f i p - g p|) → ε < |f i p - g p| := by
    by_cases h3 : ∃ p ∉ O, ε < |f i p - g p|
    · obtain ⟨p, hp, h4⟩ := h3
      exact ⟨p, hp, fun _ => h4⟩
    · exact ⟨p₀, hp₀, fun h4 => (h3 h4).elim⟩
  choose a ha h2 using h2
  have := frequently_iff_neBot.1 h1
  set l := Ultrafilter.of (L ⊓ 𝓟 {i | ∃ p ∉ O, ε < |f i p - g p|})
  have hl : ↑l ≤ L ⊓ 𝓟 {i | ∃ p ∉ O, ε < |f i p - g p|} := Ultrafilter.of_le _
  obtain ⟨a₀, -, ha₀⟩ := isCompact_univ.ultrafilter_le_nhds (l.map a) (by simp)
  have h3 := (h l (hl.trans inf_le_left) a ha a₀ ha₀).abs
  rw [abs_zero] at h3
  obtain ⟨i, h4, h5⟩ := ((h3.eventually_lt_const hε).and
    (hl (mem_inf_of_right (mem_principal_self _)))).exists
  exact (h2 i h5).not_gt h4

namespace IsStable

variable {F F' : ℝ → ∀ v : BareMap L, v.carrier → v.carrier → ℝ} {t : ℝ} {u : BareMap L}
  {P : Finset u.carrier}

/-- Stable functions converge along points that converge off the nodes. -/
theorem tendsto_apply (hF : IsStable σ J F)
    {l : Filter (ℝ × Σ v : BareMap L, u.carrier → v.carrier)}
    (hl : l ≤ 𝓝 t ×ˢ nearly (σ t) (J t) u P) {O : Set u.carrier} (hO : IsOpen O) (hP : ↑P ⊆ O)
    {a b : (ℝ × Σ v : BareMap L, u.carrier → v.carrier) → u.carrier} (ha : ∀ q, a q ∉ O)
    (hb : ∀ q, b q ∉ O) {a₀ b₀ : u.carrier} (ha₀ : Tendsto a l (𝓝 a₀))
    (hb₀ : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun q => F q.1 q.2.1 (q.2.2 (a q)) (q.2.2 (b q))) l (𝓝 (F t u a₀ b₀)) := by
  have h1 : Tendsto (fun q => F q.1 q.2.1 (q.2.2 (a q)) (q.2.2 (b q)) - F t u (a q) (b q)) l
      (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε => by
    filter_upwards [hl (hF.tendsto t u P O hO hP (ε / 2) (half_pos hε))] with q hq
    rw [Real.dist_0_eq_abs]
    exact (hq _ (ha q) _ (hb q)).trans_lt (half_lt_self hε)
  simpa using h1.add (((hF.continuous t u).tendsto (a₀, b₀)).comp (ha₀.prodMk_nhds hb₀))

/-- **Integrals of stable functions** are stable. -/
theorem integral {μ : ℝ → ∀ u : BareMap L, Measure u.carrier} (hμ : HasLimits σ J μ)
    (hF : IsStable σ J F) (hF' : IsStable σ J F') {G : ℝ → ℝ → ℝ}
    (hG : Continuous fun x : ℝ × ℝ => G x.1 x.2) :
    IsStable σ J fun t v p p' => ∫ z, G (F t v p z) (F' t v p' z) ∂μ t v := by
  have hfin := hμ.1
  have h1 (t : ℝ) (v : BareMap L) : Continuous fun x : (v.carrier × v.carrier) × v.carrier =>
      G (F t v x.1.1 x.2) (F' t v x.1.2 x.2) :=
    hG.comp (((hF.continuous t v).comp (by fun_prop : Continuous fun
      x : (v.carrier × v.carrier) × v.carrier => (x.1.1, x.2))).prodMk ((hF'.continuous t v).comp
        (by fun_prop : Continuous fun x : (v.carrier × v.carrier) × v.carrier => (x.1.2, x.2))))
  have h2 (t : ℝ) (v : BareMap L) : Continuous fun x : v.carrier × v.carrier =>
      ∫ z, G (F t v x.1 z) (F' t v x.2 z) ∂μ t v := by
    have : SecondCountableTopology (EuclideanHalfSpace 2) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) v.carrier
    simpa using continuous_parametric_integral_of_continuous (μ := μ t v) (h1 t v) isCompact_univ
  -- the integrands are bounded
  have h3 (t : ℝ) (u : BareMap L) (P : Finset u.carrier) : ∃ B,
      (∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∀ x y z,
        |G (F q.1 q.2.1 x z) (F' q.1 q.2.1 y z)| ≤ B) ∧
        ∀ x y z, |G (F t u x z) (F' t u y z)| ≤ B := by
    obtain ⟨B₁, hB₁⟩ := hF.exists_abs_le t u P
    obtain ⟨B₂, hB₂⟩ := hF'.exists_abs_le t u P
    obtain ⟨B₃, hB₃⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (-B₁) B₁ ×ˢ Icc (-B₂) B₂) hG.continuousOn
    obtain ⟨B₄, hB₄⟩ := isCompact_univ.exists_bound_of_continuousOn (h1 t u).continuousOn
    refine ⟨max B₃ B₄, ?_, fun x y z => (hB₄ ((x, y), z) (mem_univ _)).trans (le_max_right _ _)⟩
    filter_upwards [hB₁, hB₂] with q h4 h5 x y z
    exact (hB₃ (_, _) ⟨abs_le.1 (h4 x z), abs_le.1 (h5 y z)⟩).trans (le_max_left _ _)
  refine ⟨h2, fun t u P => ?_, fun t u P O hO hP ε hε => ?_⟩
  · obtain ⟨B, hB, -⟩ := h3 t u P
    have h4 := hμ.2 t u P tendsto_id (fun _ _ => 1) (fun _ => 1) 1 (fun _ => measurable_const)
      (by simp) (by simp) continuousOn_const fun O _ _ ε hε => .of_forall fun q p _ => by
        simpa using hε.le
    simp only [integral_const, smul_eq_mul, mul_one] at h4
    refine ⟨|B| * ((μ t u).real univ + 1), ?_⟩
    filter_upwards [hB, h4.eventually_le_const (lt_add_one _)] with q h5 h6 x y
    exact (norm_integral_le_of_norm_le_const (f := fun z => G (F q.1 q.2.1 x z) (F' q.1 q.2.1 y z))
      (.of_forall fun z => (h5 x y z).trans (le_abs_self B))).trans
        (mul_le_mul_of_nonneg_left h6 (abs_nonneg B))
  · obtain ⟨B, hB, hB'⟩ := h3 t u P
    have hclip {x : ℝ} (hx : |x| ≤ B) : max (-|B|) (min |B| x) = x := by
      have hx' := abs_le.1 (hx.trans (le_abs_self B))
      rw [min_eq_right hx'.2, max_eq_right hx'.1]
    refine (eventually_forall_abs_sub_le (S := u.carrier × u.carrier) (O := {x | x.1 ∈ O ∨ x.2 ∈ O})
      (f := fun q x => ∫ z, G (F q.1 q.2.1 (q.2.2 x.1) z) (F' q.1 q.2.1 (q.2.2 x.2) z)
        ∂μ q.1 q.2.1) (g := fun x => ∫ z, G (F t u x.1 z) (F' t u x.2 z) ∂μ t u)
          (fun l hl a ha a₀ ha₀ => ?_) hε).mono fun q hq p hp p' hp' =>
            hq (p, p') (not_or.2 ⟨hp, hp'⟩)
    have ha₁ := (continuous_fst.tendsto a₀).comp ha₀
    have ha₂ := (continuous_snd.tendsto a₀).comp ha₀
    have h4 := hμ.2 t u P (tendsto_id'.2 hl) (fun q z => max (-|B|) (min |B|
      (G (F q.1 q.2.1 (q.2.2 (a q).1) z) (F' q.1 q.2.1 (q.2.2 (a q).2) z))))
      (fun z => G (F t u a₀.1 z) (F' t u a₀.2 z)) |B|
      (fun q => (continuous_const.max (continuous_const.min ((h1 q.1 q.2.1).comp
        (.prodMk_right (q.2.2 (a q).1, q.2.2 (a q).2))))).measurable)
      (fun q x => abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg B)) (min_le_left _ _)⟩)
      (fun p => (hB' _ _ _).trans (le_abs_self B))
      ((h1 t u).comp (.prodMk_right a₀)).continuousOn fun O' hO' hP' ε' hε' =>
        eventually_forall_abs_sub_le (fun l' hl' b hb b₀ hb₀ => ?_) hε'
    · have h5 := ((h2 t u).tendsto a₀).comp ha₀
      rw [← sub_self (∫ z, G (F t u a₀.1 z) (F' t u a₀.2 z) ∂μ t u)]
      refine (h4.congr' ?_).sub h5
      filter_upwards [hl hB] with q hq
      exact integral_congr_ae (.of_forall fun z => hclip (hq _ _ z))
    · have hO2 := hO.inter hO'
      have hP2 := subset_inter hP hP'
      have h5 := hF.tendsto_apply (hl'.trans hl) hO2 hP2 (a := fun q => (a q).1)
        (fun q h => ha q (.inl h.1)) (fun q h => hb q h.2) (ha₁.mono_left hl') hb₀
      have h6 := hF'.tendsto_apply (hl'.trans hl) hO2 hP2 (a := fun q => (a q).2)
        (fun q h => ha q (.inr h.1)) (fun q h => hb q h.2) (ha₂.mono_left hl') hb₀
      have h7 := (tendsto_const_nhds (x := -|B|)).max ((tendsto_const_nhds (x := |B|)).min
        ((hG.tendsto _).comp (h5.prodMk_nhds h6)))
      rw [hclip (hB' a₀.1 a₀.2 b₀)] at h7
      rw [← sub_self (G (F t u a₀.1 b₀) (F' t u a₀.2 b₀))]
      exact h7.sub ((((h1 t u).comp (.prodMk_right a₀)).tendsto b₀).comp hb₀)

end IsStable

end BareCurves
