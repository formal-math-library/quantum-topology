/-
Gaps in the links between the points of bare maps.
-/
import Canon.Lemmas.BareCurves.Exact.Link
import Canon.Lemmas.BareCurves.MapTopology
import Canon.Lemmas.BareCurves.NearValues
import Canon.Lemmas.BareCurves.Sheets.StableIntegral

/-!
# Gaps of links

Points over a window are on one sheet if their link is large, and on different ones if it is small.
There is a gap if no link lies between these values.

## Main definition

* `BareCurves.Sheets.HasGap`: links do not take certain values.

## Main results

* `BareCurves.Sheets.HasGap.eventually`: a gap persists for near maps with the same domain.
* `BareCurves.Sheets.exists_gapFunction`: a continuous function of maps that is zero if there is a
  gap.
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {X : Type} [TopologicalSpace X] {L : Set X}

/-- **Links have a gap**: over `{a ≤ r}` they do not take the values between `x` and `y`. -/
def Sheets.HasGap (a κ : X → ℝ) (μ : ℝ → ∀ v : BareMap L, Measure v.carrier) (n : ℕ) (r x y t : ℝ)
    (v : BareMap L) : Prop :=
  ∀ p z, a (v.toFun p) ≤ r → a (v.toFun z) ≤ r → Sheets.link a κ μ (n + 1) t v p z ∉ Icc x y

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- **A continuous function of maps** that is zero if, and nearly only if, there is a gap. -/
theorem Sheets.exists_gapFunction {μ : ℝ → ∀ u : BareMap L, Measure u.carrier} {a κ : X → ℝ}
    (ha : IsWeight a κ) (hwin : ∀ t (u : BareMap L) P, (nearly (σ t) (J t) u P).NeBot →
      IsWindow (a ∘ u.toFun)) (hμ : HasLimits σ J μ) (n : ℕ) (r x y : ℝ) :
    ∃ F : ℝ → BareMap L → ℝ, IsMapContinuous σ J L F ∧ (∀ t u, 0 ≤ F t u) ∧
      (∀ t u, HasGap a κ μ n r x y t u → F t u = 0) ∧
      ∀ t u, (μ t u).IsOpenPosMeasure → F t u = 0 → ∀ r' < r, ∀ x' y', x < x' → y' < y →
        HasGap a κ μ n r' x' y' t u := by
  let ζ (x : X) : ℝ := min 1 (max 0 (r - a x))
  have hζ : Continuous ζ := continuous_const.min
    (continuous_const.max (continuous_const.sub ha.continuous_left))
  have hζ0 (x) : 0 ≤ ζ x := le_min zero_le_one (le_max_left _ _)
  let k (l : Fin 2) (t : ℝ) (v : BareMap L) (p z : v.carrier) : ℝ :=
    if l = 0 then ζ (v.toFun p) else link a κ μ (n + 1) t v p z
  have hk (l : Fin 2) : IsStable σ J (k l) := by
    by_cases hl : l = 0
    · simp only [k, hl, if_true]
      refine ⟨fun t v => (hζ.comp v.continuous_toFun).comp continuous_fst, fun t u P => ⟨1,
        .of_forall fun q x _ => ?_⟩, fun t u P O hO hP ε hε => ?_⟩
      · rw [abs_of_nonneg (hζ0 _)]
        exact min_le_left _ _
      · filter_upwards [eventually_isNear hζ hO hP hε] with q hq p hp p' _ using hq.abs_sub_le p hp
    · simp only [k, hl, if_false]
      exact isStable_link ha hwin hμ (n + 1)
  let Φ (e : Fin 2 → Fin 2 → Fin 2 → ℝ) : ℝ :=
    e 0 0 0 * e 1 1 0 * max 0 (min (e 0 1 1 - x) (y - e 0 1 1))
  have hΦ : Continuous Φ := by fun_prop
  let G (t : ℝ) (v : BareMap L) (p : Fin 2 → v.carrier) : ℝ :=
    Φ fun i j l => k l t v (p i) (p j)
  have hG (t v p) : G t v p = ζ (v.toFun (p 0)) * ζ (v.toFun (p 1)) *
      max 0 (min (link a κ μ (n + 1) t v (p 0) (p 1) - x)
        (y - link a κ μ (n + 1) t v (p 0) (p 1))) := rfl
  have hG0 (t v p) : 0 ≤ G t v p :=
    mul_nonneg (mul_nonneg (hζ0 _) (hζ0 _)) (le_max_left _ _)
  refine ⟨fun t u => pointIntegral (μ t u) 2 (G t u), fun t u P =>
    tendsto_pointIntegral hμ hk 2 hΦ t u P, fun t u => ?_, fun t u h => ?_, fun t u hμu h0 r' hr x'
      y' hx hy p z hp hz hl => ?_⟩
  · exact integral_nonneg fun z => integral_nonneg fun z' => hG0 t u _
  · have h1 : G t u = fun _ => 0 := funext fun p => by
      have hζr {x} (hx : ¬ a x ≤ r) : ζ x = 0 := by
        simp only [ζ, max_eq_left (sub_nonpos.2 (not_le.1 hx).le), min_eq_right zero_le_one]
      rw [hG]
      by_cases hp : a (u.toFun (p 0)) ≤ r
      · by_cases hz : a (u.toFun (p 1)) ≤ r
        · rw [max_eq_left, mul_zero]
          by_contra! h2
          obtain ⟨h2, h3⟩ := lt_min_iff.1 h2
          exact h _ _ hp hz ⟨(sub_pos.1 h2).le, (sub_pos.1 h3).le⟩
        · rw [hζr hz, mul_zero, zero_mul]
      · rw [hζr hp, zero_mul, zero_mul]
    show pointIntegral (μ t u) 2 (G t u) = 0
    rw [h1]
    simp [pointIntegral]
  · have := hμ.1 t u
    have : SecondCountableTopology (EuclideanHalfSpace 2) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) u.carrier
    have hζr {x} (hx : a x ≤ r') : 0 < ζ x :=
      lt_min one_pos (lt_max_of_lt_right (sub_pos.2 (hx.trans_lt hr)))
    have hc : Continuous (G t u) := hΦ.comp (continuous_pi fun i => continuous_pi fun j =>
      continuous_pi fun l => ((hk l).continuous t u).comp
        (by fun_prop : Continuous fun p : Fin 2 → u.carrier => (p i, p j)))
    refine (pointIntegral_pos hc (hG0 t u) (p := ![p, z]) ?_).ne' h0
    rw [hG]
    exact mul_pos (mul_pos (hζr hp) (hζr hz)) (lt_max_of_lt_right
      (lt_min (sub_pos.2 (hx.trans_le hl.1)) (sub_pos.2 (hl.2.trans_lt hy))))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {w : X → V}

/-- **Fully stable functions** of near maps with the same domain are near each other. -/
theorem IsFullyStable.eventually_exists_isHomeomorph [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ V] (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {F : ℝ → ∀ v : BareMap (range i), v.carrier → v.carrier → ℝ} (hF : IsFullyStable σ J F) (t : ℝ)
    (u : BareMap (range i)) (P : Finset u.carrier) {U : Set (u.carrier × X)} (hU : IsOpen U)
    (hU' : ∀ p, (p, u.toFun p) ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier →
        ∃ θ : u.carrier → q.2.1.carrier, IsHomeomorph θ ∧ (∀ p, (p, q.2.1.toFun (θ p)) ∈ U) ∧
          ∀ p z, |F q.1 q.2.1 (θ p) (θ z) - F t u p z| ≤ ε := by
  exact eventually_exists_of_isMatching hw hJ hσ hi hc (Q := fun q θ =>
    (∀ p, (p, q.2.1.toFun (θ p)) ∈ U) ∧ ∀ p z, |F q.1 q.2.1 (θ p) (θ z) - F t u p z| ≤ ε)
    fun ha e he => (he.eventually_mem U hU hU').and (hF t u P ha e he ε hε)

/-- **A gap persists** for near maps with the same domain. -/
theorem Sheets.HasGap.eventually [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {μ : ℝ → ∀ u : BareMap (range i), Measure u.carrier} {a κ : X → ℝ} {n : ℕ} {r x y t : ℝ}
    {u : BareMap (range i)}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (ha : IsWeight a κ) (hwin : ∀ t (u : BareMap (range i)) P,
      (nearly (σ t) (J t) u P).NeBot → IsWindow (a ∘ u.toFun)) (hμ : HasLimits σ J μ)
    (h : HasGap a κ μ n r x y t u) (P : Finset u.carrier) :
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier →
        HasGap a κ μ n r x y q.1 q.2.1 := by
  have hl := (isStable_link ha hwin hμ (n + 1)).continuous t u
  have hau : Continuous fun p => a (u.toFun p) := ha.continuous_left.comp u.continuous_toFun
  -- one of these numbers is positive everywhere
  let g (z : u.carrier × u.carrier) : ℝ := max (max (a (u.toFun z.1) - r) (a (u.toFun z.2) - r))
    (max (x - link a κ μ (n + 1) t u z.1 z.2) (link a κ μ (n + 1) t u z.1 z.2 - y))
  have hg : Continuous g := (((hau.comp continuous_fst).sub continuous_const).max
    ((hau.comp continuous_snd).sub continuous_const)).max
      ((continuous_const.sub hl).max (hl.sub continuous_const))
  have hg0 (z) : 0 < g z := by
    by_contra! hz
    obtain ⟨h1, h2⟩ := max_le_iff.1 hz
    obtain ⟨h1, h3⟩ := max_le_iff.1 h1
    obtain ⟨h2, h4⟩ := max_le_iff.1 h2
    exact h z.1 z.2 (sub_nonpos.1 h1) (sub_nonpos.1 h3) ⟨sub_nonpos.1 h2, sub_nonpos.1 h4⟩
  obtain ⟨ε, hε, hgε⟩ : ∃ ε > 0, ∀ z, ε ≤ g z := by
    obtain ⟨ε, hε, h1⟩ := isCompact_univ.exists_forall_le' hg.continuousOn (a := 0)
      fun z _ => hg0 z
    exact ⟨ε, hε, fun z => h1 z (mem_univ z)⟩
  have hU : IsOpen {x : u.carrier × X | |a x.2 - a (u.toFun x.1)| < ε / 2} :=
    isOpen_lt ((ha.continuous_left.comp continuous_snd).sub (hau.comp continuous_fst)).abs
      continuous_const
  filter_upwards [(isFullyStable_link ha hwin hμ n).eventually_exists_isHomeomorph hw hJ hσ hi hc t
    u P hU (fun p => by simpa using hε) (half_pos hε)] with q hq hχ
  obtain ⟨θ, hθ, h1, h2⟩ := hq hχ
  intro p z hp hz hl
  obtain ⟨p, rfl⟩ := hθ.surjective p
  obtain ⟨z, rfl⟩ := hθ.surjective z
  have h3 := abs_lt.1 (h1 p)
  have h4 := abs_lt.1 (h1 z)
  have h5 := abs_le.1 (h2 p z)
  refine (hgε (p, z)).not_gt (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_))
  · linarith
  · linarith
  · linarith [hl.1]
  · linarith [hl.2]

end BareCurves
