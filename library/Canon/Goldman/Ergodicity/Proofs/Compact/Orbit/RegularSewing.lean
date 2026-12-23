/-
Outside null projections the curve through two handles is regular somewhere on the orbit.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.MovedPair
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.MotionsKeep
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.PairMotions
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.PairTwists
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SingularSmall

/-!
# The curve through two handles on an orbit

Let `a, b, c, d` be the values of the generators of two neighbouring handles, regular, one pair
fixing only central vectors.  The value of the curve `y = b⁻¹ * c * d * c⁻¹` is a submersion on
representations where the second handle of the coordinates adapted to it fixes only central
vectors, and two small twists along `aᵢ` or `aⱼ`, then `bᵢ`, by fields and times taken from fixed
countable dense sets, move the representation to such a point.  So the parameters of a family at
which `y` is singular on the whole orbit lie among those at which one of countably many moved
families has a singular value of a submersive generator: their linear projections are null.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_rat_twists_pair_fixed`: the two twists.
* `Goldman.CompactErgodicity.Orbit.measure_image_forall_singular_sewingCurve_eq_zero`: the null
  projections.
-/

open Filter Function MeasureTheory Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {N : ℕ}
  {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  {B : E →L[ℝ] E →L[ℝ] ℝ}
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hpos : ∀ a : E, a ≠ 0 → 0 < B a a)
  {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E}
  (hΛ : ∀ k w, chartAd 𝓘(ℝ, E) k (Λ (ι k) w) = Λ (ι k) w)
  (hΛreg : ∀ k : G, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → ∀ x, chartAd 𝓘(ℝ, E) k x = x → ∃ w, Λ (ι k) w = x)

include hι hinj hB hpos hΛ hΛreg in
/-- The twists by fields from a dense sequence reach a direction whose centraliser the twisted
value fixes. -/
private theorem exists_dense_twist {h : G} (hreg : (∀ x y, chartAd 𝓘(ℝ, E) h x = x →
      chartAd 𝓘(ℝ, E) h y = y → structureForm 𝓘(ℝ, E) G x y = 0)) :
    ∃ (n : ℕ) (τ : E) (γ : ℝ → G),
      τ = Λ (ι h) (TopologicalSpace.denseSeq E n) ∧
      (∀ y, structureForm 𝓘(ℝ, E) G τ y = 0 → chartAd 𝓘(ℝ, E) h y = y) ∧
      Continuous γ ∧ γ 0 = 1 ∧ (∀ s, Commute h (γ s)) ∧
      (∀ s, ι (γ s) = NormedSpace.exp (s • repDeriv ι τ)) ∧
      ∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (γ r) w)
        (-structureForm 𝓘(ℝ, E) G τ (chartAd 𝓘(ℝ, E) (γ s) w)) s := by
  obtain ⟨τ₀, hτ₀, hτ₀'⟩ := exists_regular_fixed_vector B hB hpos hreg
  obtain ⟨w₀, rfl⟩ := hΛreg h hreg τ₀ hτ₀
  have hev := ((Λ (ι h)).continuous.tendsto w₀).eventually
    (eventually_commute_imp_fixed hreg hτ₀')
  obtain ⟨O, hO, hOo, hwO⟩ := eventually_nhds_iff.1 hev
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_mem_open hOo ⟨w₀, hwO⟩
  obtain ⟨γ, hγ, hγc, hγ0, -, hγfix, hγd⟩ :=
    exists_oneParameter_of_injective hι hinj (Λ (ι h) (TopologicalSpace.denseSeq E n))
  exact ⟨n, _, γ, rfl, hO _ hn (hΛ _ _), hγc, hγ0, (hγfix h).1 (hΛ _ _), hγ, hγd⟩

/-- Every eventual property of small non-zero times holds at a rational one. -/
private theorem exists_rat_of_eventually {p : ℝ → Prop} (hp : ∀ᶠ s in 𝓝[≠] (0 : ℝ), p s) :
    ∃ t : ℚ, p t := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hp)
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn hε
  exact ⟨t, h (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact ht') ht.ne'⟩

include hι hinj hB hsym hpos hΛ hΛreg in
/-- **Two twists.**  If the four values are regular and one pair fixes only central vectors, a
twist along `a` or along `c` and then one along `b`, by fields from a dense sequence at rational
times, leave only central vectors fixed by `d` and by the first generator of the second handle of
the coordinates adapted to `b⁻¹ * c * d * c⁻¹`. -/
theorem exists_rat_twists_pair_fixed {a b c d : G}
    (ha : (∀ x y, chartAd 𝓘(ℝ, E) a x = x →
      chartAd 𝓘(ℝ, E) a y = y → structureForm 𝓘(ℝ, E) G x y = 0))
    (hb : (∀ x y, chartAd 𝓘(ℝ, E) b x = x →
      chartAd 𝓘(ℝ, E) b y = y → structureForm 𝓘(ℝ, E) G x y = 0))
    (hc : (∀ x y, chartAd 𝓘(ℝ, E) c x = x →
      chartAd 𝓘(ℝ, E) c y = y → structureForm 𝓘(ℝ, E) G x y = 0))
    (hd : (∀ x y, chartAd 𝓘(ℝ, E) d x = x →
      chartAd 𝓘(ℝ, E) d y = y → structureForm 𝓘(ℝ, E) G x y = 0))
    (h : (∀ η, chartAd 𝓘(ℝ, E) a η = η →
      chartAd 𝓘(ℝ, E) b η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) ∨
      (∀ η, chartAd 𝓘(ℝ, E) c η = η →
        chartAd 𝓘(ℝ, E) d η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G)) :
    ∃ (i : Bool) (n₁ n₂ : ℕ) (t₁ t₂ : ℚ) (u₁ u₂ b' d' : G),
      ι u₁ = NormedSpace.exp ((t₁ : ℝ) •
        repDeriv ι (Λ (ι (bif i then a else c)) (TopologicalSpace.denseSeq E n₁))) ∧
      b' = (bif i then b * u₁ else b) ∧ d' = (bif i then d else d * u₁) ∧
      ι u₂ = NormedSpace.exp ((t₂ : ℝ) •
        repDeriv ι (Λ (ι b') (TopologicalSpace.denseSeq E n₂))) ∧
      ∀ η, chartAd 𝓘(ℝ, E) ((b'⁻¹ * (c * d' * c⁻¹))⁻¹ * (a * u₂ * c * d')) η = η →
        chartAd 𝓘(ℝ, E) d' η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hopen := isOpen_regular B hB hpos hsym
  have hconj : ∀ {k l : G}, (∀ x y, chartAd 𝓘(ℝ, E) l x = x →
      chartAd 𝓘(ℝ, E) l y = y → structureForm 𝓘(ℝ, E) G x y = 0) →
      (∀ x y, chartAd 𝓘(ℝ, E) (k * l * k⁻¹) x = x →
        chartAd 𝓘(ℝ, E) (k * l * k⁻¹) y = y → structureForm 𝓘(ℝ, E) G x y = 0) :=
    fun {k l} hl x y hx hy => by
    have h' : ∀ z, chartAd 𝓘(ℝ, E) (k * l * k⁻¹) z = z →
        chartAd 𝓘(ℝ, E) l (chartAd 𝓘(ℝ, E) k⁻¹ z) = chartAd 𝓘(ℝ, E) k⁻¹ z := fun z hz => by
      conv_rhs => rw [← hz]
      rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, ← ContinuousLinearMap.comp_apply,
        ← chartAd_mul]
      group
    have h := hl _ _ (h' x hx) (h' y hy)
    rw [← chartAd_structureForm] at h
    rw [← chartAd_apply_inv 𝓘(ℝ, E) k (structureForm 𝓘(ℝ, E) G x y), h, map_zero]
  -- the second twist, from values with `b` and `c * d * c⁻¹` fixing only central vectors
  have stage : ∀ b' d' : G, (∀ x y, chartAd 𝓘(ℝ, E) b' x = x →
      chartAd 𝓘(ℝ, E) b' y = y → structureForm 𝓘(ℝ, E) G x y = 0) →
      (∀ x y, chartAd 𝓘(ℝ, E) d' x = x →
        chartAd 𝓘(ℝ, E) d' y = y → structureForm 𝓘(ℝ, E) G x y = 0) →
      (∀ μ, chartAd 𝓘(ℝ, E) b' μ = μ → chartAd 𝓘(ℝ, E) (c * d' * c⁻¹) μ = μ →
        μ ∈ centerSubmodule 𝓘(ℝ, E) G) →
      ∃ (n₂ : ℕ) (t₂ : ℚ) (u₂ : G), ι u₂ = NormedSpace.exp ((t₂ : ℝ) •
          repDeriv ι (Λ (ι b') (TopologicalSpace.denseSeq E n₂))) ∧
        ∀ η, chartAd 𝓘(ℝ, E) ((b'⁻¹ * (c * d' * c⁻¹))⁻¹ * (a * u₂ * c * d')) η = η →
          chartAd 𝓘(ℝ, E) d' η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G := fun b' d' hb' hd' hbq => by
    obtain ⟨n₂, τ, γ, rfl, hτ, -, h0, -, hγ, hγd⟩ :=
      exists_dense_twist hι hinj hB hpos hΛ hΛreg hb'
    obtain ⟨t, ht⟩ := exists_rat_of_eventually (eventually_moved_pair B hB hsym hpos
      (a := (c * d' * c⁻¹)⁻¹ * b' * a) hd' hbq hτ h0 hγd)
    refine ⟨n₂, t, γ t, hγ t, fun η hη hdη => ht η ?_ hdη⟩
    rw [show (b'⁻¹ * (c * d' * c⁻¹))⁻¹ * (a * γ t * c * d') =
        (c * d' * c⁻¹)⁻¹ * b' * a * γ t * c * d' by group, chartAd_mul,
      ContinuousLinearMap.comp_apply, hdη] at hη
    exact hη
  rcases h with hab | hcd
  · obtain ⟨n₁, τ, γ, rfl, hτ, hγc, h0, -, hγ, hγd⟩ :=
      exists_dense_twist hι hinj hB hpos hΛ hΛreg ha
    have hr : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ x y, chartAd 𝓘(ℝ, E) (b * γ s) x = x →
        chartAd 𝓘(ℝ, E) (b * γ s) y = y → structureForm 𝓘(ℝ, E) G x y = 0 :=
      mem_nhdsWithin_of_mem_nhds ((hopen.preimage ((continuous_const_mul b).comp hγc)).mem_nhds
        (by simpa [h0] using hb))
    obtain ⟨t, ht, htr⟩ := exists_rat_of_eventually
      ((eventually_moved_left B hB hsym hpos (hconj hd) hτ hab h0 hγd).and hr)
    obtain ⟨n₂, t₂, u₂, hu₂, h₂⟩ := stage _ d htr hd ht
    exact ⟨true, n₁, n₂, t, t₂, γ t, u₂, _, d, hγ t, rfl, rfl, hu₂, h₂⟩
  · obtain ⟨n₁, τ, γ, rfl, hτ, hγc, h0, hcomm, hγ, hγd⟩ :=
      exists_dense_twist hι hinj hB hpos hΛ hΛreg hc
    have hr : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ x y, chartAd 𝓘(ℝ, E) (d * γ s) x = x →
        chartAd 𝓘(ℝ, E) (d * γ s) y = y → structureForm 𝓘(ℝ, E) G x y = 0 :=
      mem_nhdsWithin_of_mem_nhds ((hopen.preimage ((continuous_const_mul d).comp hγc)).mem_nhds
        (by simpa [h0] using hd))
    obtain ⟨t, ht, htr⟩ := exists_rat_of_eventually
      ((eventually_moved_right B hB hsym hpos hb hτ hcd h0 hcomm hγd).and hr)
    obtain ⟨n₂, t₂, u₂, hu₂, h₂⟩ := stage b _ hb htr ht
    exact ⟨false, n₁, n₂, t, t₂, γ t, u₂, b, _, hγ t, rfl, rfl, hu₂, h₂⟩

variable (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g) (hΛa : AnalyticOnNhd ℝ Λ univ)
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ρ : P → (π →* G)}

omit [T2Space G] [CompactSpace G] [ConnectedSpace G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [FiniteDimensional ℝ E] in
include hinj in
/-- The four letters after a twist along the first or the third curve and then one along the
second, when the twisting elements realise the fields. -/
private theorem pairValues_two_twists {x y : Fin 4 → G} {i : Bool} {w₁ w₂ : E} {t₁ t₂ : ℝ}
    {u₁ u₂ : G}
    (hu₁ : ι u₁ = NormedSpace.exp (t₁ • repDeriv ι (Λ (ι (bif i then x 0 else x 2)) w₁)))
    (hu₂ : ι u₂ = NormedSpace.exp
      (t₂ • repDeriv ι (Λ (ι (bif i then x 1 * u₁ else x 1)) w₂)))
    (hy : ι ∘ y = twistFlow (repDeriv ι) (fun v M => Λ M v) (1, w₂) t₂
      (twistFlow (repDeriv ι) (fun v M => Λ M v) (bif i then 0 else 2, w₁) t₁ (ι ∘ x))) :
    y 0 = x 0 * u₂ ∧ y 1 = (bif i then x 1 * u₁ else x 1) ∧ y 2 = x 2 ∧
      y 3 = (bif i then x 3 else x 3 * u₁) := by
  have h0 := congrFun hy 0
  have h1 := congrFun hy 1
  have h2 := congrFun hy 2
  have h3 := congrFun hy 3
  cases i <;>
    · simp [twistFlow, frame, curve, twistBy] at hu₁ hu₂ h0 h1 h2 h3 ⊢
      exact ⟨hinj (by simp [h0, hu₁, hu₂]), hinj (by simp [h1, hu₁]), hinj h2,
        hinj (by simp [h3, hu₁])⟩

include hι hinj hunit hB hsym hpos hΛ hΛreg hΛa in
/-- **Singular on the whole orbit has null projections.**  In a smooth family of representations,
the parameters at which all cocycles are velocities, the letters of two neighbouring handles are
regular, one of the handles fixes only central vectors and the value of the curve through both is
singular at every point of the orbit of the pair have null images under every linear map to a
space of dimension at least that of the parameters less two. -/
theorem measure_image_forall_singular_sewingCurve_eq_zero {V : Set P} (hV : IsOpen V)
    (hρ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) y)
    (p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1})
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [ν.IsAddHaarMeasure] (L : P →L[ℝ] Y)
    (hdim : finrank ℝ P ≤ finrank ℝ Y + 2) :
    ν (L '' {z ∈ V | (∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ z a) (u b)) →
        ∃ v, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) z v) ∧
      ((∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl p.1.1)) x = x →
          chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl p.1.1)) y = y →
            structureForm 𝓘(ℝ, E) G x y = 0) ∧
        (∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr p.1.1)) x = x →
          chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr p.1.1)) y = y →
            structureForm 𝓘(ℝ, E) G x y = 0) ∧
        (∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl p.1.2)) x = x →
          chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl p.1.2)) y = y →
            structureForm 𝓘(ℝ, E) G x y = 0) ∧
        (∀ x y, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr p.1.2)) x = x →
          chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr p.1.2)) y = y →
            structureForm 𝓘(ℝ, E) G x y = 0)) ∧
      ((∀ η, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl p.1.1)) η = η →
          chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr p.1.1)) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) ∨
        (∀ η, chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inl p.1.2)) η = η →
          chartAd 𝓘(ℝ, E) (genValues e (ρ z) (.inr p.1.2)) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G)) ∧
      ∀ (w : List ((Fin 5 × E) × ℝ)) ψ,
        ι ∘ genValues e ψ = (w.map fun a => ((p, a.1), a.2)).foldr
            (fun q y => pairFlow (repDeriv ι) (fun v M => Λ M v) q.1 q.2 y)
            (ι ∘ genValues e (ρ z)) →
        ¬ ∀ x y,
          chartAd 𝓘(ℝ, E) ((genValues e ψ (.inr p.1.1))⁻¹ * (genValues e ψ (.inl p.1.2) *
            genValues e ψ (.inr p.1.2) * (genValues e ψ (.inl p.1.2))⁻¹)) x = x →
          chartAd 𝓘(ℝ, E) ((genValues e ψ (.inr p.1.1))⁻¹ * (genValues e ψ (.inl p.1.2) *
            genValues e ψ (.inr p.1.2) * (genValues e ψ (.inl p.1.2))⁻¹)) y = y →
          structureForm 𝓘(ℝ, E) G x y = 0}) = 0 := by
  have hne : p.1.1 ≠ p.1.2 := fst_ne_snd p
  obtain ⟨Φ, hΦ, -, -, -, hΦs⟩ := exists_pairMotion hι hinj hunit e hΛ hΛa
  obtain ⟨e', -, hBi, hAj, hBj, -⟩ := exists_sewingCurve_equiv e p.2
  let wd : Bool × ℕ × ℕ × ℚ × ℚ →
      Fin 2 → ({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × E)) := fun k =>
    ![(p, (1, TopologicalSpace.denseSeq E k.2.2.1)),
      (p, (bif k.1 then 0 else 2, TopologicalSpace.denseSeq E k.2.1))]
  let tm : Bool × ℕ × ℕ × ℚ × ℚ → Fin 2 → ℝ := fun k => ![(k.2.2.2.2 : ℝ), (k.2.2.2.1 : ℝ)]
  let τ : Bool × ℕ × ℕ × ℚ × ℚ → P → (π →* G) := fun k z =>
    Φ (List.ofFn fun l => (wd k l, tm k l)) (ρ z)
  let s : OffHandle p.1.2 := ⟨.inr p.1.1, hne⟩
  refine measure_mono_null (t := ⋃ k, L '' {y ∈ V |
      (∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ k y a) (u b)) →
        ∃ v X, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ k q γ) y v +
          (X - chartAd 𝓘(ℝ, E) (τ k y γ) X)) ∧
      (∀ η, chartAd 𝓘(ℝ, E) (τ k y (e'.symm (surfaceA g p.1.2))) η = η →
        chartAd 𝓘(ℝ, E) (τ k y (e'.symm (surfaceB g p.1.2))) η = η →
        η ∈ centerSubmodule 𝓘(ℝ, E) G) ∧
      ∃ a b, chartAd 𝓘(ℝ, E) (genValues e' (τ k y) s.1) a = a ∧
        chartAd 𝓘(ℝ, E) (genValues e' (τ k y) s.1) b = b ∧
          structureForm 𝓘(ℝ, E) G a b ≠ 0}) ?_
    (measure_iUnion_null fun k => measure_image_singular_genValue_eq_zero e' hB hsym hpos hV
      (fun y hy γ => hΦs 2 (wd k) (fun _ => tm k) ρ y contDiffAt_const (hρ y hy) γ) s ν L hdim)
  rintro _ ⟨z, ⟨hzV, hspan, ⟨hra, hrb, hrc, hrd⟩, hirr, hsing⟩, rfl⟩
  obtain ⟨i, n₁, n₂, t₁, t₂, u₁, u₂, b', d', hu₁, rfl, rfl, hu₂, hfix⟩ :=
    exists_rat_twists_pair_fixed hι hinj hB hsym hpos hΛ hΛreg hra hrb hrc hrd hirr
  set k : Bool × ℕ × ℕ × ℚ × ℚ := (i, n₁, n₂, t₁, t₂)
  have hι' : ∀ ψ : π →* G, pairValues p.1 (ι ∘ genValues e ψ) =
      ι ∘ pairValues p.1 (genValues e ψ) := fun ψ => by
    ext l
    fin_cases l <;> rfl
  have hv := congrArg (pairValues p.1) (hΦ (List.ofFn fun l => (wd k l, tm k l)) (ρ z))
  simp only [k, wd, tm, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Matrix.cons_val_zero, Matrix.cons_val_succ, pairFlow, pairValues_withPair hne, hι'] at hv
  obtain ⟨hva, hvb, hvc, hvd⟩ :
      genValues e (τ k z) (.inl p.1.1) = genValues e (ρ z) (.inl p.1.1) * u₂ ∧
      genValues e (τ k z) (.inr p.1.1) =
        (bif i then genValues e (ρ z) (.inr p.1.1) * u₁ else genValues e (ρ z) (.inr p.1.1)) ∧
      genValues e (τ k z) (.inl p.1.2) = genValues e (ρ z) (.inl p.1.2) ∧
      genValues e (τ k z) (.inr p.1.2) =
        (bif i then genValues e (ρ z) (.inr p.1.2) else genValues e (ρ z) (.inr p.1.2) * u₁) :=
    pairValues_two_twists hinj (x := pairValues p.1 (genValues e (ρ z)))
      (y := pairValues p.1 (genValues e (τ k z))) hu₁ hu₂ (by simpa [τ, k, wd, tm] using hv)
  refine mem_iUnion.2 ⟨k, mem_image_of_mem L ⟨hzV, fun u hu =>
    ((forall_cocycle_velocity_pairMotion e hι hinj hunit hΛ hΛa hΦ (hρ z hzV) hspan
      (List.ofFn fun l => (wd k l, tm k l))).2 u hu).elim fun v hv =>
        ⟨v, 0, fun γ => by simp [hv γ, τ]⟩,
    fun η h₁ h₂ => hfix η ?_ ?_, ?_⟩⟩
  · rw [hAj] at h₁
    rw [← hvd, ← hvb, ← hva, ← hvc]
    simpa [genValues, surfaceA, surfaceB] using h₁
  · rw [hBj] at h₂
    rw [← hvd]
    exact h₂
  · have hwd : (List.ofFn fun l => ((wd k l).2, tm k l)).map (fun a => ((p, a.1), a.2)) =
        List.ofFn fun l => (wd k l, tm k l) := by simp [wd, List.ofFn_succ]
    have hy := hsing _ _ ((hΦ (List.ofFn fun l => (wd k l, tm k l)) (ρ z)).trans (by rw [hwd]))
    push Not at hy
    obtain ⟨x, y, hx, hy', hxy⟩ := hy
    have hval : genValues e' (τ k z) s.1 = ((genValues e (τ k z) (.inr p.1.1))⁻¹ *
        (genValues e (τ k z) (.inl p.1.2) * genValues e (τ k z) (.inr p.1.2) *
          (genValues e (τ k z) (.inl p.1.2))⁻¹))⁻¹ := by
      change τ k z (e'.symm (surfaceB g p.1.1)) = _
      rw [hBi]
      simp [genValues, surfaceA, surfaceB]
    have hinv : ∀ {w : G} {v : E}, chartAd 𝓘(ℝ, E) w v = v → chartAd 𝓘(ℝ, E) w⁻¹ v = v :=
      fun {w v} h => by
        conv_lhs => rw [← h]
        simpa using chartAd_apply_inv 𝓘(ℝ, E) w⁻¹ v
    exact ⟨x, y, hval ▸ hinv hx, hval ▸ hinv hy', hxy⟩

end Goldman.CompactErgodicity.Orbit
