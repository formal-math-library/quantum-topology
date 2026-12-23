/-
Spliced borders frame spliced normal forms.
-/
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingPieces
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingSplicing
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ModelSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Potentials
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Framings by spliced borders

Framings of finitely many compact families of Fredholm operators, moved to centres, together frame
every operator whose coefficients are spliced from the moved ones with small slopes and a wide
window; the inverse of the bordered operator is bounded independently of the centres and close to
the patched one.

## Main definitions

* `FloerAnalysis.Orientation.IsFredholmField`: coefficients of a realised Fredholm operator.
* `FloerAnalysis.Orientation.IsSplicedBorder`: a border made of moved blocks.

## Main results

* `FloerAnalysis.Orientation.exists_bound_of_bijective`: bounds on inverses over compact sets.
* `FloerAnalysis.Orientation.exists_inverse_of_isSplicing`: the framing and its inverse.
-/

open Set Filter MeasureTheory SingularInstanton
open scoped ENNReal Topology

noncomputable section

namespace FloerAnalysis.Orientation

open HeegaardFloer (stripTargets stripSections stripForms stripShift StripBorder)

/-- A family of fields, each bounded on the strip and varying continuously, uniformly on the strip,
is bounded over a compact set of parameters. -/
theorem IsSupContinuous.exists_bound {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F]
    {A : P → ℝ × ℝ → F} {K : Set P} (hc : IsSupContinuous A K) (hK : IsCompact K)
    (hb : ∀ τ ∈ K, ∃ C, ∀ q ∈ HeegaardFloer.strip, ‖A τ q‖ ≤ C) :
    ∃ Λ, 0 ≤ Λ ∧ ∀ τ ∈ K, ∀ q ∈ HeegaardFloer.strip, ‖A τ q‖ ≤ Λ := by
  suffices h : ∃ Λ, ∀ τ ∈ K, ∀ q ∈ HeegaardFloer.strip, ‖A τ q‖ ≤ Λ by
    obtain ⟨Λ, hΛ⟩ := h
    exact ⟨max Λ 0, le_max_right _ _, fun τ hτ q hq => (hΛ τ hτ q hq).trans (le_max_left _ _)⟩
  refine hK.induction_on (p := fun s => ∃ Λ, ∀ τ ∈ s, ∀ q ∈ HeegaardFloer.strip, ‖A τ q‖ ≤ Λ)
    ⟨0, fun τ hτ => absurd hτ (notMem_empty τ)⟩
    (fun s t hst ⟨C, hC⟩ => ⟨C, fun τ hτ => hC τ (hst hτ)⟩) ?_ fun τ₀ hτ₀ => ?_
  · rintro s t ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨max C C', ?_⟩
    rintro τ (hτ | hτ) q hq
    exacts [(hC τ hτ q hq).trans (le_max_left _ _), (hC' τ hτ q hq).trans (le_max_right _ _)]
  · obtain ⟨C, hC⟩ := hb τ₀ hτ₀
    exact ⟨_, hc τ₀ hτ₀ 1 one_pos, C + 1, fun τ hτ q hq =>
      (norm_le_norm_add_norm_sub' _ (A τ₀ q)).trans (add_le_add (hC q hq) (hτ q hq))⟩

/-- Over a compact set of bijective operators the inverses are bounded. -/
theorem exists_bound_of_bijective {P X Y : Type*} [TopologicalSpace P] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {K : Set P} (hK : IsCompact K) {B : P → X →L[ℝ] Y} (hc : ContinuousOn B K)
    (hb : ∀ τ ∈ K, Function.Bijective (B τ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ K, ∀ x, ‖x‖ ≤ C * ‖B τ x‖ := by
  suffices h : ∃ C : ℝ, ∀ τ ∈ K, ∀ x, ‖x‖ ≤ C * ‖B τ x‖ by
    obtain ⟨C, hC⟩ := h
    exact ⟨max C 0, le_max_right _ _, fun τ hτ x =>
      (hC τ hτ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  refine hK.induction_on (p := fun s => ∃ C : ℝ, ∀ τ ∈ s, ∀ x, ‖x‖ ≤ C * ‖B τ x‖)
    ⟨0, fun τ hτ => absurd hτ (notMem_empty τ)⟩
    (fun s t hst ⟨C, hC⟩ => ⟨C, fun τ hτ => hC τ (hst hτ)⟩) ?_ fun τ₀ hτ₀ => ?_
  · rintro s t ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨max C C', ?_⟩
    rintro τ (hτ | hτ) x
    exacts [(hC τ hτ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      (hC' τ hτ x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))]
  · let e := ContinuousLinearEquiv.ofBijective (B τ₀) (LinearMap.ker_eq_bot.2 (hb τ₀ hτ₀).1)
      (LinearMap.range_eq_top.2 (hb τ₀ hτ₀).2)
    set c := ‖(e.symm : Y →L[ℝ] X)‖
    refine ⟨{τ | ‖B τ - B τ₀‖ < 1 / (2 * (c + 1))}, ?_, 2 * (c + 1), fun τ hτ x => ?_⟩
    · refine (hc τ₀ hτ₀).eventually (p := fun L => ‖L - B τ₀‖ < 1 / (2 * (c + 1))) ?_
      filter_upwards [Metric.ball_mem_nhds (B τ₀) (show 0 < 1 / (2 * (c + 1)) by positivity)]
        with L hL
      simpa [Metric.mem_ball, dist_eq_norm] using hL
    · have h1 : ‖x‖ ≤ c * ‖B τ₀ x‖ := by
        simpa [e] using (e.symm : Y →L[ℝ] X).le_opNorm (B τ₀ x)
      have h2 : ‖B τ₀ x‖ ≤ ‖B τ x‖ + 1 / (2 * (c + 1)) * ‖x‖ :=
        (norm_le_norm_add_norm_sub _ _).trans
          (add_le_add le_rfl ((B τ - B τ₀).le_of_opNorm_le hτ.le x))
      have h3 : c * (1 / (2 * (c + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      nlinarith [norm_nonneg x, norm_nonneg (B τ x), norm_nonneg (e.symm : Y →L[ℝ] X),
        mul_le_mul_of_nonneg_left h2 (norm_nonneg (e.symm : Y →L[ℝ] X)),
        mul_le_mul_of_nonneg_right h3 (norm_nonneg x)]

/-- The bordered operator on a good unknown is the bordered map. -/
theorem Realisation.bordered_emb {U T W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} (R : Realisation U0 T0 Q0 W E)
    {D : U → T} {L : W →L[ℝ] E} (hR : R.Realises D L) (b : Border U T) (hψ : ∀ j, b.ψ j ∈ T0)
    {ℓ : Fin b.n → W →L[ℝ] ℝ} (hℓ : ∀ i, ∀ u : U0, b.Q u i = ℓ i (R.emb u)) (u : U0)
    (q : Fin b.m → ℝ) :
    ∃ h : (Border.extend D b.ψ b.Q b.M ((u : U), q)).1 ∈ T0,
      bordered L (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M (R.emb u, q) =
        (R.tgt ⟨_, h⟩, (Border.extend D b.ψ b.Q b.M ((u : U), q)).2) := by
  have h : D u + ∑ j, q j • b.ψ j ∈ T0 :=
    T0.add_mem (hR.mapsTo u) (T0.sum_mem fun j _ => T0.smul_mem _ (hψ j))
  refine ⟨h, Prod.ext ?_ ?_⟩
  · have e : (⟨D u + ∑ j, q j • b.ψ j, h⟩ : T0) =
        ⟨D u, hR.mapsTo u⟩ + ∑ j, q j • (⟨b.ψ j, hψ j⟩ : T0) := Subtype.ext (by simp)
    show (bordered L _ ℓ b.M (R.emb u, q)).1 = R.tgt ⟨D u + ∑ j, q j • b.ψ j, h⟩
    rw [bordered_apply, e, map_add, map_sum, hR.comm]
    simp only [map_smul]
  · funext i
    simp [bordered_apply, Border.extend, hℓ]

variable {d : ℕ}

/-- The coefficients `A` and `B` are continuous and bounded on the strip, and their operator on
sections of class `W^{1,p}` realises the operator on decaying sections and is Fredholm. -/
structure IsFredholmField (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  continuousOn_lead : ContinuousOn A HeegaardFloer.strip
  continuousOn_zero : ContinuousOn B HeegaardFloer.strip
  exists_bound : ∃ C, ∀ q ∈ HeegaardFloer.strip, ‖A q‖ ≤ C ∧ ‖B q‖ ≤ C
  realises : (stripRealisation (d := d) hp hp').Realises (fieldOperator A B)
    (fieldMap (p := p) A B)
  isFredholm : (fieldMap (p := p) A B).IsFredholm

/-- A normal form has Fredholm coefficients. -/
theorem IsPotential.isFredholmField {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {a b : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) :
    IsFredholmField p hp hp' (fun _ => Gauge.mulI d) S where
  continuousOn_lead := continuousOn_const
  continuousOn_zero := hS.contDiffOn.continuousOn
  exists_bound := hS.exists_bound.elim fun C hC => ⟨max ‖Gauge.mulI d‖ C,
    fun q hq => ⟨le_max_left _ _, (hC q hq).trans (le_max_right _ _)⟩⟩
  realises := realises_modelOperator hp hp' ha hb hS
  isFredholm := (isFredholm_index_modelOperator hp hp' ha hb hS).1

/-- The border `G` consists of the blocks `b i` moved to the centres `x i`. -/
structure IsSplicedBorder {ι : Type*} (G : StripBorder d) (b : ι → StripBorder d) (x : ι → ℝ)
    (pos : ∀ i, Fin (b i).m → Fin G.m) (posn : ∀ i, Fin (b i).n → Fin G.n) : Prop where
  bijective_m : Function.Bijective fun z : Σ i, Fin (b i).m => pos z.1 z.2
  bijective_n : Function.Bijective fun z : Σ i, Fin (b i).n => posn z.1 z.2
  ψ_eq : ∀ i j, G.ψ (pos i j) = stripShift (x i) ((b i).ψ j)
  Q_eq : ∀ i j u, G.Q u (posn i j) = (b i).Q (stripShift (-x i) u) j
  M_eq : ∀ i j l, G.M (posn i j) (pos i l) = (b i).M j l
  M_eq_zero : ∀ i k j l, i ≠ k → G.M (posn i j) (pos k l) = 0

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} {G : StripBorder d} {b : ι → StripBorder d}
  {x : ι → ℝ} {pos : ∀ i, Fin (b i).m → Fin G.m} {posn : ∀ i, Fin (b i).n → Fin G.n}

/-- The bounded forms of a spliced border. -/
theorem IsSplicedBorder.exists_forms (hG : IsSplicedBorder G b x pos posn) (hp' : p ≠ ⊤)
    {ℓ : ∀ i, Fin (b i).n → TR.StripSections d p →L[ℝ] ℝ}
    (hℓ : ∀ i j, ∀ u : sectionSubmodule d, (b i).Q u j = ℓ i j (sectionEmb hp' u)) :
    ∃ ℓG : Fin G.n → TR.StripSections d p →L[ℝ] ℝ,
      (∀ i j v, ℓG (posn i j) (moveSection (x i) v) = ℓ i j v) ∧
      ∀ k, ∀ u : sectionSubmodule d, G.Q u k = ℓG k (sectionEmb hp' u) := by
  let e := Equiv.ofBijective _ hG.bijective_n
  let back : ℝ → TR.StripSections d p →L[ℝ] TR.StripSections d p := fun c =>
    (moveSection (d := d) (p := p) (-c)).toContinuousLinearEquiv
  let ℓG : Fin G.n → TR.StripSections d p →L[ℝ] ℝ := fun k =>
    (ℓ (e.symm k).1 (e.symm k).2).comp (back (x (e.symm k).1))
  have key : ∀ i j v, ℓG (posn i j) v = ℓ i j (moveSection (-x i) v) := fun i j v =>
    congrArg (fun z : Σ i, Fin (b i).n => ℓ z.1 z.2 (moveSection (-x z.1) v))
      (e.symm_apply_apply ⟨i, j⟩)
  refine ⟨ℓG, fun i j v => by rw [key, moveSection_neg_moveSection], fun k u => ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := hG.bijective_n.2 k
  rw [hG.Q_eq, key, ← sectionEmb_stripShift hp' (-x i) u (stripShift_mem_stripSections _ u.2)]
  exact hℓ i j ⟨_, stripShift_mem_stripSections (-x i) u.2⟩

/-- The vectors of a spliced border are admitted. -/
theorem IsSplicedBorder.ψ_mem (hG : IsSplicedBorder G b x pos posn)
    (hψ : ∀ i j, (b i).ψ j ∈ stripTargets d) (k : Fin G.m) : G.ψ k ∈ stripTargets d := by
  obtain ⟨⟨i, j⟩, rfl⟩ := hG.bijective_m.2 k
  rw [hG.ψ_eq]
  exact stripShift_mem_stripTargets _ (hψ i j)

/-- The equations of a spliced border are evaluations. -/
theorem IsSplicedBorder.Q_mem (hG : IsSplicedBorder G b x pos posn)
    (hQ : ∀ i j, (fun u => (b i).Q u j) ∈ stripForms d) (k : Fin G.n) :
    (fun u => G.Q u k) ∈ stripForms d := by
  obtain ⟨⟨i, j⟩, rfl⟩ := hG.bijective_n.2 k
  obtain ⟨q, l, hq, hl⟩ := hQ i j
  refine ⟨(q.1, q.2 + x i), l, ⟨hq.1, mem_univ _⟩, funext fun u => ?_⟩
  rw [hG.Q_eq]
  refine (congrFun hl (stripShift (-x i) u)).trans ?_
  simp [stripShift]

/-- The levels of a spliced border add up. -/
theorem IsSplicedBorder.m_eq [Fintype ι] (hG : IsSplicedBorder G b x pos posn) :
    G.m = ∑ i, (b i).m := by
  simpa using (Fintype.card_congr (Equiv.ofBijective _ hG.bijective_m)).symm

set_option maxHeartbeats 800000 in
-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **Framings by spliced borders.**  The bound `C` on the inverse does not depend on the slope,
and for small slope and a wide window the patched inverse is `ε`-close to it. -/
theorem exists_inverse_of_isSplicing (hp : 2 < p) (hp' : p ≠ ⊤) {P : Type*} [TopologicalSpace P]
    {K : Set P} (hK : IsCompact K) [Fintype ι] [DecidableEq ι]
    {A B : ι → P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hF : ∀ i, ∀ τ ∈ K, IsFredholmField p hp hp' (A i τ) (B i τ))
    (hcA : ∀ i, IsSupContinuous (A i) K) (hcB : ∀ i, IsSupContinuous (B i) K) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i, ∀ τ ∈ K, ∀ q ∈ HeegaardFloer.strip, ‖A i τ q‖ ≤ Λ)
    (b : ι → StripBorder d) (hb : ∀ i, ∀ τ ∈ K, (b i).IsFraming (fieldOperator (A i τ) (B i τ))
      (stripSections d) (stripTargets d) (stripForms d))
    (hψ : ∀ i j, (b i).ψ j ∈ stripTargets d)
    {ℓ : ∀ i, Fin (b i).n → TR.StripSections d p →L[ℝ] ℝ}
    (hℓ : ∀ i j, ∀ u : sectionSubmodule d, (b i).Q u j = ℓ i j (sectionEmb hp' u)) {ρ : ℝ}
    (hwin : ∀ i j, ∀ v w : TR.StripSections d p,
      (∀ q ∈ HeegaardFloer.strip, |q.2| ≤ ρ → CR.rep v q = CR.rep w q) → ℓ i j v = ℓ i j w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∃ η > 0, ∃ w : ℝ, ∀ τ ∈ K, ∀ FA FB,
      IsFredholmField p hp hp' FA FB → (∀ q ∈ HeegaardFloer.strip, ‖FA q‖ ≤ Λ) →
      ∀ (x : ι → ℝ) χ φ (h : IsSplicing (fun q => (FA q, FB q))
        (fun i q => (A i τ q, B i τ q)) x χ φ η w),
      ∀ (G : StripBorder d) (pos : ∀ i, Fin (b i).m → Fin G.m)
        (posn : ∀ i, Fin (b i).n → Fin G.n) (hG : IsSplicedBorder G b x pos posn),
      G.IsFraming (fieldOperator FA FB) (stripSections d) (stripTargets d) (stripForms d) ∧
        ∀ (ℓG : Fin G.n → TR.StripSections d p →L[ℝ] ℝ),
        (∀ i j v, ℓG (posn i j) (moveSection (x i) v) = ℓ i j v) →
        ∃ E : (TR.StripSections d p × (Fin G.m → ℝ)) ≃L[ℝ] StripLp d p × (Fin G.n → ℝ),
          (∀ z, E z = bordered (fieldMap (p := p) FA FB)
            (fun k => targetEmb hp' ⟨G.ψ k, hG.ψ_mem hψ k⟩) ℓG G.M z) ∧
          (∀ y, ‖E.symm y‖ ≤ C * ‖y‖) ∧
          ∀ i z, ‖E (cutSection (h.isCutoff i) (moveSection (x i) z.1),
              blockInclusion hG.bijective_m i z.2) -
            (cutTarget (h.isCutoff i) (moveTarget (x i)
                (bordered (fieldMap (p := p) (A i τ) (B i τ))
                  (fun j => targetEmb hp' ⟨(b i).ψ j, hψ i j⟩) (ℓ i) (b i).M z).1),
              blockInclusion hG.bijective_n i (bordered (fieldMap (p := p) (A i τ) (B i τ))
                (fun j => targetEmb hp' ⟨(b i).ψ j, hψ i j⟩) (ℓ i) (b i).M z).2)‖ ≤ ε * ‖z‖ := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) (p := p) hp hp'
    (fun _ : ℝ => CR.realSubspace d) (fun _ : ℝ => CR.realSubspace d)
  let e : ∀ i, Fin (b i).m → StripLp d p := fun i j => targetEmb hp' ⟨(b i).ψ j, hψ i j⟩
  let Bd : ∀ i, P → TR.StripSections d p × (Fin (b i).m → ℝ) →L[ℝ]
      StripLp d p × (Fin (b i).n → ℝ) := fun i τ =>
    bordered (fieldMap (p := p) (A i τ) (B i τ)) (e i) (ℓ i) (b i).M
  have hbij : ∀ i, ∀ τ ∈ K, Function.Bijective (Bd i τ) := fun i τ hτ =>
    ((stripRealisation (d := d) hp hp').isFraming_iff (hF i τ hτ).realises
      (hF i τ hτ).isFredholm (b i) (hψ i) (hb i τ hτ).2.1 (ℓ i) (hℓ i)).1 (hb i τ hτ)
  have hcont : ∀ i, ContinuousOn (Bd i) K := fun i =>
    (continuous_bordered (e i) (ℓ i) (b i).M).comp_continuousOn
      (continuousOn_linOperator_of_isSupContinuous (fun τ hτ => (hF i τ hτ).continuousOn_lead)
        (fun τ hτ => (hF i τ hτ).continuousOn_zero) (fun τ hτ => (hF i τ hτ).exists_bound)
        (hcA i) (hcB i))
  choose c hc0 hcBd using fun i => exists_bound_of_bijective hK (hcont i) (hbij i)
  let M₀ := ∑ i, c i
  have hM₀ : 0 ≤ M₀ := Finset.sum_nonneg fun i _ => hc0 i
  refine ⟨2 * Fintype.card ι * 2 * 2 * M₀, by positivity, fun ε hε => ?_⟩
  let N := ∑ i, (b i).m
  let θ := min ε (1 / (4 * Fintype.card ι * M₀ + 4))
  have hθ : 0 < θ := lt_min hε (by positivity)
  let η := min 1 (θ / (2 * (Λ + 1)))
  let δ := θ / (2 * (N + 1))
  have hsum : η * Λ + (N : ℝ) * δ ≤ θ := by
    have h2 : η * Λ ≤ θ / 2 := by
      calc η * Λ ≤ θ / (2 * (Λ + 1)) * (Λ + 1) :=
            mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one) hΛ0 (by positivity)
        _ = θ / 2 := by field_simp
    have h1 : (N : ℝ) * δ ≤ θ / 2 := by
      simp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  choose r hr using fun (i : ι) (j : Fin (b i).m) =>
    exists_norm_cutTarget_moveTarget_le hp' (e i j) (show 0 < δ by positivity)
  let r₀ := ∑ i, ∑ j, |r i j|
  have hr0 : ∀ i j, r i j ≤ r₀ := fun i j => (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j => |r i j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |r i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  refine ⟨η, hη, max r₀ ρ, fun τ hτ FA FB hFF hFΛ x χ φ h G pos posn hG => ?_⟩
  let a : ∀ i, (TR.StripSections d p × (Fin (b i).m → ℝ)) ≃L[ℝ] StripLp d p × (Fin (b i).n → ℝ) :=
    fun i => ContinuousLinearEquiv.ofBijective (Bd i τ)
      (LinearMap.ker_eq_bot.2 (hbij i τ hτ).1) (LinearMap.range_eq_top.2 (hbij i τ hτ).2)
  have haM : ∀ i, ‖((a i).symm : StripLp d p × (Fin (b i).n → ℝ) →L[ℝ]
      TR.StripSections d p × (Fin (b i).m → ℝ))‖ ≤ M₀ := fun i =>
    ContinuousLinearMap.opNorm_le_bound _ hM₀ fun y => by
      have hy := hcBd i τ hτ ((a i).symm y)
      rw [show Bd i τ ((a i).symm y) = y from (a i).apply_symm_apply y] at hy
      exact hy.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ => hc0 k) (Finset.mem_univ i)) (norm_nonneg _))
  have hN : (G.m : ℝ) = N := by exact_mod_cast hG.m_eq
  have hsmall : Fintype.card ι * 2 * M₀ * (η * Λ + G.m * δ) ≤ 1 / 2 := by
    rw [hN]
    refine (mul_le_mul_of_nonneg_left (hsum.trans (min_le_right _ _)) (by positivity)).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hχφ : ∀ t, ∑ i, χ i t * φ i t = 1 := fun t => by simp only [h.mul_eq, h.sum_eq]
  obtain ⟨ℓG₀, hℓG₀, hembG⟩ := hG.exists_forms hp' hℓ
  have main : ∀ ℓG : Fin G.n → TR.StripSections d p →L[ℝ] ℝ,
      (∀ i j v, ℓG (posn i j) (moveSection (x i) v) = ℓ i j v) →
      ∃ E : (TR.StripSections d p × (Fin G.m → ℝ)) ≃L[ℝ] StripLp d p × (Fin G.n → ℝ),
        (∀ z, E z = bordered (fieldMap (p := p) FA FB)
          (fun k => targetEmb hp' ⟨G.ψ k, hG.ψ_mem hψ k⟩) ℓG G.M z) ∧
        (∀ y, ‖E.symm y‖ ≤ 2 * Fintype.card ι * 2 * 2 * M₀ * ‖y‖) ∧
        ∀ i z, ‖E (cutSection (h.isCutoff i) (moveSection (x i) z.1),
            blockInclusion hG.bijective_m i z.2) -
          (cutTarget (h.isCutoff i) (moveTarget (x i) (a i z).1),
            blockInclusion hG.bijective_n i (a i z).2)‖ ≤ ε * ‖z‖ := by
    intro ℓG hℓG
    obtain ⟨E, hE, hEn, hEi⟩ := exists_inverse_spliced_bordered hG.bijective_m hG.bijective_n
      (fun i => (hF i τ hτ).continuousOn_lead) (fun i => (hF i τ hτ).continuousOn_zero)
      (fun i => (hF i τ hτ).exists_bound) hΛ0 (fun i => hΛ i τ hτ)
      (e := e) (M := fun i => (b i).M) hwin a (fun _ _ => rfl) hM₀ haM
      hFF.continuousOn_lead hFF.continuousOn_zero hFF.exists_bound hFΛ (x := x)
      (eG := fun k => targetEmb hp' ⟨G.ψ k, hG.ψ_mem hψ k⟩) (MG := G.M)
      (fun i j => by
        rw [← targetEmb_stripShift hp' (x i) ⟨(b i).ψ j, hψ i j⟩
          (stripShift_mem_stripTargets _ (hψ i j))]
        exact congrArg (targetEmb hp') (Subtype.ext (hG.ψ_eq i j)))
      hℓG hG.M_eq hG.M_eq_zero h.isCutoff h.isCutoff' hχφ
      (fun i t h0 => by rw [← h.mul_eq i t, h0, zero_mul])
      (η := η) (δ := δ) (r := r₀) (min_le_left _ _) (by positivity)
      hη.le h.slope (fun i q hq hne => Prod.ext_iff.1 (h.agree i q hq hne))
      (fun i t ht => h.near i t ht)
      (fun i j y ψ hψ' => ⟨fun ht => (hr i j y hψ').1 fun t htt => ht t (htt.trans (hr0 i j)),
        fun ht => (hr i j y hψ').2 fun t htt => ht t (htt.trans (hr0 i j))⟩)
      hsmall
    refine ⟨E, hE, fun y => (E.symm : StripLp d p × (Fin G.n → ℝ) →L[ℝ]
      TR.StripSections d p × (Fin G.m → ℝ)).le_of_opNorm_le hEn y, fun i z => ?_⟩
    refine (hEi i z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hN]
    exact hsum.trans (min_le_left _ _)
  refine ⟨?_, fun ℓG hℓG => main ℓG hℓG⟩
  obtain ⟨E, hE, -, -⟩ := main ℓG₀ hℓG₀
  refine ((stripRealisation (d := d) hp hp').isFraming_iff hFF.realises hFF.isFredholm G
    (hG.ψ_mem hψ) (hG.Q_mem fun i j => (hb i τ hτ).2.1 j) ℓG₀ hembG).2 ?_
  exact (funext hE : ⇑E = _) ▸ E.bijective

end FloerAnalysis.Orientation
