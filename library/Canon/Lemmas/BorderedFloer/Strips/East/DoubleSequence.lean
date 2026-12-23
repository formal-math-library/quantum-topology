/-
Curves with a double sheet whose branch value runs into east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleAngles
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleChords
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleLimitForm
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleTuples

/-!
# The limit of a sequence of double sheets

Let simple curves converge and have, near the puncture over a half disc at `1 + i t`, double
sheets whose branch values run to the centre.  Along a subsequence the chords at the two
preimages of the centre are constant and both sheets tend to the forms of single chords.  If there
is one puncture its chord has split, and if there are two their chords were nested and have become
interleaved: these are join and shuffle ends.

## Main results

* `BorderedFloer.Strips.East.IsDoubleSheet.exists_form`: the normal form with its chords.
* `BorderedFloer.Strips.East.exists_limit_double_sheet`: the limit.
* `BorderedFloer.Strips.East.split_or_nested`: the two kinds of ends.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Metric HeegaardFloer SectorPuncture FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The exponent at a possible puncture. -/
def optExponent (H : AnalyticBorderedDiagram Z) (o : Option (Fin (4 * k) × Fin (4 * k))) : ℝ :=
  o.elim 0 (exponent H)

namespace IsDoubleSheet

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {t R p q : ℝ} {τ : ℂ → X}

/-- A point of the half annulus at a puncture is one of the two preimages of the centre. -/
theorem eq_of_mem_puncture (hτ : IsDoubleSheet Pm Pp v t R p q τ)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hR : R ≤ 1) {r : ℝ} (hpr : p < r)
    (hrR : 2 * r + |q - p| ≤ R)
    (hheight : ∀ s : ℝ, p * q / r < |s| → |s| < r → τ s ∈ E → s = p ∨ s = -q) {z : ℂ}
    (hz : z ∈ annulus (p * q / r) r ∩ {z : ℂ | 0 ≤ z.im}) (hE : τ z ∈ E) :
    z = (p : ℂ) ∨ z = ((-q : ℝ) : ℂ) := by
  have hzD := annulus_subset_doubleDomain hτ.pos.1 hτ.pos.2 (hτ.pos.1.trans hpr) hrR hz
  have hi := (hτ.mem_boundary_iff h hR hzD).1 (h.punctures.2.1 (Or.inr hE))
  have hre : z = (z.re : ℂ) := Complex.ext rfl (by simp [hi])
  rw [hre] at hz hE ⊢
  obtain ⟨h1, h2⟩ : p * q / r < |z.re| ∧ |z.re| < r := by simpa [annulus] using hz.1
  exact (hheight _ h1 h2 hE).imp (congrArg _) (congrArg _)

/-- **The normal form with its chords.** -/
theorem exists_form (hτ : IsDoubleSheet Pm Pp v t R p q τ)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hR : R ≤ 1) {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {r : ℝ}
    (hpr : p < r) (hqr : q < r) (hrR : 2 * r + |q - p| ≤ R)
    (hnear : ∀ z ∈ annulus (p * q / r) r ∩ {z : ℂ | 0 ≤ z.im}, u (τ z) ∈ V ∩ H.endChart.source)
    (hheight : ∀ s : ℝ, p * q / r < |s| → |s| < r → τ s ∈ E → s = p ∨ s = -q) :
    ∃ (o₁ o₂ : Option (Fin (4 * k) × Fin (4 * k))) (θ γ : ℝ) (G : ℂ → ℂ) (c c' : Fin (4 * k)),
      ((τ p ∈ E ↔ o₁.isSome) ∧ ∀ e ∈ o₁, H.HasChord u (τ p) e) ∧
      ((τ (-q : ℝ) ∈ E ↔ o₂.isSome) ∧ ∀ e ∈ o₂, H.HasChord u (τ (-q : ℝ)) e) ∧
      (DifferentiableOn ℂ G (annulus (p * q / r) r) ∧
        ∀ z ∈ annulus (p * q / r) r, G (conj z) = conj (G z)) ∧
      (∀ z ∈ annulus (p * q / r) r ∩ {z : ℂ | 0 ≤ z.im}, τ z ∉ E →
        H.endChart (u (τ z)) = Complex.exp ((θ : ℂ) * Complex.I +
          doubleLog p q (optExponent H o₁) (optExponent H o₂) γ z + G z)) ∧
      (∀ e ∈ o₁, Complex.exp ((H.angle e.2 : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I)) ∧
      (∀ e ∈ o₂, Complex.exp ((H.angle e.2 : ℂ) * Complex.I) =
        Complex.exp (((θ + π * (optExponent H o₁ - γ) : ℝ) : ℂ) * Complex.I)) ∧
      Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((H.angle c : ℂ) * Complex.I) ∧
      Complex.exp (((θ + π * (optExponent H o₁ + optExponent H o₂ - γ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((H.angle c' : ℂ) * Complex.I) := by
  classical
  obtain ⟨hp, hq⟩ := hτ.pos
  have hr : 0 < r := hp.trans hpr
  have hne : Nonempty (Fin (4 * k) × Fin (4 * k)) := by
    have hr₁p : p * q / r < p := (div_lt_iff₀ hr).2 (mul_lt_mul_of_pos_left hqr hp)
    set s := (p + r) / 2 with hs
    have hsA : (s : ℂ) ∈ annulus (p * q / r) r ∩ {z : ℂ | 0 ≤ z.im} := by
      refine ⟨?_, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
      simp only [annulus, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < s by linarith)]
      exact ⟨by linarith, by linarith⟩
    have hsD := annulus_subset_doubleDomain hp hq hr hrR hsA
    have hE : τ s ∉ E := fun e => by
      rcases hτ.eq_of_mem_puncture h hR hpr hrR hheight hsA e with e' | e' <;>
        have := Complex.ofReal_injective e' <;> linarith
    obtain ⟨c, -⟩ := EastInfinity.exists_angle_of_mem_curves (hnear _ hsA).2
      (fun e => hE ((h.eq_puncture_iff _).1 e))
      ((h.boundary _ ⟨(hτ.mem_boundary_iff h hR hsD).2 (by simp),
        fun h' => h'.elim (hτ.lifts _ hsD).1 hE⟩).imp And.right And.right)
    exact ⟨(c, c)⟩
  obtain ⟨τ', lab, -, -, hlab⟩ := h.chords
  set ch : X → Fin (4 * k) × Fin (4 * k) :=
    fun a => if ha : a ∈ E then (lab ⟨a, ha⟩).2 else Classical.arbitrary _
  have hch : ∀ a ∈ E, H.HasChord u a (ch a) := fun a ha => by
    simp only [ch, dif_pos ha]
    exact (hlab ⟨a, ha⟩).2
  set o₁ : Option (Fin (4 * k) × Fin (4 * k)) := if τ p ∈ E then some (ch (τ p)) else none
  set o₂ : Option (Fin (4 * k) × Fin (4 * k)) :=
    if τ (-q : ℝ) ∈ E then some (ch (τ (-q : ℝ))) else none
  obtain ⟨θ, γ, G, hGd, hGs, hform, h1, h2⟩ := hτ.exists_doubleLog h hR hV hJ hpr hqr hrR hnear
    hheight (hch _) (hch _) (a := optExponent H o₁) (b := optExponent H o₂)
    (by simp only [o₁, optExponent]; split_ifs <;> rfl)
    (by simp only [o₂, optExponent]; split_ifs <;> rfl)
  obtain ⟨c, c', hc, hc'⟩ := hτ.exists_angles h hR hpr hqr hrR (fun z hz => (hnear z hz).2)
    hheight hGs hform
  refine ⟨o₁, o₂, θ, γ, G, c, c', ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hGd, hGs⟩, hform, ?_, ?_, hc, hc'⟩
  · simp only [o₁]; split_ifs with he <;> simp [he]
  · intro e he
    simp only [o₁] at he
    split_ifs at he with he' <;> cases he
    exact hch _ he'
  · simp only [o₂]; split_ifs with he <;> simpa using he
  · intro e he
    simp only [o₂] at he
    split_ifs at he with he' <;> cases he
    exact hch _ he'
  · intro e he
    simp only [o₁] at he
    split_ifs at he with he' <;> cases he
    exact h1 he'
  · intro e he
    simp only [o₂] at he
    split_ifs at he with he' <;> cases he
    exact h2 he'

end IsDoubleSheet

variable {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (X n)] {J : H.StructureFamily}
  {x y : ℕ → H.Generator} {ρs : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : ∀ n, Set (X n)} {u : ∀ n, X n → H.Surface} {v : ∀ n, X n → ℂ}

/-- **The limit of double sheets.** -/
theorem exists_limit_double_sheet {M : ℕ}
    {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}
    (h : IsLimitMap H J M w W B)
    (hc : ∀ n, IsSimpleCurve H J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n))
    (hT : ∀ n, IsTautological H (Pm n) (Pp n) (u n) (v n) (w n)) (hg : 2 ≤ H.genus) {t R r : ℝ}
    (hr : 0 < r) (hR : R ≤ 1) (hrR : 6 * r ≤ R) {p q : ℕ → ℝ} {τ : ∀ n, ℂ → X n}
    {σ : ∀ n, Fin (H.genus - 2) → ℂ → X n} (hpq : ∀ n, p n < r ∧ q n < r)
    (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (hτ : ∀ n, IsDoubleSheet (Pm n) (Pp n) (v n) t R (p n) (q n) (τ n))
    (hσ : ∀ n i, IsSheet (Pm n) (Pp n) (v n) t R (σ n i))
    (hinj : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => σ n i ζ)
    (hsep : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ z ∈ doubleDomain (p n) (q n) R,
      ∀ i, σ n i ζ ≠ τ n z)
    (hall : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ a, a ∉ Pm n ∪ Pp n →
      v n a = eastPoint t ζ → (∃ z ∈ doubleDomain (p n) (q n) R,
        doubleCover (p n) (q n) z = ζ ∧ τ n z = a) ∨ ∃ i, σ n i ζ = a)
    {V C : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    (hC : IsClosed C) (hCs : C ⊆ H.endChart.source)
    (hnear : ∀ n, ∀ z ∈ annulus (p n * q n / (2 * r)) (2 * r) ∩ {z : ℂ | 0 ≤ z.im},
      u n (τ n z) ∈ V ∩ C)
    (hheight : ∀ n, ∀ s : ℝ, p n * q n / (2 * r) < |s| → |s| < 2 * r → τ n s ∈ E n →
      s = p n ∨ s = -q n)
    (hW : ∀ z ∈ sphere (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im},
      H.puncture ∉ SymmetricProductSpace.points (W ((eastPoint t z).re, (eastPoint t z).im))) :
    ∃ (ψ : ℕ → ℕ) (o₁ o₂ : Option (Fin (4 * k) × Fin (4 * k))) (θ₀ γ K : ℝ) (g₁ g₂ : ℂ → ℂ)
      (c c' : Fin (4 * k)), StrictMono ψ ∧
      (∀ n, ((τ (ψ n) (p (ψ n)) ∈ E (ψ n) ↔ o₁.isSome) ∧
          ∀ e ∈ o₁, H.HasChord (u (ψ n)) (τ (ψ n) (p (ψ n))) e) ∧
        ((τ (ψ n) (-q (ψ n) : ℝ) ∈ E (ψ n) ↔ o₂.isSome) ∧
          ∀ e ∈ o₂, H.HasChord (u (ψ n)) (τ (ψ n) (-q (ψ n) : ℝ)) e)) ∧
      (∀ e ∈ o₁, Complex.exp ((H.angle e.2 : ℂ) * Complex.I) =
        Complex.exp ((θ₀ : ℂ) * Complex.I)) ∧
      (∀ e ∈ o₂, Complex.exp ((H.angle e.2 : ℂ) * Complex.I) =
        Complex.exp (((θ₀ + π * (optExponent H o₁ - γ) : ℝ) : ℂ) * Complex.I)) ∧
      Complex.exp ((θ₀ : ℂ) * Complex.I) = Complex.exp ((H.angle c : ℂ) * Complex.I) ∧
      Complex.exp (((θ₀ + π * (optExponent H o₁ + optExponent H o₂ - γ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((H.angle c' : ℂ) * Complex.I) ∧
      ((optExponent H o₁ - γ) * (optExponent H o₂ - γ) < 0 ∨
        (optExponent H o₁ - γ = 0 ∧ optExponent H o₂ - γ = 0)) ∧
      Tendsto (fun n => (optExponent H o₁ - γ) * Real.log (p (ψ n)) +
        (optExponent H o₂ - γ) * Real.log (q (ψ n))) atTop (𝓝 K) ∧
      DifferentiableOn ℂ g₁ (ball 0 r) ∧ DifferentiableOn ℂ g₂ (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, g₁ (conj z) = conj (g₁ z) ∧ g₂ (conj z) = conj (g₂ z)) ∧
      ∀ z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 →
        Tendsto (fun n => H.endChart (u (ψ n) (τ (ψ n) z))) atTop
          (𝓝 (Complex.exp ((θ₀ : ℂ) * Complex.I +
            ((optExponent H o₁ + optExponent H o₂ - γ : ℝ) : ℂ) * upperLog z + g₁ z))) ∧
        Tendsto (fun n => H.endChart (u (ψ n)
            (τ (ψ n) (-((p (ψ n) * q (ψ n) : ℝ) : ℂ) / z)))) atTop
          (𝓝 (Complex.exp (((θ₀ + (optExponent H o₁ - γ) * π : ℝ) : ℂ) * Complex.I + (K : ℂ) +
            (γ : ℂ) * upperLog z + g₂ z))) := by
  classical
  obtain ⟨hsrc, hctr, -, -, -⟩ := H.endChart_spec
  set S : Set ℂ := sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  have h2r : 2 * (2 * r) + r ≤ R := by linarith
  have hrr : ∀ n, 2 * (2 * r) + |q n - p n| ≤ R := fun n => by
    have := abs_sub_lt_iff.2 (show q n - p n < r ∧ p n - q n < r from
      ⟨by linarith [(hτ n).pos.1, (hpq n).2], by linarith [(hτ n).pos.2, (hpq n).1]⟩)
    linarith
  have h2 : ∀ n, p n < 2 * r ∧ q n < 2 * r := fun n =>
    ⟨by linarith [(hpq n).1], by linarith [(hpq n).2]⟩
  -- the chords are constant along a subsequence
  choose O₁ O₂ θ γ G A A' hO₁ hO₂ hG hform hθ₁ hθ₂ hA hA' using fun n =>
    (hτ n).exists_form (hc n) hR hV hJ (h2 n).1 (h2 n).2 (hrr n)
      (fun z hz => ⟨(hnear n z hz).1, hCs (hnear n z hz).2⟩) (hheight n)
  obtain ⟨⟨o₁, o₂⟩, ho⟩ : ∃ a : Option (Fin (4 * k) × Fin (4 * k)) ×
      Option (Fin (4 * k) × Fin (4 * k)), ∃ᶠ n in atTop, O₁ n = a.1 ∧ O₂ n = a.2 := by
    by_contra hno
    simp only [not_exists, not_frequently] at hno
    obtain ⟨n, hn⟩ := (eventually_all.2 hno).exists
    exact hn (O₁ n, O₂ n) ⟨rfl, rfl⟩
  obtain ⟨ψ₀, hψ₀, hψ₀o⟩ := extraction_of_frequently_atTop ho
  dsimp only at hψ₀o
  -- the limiting entries
  obtain ⟨φ, U₁, U₂, hφ, hU₁, hU₂, hUW, hUlim⟩ :=
    exists_subseq_double (X := fun n => X (ψ₀ n)) (x := fun n => x (ψ₀ n)) (y := fun n => y (ψ₀ n))
      (ρs := fun n => ρs (ψ₀ n)) (Pm := fun n => Pm (ψ₀ n)) (Pp := fun n => Pp (ψ₀ n))
      (E := fun n => E (ψ₀ n)) (u := fun n => u (ψ₀ n)) (v := fun n => v (ψ₀ n))
      (w := fun n => w (ψ₀ n)) (B := B) (M := M)
      ⟨fun n => h.curves _, h.continuousOn, fun z hz => (h.tendsto z hz).comp
          ((hψ₀.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd), h.finite,
        fun z hz hzB => by
          obtain ⟨U, hU, hev⟩ := h.eventually_nodup z hz hzB
          exact ⟨U, hU, hψ₀.tendsto_atTop.eventually hev⟩,
        fun s hs => by
          obtain ⟨η, hη, hev⟩ := h.eventually_ne_puncture s hs
          exact ⟨η, hη, hψ₀.tendsto_atTop.eventually hev⟩⟩
      (fun n => hc _) (fun n => hT _) hg hr hR (by linarith) (p := fun n => p (ψ₀ n))
      (q := fun n => q (ψ₀ n)) (fun n => hpq _) (hp.comp hψ₀.tendsto_atTop)
      (hq.comp hψ₀.tendsto_atTop) (fun n => hτ _) (fun n => hσ _) (fun n => hinj _)
      (fun n => hsep _) (fun n => hall _)
  set ψ₁ := fun n => ψ₀ (φ n)
  have hψ₁ : StrictMono ψ₁ := hψ₀.comp hφ
  -- parameters in the annulus
  have hann : ∀ n (z : ℂ), p n * q n / (2 * r) < ‖z‖ → ‖z‖ < 2 * r → 0 ≤ z.im →
      z ∈ annulus (p n * q n / (2 * r)) (2 * r) ∩ {z : ℂ | 0 ≤ z.im} ∧
      -((p n * q n : ℝ) : ℂ) / z ∈ annulus (p n * q n / (2 * r)) (2 * r) ∩ {z : ℂ | 0 ≤ z.im} :=
    fun n z h1 h2 h3 => by
      have hpq := mul_pos (hτ n).pos.1 (hτ n).pos.2
      have hz0 : 0 < ‖z‖ := (div_pos hpq (by linarith)).trans h1
      refine ⟨⟨⟨h1, h2⟩, h3⟩, ⟨?_, ?_⟩, neg_div_im_nonneg hpq.le h3⟩ <;>
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpq.le]
      · exact div_lt_div_of_pos_left hpq hz0 h2
      · rw [div_lt_iff₀ hz0, ← div_lt_iff₀' (by linarith)]
        exact h1
  have hmemE : ∀ n (z : ℂ), z ∈ annulus (p n * q n / (2 * r)) (2 * r) ∩ {z : ℂ | 0 ≤ z.im} →
      ‖z‖ ≠ p n → ‖z‖ ≠ q n → τ n z ∉ E n := fun n z hz h3 h4 hE => by
    rcases (hτ n).eq_of_mem_puncture (hc n) hR (h2 n).1 (hrr n) (hheight n) hz hE with e | e
    · exact h3 (by rw [e, Complex.norm_real, Real.norm_of_nonneg (hτ n).pos.1.le])
    · exact h4 (by rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (hτ n).pos.2])
  have hout : ∀ n (z : ℂ), 0 ≤ z.im → p n < ‖z‖ → q n < ‖z‖ → ‖z‖ < 2 * r →
      (H.endChart (u n (τ n z)) = Complex.exp ((θ n : ℂ) * Complex.I +
        doubleLog (p n) (q n) (optExponent H (O₁ n)) (optExponent H (O₂ n)) (γ n) z + G n z) ∧
      H.endChart (u n (τ n (-((p n * q n : ℝ) : ℂ) / z))) = Complex.exp ((θ n : ℂ) * Complex.I +
        doubleLog (p n) (q n) (optExponent H (O₁ n)) (optExponent H (O₂ n)) (γ n)
          (-((p n * q n : ℝ) : ℂ) / z) + G n (-((p n * q n : ℝ) : ℂ) / z))) ∧
      u n (τ n z) ∈ C ∧ u n (τ n (-((p n * q n : ℝ) : ℂ) / z)) ∈ C := fun n z h1 h3 h4 h5 => by
    obtain ⟨hp0, hq0⟩ := (hτ n).pos
    have hlow : p n * q n / (2 * r) < ‖z‖ := by
      refine lt_trans ?_ h3
      rw [div_lt_iff₀ (by linarith)]
      exact mul_lt_mul_of_pos_left (h2 n).2 hp0
    obtain ⟨hz, hz'⟩ := hann n z hlow h5 h1
    have hn : ‖-((p n * q n : ℝ) : ℂ) / z‖ = p n * q n / ‖z‖ := by
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (mul_pos hp0 hq0).le]
    have h6 : p n * q n / ‖z‖ < q n := by
      rw [div_lt_iff₀ (hp0.trans h3), mul_comm]; exact mul_lt_mul_of_pos_left h3 hq0
    have h7 : p n * q n / ‖z‖ < p n := by
      rw [div_lt_iff₀ (hp0.trans h3)]; exact mul_lt_mul_of_pos_left h4 hp0
    exact ⟨⟨hform n z hz (hmemE n z hz h3.ne' h4.ne'),
      hform n _ hz' (hmemE n _ hz' (hn ▸ h7.ne) (hn ▸ h6.ne))⟩,
      (hnear n z hz).2, (hnear n _ hz').2⟩
  have hSin : ∀ n, ∀ z ∈ S, 0 ≤ z.im ∧ p n < ‖z‖ ∧ q n < ‖z‖ ∧ ‖z‖ < 2 * r := fun n z hz => by
    have := mem_sphere_zero_iff_norm.1 hz.1
    exact ⟨hz.2, this ▸ (hpq n).1, this ▸ (hpq n).2, by linarith⟩
  -- the limiting entries lie in the chart, away from the puncture
  have hUC : ∀ z ∈ S, (U₁ z ∈ C ∧ H.endChart (U₁ z) ≠ 0) ∧ U₂ z ∈ C ∧ H.endChart (U₂ z) ≠ 0 :=
    fun z hz => by
    have hin : Tendsto (fun n : ℕ => (n, z)) atTop (atTop ×ˢ 𝓝[S] z) := tendsto_id.prodMk
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hz⟩)
    have h1 := hC.mem_of_tendsto ((hUlim z hz).1.comp hin) (Eventually.of_forall fun n =>
      (hout (ψ₁ n) z (hSin (ψ₁ n) z hz).1 (hSin (ψ₁ n) z hz).2.1 (hSin (ψ₁ n) z hz).2.2.1
        (hSin (ψ₁ n) z hz).2.2.2).2.1)
    have h3 := hC.mem_of_tendsto ((hUlim z hz).2.comp hin) (Eventually.of_forall fun n =>
      (hout (ψ₁ n) z (hSin (ψ₁ n) z hz).1 (hSin (ψ₁ n) z hz).2.1 (hSin (ψ₁ n) z hz).2.2.1
        (hSin (ψ₁ n) z hz).2.2.2).2.2)
    refine ⟨⟨h1, fun e => hW z hz ?_⟩, h3, fun e => hW z hz ?_⟩
    · rw [← H.endChart.injOn (hCs h1) hsrc (e.trans hctr.symm)]
      exact (hUW z hz).1
    · rw [← H.endChart.injOn (hCs h3) hsrc (e.trans hctr.symm)]
      exact (hUW z hz).2
  have hS := isCompact_isPreconnected_semicircle hr.le
  have hF₁ : ContinuousOn (fun z => H.endChart (U₁ z)) S :=
    H.endChart.continuousOn.comp hU₁ fun z hz => hCs (hUC z hz).1.1
  have hF₂ : ContinuousOn (fun z => H.endChart (U₂ z)) S :=
    H.endChart.continuousOn.comp hU₂ fun z hz => hCs (hUC z hz).2.1
  have hu₁ := tendstoUniformlyOn_of_joint hS.1 hF₁
    (F := fun n z => H.endChart (u (ψ₁ n) (τ (ψ₁ n) z))) fun z hz =>
      (H.endChart.continuousAt (hCs (hUC z hz).1.1)).tendsto.comp (hUlim z hz).1
  have hu₂ := tendstoUniformlyOn_of_joint hS.1 hF₂
    (F := fun n z => H.endChart (u (ψ₁ n) (τ (ψ₁ n) (-((p (ψ₁ n) * q (ψ₁ n) : ℝ) : ℂ) / z))))
    fun z hz => (H.endChart.continuousAt (hCs (hUC z hz).2.1)).tendsto.comp (hUlim z hz).2
  have ho₁ : ∀ n, O₁ (ψ₁ n) = o₁ ∧ O₂ (ψ₁ n) = o₂ := fun n => hψ₀o (φ n)
  set Φ : Set ℝ := range H.angle
  obtain ⟨ψ₂, θ₀, c₀, K, g₁, g₂, hψ₂, hγθ, hsign, hK, hg₁, hg₂, hgs, hlim⟩ :=
    exists_limit_double (R := 2 * r) (p := fun n => p (ψ₁ n)) (q := fun n => q (ψ₁ n))
      (θ := fun n => θ (ψ₁ n)) (γ := fun n => γ (ψ₁ n)) (G := fun n => G (ψ₁ n))
      (a := optExponent H o₁) (b := optExponent H o₂) (Φ := Φ) hr (by linarith)
      (fun n => (hτ _).pos) (hp.comp hψ₁.tendsto_atTop) (hq.comp hψ₁.tendsto_atTop)
      (fun n => hG _) (finite_range _)
      (Eventually.of_forall fun n => ⟨_, mem_range_self _, _, mem_range_self _, hA _, by
        have := hA' (ψ₁ n)
        rwa [(ho₁ n).1, (ho₁ n).2] at this⟩)
      hF₁ hF₂ (fun z hz => (hUC z hz).1.2) (fun z hz => (hUC z hz).2.2)
      (hu₁.congr (Eventually.of_forall fun n z hz => by
        obtain ⟨h1, h3, h4, h5⟩ := hSin (ψ₁ n) z hz
        have := (hout (ψ₁ n) z h1 h3 h4 h5).1.1
        rwa [(ho₁ n).1, (ho₁ n).2] at this))
      (hu₂.congr (Eventually.of_forall fun n z hz => by
        obtain ⟨h1, h3, h4, h5⟩ := hSin (ψ₁ n) z hz
        have := (hout (ψ₁ n) z h1 h3 h4 h5).1.2
        rwa [(ho₁ n).1, (ho₁ n).2] at this))
  have hexp : ∀ n (T : ℝ), Complex.exp (((θ (ψ₁ (ψ₂ n)) + T : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((θ₀ + T : ℝ) : ℂ) * Complex.I) := fun n T => by
    push_cast [add_mul, Complex.exp_add]
    rw [(hγθ n).2]
  refine ⟨ψ₁ ∘ ψ₂, o₁, o₂, θ₀, c₀, K, g₁, g₂, A (ψ₁ (ψ₂ 0)), A' (ψ₁ (ψ₂ 0)), hψ₁.comp hψ₂,
    fun n => ⟨(ho₁ _).1 ▸ hO₁ (ψ₁ (ψ₂ n)), (ho₁ _).2 ▸ hO₂ (ψ₁ (ψ₂ n))⟩, fun e he => ?_,
    fun e he => ?_, ?_, ?_, hsign, hK, hg₁, hg₂, hgs, fun z hz hz0 => ?_⟩
  · rw [hθ₁ (ψ₁ (ψ₂ 0)) e ((ho₁ _).1.symm ▸ he), (hγθ 0).2]
  · rw [hθ₂ (ψ₁ (ψ₂ 0)) e ((ho₁ _).2.symm ▸ he), (ho₁ _).1, (hγθ 0).1, hexp]
  · rw [← (hγθ 0).2]
    exact hA _
  · have := hA' (ψ₁ (ψ₂ 0))
    rw [(ho₁ _).1, (ho₁ _).2, (hγθ 0).1, hexp] at this
    exact this
  · obtain ⟨l1, l2⟩ := hlim z hz hz0
    have hzr : ‖z‖ < 2 * r := (mem_ball_zero_iff.1 hz.1).trans (by linarith)
    have hev : ∀ᶠ n in atTop, p (ψ₁ (ψ₂ n)) < ‖z‖ ∧ q (ψ₁ (ψ₂ n)) < ‖z‖ :=
      ((hp.comp (hψ₁.comp hψ₂).tendsto_atTop).eventually (gt_mem_nhds (norm_pos_iff.2 hz0))).and
        ((hq.comp (hψ₁.comp hψ₂).tendsto_atTop).eventually (gt_mem_nhds (norm_pos_iff.2 hz0)))
    constructor
    · refine l1.congr' (hev.mono fun n hn => ?_)
      have := (hout (ψ₁ (ψ₂ n)) z hz.2 hn.1 hn.2 hzr).1.1
      rw [(ho₁ _).1, (ho₁ _).2] at this
      exact this.symm
    · refine l2.congr' (hev.mono fun n hn => ?_)
      have := (hout (ψ₁ (ψ₂ n)) z hz.2 hn.1 hn.2 hzr).1.2
      rw [(ho₁ _).1, (ho₁ _).2] at this
      exact this.symm

/-- **Join and shuffle.**  Where the exponents of a double sheet compare with that of the limit
with opposite signs, one chord has split at one of the two punctures, or two nested chords have
become interleaved. -/
theorem split_or_nested {o₁ o₂ : Option (Fin (4 * k) × Fin (4 * k))} {θ γ : ℝ} {c c' : Fin (4 * k)}
    (ho₁ : ∀ e ∈ o₁, e.1 < e.2) (ho₂ : ∀ e ∈ o₂, e.1 < e.2)
    (hθ₁ : ∀ e ∈ o₁, Complex.exp ((H.angle e.2 : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I))
    (hθ₂ : ∀ e ∈ o₂, Complex.exp ((H.angle e.2 : ℂ) * Complex.I) =
      Complex.exp (((θ + π * (optExponent H o₁ - γ) : ℝ) : ℂ) * Complex.I))
    (hc : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((H.angle c : ℂ) * Complex.I))
    (hc' : Complex.exp (((θ + π * (optExponent H o₁ + optExponent H o₂ - γ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((H.angle c' : ℂ) * Complex.I))
    (hs : (optExponent H o₁ - γ) * (optExponent H o₂ - γ) < 0) :
    (∃ i j l, i < j ∧ j < l ∧
        ((o₁ = some (i, l) ∧ o₂ = none ∧ exponent H (i, j) = γ) ∨
          (o₁ = none ∧ o₂ = some (i, l) ∧ exponent H (j, l) = γ))) ∨
      ∃ i₁ l₁ i₂ l₂, o₁ = some (i₁, l₁) ∧ o₂ = some (i₂, l₂) ∧
        ((i₁ < i₂ ∧ l₂ < l₁) ∨ (i₂ < i₁ ∧ l₁ < l₂)) ∧
        exponent H (i₂, l₁) = exponent H (i₁, l₁) + exponent H (i₂, l₂) - γ ∧
        exponent H (i₁, l₂) = γ := by
  rcases o₁ with _ | ⟨i₁, l₁⟩ <;> rcases o₂ with _ | ⟨i₂, l₂⟩ <;>
    simp only [optExponent, Option.elim_none, Option.elim_some] at hs hθ₂ hc'
  · exact absurd hs (not_lt.2 (mul_self_nonneg _))
  · left
    obtain ⟨h1, h2, -, h4⟩ := split_of_signs (γ := exponent H (i₂, l₂) - γ) (θ := H.angle l₂)
      (ho₂ _ rfl) (j := c) rfl (by
        rw [← hc]
        have := hθ₂ _ rfl
        simp only [sub_sub_cancel]
        push_cast [add_mul, Complex.exp_add] at this ⊢
        rw [this, mul_assoc, ← Complex.exp_add]
        ring_nf
        simp)
      (by linarith [hs])
    exact ⟨i₂, c, l₂, h1, h2, Or.inr ⟨rfl, rfl, by rw [h4]; ring⟩⟩
  · left
    obtain ⟨h1, h2, h3, -⟩ := split_of_signs (γ := γ) (θ := θ) (ho₁ _ rfl) (j := c')
      (hθ₁ _ rfl) (by simpa using hc') hs
    exact ⟨i₁, c', l₁, h1, h2, Or.inl ⟨rfl, rfl, h3⟩⟩
  · right
    exact ⟨i₁, l₁, i₂, l₂, rfl, rfl, nested_of_signs (ho₁ _ rfl) (ho₂ _ rfl) (hθ₁ _ rfl)
      (hθ₂ _ rfl) hs⟩

end BorderedFloer.Strips.East
