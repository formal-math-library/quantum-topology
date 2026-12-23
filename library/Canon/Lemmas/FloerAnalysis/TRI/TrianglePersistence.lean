/-
A triangle without kernel has exactly one continuation in nearby families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedPersistence
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli

/-!
# Continuation of a triangle without kernel

Let a triangle be a section of a chart family at which the linearised equation is an isomorphism.
For families, with any nearly symmetric paths at the vertices, whose coefficients in the chart
converge uniformly, eventually each family has exactly one triangle of the class near it.

## Main results

* `FloerAnalysis.IsTriangleSection.dist_le`, `FloerAnalysis.IsTriangleSection.unique`: triangles
  from their sections.
* `FloerAnalysis.MultiAnalyticData.exists_nhds_forall_exists_zero_section`: nearby triangles.
* `FloerAnalysis.MultiAnalyticData.exists_nhds_eventually_existsUnique_triangle`: the
  continuation.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

section Sections

variable {d : ℕ} {X : Type*} [MetricSpace X] {Tα Tβ Tγ : Set X}
  {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ρ : ℝ} {ξ ξ' : ℝ × ℝ → Fin d → ℂ}
  {u u' : C(closedBall (0 : ℂ) 1, X)}

/-- Two Whitney triangles with the same vertices are as close as their sections' images. -/
theorem IsTriangleSection.dist_le (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hu' : IsWhitneyTriangle Tα Tβ Tγ x y v u') (hξ : IsTriangleSection Φ ρ ξ u)
    (hξ' : IsTriangleSection Φ ρ ξ' u') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ q ∈ triangleStrip, dist (Φ (q, ξ q)) (Φ (q, ξ' q)) ≤ ε) : dist u u' ≤ ε := by
  refine (ContinuousMap.dist_le hε).2 fun z => ?_
  by_cases hI : (z : ℂ) = -Complex.I
  · simpa [hu.1 z hI, hu'.1 z hI] using hε
  by_cases h1 : (z : ℂ) = -1
  · simpa [hu.2.1 z h1, hu'.2.1 z h1] using hε
  by_cases hI' : (z : ℂ) = Complex.I
  · simpa [hu.2.2.1 z hI', hu'.2.2.1 z hI'] using hε
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  set w := stripInv (z : ℂ)
  have hw : stripMap w = z := stripMap_stripInv_of_ne hz hI hI'
  set q : ℝ × ℝ := (w.re, w.im)
  have hq : q ∈ triangleStrip := ⟨⟨re_stripInv_mem hz hI hI', mem_univ _⟩, fun h0 => h1 (by
    rw [← hw, show w = 0 from Complex.ext (congrArg Prod.fst h0) (congrArg Prod.snd h0),
      stripMap_zero_eq])⟩
  have hval : ∀ f : C(closedBall (0 : ℂ) 1, X), stripForm f q = f z := fun f => by
    have he : ((q.1 : ℂ) + q.2 * Complex.I) = w := Complex.re_add_im w
    rw [stripForm, he, hw]
    exact dif_pos z.2
  rw [← hval, ← hval, hξ.2 q hq, hξ'.2 q hq]
  exact h q hq

/-- A triangle is determined by its section. -/
theorem IsTriangleSection.unique (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hu' : IsWhitneyTriangle Tα Tβ Tγ x y v u') (hξ : IsTriangleSection Φ ρ ξ u)
    (hξ' : IsTriangleSection Φ ρ ξ u') : u = u' :=
  dist_le_zero.1 (hξ.dist_le hu hu' hξ' le_rfl fun _ _ => (dist_self _).le)

end Sections

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {e : SymmetricProductSpace D.Surface D.d → E}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)

include hij hjl hil he hp' in
/-- **Nearby triangles are zeros near the section.**  In one neighbourhood of a triangle with a
section every triangle of a family, whatever nearly symmetric paths it has at the vertices, has a
section that is a zero of the equation of its family. -/
theorem exists_nhds_forall_exists_zero_section {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V W ρ R)
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {ξ₀ : ℝ × ℝ → Fin D.d → ℂ} (hξ₀ : IsTriangleSection Φ ρ ξ₀ u₀) :
    ∃ U ∈ 𝓝 u₀,
      ∀ (Jv : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
        (T : ℝ) (F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
        (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jv k)) →
        IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (Jv 0) (Jv 1) (Jv 2) T F →
        ∀ k : D.TriClass x y v, ∀ w ∈ U, w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F k →
          ∃ ζ : Punctured.PuncturedSections D.d isSpaced_zero p,
            IsTriangleSection Φ ρ (Punctured.rep ζ) w ∧
              Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F)
                (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F) (0, ζ) = 0 := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he j i hij.symm).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨r₀, hr₀, hle⟩ := hξ₀.1
  set r₁ := max r₀ 0
  have hr₁ : r₁ < ρ := max_lt hr₀ h.radius_pos
  obtain ⟨r, hr, hrρ⟩ := exists_between hr₁
  obtain ⟨ε, hε, hinv⟩ := h.exists_dist_inverse_le hr₀ (sub_pos.2 hr)
  refine ⟨ball u₀ ε, ball_mem_nhds _ hε, fun Jv T F hJv hfam k w hwu hw => ?_⟩
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), F z q (F z q t) = -t := fun z hz =>
    (hfam.2.1 z ⟨ball_subset_closedBall hz, fun h => by
      rcases h with rfl | rfl | rfl <;> simp at hz⟩).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hab := hJv 0
  have hbc := hJv 1
  have hac := hJv 2
  obtain ⟨k, hk⟩ := Δ.exists_mem_trianglePieceSet hij hjl hil hab hbc hac hfam
    (he j i hij.symm).contMDiff hw
  obtain ⟨x', -, y', -, v', -, hW', -, -, hpiece⟩ := hk
  obtain ⟨hwW, hwsm, hweq⟩ := Δ.isSmoothTriangle_of_mem hij hjl hil hab hbc hac
    (J := ⟨F, hfam⟩) hw
  obtain rfl : x' = x.1 := (hW'.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (hwW.1 _ rfl)
  obtain rfl : y' = y.1 := (hW'.2.1 ⟨-1, by simp⟩ rfl).symm.trans (hwW.2.1 _ rfl)
  obtain rfl : v' = v.1 := (hW'.2.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hwW.2.2.1 _ rfl)
  have hrd : ∀ q ∈ triangleStrip,
      (q, stripForm w q) ∈ W ∧ ‖Ψ (q, stripForm w q)‖ ≤ r := fun q hq => by
    have hd : dist (stripForm w q) (Φ (q, ξ₀ q)) ≤ ε := by
      have hmem : stripMap (q.1 + q.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
        (trianglePoint_mem hq).1
      rw [← hξ₀.2 q hq]
      simp only [stripForm, StripDisc.diskExtension_apply hmem]
      exact (ContinuousMap.dist_apply_le_dist _).trans (le_of_lt hwu)
    obtain ⟨hm, hdd⟩ := hinv q hq _ (mem_closedBall_zero_iff.2 (hle q hq)) _ hd
    refine ⟨hm, ?_⟩
    rw [dist_eq_norm] at hdd
    linarith [norm_le_norm_add_norm_sub' (Ψ (q, stripForm w q)) (ξ₀ q), hle q hq,
      le_max_left r₀ 0]
  obtain ⟨ζ, hζ, hzero⟩ := h.exists_section_of_pieceTriangle (p := p) (he j i hij.symm) hp' hrρ
    (by positivity) hsq hwW hwsm hweq hpiece hrd
  exact ⟨ζ, ⟨⟨r, hrρ, fun q hq => (hζ hq).symm ▸ (hrd q hq).2⟩, fun q hq => by
    rw [hζ hq]; exact (h.right_inv _ (hrd q hq).1).2.symm⟩, hzero⟩

include hij hjl hil he hp hp' in
/-- **The continuation of a triangle without kernel.**  Near it, and eventually, there is exactly
one triangle of its class in the families whose coefficients converge to those of its own. -/
theorem exists_nhds_eventually_existsUnique_triangle {ι : Type*} {f : Filter ι}
    {Jv : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJv : ∀ n k,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jv n k))
    {T : ℝ} {F : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (Jv n 0) (Jv n 1) (Jv n 2) T (F n))
    {F₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R R₀ : ℝ}
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V W ρ R)
    (hco₀ : Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₀
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀))
    (hco : ∀ n, Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₀
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F n)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F n))
    (hclose : ∀ r < ρ, ∀ ε > 0, ∀ᶠ n in f, ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
      ∀ w ∈ closedBall (0 : Fin D.d → ℂ) r,
        ‖triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F n) q (0, w) -
          triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F₀) q (0, w)‖ ≤ ε ∧
        ‖fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F n) q (0, w)) w -
          fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F₀) q (0, w))
            w‖ ≤ ε ∧
        ‖Punctured.scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F n) q
            (0, w) -
          Punctured.scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀) q
            (0, w)‖ ≤ ε ∧
        ‖Punctured.scale {0} q • fderiv ℝ
            (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F n) q (0, w)) w -
          Punctured.scale {0} q • fderiv ℝ
            (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F₀) q (0, w)) w‖ ≤ ε)
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₀ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀)
    {ξ₀ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u₀)
    (h0 : Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀) (0, ξ₀) = 0)
    (hbij : Function.Bijective (fderiv ℝ (fun η =>
      Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀) (0, η)) ξ₀)) :
    ∃ U ∈ 𝓝 u₀, ∀ᶠ n in f, ∃! u, u ∈ U ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n)
      (Quot.mk _ ⟨u₀, hu₀⟩ : D.TriClass x y v) := by
  classical
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he j i hij.symm).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsq : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), F n z q (F n z q t) = -t := fun n z hz =>
    ((hfam n).2.1 z ⟨ball_subset_closedBall hz, fun h => by
      rcases h with rfl | rfl | rfl <;> simp at hz⟩).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  -- the radii
  obtain ⟨r₀, hr₀, hle⟩ := hξ₀.1
  set r₁ := max r₀ 0
  have hr₁ : r₁ < ρ := max_lt hr₀ h.radius_pos
  obtain ⟨r, hr, hrρ⟩ := exists_between hr₁
  have hr₁' : ∀ q, ‖Punctured.rep ξ₀ q‖ ≤ r₁ := fun q => by
    by_cases hq : q ∈ Punctured.puncturedStrip ({0} : Finset ℝ)
    · exact (hle q (puncturedStrip_zero ▸ hq)).trans (le_max_left _ _)
    · rw [Punctured.rep_of_notMem ξ₀ hq, norm_zero]; exact le_max_right _ _
  have hbound : ∀ q, ‖Punctured.rep ξ₀ q‖ + (r - r₁) ≤ r := fun q => by linarith [hr₁' q]
  -- the zeros near the section
  obtain ⟨δ, hδ, η, hη, hev⟩ := Punctured.exists_persistent_zero hp hp' hco₀ hco (mem_univ _) hrρ
    (sub_pos.2 hr) hbound h0 (hclose r hrρ) hbij
  obtain ⟨Kp, hKp, hsup⟩ := Punctured.exists_norm_rep_le (d := D.d) (hC := isSpaced_zero) hp hp'
  have hsmall : ∀ m > 0, ∀ᶠ n in f, ∀ q,
      ‖Punctured.rep (η n) q - Punctured.rep ξ₀ q‖ ≤ m := fun m hm => by
    have hlim : Tendsto (fun n => Kp * ‖η n - ξ₀‖) f (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hη).const_mul Kp
    filter_upwards [hlim.eventually_le_const hm] with n hn q
    refine le_trans ?_ ((hsup (η n - ξ₀) q).trans hn)
    rw [map_sub, Pi.sub_apply]
  -- their triangles
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  obtain ⟨εc, hεc, hclass⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_triangleClass_eq hNc hNo hNd hu₀)
  have hexists : ∀ᶠ n in f, ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) (Quot.mk _ ⟨u₀, hu₀⟩ : D.TriClass x y v) ∧
        IsTriangleSection Φ ρ (Punctured.rep (η n)) u := by
    obtain ⟨δc, hδc, hdist⟩ := h.exists_dist_chart_le hrρ (half_pos hεc)
    filter_upwards [hev, hsmall _ (lt_min (sub_pos.2 hr) (half_pos hδc))] with n hn hs
    have hηr : ∀ q, ‖Punctured.rep (η n) q‖ ≤ r := fun q => by
      linarith [hbound q, (hs q).trans (min_le_left _ _),
        norm_le_norm_add_norm_sub' (Punctured.rep (η n) q) (Punctured.rep ξ₀ q)]
    obtain ⟨hxT, hyT, hvT⟩ := hu₀.vertices_mem
    obtain ⟨u, huW, husm, hueq, hus⟩ := exists_triangle_of_zero hp hp' h (hco n) (hsq n) hxT hyT
      hvT ⟨r, hrρ, hηr⟩ hn.1
    refine ⟨u, ⟨huW, (hclass ?_ huW).symm, husm, hueq⟩, hus⟩
    refine (hus.dist_le huW hu₀ hξ₀ (half_pos hεc).le fun q hq => hdist q hq _
      (mem_closedBall_zero_iff.2 (hηr q)) _
      (mem_closedBall_zero_iff.2 ((hr₁' q).trans hr.le)) ?_).trans_lt (half_lt_self hεc)
    rw [dist_eq_norm]
    exact ((hs q).trans (min_le_right _ _)).trans_lt (half_lt_self hδc)
  -- nearby triangles are among them
  set G : Filter (ι × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :=
    (f ×ˢ 𝓝 u₀) ⊓ 𝓟 {q | q.2 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F q.1)
      (Quot.mk _ ⟨u₀, hu₀⟩ : D.TriClass x y v)}
  have hfst : Tendsto Prod.fst G f := tendsto_fst.mono_left inf_le_left
  have hsnd : Tendsto Prod.snd G (𝓝 u₀) := tendsto_snd.mono_left inf_le_left
  obtain ⟨Ur, hUr, hUread⟩ := Δ.exists_nhds_forall_exists_zero_section hij hjl hil he hp' h hξ₀
  have hread : ∀ᶠ q in G, ∃ ζ : Punctured.PuncturedSections D.d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ζ) q.2 ∧
        trianglePuncturedMap Φ (F q.1) (0, ζ) = 0 :=
    ((eventually_principal.2 fun q hq => hq).filter_mono inf_le_right |>.and
      (hsnd.eventually_mem hUr)).mono fun q hq =>
        hUread (Jv q.1) T (F q.1) (hJv q.1) (hfam q.1) _ q.2 hq.2 hq.1
  let ζ : ι × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) →
      Punctured.PuncturedSections D.d isSpaced_zero p := fun q =>
    if hq : ∃ ζ : Punctured.PuncturedSections D.d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ζ) q.2 ∧ trianglePuncturedMap Φ (F q.1) (0, ζ) = 0
    then hq.choose else ξ₀
  have hζ : ∀ᶠ q in G, IsTriangleSection Φ ρ (Punctured.rep (ζ q)) q.2 ∧
      trianglePuncturedMap Φ (F q.1) (0, ζ q) = 0 :=
    hread.mono fun q hq => by simp only [ζ, dif_pos hq]; exact hq.choose_spec
  let P := EuclideanSpace ℝ (Fin 0)
  let L := fderiv ℝ (fun η : Punctured.PuncturedSections D.d isSpaced_zero p =>
    Punctured.puncturedMap (triangleLead Φ fun _ : P => F₀)
      (triangleZero Φ fun _ : P => F₀) (0, η)) ξ₀
  have : FiniteDimensional ℝ (LinearMap.ker L.toLinearMap) := by
    rw [LinearMap.ker_eq_bot.2 hbij.1]; infer_instance
  have hclosed : IsClosed (range L) := by rw [hbij.2.range_eq]; exact isClosed_univ
  have hζt : Tendsto ζ G (𝓝 ξ₀) := by
    refine Punctured.tendsto_section_of_puncturedMap_eq_zero (η := ζ)
      (an := fun q => triangleLead Φ fun _ : P => F q.1)
      (bn := fun q => triangleZero Φ fun _ : P => F q.1) hp hp' hco₀ (fun q => hco q.1)
      (mem_univ _) hrρ (sub_pos.2 hr) hbound h0 hclosed ?_ ?_ ?_
    · exact fun ε hε => (hfst.eventually (hclose r hrρ ε hε)).mono fun q hq z hz w hw =>
        ⟨(hq z hz w hw).1, (hq z hz w hw).2.2.1, (hq z hz w hw).2.2.2⟩
    · exact fun m hm => ((eventually_norm_rep_sub_le h hξ₀ hsnd hm).and hζ).mono
        fun q hq => hq.1 _ hq.2.1
    · exact hζ.mono fun q hq => hq.2
  let u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun n =>
    if hn : ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) (Quot.mk _ ⟨u₀, hu₀⟩ : D.TriClass x y v) ∧
        IsTriangleSection Φ ρ (Punctured.rep (η n)) u
    then hn.choose else u₀
  have hu : ∀ n, (∃ w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) (Quot.mk _ ⟨u₀, hu₀⟩ : D.TriClass x y v) ∧
        IsTriangleSection Φ ρ (Punctured.rep (η n)) w) →
      u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) (Quot.mk _ ⟨u₀, hu₀⟩ : D.TriClass x y v) ∧
        IsTriangleSection Φ ρ (Punctured.rep (η n)) (u n) := fun n hn => by
    simp only [u, dif_pos hn]; exact hn.choose_spec
  have hball := closedBall_mem_nhds ξ₀ hδ
  have hsame : ∀ᶠ q in G, q.2 = u q.1 := by
    filter_upwards [mem_inf_of_right (mem_principal_self _), hζ, hζt.eventually_mem hball,
      hfst.eventually ((hev.and hexists).and (hη.eventually_mem hball))]
      with q (hq : q.2 ∈ triangleModuli _ _ _) hqζ hqb ⟨⟨hn, hne⟩, hnb⟩
    obtain ⟨hum, hus⟩ := hu q.1 hne
    have heq : ζ q = η q.1 := hn.2 hqb hnb (hqζ.2.trans hn.1.symm)
    exact IsTriangleSection.unique hq.1 hum.1 hqζ.1 (heq ▸ hus)
  obtain ⟨A, hA, U, hU, hAU⟩ := mem_prod_iff.1 (eventually_inf_principal.1 hsame)
  obtain ⟨εU, hεU, hUball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δU, hδU, hdistU⟩ := h.exists_dist_chart_le hrρ (half_pos hεU)
  refine ⟨U, hU, ?_⟩
  filter_upwards [hA, hexists, hsmall _ (lt_min (sub_pos.2 hr) (half_pos hδU))] with n hnA hne hs
  obtain ⟨hum, hus⟩ := hu n hne
  refine ⟨u n, ⟨hUball ?_, hum⟩, fun w hw => hAU (mk_mem_prod hnA hw.1) hw.2⟩
  refine (hus.dist_le hum.1 hu₀ hξ₀ (half_pos hεU).le fun q hq => hdistU q hq _
    (mem_closedBall_zero_iff.2 ?_) _
    (mem_closedBall_zero_iff.2 ((hr₁' q).trans hr.le)) ?_).trans_lt (half_lt_self hεU)
  · linarith [hbound q, (hs q).trans (min_le_left _ _),
      norm_le_norm_add_norm_sub' (Punctured.rep (η n) q) (Punctured.rep ξ₀ q)]
  · rw [dist_eq_norm]
    exact ((hs q).trans (min_le_right _ _)).trans_lt (half_lt_self hδU)

end MultiAnalyticData

end FloerAnalysis
