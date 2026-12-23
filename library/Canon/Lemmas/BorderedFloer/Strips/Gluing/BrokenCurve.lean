/-
A glued pair of late levels is a curve of the concatenated class near the broken pair.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenCurveGlue
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenCurveMatch
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenCurveWinding

/-!
# Curves glued over a long neck

Let perturbations of two embedded curves that meet at a generator solve the equations on their
deformed sources up to two beyond a neck length going to infinity, agreeing over the neck when the
first is moved down and the second up by that length.  Then late ones glue to embedded curves of
the sum of the domains with the chords of both, whose tautological maps are near the translates of
those of the two curves.

## Main results

* `BorderedFloer.Strips.exists_curve_of_levels`: two levels glue to a curve with both maps.
* `BorderedFloer.Strips.eventually_exists_brokenCurve`: **late pairs glue**.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StableMappingClass.Moduli FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface StripCover

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

section Levels

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  {J : H.StructureFamily} {V : Set H.Surface} {d₁ : X₁ → ℂ} {d₂ : X₂ → ℂ}
  {Pm₁ Pp₁ E₁ : Set X₁} {Pm₂ Pp₂ E₂ : Set X₂} {U₁ : X₁ → H.Surface} {U₂ : X₂ → H.Surface}
  {x y : H.Generator} {ρ₁ ρ₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **Two levels glue to a curve.**  Two late levels matched over the band give an embedded curve
whose tautological map is that of the first below the upper edge and that of the second above the
lower one. -/
theorem exists_curve_of_levels
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (L₁ : IsLateLevel H J Pm₁ Pp₁ E₁ U₁ d₁ (lowerPart d₁ Pm₁ Pp₁ 2 ∩ (Pm₁ ∪ Pp₁)ᶜ))
    (L₂ : IsLateLevel H J Pm₂ Pp₂ E₂ U₂ d₂ (upperPart d₂ Pm₂ Pp₂ (-2) ∩ (Pm₂ ∪ Pp₂)ᶜ))
    (φ : OpenPartialHomeomorph X₁ X₂)
    (hs : φ.source = {r | r ∉ Pm₁ ∪ Pp₁ ∧ |(d₁ r).im| < 2})
    (ht : φ.target = {r | r ∉ Pm₂ ∪ Pp₂ ∧ |(d₂ r).im| < 2})
    (hφ : ∀ r ∈ φ.source, d₂ (φ r) = d₁ r) (hag : ∀ r ∈ φ.source, U₁ r = U₂ (φ r))
    (hE₁ : ∀ q ∈ E₁, (d₁ q).im < -2) (hE₂ : ∀ q ∈ E₂, 2 < (d₂ q).im)
    (hx : InjOn U₁ Pm₁ ∧ U₁ '' Pm₁ = x.1) (hy : InjOn U₂ Pp₂ ∧ U₂ '' Pp₂ = y.1)
    (hne : ∀ ρ ∈ ρ₁ ++ ρ₂, ρ.Nonempty)
    (hch₁ : ∃ (t : Fin ρ₁.length → ℝ)
      (lab : E₁ → Fin ρ₁.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ (∀ l, t l < -2) ∧ BijOn lab univ {l | l.2 ∈ ρ₁[(l.1 : ℕ)]} ∧
        ∀ q : E₁, d₁ q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord U₁ q (lab q).2)
    (hch₂ : ∃ (t : Fin ρ₂.length → ℝ)
      (lab : E₂ → Fin ρ₂.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ (∀ l, 2 < t l) ∧ BijOn lab univ {l | l.2 ∈ ρ₂[(l.1 : ℕ)]} ∧
        ∀ q : E₂, d₂ q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord U₂ q (lab q).2)
    (hw₁ : IsTautological H Pm₁ Pp₁ U₁ d₁ w₁) (hw₂ : IsTautological H Pm₂ Pp₂ U₂ d₂ w₂) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 2) Y)
      (Pm Pp E : Set Y) (u : Y → H.Surface) (v : Y → ℂ)
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      H.IsEmbeddedCurve J x y (ρ₁ ++ ρ₂) Pm Pp E u v ∧ IsTautological H Pm Pp u v w ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ t < (2 : ℝ), stripForm w (σ, t) = stripForm w₁ (σ, t)) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t > (-2 : ℝ), stripForm w (σ, t) = stripForm w₂ (σ, t) := by
  classical
  have := L₁.source.1
  have := L₁.source.2
  have := L₂.source.1
  have := L₂.source.2
  obtain ⟨Y, iY, cY, g₁, g₂, v, hg⟩ :=
    exists_stripGluing L₁.isStripMap L₂.isStripMap two_pos φ hs ht hφ
  obtain ⟨u, hu, hu₁, hu₂⟩ := hg.exists_glue L₁.continuous L₂.continuous hag
  have hc := isCurve_glued (x := x) (y := y) (ρ₁ := ρ₁) (ρ₂ := ρ₂) hJ L₁ L₂ hg hs ht hu hu₁ hu₂
    hE₁ hE₂ hx hy hne hch₁ hch₂
  obtain ⟨w, hw, -⟩ := (isSimpleCurve_of_isCurve hc).exists_isTautological
  refine ⟨Y, iY, cY, _, _, _, u, v, w, hc, hw, ?_, ?_⟩
  · intro σ hσ t htt
    obtain ⟨B, hB, hBw⟩ := hw
    obtain ⟨B₁, hB₁, hBw₁⟩ := hw₁
    refine (eq_stripForm_of_eq_off_finite (c := 0) isOpen_Iio (hB.union hB₁)
      (fun p hp hp1 hp2 => ?_)
      hσ htt).trans (by rw [add_zero])
    rw [show ((p.1, p.2 + 0) : ℝ × ℝ) = p by simp]
    obtain ⟨S, hS, hSw⟩ := hBw p (fun h => hp (.inl h)) hp1
    obtain ⟨S₁, hS₁, hSw₁⟩ := hBw₁ p (fun h => hp (.inr h)) hp1
    have him : ((p.1 : ℂ) + p.2 * Complex.I).im < 2 := by simpa using hp2
    have hlow : ∀ r ∈ S₁, r ∈ lowerPart d₁ Pm₁ Pp₁ 2 := fun r hr =>
      .inr ⟨fun h => ((hS₁ r).1 hr).1 (.inr h), by rw [((hS₁ r).1 hr).2]; exact him⟩
    have hSeq : S = S₁.image g₁ := by
      ext q
      rw [hS q, Finset.mem_image]
      refine (Set.ext_iff.1 (hg.fibre_lower hs ht two_pos him) q).trans ?_
      exact ⟨fun ⟨r, hr, e⟩ => ⟨r, (hS₁ r).2 hr, e⟩, fun ⟨r, hr, e⟩ => ⟨r, (hS₁ r).1 hr, e⟩⟩
    refine SymmetricProductSpace.ext ?_
    rw [hSw, hSw₁, hSeq, Finset.image_val_of_injOn
      (fun a ha b hb e => hg.injOn_lower (hlow a ha) (hlow b hb) e), Multiset.map_map]
    exact Multiset.map_congr rfl fun r hr => hu₁ r (hlow r hr)
  · intro σ hσ t htt
    obtain ⟨B, hB, hBw⟩ := hw
    obtain ⟨B₂, hB₂, hBw₂⟩ := hw₂
    refine (eq_stripForm_of_eq_off_finite (c := 0) isOpen_Ioi (hB.union hB₂)
      (fun p hp hp1 hp2 => ?_)
      hσ htt).trans (by rw [add_zero])
    rw [show ((p.1, p.2 + 0) : ℝ × ℝ) = p by simp]
    obtain ⟨S, hS, hSw⟩ := hBw p (fun h => hp (.inl h)) hp1
    obtain ⟨S₂, hS₂, hSw₂⟩ := hBw₂ p (fun h => hp (.inr h)) hp1
    have him : -2 < ((p.1 : ℂ) + p.2 * Complex.I).im := by simpa using hp2
    have hupp : ∀ r ∈ S₂, r ∈ upperPart d₂ Pm₂ Pp₂ (-2) := fun r hr =>
      .inr ⟨fun h => ((hS₂ r).1 hr).1 (.inl h), by rw [((hS₂ r).1 hr).2]; exact him⟩
    have hSeq : S = S₂.image g₂ := by
      ext q
      rw [hS q, Finset.mem_image]
      refine (Set.ext_iff.1 (hg.fibre_upper hs ht him) q).trans ?_
      exact ⟨fun ⟨r, hr, e⟩ => ⟨r, (hS₂ r).2 hr, e⟩, fun ⟨r, hr, e⟩ => ⟨r, (hS₂ r).1 hr, e⟩⟩
    refine SymmetricProductSpace.ext ?_
    rw [hSw, hSw₂, hSeq, Finset.image_val_of_injOn
      (fun a ha b hb e => hg.injOn_upper (hupp a ha) (hupp b hb) e), Multiset.map_map]
    exact Multiset.map_congr rfl fun r hr => hu₂ r (hupp r hr)

end Levels

section Chords

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ}
  {u : X → H.Surface} {Pm Pp E : Set X} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- The heights of the chords of late terms are bounded. -/
theorem exists_bound_chords (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
    (hb : Tendsto b atTop (𝓝 0))
    (hchords : ∀ᶠ n in atTop, ∃ (t : Fin ρs.length → ℝ)
      (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
        ∀ q : E, D.deform (b n) q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord (U n) q (lab q).2) :
    ∃ M : ℝ, ∀ᶠ n in atTop, (∀ q ∈ E, |(D.deform (b n) q).im| ≤ M) ∧
      ∃ (t : Fin ρs.length → ℝ) (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
        StrictMono t ∧ (∀ l, |t l| ≤ M) ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
          ∀ q : E, D.deform (b n) q = 1 + t (lab q).1 * Complex.I ∧
            H.HasChord (U n) q (lab q).2 := by
  obtain ⟨M, hM⟩ := ((hR.punctures.1.subset subset_union_right).image fun q => |(v q).im|).bddAbove
  refine ⟨M + 1, ?_⟩
  filter_upwards [hchords, hb.eventually (D.eventually_dist_deform_le one_pos)] with n hn hd
  have hq : ∀ q ∈ E, |(D.deform (b n) q).im| ≤ M + 1 := fun q hq => by
    have h1 := (Complex.abs_im_le_norm (D.deform (b n) q - v q)).trans
      ((dist_eq_norm _ _).symm.trans_le (hd q))
    rw [Complex.sub_im] at h1
    linarith [hM (mem_image_of_mem _ hq),
      abs_sub_abs_le_abs_sub (D.deform (b n) q).im (v q).im]
  obtain ⟨t, lab, ht, hlab, hch⟩ := hn
  refine ⟨hq, t, lab, ht, fun l => ?_, hlab, hch⟩
  obtain ⟨c, hc⟩ := hR.nonempty_chords _ (List.getElem_mem (l := ρs) l.2)
  obtain ⟨q, -, hql⟩ := hlab.surjOn (show (l, c) ∈ {m | m.2 ∈ ρs[(m.1 : ℕ)]} from hc)
  have h := hq q q.2
  rw [(hch q).1, hql] at h
  simpa using h

end Chords

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [cs₁ : ChartedSpace (EuclideanHalfSpace 2) X₁] [cs₂ : ChartedSpace (EuclideanHalfSpace 2) X₂]
  [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂]
  {v₁ : X₁ → ℂ} {v₂ : X₂ → ℂ} {ι₁ κ₁ ι₂ κ₂ : Type} [Fintype ι₁] [Fintype κ₁] [Fintype ι₂]
  [Fintype κ₂]
  {D₁ : DeformationData v₁ ι₁ κ₁} {D₂ : DeformationData v₂ ι₂ κ₂}
  {u₁ : X₁ → H.Surface} {u₂ : X₂ → H.Surface} {Pm₁ Pp₁ E₁ : Set X₁} {Pm₂ Pp₂ E₂ : Set X₂}
  {V : Set H.Surface} {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b₁ : ℕ → D₁.Parameter} {b₂ : ℕ → D₂.Parameter}
  {U₁ : ℕ → X₁ → H.Surface} {U₂ : ℕ → X₂ → H.Surface} {s : ℕ → ℝ}
  {x z y : H.Generator} {ρ₁ ρ₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {n₁ n₂ n : H.Surface → ℤ}
  {w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- Late levels glue to curves with the tautological maps of the levels moved by the neck. -/
theorem eventually_exists_glued
    (hs : Tendsto s atTop atTop)
    (hU₁ : IsPerturbationFamily H D₁ V P₀ u₁ Pm₁ Pp₁ (fun _ => E₁) P b₁ U₁)
    (hU₂ : IsPerturbationFamily H D₂ V P₀ u₂ Pm₂ Pp₂ (fun _ => E₂) P b₂ U₂)
    (hsol₁ : ∀ᶠ j in atTop, ∀ p, (D₁.deform (b₁ j) p).im < s j + 2 →
      SolvesAt H D₁ (P j) (b₁ j) (U₁ j) p)
    (hsol₂ : ∀ᶠ j in atTop, ∀ p, -(s j + 2) < (D₂.deform (b₂ j) p).im →
      SolvesAt H D₂ (P j) (b₂ j) (U₂ j) p)
    (hR₁ : IsEmbeddedReference H D₁ x z ρ₁ Pm₁ Pp₁ E₁ u₁)
    (hR₂ : IsEmbeddedReference H D₂ z y ρ₂ Pm₂ Pp₂ E₂ u₂)
    (hagree : ∀ q ∈ Pp₁, ∀ q' ∈ Pm₂, u₁ q = u₂ q' →
      ∀ᶠ a : ℕ × X₁ × X₂ in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ Pp₁ → a.2.2 ∉ Pm₂ →
        D₁.deform (b₁ a.1) a.2.1 = D₂.deform (b₂ a.1) a.2.2 + 2 * s a.1 * Complex.I →
        |(D₁.deform (b₁ a.1) a.2.1).im - s a.1| < 2 → U₁ a.1 a.2.1 = U₂ a.1 a.2.2)
    (hsep₁ : ∀ q ∈ E₁, ∀ q' ∈ E₁, q ≠ q' → v₁ q = v₁ q' →
      ∀ᶠ a : ℕ × X₁ × X₁ in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E₁ → a.2.2 ∉ E₁ →
        D₁.deform (b₁ a.1) a.2.1 = D₁.deform (b₁ a.1) a.2.2 → U₁ a.1 a.2.1 ≠ U₁ a.1 a.2.2)
    (hsep₂ : ∀ q ∈ E₂, ∀ q' ∈ E₂, q ≠ q' → v₂ q = v₂ q' →
      ∀ᶠ a : ℕ × X₂ × X₂ in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E₂ → a.2.2 ∉ E₂ →
        D₂.deform (b₂ a.1) a.2.1 = D₂.deform (b₂ a.1) a.2.2 → U₂ a.1 a.2.1 ≠ U₂ a.1 a.2.2)
    (hmono₁ : ∀ i, ∀ q ∈ E₁, ∀ q', q' ∉ Pm₁ ∪ Pp₁ → q ≠ q' → v₁ q = v₁ q' →
      ∀ᶠ a : ℕ × X₁ × X₁ in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E₁ → a.2.2 ∉ E₁ →
        (v₁ a.2.1).re = 1 → D₁.deform (b₁ a.1) a.2.1 = D₁.deform (b₁ a.1) a.2.2 →
          U₁ a.1 a.2.1 ∈ range (H.arc i) → U₁ a.1 a.2.2 ∉ range (H.arc i))
    (hmono₂ : ∀ i, ∀ q ∈ E₂, ∀ q', q' ∉ Pm₂ ∪ Pp₂ → q ≠ q' → v₂ q = v₂ q' →
      ∀ᶠ a : ℕ × X₂ × X₂ in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E₂ → a.2.2 ∉ E₂ →
        (v₂ a.2.1).re = 1 → D₂.deform (b₂ a.1) a.2.1 = D₂.deform (b₂ a.1) a.2.2 →
          U₂ a.1 a.2.1 ∈ range (H.arc i) → U₂ a.1 a.2.2 ∉ range (H.arc i))
    (hchords₁ : ∀ᶠ j in atTop, ∃ (t : Fin ρ₁.length → ℝ)
      (lab : E₁ → Fin ρ₁.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρ₁[(l.1 : ℕ)]} ∧
        ∀ q : E₁, D₁.deform (b₁ j) q = 1 + t (lab q).1 * Complex.I ∧
          H.HasChord (U₁ j) q (lab q).2)
    (hchords₂ : ∀ᶠ j in atTop, ∃ (t : Fin ρ₂.length → ℝ)
      (lab : E₂ → Fin ρ₂.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρ₂[(l.1 : ℕ)]} ∧
        ∀ q : E₂, D₂.deform (b₂ j) q = 1 + t (lab q).1 * Complex.I ∧
          H.HasChord (U₂ j) q (lab q).2)
    {wn₁ wn₂ : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hwn₁ : ∀ᶠ j in atTop, IsTautological H Pm₁ Pp₁ (U₁ j) (D₁.deform (b₁ j)) (wn₁ j))
    (hwn₂ : ∀ᶠ j in atTop, IsTautological H Pm₂ Pp₂ (U₂ j) (D₂.deform (b₂ j)) (wn₂ j)) :
    ∀ᶠ j in atTop, ∃ w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 2) Y)
        (Pm Pp E : Set Y) (u : Y → H.Surface) (v : Y → ℂ),
        H.IsEmbeddedCurve (P j) x y (ρ₁ ++ ρ₂) Pm Pp E u v ∧ IsTautological H Pm Pp u v w) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ t < (2 : ℝ),
        stripForm w (σ, t) = stripForm (wn₁ j) (σ, t + s j)) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t > (-2 : ℝ),
        stripForm w (σ, t) = stripForm (wn₂ j) (σ, t - s j) := by
  have := hR₁.source.1
  have := hR₂.source.1
  obtain ⟨M₁, hM₁⟩ := exists_bound_chords hR₁ hU₁.tendsto_param hchords₁
  obtain ⟨M₂, hM₂⟩ := exists_bound_chords hR₂ hU₂.tendsto_param hchords₂
  -- the two parts are open and hold the points of bounded height
  have hopen₁ : ∀ᶠ j in atTop,
      IsOpen (lowerPart (fun q => D₁.deform (b₁ j) q + ((-s j : ℝ) : ℂ) * Complex.I) Pm₁ Pp₁ 2 ∩
        (Pm₁ ∪ Pp₁)ᶜ) ∧
      ∀ p ∈ lowerPart (fun q => D₁.deform (b₁ j) q + ((-s j : ℝ) : ℂ) * Complex.I) Pm₁ Pp₁ 2 ∩
        (Pm₁ ∪ Pp₁)ᶜ, SolvesAt H D₁ (P j) (b₁ j) (U₁ j) p := by
    filter_upwards [hsol₁,
      hU₁.tendsto_param.eventually (D₁.eventually_exists_adapted hR₁.isStripMap)] with j hj hn
    refine ⟨?_, fun p hp => hj p ?_⟩
    · have hcont : ContinuousOn (D₁.deform (b₁ j)) (Pm₁ ∪ Pp₁)ᶜ :=
        hn.elim fun C h => @IsStripMap.continuousOn X₁ _ C _ _ _ h.2
      convert (hcont.add
        (continuousOn_const (c := ((-s j : ℝ) : ℂ) * Complex.I))).isOpen_inter_preimage
        hR₁.isStripMap.finite.isClosed.isOpen_compl
        (isOpen_lt Complex.continuous_im (continuous_const (y := (2 : ℝ)))) using 1
      ext p
      simp only [lowerPart, mem_inter_iff, mem_compl_iff, mem_union, mem_ofPred_eq, mem_preimage,
        Pi.add_apply]
      tauto
    · have h := ((hp.1.resolve_left fun h => hp.2 (.inl h))).2
      simp at h
      linarith
  have hopen₂ : ∀ᶠ j in atTop,
      IsOpen (upperPart (fun q => D₂.deform (b₂ j) q + ((s j : ℝ) : ℂ) * Complex.I) Pm₂ Pp₂ (-2) ∩
        (Pm₂ ∪ Pp₂)ᶜ) ∧
      ∀ p ∈ upperPart (fun q => D₂.deform (b₂ j) q + ((s j : ℝ) : ℂ) * Complex.I) Pm₂ Pp₂ (-2) ∩
        (Pm₂ ∪ Pp₂)ᶜ, SolvesAt H D₂ (P j) (b₂ j) (U₂ j) p := by
    filter_upwards [hsol₂,
      hU₂.tendsto_param.eventually (D₂.eventually_exists_adapted hR₂.isStripMap)] with j hj hn
    refine ⟨?_, fun p hp => hj p ?_⟩
    · have hcont : ContinuousOn (D₂.deform (b₂ j)) (Pm₂ ∪ Pp₂)ᶜ :=
        hn.elim fun C h => @IsStripMap.continuousOn X₂ _ C _ _ _ h.2
      convert (hcont.add
        (continuousOn_const (c := ((s j : ℝ) : ℂ) * Complex.I))).isOpen_inter_preimage
        hR₂.isStripMap.finite.isClosed.isOpen_compl
        (isOpen_lt (continuous_const (y := (-2 : ℝ))) Complex.continuous_im) using 1
      ext p
      simp only [upperPart, mem_inter_iff, mem_compl_iff, mem_union, mem_ofPred_eq, mem_preimage,
        Pi.add_apply]
      tauto
    · have h := ((hp.1.resolve_left fun h => hp.2 (.inr h))).2
      simp at h
      linarith
  have hhold₁ : ∀ M : ℝ, ∀ᶠ j in atTop, ∀ p ∉ Pm₁ ∪ Pp₁, |(v₁ p).im| ≤ M →
      p ∈ lowerPart (fun q => D₁.deform (b₁ j) q + ((-s j : ℝ) : ℂ) * Complex.I) Pm₁ Pp₁ 2 ∩
        (Pm₁ ∪ Pp₁)ᶜ := fun M => by
    filter_upwards [hU₁.tendsto_param.eventually (D₁.eventually_dist_deform_le one_pos),
      hs.eventually_gt_atTop (M + 1)] with j hd hj p hp hM
    refine ⟨.inr ⟨fun h => hp (.inr h), ?_⟩, hp⟩
    have h1 := (Complex.abs_im_le_norm (D₁.deform (b₁ j) p - v₁ p)).trans
      ((dist_eq_norm _ _).symm.trans_le (hd p))
    simp at h1 ⊢
    linarith [(abs_le.1 h1).2, (abs_le.1 hM).2]
  have hhold₂ : ∀ M : ℝ, ∀ᶠ j in atTop, ∀ p ∉ Pm₂ ∪ Pp₂, |(v₂ p).im| ≤ M →
      p ∈ upperPart (fun q => D₂.deform (b₂ j) q + ((s j : ℝ) : ℂ) * Complex.I) Pm₂ Pp₂ (-2) ∩
        (Pm₂ ∪ Pp₂)ᶜ := fun M => by
    filter_upwards [hU₂.tendsto_param.eventually (D₂.eventually_dist_deform_le one_pos),
      hs.eventually_gt_atTop (M + 1)] with j hd hj p hp hM
    refine ⟨.inr ⟨fun h => hp (.inl h), ?_⟩, hp⟩
    have h1 := (Complex.abs_im_le_norm (D₂.deform (b₂ j) p - v₂ p)).trans
      ((dist_eq_norm _ _).symm.trans_le (hd p))
    simp at h1 ⊢
    linarith [(abs_le.1 h1).1, (abs_le.1 hM).1]
  filter_upwards [eventually_exists_lateLevel (r := fun j => -s j) hU₁ hR₁ hopen₁ hhold₁ hsep₁
      hmono₁,
    eventually_exists_lateLevel (r := s) hU₂ hR₂ hopen₂ hhold₂ hsep₂ hmono₂,
    eventually_exists_match hR₁.isStripMap hR₂.isStripMap hU₁.tendsto_param hU₂.tendsto_param hs
      hR₁.asymptotic.2.1 hR₂.asymptotic.1.1
      (hR₁.asymptotic.2.2.trans hR₂.asymptotic.1.2.symm) hagree,
    hM₁, hM₂, hwn₁, hwn₂, hs.eventually_gt_atTop (max M₁ M₂ + 2)]
    with j hL₁ hL₂ hφ hch₁ hch₂ hw₁ hw₂ hj
  obtain ⟨φ, hφs, hφt, hφd, hφU⟩ := hφ
  obtain ⟨hE₁, t₁, lab₁, hm₁, hb₁, hl₁, hc₁⟩ := hch₁
  obtain ⟨hE₂, t₂, lab₂, hm₂, hb₂, hl₂, hc₂⟩ := hch₂
  have hT₁ := isTautological_translate hw₁ (-s j)
  have hT₂ := isTautological_translate hw₂ (s j)
  have hjM := max_lt_iff.1 (lt_sub_iff_add_lt.2 hj)
  have hs' : φ.source = {r | r ∉ Pm₁ ∪ Pp₁ ∧
      |(D₁.deform (b₁ j) r + ((-s j : ℝ) : ℂ) * Complex.I).im| < 2} :=
    hφs.trans (by ext; simp [sub_eq_add_neg])
  have ht' : φ.target = {r | r ∉ Pm₂ ∪ Pp₂ ∧
      |(D₂.deform (b₂ j) r + ((s j : ℝ) : ℂ) * Complex.I).im| < 2} := hφt.trans (by ext; simp)
  have hd' : ∀ r ∈ φ.source, D₂.deform (b₂ j) (φ r) + ((s j : ℝ) : ℂ) * Complex.I =
      D₁.deform (b₁ j) r + ((-s j : ℝ) : ℂ) * Complex.I := fun r hr =>
    (hφd r hr).trans (by simp [sub_eq_add_neg])
  have hE₁' : ∀ q ∈ E₁, (D₁.deform (b₁ j) q + ((-s j : ℝ) : ℂ) * Complex.I).im <
    -2 := fun q hq => by
    simp
    linarith [hjM.1, (abs_le.1 (hE₁ q hq)).2]
  have hE₂' : ∀ q ∈ E₂, 2 < (D₂.deform (b₂ j) q + ((s j : ℝ) : ℂ) * Complex.I).im := fun q hq => by
    simp
    linarith [hjM.2, (abs_le.1 (hE₂ q hq)).1]
  have heq₁ : ∀ q : E₁, D₁.deform (b₁ j) q + ((-s j : ℝ) : ℂ) * Complex.I =
      1 + ((t₁ (lab₁ q).1 - s j : ℝ) : ℂ) * Complex.I := fun q => by
    rw [(hc₁ q).1]
    push_cast
    ring
  have heq₂ : ∀ q : E₂, D₂.deform (b₂ j) q + ((s j : ℝ) : ℂ) * Complex.I =
      1 + ((t₂ (lab₂ q).1 + s j : ℝ) : ℂ) * Complex.I := fun q => by
    rw [(hc₂ q).1]
    push_cast
    ring
  have hx : InjOn (U₁ j) Pm₁ ∧ U₁ j '' Pm₁ = x.1 :=
    ⟨hR₁.asymptotic.1.1.congr fun r hr => (hU₁.eq_of_puncture j (.inl hr)).symm,
      (image_congr fun r hr => hU₁.eq_of_puncture j (.inl hr)).trans hR₁.asymptotic.1.2⟩
  have hy : InjOn (U₂ j) Pp₂ ∧ U₂ j '' Pp₂ = y.1 :=
    ⟨hR₂.asymptotic.2.1.congr fun r hr => (hU₂.eq_of_puncture j (.inr hr)).symm,
      (image_congr fun r hr => hU₂.eq_of_puncture j (.inr hr)).trans hR₂.asymptotic.2.2⟩
  have hne : ∀ ρ ∈ ρ₁ ++ ρ₂, ρ.Nonempty := fun ρ hρ =>
    (List.mem_append.1 hρ).elim (hR₁.nonempty_chords ρ) (hR₂.nonempty_chords ρ)
  have hJj := hU₁.split.2.2 j
  obtain ⟨C₁, hC₁, hvC₁, hL₁⟩ := hL₁
  have hiff₁ := fun p => @IsAdapted.mem_boundary_iff X₁ _ C₁ cs₁ inferInstance _ hC₁ p
  obtain ⟨C₂, hC₂, hvC₂, hL₂⟩ := hL₂
  have hiff₂ := fun p => @IsAdapted.mem_boundary_iff X₂ _ C₂ cs₂ inferInstance _ hC₂ p
  obtain ⟨Y, iY, cY, Pm, Pp, E, u, v, w, hc, hw, he₁, he₂⟩ :=
    @exists_curve_of_levels k Z H X₁ X₂ _ _ C₁ C₂ (P j) V _ _ Pm₁ Pp₁ E₁ Pm₂ Pp₂ E₂ (U₁ j) (U₂ j)
      x y ρ₁ ρ₂ _ _ hJj hL₁ hL₂ φ hs' ht' hd' hφU hE₁' hE₂' hx hy hne
      ⟨fun l => t₁ l - s j, lab₁, fun _ _ h => sub_lt_sub_right (hm₁ h) _,
        fun l => by linarith [hjM.1, (abs_le.1 (hb₁ l)).2], hl₁, fun q =>
          ⟨heq₁ q, hasChord_congr (fun r => (hiff₁ r).symm) (hc₁ q).2⟩⟩
      ⟨fun l => t₂ l + s j, lab₂, fun _ _ h => add_lt_add_left (hm₂ h) _,
        fun l => by linarith [hjM.2, (abs_le.1 (hb₂ l)).1], hl₂, fun q =>
          ⟨heq₂ q, hasChord_congr (fun r => (hiff₂ r).symm) (hc₂ q).2⟩⟩
      hT₁ hT₂
  refine ⟨w, ⟨Y, iY, cY, Pm, Pp, E, u, v, hc, hw⟩, fun σ hσ t ht => ?_, fun σ hσ t ht => ?_⟩
  · rw [he₁ σ hσ t ht, stripForm_translate_eq _ _ hσ, neg_neg]
  · rw [he₂ σ hσ t ht, stripForm_translate_eq _ _ hσ, sub_eq_add_neg]

/-- **Late pairs glue.**  Late terms of two levels with a long neck give embedded curves of the sum
of the domains with the concatenated chords, whose tautological maps have the values of the levels
and are near the translates of those of the two limits. -/
theorem eventually_exists_brokenCurve
    (hs : Tendsto s atTop atTop)
    (hU₁ : IsPerturbationFamily H D₁ V P₀ u₁ Pm₁ Pp₁ (fun _ => E₁) P b₁ U₁)
    (hU₂ : IsPerturbationFamily H D₂ V P₀ u₂ Pm₂ Pp₂ (fun _ => E₂) P b₂ U₂)
    (hsol₁ : ∀ᶠ j in atTop, ∀ p, (D₁.deform (b₁ j) p).im < s j + 2 →
      SolvesAt H D₁ (P j) (b₁ j) (U₁ j) p)
    (hsol₂ : ∀ᶠ j in atTop, ∀ p, -(s j + 2) < (D₂.deform (b₂ j) p).im →
      SolvesAt H D₂ (P j) (b₂ j) (U₂ j) p)
    (hR₁ : IsEmbeddedReference H D₁ x z ρ₁ Pm₁ Pp₁ E₁ u₁)
    (hR₂ : IsEmbeddedReference H D₂ z y ρ₂ Pm₂ Pp₂ E₂ u₂)
    (hc₁ : IsSimpleCurve H (P₀ : H.StructureFamily) x z ρ₁ Pm₁ Pp₁ E₁ u₁ v₁)
    (hc₂ : IsSimpleCurve H (P₀ : H.StructureFamily) z y ρ₂ Pm₂ Pp₂ E₂ u₂ v₂)
    (hagree : ∀ q ∈ Pp₁, ∀ q' ∈ Pm₂, u₁ q = u₂ q' →
      ∀ᶠ a : ℕ × X₁ × X₂ in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ Pp₁ → a.2.2 ∉ Pm₂ →
        D₁.deform (b₁ a.1) a.2.1 = D₂.deform (b₂ a.1) a.2.2 + 2 * s a.1 * Complex.I →
        |(D₁.deform (b₁ a.1) a.2.1).im - s a.1| < 2 → U₁ a.1 a.2.1 = U₂ a.1 a.2.2)
    (hsep₁ : ∀ q ∈ E₁, ∀ q' ∈ E₁, q ≠ q' → v₁ q = v₁ q' →
      ∀ᶠ a : ℕ × X₁ × X₁ in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E₁ → a.2.2 ∉ E₁ →
        D₁.deform (b₁ a.1) a.2.1 = D₁.deform (b₁ a.1) a.2.2 → U₁ a.1 a.2.1 ≠ U₁ a.1 a.2.2)
    (hsep₂ : ∀ q ∈ E₂, ∀ q' ∈ E₂, q ≠ q' → v₂ q = v₂ q' →
      ∀ᶠ a : ℕ × X₂ × X₂ in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E₂ → a.2.2 ∉ E₂ →
        D₂.deform (b₂ a.1) a.2.1 = D₂.deform (b₂ a.1) a.2.2 → U₂ a.1 a.2.1 ≠ U₂ a.1 a.2.2)
    (hmono₁ : ∀ i, ∀ q ∈ E₁, ∀ q', q' ∉ Pm₁ ∪ Pp₁ → q ≠ q' → v₁ q = v₁ q' →
      ∀ᶠ a : ℕ × X₁ × X₁ in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E₁ → a.2.2 ∉ E₁ →
        (v₁ a.2.1).re = 1 → D₁.deform (b₁ a.1) a.2.1 = D₁.deform (b₁ a.1) a.2.2 →
          U₁ a.1 a.2.1 ∈ range (H.arc i) → U₁ a.1 a.2.2 ∉ range (H.arc i))
    (hmono₂ : ∀ i, ∀ q ∈ E₂, ∀ q', q' ∉ Pm₂ ∪ Pp₂ → q ≠ q' → v₂ q = v₂ q' →
      ∀ᶠ a : ℕ × X₂ × X₂ in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E₂ → a.2.2 ∉ E₂ →
        (v₂ a.2.1).re = 1 → D₂.deform (b₂ a.1) a.2.1 = D₂.deform (b₂ a.1) a.2.2 →
          U₂ a.1 a.2.1 ∈ range (H.arc i) → U₂ a.1 a.2.2 ∉ range (H.arc i))
    (hchords₁ : ∀ᶠ j in atTop, ∃ (t : Fin ρ₁.length → ℝ)
      (lab : E₁ → Fin ρ₁.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρ₁[(l.1 : ℕ)]} ∧
        ∀ q : E₁, D₁.deform (b₁ j) q = 1 + t (lab q).1 * Complex.I ∧
          H.HasChord (U₁ j) q (lab q).2)
    (hchords₂ : ∀ᶠ j in atTop, ∃ (t : Fin ρ₂.length → ℝ)
      (lab : E₂ → Fin ρ₂.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρ₂[(l.1 : ℕ)]} ∧
        ∀ q : E₂, D₂.deform (b₂ j) q = 1 + t (lab q).1 * Complex.I ∧
          H.HasChord (U₂ j) q (lab q).2)
    (hn₁ : H.IsDomain u₁ n₁) (hn₂ : H.IsDomain u₂ n₂)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet, n₁ a + n₂ a = n a)
    (hw₁ : IsTautological H Pm₁ Pp₁ u₁ v₁ w₁) (hw₂ : IsTautological H Pm₂ Pp₂ u₂ v₂ w₂)
    {W : Set (SymmetricProductSpace H.Surface H.genus × SymmetricProductSpace H.Surface H.genus)}
    (hW : IsOpen W) (hdiag : ∀ c, (c, c) ∈ W) :
    ∀ᶠ j in atTop, ∃ w ∈ tautMaps H (P j) x y n (ρ₁ ++ ρ₂),
      (∃ B : Set (ℝ × ℝ), B.Finite ∧ ∀ p ∉ B, p.1 ∈ Ioo (0 : ℝ) 1 →
        (p.2 < 1 → ∃ S : Finset X₁, (∀ r, r ∈ S ↔ r ∉ Pm₁ ∪ Pp₁ ∧
            D₁.deform (b₁ j) r = p.1 + (p.2 + s j : ℝ) * Complex.I) ∧
          SymmetricProductSpace.points (stripForm w p) = S.val.map (U₁ j)) ∧
        (-1 < p.2 → ∃ S : Finset X₂, (∀ r, r ∈ S ↔ r ∉ Pm₂ ∪ Pp₂ ∧
            D₂.deform (b₂ j) r = p.1 + (p.2 - s j : ℝ) * Complex.I) ∧
          SymmetricProductSpace.points (stripForm w p) = S.val.map (U₂ j))) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
        (t ≤ 1 → (stripForm w (σ, t), stripForm w₁ (σ, t + s j)) ∈ W) ∧
        (-1 ≤ t → (stripForm w (σ, t), stripForm w₂ (σ, t - s j)) ∈ W) := by
  have := hR₁.source.1
  have := hR₂.source.1
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) := ⟨w₁⟩
  obtain ⟨wn₁, hwn₁⟩ := Filter.Eventually.choice
    (r := fun j w' => IsTautological H Pm₁ Pp₁ (U₁ j) (D₁.deform (b₁ j)) w')
    (hU₁.exists_tautological hR₁)
  obtain ⟨wn₂, hwn₂⟩ := Filter.Eventually.choice
    (r := fun j w' => IsTautological H Pm₂ Pp₂ (U₂ j) (D₂.deform (b₂ j)) w')
    (hU₂.exists_tautological hR₂)
  have hl₁ := hU₁.tendsto_tautological hR₁ hw₁ hwn₁
  have hl₂ := hU₂.tendsto_tautological hR₂ hw₂ hwn₂
  obtain ⟨wg, hwg⟩ := Filter.Eventually.choice
    (eventually_exists_glued hs hU₁ hU₂ hsol₁ hsol₂ hR₁ hR₂ hagree hsep₁ hsep₂ hmono₁ hmono₂
      hchords₁ hchords₂ hwn₁ hwn₂)
  obtain ⟨A, hA, hAoff, hAmeet⟩ := DomainFiniteness.exists_finite_meetsEveryRegion (H := H)
  have hoff : ∀ a ∈ A, a ∉ H.alphaSet ∪ H.betaSet := fun a ha hh => disjoint_left.1 hAoff ha hh
  have hend : diskExtension w₁ Complex.I = diskExtension w₂ (-Complex.I) := by
    obtain ⟨-, hy₁, hz₁⟩ := hc₁.points_end hw₁
    obtain ⟨⟨hy₂, hz₂⟩, -⟩ := hc₂.points_end hw₂
    exact SymmetricProductSpace.ext ((Multiset.Nodup.ext hy₁ hy₂).2 fun a =>
      (hz₁ a).trans (hz₂ a).symm)
  have hmissI : ∀ a ∈ A, a ∉ SymmetricProductSpace.points (diskExtension w₁ (-Complex.I)) ∧
      a ∉ SymmetricProductSpace.points (diskExtension w₁ Complex.I) ∧
      a ∉ SymmetricProductSpace.points (diskExtension w₂ Complex.I) := fun a ha =>
    ⟨Adjunction.notMem_points_sphere hc₁ hw₁ (hoff a ha) (by simp),
      Adjunction.notMem_points_sphere hc₁ hw₁ (hoff a ha) (by simp),
      Adjunction.notMem_points_sphere hc₂ hw₂ (hoff a ha) (by simp)⟩
  have : SecondCountableTopology (SymmetricProductSpace H.Surface H.genus) :=
    secondCountableTopology_symmetricProduct
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hwind : ∀ᶠ j in atTop, ∀ a ∈ A, HasWindingAt a (wg j) (n a) :=
    hA.eventually_all.2 fun a ha => by
      rw [← hn a (hoff a ha)]
      exact eventually_hasWindingAt_broken hs hl₁ hl₂ (hwg.mono fun j hj => hj.2.1)
        (hwg.mono fun j hj => hj.2.2) hend (hmissI a ha).1 (hmissI a ha).2.1 (hmissI a ha).2.2
        (Adjunction.hasWindingAt_domain hc₁ hw₁ hU₁.split.2.1 hn₁ (hoff a ha))
        (Adjunction.hasWindingAt_domain hc₂ hw₂ hU₂.split.2.1 hn₂ (hoff a ha))
  filter_upwards [hwg, hwind, hwn₁, hwn₂,
    eventually_forall_mem_of_tendsto_continuousMap hl₁ hW hdiag,
    eventually_forall_mem_of_tendsto_continuousMap hl₂ hW hdiag] with j hg hwj hT₁ hT₂ hW₁ hW₂
  obtain ⟨⟨Y, iY, cY, Pm, Pp, E, u, v, hc, hw⟩, he₁, he₂⟩ := hg
  have hPj := hU₁.split.2.2 j
  have hsc := isSimpleCurve_of_isCurve hc
  have hdom : H.IsDomain u n := by
    have := hc.source.1
    have := hc.source.2
    obtain ⟨n', hn', -⟩ := CurveLocalDegree.exists_isDomain hPj hsc
    obtain ⟨hconst', B, hB, hnB⟩ := id hn'
    have hconst : ∀ a ∉ H.alphaSet ∪ H.betaSet,
        ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a := fun a ha b hb => by
      rw [← hn b (connectedComponentIn_subset _ _ hb), ← hn a ha, hn₁.1 a ha b hb,
        hn₂.1 a ha b hb]
    refine ⟨hconst, B, hB, fun a ha => ?_⟩
    have haC : a ∉ H.alphaSet ∪ H.betaSet := fun hh => ha (.inl hh)
    obtain ⟨b, hb, hab⟩ := hAmeet a haC
    rw [← hnB a ha, ← hconst' a haC b hab, ← hconst a haC b hab]
    exact (hwj b hb).unique (Adjunction.hasWindingAt_domain hsc hw hPj hn' (hoff b hb))
  refine ⟨wg j, ⟨Y, iY, cY, Pm, Pp, E, u, v, hc, hdom, hw⟩, ?_, fun σ hσ t => ⟨fun ht => ?_,
    fun ht => ?_⟩⟩
  · obtain ⟨B₁, hB₁, hp₁⟩ := hT₁
    obtain ⟨B₂, hB₂, hp₂⟩ := hT₂
    refine ⟨(fun p : ℝ × ℝ => (p.1, p.2 - s j)) '' B₁ ∪ (fun p : ℝ × ℝ => (p.1, p.2 + s j)) '' B₂,
      (hB₁.image _).union (hB₂.image _), fun p hp hp1 => ⟨fun hp2 => ?_, fun hp2 => ?_⟩⟩
    · obtain ⟨S, hS, hSw⟩ := hp₁ (p.1, p.2 + s j) (fun h => hp (.inl ⟨_, h, by simp⟩)) hp1
      refine ⟨S, hS, ?_⟩
      rw [show p = (p.1, p.2) from rfl, he₁ p.1 (Ioo_subset_Icc_self hp1) p.2 (by linarith)]
      exact hSw
    · obtain ⟨S, hS, hSw⟩ := hp₂ (p.1, p.2 - s j) (fun h => hp (.inr ⟨_, h, by simp⟩)) hp1
      refine ⟨S, hS, ?_⟩
      rw [show p = (p.1, p.2) from rfl, he₂ p.1 (Ioo_subset_Icc_self hp1) p.2 (by linarith)]
      exact hSw
  · rw [he₁ σ hσ t (by linarith), StripDisc.stripForm_eq, StripDisc.stripForm_eq, diskExtension,
      diskExtension]
    have hz := StripDisc.stripMap_mem_closedBall
      (w := Complex.equivRealProdCLM.symm (σ, t + s j))
      (by rw [StripDisc.re_equivRealProdCLM_symm]; exact hσ)
    rw [dif_pos hz, dif_pos hz]
    exact hW₁ ⟨_, hz⟩
  · rw [he₂ σ hσ t (by linarith), StripDisc.stripForm_eq, StripDisc.stripForm_eq, diskExtension,
      diskExtension]
    have hz := StripDisc.stripMap_mem_closedBall
      (w := Complex.equivRealProdCLM.symm (σ, t - s j))
      (by rw [StripDisc.re_equivRealProdCLM_symm]; exact hσ)
    rw [dif_pos hz, dif_pos hz]
    exact hW₂ ⟨_, hz⟩

end BorderedFloer.Strips
