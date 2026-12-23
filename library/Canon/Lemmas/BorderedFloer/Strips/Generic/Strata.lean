/-
Strata of simple curves by the positions of their branch values.
-/
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.BorderedFloer.Strips.Generic.Translate
import Canon.Lemmas.BorderedFloer.Strips.Source.Data
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Rat.Encodable

/-!
# Strata of simple curves

A stratum fixes the generators, the chords and disjoint rational boxes, one for each critical value
of the projection to the strip.  Inside a stratum the source of a nearby curve is the same branched
cover with moved values, so no unfolding of branch points is needed.  There are countably many
strata, every non-trivial simple curve lies in one, and so do its small translates.

## Main definitions

* `BorderedFloer.Strips.criticalValues`: the values at the points where the map is not injective.
* `BorderedFloer.Strips.StratumType`: the strata.
* `BorderedFloer.Strips.stratumMaps`: the tautological maps of the curves of a stratum.

## Main results

* `BorderedFloer.Strips.exists_stratumType`: every non-trivial simple curve lies in a stratum.
* `BorderedFloer.Strips.eventually_translate_mem_stratumMaps`: small translates stay in it.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

/-- The critical values of a map of a surface: its values at the interior points near which it is
not injective. -/
def criticalValues {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    (v : X → ℂ) : Set ℂ :=
  v '' {q | q ∉ (𝓡∂ 2).boundary X ∧ ∀ U ∈ 𝓝 q, ¬ InjOn v U}

/-- An open box with rational corners. -/
def ratBox (b : (ℚ × ℚ) × (ℚ × ℚ)) : Set ℂ :=
  {z | z.re ∈ Ioo (b.1.1 : ℝ) b.1.2 ∧ z.im ∈ Ioo (b.2.1 : ℝ) b.2.2}

/-- The box is open. -/
theorem isOpen_ratBox (b : (ℚ × ℚ) × (ℚ × ℚ)) : IsOpen (ratBox b) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

/-- The boxes are a basis. -/
theorem exists_ratBox {c : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 c) : ∃ b, c ∈ ratBox b ∧ ratBox b ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨a₁, ha₁, ha₁'⟩ := exists_rat_btwn (show c.re - ε / 2 < c.re by linarith)
  obtain ⟨a₂, ha₂, ha₂'⟩ := exists_rat_btwn (show c.re < c.re + ε / 2 by linarith)
  obtain ⟨b₁, hb₁, hb₁'⟩ := exists_rat_btwn (show c.im - ε / 2 < c.im by linarith)
  obtain ⟨b₂, hb₂, hb₂'⟩ := exists_rat_btwn (show c.im < c.im + ε / 2 by linarith)
  refine ⟨((a₁, a₂), b₁, b₂), ⟨⟨ha₁', ha₂⟩, hb₁', hb₂⟩, fun z hz => hεU ?_⟩
  rw [Metric.mem_ball, Complex.dist_eq]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have hre : |(z - c).re| < ε / 2 := by
    rw [Complex.sub_re, abs_lt]; exact ⟨by linarith, by linarith⟩
  have him : |(z - c).im| < ε / 2 := by
    rw [Complex.sub_im, abs_lt]; exact ⟨by linarith, by linarith⟩
  linarith [Complex.norm_le_abs_re_add_abs_im (z - c)]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

variable (H) in
/-- A stratum: the generators, the chords and the boxes of the critical values. -/
structure StratumType where
  /-- The generator at `-∞`. -/
  bottom : H.Generator
  /-- The generator at `+∞`. -/
  top : H.Generator
  /-- The chords. -/
  chords : List (Finset (Fin (4 * k) × Fin (4 * k)))
  /-- The number of critical values. -/
  count : ℕ
  /-- Their boxes. -/
  box : Fin count → (ℚ × ℚ) × (ℚ × ℚ)

/-- There are countably many strata. -/
instance : Countable (StratumType H) :=
  have := finite_generators H
  Function.Injective.countable (f := fun t : StratumType H =>
    (t.bottom, t.top, t.chords,
      (⟨t.count, t.box⟩ : Σ n : ℕ, Fin n → (ℚ × ℚ) × (ℚ × ℚ))))
    fun s t h => by
      cases s
      cases t
      simp only [Prod.mk.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
      simp only [heq_eq_eq] at h
      rw [h]

variable (H) in
/-- The curve `(u, v)` has one critical value in each box of the stratum and none elsewhere, the
boxes being disjoint, and it is not made of trivial strips. -/
def IsInStratum {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    (t : StratumType H) (u : X → H.Surface) (v : X → ℂ) : Prop :=
  (∃ q, u q ∉ t.bottom.1) ∧ (Pairwise fun i j => Disjoint (ratBox (t.box i)) (ratBox (t.box j))) ∧
    (∀ c ∈ criticalValues v, ∃ i, c ∈ ratBox (t.box i)) ∧
      ∀ i, ∃! c, c ∈ criticalValues v ∧ c ∈ ratBox (t.box i)

variable (H) in
/-- The tautological maps of the curves of a stratum. -/
def stratumMaps (t : StratumType H) (J : H.StructureFamily) :
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) :=
  {w | ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
    (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ),
      IsSimpleCurve H J t.bottom t.top t.chords Pm Pp E u v ∧ IsTautological H Pm Pp u v w ∧
        IsInStratum H t u v}

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- There are finitely many critical values. -/
theorem IsSimpleCurve.finite_criticalValues (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    (criticalValues v).Finite := by
  have := h.source.1
  have := h.source.2
  exact h.isStripMap.finite_not_injOn.image v

/-- **Every non-trivial simple curve lies in a stratum.** -/
theorem exists_stratumType (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) (hne : ∃ q, u q ∉ x.1) :
    ∃ t : StratumType H, t.bottom = x ∧ t.top = y ∧ t.chords = ρs ∧
      IsInStratum H t u v ∧ w ∈ stratumMaps H t J := by
  set S := criticalValues v
  obtain ⟨U, hU, hUd⟩ := h.finite_criticalValues.t2_separation
  choose b hbc hbU using fun c : S => exists_ratBox ((hU c.1).2.mem_nhds (hU c.1).1)
  have := h.finite_criticalValues.fintype
  let e := Fintype.equivFin S
  have key : IsInStratum H ⟨x, y, ρs, Fintype.card S, fun i => b (e.symm i)⟩ u v := by
    refine ⟨hne, fun i j hij => ?_, fun c hc => ⟨e ⟨c, hc⟩, ?_⟩, fun i => ?_⟩
    · exact (hUd (e.symm i).2 (e.symm j).2 fun he =>
        hij (e.symm.injective (Subtype.ext he))).mono (hbU _) (hbU _)
    · show c ∈ ratBox (b (e.symm (e ⟨c, hc⟩)))
      rw [e.symm_apply_apply]
      exact hbc _
    · refine ⟨(e.symm i).1, ⟨(e.symm i).2, hbc _⟩, fun c hc => ?_⟩
      by_contra hne'
      exact disjoint_left.1 (hUd hc.1 (e.symm i).2 hne') (hU c).1 (hbU _ hc.2)
  exact ⟨_, rfl, rfl, rfl, key, X, inferInstance, inferInstance, Pm, Pp, E, u, v, h, hw, key⟩

/-- The critical values of a translate are translated. -/
theorem criticalValues_translate (v : X → ℂ) (a : ℂ) :
    criticalValues (fun q => v q + a) = (fun c => c + a) '' criticalValues v := by
  rw [criticalValues, criticalValues, image_image]
  congr 1
  ext q
  simp only [mem_ofPred_eq, InjOn, add_left_inj]

/-- **Small translates stay in the stratum.** -/
theorem eventually_translate_mem_stratumMaps {t : StratumType H}
    (hw : w ∈ stratumMaps H t J) :
    ∀ᶠ τ : ℝ in 𝓝 0, FloerAnalysis.translate τ w ∈ stratumMaps H t J := by
  obtain ⟨X', _, _, Pm', Pp', E', u', v', h, hT, hne, hdisj, hcov, huni⟩ := hw
  choose c hc huniq using huni
  have hev : ∀ᶠ τ : ℝ in 𝓝 0, ∀ i, c i + (-τ : ℝ) * Complex.I ∈ ratBox (t.box i) := by
    refine eventually_all.2 fun i => ?_
    have hcont : Continuous fun τ : ℝ => c i + (-τ : ℝ) * Complex.I := by fun_prop
    exact hcont.continuousAt.eventually_mem ((isOpen_ratBox _).mem_nhds (by simpa using (hc i).2))
  filter_upwards [hev] with τ hτ
  refine ⟨X', inferInstance, inferInstance, Pm', Pp', E', u', _, h.translate (-τ), hT.translate τ,
    hne, hdisj, ?_, fun i => ?_⟩
  · rw [criticalValues_translate]
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨i, hi⟩ := hcov d hd
    exact ⟨i, huniq i d ⟨hd, hi⟩ ▸ hτ i⟩
  · rw [criticalValues_translate]
    refine ⟨c i + (-τ : ℝ) * Complex.I, ⟨⟨_, (hc i).1, rfl⟩, hτ i⟩, ?_⟩
    rintro _ ⟨⟨d, hd, rfl⟩, hdi⟩
    obtain ⟨j, hj⟩ := hcov d hd
    have hij : i = j := by_contra fun hij =>
      disjoint_left.1 (hdisj hij) hdi (huniq j d ⟨hd, hj⟩ ▸ hτ j)
    rw [hij, huniq j d ⟨hd, hj⟩]

end BorderedFloer.Strips
