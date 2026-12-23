/-
Sequences of curves with convergent tautological maps.
-/
import Canon.Lemmas.BorderedFloer.CurveProjection
import Canon.Lemmas.BorderedFloer.Strips.Source.Matching
import Canon.Lemmas.BorderedFloer.Strips.Source.Completion

/-!
# Curves near a curve

Let the tautological maps of simple curves, each for its own structures, converge to that of a
simple curve.  Near a point of the limit where the projection is injective and whose value no
other point of its fibre shares, each late curve has over the deformed image of every nearby point
exactly one point with a nearby value.

Only convergence near that value is used, so the late curves may have other ends and chords, as
translates of curves near a broken curve do near one of its levels.

## Main definitions

* `BorderedFloer.Strips.IsApproximationOn`: tuples converging at part of the disc.
* `BorderedFloer.Strips.IsEmbeddedApproximationOn`: embedded curves, converging structures.
* `BorderedFloer.Strips.IsApproximation`: tuples converging uniformly, the same ends and chords.
* `BorderedFloer.Strips.IsEmbeddedApproximation`: embedded curves, converging structures.

## Main results

* `BorderedFloer.Strips.tendsto_fibreValues`: the tuples converge.
* `BorderedFloer.Strips.IsApproximationOn.exists_nhds_existsUnique`: the single points.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis DiscBranchedCover StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}

variable (H) in
/-- Simple curves from `x` to `y` with the same sets of chords, the `n`-th for the structures
`Jn n`, whose tautological maps converge to the tautological map `w` of the simple curve
`(u, v)`. -/
structure IsApproximation (J : H.StructureFamily) (Jn : ℕ → H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm Pp E : Set X) (u : X → H.Surface)
    (v : X → ℂ) (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (Pmn Ppn En : ∀ n, Set (Xn n)) (un : ∀ n, Xn n → H.Surface) (vn : ∀ n, Xn n → ℂ) : Prop where
  /-- The limit is a simple curve. -/
  curve : IsSimpleCurve H J x y ρs Pm Pp E u v
  /-- Its tautological map. -/
  tautological : IsTautological H Pm Pp u v w
  /-- The curves are simple. -/
  curves : ∀ n, IsSimpleCurve H (Jn n) x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n)
  /-- Their tautological maps converge. -/
  converges : ∃ wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
    (∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n)) ∧ Tendsto wn atTop (𝓝 w)

variable (H) in
/-- Simple curves from `x'` to `y'`, with sets of chords `ρs'`, the `n`-th for the structures
`Jn n`, whose tuples converge at the points of the disc in `O` to those of the simple curve
`(u, v)` from `x` to `y`. -/
structure IsApproximationOn (O : Set ℂ) (J : H.StructureFamily) (Jn : ℕ → H.StructureFamily)
    (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (x' y' : H.Generator)
    (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm Pp E : Set X) (u : X → H.Surface)
    (v : X → ℂ) (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (Pmn Ppn En : ∀ n, Set (Xn n)) (un : ∀ n, Xn n → H.Surface) (vn : ∀ n, Xn n → ℂ) : Prop where
  /-- The limit is a simple curve. -/
  curve : IsSimpleCurve H J x y ρs Pm Pp E u v
  /-- Its tautological map. -/
  tautological : IsTautological H Pm Pp u v w
  /-- The curves are simple. -/
  curves : ∀ n, IsSimpleCurve H (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n)
  /-- Their tuples converge at the points of the disc in `O`. -/
  converges : ∃ wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
    (∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n)) ∧ ∀ ζ ∈ O,
      Tendsto (fun a : ℕ × ℂ => fibreValues H (wn a.1) a.2)
        (atTop ×ˢ 𝓝[closedBall 0 1] ζ) (𝓝 (fibreValues H w ζ))

variable (H) in
/-- An approximation on part of the disc of an embedded curve by embedded curves for converging
structures. -/
structure IsEmbeddedApproximationOn (O : Set ℂ) (J : H.StructureFamily)
    (Jn : ℕ → H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (x' y' : H.Generator)
    (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm Pp E : Set X) (u : X → H.Surface)
    (v : X → ℂ) (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (Pmn Ppn En : ∀ n, Set (Xn n)) (un : ∀ n, Xn n → H.Surface) (vn : ∀ n, Xn n → ℂ) : Prop
    extends IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn where
  /-- The limit is embedded. -/
  embedded : H.IsEmbeddedCurve J x y ρs Pm Pp E u v
  /-- The curves are embedded. -/
  embeddeds : ∀ n, H.IsEmbeddedCurve (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n)
  /-- The structures converge. -/
  structures : Tendsto (β := EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) Jn atTop (𝓝 J)

variable (H) in
/-- An approximation of an embedded curve by embedded curves for converging structures. -/
structure IsEmbeddedApproximation (J : H.StructureFamily) (Jn : ℕ → H.StructureFamily)
    (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm Pp E : Set X)
    (u : X → H.Surface) (v : X → ℂ)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (Pmn Ppn En : ∀ n, Set (Xn n)) (un : ∀ n, Xn n → H.Surface) (vn : ∀ n, Xn n → ℂ) : Prop
    extends IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn where
  /-- The limit is embedded. -/
  embedded : H.IsEmbeddedCurve J x y ρs Pm Pp E u v
  /-- The curves are embedded. -/
  embeddeds : ∀ n, H.IsEmbeddedCurve (Jn n) x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n)
  /-- The structures converge. -/
  structures : Tendsto (β := EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) Jn atTop (𝓝 J)

/-- Convergent maps of the disc at convergent points. -/
theorem tendsto_fibreValues {α : Type*} {l : Filter α}
    {W : α → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {ζ : α → ℂ}
    {ζ₀ : ℂ} (hW : Tendsto W l (𝓝 w)) (hζ : Tendsto ζ l (𝓝 ζ₀)) (hζ₀ : ‖ζ₀‖ ≤ 1)
    (hle : ∀ᶠ a in l, ‖ζ a‖ ≤ 1) :
    Tendsto (fun a => fibreValues H (W a) (ζ a)) l (𝓝 (fibreValues H w ζ₀)) := by
  classical
  have hmem : ∀ c : ℂ, ‖c‖ ≤ 1 → -(Complex.I * c) ∈ closedBall (0 : ℂ) 1 := fun c hc => by
    simpa using hc
  let p : α → closedBall (0 : ℂ) 1 := fun a =>
    if h : ‖ζ a‖ ≤ 1 then ⟨_, hmem _ h⟩ else ⟨_, hmem _ hζ₀⟩
  have hp : Tendsto p l (𝓝 ⟨_, hmem _ hζ₀⟩) := by
    rw [tendsto_subtype_rng]
    refine ((hζ.const_mul Complex.I).neg).congr' ?_
    filter_upwards [hle] with a ha
    simp [p, dif_pos ha]
  have h := (continuous_eval.tendsto (w, (⟨_, hmem _ hζ₀⟩ : closedBall (0 : ℂ) 1))).comp
    (hW.prodMk_nhds hp)
  rw [fibreValues, StripDisc.diskExtension_apply (hmem _ hζ₀)]
  refine h.congr' ?_
  filter_upwards [hle] with a ha
  simp [fibreValues, StripDisc.diskExtension_apply (hmem _ ha), p, dif_pos ha]

/-- Uniform convergence is convergence at every point of the disc. -/
theorem IsApproximation.toApproximationOn
    (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn) :
    IsApproximationOn H (closedBall 0 1) J Jn x y ρs x y ρs Pm Pp E u v w Pmn Ppn En un vn where
  curve := hA.curve
  tautological := hA.tautological
  curves := hA.curves
  converges := by
    obtain ⟨wn, hwn, hlim⟩ := hA.converges
    exact ⟨wn, hwn, fun ζ hζ => tendsto_fibreValues (hlim.comp tendsto_fst)
      (tendsto_snd.mono_right nhdsWithin_le_nhds) (mem_closedBall_zero_iff.1 hζ)
      ((tendsto_snd.eventually eventually_mem_nhdsWithin).mono fun a ha =>
        mem_closedBall_zero_iff.1 ha)⟩

/-- An embedded approximation is one on the whole disc. -/
theorem IsEmbeddedApproximation.toEmbeddedApproximationOn
    (hA : IsEmbeddedApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn) :
    IsEmbeddedApproximationOn H (closedBall 0 1) J Jn x y ρs x y ρs Pm Pp E u v w Pmn Ppn En un
      vn :=
  ⟨hA.toIsApproximation.toApproximationOn, hA.embedded, hA.embeddeds, hA.structures⟩

variable {O : Set ℂ}

namespace IsApproximationOn

variable (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
include hA

/-- The source of the limit is a Riemann surface with boundary. -/
theorem borderedRiemannSurface : BorderedRiemannSurface X := hA.curve.source.2

/-- The source of the limit is compact. -/
theorem compactSpace : CompactSpace X := hA.curve.source.1

/-- Its projection is a map to the strip. -/
theorem isStripMap : IsStripMap v Pm Pp := hA.curve.isStripMap

/-- The sources of the nearby curves have points if that of the curve has. -/
theorem nonempty_source (n : ℕ) (r : X) : Nonempty (Xn n) := by
  have := hA.compactSpace
  have := hA.borderedRiemannSurface
  have := (hA.curves n).source.1
  have := (hA.curves n).source.2
  obtain ⟨p, -, hp⟩ := hA.curve.branchedCover.1 r
  have h1 : 0 < Pm.ncard := (ncard_pos (hA.isStripMap.finite.subset subset_union_left)).2 ⟨p, hp⟩
  rw [← hA.curve.asymptotic.1.1.ncard_image, hA.curve.asymptotic.1.2,
    CurveProjection.ncard_generator x, ← CurveProjection.ncard_generator x',
    ← (hA.curves n).asymptotic.1.2, (hA.curves n).asymptotic.1.1.ncard_image] at h1
  obtain ⟨q, -⟩ := nonempty_of_ncard_ne_zero h1.ne'
  exact ⟨q⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : DeformationData v ι κ)
  {b : ℕ → D.Parameter}

/-- The deformed images of nearby points are eventually in the disc and converge. -/
theorem tendsto_completion (hb : Tendsto b atTop (𝓝 0)) (r₀ : X) :
    Tendsto (fun a : ℕ × X => completion (D.deform (b a.1)) Pm Pp a.2) (atTop ×ˢ 𝓝 r₀)
        (𝓝 (completion v Pm Pp r₀)) ∧
      ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀, ‖completion (D.deform (b a.1)) Pm Pp a.2‖ ≤ 1 := by
  have := hA.borderedRiemannSurface
  refine ⟨(D.tendsto_completion_deform hA.isStripMap r₀).comp
    ((hb.comp tendsto_fst).prodMk_nhds tendsto_snd), ?_⟩
  exact (tendsto_fst.eventually
    (hb.eventually (D.eventually_norm_completion_deform_le hA.isStripMap))).mono fun a ha => ha a.2

/-- **The single points.** -/
theorem exists_nhds_existsUnique (hb : Tendsto b atTop (𝓝 0)) {r₀ : X}
    (hO : completion v Pm Pp r₀ ∈ O) (hr : IsSimplePoint (completion v Pm Pp) r₀)
    (hsep : ∀ q, completion v Pm Pp q = completion v Pm Pp r₀ → u q = u r₀ → q = r₀)
    {N : Set H.Surface} (hN : N ∈ 𝓝 (u r₀)) :
    ∃ N' ⊆ N, IsOpen N' ∧ u r₀ ∈ N' ∧ ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀,
      ∃! q, completion (vn a.1) (Pmn a.1) (Ppn a.1) q = completion (D.deform (b a.1)) Pm Pp a.2 ∧
        un a.1 q ∈ N' := by
  obtain ⟨N', hN', ho, hm, hev⟩ :=
    exists_nhds_existsUnique_mem hA.curve hA.tautological hr hsep hN
  obtain ⟨wn, hwn, hlim⟩ := hA.converges
  obtain ⟨hζ, hle⟩ := hA.tendsto_completion D hb r₀
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  refine ⟨N', hN', ho, hm, ?_⟩
  filter_upwards [((hlim _ hO).comp (tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2
    ⟨hζ, hle.mono fun a ha => mem_closedBall_zero_iff.2 ha⟩))).eventually hev, hle] with a ha hale
  obtain ⟨Q, i, hQ, hi⟩ := ha
  exact existsUnique_preimage (hA.curves a.1) (hwn a.1) hale hQ hi

end IsApproximationOn

end BorderedFloer.Strips
