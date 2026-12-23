/-
The moduli spaces of a bordered diagram, described by the images of embedded curves.
-/
import Canon.Lemmas.BorderedFloer.StrongMonotone
import Canon.Lemmas.BorderedFloer.CurveImage.Holomorphic
import Canon.Lemmas.BorderedFloer.CurveImage.Translation
import Canon.Lemmas.BorderedFloer.CurveRegularity
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Adjunction
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.AngularExists
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerField
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelIndex
import Canon.Lemmas.BorderedFloer.Strips.East.SimpleCriterion
import Canon.Lemmas.BorderedFloer.Strips.Assembly.ChordsOfImage
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.SourceSmooth

/-!
# Embedded curves and their images

The points of the embedded moduli space are classes of curves with a decorated source of the right
Euler characteristic.  These curves are the embedded ones, they are strongly boundary monotone, and
their classes are known from their images.  So for an admissible almost complex structure the moduli
space and the count of curves may be read off from the images of embedded curves.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.isEmbeddedCurve_iff`: a curve is embedded exactly when its
  source has the embedded Euler characteristic.
* `BorderedFloer.AnalyticBorderedDiagram.bijOn_image`: the embedded moduli space is in bijection
  with the images of embedded curves up to translation.
* `BorderedFloer.AnalyticBorderedDiagram.curveCount_eq_imageCount`: the two counts agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.admissibleStructures} {S : DecoratedSource k}
  [ChartedSpace (EuclideanHalfSpace 2) S.Surface] {u : S.Surface → H.Surface} {v : S.Surface → ℂ}

/-- A curve gives the data of a weakly monotone one. -/
theorem IsCurve.isWeakCurve (h : H.IsCurve J S u v) :
    IsWeakCurve H (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) S.minus S.plus S.east u v where
  source := ⟨S.surface_spec.1, h.source.1⟩
  punctures := ⟨S.label_spec.1, h.source.2, S.label_spec.2⟩
  continuous := ⟨h.continuous.1, fun q hq => by
    by_cases hE : q ∈ S.east
    · exact (h.continuous.2 q hE).continuousWithinAt
    · exact (h.holomorphic.1 q fun e => e.elim hq hE).2.continuousAt.continuousWithinAt⟩
  holomorphic e he := by
    have := h.source.1
    have hol := fun z hz => h.holomorphic.2 e he z (And.left hz) (And.right hz)
    refine ⟨fun z hz => ?_, fun z hz => (hol z hz).1.differentiableWithinAt,
      fun z hz => (hol z hz).2⟩
    have hq : BorderedRiemannSurface.insideParam e z ∉ S.minus ∪ S.plus ∪ S.east := fun hq =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        (BorderedRiemannSurface.insideParam_mem_interior he hz) (h.source.2 hq)
    exact ((h.holomorphic.1 _ hq).1.comp z ((Strips.contMDiffWithinAt_param he
      ⟨hz.1.le, hz.2⟩).contMDiffAt (mem_of_superset ((isOpen_lt continuous_const
        Complex.continuous_im).mem_nhds hz.1) fun w hw =>
          (show 0 < w.im from hw).le))).contMDiffWithinAt
  strip := h.strip
  boundary := h.boundary
  eq_puncture_iff := h.eq_puncture_iff
  tendsto := h.tendsto
  branchedCover := h.branchedCover
  monotone t := (h.monotone t).2

/-- **Strong boundary monotonicity.**  A curve between two generators, with chords that are strongly
boundary monotone, has the data of a strongly monotone curve. -/
theorem IsCurve.isCurveData (h : H.IsCurve J S u v) {x y : H.Generator}
    (hx : BijOn u S.minus x.1) (hy : BijOn u S.plus y.1)
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hρ : IsStronglyBoundaryMonotone Z (H.occupied x) ρs) {P : S.east → Fin ρs.length}
    (hP : Function.Surjective P) (hc : ∀ i, BijOn S.chord (P ⁻¹' {i}) ρs[(i : ℕ)])
    (hPv : ∀ q r, P q < P r ↔ (v q).im < (v r).im) :
    Strips.IsCurveData H (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y ρs S.minus S.plus S.east
      u v := by
  have hw := h.isWeakCurve
  choose g hg using hP
  have hsame : ∀ q r, P q = P r → (v q).im = (v r).im := fun q r e => le_antisymm
    (not_lt.1 fun h' => ((hPv r q).2 h').ne e.symm) (not_lt.1 fun h' => ((hPv q r).2 h').ne e)
  have hchords : ∃ (τ : Fin ρs.length → ℝ)
      (lab : S.east → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
        StrictMono τ ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
          ∀ q : S.east, v q = 1 + τ (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2 := by
    refine ⟨fun i => (v (g i)).im, fun q => (P q, S.chord q), fun i j hij =>
      (hPv _ _).1 (by rwa [hg, hg]), ⟨fun q _ => (hc _).mapsTo rfl, fun q _ r _ e => ?_,
        fun l hl => ?_⟩, fun q => ⟨Complex.ext (by simp [hw.re_east q.2])
          (by simp [hsame _ _ (hg (P q))]), h.hasChord q⟩⟩
    · exact (hc _).injOn rfl (congrArg Prod.fst e).symm (congrArg Prod.snd e)
    · obtain ⟨q, hq, e⟩ := (hc l.1).surjOn hl
      exact ⟨q, mem_univ q, Prod.ext hq e⟩
  obtain ⟨V, hV, hJ⟩ := J.2
  exact {
    source := hw.source
    punctures := hw.punctures
    continuous := hw.continuous
    holomorphic := hw.holomorphic
    strip := hw.strip
    boundary := hw.boundary
    eq_puncture_iff := hw.eq_puncture_iff
    tendsto := hw.tendsto
    asymptotic := ⟨⟨hx.injOn, hx.image_eq⟩, hy.injOn, hy.image_eq⟩
    branchedCover := ⟨hw.isStripMap.meets, hw.branchedCover.2⟩
    monotone := fun t => ⟨(h.monotone t).1, (h.monotone t).2,
      hw.isStrongAt hV (fun s hs a ha w => (hJ.2 s hs).2 a ha w) hx.image_eq hρ hchords t⟩
    avoids := h.avoids
    chords := hchords }

/-- **The adjunction for curves.**  The Euler characteristic of the source of a strongly monotone
curve is the embedded one exactly when the curve is embedded. -/
theorem isEmbeddedCurve_iff {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
    {u : X → H.Surface} {v : X → ℂ} {n : H.Surface → ℤ} {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hJ : J ∈ H.admissibleStructures) (hn : H.IsDomain u n) :
    H.IsEmbeddedCurve J x y ρs Pm Pp E u v ↔ Strips.IsCurveData H J x y ρs Pm Pp E u v ∧
      (∀ ρ ∈ ρs, ρ.Nonempty) ∧
        (AlgebraicTopology.eulerCharacteristic X : ℚ) = H.embeddedCharacteristic x y n ρs := by
  obtain ⟨N, hN, hJN⟩ := id hJ
  have key : ∀ h : Strips.IsCurveData H J x y ρs Pm Pp E u v, ∃ d : ℕ,
      (AlgebraicTopology.eulerCharacteristic X : ℚ) =
        H.embeddedCharacteristic x y n ρs + 2 * d ∧
      (d = 0 ↔ InjOn (fun q => (u q, v q)) (Pm ∪ Pp ∪ E)ᶜ ∧
        ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → Strips.Adjunction.IsImmersedOver u v c) := fun h => by
    have hs : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v :=
      { toIsCurveData := h, simple := h.finite_doublePoints hJN hN }
    obtain ⟨V, hV⟩ := Strips.Adjunction.exists_isAngularField (H := H)
    obtain ⟨hjump, m, hm⟩ := hs.exists_quadrantSums hJN hn
    obtain ⟨d, hid, hd⟩ := Strips.Adjunction.exists_adjunction hs hN hJN hV hn hjump hm
    refine ⟨d, ?_, hd⟩
    have h1 := Strips.Adjunction.maslovNumber_eq_two_mul_eulerMeasure hV hn.1 hjump
    have h2 := congrArg (fun z : ℤ => (z : ℚ)) hid
    push_cast at h2
    rw [h1] at h2
    rw [embeddedCharacteristic, finsum_pointMeasureAt hn.1 x fun a ha => hm a (Or.inl ha),
      finsum_pointMeasureAt hn.1 y fun a ha => hm a (Or.inr ha)]
    push_cast
    linarith
  constructor
  · intro h
    have hs := Strips.isSimpleCurve_of_isCurve h
    obtain ⟨d, hχ, hd⟩ := key hs.toIsCurveData
    refine ⟨hs.toIsCurveData, h.nonempty_chords, ?_⟩
    rw [hχ, hd.2 ⟨h.embedded, fun c _ e he z hz ht _ => ((h.holomorphic e he).2.2 z ⟨hz, ht⟩).2⟩]
    simp
  · rintro ⟨hc, hne, hχ⟩
    have := hc.source.1
    have := hc.source.2
    obtain ⟨d, hχ', hd⟩ := key hc
    obtain ⟨hinj, himm⟩ := hd.1 (by
      have : (2 * d : ℚ) = 0 := by linarith
      exact_mod_cast (mul_eq_zero.1 this).resolve_left two_ne_zero)
    exact { hc with
      holomorphic := fun e he => ⟨(hc.holomorphic e he).1, (hc.holomorphic e he).2.1, fun z hz =>
        ⟨(hc.holomorphic e he).2.2 z hz, himm _ (hc.isStripMap.re_mem_Ioo fun hb =>
          (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
            (BorderedRiemannSurface.insideParam_mem_interior he hz) hb) e he z hz.1 hz.2 rfl⟩⟩
      embedded := hinj
      nonempty_chords := hne }

section Embedded

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ} {n : H.Surface → ℤ}

/-- The chords at one height lie in different pairs at either of their ends. -/
theorem IsEmbeddedCurve.injOn_matching_of_level {J : H.StructureFamily}
    (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {T : ℝ}
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} {g : Fin (4 * k) × Fin (4 * k) → X}
    (hg : BijOn g ↑ρ {q | q ∈ E ∧ v q = 1 + T * Complex.I})
    {f : Fin (4 * k) × Fin (4 * k) → Fin (2 * k)} {l : Filter ℝ} [l.NeBot]
    (hf : ∀ c ∈ ρ, ∀ M ∈ 𝓝 (g c), ∀ᶠ t : ℝ in l, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧
      v p = 1 + t * Complex.I ∧ u p ∈ range (H.arc (f c))) :
    InjOn f (ρ : Set (Fin (4 * k) × Fin (4 * k))) := by
  have := hc.source.2
  have : T2Space X := BorderedRiemannSurface.toT2Space
  intro c hcρ d hdρ e
  by_contra hne
  obtain ⟨A, B, hA, hB, hcA, hdB, hAB⟩ := t2_separation fun h => hne (hg.injOn hcρ hdρ h)
  obtain ⟨t, ⟨p, hpA, hp, hvp, hup⟩, q, hqB, hq, hvq, huq⟩ :=
    ((hf c hcρ A (hA.mem_nhds hcA)).and (hf d hdρ B (hB.mem_nhds hdB))).exists
  exact disjoint_left.1 hAB hpA
    ((hc.monotone t).2.2 (f c) ⟨hp, hvp, hup⟩ ⟨hq, hvq, e ▸ huq⟩ ▸ hqB)

/-- **The chords of a curve** are strongly boundary monotone. -/
theorem IsEmbeddedCurve.isStronglyBoundaryMonotone {J : H.StructureFamily} {V : Set H.Surface}
    (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    IsStronglyBoundaryMonotone Z (H.occupied x) ρs := by
  classical
  have := hc.source.1
  have := hc.source.2
  obtain ⟨τ, hτ, hstep, key⟩ := CurveOccupancy.exists_heights hc hV hJ
  refine ⟨CurveArcs.card_occupied x, fun ρ hρ c hcρ => ?_, fun L => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hρ
    obtain ⟨g, -, hch⟩ := hstep ⟨m, hm⟩
    exact (hch c hcρ).1
  obtain ⟨g, hg, hch⟩ := hstep L
  have hside := fun c (hcρ : c ∈ ρs[(L : ℕ)]) M (hM : M ∈ 𝓝 (g c)) =>
    CurveOccupancy.eventually_exists_near_sides hc hV hJ (hg.mapsTo hcρ).1 (hch c hcρ)
      (hg.mapsTo hcρ).2 hM
  have h₂ : ∀ c ∈ ρs[(L : ℕ)], ∀ M ∈ 𝓝 (g c), ∀ᶠ t : ℝ in 𝓝[>] τ L, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧
      v p = 1 + t * Complex.I ∧ u p ∈ range (H.arc (Z.matching c.2)) :=
    fun c h M hM => (hside c h M hM).1
  have h₁ : ∀ c ∈ ρs[(L : ℕ)], ∀ M ∈ 𝓝 (g c), ∀ᶠ t : ℝ in 𝓝[<] τ L, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧
      v p = 1 + t * Complex.I ∧ u p ∈ range (H.arc (Z.matching c.1)) :=
    fun c h M hM => (hside c h M hM).2
  obtain ⟨-, hd⟩ := CurveOccupancy.eventually_arcsAt_eq hc hg (f := fun c => Z.matching c.2)
    (l := 𝓝[>] τ L) (nhdsWithin_mono _ fun t (ht : τ L < t) => ne_of_gt ht) h₂
  obtain ⟨hb, -⟩ := CurveOccupancy.eventually_arcsAt_eq hc hg (f := fun c => Z.matching c.1)
    (l := 𝓝[<] τ L) (nhdsWithin_mono _ fun t (ht : t < τ L) => ne_of_lt ht) h₁
  have hbelow : ∀ᶠ t in 𝓝[<] τ L, ∀ l, l < L → τ l < t :=
    eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hl =>
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hτ hl))
  obtain ⟨a, ha, hal, haT⟩ := (hb.and (hbelow.and self_mem_nhdsWithin)).exists
  have hkey := key L L.2.le a (fun l hl => hal l hl) fun l hl =>
    lt_of_lt_of_le (haT : a < τ L) (hτ.monotone (show L ≤ l from hl))
  rw [ha] at hkey
  refine ⟨hc.injOn_matching_of_level hg h₁, hc.injOn_matching_of_level hg h₂, fun c h => ?_,
    fun c h hs => ?_⟩
  · rw [← Finset.mem_coe, ← hkey]
    exact .inr ⟨c, h, rfl⟩
  · rw [← Finset.mem_coe, ← hkey] at hs
    rcases hs with hA | ⟨c', hc', e⟩
    · exact (disjoint_left.1 hd hA ⟨c, h, rfl⟩).elim
    · exact ⟨c', hc', e⟩

end Embedded

/-- Two subsets of `Σ × [0, 1] × ℝ` have the same translates exactly when one is a translate of
the other. -/
theorem translates_eq_iff {C C' : Set (H.Surface × ℂ)} : H.translates C = H.translates C' ↔
    ∃ r : ℝ, C' = (fun w => (w.1, w.2 + r * Complex.I)) '' C := by
  have h0 : ∀ D : Set (H.Surface × ℂ), D ∈ H.translates D := fun D =>
    ⟨0, by simp⟩
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨r, hr⟩ : C' ∈ H.translates C := h ▸ h0 C'
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, rfl⟩
    have hadd : ∀ s t : ℝ, ∀ D : Set (H.Surface × ℂ),
        (fun w : H.Surface × ℂ => (w.1, w.2 + t * Complex.I)) ''
          ((fun w : H.Surface × ℂ => (w.1, w.2 + s * Complex.I)) '' D) =
        (fun w : H.Surface × ℂ => (w.1, w.2 + (s + t : ℝ) * Complex.I)) '' D := fun s t D => by
      rw [image_image]
      refine image_congr fun w _ => ?_
      push_cast
      ring_nf
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨s - r, (hadd _ _ _).trans (by rw [add_sub_cancel])⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨r + s, (hadd _ _ _).symm⟩

/-- The image of a class of maps: the translates of the image of one of them, off the punctures. -/
def MapClass.image : H.MapClass → Set (Set (H.Surface × ℂ)) :=
  Quot.lift (fun a => H.translates
    ((fun q => (a.2.1 q, a.2.2 q)) '' (a.1.minus ∪ a.1.plus ∪ a.1.east)ᶜ)) (by
    rintro a b ⟨Φ, t, ⟨hm, hp, he⟩, -, hu, hv⟩
    refine translates_eq_iff.2 ⟨t, ?_⟩
    rw [← hm, ← hp, ← he, ← image_union, ← image_union, ← image_compl_eq Φ.bijective, image_image,
      image_image]
    exact image_congr fun q hq => Prod.ext (hu q) (hv q fun e => hq (Or.inl e)))

variable {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}

/-- A point of the embedded moduli space is the class of an embedded curve. -/
theorem exists_isEmbeddedCurve {J : H.StructureFamily} {c : H.MapClass}
    (hc : c ∈ H.moduliSpace J x y n ρs) : ∃ (hJ : J ∈ H.admissibleStructures)
      (S : DecoratedSource k) (_ : ChartedSpace (EuclideanHalfSpace 2) S.Surface)
      (u : S.Surface → H.Surface) (v : S.Surface → ℂ), H.IsCurve ⟨J, hJ⟩ S u v ∧ H.IsDomain u n ∧
        H.IsEmbeddedCurve J x y ρs S.minus S.plus S.east u v ∧ c = Quot.mk _ ⟨S, u, v⟩ := by
  obtain ⟨hJ, hρ, S, P, hP, hχ, hsurj, _, u, v, h, hx, hy, hn, hPv, rfl⟩ := hc
  refine ⟨hJ, S, _, u, v, h, hn, (isEmbeddedCurve_iff hJ hn).2
    ⟨h.isCurveData hx hy hρ hsurj hP hPv, fun ρ hρ => ?_, hχ⟩, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hρ
  obtain ⟨q, hq⟩ := hsurj ⟨i, hi⟩
  exact ⟨_, (hP ⟨i, hi⟩).mapsTo hq⟩

/-- **Classes of embedded curves are known from their images.** -/
theorem MapClass.eq_of_image_eq {J J' : H.StructureFamily} {x' y' : H.Generator}
    {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n' : H.Surface → ℤ} {c c' : H.MapClass}
    (hc : c ∈ H.moduliSpace J x y n ρs) (hc' : c' ∈ H.moduliSpace J' x' y' n' ρs')
    (h : c.image = c'.image) : c = c' := by
  obtain ⟨_, S, _, u, v, hcurve, -, he, rfl⟩ := exists_isEmbeddedCurve hc
  obtain ⟨_, S', _, u', v', hcurve', -, he', rfl⟩ := exists_isEmbeddedCurve hc'
  obtain ⟨r, hr⟩ := translates_eq_iff.1 h
  have := he.source.2
  obtain ⟨Φ, hm, hp, hE, hu, hv, hch⟩ := Strips.exists_homeomorph_chords (he.translate r) he'
    (by rw [hr, image_image])
  refine Quot.sound ⟨Φ, r, ⟨hm, hp, hE⟩, fun q q' hq => ?_, hu, hv⟩
  have h1 := hcurve'.hasChord q'
  rw [← hq] at h1
  exact (Strips.isSimpleCurve_of_isCurve he).eq_of_hasChord (hch _ _ h1) (hcurve.hasChord q)

/-- An embedded curve whose source carries its chords is a curve. -/
theorem IsEmbeddedCurve.isCurve
    (h : H.IsEmbeddedCurve J.1 x y ρs S.minus S.plus S.east u v)
    (hc : ∀ q : S.east, H.HasChord u q (S.chord q)) : H.IsCurve J S u v := by
  obtain ⟨V, hV, hJ⟩ := J.2
  have := h.source.2
  exact {
    source := ⟨h.source.2, h.punctures.2.1⟩
    holomorphic := ⟨fun q hq => ⟨CurveRegularity.contMDiffAt_surfaceProjection hJ h hq,
      CurveRegularity.contMDiffAt_stripProjection h fun e => hq (Or.inl e)⟩,
      fun e he z hz ht => ⟨(h.holomorphic e he).2.1.differentiableAt
        ((BorderedRiemannSurface.isOpen_insideTarget e).mem_nhds ⟨hz, ht⟩),
        ((h.holomorphic e he).2.2 z ⟨hz, ht⟩).1⟩⟩
    strip := h.strip
    boundary := h.boundary
    continuous := ⟨h.continuous.1, fun q hq => h.continuous.2.continuousAt
      (((h.punctures.1.subset subset_union_left).isClosed.isOpen_compl.mem_nhds fun e =>
        disjoint_left.1 h.punctures.2.2.2 e hq))⟩
    eq_puncture_iff := h.eq_puncture_iff
    branchedCover := h.isWeakCurve.branchedCover
    tendsto := h.tendsto
    hasChord := hc
    avoids := h.avoids
    monotone := fun s => ⟨(h.monotone s).1, (h.monotone s).2.1⟩ }

/-- An embedded curve is a point of the embedded moduli space. -/
theorem IsEmbeddedCurve.exists_mem {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
    (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hJ : J ∈ H.admissibleStructures)
    (hn : H.IsDomain u n) : ∃ c ∈ H.moduliSpace J x y n ρs,
      c.image = H.translates ((fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ) := by
  obtain ⟨V, hV, hJV⟩ := id hJ
  have := h.source.1
  have := h.source.2
  obtain ⟨t, lab, ht, hlab, hch⟩ := h.chords
  let S : DecoratedSource k :=
    { Surface := X
      minus := Pm
      plus := Pp
      east := E
      chord := fun q => (lab q).2
      surface_spec := ⟨h.source.1, inferInstance, h.source.2, h.punctures.2.1⟩
      label_spec := ⟨h.punctures.1, h.punctures.2.2⟩
      chord_lt := fun q => (hch q).2.1 }
  have hvE : ∀ q : E, (v q).im = t (lab q).1 := fun q => by simp [(hch q).1]
  refine ⟨Quot.mk _ ⟨S, u, v⟩, ⟨hJ, h.isStronglyBoundaryMonotone hV fun s hs a ha w =>
    (hJV.2 s hs).2 a ha w, S, fun q => (lab q).1, fun i => ⟨?_, ?_, ?_⟩,
    ((isEmbeddedCurve_iff hJ hn).1 h).2.2, fun i => ?_, ‹_›, u, v,
    IsEmbeddedCurve.isCurve (J := ⟨J, hJ⟩) (S := S) h fun q => (hch q).2,
    ⟨h.asymptotic.1.2 ▸ mapsTo_image u Pm, h.asymptotic.1.1, h.asymptotic.1.2.symm.subset⟩,
    ⟨h.asymptotic.2.2 ▸ mapsTo_image u Pp, h.asymptotic.2.1, h.asymptotic.2.2.symm.subset⟩,
    hn, fun q r => ?_, rfl⟩, rfl⟩
  · rintro q rfl
    exact hlab.mapsTo (mem_univ q)
  · rintro q rfl r hr e
    exact hlab.injOn (mem_univ q) (mem_univ r) (Prod.ext hr.symm e)
  · intro c hc
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show (i, c) ∈ _ from hc)
    exact ⟨q, congrArg Prod.fst hq, congrArg Prod.snd hq⟩
  · obtain ⟨c, hc⟩ := h.nonempty_chords _ (List.getElem_mem i.2)
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show (i, c) ∈ _ from hc)
    exact ⟨q, congrArg Prod.fst hq⟩
  · rw [hvE, hvE, ht.lt_iff_lt]

/-- **The embedded moduli space by images.**  Taking images is a bijection from the embedded moduli
space to the images of embedded curves up to translation. -/
theorem bijOn_image {J : H.StructureFamily} (hJ : J ∈ H.admissibleStructures) (x y : H.Generator)
    (n : H.Surface → ℤ) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    BijOn MapClass.image (H.moduliSpace J x y n ρs) (H.imageModuliSpace J x y n ρs) := by
  refine ⟨fun c hc => ?_, fun c hc c' hc' => MapClass.eq_of_image_eq hc hc', ?_⟩
  · obtain ⟨_, S, _, u, v, -, hn, h, rfl⟩ := exists_isEmbeddedCurve hc
    exact ⟨_, ⟨S.Surface, _, _, _, _, _, u, v, h, hn, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨X, _, _, Pm, Pp, E, u, v, h, hn, rfl⟩, rfl⟩
    exact h.exists_mem hJ hn

/-- **The count of curves by images.** -/
theorem curveCount_eq_imageCount {J : H.StructureFamily} (hJ : J ∈ H.admissibleStructures)
    (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H.curveCount J x y ρs = H.imageCount J x y ρs := by
  refine congrArg Nat.cast (BijOn.ncard_eq (f := MapClass.image) ⟨?_, ?_, ?_⟩)
  · rintro c ⟨n, hn, hc⟩
    exact ⟨n, hn, (bijOn_image hJ x y n ρs).mapsTo hc⟩
  · rintro c ⟨n, -, hc⟩ c' ⟨n', -, hc'⟩
    exact MapClass.eq_of_image_eq hc hc'
  · rintro c ⟨n, hn, hc⟩
    obtain ⟨c', hc', rfl⟩ := (bijOn_image hJ x y n ρs).surjOn hc
    exact ⟨c', ⟨n, hn, hc'⟩, rfl⟩

/-- Without an admissible almost complex structure no curves are counted. -/
theorem curveCount_of_notMem {J : H.StructureFamily} (hJ : J ∉ H.admissibleStructures)
    (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H.curveCount J x y ρs = 0 := by
  rw [curveCount, show {c | ∃ n, H.embeddedIndex x y n ρs = 1 ∧ c ∈ H.moduliSpace J x y n ρs} = ∅
    from eq_empty_of_forall_notMem fun c ⟨_, _, h, _⟩ => hJ h, ncard_empty, Nat.cast_zero]

/-- If curves are counted, then the structure is admissible and there are images of curves. -/
theorem imageCount_ne_zero_of_curveCount_ne_zero {J : H.StructureFamily}
    (h : H.curveCount J x y ρs ≠ 0) : J ∈ H.admissibleStructures ∧ H.imageCount J x y ρs ≠ 0 := by
  by_cases hJ : J ∈ H.admissibleStructures
  · exact ⟨hJ, curveCount_eq_imageCount hJ x y ρs ▸ h⟩
  · exact absurd (curveCount_of_notMem hJ x y ρs) h

end BorderedFloer.AnalyticBorderedDiagram
