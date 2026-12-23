/-
Tests for the second Kirby move.
-/
import Canon.Kirby.HandleSlide
import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Kirby.HopfTriple
import Canon.Lemmas.Kirby.SlideLinking

/-!
# Tests for `Kirby.IsHandleSlide`

* Examples: a handle slide exists along every band from a component to the push-off of another
  component (`Kirby.isHandleSlideAt_slideLink`); in the complex Hopf link of the 3-sphere with
  framings `k` and `a`, sliding the second circle over the first one gives the framing `a + k + 2`
  (`Kirby.isHandleSlideAt_hopfSlide`); the same slide beside a third circle, which is kept in its
  place (`Kirby.isHandleSlideAt_tripleSlide`).  The last section states these examples in
  coordinates, the circles being given by their formulas (`Kirby.exists_isHandleSlideAt_hopf`,
  `Kirby.exists_isHandleSlideAt_hopf_reversed`, `Kirby.exists_isHandleSlide_hopf_swap`,
  `Kirby.framing_of_isHandleSlide_hopf`, `Kirby.exists_isHandleSlideAt_hopf_triple`), with
  the value `0 + (-1) - 2 · (-1) = 1` of Gompf, Scharlemann and Thompson (p. 20)
  (`Kirby.exists_isHandleSlideAt_hopf_reversed_zero_neg_one`).
* Non-examples: a framed knot admits no handle slide; a framed link is never a handle slide of
  itself; the Hopf slide with a wrong framing of the new component, with a changed framing of
  the component that is kept, or with the component that is kept replaced by another circle.
  The sign of the framing formula is not free: the Hopf slide over a circle with framing `k ≠ 0`
  is a handle slide only with the framing `a + k + 2` of the new component, not with `a + k - 2`
  (`Kirby.isHandleSlide_hopfSlide_iff`, `Kirby.not_isHandleSlide_hopfSlide_zero`).  The push-off
  is the one along the framing: the band sum with a push-off that winds once around a circle with
  framing `0` is not a handle slide (`Kirby.not_isHandleSlide_hopfSlide_one_of_zero`).  Both signs
  occur for one framed link: the Hopf link with framings `0`, `a` has a slide to the framing
  `a + 2` and, along the mirror image of the band, a slide to the framing `a - 2`
  (`Kirby.isHandleSlideAt_hopfSlideMirror`, `Kirby.isHandleSlide_complexHopf_add_two_sub_two`).
* Properties: a handle slide keeps the number of components, needs two of them, keeps all
  components but one together with their framings, produces a component that is not a component
  of the old link but shares a point with the component that slides, does not pass between the
  other component and its push-off, and gives it the framing `n_i + n_j ± 2 lk(L_i, L_j)`; it
  does not depend on the orientations of the components (`Kirby.IsHandleSlideAt.reorient`) nor
  on the labelling of the new link (`Kirby.IsHandleSlide.reindex`), and both signs occur
  (`Kirby.isHandleSlideAt_hopfSlide_reorient`).
* The linking matrix: the new component has the linking numbers `± lk(L_i, L_k) ± lk(L_j, L_k)`
  with the other components and `± lk(L_i, L_j) ± n_j` with `L_j`, with the signs of the framing
  formula (`Kirby.IsHandleSlideAt.exists_sign`); so the linking matrix changes by a congruence,
  and a handle slide keeps its determinant (`Kirby.IsHandleSlide.det_linkingMatrix_eq`) and the
  values `yᵀ A y` modulo `1` of its linking form (`Kirby.IsHandleSlide.linkingFormValues_eq`).
* Surgery: the Hopf link with framings `0`, `a` and the two framed links obtained from it by
  sliding the second circle over the first one all have the 3-sphere as a result of surgery
  (`Kirby.isSurgery_sphere_of_isHandleSlide_complexHopf`).
* The helper `Kirby.Codirected`: a knot runs in its own direction and not in the direction of
  its reverse; reversing both knots keeps the relation.
-/

namespace Kirby

open scoped Manifold ContDiff
open Metric Real

variable {m n : ℕ}

/-! ### The direction of a knot -/

/-- Every knot runs in its own direction. -/
theorem codirected_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (K : Knot.Link I M 1) : Codirected K K := by
  intro s t hst
  obtain ⟨k, hk⟩ := (K.injective hst).2
  refine ⟨1, one_pos, ?_⟩
  have hd : ∀ u, MDifferentiableAt 𝓘(ℝ, ℝ) I (K 0) u := fun u =>
    (K.contMDiff 0).mdifferentiableAt (by simp)
  have h := mfderiv_periodic (K.periodic 0) hd k t
  have e : t + (k : ℝ) * (2 * π) = s := by linarith
  rw [e] at h
  rw [h, one_smul]

/-- The velocity of the reverse of a knot is the opposite of the velocity of the knot. -/
theorem mfderiv_reverse_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (K : Knot.Link I M 1) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (K.reverse 0) s (1 : ℝ) =
      (-1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) I (K 0) (-s) (1 : ℝ) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (K 0) (-s) :=
    (K.contMDiff 0).mdifferentiableAt (by simp)
  exact mfderiv_comp_reparam_apply (I := I) (f := K 0) hd (hasDerivAt_neg' s)

/-- If a knot runs in the direction of another one, the reverse of the first runs in the
direction of the reverse of the second. -/
theorem Codirected.reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {K K' : Knot.Link I M 1} (h : Codirected K K') :
    Codirected K.reverse K'.reverse := by
  intro s t hst
  obtain ⟨c, hc, he⟩ := h (-s) (-t) hst
  refine ⟨c, hc, ?_⟩
  rw [mfderiv_reverse_apply, mfderiv_reverse_apply, he]
  exact smul_comm (-1 : ℝ) c (mfderiv 𝓘(ℝ, ℝ) I (K' 0) (-t) (1 : ℝ))

/-- No knot runs in the direction of its reverse. -/
theorem not_codirected_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (K : Knot.Link I M 1) : ¬ Codirected K K.reverse := by
  intro h
  have h0 : K 0 0 = K.reverse 0 0 := by
    change K 0 0 = K 0 (-0)
    rw [neg_zero]
  obtain ⟨c, hc, he⟩ := h 0 0 h0
  rw [mfderiv_reverse_apply, neg_zero] at he
  refine K.mfderiv_ne_zero 0 0 (ContinuousLinearMap.ext_ring ?_)
  have he' : (mfderiv 𝓘(ℝ, ℝ) I (K 0) 0 (1 : ℝ) : E) =
      c • ((-1 : ℝ) • (mfderiv 𝓘(ℝ, ℝ) I (K 0) 0 (1 : ℝ) : E)) := he
  have h1 : (1 + c) • (mfderiv 𝓘(ℝ, ℝ) I (K 0) 0 (1 : ℝ) : E) = 0 := by
    rw [add_smul, one_smul]
    nth_rewrite 1 [he']
    rw [smul_smul, mul_neg_one, neg_smul, neg_add_cancel]
  exact (smul_eq_zero.1 h1).resolve_left (by linarith)

/-! ### Examples -/

/-- A handle slide exists along every band.  Let `L` be a framed link in the 3-sphere, `ε` a
choice of orientations, `T` a tube of the reoriented link whose parallel of the component `j` has
linking number `L.framing j` with that component, and `b` the chart of a band from the component
`i ≠ j` to that parallel which misses the other components and the open solid torus around the
component `j`, its side `x = 0` running along the component `i` and its side `x = 1` running
backwards along the parallel.  Then replacing the
component `i` by the band sum `Kirby.slideLink`, with the framing
`n_i + n_j + 2 lk(L_i, L_j)`, is a handle slide of the component `i` over the component `j`. -/
theorem isHandleSlideAt_slideLink
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (ε : Fin n → Bool) (T : Knot.Tube (L.toLink.reorient ε)) {i j : Fin n} (hij : i ≠ j)
    (hT : (T.corePair j).sphereLinkingNumber 0 1 = L.framing j)
    (b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c : ℝ)
    (hb : IsBand b ((L.toLink.reorient ε).component i) (T.parallel j))
    (h₀ : ∀ y, b (0, y) = (L.toLink.reorient ε) i (π * y))
    (h₁ : ∀ y, b (1, y) = T j (c - π * y, 1))
    (hmiss : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i → b p ∉ Set.range (L.toLink k))
    (htube : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b p ∉ T j '' (Set.univ ×ˢ ball (0 : ℂ) 1)) :
    IsHandleSlideAt (Equiv.refl (Fin n)) i j L
      ⟨slideLink L.toLink ε T i j b c hb h₀ h₁ hmiss,
        Function.update L.framing i
          (L.framing i + L.framing j + 2 * (L.toLink.reorient ε).sphereLinkingNumber i j)⟩ := by
  refine ⟨hij, fun k hk => ⟨?_, ?_⟩, ε, T, b, hT, hmiss, htube, ?_, ?_, ?_, ?_⟩
  · exact slideLink_of_ne L.toLink ε T i j b c hb h₀ h₁ hmiss hk
  · exact Function.update_of_ne hk _ _
  · exact isBandSum_slideLink L.toLink ε T i j b c hb h₀ h₁ hmiss
  · exact slideLink_codirected_left L.toLink ε T i j b c hb h₀ h₁ hmiss
  · exact slideLink_codirected_right L.toLink ε T i j b c hb h₀ h₁ hmiss
  · exact Function.update_self _ _ _

/-- The Hopf slide.  In the complex Hopf link of the 3-sphere, with the framing `k` on the circle
`t ↦ (e^{it}, 0)` and the framing `a` on the circle `t ↦ (0, e^{it})`, sliding the second circle
over the first one along the band `Kirby.hopfBand k` gives the link `Kirby.hopfSlide k` with the
framing `a + k + 2` on the new component: the two circles have linking number `1`. -/
theorem isHandleSlideAt_hopfSlide (a k : ℤ) :
    IsHandleSlideAt (Equiv.refl (Fin 2)) 1 0 ⟨complexHopf, ![k, a]⟩
      ⟨hopfSlide k, ![k, a + k + 2]⟩ := by
  refine ⟨by decide, ?_, fun _ => false, hopfTube' k, hopfBand k,
    sphereLinkingNumber_corePair_hopfTube' k,
    fun p _ l hl => hopfBand_notMem_range_of_ne k p l hl,
    fun p hp => hopfBand_notMem_openTube k hp, isBandSum_hopfSlide k,
    hopfSlide_codirected_left k, hopfSlide_codirected_right k, ?_⟩
  · intro l hl
    have h0 : l = 0 := by omega
    subst h0
    exact ⟨hopfSlide_zero k, rfl⟩
  · have h := sphereLinkingNumber_reorient_false_complexHopf
    simp only [Equiv.refl_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    rw [h]
    ring

/-- The Hopf slide is a handle slide. -/
theorem isHandleSlide_hopfSlide (a k : ℤ) :
    IsHandleSlide (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide k, ![k, a + k + 2]⟩ :=
  ⟨Equiv.refl (Fin 2), 1, 0, isHandleSlideAt_hopfSlide a k⟩

/-- Sliding one circle of the Hopf link with framings `1`, `1` over the other gives the framings
`1`, `4`. -/
theorem isHandleSlide_hopfSlide_one :
    IsHandleSlide (⟨complexHopf, ![1, 1]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide 1, ![1, 4]⟩ := by
  have h := isHandleSlide_hopfSlide 1 1
  norm_num at h
  exact h

/-- The Hopf slide beside a third circle.  In the complex Hopf link with a third circle, with
the framings `k`, `a`, `c`, sliding the second circle over the first one gives the link
`Kirby.tripleSlide k` with the framings `k`, `a + k + 2`, `c`: the first and the third circle are
kept in their places, with their framings. -/
theorem isHandleSlideAt_tripleSlide (a c k : ℤ) :
    IsHandleSlideAt (Equiv.refl (Fin 3)) 1 0 ⟨tripleHopf, ![k, a, c]⟩
      ⟨tripleSlide k, ![k, a + k + 2, c]⟩ := by
  refine ⟨by decide, ?_, fun _ => false, tripleTube' k, hopfBand k,
    sphereLinkingNumber_corePair_tripleTube' k,
    fun p hp l hl => hopfBand_notMem_range_tripleHopf k hp l hl,
    fun p hp => hopfBand_notMem_openTube_triple k hp, isBandSum_tripleSlide k,
    tripleSlide_codirected_left k, tripleSlide_codirected_right k, ?_⟩
  · intro l hl
    refine ⟨tripleSlide_of_ne k hl, ?_⟩
    revert hl
    refine forall_fin_three (P := fun l => l ≠ 1 →
      (![k, a + k + 2, c] : Fin 3 → ℤ) (Equiv.refl (Fin 3) l) = (![k, a, c] : Fin 3 → ℤ) l)
      ?_ ?_ ?_ l
    · intro _
      rfl
    · intro h
      exact absurd rfl h
    · intro _
      rfl
  · have h := sphereLinkingNumber_reorient_false_tripleHopf
    simp only [Equiv.refl_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h]
    ring

/-! ### Properties -/

section Properties

variable {e : Fin m ≃ Fin n} {i j : Fin m}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A handle slide of the component `i` over the component `j` is a handle slide. -/
theorem IsHandleSlideAt.isHandleSlide (h : IsHandleSlideAt e i j L L') : IsHandleSlide L L' :=
  ⟨e, i, j, h⟩

/-- A component does not slide over itself. -/
theorem IsHandleSlideAt.ne (h : IsHandleSlideAt e i j L L') : i ≠ j := h.1

/-- A handle slide keeps the number of components. -/
theorem IsHandleSlide.card_eq (h : IsHandleSlide L L') : m = n := by
  obtain ⟨e, -⟩ := h
  exact Fin.equiv_iff_eq.1 ⟨e⟩

/-- A handle slide needs two components. -/
theorem IsHandleSlide.two_le (h : IsHandleSlide L L') : 2 ≤ m := by
  obtain ⟨e, i, j, hij, -⟩ := h
  have h1 : (i : ℕ) ≠ (j : ℕ) := fun h0 => hij (Fin.ext h0)
  omega

/-- A framed knot admits no handle slide. -/
theorem not_isHandleSlide_of_one
    (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsHandleSlide K L' := fun h => by
  have h2 := h.two_le
  omega

/-- The component over which the slide goes is kept, with its framing. -/
theorem IsHandleSlideAt.apply_eq (h : IsHandleSlideAt e i j L L') :
    L'.toLink (e j) = L.toLink j ∧ L'.framing (e j) = L.framing j :=
  h.2.1 j (Ne.symm h.1)

/-- The new component has the framing `n_i + n_j + 2 lk(L_i, L_j)` or
`n_i + n_j - 2 lk(L_i, L_j)`, the linking number being that of the two components with the
orientations they have in `L`. -/
theorem IsHandleSlideAt.framing_eq_add_or_sub (h : IsHandleSlideAt e i j L L') :
    L'.framing (e i) = L.framing i + L.framing j + 2 * L.toLink.sphereLinkingNumber i j ∨
      L'.framing (e i) = L.framing i + L.framing j - 2 * L.toLink.sphereLinkingNumber i j := by
  obtain ⟨-, -, ε, T, b, -, -, -, -, -, -, hf⟩ := h
  rw [hf, Knot.Link.sphereLinkingNumber_reorient]
  cases ε i <;> cases ε j
  · left
    simp
  · right
    simp
    ring
  · right
    simp
    ring
  · left
    simp

/-- The framing of the new component has the parity of `n_i + n_j`. -/
theorem IsHandleSlideAt.even_framing_sub (h : IsHandleSlideAt e i j L L') :
    Even (L'.framing (e i) - L.framing i - L.framing j) := by
  obtain ⟨-, -, ε, T, b, -, -, -, -, -, -, hf⟩ := h
  refine ⟨(L.toLink.reorient ε).sphereLinkingNumber i j, ?_⟩
  rw [hf]
  ring

/-- The new component passes through a point of the component that slides. -/
theorem IsHandleSlideAt.exists_apply_eq (h : IsHandleSlideAt e i j L L') :
    ∃ s t, L'.toLink (e i) s = L.toLink i t := by
  obtain ⟨-, -, ε, T, b, -, -, -, hsum, -, -, -⟩ := h
  have h1 := hsum.corner_left_mem
  have h2 := hsum.1.corner_left_mem
  rw [carrier_knot] at h1 h2
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  exact ⟨s, Knot.Link.flip (ε i) t, hs.trans ht.symm⟩

/-- The new component is not a component of the old link: it contains a point of the push-off of
the component `j`, which lies off the link. -/
theorem IsHandleSlideAt.range_ne (h : IsHandleSlideAt e i j L L') (k : Fin m) :
    Set.range (L'.toLink (e i)) ≠ Set.range (L.toLink k) := by
  obtain ⟨-, -, ε, T, b, -, -, -, hsum, -, -, -⟩ := h
  intro heq
  have h1 := hsum.corner_right_mem
  have h2 := hsum.1.corner_right_mem
  rw [carrier_knot] at h1 h2
  obtain ⟨s, hs⟩ := h2
  have h3 : b (1, 0) ∈ Set.range (L.toLink k) := by
    rw [← heq]
    exact h1
  obtain ⟨t, ht⟩ := h3
  have h4 : (L.toLink.reorient ε) k (Knot.Link.flip (ε k) t) = L.toLink k t :=
    congrArg (L.toLink k) (Knot.Link.flip_flip (ε k) t)
  exact T.parallel_ne j k s (Knot.Link.flip (ε k) t) (hs.trans (ht.symm.trans h4.symm))

/-- The new component does not pass between the component `j` and the push-off that it is
summed with: it is a band sum of the component `i` with a push-off of the component `j` along its
framing, the push-off running on the boundary of a solid torus around the component `j`, and it
stays out of this open solid torus. -/
theorem IsHandleSlideAt.exists_tube_forall_notMem (h : IsHandleSlideAt e i j L L') :
    ∃ (ε : Fin m → Bool) (T : Knot.Tube (L.toLink.reorient ε))
      (b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (T.corePair j).sphereLinkingNumber 0 1 = L.framing j ∧
        IsBandSum b ((L.toLink.reorient ε).component i) (T.parallel j)
          (L'.toLink.component (e i)) ∧
        ∀ t, L'.toLink (e i) t ∉ T j '' (Set.univ ×ˢ ball (0 : ℂ) 1) := by
  obtain ⟨hij, -, ε, T, b, hT, -, htube, hsum, -, -, -⟩ := h
  refine ⟨ε, T, b, hT, hsum, fun t => ?_⟩
  rintro ⟨⟨s, w⟩, ⟨-, hw⟩, hx⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hmem := hsum.2.2.1 (knot_mem_carrier (L'.toLink.component (e i)) t)
  rw [carrier_knot, carrier_knot] at hmem
  rcases hmem with (⟨u, hu⟩ | ⟨p, hp, hpe⟩) | ⟨u, hu⟩
  · have h1 : T j (s, w) = T i (u, 0) := hx.trans (hu.symm.trans (T.core i u).symm)
    exact hij (T.injective h1).1.symm
  · exact htube p hp ⟨(s, w), ⟨Set.mem_univ _, hw⟩, hx.trans hpe.symm⟩
  · have h1 : T j (s, w) = T j (u, 1) := hx.trans hu.symm
    have h2 : w = 1 := (T.injective h1).2.1
    rw [h2, norm_one] at hw1
    exact lt_irrefl _ hw1

/-- A handle slide does not depend on the orientations of the components.  If `L'` arises from
`L` by sliding the component `i` over the component `j`, then for every choice `δ` of components
to be reversed the same holds for `L` and `L'` with these components reversed, each component of
`L'` being reversed if the component of `L` matched with it is; the framings do not change. -/
theorem IsHandleSlideAt.reorient (h : IsHandleSlideAt e i j L L') (δ : Fin m → Bool) :
    IsHandleSlideAt e i j ⟨L.toLink.reorient δ, L.framing⟩
      ⟨L'.toLink.reorient (δ ∘ e.symm), L'.framing⟩ := by
  obtain ⟨hij, hkeep, ε, T, b, hT, hmiss, htube, hsum, hleft, hright, hf⟩ := h
  have hkeep' : ∀ k, k ≠ i →
      (L'.toLink.reorient (δ ∘ e.symm)) (e k) = (L.toLink.reorient δ) k ∧
        L'.framing (e k) = L.framing k := by
    intro k hk
    refine ⟨funext fun t => ?_, (hkeep k hk).2⟩
    change L'.toLink (e k) (Knot.Link.flip (δ (e.symm (e k))) t) =
      L.toLink k (Knot.Link.flip (δ k) t)
    rw [Equiv.symm_apply_apply, (hkeep k hk).1]
  have hmiss' : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i →
      b p ∉ Set.range ((L.toLink.reorient δ) k) := by
    rintro p hp k hk ⟨t, ht⟩
    exact hmiss p hp k hk ⟨Knot.Link.flip (δ k) t, ht⟩
  have hnew : (δ ∘ e.symm) (e i) = δ i := congrArg δ (e.symm_apply_apply i)
  -- the data of the slide may be given with any link equal to the reoriented link
  have key : ∀ (ε' : Fin m → Bool)
      (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (_ : (L.toLink.reorient δ).reorient ε' = K) (T' : Knot.Tube K),
      (T'.corePair j).sphereLinkingNumber 0 1 = L.framing j →
      (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b p ∉ T' j '' (Set.univ ×ˢ ball (0 : ℂ) 1)) →
      IsBandSum b (K.component i) (T'.parallel j)
        ((L'.toLink.reorient (δ ∘ e.symm)).component (e i)) →
      Codirected ((L'.toLink.reorient (δ ∘ e.symm)).component (e i)) (K.component i) →
      Codirected ((L'.toLink.reorient (δ ∘ e.symm)).component (e i)) (T'.parallel j) →
      L'.framing (e i) = L.framing i + L.framing j + 2 * K.sphereLinkingNumber i j →
      IsHandleSlideAt e i j ⟨L.toLink.reorient δ, L.framing⟩
        ⟨L'.toLink.reorient (δ ∘ e.symm), L'.framing⟩ := by
    rintro ε' K rfl T' hT' htube' hsum' hleft' hright' hf'
    exact ⟨hij, hkeep', ε', T', b, hT', hmiss', htube', hsum', hleft', hright', hf'⟩
  cases hδ : δ i
  · have hK' : (L'.toLink.reorient (δ ∘ e.symm)).component (e i) = L'.toLink.component (e i) :=
      Knot.Link.component_reorient_of_eq_false _ (hnew.trans hδ)
    refine key (fun k => xor (δ k) (ε k)) (L.toLink.reorient ε)
      (Knot.Link.reorient_reorient_xor L.toLink δ ε) T hT htube ?_ ?_ ?_ hf
    · rw [hK']
      exact hsum
    · rw [hK']
      exact hleft
    · rw [hK']
      exact hright
  · have hK' : (L'.toLink.reorient (δ ∘ e.symm)).component (e i) =
        (L'.toLink.component (e i)).reverse :=
      Knot.Link.component_reorient_of_eq_true _ (hnew.trans hδ)
    refine key (fun k => !xor (δ k) (ε k)) (L.toLink.reorient ε).reverse
      (Knot.Link.reorient_reorient_not_xor L.toLink δ ε) T.rev ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Knot.Tube.corePair_rev, Knot.Link.sphereLinkingNumber_reverse]
      exact hT
    · intro p hp
      rw [Knot.Tube.rev_image_ball]
      exact htube p hp
    · refine hsum.of_carrier_eq ?_ ?_ ?_
      · rw [Knot.Link.component_reverse, Knot.Link.carrier_reverse]
      · rw [Knot.Tube.parallel_rev, Knot.Link.carrier_reverse]
      · rw [hK', Knot.Link.carrier_reverse]
    · rw [hK', Knot.Link.component_reverse]
      exact hleft.reverse
    · rw [hK', Knot.Tube.parallel_rev]
      exact hright.reverse
    · rw [Knot.Link.sphereLinkingNumber_reverse]
      exact hf

/-- Handle slides do not depend on the orientations of the components: if `L'` arises from `L`
by a handle slide, then after reversing any components of `L` it still does, with the matching
components of `L'` reversed and all framings kept. -/
theorem IsHandleSlide.reorient (h : IsHandleSlide L L') (δ : Fin m → Bool) :
    ∃ δ' : Fin n → Bool, IsHandleSlide (⟨L.toLink.reorient δ, L.framing⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      ⟨L'.toLink.reorient δ', L'.framing⟩ := by
  obtain ⟨e, i, j, h⟩ := h
  exact ⟨δ ∘ e.symm, e, i, j, h.reorient δ⟩

/-- The new link may carry any labelling of its components.  If `L'` arises from `L` by sliding
the component `i` over the component `j`, the components being matched by `e`, then the same
holds for `L'` with its components and their framings relabelled by a permutation `σ`, the
matching being changed accordingly. -/
theorem IsHandleSlideAt.reindex (h : IsHandleSlideAt e i j L L') (σ : Equiv.Perm (Fin n)) :
    IsHandleSlideAt (e.trans σ.symm) i j L ⟨L'.toLink.reindex σ, L'.framing ∘ σ⟩ := by
  obtain ⟨hij, hkeep, ε, T, b, hT, hmiss, htube, hsum, hleft, hright, hf⟩ := h
  have hcomp : (L'.toLink.reindex σ).component ((e.trans σ.symm) i) =
      L'.toLink.component (e i) := by
    ext l t
    simp
  refine ⟨hij, fun k hk => ⟨?_, ?_⟩, ε, T, b, hT, hmiss, htube, ?_, ?_, ?_, ?_⟩
  · rw [← (hkeep k hk).1]
    funext t
    simp
  · rw [← (hkeep k hk).2]
    simp
  · rw [hcomp]
    exact hsum
  · rw [hcomp]
    exact hleft
  · rw [hcomp]
    exact hright
  · rw [← hf]
    simp

/-- Handle slides do not depend on the labelling of the new link: if `L'` arises from `L` by a
handle slide, then so does `L'` with its components and their framings relabelled by any
permutation. -/
theorem IsHandleSlide.reindex (h : IsHandleSlide L L') (σ : Equiv.Perm (Fin n)) :
    IsHandleSlide L (⟨L'.toLink.reindex σ, L'.framing ∘ σ⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) := by
  obtain ⟨e, i, j, h⟩ := h
  exact ⟨e.trans σ.symm, i, j, h.reindex σ⟩

/-- A framed link is never obtained from itself by a handle slide. -/
theorem not_isHandleSlide_self
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ¬ IsHandleSlide L L := by
  rintro ⟨e, i, j, h⟩
  exact h.range_ne (e i) rfl

/-- The linking numbers of the new component.  If `L'` arises from `L` by sliding the component
`i` over the component `j`, then there are signs `s` and `t`, the orientations in which the band
sum runs along `L_i` and along the push-off of `L_j`, such that the new component has framing
`n_i + n_j + 2 s t lk(L_i, L_j)`, linking number `s lk(L_i, L_j) + t n_j` with `L_j`, and linking
number `s lk(L_i, L_k) + t lk(L_j, L_k)` with every other component `L_k`.  In the linking matrix
the row and the column of `L_i` become `s` times themselves plus `t` times those of `L_j`. -/
theorem IsHandleSlideAt.exists_sign (h : IsHandleSlideAt e i j L L') :
    ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      L'.framing (e i) =
        L.framing i + L.framing j + 2 * (s * t * L.toLink.sphereLinkingNumber i j) ∧
      L'.toLink.sphereLinkingNumber (e i) (e j) =
        s * L.toLink.sphereLinkingNumber i j + t * L.framing j ∧
      ∀ k, k ≠ i → k ≠ j → L'.toLink.sphereLinkingNumber (e i) (e k) =
        s * L.toLink.sphereLinkingNumber i k + t * L.toLink.sphereLinkingNumber j k := by
  obtain ⟨hij, hkeep, ε, T, b, hfr, hbk, -, ⟨⟨hb, hbi, -, hb₁, hb₂⟩, -, hsub, h₁, h₂, -⟩, hc₁, hc₂,
    hfr'⟩ := h
  exact exists_sign_slide e hij hkeep ε T hfr hbk hb hbi hb₁ hb₂ hsub h₁ h₂ hc₁ hc₂ hfr'

/-- Sliding the component `i` over the component `j` does not change the determinant of the
linking matrix, the matrix of the framings and the linking numbers. -/
theorem IsHandleSlideAt.det_linkingMatrix_eq (h : IsHandleSlideAt e i j L L') :
    (L'.toLink.linkingMatrix L'.framing).det = (L.toLink.linkingMatrix L.framing).det := by
  obtain ⟨hij, hkeep, ε, T, b, hfr, hbk, -, ⟨⟨hb, hbi, -, hb₁, hb₂⟩, -, hsub, h₁, h₂, -⟩, hc₁, hc₂,
    hfr'⟩ := h
  exact det_linkingMatrix_slide e hij hkeep ε T hfr hbk hb hbi hb₁ hb₂ hsub h₁ h₂ hc₁ hc₂ hfr'

/-- A handle slide does not change the determinant of the linking matrix: the order of the first
homology group of the manifold obtained by surgery, up to sign, is the same before and after. -/
theorem IsHandleSlide.det_linkingMatrix_eq (h : IsHandleSlide L L') :
    (L'.toLink.linkingMatrix L'.framing).det = (L.toLink.linkingMatrix L.framing).det := by
  obtain ⟨e, i, j, h⟩ := h
  exact h.det_linkingMatrix_eq

/-- Sliding the component `i` over the component `j` does not change the values of the linking
form of the linking matrix `A`, the numbers `yᵀ A y` modulo `1` for the rational vectors `y` with
`A y` integral (`Matrix.linkingFormValues`): the matrix changes by a congruence that is invertible
over the integers. -/
theorem IsHandleSlideAt.linkingFormValues_eq (h : IsHandleSlideAt e i j L L') :
    (L'.toLink.linkingMatrix L'.framing).linkingFormValues =
      (L.toLink.linkingMatrix L.framing).linkingFormValues := by
  obtain ⟨s, t, hs, ht, hii, hij', hik⟩ := h.exists_sign
  exact linkingFormValues_linkingMatrix_of_sign_slide e h.1 h.2.1 hs ht hii hij' hik

/-- A handle slide does not change the values of the linking form of the linking matrix, which
are, up to the sign convention, the values of the linking form of the manifold obtained by
surgery. -/
theorem IsHandleSlide.linkingFormValues_eq (h : IsHandleSlide L L') :
    (L'.toLink.linkingMatrix L'.framing).linkingFormValues =
      (L.toLink.linkingMatrix L.framing).linkingFormValues := by
  obtain ⟨e, i, j, h⟩ := h
  exact h.linkingFormValues_eq

end Properties

/-! ### Handle slides of the framed Hopf link -/

/-- Handle subtraction.  With the first circle of the complex Hopf link reversed, sliding the
second circle over it along the same band is still a handle slide, with the same framing
`a + k + 2` of the new component.  For these orientations the two circles have linking number
`-1`, and the orientations do not fit along the band sum: the new framing is
`n_i + n_j - 2 lk(L_i, L_j)`. -/
theorem isHandleSlideAt_hopfSlide_reorient (a k : ℤ) :
    IsHandleSlideAt (Equiv.refl (Fin 2)) 1 0 ⟨complexHopf.reorient ![true, false], ![k, a]⟩
        ⟨(hopfSlide k).reorient ![true, false], ![k, a + k + 2]⟩ ∧
      a + k + 2 = a + k - 2 * (complexHopf.reorient ![true, false]).sphereLinkingNumber 1 0 := by
  refine ⟨(isHandleSlideAt_hopfSlide a k).reorient ![true, false], ?_⟩
  rw [Knot.Link.sphereLinkingNumber_reorient_of_ne complexHopf (ε := ![true, false]) (i := 1)
    (j := 0) (by decide), sphereLinkingNumber_complexHopf']
  ring

/-- The Hopf slide with the two components of the new link exchanged is a handle slide as well:
the new component may be listed first. -/
theorem isHandleSlide_hopfSlide_swap (a k : ℤ) :
    IsHandleSlide (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨(hopfSlide k).reindex (Equiv.swap 0 1), ![a + k + 2, k]⟩ := by
  have h := (isHandleSlide_hopfSlide a k).reindex (Equiv.swap 0 1)
  have hf : (![k, a + k + 2] : Fin 2 → ℤ) ∘ (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) =
      ![a + k + 2, k] := by
    funext x
    revert x
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp
    · simp
  rw [hf] at h
  exact h

/-- The two framings `k`, `a` of a link with two components add up to `a + k`. -/
theorem cons_add_cons_of_ne (a k : ℤ) (i j : Fin 2) (hij : i ≠ j) :
    (![k, a] : Fin 2 → ℤ) i + (![k, a] : Fin 2 → ℤ) j = a + k := by
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · intro h0
    exact absurd rfl h0
  · intro _
    simp
    ring
  · intro _
    simp
  · intro h0
    exact absurd rfl h0

/-- Each of the two framings `k`, `a` is `k` or `a`. -/
theorem cons_apply_eq_or (a k : ℤ) (j : Fin 2) :
    (![k, a] : Fin 2 → ℤ) j = k ∨ (![k, a] : Fin 2 → ℤ) j = a := by
  revert j
  exact Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩

/-- Every handle slide of the complex Hopf link with framings `k` and `a` gives a framed link
with the framing `a + k + 2` or `a + k - 2` on one component and the framing `k` or `a` on the
other one. -/
theorem exists_framing_of_isHandleSlide_complexHopf (a k : ℤ)
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsHandleSlide (⟨complexHopf, ![k, a]⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) L') :
    ∃ x y : Fin 2, x ≠ y ∧ (L'.framing x = a + k + 2 ∨ L'.framing x = a + k - 2) ∧
      (L'.framing y = k ∨ L'.framing y = a) := by
  obtain ⟨e, i, j, h⟩ := h
  have hij := h.ne
  refine ⟨e i, e j, fun h0 => hij (e.injective h0), ?_, ?_⟩
  · have hf := h.framing_eq_add_or_sub
    have hlk : complexHopf.sphereLinkingNumber i j = 1 :=
      sphereLinkingNumber_complexHopf_of_ne i j hij
    simp only [hlk] at hf
    have hsum := cons_add_cons_of_ne a k i j hij
    rcases hf with hf | hf
    · left
      rw [hf, hsum]
      ring
    · right
      rw [hf, hsum]
      ring
  · have hk := h.apply_eq.2
    rcases cons_apply_eq_or a k j with hj | hj
    · left
      exact hk.trans hj
    · right
      exact hk.trans hj

/-- The Hopf slide with a wrong framing of the new component is not a handle slide: from the
framings `1`, `1` a handle slide of the Hopf link gives the framing `0` or `4`, never `5`. -/
theorem not_isHandleSlide_hopfSlide_five :
    ¬ IsHandleSlide (⟨complexHopf, ![1, 1]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide 1, ![1, 5]⟩ := by
  intro h
  obtain ⟨x, y, -, hx, -⟩ := exists_framing_of_isHandleSlide_complexHopf 1 1 h
  revert x
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · intro hx
    simp at hx
  · intro hx
    simp at hx

/-- The Hopf slide with a changed framing of the circle that is kept is not a handle slide. -/
theorem not_isHandleSlide_hopfSlide_seven :
    ¬ IsHandleSlide (⟨complexHopf, ![1, 1]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide 1, ![7, 4]⟩ := by
  intro h
  obtain ⟨x, y, -, -, hy⟩ := exists_framing_of_isHandleSlide_complexHopf 1 1 h
  revert y
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · intro hy
    simp at hy
  · intro hy
    simp at hy

/-- The Hopf slide with the circle that is kept replaced by another circle is not a handle slide
of the complex Hopf link, whatever the framings: a handle slide keeps the component over which
the slide goes. -/
theorem not_isHandleSlide_strayHopfSlide (a k : ℤ) (f : Fin 2 → ℤ) :
    ¬ IsHandleSlide (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨strayHopfSlide k, f⟩ := by
  rintro ⟨e, i, j, h⟩
  have hk : strayHopfSlide k (e j) = complexHopf j := h.apply_eq.1
  have hcases : ∀ x : Fin 2, strayHopfSlide k x ≠ complexHopf j := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [strayHopfSlide_zero]
      exact tripleHopf_two_ne_complexHopf j
    · rw [strayHopfSlide_one]
      intro h1
      exact (isHandleSlideAt_hopfSlide a k).range_ne j (congrArg Set.range h1)
  exact hcases (e j) hk

/-! ### The sign of the slide and the push-off -/

/-- The linking number after the Hopf slide.  The two components of the link `Kirby.hopfSlide k`
have linking number `k + 1`: the linking number `1` of the two circles of the Hopf link plus the
linking number `k` of the first circle with its push-off, along which the new component runs. -/
theorem sphereLinkingNumber_hopfSlide (k : ℤ) : (hopfSlide k).sphereLinkingNumber 1 0 = k + 1 := by
  obtain ⟨⟨hb, hbi, -, hb₁, hb₂⟩, -, hsub, h₁, h₂, -⟩ := isBandSum_hopfSlide k
  have h := sphereLinkingNumber_slide_of_codirected (L := complexHopf) (L' := hopfSlide k)
    (Equiv.refl (Fin 2)) (i := 1) (j := 0)
    (fun l hl => by
      have h0 : l = 0 := by omega
      subst h0
      exact hopfSlide_zero k)
    (fun _ => false) (hopfTube' k) (b := hopfBand k)
    (fun p _ l hl => hopfBand_notMem_range_of_ne k p l hl) hb hbi hb₁ hb₂ hsub h₁ h₂
    (hopfSlide_codirected_left k) (hopfSlide_codirected_right k) (k := 0) (by decide)
  rw [if_pos rfl, sphereLinkingNumber_reorient_false_complexHopf,
    sphereLinkingNumber_corePair_hopfTube' k] at h
  simp only [Equiv.refl_apply, cond_false, one_mul] at h
  rw [h]
  ring

/-- The sign of the framing formula cannot be chosen freely.  Let the first circle of the Hopf
link have a framing `k ≠ 0`.  Then the link `Kirby.hopfSlide k`, with the framing `k` on the
circle that is kept and the framing `x` on the new component, is a handle slide of the Hopf link
with the framings `k`, `a` only for `x = a + k + 2`: the value `a + k - 2` of the formula with
the other sign is excluded, because it changes the determinant of the linking matrix from
`k a - 1` to `k a - 4 k - 1`. -/
theorem isHandleSlide_hopfSlide_iff {k : ℤ} (hk : k ≠ 0) (a x : ℤ) :
    IsHandleSlide (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide k, ![k, x]⟩ ↔ x = a + k + 2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hdet := h.det_linkingMatrix_eq
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Knot.Link.linkingMatrix_apply_self,
      Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_self,
      Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide),
      Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide),
      Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide),
      Knot.Link.linkingMatrix_apply_of_ne _ _ (by decide),
      Knot.Link.sphereLinkingNumber_symm (hopfSlide k) 0 1, sphereLinkingNumber_hopfSlide,
      sphereLinkingNumber_complexHopf, sphereLinkingNumber_complexHopf'] at hdet
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
    have h0 : k * (x - (a + k + 2)) = 0 := by linear_combination hdet
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 hk
    · linarith
  · rw [h]
    exact isHandleSlide_hopfSlide a k

/-- Handle addition cannot be passed off as handle subtraction: the Hopf slide of the Hopf link
with the framings `1`, `1`, which gives the framing `1 + 1 + 2 = 4` to the new component, is not
a handle slide when the new component is given the framing `1 + 1 - 2 = 0`. -/
theorem not_isHandleSlide_hopfSlide_zero :
    ¬ IsHandleSlide (⟨complexHopf, ![1, 1]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide 1, ![1, 0]⟩ := by
  rw [isHandleSlide_hopfSlide_iff one_ne_zero]
  norm_num

/-- The push-off is the one along the framing.  The new component of `Kirby.hopfSlide k'` is a
band sum of the second circle of the Hopf link with a push-off of the first circle that has
linking number `k'` with it.  If this link, with any framings, is a handle slide of the Hopf link
whose first circle has the framing `k`, then the linking number `k' + 1` of its two components is
`± 1 ± k`. -/
theorem IsHandleSlide.exists_sign_of_hopfSlide {a k k' : ℤ} {f : Fin 2 → ℤ}
    (h : IsHandleSlide (⟨complexHopf, ![k, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide k', f⟩) :
    ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ k' + 1 = s + t * k := by
  obtain ⟨e, i, j, h⟩ := h
  have hij := h.ne
  have hkeep : hopfSlide k' (e j) = complexHopf j := h.apply_eq.1
  have hne : ∀ l : Fin 2, hopfSlide k' 1 ≠ complexHopf l := fun l h1 =>
    (isHandleSlideAt_hopfSlide a k').range_ne l (congrArg Set.range h1)
  have hej : e j = 0 := by
    rcases Fin.exists_fin_two.1 ⟨e j, rfl⟩ with h0 | h0
    · exact h0
    · rw [h0] at hkeep
      exact absurd hkeep (hne j)
  have hj : j = 0 := by
    rw [hej, hopfSlide_zero] at hkeep
    exact ((complexHopf.injective (congrFun hkeep 0)).1).symm
  have hi : i = 1 := by omega
  have hei : e i = 1 := by
    have h1 : e i ≠ e j := fun h0 => hij (e.injective h0)
    omega
  obtain ⟨s, t, hs, ht, -, hlk, -⟩ := h.exists_sign
  refine ⟨s, t, hs, ht, ?_⟩
  rw [hei, hej, hi, hj] at hlk
  simp only [sphereLinkingNumber_hopfSlide, sphereLinkingNumber_complexHopf', mul_one,
    Matrix.cons_val_zero] at hlk
  exact hlk

/-- A band sum with a push-off other than the one along the framing is not a handle slide.  In
`Kirby.hopfSlide 1` the second circle of the Hopf link is joined to a push-off of the first
circle that winds once around it.  Whatever framings this link is given, it is not a handle slide
of the Hopf link whose first circle has the framing `0`. -/
theorem not_isHandleSlide_hopfSlide_one_of_zero (a : ℤ) (f : Fin 2 → ℤ) :
    ¬ IsHandleSlide (⟨complexHopf, ![0, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide 1, f⟩ := by
  intro h
  obtain ⟨s, t, hs, ht, h1⟩ := h.exists_sign_of_hopfSlide
  rcases hs with rfl | rfl <;> omega

/-- The slide with the other sign.  In the complex Hopf link of the 3-sphere, with the framing
`0` on the circle `t ↦ (e^{it}, 0)` and the framing `a` on the circle `t ↦ (0, e^{it})`, sliding
the second circle over the first one along the mirror image `Kirby.hopfBandMirror` of the band
`Kirby.hopfBand 0` gives the link `Kirby.hopfSlideMirror` with the framing `a - 2` on the new
component: along this band the orientations fit only after the second circle has been reversed,
and then the two circles have linking number `-1`. -/
theorem isHandleSlideAt_hopfSlideMirror (a : ℤ) :
    IsHandleSlideAt (Equiv.refl (Fin 2)) 1 0 ⟨complexHopf, ![0, a]⟩
      ⟨hopfSlideMirror, ![0, a - 2]⟩ := by
  have h : IsHandleSlideAt (Equiv.refl (Fin 2)) 1 0 ⟨complexHopf, ![0, a]⟩
      ⟨hopfSlideMirror, Function.update (![0, a] : Fin 2 → ℤ) 1
        ((![0, a] : Fin 2 → ℤ) 1 + (![0, a] : Fin 2 → ℤ) 0 +
          2 * (complexHopf.reorient ![false, true]).sphereLinkingNumber 1 0)⟩ :=
    isHandleSlideAt_slideLink ⟨complexHopf, ![0, a]⟩ ![false, true] hopfTubeMirror
      (i := 1) (j := 0) (by decide) sphereLinkingNumber_corePair_hopfTubeMirror hopfBandMirror 0
      isBand_hopfBandMirror hopfBandMirror_zero hopfBandMirror_one
      (fun p _ l hl => hopfBandMirror_notMem_range_of_ne p l hl)
      (fun p hp => hopfBandMirror_notMem_openTube hp)
  have hlk : (complexHopf.reorient ![false, true]).sphereLinkingNumber 1 0 = -1 := by
    rw [Knot.Link.sphereLinkingNumber_reorient_of_ne complexHopf (ε := ![false, true]) (i := 1)
      (j := 0) (by decide), sphereLinkingNumber_complexHopf']
  have hf : Function.update (![0, a] : Fin 2 → ℤ) 1
      ((![0, a] : Fin 2 → ℤ) 1 + (![0, a] : Fin 2 → ℤ) 0 +
        2 * (complexHopf.reorient ![false, true]).sphereLinkingNumber 1 0) = ![0, a - 2] := by
    rw [hlk]
    funext x
    revert x
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp
    · simp
      ring
  rw [hf] at h
  exact h

/-- Both signs occur for one framed link.  The complex Hopf link with the framings `0` and `a`
has a handle slide that raises the framing of the circle that slides by `2`, along the band
`Kirby.hopfBand 0`, and one that lowers it by `2`, along the mirror image of that band. -/
theorem isHandleSlide_complexHopf_add_two_sub_two (a : ℤ) :
    IsHandleSlide (⟨complexHopf, ![0, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide 0, ![0, a + 2]⟩ ∧
    IsHandleSlide (⟨complexHopf, ![0, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlideMirror, ![0, a - 2]⟩ := by
  refine ⟨?_, Equiv.refl (Fin 2), 1, 0, isHandleSlideAt_hopfSlideMirror a⟩
  have h := isHandleSlide_hopfSlide a 0
  rwa [add_zero] at h

/-! ### Handle slides and the result of surgery -/

/-- Surgery on the complex Hopf link with the framing `0` on the first circle and any framing `a`
on the second one gives the 3-sphere, oriented as the boundary of the 4-ball. -/
theorem isSurgery_sphere_complexHopf_zero (a : ℤ) :
    IsSurgery (⟨complexHopf, ![0, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) := by
  have h := SurgerySanity.isSurgery_hopf_zero ⟨complexHopf, ![a, 0]⟩ coe_complexHopf_zero
    coe_complexHopf_one rfl
  refine SurgerySanity.of_isotopic _ _ _ _ ⟨Equiv.swap 0 1, fun _ => false, ?_, ?_⟩ h
  · have e : ((complexHopf.sublink (Equiv.swap (0 : Fin 2) 1).toEmbedding).reorient
        fun _ => false) = complexHopf.reindex (Equiv.swap 0 1) := by
      ext i t
      rfl
    exact e ▸ isotopic_reindex_swap_complexHopf
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- Handle slides that keep the result of surgery.  The complex Hopf link with the framings `0`
and `a` has the 3-sphere as a result of surgery, and so have the two framed links obtained from
it by sliding the second circle over the first one, with the framings `0`, `a + 2` and `0`,
`a - 2`. -/
theorem isSurgery_sphere_of_isHandleSlide_complexHopf (a : ℤ) :
    IsSurgery (⟨complexHopf, ![0, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
    (IsHandleSlide (⟨complexHopf, ![0, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlide 0, ![0, a + 2]⟩ ∧
      IsSurgery (⟨hopfSlide 0, ![0, a + 2]⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)) ∧
    (IsHandleSlide (⟨complexHopf, ![0, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨hopfSlideMirror, ![0, a - 2]⟩ ∧
      IsSurgery (⟨hopfSlideMirror, ![0, a - 2]⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)) := by
  obtain ⟨h1, h2⟩ := isHandleSlide_complexHopf_add_two_sub_two a
  refine ⟨isSurgery_sphere_complexHopf_zero a, ⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
  · refine SurgerySanity.of_isotopic ⟨complexHopf, ![0, a + 2]⟩ _ _ _
      ⟨Equiv.refl _, fun _ => false, ?_, fun _ => rfl⟩ (isSurgery_sphere_complexHopf_zero (a + 2))
    have e : ((complexHopf.sublink (Equiv.refl (Fin 2)).toEmbedding).reorient
        fun _ => false) = complexHopf := by
      ext i t
      rfl
    exact e ▸ isotopic_hopfSlide_zero.symm
  · refine SurgerySanity.of_isotopic ⟨complexHopf, ![0, a - 2]⟩ _ _ _
      ⟨Equiv.refl _, ![false, true], ?_, fun _ => rfl⟩ (isSurgery_sphere_complexHopf_zero (a - 2))
    have e : ((complexHopf.sublink (Equiv.refl (Fin 2)).toEmbedding).reorient
        ![false, true]) = complexHopf.reorient ![false, true] := by
      ext i t
      rfl
    exact e ▸ isotopic_hopfSlideMirror.symm

/-! ### The Hopf link in coordinates -/

/-- The Hopf slide, in coordinates.  Let `L` be the framed link in the 3-sphere whose components
are the circles `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` of `ℂ² = ℝ⁴`, with the framings `k` and
`a`.  The two circles have linking number `1`, and the second circle can be slid over the first
one: the new component gets the framing `a + k + 2`, which is `n_i + n_j + 2 lk(L_i, L_j)`. -/
theorem exists_isHandleSlideAt_hopf (a k : ℤ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (h₁ : ∀ t, (L.toLink 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, cos t, sin t])
    (hf₀ : L.framing 0 = k) (hf₁ : L.framing 1 = a) :
    L.toLink.sphereLinkingNumber 1 0 = 1 ∧
      ∃ L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
        IsHandleSlideAt (Equiv.refl (Fin 2)) 1 0 L L' ∧ L'.framing 1 = a + k + 2 := by
  obtain ⟨K, f⟩ := L
  obtain rfl : K = complexHopf := eq_complexHopf h₀ h₁
  obtain rfl : f = ![k, a] := funext (Fin.forall_fin_two.2 ⟨hf₀, hf₁⟩)
  exact ⟨sphereLinkingNumber_complexHopf', ⟨hopfSlide k, ![k, a + k + 2]⟩,
    isHandleSlideAt_hopfSlide a k, rfl⟩

/-- Handle subtraction, in coordinates.  Let the first circle of the Hopf link be run backwards,
`t ↦ (e^{-it}, 0)`.  Then the two circles have linking number `-1`, and the second circle can
still be slid over the first one with the framing `a + k + 2` of the new component, which now is
`n_i + n_j - 2 lk(L_i, L_j)`: the given orientations do not fit along the band sum. -/
theorem exists_isHandleSlideAt_hopf_reversed (a k : ℤ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, -sin t, 0, 0])
    (h₁ : ∀ t, (L.toLink 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, cos t, sin t])
    (hf₀ : L.framing 0 = k) (hf₁ : L.framing 1 = a) :
    L.toLink.sphereLinkingNumber 1 0 = -1 ∧
      ∃ L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
        IsHandleSlideAt (Equiv.refl (Fin 2)) 1 0 L L' ∧ L'.framing 1 = a + k + 2 := by
  obtain ⟨K, f⟩ := L
  obtain rfl : K = complexHopf.reorient ![true, false] := by
    refine Knot.Link.ext (Fin.forall_fin_two.2 ⟨fun t => Subtype.ext ?_, fun t => Subtype.ext ?_⟩)
    · rw [h₀]
      change _ = ((complexHopf 0 (-t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))
      rw [coe_complexHopf_zero, cos_neg, sin_neg]
    · rw [h₁]
      exact (coe_complexHopf_one t).symm
  obtain rfl : f = ![k, a] := funext (Fin.forall_fin_two.2 ⟨hf₀, hf₁⟩)
  refine ⟨?_, ⟨(hopfSlide k).reorient ![true, false], ![k, a + k + 2]⟩,
    (isHandleSlideAt_hopfSlide_reorient a k).1, rfl⟩
  rw [Knot.Link.sphereLinkingNumber_reorient_of_ne complexHopf (ε := ![true, false]) (i := 1)
    (j := 0) (by decide), sphereLinkingNumber_complexHopf']

/-- A value of Gompf, Scharlemann and Thompson (p. 20): a `0`-framed circle that is slid, by a
handle subtraction, over a `(-1)`-framed circle which it links `-1` times gets the framing
`0 + (-1) - 2 · (-1) = 1`.  Here the two circles are those of the Hopf link, the first one run
backwards. -/
theorem exists_isHandleSlideAt_hopf_reversed_zero_neg_one
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, -sin t, 0, 0])
    (h₁ : ∀ t, (L.toLink 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, cos t, sin t])
    (hf₀ : L.framing 0 = -1) (hf₁ : L.framing 1 = 0) :
    L.toLink.sphereLinkingNumber 1 0 = -1 ∧
      ∃ L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
        IsHandleSlideAt (Equiv.refl (Fin 2)) 1 0 L L' ∧ L'.framing 1 = 1 := by
  simpa using exists_isHandleSlideAt_hopf_reversed 0 (-1) L h₀ h₁ hf₀ hf₁

/-- The new link may carry any labelling, in coordinates: the Hopf link with the framings `k`,
`a` has a handle slide whose new component, with the framing `a + k + 2`, is listed first, the
first circle of the Hopf link being listed second with its framing `k`. -/
theorem exists_isHandleSlide_hopf_swap (a k : ℤ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (h₁ : ∀ t, (L.toLink 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, cos t, sin t])
    (hf₀ : L.framing 0 = k) (hf₁ : L.framing 1 = a) :
    ∃ L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      IsHandleSlide L L' ∧ L'.toLink 1 = L.toLink 0 ∧ L'.framing 1 = k ∧
        L'.framing 0 = a + k + 2 := by
  obtain ⟨K, f⟩ := L
  obtain rfl : K = complexHopf := eq_complexHopf h₀ h₁
  obtain rfl : f = ![k, a] := funext (Fin.forall_fin_two.2 ⟨hf₀, hf₁⟩)
  exact ⟨⟨(hopfSlide k).reindex (Equiv.swap 0 1), ![a + k + 2, k]⟩,
    isHandleSlide_hopfSlide_swap a k, hopfSlide_zero k, rfl, rfl⟩

/-- The framings after a handle slide of the Hopf link, in coordinates: every handle slide of the
Hopf link with the framings `k`, `a` gives the framing `a + k + 2` or `a + k - 2` on one
component and keeps the framing `k` or `a` on the other one. -/
theorem framing_of_isHandleSlide_hopf (a k : ℤ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (h₁ : ∀ t, (L.toLink 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, cos t, sin t])
    (hf₀ : L.framing 0 = k) (hf₁ : L.framing 1 = a)
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsHandleSlide L L') :
    ∃ x y : Fin 2, x ≠ y ∧ (L'.framing x = a + k + 2 ∨ L'.framing x = a + k - 2) ∧
      (L'.framing y = k ∨ L'.framing y = a) := by
  obtain ⟨K, f⟩ := L
  obtain rfl : K = complexHopf := eq_complexHopf h₀ h₁
  obtain rfl : f = ![k, a] := funext (Fin.forall_fin_two.2 ⟨hf₀, hf₁⟩)
  exact exists_framing_of_isHandleSlide_complexHopf a k h

/-- Two framed links that are not handle slides of the Hopf link with the framings `1`, `1`,
whatever their components: those with the framings `1`, `5` (a handle slide gives `0` or `4` on
the new component) and those with the framings `7`, `4` (the component that is kept keeps its
framing `1`). -/
theorem not_isHandleSlide_hopf_of_framing
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (h₁ : ∀ t, (L.toLink 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, cos t, sin t])
    (hf₀ : L.framing 0 = 1) (hf₁ : L.framing 1 = 1)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hf' : L'.framing = ![1, 5] ∨ L'.framing = ![7, 4]) : ¬ IsHandleSlide L L' := by
  intro h
  obtain ⟨x, y, hxy, hx, hy⟩ := framing_of_isHandleSlide_hopf 1 1 L h₀ h₁ hf₀ hf₁ h
  rcases hf' with hf' | hf'
  · rw [hf'] at hx
    revert x
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · intro _ hx
      simp at hx
    · intro _ hx
      simp at hx
  · rw [hf'] at hy
    revert y
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · intro _ hy
      simp at hy
    · intro _ hy
      simp at hy

/-- The Hopf slide beside a third circle, in coordinates.  Let `L` be the framed link in the
3-sphere whose components are the circles `t ↦ (e^{it}, 0)`, `t ↦ (0, e^{it})` and
`t ↦ (4i, 7e^{it}) / √65`, with the framings `k`, `a`, `c`.  The second circle can be slid over
the first one; the new component gets the framing `a + k + 2`, and the third circle is kept in
its place with its framing. -/
theorem exists_isHandleSlideAt_hopf_triple (a c k : ℤ)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (h₀ : ∀ t, (L.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (h₁ : ∀ t, (L.toLink 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, cos t, sin t])
    (h₂ : ∀ t, (L.toLink 2 t : EuclideanSpace ℝ (Fin 4)) =
      (√65)⁻¹ • !₂[0, 4, 7 * cos t, 7 * sin t])
    (hf₀ : L.framing 0 = k) (hf₁ : L.framing 1 = a) (hf₂ : L.framing 2 = c) :
    ∃ L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      IsHandleSlideAt (Equiv.refl (Fin 3)) 1 0 L L' ∧ L'.framing 1 = a + k + 2 ∧
        L'.toLink 2 = L.toLink 2 ∧ L'.framing 2 = c := by
  obtain ⟨K, f⟩ := L
  obtain rfl : K = tripleHopf := eq_tripleHopf h₀ h₁ h₂
  obtain rfl : f = ![k, a, c] :=
    funext fun i => forall_fin_three (P := fun i => f i = (![k, a, c] : Fin 3 → ℤ) i) hf₀ hf₁ hf₂ i
  exact ⟨⟨tripleSlide k, ![k, a + k + 2, c]⟩, isHandleSlideAt_tripleSlide a c k, rfl,
    tripleSlide_of_ne k (by decide), rfl⟩

end Kirby
