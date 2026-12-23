/-
A holomorphic disc is determined by its points.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMeanEnds

/-!
# The points of a disc

A holomorphic disc in the symmetric product of a surface gives points of the surface over each point
of the strip. If those of one disc are among those of another one, the discs are equal. To see this
it is enough to look near a point of the boundary, where the points are separated by the circles.

## Main result

* `FloerAnalysis.eq_of_forall_mem_points`
-/

open Complex Filter HeegaardFloer MeasureTheory Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {a b : Fin g → Circle → S} {x y x' y' : SymmetricProductSpace S g}
  {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}

/-- **A disc whose points lie on another disc** is this disc. One point `z` off the circles and
finitely many places do not matter. -/
theorem eq_of_forall_mem_points (hb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y u)
    (hu' : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x' y' u')
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hJ' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u') {z : S}
    (hz : ∀ j, z ∉ range (b j)) {E : Set ℂ} (hE : E.Finite)
    (h : ∀ ζ ∈ verticalStrip 0 1, ζ ∉ E → ∀ p ∈ points (stripForm u (ζ.re, ζ.im)), p ≠ z →
      p ∈ points (stripForm u' (ζ.re, ζ.im))) : u = u' := by
  have hc := StripDisc.continuousOn_stripForm u
  have hc' := StripDisc.continuousOn_stripForm u'
  have h0 : (0, 0) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
  -- neighbourhoods of the points of both discs on the circles
  obtain ⟨p, hp, hpu⟩ := StripDisc.stripForm_mem_of_zero hu 0
  obtain ⟨p', hp', hpu'⟩ := StripDisc.stripForm_mem_of_zero hu' 0
  obtain ⟨V, hV, hVd⟩ := ((finite_range (Sum.elim p p')).insert z).t2_separation
  let W (i : Fin g) : Set S := V (p i) ∪ V (p' i)
  have hW (i : Fin g) : IsOpen (W i) := (hV _).2.union (hV _).2
  have hpV (i : Fin g ⊕ Fin g) : Sum.elim p p' i ∈ insert z (range (Sum.elim p p')) :=
    .inr (mem_range_self i)
  have hne {i j : Fin g} (hij : i ≠ j) {q q' : S} (hq : q ∈ range (b i)) (hq' : q' ∈ range (b j)) :
      q ≠ q' := fun h => disjoint_left.1 (hb hij) hq (h ▸ hq')
  have hd {i j : Fin g} (hij : i ≠ j) : Disjoint (W i) (W j) := by
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
      disjoint_union_right.2 ⟨?_, ?_⟩⟩
    exacts [hVd (hpV (.inl i)) (hpV (.inl j)) (hne hij (hp i) (hp j)),
      hVd (hpV (.inl i)) (hpV (.inr j)) (hne hij (hp i) (hp' j)),
      hVd (hpV (.inr i)) (hpV (.inl j)) (hne hij (hp' i) (hp j)),
      hVd (hpV (.inr i)) (hpV (.inr j)) (hne hij (hp' i) (hp' j))]
  have hzW (i : Fin g) : z ∉ W i := by
    have h1 {q : S} (hq : q ∈ insert z (range (Sum.elim p p'))) (hqb : q ∈ range (b i)) :
        z ∉ V q := fun h => disjoint_left.1 (hVd (mem_insert z _) hq fun h => hz i (h ▸ hqb))
          (hV z).1 h
    exact fun h => h.elim (h1 (hpV (.inl i)) (hp i)) (h1 (hpV (.inr i)) (hp' i))
  have hWo : IsOpen (SymmetricProductSpace.mk '' univ.pi W) :=
    isOpenMap_mk _ (isOpen_set_pi finite_univ fun i _ => hW i)
  have h1 : ∀ᶠ q in 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (0, (0 : ℝ)),
      stripForm u q ∈ SymmetricProductSpace.mk '' univ.pi W ∧
        stripForm u' q ∈ SymmetricProductSpace.mk '' univ.pi W :=
    ((hc _ h0).eventually (hWo.mem_nhds (hpu ▸ mem_image_of_mem _ fun i _ => .inl (hV _).1))).and
      ((hc' _ h0).eventually (hWo.mem_nhds (hpu' ▸ mem_image_of_mem _ fun i _ => .inr (hV _).1)))
  obtain ⟨U, hU, h0U, hUs⟩ := mem_nhdsWithin.1 h1
  -- there the discs agree
  have h2 {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1) (hζE : ζ ∉ E) (hζU : (ζ.re, ζ.im) ∈ U) :
      stripForm u (ζ.re, ζ.im) = stripForm u' (ζ.re, ζ.im) := by
    obtain ⟨⟨f, hf, hfu⟩, f', hf', hfu'⟩ := hUs ⟨hζU, Ioo_subset_Icc_self hζ, trivial⟩
    have h3 := h ζ hζ hζE
    rw [← hfu, ← hfu'] at h3 ⊢
    refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
    obtain ⟨j, hj⟩ := mem_points_mk.1 (h3 (f i) (mem_points_mk.2 ⟨i, rfl⟩)
      (ne_of_mem_of_not_mem (hf i trivial) (hzW i)))
    obtain rfl : j = i := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (hf' j trivial) (hj ▸ hf i trivial)
    exact hj.symm
  obtain ⟨s, ⟨hsU, hs⟩, hsE⟩ : ∃ s : ℝ, ((s, (0 : ℝ)) ∈ U ∧ s ∈ Ioo (0 : ℝ) 1) ∧ (s : ℂ) ∉ E := by
    have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, (s, (0 : ℝ)) ∈ U ∧ s ∈ Ioo (0 : ℝ) 1 :=
      (((Continuous.prodMk_left (0 : ℝ)).tendsto 0).eventually (hU.mem_nhds h0U)).filter_mono
        nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT one_pos)
    have h4 := (hE.preimage ofReal_injective.injOn).compl_mem_cofinite
    exact (h3.and ((nhdsGT_le_nhdsNE 0).trans (nhdsNE_le_cofinite 0) h4)).exists
  have h3 : EqOn (fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) (fun ζ : ℂ => stripForm u' (ζ.re, ζ.im))
      (verticalStrip 0 1) := by
    refine Manifold.eqOn_of_mdifferentiableOn (isOpen_Ioo.preimage continuous_re)
      ((convex_Ioo 0 1).linear_preimage reLm).isPreconnected (fun ζ hζ =>
        ((GenericCurves.contMDiffAt_stripForm hJ hζ).mdifferentiableAt (by simp))
          |>.mdifferentiableWithinAt) (fun ζ hζ =>
        ((GenericCurves.contMDiffAt_stripForm hJ' hζ).mdifferentiableAt (by simp))
          |>.mdifferentiableWithinAt) (z₀ := s) (by simpa [verticalStrip] using hs) ?_
    filter_upwards [(hU.preimage (continuous_re.prodMk continuous_im)).mem_nhds (x := (s : ℂ))
      (by simpa using hsU), (isOpen_Ioo.preimage continuous_re).mem_nhds (x := (s : ℂ))
        (by simpa using hs), hE.isClosed.isOpen_compl.mem_nhds hsE] with ζ h4 h5 h6
          using h2 h5 h6 h4
  have h4 : EqOn (stripForm u) (stripForm u') (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have h4 : EqOn (stripForm u) (stripForm u') (Ioo 0 1 ×ˢ univ) :=
      fun q hq => by simpa using h3 (x := q.1 + q.2 * I) (by simpa [verticalStrip] using hq.1)
    exact h4.of_subset_closure hc hc' (prod_mono_left Ioo_subset_Icc_self)
      (by rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ])
  -- the ends
  have hm (t : ℝ) : (0, t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
  have hm' {l : Filter ℝ} : Tendsto (fun t : ℝ => ((0 : ℝ), t)) l
      (comap Prod.snd l ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 (.of_forall hm)⟩
  obtain rfl := tendsto_nhds_unique ((GLUB.tendsto_stripForm_atBot hu).comp hm')
    (((GLUB.tendsto_stripForm_atBot hu').comp hm').congr fun t => (h4 (hm t)).symm)
  obtain rfl := tendsto_nhds_unique ((GLUB.tendsto_stripForm_atTop hu).comp hm')
    (((GLUB.tendsto_stripForm_atTop hu').comp hm').congr fun t => (h4 (hm t)).symm)
  exact GLUB.eq_of_stripForm_eq hu hu' h4

end FloerAnalysis
