/-
The collar of a glued manifold near a rim, from both sides.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Crease
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.RimSide
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.SidePair

/-!
# The collar of a rim, glued from the two sides

In the coordinates `(t, (s, z))` of a rim patch the collar of the glued manifold is the collar of
the first side for `s ≤ 0` and the mirrored collar of the second side for `0 ≤ s`.

## Main definitions

* `BordismPresentation.Signature.rimMap`: the collar near the rim.

## Main results

* `exists_radius_rimMap`: near the rim the map depends on the point of the patch only through its
  image in `P`.
* `exists_openPartialHomeomorph_rimMap`: it is a local embedding at the rim.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H' PA]
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H' PB]
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace HY Z]
  {P A B : Type}

/-- The collar of the glued manifold near the rim, in the coordinates of the patch. -/
def rimMap (cA : EuclideanHalfSpace 1 × PA → A) (cB : EuclideanHalfSpace 1 × PB → B)
    (ιA : F → PA) (ιB : F → PB) [TopologicalSpace A] [TopologicalSpace B]
    (ΞA : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA)
    (ΞB : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PB)
    (r : EuclideanHalfSpace 1 × (ℝ × Z)) : Seam (pieceSide cA ιA) (pieceSide cB ιB) :=
  if r.2.1 ≤ 0 then GluedSpace.inl _ _ (sideMap cA ΞA r)
  else GluedSpace.inr _ _ (sideMap cB ΞB (flipRim r))

omit [ChartedSpace HY Z] in
/-- What holds near the rim of the patch holds, after unfolding, near the rim of the angle. -/
theorem eventually_comp_unfoldChart {Q : EuclideanHalfSpace 1 × (ℝ × Z) → Prop} {z : Z}
    (h : ∀ᶠ u in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)), Q u) :
    ∀ᶠ r in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)),
      r.2.1 ≤ 0 → Q (unfoldChart r) := by
  have hmem : ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)) ∈
      {q : EuclideanHalfSpace 1 × (ℝ × Z) | q.2.1 ≤ 0} := le_rfl (a := (0 : ℝ))
  have h0 : unfoldChart ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)) =
      ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)) :=
    unfoldChart_of_eq_zero le_rfl (halfLineCoord_mk_of_nonneg le_rfl)
  refine eventually_nhdsWithin_iff.1
    ((continuousOn_unfoldChart _ hmem).tendsto.eventually ?_)
  rwa [h0]

omit [ChartedSpace HY Z] in
/-- What holds near the rim of the patch holds, after mirroring and unfolding, near the rim of
the other angle. -/
theorem eventually_comp_unfoldChart_flipRim {Q : EuclideanHalfSpace 1 × (ℝ × Z) → Prop} {z : Z}
    (h : ∀ᶠ u in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)), Q u) :
    ∀ᶠ r in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)),
      0 ≤ r.2.1 → Q (unfoldChart (flipRim r)) := by
  have hf : Tendsto (flipRim (Z := Z)) (𝓝 (halfLineMk 0, ((0 : ℝ), z)))
      (𝓝 (halfLineMk 0, ((0 : ℝ), z))) := by
    simpa [flipRim] using continuous_flipRim.tendsto
      ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z))
  filter_upwards [hf.eventually (eventually_comp_unfoldChart h)] with r hr hr0
  exact hr (neg_nonpos.2 hr0)

variable {D : Set (EuclideanHalfSpace 1 × (ℝ × Z))} {ιA : F → PA} {ιB : F → PB}
  {β : PA → P} {γ : PB → P} {χ : ℝ × Z → P}
  {ΞA : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA}
  {ΞB : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PB} {q : ℝ × Z → F}
  {cA : EuclideanHalfSpace 1 × PA → A} {cB : EuclideanHalfSpace 1 × PB → B}

section Values

variable [TopologicalSpace A] [TopologicalSpace B]

omit [TopologicalSpace F] [ChartedSpace H' F] [TopologicalSpace PA] [ChartedSpace H' PA]
  [TopologicalSpace PB] [ChartedSpace H' PB] [TopologicalSpace Z] [ChartedSpace HY Z] in
/-- On the first angle the collar of the rim is the collar of the first side. -/
theorem rimMap_of_nonpos {r : EuclideanHalfSpace 1 × (ℝ × Z)} (hr : r.2.1 ≤ 0) :
    rimMap cA cB ιA ιB ΞA ΞB r = GluedSpace.inl _ _ (sideMap cA ΞA r) :=
  if_pos hr

/-- On the second angle the collar of the rim is the mirrored collar of the second side. -/
theorem rimMap_of_nonneg (hA : IsRimSide (J := J) K D ιA β χ ΞA q)
    (hB : IsRimSide (J := J) K D ιB γ (fun p => χ (-p.1, p.2)) ΞB q)
    {r : EuclideanHalfSpace 1 × (ℝ × Z)} (hr : 0 ≤ r.2.1) (hrA : r.2.1 = 0 → r ∈ sideDomain D)
    (hrB : flipRim r ∈ sideDomain D) :
    rimMap cA cB ιA ιB ΞA ΞB r = GluedSpace.inr _ _ (sideMap cB ΞB (flipRim r)) := by
  rcases hr.eq_or_lt' with h | h
  · rw [rimMap_of_nonpos h.le, sideMap_seam hA (hrA h) h,
      sideMap_seam hB hrB (by simp [flipRim, h])]
    exact GluedSpace.inl_seam (a := pieceEnd (pieceSide cA ιA))
      (b := pieceEnd (pieceSide cB ιB)) (q (halfLineCoord r.1, r.2.2))
  · exact if_neg h.not_ge

end Values

omit [TopologicalSpace F] [ChartedSpace H' F] [ChartedSpace H' PA] [ChartedSpace H' PB]
  [TopologicalSpace PA] [TopologicalSpace PB] [ChartedSpace HY Z] in
/-- Near two points over the same rim point the sides agree on points with the same image. -/
theorem eventually_eq_of_overlap [TopologicalSpace P] {z z' : Z}
    (hχi : ∃ O ∈ 𝓝 ((0 : ℝ), z'), InjOn χ O) (hσ : IsRimOverlap χ ΞA ΞB z z') :
    ∀ᶠ x in 𝓝 (((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), (0 : ℝ))), (z, z')),
      χ (x.1.2.1, x.2.1) = χ (x.1.2.2, x.2.2) → x.1.2.1 = x.1.2.2 ∧
        (x.1.2.1 ≤ 0 → ΞA (unfoldChart (x.1.1, (x.1.2.1, x.2.1))) =
          ΞA (unfoldChart (x.1.1, (x.1.2.2, x.2.2)))) ∧
        (0 ≤ x.1.2.1 → ΞB (unfoldChart (flipRim (x.1.1, (x.1.2.1, x.2.1)))) =
          ΞB (unfoldChart (flipRim (x.1.1, (x.1.2.2, x.2.2))))) := by
  obtain ⟨O, hO, hOi⟩ := hχi
  obtain ⟨σ, hσc, rfl, hev⟩ := hσ
  set x₀ : (EuclideanHalfSpace 1 × (ℝ × ℝ)) × (Z × Z) :=
    ((halfLineMk 0, ((0 : ℝ), (0 : ℝ))), (z, σ z))
  have hl : Tendsto (fun x : (EuclideanHalfSpace 1 × (ℝ × ℝ)) × (Z × Z) =>
      ((x.1.1, (x.1.2.1, x.2.1)) : EuclideanHalfSpace 1 × (ℝ × Z))) (𝓝 x₀)
      (𝓝 (halfLineMk 0, ((0 : ℝ), z))) :=
    (Continuous.tendsto (by fun_prop) x₀)
  have hσl : Tendsto (fun x : (EuclideanHalfSpace 1 × (ℝ × ℝ)) × (Z × Z) =>
      ((x.1.2.1, σ x.2.1) : ℝ × Z)) (𝓝 x₀) (𝓝 ((0 : ℝ), σ z)) :=
    ((Continuous.tendsto (by fun_prop) x₀ : Tendsto
      (fun x : (EuclideanHalfSpace 1 × (ℝ × ℝ)) × (Z × Z) => x.1.2.1) (𝓝 x₀) (𝓝 (0 : ℝ)))
      ).prodMk_nhds (hσc.tendsto.comp (Continuous.tendsto (by fun_prop) x₀ : Tendsto
        (fun x : (EuclideanHalfSpace 1 × (ℝ × ℝ)) × (Z × Z) => x.2.1) (𝓝 x₀) (𝓝 z)))
  have hr : Tendsto (fun x : (EuclideanHalfSpace 1 × (ℝ × ℝ)) × (Z × Z) =>
      ((x.1.2.2, x.2.2) : ℝ × Z)) (𝓝 x₀) (𝓝 ((0 : ℝ), σ z)) :=
    (Continuous.tendsto (by fun_prop) x₀)
  filter_upwards [hl.eventually hev, hl.eventually (eventually_comp_unfoldChart hev),
    hl.eventually (eventually_comp_unfoldChart_flipRim hev), hσl.eventually hO,
    hr.eventually hO] with x h1 h2 h3 h4 h5 he
  have hp : (x.1.2.2, x.2.2) = (x.1.2.1, σ x.2.1) := hOi h5 h4 (he.symm.trans h1.1.symm)
  obtain ⟨hs, hz⟩ := Prod.mk.inj hp
  refine ⟨hs.symm, fun h => ?_, fun h => ?_⟩
  · rw [hs, hz]
    exact (h2 h).2.1.symm
  · rw [hs, hz]
    exact (h3 h).2.2.symm

/-- Near the rim of a compact part of the patch the two sides are defined, and the collar of the
rim depends on the point of the patch only through its image in `P`. -/
theorem exists_radius_rimMap [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P]
    [T2Space P] (hA : IsRimSide (J := J) K D ιA β χ ΞA q)
    (hB : IsRimSide (J := J) K D ιB γ (fun p => χ (-p.1, p.2)) ΞB q)
    (hχc : ∀ z, ContinuousAt χ ((0 : ℝ), z)) (hχi : ∀ z, ∃ O ∈ 𝓝 ((0 : ℝ), z), InjOn χ O)
    (hι : Injective ιA) (hinj : InjOn β (offInner J ιA))
    (hover : ∀ z z', q (0, z) = q (0, z') → IsRimOverlap χ ΞA ΞB z z') {Z₀ : Set Z}
    (hZ₀ : IsCompact Z₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ (T : EuclideanHalfSpace 1), halfLineCoord T < r →
      ∀ p ∈ Icc (-r) r ×ˢ Z₀,
        (p.1 ≤ 0 → (T, p) ∈ sideDomain D) ∧ (0 ≤ p.1 → flipRim (T, p) ∈ sideDomain D) ∧
          ∀ p' ∈ Icc (-r) r ×ˢ Z₀, χ p = χ p' →
            rimMap cA cB ιA ιB ΞA ΞB (T, p) = rimMap cA cB ιA ιB ΞA ΞB (T, p') := by
  have hoff : ∀ z, ιA (q (0, z)) ∈ offInner J ιA := fun z ⟨y, hy, he⟩ =>
    hy (hι he ▸ (hA.rim z).1)
  have key : ∀ y ∈ Z₀ ×ˢ Z₀, ∀ᶠ x in
      𝓝 (((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), (0 : ℝ))), y),
      ((x.1.2.1 ≤ 0 → ((x.1.1, (x.1.2.1, x.2.1)) : EuclideanHalfSpace 1 × (ℝ × Z)) ∈
            sideDomain D) ∧
          (0 ≤ x.1.2.1 → flipRim ((x.1.1, (x.1.2.1, x.2.1)) : EuclideanHalfSpace 1 × (ℝ × Z)) ∈
            sideDomain D)) ∧
        (χ (x.1.2.1, x.2.1) = χ (x.1.2.2, x.2.2) → x.1.2.1 = x.1.2.2 ∧
          (x.1.2.1 ≤ 0 → ΞA (unfoldChart (x.1.1, (x.1.2.1, x.2.1))) =
            ΞA (unfoldChart (x.1.1, (x.1.2.2, x.2.2)))) ∧
          (0 ≤ x.1.2.1 → ΞB (unfoldChart (flipRim (x.1.1, (x.1.2.1, x.2.1)))) =
            ΞB (unfoldChart (flipRim (x.1.1, (x.1.2.2, x.2.2)))))) := by
    rintro ⟨z, z'⟩ -
    set x₀ : (EuclideanHalfSpace 1 × (ℝ × ℝ)) × (Z × Z) :=
      ((halfLineMk 0, ((0 : ℝ), (0 : ℝ))), (z, z'))
    have hl : Tendsto (fun x : (EuclideanHalfSpace 1 × (ℝ × ℝ)) × (Z × Z) =>
        ((x.1.1, (x.1.2.1, x.2.1)) : EuclideanHalfSpace 1 × (ℝ × Z))) (𝓝 x₀)
        (𝓝 (halfLineMk 0, ((0 : ℝ), z))) :=
      (Continuous.tendsto (by fun_prop) x₀)
    have hD := hA.isOpen.eventually_mem (hA.mem_zero z)
    have hdom := (hl.eventually (eventually_comp_unfoldChart hD)).and
      (hl.eventually (eventually_comp_unfoldChart_flipRim hD))
    refine Eventually.and (hdom.mono fun x hx =>
      ⟨fun h => ⟨h, hx.1 h⟩, fun h => ⟨neg_nonpos.2 h, hx.2 h⟩⟩) ?_
    by_cases he : χ ((0 : ℝ), z) = χ ((0 : ℝ), z')
    · refine eventually_eq_of_overlap (hχi z') (hover z z' (hι (hinj (hoff z) (hoff z') ?_)))
      rw [(hA.rim z).2, (hA.rim z').2, he]
    · obtain ⟨U, U', hU, hU', hm, hm', hd⟩ := t2_separation he
      have h1 : Tendsto (fun x : (EuclideanHalfSpace 1 × (ℝ × ℝ)) × (Z × Z) =>
          χ (x.1.2.1, x.2.1)) (𝓝 x₀) (𝓝 (χ ((0 : ℝ), z))) :=
        (hχc z).tendsto.comp ((Continuous.tendsto (by fun_prop) x₀ : Tendsto
          (fun x : (EuclideanHalfSpace 1 × (ℝ × ℝ)) × (Z × Z) => ((x.1.2.1, x.2.1) : ℝ × Z))
          (𝓝 x₀) (𝓝 ((0 : ℝ), z))))
      have h2 : Tendsto (fun x : (EuclideanHalfSpace 1 × (ℝ × ℝ)) × (Z × Z) =>
          χ (x.1.2.2, x.2.2)) (𝓝 x₀) (𝓝 (χ ((0 : ℝ), z'))) :=
        (hχc z').tendsto.comp ((Continuous.tendsto (by fun_prop) x₀ : Tendsto
          (fun x : (EuclideanHalfSpace 1 × (ℝ × ℝ)) × (Z × Z) => ((x.1.2.2, x.2.2) : ℝ × Z))
          (𝓝 x₀) (𝓝 ((0 : ℝ), z'))))
      filter_upwards [h1.eventually (hU.mem_nhds hm), h2.eventually (hU'.mem_nhds hm')]
        with x hx hx' h
      exact absurd h (hd.ne_of_mem hx hx')
  have hall := (hZ₀.prod hZ₀).eventually_forall_of_forall_eventually
    (x₀ := ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), (0 : ℝ))))
    (P := fun x y => ((x.2.1 ≤ 0 → ((x.1, (x.2.1, y.1)) : EuclideanHalfSpace 1 × (ℝ × Z)) ∈
            sideDomain D) ∧
          (0 ≤ x.2.1 → flipRim ((x.1, (x.2.1, y.1)) : EuclideanHalfSpace 1 × (ℝ × Z)) ∈
            sideDomain D)) ∧
        (χ (x.2.1, y.1) = χ (x.2.2, y.2) → x.2.1 = x.2.2 ∧
          (x.2.1 ≤ 0 → ΞA (unfoldChart (x.1, (x.2.1, y.1))) =
            ΞA (unfoldChart (x.1, (x.2.2, y.2)))) ∧
          (0 ≤ x.2.1 → ΞB (unfoldChart (flipRim (x.1, (x.2.1, y.1)))) =
            ΞB (unfoldChart (flipRim (x.1, (x.2.2, y.2))))))) key
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hall
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ T, halfLineCoord T < δ → T ∈ U := by
    obtain ⟨u, hu, huo, hu0⟩ := mem_nhds_iff.1 hU
    obtain ⟨δ, hδ, hδu⟩ := exists_halfLineCoord_lt_subset huo hu0
    exact ⟨δ, hδ, fun T hT => hu (hδu T hT)⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun T hT p hp => ?_⟩
  have hball : ∀ {s s' : ℝ}, s ∈ Icc (-min δ (ε / 2)) (min δ (ε / 2)) →
      s' ∈ Icc (-min δ (ε / 2)) (min δ (ε / 2)) → ((s, s') : ℝ × ℝ) ∈ V := by
    intro s s' hs hs'
    apply hεV
    have hm : min δ (ε / 2) < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
      sub_zero, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs'.1], by linarith [hs'.2]⟩
  have hmain : ∀ p' ∈ Icc (-min δ (ε / 2)) (min δ (ε / 2)) ×ˢ Z₀, _ := fun p' hp' =>
    hUV (mk_mem_prod (hδU T (hT.trans_le (min_le_left _ _))) (hball hp.1 hp'.1))
      (p.2, p'.2) ⟨hp.2, hp'.2⟩
  obtain ⟨⟨hdl, hdr⟩, -⟩ := hmain p hp
  refine ⟨hdl, hdr, fun p' hp' he => ?_⟩
  obtain ⟨hs, hl, hr⟩ := (hmain p' hp').2 he
  rcases le_total p.1 0 with h | h
  · rw [rimMap_of_nonpos h, rimMap_of_nonpos (r := (T, p')) (show p'.1 ≤ 0 from hs.symm.trans_le h)]
    exact congrArg (GluedSpace.inl _ _ ∘ cA) (hl h)
  · obtain ⟨hdl', hdr'⟩ := (hUV (mk_mem_prod (hδU T (hT.trans_le (min_le_left _ _)))
      (hball hp'.1 hp'.1)) (p'.2, p'.2) ⟨hp'.2, hp'.2⟩).1
    rw [rimMap_of_nonneg hA hB (r := (T, p)) h (fun h0 => hdl h0.le) (hdr h),
      rimMap_of_nonneg hA hB (r := (T, p')) (show (0 : ℝ) ≤ p'.1 from h.trans_eq hs)
        (fun h0 => hdl' h0.le) (hdr' (show (0 : ℝ) ≤ p'.1 from h.trans_eq hs))]
    exact congrArg (GluedSpace.inr _ _ ∘ cB) (hr h)

variable [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A]
  [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]

/-- At the rim the collar is a local embedding. -/
theorem exists_openPartialHomeomorph_rimMap (hA : IsRimSide (J := J) K D ιA β χ ΞA q)
    (hB : IsRimSide (J := J) K D ιB γ (fun p => χ (-p.1, p.2)) ΞB q)
    (hcA : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cA) (hiA : Injective cA)
    (hcB : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cB) (hiB : Injective cB)
    (hιA : Injective ιA) (hιB : Injective ιB) (z : Z) :
    ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 1 × (ℝ × Z))
        (Seam (pieceSide cA ιA) (pieceSide cB ιB)),
      (halfLineMk 0, ((0 : ℝ), z)) ∈ e.source ∧
        ∀ r ∈ e.source, e r = rimMap cA cB ιA ιB ΞA ΞB r := by
  obtain ⟨OA, hOA, hOAi⟩ := hA.injOn z
  obtain ⟨OB, hOB, hOBi⟩ := hB.injOn z
  have hD := hA.isOpen.eventually_mem (hA.mem_zero z)
  obtain ⟨U, hU, hUo, hUz⟩ := eventually_nhds_iff.1
    ((eventually_comp_unfoldChart (hD.and hOA)).and
      (eventually_comp_unfoldChart_flipRim (hD.and hOB)))
  have hsdA : ∀ r ∈ U ∩ {r | r.2.1 ≤ 0}, r ∈ sideDomain D := fun r hr =>
    ⟨hr.2, ((hU r hr.1).1 hr.2).1⟩
  have hsdB : ∀ r ∈ U ∩ {r : EuclideanHalfSpace 1 × (ℝ × Z) | 0 ≤ r.2.1},
      flipRim r ∈ sideDomain D := fun r hr =>
    ⟨neg_nonpos.2 (show (0 : ℝ) ≤ r.2.1 from hr.2), ((hU r hr.1).2 hr.2).1⟩
  refine exists_openPartialHomeomorph_of_sides (a := pieceEnd (pieceSide cA ιA))
    (b := pieceEnd (pieceSide cB ιB)) (fun y y' h => hιA (Prod.mk.inj (hiA h)).2)
    (fun y y' h => hιB (Prod.mk.inj (hiB h)).2) hUo
    (L := {r : EuclideanHalfSpace 1 × (ℝ × Z) | r.2.1 ≤ 0})
    (R := {r : EuclideanHalfSpace 1 × (ℝ × Z) | 0 ≤ r.2.1})
    (isClosed_le (continuous_fst.comp continuous_snd) continuous_const)
    (isClosed_le continuous_const (continuous_fst.comp continuous_snd))
    (fun r _ => (le_total r.2.1 0).imp id id) (gA := sideMap cA ΞA)
    (gB := fun r => sideMap cB ΞB (flipRim r)) (fun r hr => rimMap_of_nonpos hr.2)
    (fun r hr => rimMap_of_nonneg hA hB hr.2 (fun h => hsdA r ⟨hr.1, h.le⟩) (hsdB r hr))
    ((continuousOn_sideMap hA hcA).mono hsdA)
    ((continuousOn_sideMap hB hcB).comp continuous_flipRim.continuousOn hsdB) ?_ ?_ ?_ ?_ ?_ ?_
    hUz
  · intro r hr r' hr' he
    rw [← foldChart_unfoldChart hr.2, ← foldChart_unfoldChart hr'.2,
      hOAi ((hU r hr.1).1 hr.2).2 ((hU r' hr'.1).1 hr'.2).2 (hiA he)]
  · intro r hr r' hr' he
    rw [← flipRim_flipRim r, ← flipRim_flipRim r', ← foldChart_unfoldChart (hsdB r hr).1,
      ← foldChart_unfoldChart (hsdB r' hr').1,
      hOBi ((hU r hr.1).2 hr.2).2 ((hU r' hr'.1).2 hr'.2).2 (hiB he)]
  · intro O hO hOo
    have he : sideMap cA ΞA '' (O ∩ {r | r.2.1 ≤ 0}) =
        sideMap cA ΞA '' (O ∩ sideDomain D) :=
      congrArg _ (Subset.antisymm (fun r hr => ⟨hr.1, hsdA r ⟨hO hr.1, hr.2⟩⟩)
        fun r hr => ⟨hr.1, hr.2.1⟩)
    exact he ▸ isOpen_image_sideMap hA hcA hOo
  · intro O hO hOo
    have he : (fun r => sideMap cB ΞB (flipRim r)) '' (O ∩ {r | 0 ≤ r.2.1}) =
        sideMap cB ΞB '' (flipRim ⁻¹' O ∩ sideDomain D) := by
      ext b
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨flipRim r, ⟨show flipRim (flipRim r) ∈ O by rw [flipRim_flipRim]; exact hr.1,
          hsdB r ⟨hO hr.1, hr.2⟩⟩, rfl⟩
      · rintro ⟨r, ⟨hrO, hr⟩, rfl⟩
        exact ⟨flipRim r, ⟨hrO, neg_nonneg.2 hr.1⟩, by simp⟩
    exact he ▸ isOpen_image_sideMap hB hcB (hOo.preimage continuous_flipRim)
  · intro r hr
    exact (sideMap_mem_range_iff hA hiA (hsdA r hr)).trans
      ⟨fun h => show (0 : ℝ) ≤ r.2.1 from h.ge, fun h => le_antisymm hr.2 h⟩
  · intro r hr
    exact (sideMap_mem_range_iff hB hiB (hsdB r hr)).trans
      ⟨fun h => show r.2.1 ≤ (0 : ℝ) from (neg_eq_zero.1 h).le,
        fun h => neg_eq_zero.2 (le_antisymm h hr.2)⟩

end BordismPresentation.Signature

end
