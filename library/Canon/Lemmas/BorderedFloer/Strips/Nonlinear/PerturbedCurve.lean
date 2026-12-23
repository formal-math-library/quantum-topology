/-
Late terms of a perturbation are curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedLabels
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedAvoids
import Canon.Lemmas.BorderedFloer.CurveProjection

/-!
# Late terms of a perturbation are embedded curves

With the adapted structure of its deformed source a late term of a perturbation is an embedded
curve with the same asymptotic generators, for given sets of chords at its punctures at east
infinity, if near these it separates the points and meets no arc twice at one height.

## Main results

* `BorderedFloer.Strips.IsPerturbation.eventually_isCurve`: the curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface StripCover

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X]

/-- A chord only sees the boundary of a structure of the source. -/
theorem hasChord_congr {C C' : ChartedSpace (EuclideanHalfSpace 2) X}
    (h : ∀ q, q ∈ @ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ 2) X _ C ↔
      q ∈ @ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ 2) X _ C')
    {u : X → H.Surface} {q : X} {c : Fin (4 * k) × Fin (4 * k)}
    (hc : @AnalyticBorderedDiagram.HasChord k Z H X _ C u q c) :
    @AnalyticBorderedDiagram.HasChord k Z H X _ C' u q c := by
  obtain ⟨hlt, N, hN, θ, hθc, hθ, hends⟩ := hc
  refine ⟨hlt, N, hN, θ, hθc, hθ, fun N' hN' a ha => ?_⟩
  obtain ⟨r, ⟨⟨hr, hrb⟩, hrq⟩, hra⟩ := hends N' hN' a ha
  exact ⟨r, ⟨⟨hr, (h r).1 hrb⟩, hrq⟩, hra⟩

namespace IsPerturbation

variable {C₀ C : ChartedSpace (EuclideanHalfSpace 2) X} [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {E' : ℕ → Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hU : IsPerturbation H D V P₀ u Pm Pp E' P b U)
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
include hU hR

/-- Over a regular deformed source a map with the properties is open over the regions, so if it
misses the middle of the ray of the basepoint it avoids its region. -/
theorem avoids_of_ne {n : ℕ} (hreg : D.IsRegular (b n))
    (hC : IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)))
    (hvC : @IsStripMap X _ C (@DeformationData.deform X _ cs v ι κ _ D (b n)) Pm Pp)
    (hne : ∀ q, U n q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) (q : X) :
    U n q ∉ H.baseRegion := by
  have := hR.source.1
  have hsurf : @BorderedRiemannSurface X _ C := @IsAdapted.surface X _ C cs _ hC
  have hiff := fun r => @IsAdapted.mem_boundary_iff X _ C cs inferInstance _ hC r
  have hopen : ∀ p, U n p ∉ H.alphaSet ∪ H.betaSet → range (U n) ∈ 𝓝 (U n p) := fun p hp =>
    @range_mem_nhds_of_notMem k Z H X _ C hsurf (fun r => D.deform (b n) r) (P n) (U n)
      (hU.continuous n)
      (fun e' he' =>
        { path := (hU.split.2.2 n).1
          positive := fun t ht a w hw => ((hU.split.2.2 n).2 t ht).1 a w hw
          isOpen := (isOpen_lt continuous_const Complex.continuous_im).inter
            (@isOpen_preimage_target X _ e')
          smooth := fun z hz => ((hU.solvesAt n _).contMDiffAt_adapted hC he' hz.1
            hz.2).contMDiffWithinAt
          holomorphic := @IsAdapted.holomorphic X _ C cs _ hC e' he'
          strip := fun z hz => @IsStripMap.re_mem_Ioo X _ C _ _ _ hvC hsurf _ fun h =>
            hz.1.ne' (by
              have h1 := (@coord_im_eq_zero_iff X _ C _ _ he' _
                (param_mem_source e' ⟨hz.1.le, hz.2⟩)).2 h
              rwa [coord_param e' ⟨hz.1.le, hz.2⟩] at h1)
          equation := fun z hz =>
            (hU.solvesAt n _).equation_adapted hR.isStripMap hreg hC he' hz.1 hz.2 })
      (fun r hr => hU.toIsPerturbationFamily.mem_curves_of_mem_boundary hR ((hiff r).1 hr))
      (fun r => (hR.isStripMap.meets r).imp fun r' hr' =>
        ⟨hr'.1, (hiff r').2 (hR.isStripMap.subset_boundary (.inl hr'.2))⟩) p hp
  exact notMem_baseRegion_of_open (hU.continuous n) hopen hne q

omit hU [Fintype ι] in
/-- A map to the strip in one structure adapted to it is one in every such structure. -/
theorem isStripMap_of_adapted {n : ℕ}
    (hC : IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)))
    (hC₀ : IsAdapted C₀ (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)))
    (hv₀ : @IsStripMap X _ C₀ (@DeformationData.deform X _ cs v ι κ _ D (b n)) Pm Pp) :
    @IsStripMap X _ C (@DeformationData.deform X _ cs v ι κ _ D (b n)) Pm Pp :=
  have hiff := fun r => @IsAdapted.mem_boundary_iff X _ C cs inferInstance _ hC r
  have hiff₀ := fun r => @IsAdapted.mem_boundary_iff X _ C₀ cs inferInstance _ hC₀ r
  @IsStripMap.mk X _ C _ Pm Pp hR.isStripMap.finite
    (fun r hr => (hiff r).2 (hR.isStripMap.subset_boundary hr)) hR.isStripMap.disjoint
    (@IsStripMap.continuousOn X _ C₀ _ _ _ hv₀) (@IsAdapted.holomorphic X _ C cs _ hC)
    (@IsStripMap.strip X _ C₀ _ _ _ hv₀)
    (fun r hr => @IsStripMap.boundary X _ C₀ _ _ _ hv₀ r ((hiff₀ r).2 ((hiff r).1 hr)))
    (@IsStripMap.tendsto_bot X _ C₀ _ _ _ hv₀) (@IsStripMap.tendsto_top X _ C₀ _ _ _ hv₀)
    hR.isStripMap.meets

/-- The facts on one term that make it a curve. -/
theorem isCurve_of_facts {n : ℕ} (hreg : D.IsRegular (b n))
    (hC : IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)))
    (hvC : @IsStripMap X _ C (@DeformationData.deform X _ cs v ι κ _ D (b n)) Pm Pp)
    (hinj : InjOn (fun q => (U n q, D.deform (b n) q)) (Pm ∪ Pp ∪ E' n)ᶜ)
    (hmn : ∀ t : ℝ,
      (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ D.deform (b n) q = t * Complex.I ∧
        U n q ∈ range (H.beta j)) ∧
      (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ D.deform (b n) q = 1 + t * Complex.I ∧
        U n q ∈ range (H.alpha i)) ∧
      ∀ i, {q | q ∉ Pm ∪ Pp ∪ E' n ∧ D.deform (b n) q = 1 + t * Complex.I ∧
        U n q ∈ range (H.arc i)}.Subsingleton)
    (himm : ∀ e' ∈ C.atlas, ∀ z : ℂ, 0 < z.im → ofComplex z ∈ e'.target →
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U n ∘ param e') z (1 : ℂ) : ℂ) ≠ 0 ∨
        deriv (fun a => @DeformationData.deform X _ cs v ι κ _ D (b n) (param e' a)) z ≠ 0)
    (hmid : ∀ q, U n q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) (hne : ∀ ρ ∈ ρs', ρ.Nonempty)
    (hch : ∃ (t : Fin ρs'.length → ℝ)
      (lab : E' n → Fin ρs'.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs'[(l.1 : ℕ)]} ∧
        ∀ q : E' n, D.deform (b n) q = 1 + t (lab q).1 * Complex.I ∧
          H.HasChord (U n) q (lab q).2) :
    @AnalyticBorderedDiagram.IsEmbeddedCurve k Z H X _ C (P n) x y ρs' Pm Pp (E' n) (U n)
      (@DeformationData.deform X _ cs v ι κ _ D (b n)) := by
  have := hR.source.1
  have hiff := fun r => @IsAdapted.mem_boundary_iff X _ C cs inferInstance _ hC r
  have hsurf : @BorderedRiemannSurface X _ C := @IsAdapted.surface X _ C cs _ hC
  obtain ⟨t, lab, ht, hlab, hchn⟩ := hch
  have hfin : (E' n).Finite :=
    @Set.toFinite X (E' n) (Finite.of_injective lab (injOn_univ.1 hlab.injOn))
  have hdis : Disjoint (Pm ∪ Pp) (E' n) := disjoint_left.2 fun r hr hE => by
    have h1 := (hU.eq_puncture_iff n r).2 hE
    rw [hU.eq_of_puncture n hr] at h1
    exact disjoint_left.1 hR.punctures.2.2.2 hr ((hR.eq_puncture_iff r).1 h1)
  refine @AnalyticBorderedDiagram.IsEmbeddedCurve.mk k Z H X _ C (P n) x y ρs' Pm Pp (E' n) (U n) _
    ⟨inferInstance, hsurf⟩ ⟨hR.isStripMap.finite.union hfin, ?_, hR.punctures.2.2.1, hdis⟩
    ⟨hU.continuous n, @IsStripMap.continuousOn X _ C _ _ _ hvC⟩ ?_
    (@IsStripMap.strip X _ C _ _ _ hvC) ?_ (hU.eq_puncture_iff n)
    ⟨@IsStripMap.tendsto_bot X _ C _ _ _ hvC, @IsStripMap.tendsto_top X _ C _ _ _ hvC⟩ ?_ ?_ hmn
    (hU.avoids_of_ne hR hreg hC hvC hmid) hinj hne
    ⟨t, lab, ht, hlab, fun q => ⟨(hchn q).1, hasChord_congr (fun r => (hiff r).symm) (hchn q).2⟩⟩
  · rintro r (hr | hr)
    exacts [(hiff r).2 (hR.isStripMap.subset_boundary hr), (hiff r).2 (hU.subset_boundary n hr)]
  · intro e' he'
    exact ⟨fun z hz => ((hU.solvesAt n _).contMDiffAt_adapted hC he' hz.1 hz.2).contMDiffWithinAt,
      @IsAdapted.holomorphic X _ C cs _ hC e' he', fun z hz =>
        ⟨(hU.solvesAt n _).equation_adapted hR.isStripMap hreg hC he' hz.1 hz.2,
          himm e' he' z hz.1 hz.2⟩⟩
  · intro r hr
    have hb := (hiff r).1 hr.1
    rw [D.deform_of_mem_boundary (b n) hb, re_heightShift]
    exact hU.boundary n r ⟨hb, hr.2⟩
  · exact ⟨⟨hR.asymptotic.1.1.congr fun r hr => (hU.eq_of_puncture n (.inl hr)).symm,
        (image_congr fun r hr => hU.eq_of_puncture n (.inl hr)).trans hR.asymptotic.1.2⟩,
      hR.asymptotic.2.1.congr fun r hr => (hU.eq_of_puncture n (.inr hr)).symm,
      (image_congr fun r hr => hU.eq_of_puncture n (.inr hr)).trans hR.asymptotic.2.2⟩
  · obtain ⟨d, hd, -, -, -, B, hB, hBd⟩ :=
      @IsStripMap.exists_degree X _ C _ _ _ hvC hsurf inferInstance
    have hg : d = H.genus := by
      rw [← hd, ← CurveProjection.ncard_generator x, ← hR.asymptotic.1.2,
        hR.asymptotic.1.1.ncard_image]
    exact ⟨hR.isStripMap.meets, B, hB, fun w hw hwB => hg ▸ hBd w (Ioo_subset_Icc_self hw) hwB⟩

/-- **Late terms are curves.** In adapted structures of the deformed sources they are embedded
curves with the chords `ρs'`, if near two punctures at east infinity of one height they separate
the points, near such a puncture and a point of its height they meet no arc twice at one height,
and their punctures carry these chords. -/
theorem eventually_isCurve
    (hsep : ∀ q ∈ E, ∀ q' ∈ E, q ≠ q' → v q = v q' →
      ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E' a.1 → a.2.2 ∉ E' a.1 →
        D.deform (b a.1) a.2.1 = D.deform (b a.1) a.2.2 → U a.1 a.2.1 ≠ U a.1 a.2.2)
    (hmono : ∀ i, ∀ q ∈ E, ∀ q', q' ∉ Pm ∪ Pp → q ≠ q' → v q = v q' →
      ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E' a.1 → a.2.2 ∉ E' a.1 →
        (v a.2.1).re = 1 → D.deform (b a.1) a.2.1 = D.deform (b a.1) a.2.2 →
          U a.1 a.2.1 ∈ range (H.arc i) → U a.1 a.2.2 ∉ range (H.arc i))
    (hne : ∀ ρ ∈ ρs', ρ.Nonempty)
    (hchords : ∀ᶠ n in atTop, ∃ (t : Fin ρs'.length → ℝ)
      (lab : E' n → Fin ρs'.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs'[(l.1 : ℕ)]} ∧
        ∀ q : E' n, D.deform (b n) q = 1 + t (lab q).1 * Complex.I ∧
          H.HasChord (U n) q (lab q).2) :
    ∀ᶠ n in atTop, ∀ C : ChartedSpace (EuclideanHalfSpace 2) X,
      IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)) →
      @AnalyticBorderedDiagram.IsEmbeddedCurve k Z H X _ C (P n) x y ρs' Pm Pp (E' n) (U n)
        (@DeformationData.deform X _ cs v ι κ _ D (b n)) := by
  have hsol : ∀ᶠ n in atTop, ∀ q, SolvesAt H D (P n) (b n) (U n) q := .of_forall hU.solvesAt
  have hd : ∀ᶠ n in atTop, ∀ q ∈ D.inner, SolvesAt H D (P n) (b n) (U n) q :=
    hsol.mono fun n h q _ => h q
  filter_upwards [hU.tendsto_param.eventually (D.eventually_exists_adapted hR.isStripMap),
    hU.tendsto_param.eventually D.eventually_regular, hchords, hU.eventually_injOn hR hd hsep,
    hU.eventually_monotone hR hd hmono, hU.eventually_immersed hR hd, hU.eventually_ne_middle hR,
    hsol] with n hn hreg hch hinj hmn himm hmid hsoln C hC
  have hvC : @IsStripMap X _ C (@DeformationData.deform X _ cs v ι κ _ D (b n)) Pm Pp :=
    hn.elim fun C₀ h => @isStripMap_of_adapted k Z H X _ C₀ C cs _ v ι κ _ D u Pm Pp E b x y ρs
      hR n hC h.1 h.2
  exact @isCurve_of_facts k Z H X _ C cs _ v ι κ _ _ D V P₀ u Pm Pp E E' P b U x y ρs ρs' hU hR n
    hreg hC hvC hinj hmn
    (fun e' he' z hz ht => himm C hC hvC e' he' z hz ht (hsoln _)) hmid hne hch

end IsPerturbation

end BorderedFloer.Strips
