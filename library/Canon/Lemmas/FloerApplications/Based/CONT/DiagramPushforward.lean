/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.Moves
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward

/-!
# The image of a based diagram

The results of
`Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

namespace BasedDiagram

variable (D : BasedDiagram) {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
  (hh : IsOrientationPreservingOn h univ)

omit [RiemannSurface T] [Nonempty T] in
/-- The complement of the image circles is the image of the complement. -/
theorem compl_iUnion_range_comp {n : ℕ} (c : Fin n → Circle → D.Surface) :
    (⋃ i, range (h ∘ c i))ᶜ = h '' (⋃ i, range (c i))ᶜ := by
  rw [image_compl_eq (f := h) h.bijective, image_iUnion]
  simp only [range_comp]

omit [RiemannSurface T] [Nonempty T] in
/-- One basepoint in every component of the complement of the image circles. -/
theorem existsUnique_pushforward {n : ℕ} {c : Fin n → Circle → D.Surface}
    (hc : ∀ p ∉ ⋃ i, range (c i),
      ∃! m, D.w m ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p)
    (q : T) (hq : q ∉ ⋃ i, range (h ∘ c i)) :
    ∃! m, (h ∘ D.w) m ∈ connectedComponentIn (⋃ i, range (h ∘ c i))ᶜ q := by
  have hq' : q ∈ (⋃ i, range (h ∘ c i))ᶜ := hq
  rw [D.compl_iUnion_range_comp h] at hq' ⊢
  obtain ⟨x, hx, rfl⟩ := hq'
  rw [← BordismB.image_connectedComponentIn_of_isEmbedding (Φ := ⇑h)
    h.toHomeomorph.isEmbedding (by rfl)]
  simpa only [comp_apply, (show Injective ⇑h from h.injective).mem_set_image] using hc x hx

/-- The image of a based diagram under an orientation preserving diffeomorphism. -/
abbrev pushforward (hh : IsOrientationPreservingOn h univ) : BasedDiagram where
  genus := D.genus
  k := D.k
  d := D.d
  d_pos := D.d_pos
  Surface := T
  isOfType := D.isOfType.of_homeomorph h.toHomeomorph
  lower i := h ∘ D.lower i
  upper j := h ∘ D.upper j
  w := h ∘ D.w
  lower_isSmoothEmbedding i :=
    isSmoothEmbedding_comp_surfaceDiffeomorph h (D.lower_isSmoothEmbedding i)
  upper_isSmoothEmbedding j :=
    isSmoothEmbedding_comp_surfaceDiffeomorph h (D.upper_isSmoothEmbedding j)
  lower_disjoint i i' hne := by
    simpa only [range_comp] using
      (disjoint_image_iff (f := ⇑h) h.injective).2 (D.lower_disjoint hne)
  upper_disjoint j j' hne := by
    simpa only [range_comp] using
      (disjoint_image_iff (f := ⇑h) h.injective).2 (D.upper_disjoint hne)
  transverse i j s t e := by
    have e' : D.lower i s = D.upper j t := h.injective e
    have hd : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h := h.mdifferentiable (by simp)
    have hLp : ∀ (p : D.Surface) (_ : p = D.lower i s),
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (D.lower i s) := by
      rintro p rfl
      rfl
    rw [velocity_comp hd (D.lower_isSmoothEmbedding i).contMDiff,
      velocity_comp hd (D.upper_isSmoothEmbedding j).contMDiff]
    show ((starRingEnd ℂ) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (D.lower i s))
        (velocity (D.lower i) s)) *
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (D.upper j t))
        (velocity (D.upper j) t)).im ≠ 0
    rw [hLp _ e'.symm, im_conj_map_mul]
    exact mul_ne_zero (hh _ (mem_univ _)).ne' (D.transverse i j s t e')
  w_injective := h.injective.comp D.w_injective
  w_notMem m := by
    simp only [range_comp, ← image_iUnion, ← image_union, comp_apply,
      (show Injective ⇑h from h.injective).mem_set_image]
    exact D.w_notMem m
  lower_component p hp := D.existsUnique_pushforward h D.lower_component p hp
  upper_component p hp := D.existsUnique_pushforward h D.upper_component p hp

/-- The image of an admissible diagram is admissible. -/
theorem isAdmissible_pushforward (hD : D.IsAdmissible) : (D.pushforward h hh).IsAdmissible := by
  have h1 := Manifold3.IsAdmissibleDiagram.image (f := ⇑h) h.toHomeomorph.isEmbedding hD
  rwa [image_univ, EquivLike.range_eq_univ, ← range_comp] at h1

/-- Data for nearly symmetric structures have images: the image marked points and open set, and
the metric with the same area form. -/
theorem exists_pushforward_data (A : AnalyticData D) :
    ∃ A' : AnalyticData (D.pushforward h hh), A'.marked = h '' A.marked ∧
      A'.nearDiagonal = SymmetricProductSpace.map h '' A.nearDiagonal ∧
      ∀ (x : D.Surface) (v w : ℂ),
        A'.metric.inner (h x) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x v))
            (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x w) =
          A.metric.inner x (Complex.I * v) w := by
  obtain ⟨J, ⟨hBfin, hBoff, hVo, hVd, hVB, hVT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have hinv : ∀ (x : D.Surface) (v : ℂ), (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm (h x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x v)) = v := fun x u =>
    congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x => L u)
      ((h.toOpenPartialHomeomorph_mdifferentiable (by simp)).symm_comp_deriv (x := x) (mem_univ _))
  have hdet : ∀ q : T, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm q : ℂ →L[ℝ] ℂ).det := by
    intro q
    obtain ⟨x, rfl⟩ := h.surjective q
    set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm (h x)
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x
    have h1 : M.toLinearMap.comp L.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => hinv x v
    have h2 := congrArg LinearMap.det h1
    rw [LinearMap.det_comp, LinearMap.det_id] at h2
    exact pos_of_mul_pos_left (a := M.det) (b := L.det) (h2 ▸ one_pos) (hh x (mem_univ _)).le
  obtain ⟨g', hg'I, hg'⟩ := Beltrami.exists_hermitianMetric_sameArea h.symm.contMDiff hdet
    A.metric hg
  have hmap : ∀ p : Fin D.d → D.Surface, SymmetricProductSpace.map h (SymmetricProductSpace.mk p) =
      SymmetricProductSpace.mk fun k => h (p k) := fun p => SymmetricProductSpace.map_mk h p
  have hinj : Injective (SymmetricProductSpace.map h :
      SymmetricProductSpace D.Surface D.d → SymmetricProductSpace T D.d) :=
    LeftInverse.injective (g := SymmetricProductSpace.map h.symm) fun s => by
      rw [SymmetricProductSpace.map_map]
      exact (SymmetricProductSpace.map_congr fun x _ => h.symm_apply_apply x).trans
        (SymmetricProductSpace.map_id' s)
  have htorus : ∀ c : Fin D.d → Circle → D.Surface,
      torus (range ∘ fun i => h ∘ c i) = SymmetricProductSpace.map h '' torus (range ∘ c) := by
    intro c
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨SymmetricProductSpace.mk fun k => h.symm (p k), ⟨_, fun k => ?_, rfl⟩, ?_⟩
      · obtain ⟨s, hs⟩ := hp k
        exact ⟨s, by rw [← hs]; exact (h.symm_apply_apply _).symm⟩
      · rw [hmap]
        simp
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨fun k => h (p k), fun k => ?_, (hmap p).symm⟩
      obtain ⟨s, hs⟩ := hp k
      exact ⟨s, congrArg h hs⟩
  have hcurves : (⋃ k, range (h ∘ D.lower k) ∪ range (h ∘ D.upper k)) =
      h '' ⋃ k, range (D.lower k) ∪ range (D.upper k) := by
    simp only [range_comp, ← image_union, ← image_iUnion]
  have hdata : IsNearlySymmetric.Data SymmetricProductSpace.mk
      (range ∘ fun i => h ∘ D.lower i) (range ∘ fun i => h ∘ D.upper i) (h '' A.marked)
      (SymmetricProductSpace.map h '' A.nearDiagonal) g' := by
    refine ⟨hBfin.image h, ?_, ?_, ?_, ?_, ?_, hg'I⟩
    · show Disjoint (h '' A.marked) (⋃ k, range (h ∘ D.lower k) ∪ range (h ∘ D.upper k))
      rw [hcurves, disjoint_image_iff (f := ⇑h) h.injective]
      exact hBoff
    · have hcont : Continuous (SymmetricProductSpace.map h.symm :
          SymmetricProductSpace T D.d → SymmetricProductSpace D.Surface D.d) := by
        refine SymmetricProductSpace.isQuotientMap_mk.continuous_iff.2 ?_
        exact (SymmetricProductSpace.mk.continuous.comp (continuous_pi fun k =>
          h.symm.continuous.comp (continuous_apply k))).congr
            fun p => (SymmetricProductSpace.map_mk h.symm p).symm
      rw [show SymmetricProductSpace.map h '' A.nearDiagonal =
          SymmetricProductSpace.map h.symm ⁻¹' A.nearDiagonal from
        congrFun (image_eq_preimage_of_inverse
          (fun s => by
            rw [SymmetricProductSpace.map_map]
            exact (SymmetricProductSpace.map_congr fun x _ => h.symm_apply_apply x).trans
              (SymmetricProductSpace.map_id' s))
          fun s => by
            rw [SymmetricProductSpace.map_map]
            exact (SymmetricProductSpace.map_congr fun x _ => h.apply_symm_apply x).trans
              (SymmetricProductSpace.map_id' s)) _]
      exact hVo.preimage hcont
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hVd ⟨fun k => h.symm (p k), fun hi => hp fun a b e =>
        hi (congrArg h.symm e), rfl⟩, by rw [hmap]; simp⟩
    · rintro _ ⟨p, ⟨k, q, hq, hqk⟩, rfl⟩
      exact ⟨_, hVB ⟨fun k => h.symm (p k), ⟨k, show h.symm (p k) ∈ A.marked by rwa [← hqk,
        h.symm_apply_apply]⟩, rfl⟩,
        by rw [hmap]; simp⟩
    · show Disjoint _ (torus (range ∘ fun i => h ∘ D.lower i) ∪
        torus (range ∘ fun i => h ∘ D.upper i))
      rw [htorus, htorus, ← image_union, disjoint_image_iff hinj]
      exact hVT
  refine ⟨{ marked := h '' A.marked
            nearDiagonal := SymmetricProductSpace.map h '' A.nearDiagonal
            metric := g'
            isData := hdata
            meetsEveryRegion := fun q hq => ?_
            disjoint_closure := ?_
            w_mem := fun m => mem_image_of_mem h (A.w_mem m) }, rfl, rfl, fun x v w => ?_⟩
  · obtain ⟨x, rfl⟩ := h.surjective q
    change h x ∉ ⋃ k, range (h ∘ D.lower k) ∪ range (h ∘ D.upper k) at hq
    rw [hcurves, (show Injective ⇑h from h.injective).mem_set_image] at hq
    obtain ⟨z, hz, hzx⟩ := A.meetsEveryRegion x hq
    refine ⟨h z, mem_image_of_mem h hz, ?_⟩
    show h z ∈ connectedComponentIn (⋃ k, range (h ∘ D.lower k) ∪ range (h ∘ D.upper k))ᶜ (h x)
    rw [hcurves, ← image_compl_eq (f := ⇑h) h.bijective,
      ← BordismB.image_connectedComponentIn_of_isEmbedding (Φ := ⇑h)
        h.toHomeomorph.isEmbedding (by rfl)]
    exact mem_image_of_mem h hzx
  · show Disjoint _ (torus (range ∘ fun i => h ∘ D.lower i) ∪
      torus (range ∘ fun i => h ∘ D.upper i))
    have hcl : IsClosedMap (SymmetricProductSpace.map h :
        SymmetricProductSpace D.Surface D.d → SymmetricProductSpace T D.d) := by
      have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
        SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
      refine Continuous.isClosedMap (SymmetricProductSpace.isQuotientMap_mk.continuous_iff.2 ?_)
      exact (SymmetricProductSpace.mk.continuous.comp (continuous_pi fun k =>
        h.continuous.comp (continuous_apply k))).congr
          fun p => (SymmetricProductSpace.map_mk h p).symm
    rw [htorus, htorus, ← image_union]
    exact ((disjoint_image_iff hinj).2 A.disjoint_closure).mono_left
      (closure_minimal (image_mono subset_closure) (hcl _ isClosed_closure))
  · have key : ∀ (x' : D.Surface) (_ : x' = x) (p q : ℂ),
        A.metric.inner x' p q = A.metric.inner x p q := by
      rintro x' rfl p q
      rfl
    refine (hg' (h x) _ _).trans ((key _ (h.symm_apply_apply x) _ _).trans ?_)
    rw [hinv, hinv]

end BasedDiagram

end FarFloer.Based
