/-
Curves and counts along an identification of bordered diagrams.
-/
import Canon.BorderedFloer.Invariants
import Canon.Lemmas.BorderedFloer.EmbeddedCurve
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.Invariance.DiagramEquiv.Basic
import Canon.Lemmas.FloerAnalysis.CONT.Family.DomainTransport
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.RiemannSurface.Bordered

/-!
# Counts along an identification

An identification of diagrams composed with the surface projection carries the curves of a
structure to those of the structure that it intertwines with it, with the same index and the same
chords.  So the counts are equal and the type A modules are literally the same.

## Main results

* `BorderedFloer.DiagramEquiv.isCurve`: curves are carried to curves.
* `BorderedFloer.DiagramEquiv.curveCount_eq`: the counts are equal.
* `BorderedFloer.DiagramEquiv.isTypeAModule`: so are the type A modules.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.DiagramEquiv

open AnalyticBorderedDiagram ModuliTransport

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  (e : DiagramEquiv H H') {J : H.StructureFamily} {J' : H'.StructureFamily}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The composite is continuous. -/
theorem continuous_comp (hu : Continuous u) : Continuous (e.map ∘ u) :=
  e.map.contMDiff.continuous.comp hu

/-- The chords are carried along. -/
theorem hasChord (hu : Continuous u) {q : X} (hq : u q = H.puncture)
    {c : Fin (4 * k) × Fin (4 * k)} (h : H.HasChord u q c) : H'.HasChord (e.map ∘ u) q c := by
  obtain ⟨hlt, U, hU, θ, hθc, hθ, hends⟩ := h
  have hsrc : u ⁻¹' H.endChart.source ∈ 𝓝 q :=
    hu.continuousAt.preimage_mem_nhds
      (H.endChart.open_source.mem_nhds (hq ▸ H.endChart_spec.1))
  refine ⟨hlt, U, hU, θ, hθc, fun r hr => ?_, fun U' hU' a ha => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hθ r hr
    refine ⟨e.map_mem_source_iff.2 h1, ?_, e.angle_eq ▸ h3⟩
    simp only [Function.comp_apply, e.chart_eq _ h1]
    exact h2
  · rw [e.angle_eq]
    exact hends U' hU' a ha

/-- **Curves are carried to curves.** -/
theorem isCurve (hJ : Intertwines e.map J J') (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) :
    H'.IsEmbeddedCurve J' (e.generatorEquiv x) (e.generatorEquiv y) ρs Pm Pp E (e.map ∘ u) v where
  source := h.source
  punctures := h.punctures
  continuous := ⟨e.continuous_comp h.continuous.1, h.continuous.2⟩
  holomorphic c hc := by
    intro s U W
    obtain ⟨hsm, hW, heq⟩ := h.holomorphic c hc
    refine ⟨e.map.contMDiff.comp_contMDiffOn hsm, hW, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := heq z hz
    have hso : IsOpen s := (isOpen_lt continuous_const Complex.continuous_im).inter
      (c.open_target.preimage EuclideanHalfSpace.continuous_ofComplex)
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ c.symm ∘ EuclideanHalfSpace.ofComplex) z :=
      (hsm.contMDiffAt (hso.mem_nhds hz)).mdifferentiableAt (by simp)
    have hU : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z = _ :=
      mfderiv_comp z (g := e.map) (f := u ∘ c.symm ∘ EuclideanHalfSpace.ofComplex)
        (e.map.mdifferentiable (by simp) _) hd
    rw [hU]
    refine ⟨?_, h2.imp_left fun hne h0 => hne ?_⟩
    · exact (congrArg _ h1).trans (hJ _ _ _)
    · exact mfderiv_injective e.map _ (h0.trans (map_zero _).symm)
  strip := h.strip
  boundary q hq := (h.boundary q hq).imp (And.imp_right e.map_mem_alphaSet_iff.2)
    (And.imp_right e.map_mem_betaSet_iff.2)
  eq_puncture_iff q := by
    rw [← h.eq_puncture_iff, Function.comp_apply, ← e.map_puncture]
    exact e.injective_map.eq_iff
  tendsto := h.tendsto
  asymptotic := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.asymptotic
    exact ⟨⟨e.injective_map.comp_injOn h1, by rw [image_comp, h2, e.generatorEquiv_coe]⟩,
      e.injective_map.comp_injOn h3, by rw [image_comp, h4, e.generatorEquiv_coe]⟩
  branchedCover := ⟨h.branchedCover.1, by rw [e.genus_eq]; exact h.branchedCover.2⟩
  monotone t := by
    obtain ⟨hb, ha, harc⟩ := h.monotone t
    refine ⟨fun j => ?_, fun i => ?_, fun i => ?_⟩
    · obtain ⟨j, rfl⟩ := e.betaPerm.surjective j
      simp only [Function.comp_apply, ← e.beta_image, e.injective_map.mem_set_image]
      exact hb j
    · obtain ⟨i, rfl⟩ := e.alphaPerm.surjective i
      simp only [Function.comp_apply, ← e.alpha_image, e.injective_map.mem_set_image]
      exact ha i
    · simp only [Function.comp_apply, ← e.arc_image, e.injective_map.mem_set_image]
      exact harc i
  avoids q hq := h.avoids q (e.map_mem_baseRegion_iff.1 hq)
  embedded a ha b hb hab := h.embedded ha hb
    (Prod.ext (e.injective_map (congrArg Prod.fst hab :)) (congrArg Prod.snd hab :))
  nonempty_chords := h.nonempty_chords
  chords := by
    obtain ⟨t, lab, ht, hlab, hq⟩ := h.chords
    exact ⟨t, lab, ht, hlab, fun q =>
      ⟨(hq q).1, e.hasChord h.continuous.1 ((h.eq_puncture_iff q).2 q.2) (hq q).2⟩⟩

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- Domains are carried along. -/
theorem isDomain {n : H.Surface → ℤ} (hn : H.IsDomain u n) :
    H'.IsDomain (e.map ∘ u) (n ∘ e.map.symm) := by
  obtain ⟨hc, B, hB, hn⟩ := hn
  have hoff : ∀ b ∉ H'.alphaSet ∪ H'.betaSet, e.map.symm b ∉ H.alphaSet ∪ H.betaSet := by
    intro b hb h
    rw [mem_union, ← e.map_mem_alphaSet_iff, ← e.map_mem_betaSet_iff,
      e.map.apply_symm_apply] at h
    exact hb h
  refine ⟨fun b hb b' hb' => ?_, e.map '' B, hB.image _, fun b hb => ?_⟩
  · refine hc _ (hoff b hb) _ ?_
    rw [← e.image_compl_curves, ← e.map.apply_symm_apply b,
      ← e.homeo_apply] at hb'
    rw [show (⇑e.map '' (H.alphaSet ∪ H.betaSet)ᶜ) = e.homeo '' (H.alphaSet ∪ H.betaSet)ᶜ from rfl,
      ← e.homeo.image_connectedComponentIn (show _ ∈ (H.alphaSet ∪ H.betaSet)ᶜ from hoff b hb)]
      at hb'
    obtain ⟨a, ha, rfl⟩ := hb'
    rwa [homeo_apply, e.map.symm_apply_apply]
  · have hbB : e.map.symm b ∉ B := fun h =>
      hb (Or.inr ⟨_, h, e.map.apply_symm_apply b⟩)
    rw [Function.comp_apply,
      hn _ (fun h => h.elim (hoff b fun h' => hb (Or.inl h')) hbB)]
    congr 2
    ext q
    simp only [mem_preimage, mem_singleton_iff, Function.comp_apply]
    exact ⟨fun h => h ▸ e.map.apply_symm_apply b, fun h => h ▸ (e.map.symm_apply_apply _).symm⟩

/-- The middles of the sectors at the puncture correspond. -/
theorem map_sectorPoint (j : Fin (4 * k + 1)) : e.map (H.sectorPoint j) = H'.sectorPoint j := by
  simp only [sectorPoint, e.angle_eq]
  refine e.map_endChart_symm ?_
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- **The index is carried along.** -/
theorem embeddedIndex_eq {n : H'.Surface → ℤ}
    (hn : ∀ a ∉ H'.alphaSet ∪ H'.betaSet,
      ∀ b ∈ connectedComponentIn (H'.alphaSet ∪ H'.betaSet)ᶜ a, n b = n a)
    (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H'.embeddedIndex (e.generatorEquiv x) (e.generatorEquiv y) n ρs =
      H.embeddedIndex x y (n ∘ e.map) ρs := by
  have ha : (fun _ : Fin 1 => H'.alphaSet) = fun _ : Fin 1 => e.homeo '' H.alphaSet :=
    funext fun _ => e.image_alphaSet.symm
  have hb : (fun _ : Fin 1 => H'.betaSet) = fun _ : Fin 1 => e.homeo '' H.betaSet :=
    funext fun _ => e.image_betaSet.symm
  have hoff : FloerAnalysis.offCurves (fun _ : Fin 1 => H'.alphaSet)
      (fun _ : Fin 1 => H'.betaSet) = (H'.alphaSet ∪ H'.betaSet)ᶜ := by
    simp only [FloerAnalysis.offCurves, FloerAnalysis.curveUnion, iUnion_const]
  have hR : ∀ R ∈ FloerAnalysis.regions (fun _ : Fin 1 => H'.alphaSet)
      (fun _ : Fin 1 => H'.betaSet), ∀ s ∈ R, n s = FloerAnalysis.regionValue n R := by
    rintro _ ⟨a, ha', rfl⟩ s hs
    rw [hoff] at ha' hs ⊢
    have hne : (connectedComponentIn (H'.alphaSet ∪ H'.betaSet)ᶜ a).Nonempty :=
      ⟨a, mem_connectedComponentIn ha'⟩
    rw [FloerAnalysis.regionValue, dif_pos hne, hn a ha' s hs, hn a ha' _ hne.some_mem]
  have hp : ∀ p ∈ FloerAnalysis.offCurves (fun _ : Fin 1 => H'.alphaSet)
      (fun _ : Fin 1 => H'.betaSet), ∀ q ∈ connectedComponentIn (FloerAnalysis.offCurves
        (fun _ : Fin 1 => H'.alphaSet) fun _ : Fin 1 => H'.betaSet) p, n q = n p := by
    rw [hoff]
    exact hn
  rw [ha, hb] at hR hp
  have he := FloerAnalysis.eulerMeasure_image (h := e.homeo) (f := n) hR
  have hq := FloerAnalysis.pointMeasureAt_image (h := e.homeo) (f := n) hp
  have hm : ⇑e.map = ⇑e.homeo := rfl
  simp only [embeddedIndex, eulerMeasure, e.generatorEquiv_coe,
    finsum_mem_image e.injective_map.injOn, ← e.map_sectorPoint, ha, hb]
  simp only [hm, he, hq, Function.comp_apply]

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The points of the product correspond. -/
def productMap (w : H.Surface × ℂ) : H'.Surface × ℂ := (e.map w.1, w.2)

/-- **The curves of a class are carried to curves of the image class.** -/
theorem image_mem_curves (hJ : Intertwines e.map J J') {n : H.Surface → ℤ}
    {C : Set (H.Surface × ℂ)} (hC : C ∈ H.curves J x y n ρs) :
    e.productMap '' C ∈
      H'.curves J' (e.generatorEquiv x) (e.generatorEquiv y) (n ∘ e.map.symm) ρs := by
  obtain ⟨X, tX, cX, Pm, Pp, E, u, v, hc, hn, rfl⟩ := hC
  exact ⟨X, tX, cX, Pm, Pp, E, e.map ∘ u, v, e.isCurve hJ hc, e.isDomain hn,
    (image_image _ _ _).trans rfl⟩

/-- The counts of images are equal. -/
theorem imageCount_eq (hJ : Intertwines e.map J J') (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H'.imageCount J' (e.generatorEquiv x) (e.generatorEquiv y) ρs = H.imageCount J x y ρs := by
  have hinj : Function.Injective e.productMap := fun a b h =>
    Prod.ext (e.injective_map (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  have horb : ∀ C : Set (H.Surface × ℂ),
      (fun O => image e.productMap '' O) (H.translates C) =
        H'.translates (e.productMap '' C) := fun C => by
    simp only [translates, ← range_comp, Function.comp_def, image_image]
    rfl
  unfold imageCount
  refine congrArg Nat.cast ?_
  rw [← ncard_image_of_injective _ (image_injective.2 (image_injective.2 hinj))]
  refine congrArg Set.ncard (Set.ext fun O => ⟨?_, ?_⟩)
  · rintro ⟨n, hn, C, hC, rfl⟩
    have hC' : e.symm.productMap '' C ∈ H.curves J x y (n ∘ e.map) ρs := by
      have h := e.symm.image_mem_curves (J' := J) hJ.symm hC
      have hg : ∀ g : H.Generator, e.symm.generatorEquiv (e.generatorEquiv g) = g := fun g =>
        e.generatorEquiv.symm_apply_apply g
      rwa [hg, hg] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, hdom, _⟩ := id hC
    refine ⟨_, ⟨n ∘ e.map, (e.embeddedIndex_eq hdom.1 x y ρs).symm.trans hn, _, hC', rfl⟩,
      (horb _).trans ?_⟩
    congr 1
    rw [image_image e.productMap]
    simp [productMap, symm]
  · rintro ⟨_, ⟨n, hn, C, hC, rfl⟩, rfl⟩
    have hC' := e.image_mem_curves hJ hC
    obtain ⟨_, _, _, _, _, _, _, _, _, hdom, _⟩ := id hC'
    refine ⟨n ∘ e.map.symm, ?_, _, hC', (horb C).symm⟩
    rw [e.embeddedIndex_eq hdom.1, show (n ∘ e.map.symm) ∘ e.map = n from
      funext fun a => congrArg n (e.map.symm_apply_apply a)]
    exact hn

/-- **The counts are equal.** -/
theorem curveCount_eq (hJ : Intertwines e.map J J') (h : J ∈ H.admissibleStructures)
    (h' : J' ∈ H'.admissibleStructures) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H'.curveCount J' (e.generatorEquiv x) (e.generatorEquiv y) ρs = H.curveCount J x y ρs := by
  rw [curveCount_eq_imageCount h, curveCount_eq_imageCount h', e.imageCount_eq hJ]

open Classical in
/-- The operations are equal. -/
theorem typeAOperation_eq (hJ : Intertwines e.map J J') (h : J ∈ H.admissibleStructures)
    (h' : J' ∈ H'.admissibleStructures) (x y : H.Generator) (as : List (MatchedAlgebra Z)) :
    H'.typeAOperation J' (e.generatorEquiv x) as (e.generatorEquiv y) =
      H.typeAOperation J x as y := by
  rw [typeAOperation, typeAOperation]
  simp only [e.curveCount_eq hJ h h', e.occupied_generatorEquiv, e.generatorEquiv.apply_eq_iff_eq]

/-- **The type A modules are the same.** -/
theorem isTypeAModule (hJ : Intertwines e.map J J') (hJ' : J' ∈ H'.admissibleStructures)
    {M : AInfinityModule (borderedDGA Z)} (hM : H.IsTypeAModule J M) :
    H'.IsTypeAModule J' M := by
  obtain ⟨h, g, hg, ho⟩ := hM
  exact ⟨hJ', g.trans e.generatorEquiv, fun a => (hg a).trans (e.occupied_generatorEquiv _).symm,
    fun as a b => (ho as a b).trans (e.typeAOperation_eq hJ h hJ' _ _ as).symm⟩

end BorderedFloer.DiagramEquiv
