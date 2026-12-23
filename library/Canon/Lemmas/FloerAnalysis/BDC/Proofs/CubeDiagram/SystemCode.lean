import Canon.Bridge.Proofs.Heegaard.CurveSystem
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.LSP.NiceCode
import Canon.Lemmas.HeegaardFloer.CellCodeTransport
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Admissible

/-!
# The code of a nice system

A nice pointed system of smooth circles on a closed surface is recorded by an admissible cell code
on that surface: for a complex structure diffeomorphic to the surface the circles are two families
of curves with independent velocities at their common points.

## Main results

* `FloerAnalysis.BDC.exists_isCellCode_of_isNice`: the code.
-/

noncomputable section

open Set Filter Function Topology HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.BDC

open Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- Two regular curves of a Riemann surface that follow the two axes of a chart of a diffeomorphic
surface have independent velocities. -/
theorem im_conj_velocity_mul_ne_zero {S X : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X)
    {χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2))}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X) {a b : Circle → S}
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a (Circle.exp θ))
    (hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b (Circle.exp θ)) {θ φ : ℝ}
    (he : a (Circle.exp θ) = b (Circle.exp φ)) (hmem : Φ (a (Circle.exp θ)) ∈ χ.source)
    (hav : velocity a (Circle.exp θ) ≠ 0) (hbv : velocity b (Circle.exp φ) ≠ 0)
    (hax : ∀ᶠ u in 𝓝 θ, χ (Φ (a (Circle.exp u))) 1 = 0)
    (hbx : ∀ᶠ u in 𝓝 φ, χ (Φ (b (Circle.exp u))) 0 = 0) :
    ((starRingEnd ℂ) (velocity a (Circle.exp θ)) * velocity b (Circle.exp φ)).im ≠ 0 := by
  set p := a (Circle.exp θ)
  set κ := chartAt ℂ p
  set f : ℂ → EuclideanSpace ℝ (Fin 2) := χ ∘ Φ ∘ κ.symm
  have hp : p ∈ κ.source := mem_chart_source ℂ p
  have hf : DifferentiableAt ℝ f (κ p) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ.symm (κ p) :=
      (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) p)).contMDiffAt
        (κ.open_target.mem_nhds (κ.map_source hp))
    have h2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ χ (Φ (κ.symm (κ p))) := by
      rw [κ.left_inv hp]
      exact (contMDiffOn_of_mem_maximalAtlas hχ).contMDiffAt (χ.open_source.mem_nhds hmem)
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ f (κ p) :=
      ContMDiffAt.comp (g := χ) (κ p) h2
        (ContMDiffAt.comp (g := Φ) (κ p) (Φ.contMDiff _) h1)
    exact h3.contDiffAt.differentiableAt (by simp)
  set L := fderiv ℝ f (κ p)
  -- the map has an inverse
  have hL : Injective L := by
    set g : EuclideanSpace ℝ (Fin 2) → ℂ := κ ∘ Φ.symm ∘ χ.symm
    have hg : DifferentiableAt ℝ g (f (κ p)) := by
      have hq : f (κ p) = χ (Φ p) := by simp [f, κ.left_inv hp]
      rw [hq]
      have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ χ.symm (χ (Φ p)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt
          (χ.open_target.mem_nhds (χ.map_source hmem))
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ (Φ.symm (χ.symm (χ (Φ p)))) := by
        rw [χ.left_inv hmem, Φ.symm_apply_apply]
        exact (contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) p)).contMDiffAt
          (κ.open_source.mem_nhds hp)
      have h3 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ g (χ (Φ p)) :=
        ContMDiffAt.comp (g := κ) (χ (Φ p)) h2
          (ContMDiffAt.comp (g := Φ.symm) (χ (Φ p)) (Φ.symm.contMDiff _) h1)
      exact h3.contDiffAt.differentiableAt (by simp)
    have hgf : g ∘ f =ᶠ[𝓝 (κ p)] id := by
      have hc : ContinuousAt (Φ ∘ κ.symm) (κ p) :=
        Φ.continuous.continuousAt.comp (κ.continuousAt_symm (κ.map_source hp))
      filter_upwards [κ.open_target.mem_nhds (κ.map_source hp), hc.preimage_mem_nhds
        (χ.open_source.mem_nhds (by simpa [κ.left_inv hp] using hmem))] with z hz hz'
      show κ (Φ.symm (χ.symm (χ (Φ (κ.symm z))))) = z
      have hz'' : Φ (κ.symm z) ∈ χ.source := hz'
      rw [χ.left_inv hz'', Φ.symm_apply_apply, κ.right_inv hz]
    intro u v huv
    have h := hgf.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ hg hf, fderiv_id] at h
    have h' : ∀ w, fderiv ℝ g (f (κ p)) (L w) = w := fun w =>
      congrArg (fun T : ℂ →L[ℝ] ℂ => T w) h
    rw [← h' u, huv, h']
  have key : ∀ {c : Circle → S} {s : ℝ} (j : Fin 2),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun u : ℝ => c (Circle.exp u)) → c (Circle.exp s) = p →
      (∀ᶠ u in 𝓝 s, χ (Φ (c (Circle.exp u))) j = 0) →
      L (velocity c (Circle.exp s)) j = 0 := by
    intro c s j hc hcp hj
    have h1 : HasDerivAt (fun u => κ (c (Circle.exp u))) (velocity c (Circle.exp s)) s := by
      have := CurveFamily.hasDerivAt_velocity hc s
      rwa [hcp] at this
    have h2 : HasDerivAt (fun u => f (κ (c (Circle.exp u)))) (L (velocity c (Circle.exp s))) s := by
      have h3 : HasFDerivAt f L (κ (c (Circle.exp s))) := hcp ▸ hf.hasFDerivAt
      exact h3.comp_hasDerivAt s h1
    have h4 := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s h2
    refine h4.unique (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const s (0 : ℝ)) ?_)
    have hsrc : ∀ᶠ u in 𝓝 s, c (Circle.exp u) ∈ κ.source :=
      hc.continuous.continuousAt.preimage_mem_nhds (κ.open_source.mem_nhds (hcp ▸ hp))
    filter_upwards [hj, hsrc] with u hu hu'
    simp [f, κ.left_inv hu', hu]
  have ha0 := key 1 ha rfl hax
  have hb0 := key 0 hb he.symm hbx
  intro him
  set v := velocity a (Circle.exp θ)
  set w := velocity b (Circle.exp φ)
  -- the second velocity would be a multiple of the first
  have hw : w = ((((starRingEnd ℂ) v * w).re / Complex.normSq v : ℝ) : ℂ) * v := by
    have hn : ((Complex.normSq v : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Complex.normSq_pos.2 hav).ne'
    have hre : ((((starRingEnd ℂ) v * w).re : ℝ) : ℂ) = (starRingEnd ℂ) v * w :=
      Complex.ext (by simp) (by simp [him])
    rw [Complex.ofReal_div, hre, Complex.normSq_eq_conj_mul_self, div_mul_eq_mul_div,
      mul_comm ((starRingEnd ℂ) v) w, mul_assoc, mul_div_assoc, div_self, mul_one]
    rwa [← Complex.normSq_eq_conj_mul_self]
  set r := ((starRingEnd ℂ) v * w).re / Complex.normSq v
  rw [← Complex.real_smul] at hw
  refine hbv (hL ?_)
  rw [map_zero]
  ext j
  fin_cases j
  · simpa using hb0
  · have : L w 1 = r * L v 1 := by rw [hw, map_smul]; simp
    simpa [ha0] using this

/-- A nice pointed system with one base point has an admissible code. -/
theorem exists_isCellCode_of_isNice (H : PointedHeegaardDiagram)
    (hX : Surface.IsOfType H.surface H.genus 0 0) (hk : H.numBasepoints = 1) (hn : H.IsNice) :
    ∃ (a b : Fin (H.genus + H.numBasepoints - 1) → Circle → H.surface) (w : H.surface) (m : ℕ)
      (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
      (circ : Fin m × Bool → Fin (H.genus + H.numBasepoints - 1))
      (P : Finset (Fin m × ZMod 4)),
      (∀ i, IsEmbedding (a i) ∧ range (a i) = H.curves.alpha i) ∧
      (∀ i, IsEmbedding (b i) ∧ range (b i) = H.curves.beta i) ∧
      range H.curves.base = {w} ∧
      IsCellCode (univ : Set H.surface) (uncurry a) (uncurry b) w edge circ P ∧
      HasBigonSquareFaces edge P ∧ IsAdmissibleCode edge P := by
  obtain ⟨S, _, _, _, _, _, _, _, -, Φ, -, -, -, -⟩ :=
    Diag.exists_generic_complexStructure hX (Manifold.Orientation.ofOther H.orientation)
      (finite_empty (α := H.surface))
  choose f hf hfr using H.alpha_circle
  choose f' hf' hfr' using H.beta_circle
  have hdis : ∀ {c : Fin (H.genus + H.numBasepoints - 1) → Circle → H.surface}
      {A : Fin (H.genus + H.numBasepoints - 1) → Set H.surface},
      (∀ i, range (c i) = A i) → Pairwise (Disjoint on A) →
      Pairwise fun i j => Disjoint (range (Φ.symm ∘ c i)) (range (Φ.symm ∘ c j)) :=
    fun hc hA i j hij => by
      simpa only [range_comp, hc] using
        (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2 (hA hij)
  have hfa := Diag.isCurveFamily_of_isSmoothEmbedding
    (fun i => Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm (hf i)) (hdis hfr H.alpha_disjoint)
  have hfb := Diag.isCurveFamily_of_isSmoothEmbedding
    (fun i => Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm (hf' i)) (hdis hfr' H.beta_disjoint)
  have hcross : CurveFamily.Crosses (fun i => Φ.symm ∘ f i) fun i => Φ.symm ∘ f' i := by
    intro i j s t hst
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
    have hp : f i (Circle.exp θ) = f' j (Circle.exp φ) := Φ.symm.injective hst
    have hpa : f i (Circle.exp θ) ∈ H.curves.alphaUnion :=
      mem_iUnion_of_mem i (hfr i ▸ mem_range_self _)
    have hpb : f i (Circle.exp θ) ∈ H.curves.betaUnion := by
      rw [hp]
      exact mem_iUnion_of_mem j (hfr' j ▸ mem_range_self _)
    obtain ⟨c⟩ := H.isTransverse _ ⟨hpa, hpb⟩
    refine im_conj_velocity_mul_ne_zero Φ c.isPositive.1 (hfa.contMDiff i) (hfb.contMDiff j) hst
      (by simpa using c.mem_source) (hfa.velocity_ne_zero i _) (hfb.velocity_ne_zero j _) ?_ ?_
    · have hsrc : ∀ᶠ u in 𝓝 θ, f i (Circle.exp u) ∈ c.chart.source :=
        ((hf i).isEmbedding.continuous.comp Circle.exp.continuous).continuousAt.preimage_mem_nhds
          (c.chart.open_source.mem_nhds c.mem_source)
      filter_upwards [hsrc] with u hu
      simpa using (c.alpha_iff _ hu).1 (mem_iUnion_of_mem i (hfr i ▸ mem_range_self _))
    · have hsrc : ∀ᶠ u in 𝓝 φ, f' j (Circle.exp u) ∈ c.chart.source :=
        ((hf' j).isEmbedding.continuous.comp Circle.exp.continuous).continuousAt.preimage_mem_nhds
          (c.chart.open_source.mem_nhds (Eq.subst (motive := fun y => y ∈ c.chart.source) hp c.mem_source))
      filter_upwards [hsrc] with u hu
      simpa using (c.beta_iff _ hu).1 (mem_iUnion_of_mem j (hfr' j ▸ mem_range_self _))
  let P : Cells.CurvePair S (H.genus + H.numBasepoints - 1) :=
    { curve := fun b => if b then fun i => Φ.symm ∘ f' i else fun i => Φ.symm ∘ f i
      isCurveFamily := fun b => by cases b; exacts [hfa, hfb]
      crosses := hcross }
  let i₀ : Fin H.numBasepoints := ⟨0, H.numBasepoints_pos⟩
  have hbase : range H.curves.base = {H.curves.base i₀} := by
    ext y
    refine ⟨?_, fun h => h ▸ mem_range_self _⟩
    rintro ⟨l, rfl⟩
    exact congrArg H.curves.base (Fin.ext (by have := l.isLt; omega))
  have hι : IsEmbedding ⇑Φ.symm := Φ.symm.toHomeomorph.isEmbedding
  have hA : Manifold3.circleSet (P.curve false) = Φ.symm '' H.curves.alphaUnion := by
    rw [CurveSystem.alphaUnion, image_iUnion]
    exact iUnion_congr fun i => (range_comp Φ.symm (f i)).trans (by rw [hfr])
  have hB : Manifold3.circleSet (P.curve true) = Φ.symm '' H.curves.betaUnion := by
    rw [CurveSystem.betaUnion, image_iUnion]
    exact iUnion_congr fun i => (range_comp Φ.symm (f' i)).trans (by rw [hfr'])
  have hr : range ⇑Φ.symm = univ := Φ.symm.toHomeomorph.surjective.range_eq
  have hw : (⇑Φ.symm '' range H.curves.base) ⊆ {Φ.symm (H.curves.base i₀)} := by
    rw [hbase, image_singleton]
  obtain ⟨m, edge, circ, B, hcode, hbs, hadm⟩ := CodeCells.exists_isCellCode P
    (w := Φ.symm (H.curves.base i₀))
    (P.mem_off_iff.2 fun b => by
      have h : P.union b = Manifold3.circleSet (P.curve b) := rfl
      cases b
      · rw [h, hA, hι.injective.mem_set_image]
        exact fun h => H.base_mem_complement i₀ (Or.inl h)
      · rw [h, hB, hι.injective.mem_set_image]
        exact fun h => H.base_mem_complement i₀ (Or.inr h))
    (by
      have h := CurveSystem.isNiceDiagram_of_isNice hι H.isTransverse H.finite_crossings hn hA hB hw
      rw [hr] at h
      exact h)
    (by
      have h := CurveSystem.isAdmissibleDiagram_of_isAdmissible hι H.isTransverse
        (H.isAdmissible_of_isNice hn) hA hB hw
      rw [hr] at h
      exact h)
  refine ⟨f, f', H.curves.base i₀, m, edge, circ, B, fun i => ⟨(hf i).isEmbedding, hfr i⟩,
    fun i => ⟨(hf' i).isEmbedding, hfr' i⟩, hbase, ?_, hbs, hadm⟩
  have h := hcode.image (f := ⇑Φ) Φ.toHomeomorph.isEmbedding
  have hu : ⇑Φ '' univ = univ := Φ.toHomeomorph.surjective.range_eq ▸ image_univ
  rw [hu, Φ.apply_symm_apply] at h
  convert h using 2 <;>
    · funext p
      exact (Φ.apply_symm_apply _).symm

end FloerAnalysis.BDC

end
