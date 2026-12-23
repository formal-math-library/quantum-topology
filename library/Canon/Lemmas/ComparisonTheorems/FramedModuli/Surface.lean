/-
Framed representations on closed surfaces with punctures.
-/
import Canon.Lemmas.ComparisonTheorems.FramedModuli.Representation
import Canon.Lemmas.FurtherTheorems.Covering.TotalSpace
import Canon.Lemmas.Skein.FiniteGeneration.EndCharts
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PuncturedComplement

/-!
# Discs about the punctures of a closed surface

## Main definitions and statements

* `ComparisonTheorems.FramedModuli.Discs.ofCharts`: discs from charts centred at the punctures.
* `ComparisonTheorems.FramedModuli.nonempty_discs`: the punctures of a closed surface have discs.
* `ComparisonTheorems.FramedModuli.countable_fundamentalGroup`: the fundamental group of a punctured
  surface is countable.
-/

open Filter Topology Set

noncomputable section

namespace ComparisonTheorems.FramedModuli

universe u

variable {M : Type u} [TopologicalSpace M] {g : ℕ} {P : Finset M}

/-- A closed surface less finitely many points is path-connected. -/
theorem pathConnectedSpace_compl (hM : Surface.IsOfType M g 0 0) (P : Finset M) :
    PathConnectedSpace ↥((P : Set M)ᶜ) :=
  (hM.compl_of_closed P.finite_toSet).pathConnectedSpace

/-- **The fundamental group of a punctured surface is countable.** -/
theorem countable_fundamentalGroup (hM : Surface.IsOfType M g 0 0) (x₀ : ↥((P : Set M)ᶜ)) :
    Countable (FundamentalGroup ↥((P : Set M)ᶜ) x₀) := by
  have hS := hM.compl_of_closed P.finite_toSet
  have : SecondCountableTopology ↥((P : Set M)ᶜ) := hS.isTopologicalManifold.secondCountableTopology
  obtain ⟨E, _, _, q, hq, e, -, -, hE, -⟩ :=
    hS.exists_covering_mulEquiv_ker x₀ (MonoidHom.id _) Function.surjective_id
  have hc : IsCoveringMap q := hq.isCoveringMap
  have := FurtherTheorems.Covering.secondCountableTopology hc
  have : DiscreteTopology (q ⁻¹' {q e.1}) := (hc (q e.1)).discreteTopology_fiber
  have : Countable (q ⁻¹' {q e.1}) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  exact (hq.fiberEquivGroup ⟨e.1, rfl⟩).symm.injective.countable

/-- A path in the image of an embedding comes from a path. -/
theorem exists_path_map_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsEmbedding f) {x y : X} (γ : Path (f x) (f y)) (hγ : ∀ t, γ t ∈ range f) :
    ∃ δ : Path x y, δ.map hf.continuous = γ := by
  choose δ hδ using hγ
  exact ⟨{ toFun := δ
           continuous_toFun := hf.isInducing.continuous_iff.2 (by
             rw [show f ∘ δ = γ from funext hδ]
             exact γ.continuous)
           source' := hf.injective ((hδ 0).trans γ.source)
           target' := hf.injective ((hδ 1).trans γ.target) }, Path.ext (funext hδ)⟩

/-- The plane less the origin. -/
abbrev PuncturedPlane : Type := ↥({0}ᶜ : Set ℂ)

/-- A path in the punctured plane between points of norm at most `r` can be deformed into the disc
of radius `r`. -/
theorem exists_homotopic_norm_le {x y : PuncturedPlane} (δ : Path x y) {r : ℝ}
    (hx : ‖(x : ℂ)‖ ≤ r) (hy : ‖(y : ℂ)‖ ≤ r) :
    ∃ δ' : Path x y, (∀ t, ‖(δ' t : ℂ)‖ ≤ r) ∧ δ.Homotopic δ' := by
  have hpos : ∀ z : PuncturedPlane, 0 < ‖(z : ℂ)‖ := fun z => norm_pos_iff.2 z.2
  have hr : 0 < r := (hpos x).trans_le hx
  let c : PuncturedPlane → ℝ := fun z => min 1 (r / ‖(z : ℂ)‖)
  have hc : Continuous c := continuous_const.min
    (continuous_const.div continuous_subtype_val.norm fun z => (hpos z).ne')
  have hc0 : ∀ z, 0 < c z := fun z => lt_min one_pos (div_pos hr (hpos z))
  have hc1 : ∀ z : PuncturedPlane, ‖(z : ℂ)‖ ≤ r → c z = 1 := fun z hz =>
    min_eq_left ((one_le_div (hpos z)).2 hz)
  let a : unitInterval → PuncturedPlane → ℝ := fun s z => (1 - s) + s * c z
  have ha : ∀ s z, 0 < a s z := fun s z => by
    have h1 := hc0 z
    have h2 : c z ≤ 1 := min_le_left _ _
    have := s.2.1
    have := s.2.2
    simp only [a]
    nlinarith
  let H : unitInterval × unitInterval → PuncturedPlane := fun q =>
    ⟨(a q.1 (δ q.2) : ℂ) * (δ q.2 : ℂ), mul_ne_zero (by exact_mod_cast (ha _ _).ne') (δ q.2).2⟩
  have hH : Continuous H := by
    refine Continuous.subtype_mk ((Complex.continuous_ofReal.comp ?_).mul
      (continuous_subtype_val.comp (δ.continuous.comp continuous_snd))) _
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (hc.comp (δ.continuous.comp continuous_snd)))
  have hend : ∀ (s : unitInterval) (z : PuncturedPlane), ‖(z : ℂ)‖ ≤ r → (a s z : ℂ) * z = z :=
    fun s z hz => by simp [a, hc1 z hz]
  refine ⟨{ toFun := fun t => H (1, t)
            continuous_toFun := hH.comp (by fun_prop)
            source' := Subtype.ext (by simpa [H] using hend 1 x hx)
            target' := Subtype.ext (by simpa [H] using hend 1 y hy) }, fun t => ?_, ⟨?_⟩⟩
  · show ‖(a 1 (δ t) : ℂ) * (δ t : ℂ)‖ ≤ r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha _ _).le]
    have : a 1 (δ t) = c (δ t) := by simp [a]
    rw [this]
    calc c (δ t) * ‖(δ t : ℂ)‖ ≤ r / ‖(δ t : ℂ)‖ * ‖(δ t : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ = r := div_mul_cancel₀ _ (hpos _).ne'
  · exact
      { toFun := H
        continuous_toFun := hH
        map_zero_left := fun t => Subtype.ext (by simp [H, a])
        map_one_left := fun t => rfl
        prop' := fun s t ht => by
          rcases ht with rfl | rfl
          · exact Subtype.ext (by simpa [H] using hend s x hx)
          · exact Subtype.ext (by simpa [H] using hend s y hy) }

section Chart

variable {φ : ℂ → M} (hφ : IsOpenEmbedding φ) (hmem : ∀ z, φ z ∈ P → z = 0)

/-- A chart of a disc about a puncture, with its centre taken out. -/
def puncturedChart (w : PuncturedPlane) : ↥((P : Set M)ᶜ) :=
  ⟨φ w, fun h => w.2 (hmem w h)⟩

include hφ in
/-- The chart of the punctured disc is an embedding. -/
theorem isEmbedding_puncturedChart : IsEmbedding (puncturedChart hmem) :=
  .of_comp ((hφ.continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_subtype_val (hφ.isEmbedding.comp .subtypeVal)

omit [TopologicalSpace M] in
/-- The points of the disc other than the puncture lie in the chart of the punctured disc. -/
theorem mem_range_puncturedChart (h0 : φ 0 ∈ P) {x : ↥((P : Set M)ᶜ)} (hx : (x : M) ∈ range φ) :
    x ∈ range (puncturedChart hmem) := by
  obtain ⟨w, hw⟩ := hx
  refine ⟨⟨w, fun h => x.2 ?_⟩, Subtype.ext hw⟩
  rw [← hw, show w = 0 from h]
  exact h0

include hφ hmem in
/-- There are points near the puncture. -/
theorem neBot_comap_chart :
    NeBot (comap (Subtype.val : ↥((P : Set M)ᶜ) → M) (𝓝 (φ 0))) := by
  refine comap_neBot fun V hV => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hφ.continuous.continuousAt.preimage_mem_nhds hV)
  refine ⟨puncturedChart hmem ⟨(ε / 2 : ℝ), by simpa using hε.ne'⟩, hball ?_⟩
  simpa [abs_of_pos hε] using half_lt_self hε

include hφ hmem in
/-- The punctured disc is path-connected. -/
theorem exists_path_chart (h0 : φ 0 ∈ P) {x y : ↥((P : Set M)ᶜ)} (hx : (x : M) ∈ range φ)
    (hy : (y : M) ∈ range φ) : ∃ γ : Path x y, ∀ t, (γ t : M) ∈ range φ := by
  have : PathConnectedSpace PuncturedPlane := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0)
  obtain ⟨v, rfl⟩ := mem_range_puncturedChart hmem h0 hx
  obtain ⟨w, rfl⟩ := mem_range_puncturedChart hmem h0 hy
  exact ⟨(PathConnectedSpace.somePath v w).map (isEmbedding_puncturedChart hφ hmem).continuous,
    fun t => ⟨_, rfl⟩⟩

include hφ hmem in
/-- Paths in the punctured disc between points near the puncture can be deformed into any
neighbourhood of the puncture. -/
theorem exists_shrink_chart (h0 : φ 0 ∈ P) {V : Set M} (hV : V ∈ 𝓝 (φ 0)) :
    ∃ W ∈ 𝓝 (φ 0), ∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), (x : M) ∈ W → (y : M) ∈ W →
      (∀ t, (γ t : M) ∈ range φ) → ∃ γ' : Path x y, (∀ t, (γ' t : M) ∈ V) ∧ γ.Homotopic γ' := by
  have hψ := isEmbedding_puncturedChart hφ hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hφ.continuous.continuousAt.preimage_mem_nhds hV)
  refine ⟨φ '' Metric.ball 0 ε, hφ.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds 0 hε),
    fun x y γ hx hy hγ => ?_⟩
  have hend : ∀ w : PuncturedPlane, (puncturedChart hmem w : M) ∈ φ '' Metric.ball 0 ε →
      ‖(w : ℂ)‖ < ε := by
    rintro w ⟨v, hv, e⟩
    rw [← hφ.injective e]
    simpa using hv
  obtain ⟨w, rfl⟩ := mem_range_puncturedChart hmem h0 (image_subset_range _ _ hx)
  obtain ⟨w', rfl⟩ := mem_range_puncturedChart hmem h0 (image_subset_range _ _ hy)
  obtain ⟨δ, rfl⟩ := exists_path_map_eq hψ γ fun t => mem_range_puncturedChart hmem h0 (hγ t)
  obtain ⟨δ', hδ', hh⟩ := exists_homotopic_norm_le δ (le_max_left _ _) (le_max_right _ _)
  refine ⟨δ'.map hψ.continuous, fun t => hball ?_, hh.map ⟨_, hψ.continuous⟩⟩
  simpa using (hδ' t).trans_lt (max_lt (hend w hx) (hend w' hy))

end Chart

/-- Discs about the punctures from charts centred at them and paths from the base point. -/
def Discs.ofCharts {x₀ : ↥((P : Set M)ᶜ)} {φ : P → ℂ → M} (hφ : ∀ p, IsOpenEmbedding (φ p))
    (hφ0 : ∀ p, φ p 0 = p) (hmem : ∀ p z, φ p z ∈ P → z = 0) {base : P → ↥((P : Set M)ᶜ)}
    (hbase : ∀ p, (base p : M) ∈ range (φ p)) (arc : ∀ p, Path x₀ (base p)) : Discs P x₀ where
  disc p := range (φ p)
  disc_mem p := (hφ p).isOpen_range.mem_nhds ⟨0, hφ0 p⟩
  base := base
  arc := arc
  neBot p := hφ0 p ▸ neBot_comap_chart (hφ p) (hmem p)
  joined p _ hx := exists_path_chart (hφ p) (hmem p) (by rw [hφ0]; exact p.2) (hbase p) hx
  shrink p V hV := by
    rw [← hφ0 p] at hV ⊢
    exact exists_shrink_chart (hφ p) (hmem p) (by rw [hφ0]; exact p.2) hV

/-- **The punctures of a closed surface have discs**, joined to any base point. -/
theorem nonempty_discs (hM : Surface.IsOfType M g 0 0) (x₀ : ↥((P : Set M)ᶜ)) :
    Nonempty (Discs P x₀) := by
  have := hM.t2Space
  have := pathConnectedSpace_compl hM P
  obtain ⟨φ, hφ, hφ0, hdisj⟩ := Surface.exists_isOpenEmbedding_pairwiseDisjoint P.finite_toSet
    fun q _ => by
      by_contra h
      have : q ∈ TopManifold.boundary 2 M := by
        rw [hM.topManifold_boundary_eq_setOf_not_isPlanarAt]
        exact h
      rw [hM.topManifold_boundary_eq_empty_iff.2 rfl] at this
      exact this
  have hmem : ∀ (p : P) (w : ℂ), φ p w ∈ P → w = 0 := fun p w hw => by
    have e : φ p w = p := by
      by_contra hne
      exact (hdisj hw p.2 hne).le_bot ⟨⟨0, hφ0 _ hw⟩, ⟨w, rfl⟩⟩
    exact (hφ p p.2).injective (e.trans (hφ0 p p.2).symm)
  exact ⟨.ofCharts (φ := fun p => φ p) (fun p => hφ p p.2) (fun p => hφ0 p p.2) hmem
    (base := fun p => puncturedChart (hmem p) ⟨1, by simp⟩) (fun p => ⟨1, rfl⟩)
    fun p => PathConnectedSpace.somePath _ _⟩

end ComparisonTheorems.FramedModuli
