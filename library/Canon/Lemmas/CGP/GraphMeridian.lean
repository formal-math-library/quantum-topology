/-
The value of a class on a meridian of a ribbon of a graph in a bordism between decorated
surfaces does not depend on the meridian disc.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.AlgebraicTopology.RelativePath
import Canon.Lemmas.RibbonGraph.DiscFrames

/-!
# Meridians of a ribbon graph in a bordism

The embedding of a ribbon graph in a bordism between decorated surfaces has values in the
interior of the bordism, so a point of its domain outside the drawing goes to a point outside
the graph.  Two meridian discs of one ribbon inside the domain are joined by a continuous family
of small discs across the ribbon, hence a class of the complement of the graph takes the same
value on their boundaries: the condition of compatibility of a decorated cobordism, which asks
for one disc on each ribbon, holds on every one.

## Main results

* `CGP.CobordismGraph.isInteriorPoint_chart`, `CGP.CobordismGraph.chart_notMem_support`.
* `CGP.CobordismGraph.evalLoop_eq_of_isMeridianDisc`: the independence of the disc.
* `CGP.DecoratedCobordism.hasDegree_of_isMeridianDisc`: compatibility on every meridian disc.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set Filter

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

namespace CobordismGraph

variable {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)

/-- The embedding of a ribbon graph in a bordism has its values in the interior: its
differential is invertible and its domain is open in space. -/
theorem isInteriorPoint_chart (h : T.nhd.Nonempty) {q : ℝ × ℝ × ℝ} (hq : q ∈ T.nhd) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (T.chart h q) := by
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.chart h) q :=
    (T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hq)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) q :=
    hs.mdifferentiableAt (by simp)
  obtain ⟨L, hL, -⟩ := T.preservesAt_chart h q hq
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) q) :=
    fun w => ⟨L.symm w, by rw [← hL]; exact L.apply_symm_apply w⟩
  rw [hd.mfderiv] at hsurj
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, range_id, id_eq,
    fderivWithin_univ] at hsurj
  have hdiff : DifferentiableAt ℝ (extChartAt (𝓡∂ (2 + 1)) (T.chart h q) ∘ T.chart h) q := by
    have h1 := (mdifferentiableAt_iff _ _).1 hd |>.2
    simpa [writtenInExtChartAt, differentiableWithinAt_univ, chartAt_self_eq] using h1
  exact hdiff.mem_interior_convex_of_surjective_fderiv (u := univ) univ_mem
    (𝓡∂ (2 + 1)).convex_range (𝓡∂ (2 + 1)).isClosed_range (𝓡∂ (2 + 1)).nonempty_interior
    (fun x _ => ⟨_, rfl⟩) hsurj

omit [NeZero r] in
/-- The points of the two ends of a bordism are boundary points. -/
theorem isBoundaryPoint_end (z : W.carrier) (hz : z ∈ range W.inEnd ∪ range W.outEnd) :
    (𝓡∂ (2 + 1)).IsBoundaryPoint z := by
  show z ∈ (𝓡∂ (2 + 1)).boundary W.carrier
  rw [W.boundary_eq]
  rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact Or.inl ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  · exact Or.inr ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

/-- A point of the domain of the embedding outside the drawing goes to a point outside the
graph. -/
theorem chart_notMem_support (h : T.nhd.Nonempty) {q : ℝ × ℝ × ℝ} (hq : q ∈ T.nhd)
    (hq' : q ∉ T.diagram.support) : T.chart h q ∉ T.support := by
  have hint := T.isInteriorPoint_chart h hq
  have hb : ∀ z ∈ range W.inEnd ∪ range W.outEnd, T.chart h q ≠ z := fun z hz he =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint
      (he ▸ isBoundaryPoint_end z hz)
  rintro ((hx | ⟨x, -, hx⟩) | ⟨x, -, hx⟩)
  · obtain ⟨h', p, ⟨hp, hpc⟩, hpq⟩ := mem_iUnion.1 hx
    exact hq' ((T.injOn_chart h) (T.support_subset_nhd ⟨hp, hpc⟩) hq hpq ▸ hp)
  · exact hb _ (Or.inl ⟨x, rfl⟩) hx.symm
  · exact hb _ (Or.inr ⟨x, rfl⟩) hx.symm

/-- The loop `γ` of the complement of the graph is the image under the embedding of the circle
around `p` with radii `u` and `v`. -/
def IsCircleImage (h : T.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ) {y : ↥(T.support)ᶜ}
    (γ : Path y y) : Prop :=
  ∀ t : unitInterval, (γ t : W.carrier) =
    T.chart h (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)

/-- Along a continuous family of circles in the domain of the embedding which miss the drawing,
a class of the complement of the graph takes one value. -/
theorem evalLoop_eq_of_circle_family {A : Type*} [AddCommGroup A] (B₀ : Set ↥(T.support)ᶜ)
    (c : relativeCohomology ℤ ↥(T.support)ᶜ A B₀ 1) (h : T.nhd.Nonempty)
    {P U V : unitInterval → ℝ × ℝ × ℝ} (hP : Continuous P) (hU : Continuous U) (hV : Continuous V)
    (hmem : ∀ (τ : unitInterval) (x y : ℝ), x ^ 2 + y ^ 2 = 1 →
      P τ + x • U τ + y • V τ ∈ T.nhd ∧ P τ + x • U τ + y • V τ ∉ T.diagram.support)
    {y y' : ↥(T.support)ᶜ} {γ : Path y y} {γ' : Path y' y'}
    (hγ : T.IsCircleImage h (P 0) (U 0) (V 0) γ)
    (hγ' : T.IsCircleImage h (P 1) (U 1) (V 1) γ') :
    relativeCohomology.evalLoop ℤ A B₀ γ c = relativeCohomology.evalLoop ℤ A B₀ γ' c := by
  have hm := fun q : unitInterval × unitInterval => hmem q.1
    (Real.cos (2 * Real.pi * q.2)) (Real.sin (2 * Real.pi * q.2)) (Real.cos_sq_add_sin_sq _)
  let K : C(unitInterval × unitInterval, ↥(T.support)ᶜ) :=
    ⟨fun q => ⟨T.chart h (P q.1 + Real.cos (2 * Real.pi * q.2) • U q.1 +
        Real.sin (2 * Real.pi * q.2) • V q.1), T.chart_notMem_support h (hm q).1 (hm q).2⟩,
      ((T.contMDiffOn_chart h).continuousOn.comp_continuous (by fun_prop)
        fun q => (hm q).1).subtype_mk _⟩
  exact relativeCohomology.evalLoop_eq_of_freeHomotopy B₀ K
    (fun τ => Subtype.ext (by simp [K])) γ γ' (fun t => Subtype.ext (hγ t))
    (fun t => Subtype.ext (hγ' t)) c

/-- A circle in the domain of the embedding which misses the drawing is carried to a loop of the
complement of the graph. -/
theorem exists_isCircleImage (h : T.nhd.Nonempty) {p u v : ℝ × ℝ × ℝ}
    (hmem : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      p + x • u + y • v ∈ T.nhd ∧ p + x • u + y • v ∉ T.diagram.support) :
    ∃ (y : ↥(T.support)ᶜ) (γ : Path y y), T.IsCircleImage h p u v γ := by
  have hm := fun t : unitInterval => hmem (Real.cos (2 * Real.pi * t))
    (Real.sin (2 * Real.pi * t)) (Real.cos_sq_add_sin_sq _)
  let f : C(unitInterval, ↥(T.support)ᶜ) :=
    ⟨fun t => ⟨T.chart h (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v),
        T.chart_notMem_support h (hm t).1 (hm t).2⟩,
      ((T.contMDiffOn_chart h).continuousOn.comp_continuous (by fun_prop)
        fun t => (hm t).1).subtype_mk _⟩
  exact ⟨f 0, ⟨f, rfl, Subtype.ext (by simp [f])⟩, fun t => rfl⟩

/-- **The value on a meridian does not depend on the disc.**  A class of the complement of a
ribbon graph in a bordism, relative to any set, takes the same value on the boundaries of any two
meridian discs of one ribbon that lie in the domain of the embedding. -/
theorem evalLoop_eq_of_isMeridianDisc {A : Type*} [AddCommGroup A] (B₀ : Set ↥(T.support)ᶜ)
    (c : relativeCohomology ℤ ↥(T.support)ᶜ A B₀ 1) {ρ : Fin T.diagram.graph.ribbons}
    {h : T.nhd.Nonempty} {p u v p' u' v' : ℝ × ℝ × ℝ}
    (hd : T.diagram.IsMeridianDisc ρ p u v)
    (hn : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ T.nhd)
    (hd' : T.diagram.IsMeridianDisc ρ p' u' v')
    (hn' : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p' + a • u' + b • v' ∈ T.nhd)
    {y y' : ↥(T.support)ᶜ} {γ : Path y y} {γ' : Path y' y'}
    (hγ : T.IsCircleImage h p u v γ) (hγ' : T.IsCircleImage h p' u' v' γ') :
    relativeCohomology.evalLoop ℤ A B₀ γ c = relativeCohomology.evalLoop ℤ A B₀ γ' c := by
  obtain ⟨s, hs, rfl, havoid, hdet⟩ := hd
  obtain ⟨s', hs', rfl, havoid', hdet'⟩ := hd'
  let σ := outward (T.diagram.graph.dir ρ)
  -- the relation between two frames: the small circles carry one value
  let R : ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → Prop := fun a b =>
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ {z z' : ↥(T.support)ᶜ} (δ : Path z z) (δ' : Path z' z'),
      T.IsCircleImage h (T.diagram.strand ρ a.1) (t • a.2.1) (t • a.2.2) δ →
      T.IsCircleImage h (T.diagram.strand ρ b.1) (t • b.2.1) (t • b.2.2) δ' →
      relativeCohomology.evalLoop ℤ A B₀ δ c = relativeCohomology.evalLoop ℤ A B₀ δ' c
  have hne : ∀ {x : ℝ} {a b : ℝ × ℝ × ℝ},
      0 < det3 a b (σ • deriv (T.diagram.strand ρ) x) →
      det3 a b (deriv (T.diagram.strand ρ) x) ≠ 0 := fun hx h0 => by
    rw [det3_smul_right, h0, mul_zero] at hx
    exact lt_irrefl _ hx
  have hsmall : ∀ {S₀ : unitInterval → ℝ} {U₀ V₀ : unitInterval → ℝ × ℝ × ℝ}, Continuous S₀ →
      Continuous U₀ → Continuous V₀ → (∀ τ, S₀ τ ∈ Ioo (0 : ℝ) 1) →
      (∀ τ, 0 < det3 (U₀ τ) (V₀ τ) (σ • deriv (T.diagram.strand ρ) (S₀ τ))) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (τ : unitInterval) (x y : ℝ), x ^ 2 + y ^ 2 = 1 →
        T.diagram.strand ρ (S₀ τ) + x • t • U₀ τ + y • t • V₀ τ ∈ T.nhd ∧
          T.diagram.strand ρ (S₀ τ) + x • t • U₀ τ + y • t • V₀ τ ∉ T.diagram.support := by
    intro S₀ U₀ V₀ h1 h2 h3 h4 h5
    filter_upwards [T.diagram.eventually_circle_notMem ρ T.isOpen_nhd T.support_subset_nhd h1 h2
      h3 h4 fun τ => hne (h5 τ)] with t ht τ x y hxy
    simpa only [smul_smul, mul_comm x t, mul_comm y t] using ht τ x y hxy
  have hR : R (s, u, v) (s', u', v') := by
    refine T.diagram.frames_rel ρ ?_ ?_ hs hs' hdet hdet'
    · intro a b d hb hbd hab hbd'
      filter_upwards [hab, hbd', hsmall (S₀ := fun _ => b.1) (U₀ := fun _ => b.2.1)
        (V₀ := fun _ => b.2.2) continuous_const continuous_const continuous_const
        (fun _ => hb) (fun _ => hbd)] with t e₁ e₂ e₃ z z' δ δ' hδ hδ'
      obtain ⟨w, ε, hε⟩ := T.exists_isCircleImage h (e₃ 0)
      exact (e₁ δ ε hδ hε).trans (e₂ ε δ' hε hδ')
    · intro S₀ U₀ V₀ hS₀ hU₀ hV₀ hI hpos
      filter_upwards [hsmall hS₀ hU₀ hV₀ hI hpos] with t ht z z' δ δ' hδ hδ'
      exact T.evalLoop_eq_of_circle_family B₀ c h
        ((T.diagram.strand_contDiff ρ).continuous.comp hS₀) (hU₀.const_smul t) (hV₀.const_smul t)
        ht hδ hδ'
  obtain ⟨t, ht, ⟨ht0, ht1⟩⟩ := (hR.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  -- shrink each of the two discs to the radius `t`
  have hshrink : ∀ {x : ℝ} {a b : ℝ × ℝ × ℝ},
      (∀ α β : ℝ, α ^ 2 + β ^ 2 ≤ 1 →
        T.diagram.strand ρ x + α • a + β • b ∈ T.diagram.support → α = 0 ∧ β = 0) →
      (∀ α β : ℝ, α ^ 2 + β ^ 2 ≤ 1 → T.diagram.strand ρ x + α • a + β • b ∈ T.nhd) →
      ∀ {z : ↥(T.support)ᶜ} {δ : Path z z},
        T.IsCircleImage h (T.diagram.strand ρ x) a b δ →
        ∃ (z' : ↥(T.support)ᶜ) (δ' : Path z' z'),
          T.IsCircleImage h (T.diagram.strand ρ x) (t • a) (t • b) δ' ∧
          relativeCohomology.evalLoop ℤ A B₀ δ c = relativeCohomology.evalLoop ℤ A B₀ δ' c := by
    intro x a b hav hnh z δ hδ
    have hall : ∀ (τ : unitInterval) (α β : ℝ), α ^ 2 + β ^ 2 = 1 →
        T.diagram.strand ρ x + α • ((1 - (τ : ℝ)) + τ * t) • a +
            β • ((1 - (τ : ℝ)) + τ * t) • b ∈ T.nhd ∧
          T.diagram.strand ρ x + α • ((1 - (τ : ℝ)) + τ * t) • a +
            β • ((1 - (τ : ℝ)) + τ * t) • b ∉ T.diagram.support := by
      intro τ α β hαβ
      set k := (1 - (τ : ℝ)) + τ * t with hk
      have hk0 : 0 < k := by
        rcases eq_or_lt_of_le τ.2.2 with h0 | h0
        · rw [hk, h0]; linarith
        · have := mul_nonneg τ.2.1 ht0.le
          rw [hk]; linarith
      have hk1 : k ≤ 1 := by rw [hk]; nlinarith [τ.2.1]
      have hle : (α * k) ^ 2 + (β * k) ^ 2 ≤ 1 := by
        have : (α * k) ^ 2 + (β * k) ^ 2 = k ^ 2 := by linear_combination k ^ 2 * hαβ
        rw [this]
        nlinarith
      simp only [smul_smul]
      refine ⟨hnh _ _ hle, fun hm => ?_⟩
      obtain ⟨h1, h2⟩ := hav _ _ hle hm
      have h1' : α = 0 := (mul_eq_zero.1 h1).resolve_right hk0.ne'
      have h2' : β = 0 := (mul_eq_zero.1 h2).resolve_right hk0.ne'
      rw [h1', h2'] at hαβ
      norm_num at hαβ
    obtain ⟨z', δ', hδ'⟩ := T.exists_isCircleImage h (u := t • a) (v := t • b)
      (p := T.diagram.strand ρ x) fun α β hαβ => by simpa using hall 1 α β hαβ
    exact ⟨z', δ', hδ', T.evalLoop_eq_of_circle_family B₀ c h continuous_const
      (U := fun τ : unitInterval => ((1 - (τ : ℝ)) + τ * t) • a)
      (V := fun τ : unitInterval => ((1 - (τ : ℝ)) + τ * t) • b)
      (by fun_prop) (by fun_prop) hall (by simpa using hδ) (by simpa using hδ')⟩
  obtain ⟨z, δ, hδ, e⟩ := hshrink havoid hn hγ
  obtain ⟨z', δ', hδ', e'⟩ := hshrink havoid' hn' hγ'
  exact e.trans ((ht δ δ' hδ hδ').trans e'.symm)

end CobordismGraph

namespace DecoratedCobordism

/-- **Compatibility holds on every meridian disc**: in a decorated cobordism the colour of a
ribbon is homogeneous of minus the value of the class on the boundary of each meridian disc of
the ribbon in the domain of the embedding. -/
theorem hasDegree_of_isMeridianDisc (M : DecoratedCobordism S S')
    (h : M.graph.nhd.Nonempty) {ρ : Fin M.graph.diagram.graph.ribbons} {p u v : ℝ × ℝ × ℝ}
    (hd : M.graph.diagram.IsMeridianDisc ρ p u v)
    (hn : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ M.graph.nhd)
    {y : ↥(M.graph.support)ᶜ} {γ : Path y y} (hγ : M.graph.IsCircleImage h p u v γ) :
    WeightModuleB.hasDegree r
      (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ M.cohomologyClass)
      (M.graph.diagram.colouring.ribbon ρ) := by
  obtain ⟨h', p', u', v', y', γ', hd', hn', hγ', hdeg⟩ := M.compatible ρ
  rwa [M.graph.evalLoop_eq_of_isMeridianDisc _ M.cohomologyClass hd hn hd' hn' hγ hγ']

end DecoratedCobordism

end CGP
