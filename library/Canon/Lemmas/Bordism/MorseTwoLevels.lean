/-
Adapted Morse functions with two critical points: a birth followed by a merge, the sphere and
the handle.
-/
import Canon.Lemmas.Bordism.GradientField
import Canon.Lemmas.Bordism.MorseChartIndex
import Canon.Lemmas.Bordism.MorseGlue
import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.Bordism.PantsUnit

/-!
# Adapted Morse functions with two critical points

The adapted Morse functions of the disc, the cap, the cylinder and the pair of pants glue
(`BordismB.IsGluing.exists_isMorseOn`) to adapted Morse functions with two critical points, on two
different levels:

* a birth followed by a merge, on the cylinder over the circle seen as the disjoint union of the
  disc and the cylinder followed by the pair of pants: a minimum at the level `1 / 4`, where a new
  circle is born, and a saddle at the level `3 / 4`, where it merges with the old one;
* the sphere, the disc followed by the cap: a minimum at the level `1 / 4` and a maximum at the
  level `3 / 4`;
* the handle, the reversed pair of pants followed by the pair of pants: two saddles, at the
  levels `1 / 4` and `3 / 4`.

## Main results

* `Manifold.isLocalMin_comp_iff_of_isLocalDiffeomorphAt`,
  `Manifold.isLocalMax_comp_iff_of_isLocalDiffeomorphAt`: local extrema are carried along local
  diffeomorphisms.
* `BordismB.IsMorseOn.morseIndex_eq_zero_of_isLocalMin`,
  `BordismB.IsMorseOn.morseIndex_eq_two_of_isLocalMax`,
  `BordismB.IsMorseOn.morseIndex_eq_one_of_not_isLocalMin`: the index of a critical point of an
  adapted Morse function on a surface is `0` at a local minimum, `2` at a local maximum and `1`
  at a critical point which is neither.
* `BordismB.exists_isMorseOn_birth_merge`: the birth followed by a merge.
* `BordismB.exists_isMorseOn_glue_disc_cap`: the sphere.
* `BordismB.exists_isMorseOn_glue_copants_pants`: the handle.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {n : WithTop ℕ∞}

/-- **Local minima under a local diffeomorphism.**  If `φ` is a local diffeomorphism at `x`,
then `x` is a local minimum of `f ∘ φ` if and only if `φ x` is a local minimum of `f`. -/
theorem isLocalMin_comp_iff_of_isLocalDiffeomorphAt {φ : M → M'} {x : M}
    (hφ : IsLocalDiffeomorphAt I I' n φ x) {f : M' → ℝ} :
    IsLocalMin (f ∘ φ) x ↔ IsLocalMin f (φ x) := by
  constructor
  · intro h
    have h2 : hφ.localInverse (φ x) = x := hφ.localInverse_left_inv hφ.localInverse_mem_target
    have hcont : ContinuousAt hφ.localInverse (φ x) := hφ.localInverse_contMDiffAt.continuousAt
    have h3 : ∀ᶠ y in 𝓝 (φ x), (f ∘ φ) x ≤ (f ∘ φ) (hφ.localInverse y) := by
      have h4 : ∀ᶠ z in 𝓝 (hφ.localInverse (φ x)), (f ∘ φ) x ≤ (f ∘ φ) z := by
        rw [h2]
        exact h
      exact hcont.eventually h4
    filter_upwards [h3, hφ.localInverse_eventuallyEq_right] with y hy hy'
    have hy'' : φ (hφ.localInverse y) = y := hy'
    show f (φ x) ≤ f y
    rw [← hy'']
    exact hy
  · intro h
    exact h.comp_continuous hφ.contMDiffAt.continuousAt

/-- **Local maxima under a local diffeomorphism.**  If `φ` is a local diffeomorphism at `x`,
then `x` is a local maximum of `f ∘ φ` if and only if `φ x` is a local maximum of `f`. -/
theorem isLocalMax_comp_iff_of_isLocalDiffeomorphAt {φ : M → M'} {x : M}
    (hφ : IsLocalDiffeomorphAt I I' n φ x) {f : M' → ℝ} :
    IsLocalMax (f ∘ φ) x ↔ IsLocalMax f (φ x) := by
  constructor
  · intro h
    have h2 : hφ.localInverse (φ x) = x := hφ.localInverse_left_inv hφ.localInverse_mem_target
    have hcont : ContinuousAt hφ.localInverse (φ x) := hφ.localInverse_contMDiffAt.continuousAt
    have h3 : ∀ᶠ y in 𝓝 (φ x), (f ∘ φ) (hφ.localInverse y) ≤ (f ∘ φ) x := by
      have h4 : ∀ᶠ z in 𝓝 (hφ.localInverse (φ x)), (f ∘ φ) z ≤ (f ∘ φ) x := by
        rw [h2]
        exact h
      exact hcont.eventually h4
    filter_upwards [h3, hφ.localInverse_eventuallyEq_right] with y hy hy'
    have hy'' : φ (hφ.localInverse y) = y := hy'
    show f y ≤ f (φ x)
    rw [← hy'']
    exact hy
  · intro h
    exact h.comp_continuous hφ.contMDiffAt.continuousAt

end Manifold

namespace BordismB

variable {M N P : ClosedOrientedManifold 1}

/-! ### The index and the type of a critical point -/

section Index

variable {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}

/-- In a Morse chart with two positive signs the critical point is a local minimum. -/
theorem IsMorseChart.isLocalMin {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}
    {χ : OpenPartialHomeomorph W.carrier ℂ} {p : W.carrier} {r ε₁ ε₂ : ℝ}
    (h : IsMorseChart W f X χ p r ε₁ ε₂) (h₁ : ε₁ = 1) (h₂ : ε₂ = 1) : IsLocalMin f p := by
  filter_upwards [χ.open_source.mem_nhds h.mem_source] with y hy
  have h1 := h.apply_symm (χ y) (χ.map_source hy)
  rw [χ.left_inv hy, h₁, h₂] at h1
  rw [h1]
  nlinarith [sq_nonneg (χ y).re, sq_nonneg (χ y).im]

/-- In a Morse chart with two negative signs the critical point is a local maximum. -/
theorem IsMorseChart.isLocalMax {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}
    {χ : OpenPartialHomeomorph W.carrier ℂ} {p : W.carrier} {r ε₁ ε₂ : ℝ}
    (h : IsMorseChart W f X χ p r ε₁ ε₂) (h₁ : ε₁ = -1) (h₂ : ε₂ = -1) : IsLocalMax f p := by
  filter_upwards [χ.open_source.mem_nhds h.mem_source] with y hy
  have h1 := h.apply_symm (χ y) (χ.map_source hy)
  rw [χ.left_inv hy, h₁, h₂] at h1
  rw [h1]
  nlinarith [sq_nonneg (χ y).re, sq_nonneg (χ y).im]

/-- In a Morse chart whose first sign is negative the critical point is not a local minimum:
the function decreases along the first axis. -/
theorem IsMorseChart.not_isLocalMin {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}
    {χ : OpenPartialHomeomorph W.carrier ℂ} {p : W.carrier} {r ε₁ ε₂ : ℝ}
    (h : IsMorseChart W f X χ p r ε₁ ε₂) (h₁ : ε₁ = -1) : ¬ IsLocalMin f p := by
  intro hmin
  have h0 : (0 : ℂ) ∈ χ.target := by
    rw [h.target_eq]
    exact Metric.mem_ball_self h.pos
  have hp : χ.symm 0 = p := by
    rw [← h.apply_eq]
    exact χ.left_inv h.mem_source
  have hcont : ContinuousAt χ.symm (0 : ℂ) := χ.symm.continuousAt h0
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), f p ≤ f (χ.symm z) := by
    have h4 : ∀ᶠ y in 𝓝 (χ.symm 0), f p ≤ f y := by
      rw [hp]
      exact hmin
    exact hcont.eventually h4
  have h5 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ χ.target := χ.open_target.mem_nhds h0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h3.and h5)
  have hz : dist ((δ / 2 : ℝ) : ℂ) 0 < δ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hle, hmem⟩ := hball hz
  rw [h.apply_symm _ hmem, h₁] at hle
  simp only [Complex.ofReal_re, Complex.ofReal_im] at hle
  nlinarith [sq_pos_of_pos (half_pos hδ)]

/-- In a Morse chart whose second sign is positive the critical point is not a local maximum:
the function increases along the second axis. -/
theorem IsMorseChart.not_isLocalMax {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}
    {χ : OpenPartialHomeomorph W.carrier ℂ} {p : W.carrier} {r ε₁ ε₂ : ℝ}
    (h : IsMorseChart W f X χ p r ε₁ ε₂) (h₂ : ε₂ = 1) : ¬ IsLocalMax f p := by
  intro hmax
  have h0 : (0 : ℂ) ∈ χ.target := by
    rw [h.target_eq]
    exact Metric.mem_ball_self h.pos
  have hp : χ.symm 0 = p := by
    rw [← h.apply_eq]
    exact χ.left_inv h.mem_source
  have hcont : ContinuousAt χ.symm (0 : ℂ) := χ.symm.continuousAt h0
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), f (χ.symm z) ≤ f p := by
    have h4 : ∀ᶠ y in 𝓝 (χ.symm 0), f y ≤ f p := by
      rw [hp]
      exact hmax
    exact hcont.eventually h4
  have h5 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ χ.target := χ.open_target.mem_nhds h0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h3.and h5)
  have hz : dist (((δ / 2 : ℝ) : ℂ) * Complex.I) 0 < δ := by
    rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  obtain ⟨hle, hmem⟩ := hball hz
  rw [h.apply_symm _ hmem, h₂] at hle
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im] at hle
  nlinarith [sq_pos_of_pos (half_pos hδ)]

/-- **The index of a minimum.**  A critical point of an adapted Morse function on a surface
which is a local minimum has index `0`. -/
theorem IsMorseOn.morseIndex_eq_zero_of_isLocalMin (h : IsMorseOn W f a b) {p : W.carrier}
    (hp : p ∈ criticalSet W f) (hmin : IsLocalMin f p) :
    Manifold.morseIndexB (𝓡∂ 2) f p = 0 := by
  obtain ⟨X, -, hcharts⟩ := h.exists_isGradientLike
  obtain ⟨χ, r, ε₁, ε₂, hχ⟩ := hcharts p hp
  rw [hχ.morseIndex_eq]
  rcases hχ.sign₁ with h₁ | h₁
  · have h₂ : ε₂ = 1 := by
      rcases hχ.sign₂ with h₂ | h₂
      · exact h₂
      · have := hχ.le
        rw [h₁, h₂] at this
        norm_num at this
    rw [h₁, h₂]
    norm_num
  · exact absurd hmin (hχ.not_isLocalMin h₁)

/-- **The index of a maximum.**  A critical point of an adapted Morse function on a surface
which is a local maximum has index `2`. -/
theorem IsMorseOn.morseIndex_eq_two_of_isLocalMax (h : IsMorseOn W f a b) {p : W.carrier}
    (hp : p ∈ criticalSet W f) (hmax : IsLocalMax f p) :
    Manifold.morseIndexB (𝓡∂ 2) f p = 2 := by
  obtain ⟨X, -, hcharts⟩ := h.exists_isGradientLike
  obtain ⟨χ, r, ε₁, ε₂, hχ⟩ := hcharts p hp
  rw [hχ.morseIndex_eq]
  rcases hχ.sign₂ with h₂ | h₂
  · exact absurd hmax (hχ.not_isLocalMax h₂)
  · have h₁ : ε₁ = -1 := by
      rcases hχ.sign₁ with h₁ | h₁
      · have := hχ.le
        rw [h₁, h₂] at this
        norm_num at this
      · exact h₁
    rw [h₁, h₂]
    norm_num

/-- **The index of a saddle.**  A critical point of an adapted Morse function on a surface which
is neither a local minimum nor a local maximum has index `1`. -/
theorem IsMorseOn.morseIndex_eq_one_of_not_isLocalMin (h : IsMorseOn W f a b) {p : W.carrier}
    (hp : p ∈ criticalSet W f) (hmin : ¬ IsLocalMin f p) (hmax : ¬ IsLocalMax f p) :
    Manifold.morseIndexB (𝓡∂ 2) f p = 1 := by
  obtain ⟨X, -, hcharts⟩ := h.exists_isGradientLike
  obtain ⟨χ, r, ε₁, ε₂, hχ⟩ := hcharts p hp
  rw [hχ.morseIndex_eq]
  rcases hχ.sign₁ with h₁ | h₁
  · rcases hχ.sign₂ with h₂ | h₂
    · exact absurd (hχ.isLocalMin h₁ h₂) hmin
    · have := hχ.le
      rw [h₁, h₂] at this
      norm_num at this
  · rcases hχ.sign₂ with h₂ | h₂
    · rw [h₁, h₂]
      norm_num
    · exact absurd (hχ.isLocalMax h₁ h₂) hmax

end Index

/-! ### Local extrema of a glued function -/

section Glue

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- A critical point of an adapted Morse function of the first piece of a gluing is a local
minimum of a function `F` of the gluing if and only if it is one of `F ∘ j₁`. -/
theorem IsGluing.isLocalMin_left_iff (h : IsGluing W₁ W₂ X j₁ j₂) {F₁ : W₁.carrier → ℝ}
    {a c : ℝ} (h₁ : IsMorseOn W₁ F₁ a c) {w : W₁.carrier} (hw : w ∈ criticalSet W₁ F₁)
    (F : X.carrier → ℝ) : IsLocalMin (F ∘ j₁) w ↔ IsLocalMin F (j₁ w) :=
  Manifold.isLocalMin_comp_iff_of_isLocalDiffeomorphAt (h.isLocalDiffeomorphAt_left w fun hmem =>
    h₁.not_mem_boundary_of_mem_criticalSet hw (by rw [W₁.boundary_eq]; exact Or.inr hmem))

/-- A critical point of an adapted Morse function of the first piece of a gluing is a local
maximum of a function `F` of the gluing if and only if it is one of `F ∘ j₁`. -/
theorem IsGluing.isLocalMax_left_iff (h : IsGluing W₁ W₂ X j₁ j₂) {F₁ : W₁.carrier → ℝ}
    {a c : ℝ} (h₁ : IsMorseOn W₁ F₁ a c) {w : W₁.carrier} (hw : w ∈ criticalSet W₁ F₁)
    (F : X.carrier → ℝ) : IsLocalMax (F ∘ j₁) w ↔ IsLocalMax F (j₁ w) :=
  Manifold.isLocalMax_comp_iff_of_isLocalDiffeomorphAt (h.isLocalDiffeomorphAt_left w fun hmem =>
    h₁.not_mem_boundary_of_mem_criticalSet hw (by rw [W₁.boundary_eq]; exact Or.inr hmem))

/-- A critical point of an adapted Morse function of the second piece of a gluing is a local
minimum of a function `F` of the gluing if and only if it is one of `F ∘ j₂`. -/
theorem IsGluing.isLocalMin_right_iff (h : IsGluing W₁ W₂ X j₁ j₂) {F₂ : W₂.carrier → ℝ}
    {c b : ℝ} (h₂ : IsMorseOn W₂ F₂ c b) {w : W₂.carrier} (hw : w ∈ criticalSet W₂ F₂)
    (F : X.carrier → ℝ) : IsLocalMin (F ∘ j₂) w ↔ IsLocalMin F (j₂ w) :=
  Manifold.isLocalMin_comp_iff_of_isLocalDiffeomorphAt (h.isLocalDiffeomorphAt_right w fun hmem =>
    h₂.not_mem_boundary_of_mem_criticalSet hw (by rw [W₂.boundary_eq]; exact Or.inl hmem))

/-- A critical point of an adapted Morse function of the second piece of a gluing is a local
maximum of a function `F` of the gluing if and only if it is one of `F ∘ j₂`. -/
theorem IsGluing.isLocalMax_right_iff (h : IsGluing W₁ W₂ X j₁ j₂) {F₂ : W₂.carrier → ℝ}
    {c b : ℝ} (h₂ : IsMorseOn W₂ F₂ c b) {w : W₂.carrier} (hw : w ∈ criticalSet W₂ F₂)
    (F : X.carrier → ℝ) : IsLocalMax (F ∘ j₂) w ↔ IsLocalMax F (j₂ w) :=
  Manifold.isLocalMax_comp_iff_of_isLocalDiffeomorphAt (h.isLocalDiffeomorphAt_right w fun hmem =>
    h₂.not_mem_boundary_of_mem_criticalSet hw (by rw [W₂.boundary_eq]; exact Or.inl hmem))

end Glue

/-! ### A birth followed by a merge, the sphere and the handle -/

section Examples

open ClosedOrientedManifold

/-- **A birth followed by a merge.**  The cylinder over the circle, its incoming end read
through the identification `∅ ⊔ S¹ ≃ S¹`, has an adapted Morse function with exactly two
critical points: a local minimum `p` on the level `1 / 4` and a saddle `q` on the level
`3 / 4`.  It is glued from the functions of the disc, the cylinder and the pair of pants along
the unit law of the pair of pants: below the level `1 / 2` the surface is the disjoint union of
a disc and a cylinder, above it a pair of pants. -/
theorem exists_isMorseOn_birth_merge :
    ∃ (F : ((cylinder circle).relabelIn (emptySum circle) (preserves_emptySum circle)).carrier →
        ℝ) (p q : ((cylinder circle).relabelIn (emptySum circle)
          (preserves_emptySum circle)).carrier),
      IsMorseOn ((cylinder circle).relabelIn (emptySum circle) (preserves_emptySum circle))
        F 0 1 ∧
      criticalSet ((cylinder circle).relabelIn (emptySum circle) (preserves_emptySum circle))
        F = {p, q} ∧
      F p = 1 / 4 ∧ F q = 3 / 4 ∧ IsLocalMin F p ∧ ¬ IsLocalMin F q ∧ ¬ IsLocalMax F q := by
  obtain ⟨j₁, j₂, hgl⟩ := exists_isGluing_disc_cylinder_pants
  obtain ⟨Fd, pd, hFd, hcd, hvd, hmind⟩ :=
    exists_isMorseOn_disc (a := 0) (c := 1 / 4) (t := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Fc, hFc, hcc⟩ := exists_isMorseOn_cylinder circle (a := 0) (t := 1 / 2) (by norm_num)
  obtain ⟨Fp, pp, σ, hFp, hcp, hvp, hminp, hmaxp, -⟩ :=
    exists_isMorseOn_pants (a := 1 / 2) (c := 3 / 4) (t := 1) (by norm_num) (by norm_num)
  have hsum : IsMorseOn (disc.sum (cylinder circle)) (Sum.elim Fd Fc) 0 (1 / 2) := hFd.sum hFc
  have hcs : criticalSet (disc.sum (cylinder circle)) (Sum.elim Fd Fc) = {Sum.inl pd} := by
    rw [criticalSet_sum hFd hFc, hcd, hcc, image_empty, union_empty, image_singleton]
    rfl
  obtain ⟨F, hF, hF₁, hF₂, hcrit⟩ := hgl.exists_isMorseOn hsum hFp
  have hpd : (Sum.inl pd : (disc.sum (cylinder circle)).carrier) ∈
      criticalSet (disc.sum (cylinder circle)) (Sum.elim Fd Fc) := by
    rw [hcs]
    exact mem_singleton _
  have hpp : pp ∈ criticalSet pants Fp := by
    rw [hcp]
    exact mem_singleton _
  have hc₁ : F ∘ j₁ = Sum.elim Fd Fc := funext hF₁
  have hc₂ : F ∘ j₂ = Fp := funext hF₂
  refine ⟨F, j₁ (Sum.inl pd), j₂ pp, hF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcrit, hcs, hcp]
    ext x
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · rw [mem_singleton_iff.1 hw]
        exact Or.inl rfl
      · rw [mem_singleton_iff.1 hw]
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨_, rfl, rfl⟩
      · exact Or.inr ⟨_, rfl, rfl⟩
  · exact (hF₁ _).trans hvd
  · rw [hF₂]
    exact hvp
  · refine (hgl.isLocalMin_left_iff hsum hpd F).1 ?_
    rw [hc₁]
    have h4 : IsLocalMin (Sum.elim Fd Fc : disc.carrier ⊕ (cylinder circle).carrier → ℝ)
        (Sum.inl pd) := by
      show ∀ᶠ x in 𝓝 (Sum.inl pd : disc.carrier ⊕ (cylinder circle).carrier), _
      rw [nhds_inl, Filter.eventually_map]
      exact hmind
    exact h4
  · intro hmin
    have h3 := (hgl.isLocalMin_right_iff hFp hpp F).2 hmin
    rw [hc₂] at h3
    exact hminp h3
  · intro hmax
    have h3 := (hgl.isLocalMax_right_iff hFp hpp F).2 hmax
    rw [hc₂] at h3
    exact hmaxp h3

/-- **The sphere.**  The disc glued with the cap, a closed surface, has an adapted Morse function
with exactly two critical points: a local minimum `p` on the level `1 / 4` and a local maximum
`q` on the level `3 / 4`. -/
theorem exists_isMorseOn_glue_disc_cap :
    ∃ (F : (glue disc cap).carrier → ℝ) (p q : (glue disc cap).carrier),
      IsMorseOn (glue disc cap) F 0 1 ∧ criticalSet (glue disc cap) F = {p, q} ∧
      F p = 1 / 4 ∧ F q = 3 / 4 ∧ IsLocalMin F p ∧ IsLocalMax F q := by
  have hgl := isGluing_glue disc cap
  obtain ⟨Fd, pd, hFd, hcd, hvd, hmind⟩ :=
    exists_isMorseOn_disc (a := 0) (c := 1 / 4) (t := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Fc, pc, hFc, hcc, hvc, hmaxc⟩ :=
    exists_isMorseOn_cap (a := 1 / 2) (c := 3 / 4) (t := 1) (by norm_num) (by norm_num)
  obtain ⟨F, hF, hF₁, hF₂, hcrit⟩ := hgl.exists_isMorseOn hFd hFc
  have hpd : pd ∈ criticalSet disc Fd := by
    rw [hcd]
    exact mem_singleton _
  have hpc : pc ∈ criticalSet cap Fc := by
    rw [hcc]
    exact mem_singleton _
  have hc₁ : F ∘ glueInl disc cap = Fd := funext hF₁
  have hc₂ : F ∘ glueInr disc cap = Fc := funext hF₂
  refine ⟨F, glueInl disc cap pd, glueInr disc cap pc, hF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcrit, hcd, hcc]
    ext x
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · rw [mem_singleton_iff.1 hw]
        exact Or.inl rfl
      · rw [mem_singleton_iff.1 hw]
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨_, rfl, rfl⟩
      · exact Or.inr ⟨_, rfl, rfl⟩
  · rw [hF₁]
    exact hvd
  · rw [hF₂]
    exact hvc
  · refine (hgl.isLocalMin_left_iff hFd hpd F).1 ?_
    rw [hc₁]
    exact hmind
  · refine (hgl.isLocalMax_right_iff hFc hpc F).1 ?_
    rw [hc₂]
    exact hmaxc

/-- **A handle.**  The reversed pair of pants glued with the pair of pants, a surface of genus
one from the circle to the circle, has an adapted Morse function with exactly two critical
points, both saddles: `p` on the level `1 / 4`, where the circle splits in two, and `q` on the
level `3 / 4`, where the two circles merge again. -/
theorem exists_isMorseOn_glue_copants_pants :
    ∃ (F : (glue copants pants).carrier → ℝ) (p q : (glue copants pants).carrier),
      IsMorseOn (glue copants pants) F 0 1 ∧ criticalSet (glue copants pants) F = {p, q} ∧
      F p = 1 / 4 ∧ F q = 3 / 4 ∧ ¬ IsLocalMin F p ∧ ¬ IsLocalMax F p ∧
      ¬ IsLocalMin F q ∧ ¬ IsLocalMax F q := by
  have hgl := isGluing_glue copants pants
  obtain ⟨Fc, pc, hFc, hcc, hvc, hminc, hmaxc⟩ :=
    exists_isMorseOn_copants (a := 0) (c := 1 / 4) (t := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Fp, pp, σ, hFp, hcp, hvp, hminp, hmaxp, -⟩ :=
    exists_isMorseOn_pants (a := 1 / 2) (c := 3 / 4) (t := 1) (by norm_num) (by norm_num)
  obtain ⟨F, hF, hF₁, hF₂, hcrit⟩ := hgl.exists_isMorseOn hFc hFp
  have hpc : pc ∈ criticalSet copants Fc := by
    rw [hcc]
    exact mem_singleton _
  have hpp : pp ∈ criticalSet pants Fp := by
    rw [hcp]
    exact mem_singleton _
  have hc₁ : F ∘ glueInl copants pants = Fc := funext hF₁
  have hc₂ : F ∘ glueInr copants pants = Fp := funext hF₂
  refine ⟨F, glueInl copants pants pc, glueInr copants pants pp, hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcrit, hcc, hcp]
    ext x
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · rw [mem_singleton_iff.1 hw]
        exact Or.inl rfl
      · rw [mem_singleton_iff.1 hw]
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨_, rfl, rfl⟩
      · exact Or.inr ⟨_, rfl, rfl⟩
  · rw [hF₁]
    exact hvc
  · rw [hF₂]
    exact hvp
  · intro hmin
    have h3 := (hgl.isLocalMin_left_iff hFc hpc F).2 hmin
    rw [hc₁] at h3
    exact hminc h3
  · intro hmax
    have h3 := (hgl.isLocalMax_left_iff hFc hpc F).2 hmax
    rw [hc₁] at h3
    exact hmaxc h3
  · intro hmin
    have h3 := (hgl.isLocalMin_right_iff hFp hpp F).2 hmin
    rw [hc₂] at h3
    exact hminp h3
  · intro hmax
    have h3 := (hgl.isLocalMax_right_iff hFp hpp F).2 hmax
    rw [hc₂] at h3
    exact hmaxp h3

end Examples

end BordismB
