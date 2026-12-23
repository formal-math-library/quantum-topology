import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.Checks.Heegaard.Transverse
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.HeegaardFloer.CliffordFrame
import Canon.Lemmas.HeegaardFloer.CliffordSurface
import Canon.Lemmas.HeegaardFloer.SphereCrossing
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.HeegaardFloer.SphereDiagram
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.PointedCliffordBasepoint
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.Neg
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.ComplementaryLemmas.HeegaardSurface.GeneralPosition

/-!
# Tests for complex structures on Heegaard surfaces and for diagrams with one

* The velocity of a closed curve on a Riemann surface: the unit circle of the complex plane has
  velocity `i s` at the point `s`; on the torus of two angles the circles of the first and of
  the second angle have the velocities `1` and `i`; a curve run backwards has the opposite
  velocity, and a change of the complex coordinate keeps the sign of a frame of two velocities.
* A complex structure on a Heegaard surface: the Riemann surface is compact and not empty, so
  the plane is none; it is smoothly embedded in the sense of Mathlib; the sign of any crossing
  on the surface is read from the complex structure; it is none for the opposite orientation of
  the manifold or for the handlebodies exchanged, as soon as two curves cross on the surface.
  The two hemispheres of the 3-sphere with the Riemann sphere, and the two solid tori with the
  torus of two angles, are examples; the conjugate structure and a map with a stop are not.  A
  shear of the torus gives an example which is smooth and not analytic.  A smooth embedding onto
  the surface is one exactly when it orients the surface as the boundary of `H₁`.
* A diagram with a complex structure: with one basepoint it is a Heegaard diagram in the sense
  of the first source with smooth circles in general position, a basepoint and a complex
  structure; in genus zero with one basepoint only the last two are left.  The circles are the
  images of unique closed curves of the Riemann surface, which are simple, smooth and nowhere
  stop; a lower and an upper curve meet exactly at the crossings, where their velocities are
  linearly independent, with the sign of the crossing as orientation.  General position says just
  that the curves are smooth and have linearly independent velocities at all common points.  The
  directions of the circles do not matter.
* The standard diagram of genus one of the 3-sphere is an example, with the curves of velocity
  `1` and `i` crossing with sign `1`; it is none for the opposite orientation, for exchanged
  solid tori, for the conjugate structure, for a circle run with a stop, or for smooth circles
  which touch.
-/

namespace HeegaardFloer

open scoped Manifold ContDiff Real
open Set Metric Manifold3

section Velocity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Value (the unit circle of the plane). The unit circle of the complex plane, run
anticlockwise, has velocity `i s` at its point `s`. -/
theorem velocity_coe (s : Circle) : velocity (fun u : Circle => (u : ℂ)) s = Complex.I * s := by
  have h1 : HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I)) 0 :=
    HasDerivAt.cexp (HasDerivAt.mul_const (HasDerivAt.ofReal_comp (hasDerivAt_id 0)) Complex.I)
  have h2 : HasDerivAt (fun θ : ℝ => (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      ((s : ℂ) * (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I))) 0 :=
    HasDerivAt.const_mul (s : ℂ) h1
  have h3 : velocity (fun u : Circle => (u : ℂ)) s =
      deriv (fun θ : ℝ => (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) 0 := rfl
  rw [h3, h2.deriv]
  simp [mul_comm]

/-- Value (the complex coordinate of the torus of two angles). The torus of two angles is the
product of two circles; its chart at the point `(u₀, v₀)` sends the point `(u, v)` to
`arg (u / u₀) + i arg (v / v₀)`, the first angle as real part and the second angle as imaginary
part. -/
theorem chartAt_angleTorus (u₀ v₀ u v : Circle) :
    chartAt ℂ (AngleTorus.mk u₀ v₀) (AngleTorus.mk u v) =
      (((u / u₀ : Circle) : ℂ).arg : ℂ) + (((v / v₀ : Circle) : ℂ).arg : ℂ) * Complex.I :=
  AngleTorus.chartAt_mk_apply u₀ v₀ u v

/-- Value (the torus of two angles). On the torus of two angles the circle `u ↦ (u, v₀)` has
velocity `1` at every point. -/
theorem velocity_angleTorus_fst (v₀ s : Circle) :
    velocity (fun u => AngleTorus.mk u v₀) s = 1 :=
  AngleTorus.deriv_chartAt_fst v₀ s

/-- Value (the torus of two angles). On the torus of two angles the circle `u ↦ (u₀, u)` has
velocity `i` at every point. -/
theorem velocity_angleTorus_snd (u₀ t : Circle) :
    velocity (fun u => AngleTorus.mk u₀ u) t = Complex.I :=
  AngleTorus.deriv_chartAt_snd u₀ t

/-- Property (direction). A curve run backwards has the opposite velocity. -/
theorem velocity_inv (c : Circle → S) (s : Circle) :
    velocity (fun u => c u⁻¹) s = -velocity c s⁻¹ := by
  have h : (fun θ : ℝ => chartAt ℂ (c s⁻¹) (c (s * Circle.exp θ)⁻¹)) =
      fun θ : ℝ => (fun θ' : ℝ => chartAt ℂ (c s⁻¹) (c (s⁻¹ * Circle.exp θ'))) (-θ) := by
    funext θ
    rw [mul_inv, ← Circle.exp_neg]
  change deriv (fun θ : ℝ => chartAt ℂ (c s⁻¹) (c (s * Circle.exp θ)⁻¹)) 0 = _
  rw [h]
  refine (deriv_comp_neg (fun θ' : ℝ => chartAt ℂ (c s⁻¹) (c (s⁻¹ * Circle.exp θ'))) 0).trans ?_
  rw [neg_zero]
  rfl

/-- Property (the frame does not depend on the complex coordinate). A change of the complex
coordinate multiplies the two velocities at a point by the same non-zero complex number, and
this keeps the sign of the frame they form. -/
theorem im_conj_mul_mul_mul (l v v' : ℂ) :
    ((starRingEnd ℂ) (l * v) * (l * v')).im = ‖l‖ ^ 2 * ((starRingEnd ℂ) v * v').im := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [map_mul, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end Velocity

section Surface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {o : Manifold.Orientation I M} {g : ℕ} {H₁ H₂ : Set M} {ι : S → M}

/-- Property (compactness). The Riemann surface of a complex structure on a Heegaard surface is
compact. -/
theorem IsSurfaceComplexStructure.compactSpace
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) : CompactSpace S := by
  have hs := h.isHeegaardSplitting
  have hc : IsCompact (H₁ ∩ H₂) := hs.isCompact_fst.inter_right hs.isClosed_snd
  rw [← h.range_eq, ← image_univ] at hc
  exact ⟨h.isEmbedding.isInducing.isCompact_iff.2 hc⟩

/-- Property (the surface has points). The Riemann surface of a complex structure on a Heegaard
surface is not empty. -/
theorem IsSurfaceComplexStructure.nonempty
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) : Nonempty S := by
  obtain ⟨x, hx⟩ := h.isHeegaardSplitting.inter_nonempty
  rw [← h.range_eq] at hx
  obtain ⟨p, -⟩ := hx
  exact ⟨p⟩

/-- Non-example (a surface which is not closed). The complex plane is not a complex structure on
a Heegaard surface, however it is mapped into the manifold: it is not compact. -/
theorem not_isSurfaceComplexStructure_plane (ι : ℂ → M) :
    ¬ IsSurfaceComplexStructure o g H₁ H₂ ι := fun h =>
  not_compactSpace_iff.2 inferInstance h.compactSpace

/-- Non-example (an image off the surface). When a point of the Heegaard surface is missed by
`ι`, it is no complex structure on the surface. -/
theorem not_isSurfaceComplexStructure_of_notMem {x : M} (hx : x ∈ H₁ ∩ H₂) (hx' : x ∉ range ι) :
    ¬ IsSurfaceComplexStructure o g H₁ H₂ ι := fun h => hx' (h.range_eq ▸ hx)

/-- Property (an immersion). The image in the three-manifold of a closed curve of the Riemann
surface which is differentiable with non-zero velocity at a parameter has a non-zero derivative
there: the map `ι` stops no curve. -/
theorem IsSurfaceComplexStructure.mfderiv_comp_ne_zero
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) {c : Circle → S} {θ : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (Circle.exp θ)) θ)
    (hv : velocity c (Circle.exp θ) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I (fun θ : ℝ => ι (c (Circle.exp θ))) θ ≠ 0 :=
  SmoothEmbedding.mfderiv_comp_ne_zero_of_injective (f := ι)
    (γ := fun θ : ℝ => c (Circle.exp θ)) ((h.contMDiff _).mdifferentiableAt (by simp)) hc
    (h.injective_mfderiv _)
    fun h0 => hv (SmoothEmbedding.deriv_chartAt_eq_zero_of_mfderiv_eq_zero hc h0)

/-- Value (the sign of a crossing, read on the Riemann surface). Two closed curves on the
Riemann surface whose images cross with the sign `ε` in the manifold, at parameters where they
have non-zero velocities, cross with `ε = 1` exactly when the velocity of the first curve
followed by that of the second is a positive frame of the Riemann surface. -/
theorem IsSurfaceComplexStructure.sign_eq_one_iff
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) {c c' : Circle → S} {s t : Circle}
    {ε : ℤˣ} (hv : velocity c s ≠ 0) (hv' : velocity c' t ≠ 0)
    (hc : IsHeegaardCrossing o H₁ H₂ (ι ∘ c) (ι ∘ c') s t ε) :
    ε = 1 ↔ 0 < ((starRingEnd ℂ) (velocity c s) * velocity c' t).im := by
  have h1 := h.frame c c' s t ε hv hv' hc
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using h1
  · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
    exact ⟨fun h2 => absurd h2 (by decide), fun h2 => absurd h2 (by linarith)⟩

/-- Non-example (the opposite orientation of the manifold). When the images of two closed curves
on the Riemann surface cross with a sign, at parameters where the curves have non-zero
velocities, a complex structure on a Heegaard surface is none for the opposite orientation of
the manifold. -/
theorem IsSurfaceComplexStructure.not_neg_orientation
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) {c c' : Circle → S} {s t : Circle}
    {ε : ℤˣ} (hv : velocity c s ≠ 0) (hv' : velocity c' t ≠ 0)
    (hc : IsHeegaardCrossing o H₁ H₂ (ι ∘ c) (ι ∘ c') s t ε) :
    ¬ IsSurfaceComplexStructure (-o) g H₁ H₂ ι := fun h' => by
  have h1 := h.frame c c' s t ε hv hv' hc
  have h2 := h'.frame c c' s t (-ε) hv hv' hc.neg_orientation
  rw [Units.val_neg, Int.cast_neg, neg_mul] at h2
  linarith

/-- Non-example (the two handlebodies exchanged). When the images of two closed curves on the
Riemann surface cross with a sign, at parameters where the curves have non-zero velocities, a
complex structure on a Heegaard surface is none for the splitting with the two handlebodies
exchanged: the surface is oriented as the boundary of the lower handlebody. -/
theorem IsSurfaceComplexStructure.not_symm
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) {c c' : Circle → S} {s t : Circle}
    {ε : ℤˣ} (hv : velocity c s ≠ 0) (hv' : velocity c' t ≠ 0)
    (hc : IsHeegaardCrossing o H₁ H₂ (ι ∘ c) (ι ∘ c') s t ε) :
    ¬ IsSurfaceComplexStructure o g H₂ H₁ ι := fun h' => by
  have h1 := h.frame c c' s t ε hv hv' hc
  have h2 := h'.frame c' c t s ε hv' hv hc.symm
  have h3 : ((starRingEnd ℂ) (velocity c' t) * velocity c s).im =
      -((starRingEnd ℂ) (velocity c s) * velocity c' t).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [h3, mul_neg] at h2
  linarith

end Surface

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {o : Manifold.Orientation I M} {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M} {ι : S → M}
  {a b : Fin (g + k - 1) → Circle → S}

/-- Property (the diagram of the source, one basepoint). With one basepoint the notion says: a
Heegaard diagram of genus `g` with `g` circles of each kind, whose circles are smooth and meet
transversally, a point of the surface off all circles, and a complex structure on the surface. -/
theorem isComplexHeegaardDiagram_one_iff {α β : Fin g → Circle → M} {w : Fin 1 → M} :
    IsComplexHeegaardDiagram o g 1 H₁ H₂ α β w ι ↔
      (IsHeegaardDiagram g H₁ H₂ α β ∧ w 0 ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β) ∧
        ∀ p ∈ circleSet α ∩ circleSet β,
          ∃ c, IsCrossingChart (H₁ ∩ H₂) (circleSet α) (circleSet β) p c) ∧
      IsSurfaceComplexStructure o g H₁ H₂ ι ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) I ∞ (α i) ∧
        Manifold.IsSmoothEmbedding (𝓡 1) I ∞ (β i)) ∧
      ∀ i j s t, α i s = β j t → ∃ ε, IsHeegaardCrossing o H₁ H₂ (α i) (β j) s t ε := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := isPointedHeegaardDiagram_one_iff.1 h.isPointed
    exact ⟨⟨h1, h3, h2⟩, h.complexStructure,
      fun i => ⟨h.lower_isSmoothEmbedding i, h.upper_isSmoothEmbedding i⟩, h.exists_crossing⟩
  · rintro ⟨⟨h1, h3, h2⟩, hs, hsm, hx⟩
    exact ⟨isPointedHeegaardDiagram_one_iff.2 ⟨h1, h2, h3⟩, hs, fun i => (hsm i).1,
      fun i => (hsm i).2, hx⟩

/-- Property (genus zero, one basepoint). In genus zero with one basepoint there are no circles:
what is left is a complex structure on the surface of a splitting of genus zero, and a basepoint
on that surface. -/
theorem isComplexHeegaardDiagram_zero_one_iff {α β : Fin (0 + 1 - 1) → Circle → M}
    {w : Fin 1 → M} :
    IsComplexHeegaardDiagram o 0 1 H₁ H₂ α β w ι ↔
      IsSurfaceComplexStructure o 0 H₁ H₂ ι ∧ w 0 ∈ H₁ ∩ H₂ := by
  have hα : circleSet α = ∅ := iUnion_of_empty (ι := Fin 0) _
  have hβ : circleSet β = ∅ := iUnion_of_empty (ι := Fin 0) _
  have hd : IsPointedHeegaardDiagram 0 1 H₁ H₂ α β w ↔
      IsHeegaardSplitting 0 H₁ H₂ ∧ w 0 ∈ H₁ ∩ H₂ := by
    rw [isPointedHeegaardDiagram_one_iff, isHeegaardDiagram_zero_iff, hα, hβ, union_empty,
      sdiff_empty]
    exact ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, fun q hq => absurd hq.1 (notMem_empty q), h.2⟩⟩
  exact ⟨fun h => ⟨h.complexStructure, (hd.1 h.isPointed).2⟩,
    fun h => ⟨hd.2 ⟨h.1.isHeegaardSplitting, h.2⟩, h.1, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩⟩

/-- Non-example (no basepoint). Without basepoints nothing is a Heegaard diagram with a complex
structure. -/
theorem not_isComplexHeegaardDiagram_zero_basepoints {α β : Fin (g + 0 - 1) → Circle → M}
    {w : Fin 0 → M} :
    ¬ IsComplexHeegaardDiagram o g 0 H₁ H₂ α β w ι := fun h =>
  not_isPointedHeegaardDiagram_zero h.isPointed

/-- Non-example (one family of circles used twice). The lower circles cannot serve as upper
circles: a circle does not cross itself transversally. -/
theorem not_isComplexHeegaardDiagram_self (hn : 0 < g + k - 1) :
    ¬ IsComplexHeegaardDiagram o g k H₁ H₂ α α w ι := fun h =>
  not_isPointedHeegaardDiagram_self hn h.isPointed

/-- Non-example (a basepoint on a circle). When a basepoint lies on a lower circle, nothing is a
Heegaard diagram with a complex structure. -/
theorem not_isComplexHeegaardDiagram_of_basepoint_eq {i : Fin k} {j : Fin (g + k - 1)}
    {s : Circle} (hw : w i = α j s) : ¬ IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι :=
  fun h => (h.isPointed.basepoint_mem i).2 (Or.inl (mem_circleSet.2 ⟨j, s, hw.symm⟩))

/-- Property (the curves of the diagram on the Riemann surface). The circles are the images of
closed curves of the Riemann surface; these are unique and simple, and their images are the
preimages of the circles. -/
theorem IsComplexHeegaardDiagram.exists_curves
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) :
    ∃ a b : Fin (g + k - 1) → Circle → S, (∀ i, ι ∘ a i = α i) ∧ (∀ j, ι ∘ b j = β j) ∧
      (∀ i, Topology.IsEmbedding (a i) ∧ range (a i) = ι ⁻¹' range (α i)) ∧
      (∀ j, Topology.IsEmbedding (b j) ∧ range (b j) = ι ⁻¹' range (β j)) ∧
      ∀ a', (∀ i, ι ∘ a' i = α i) → a' = a := by
  have hι := h.complexStructure.isEmbedding
  have key : ∀ c : Circle → M, Topology.IsEmbedding c → range c ⊆ H₁ ∩ H₂ →
      ∃ d : Circle → S, ι ∘ d = c ∧ Topology.IsEmbedding d ∧ range d = ι ⁻¹' range c := by
    intro c hc hr
    have hm : ∀ s, ∃ p, ι p = c s := fun s => by
      have h1 := hr (mem_range_self s)
      rwa [← h.complexStructure.range_eq] at h1
    choose d hd using hm
    have hd' : ι ∘ d = c := funext hd
    refine ⟨d, hd', (Topology.IsEmbedding.of_comp_iff hι).1 (hd' ▸ hc), ?_⟩
    rw [← hd', range_comp, hι.injective.preimage_image]
  choose a ha using fun i => key (α i) (h.isPointed.lower_isEmbedding i)
    (h.isPointed.lower_subset i)
  choose b hb using fun j => key (β j) (h.isPointed.upper_isEmbedding j)
    (h.isPointed.upper_subset j)
  exact ⟨a, b, fun i => (ha i).1, fun j => (hb j).1, fun i => (ha i).2, fun j => (hb j).2,
    fun a' ha' => funext fun i => funext fun s =>
      hι.injective (congrFun ((ha' i).trans (ha i).1.symm) s)⟩

/-- Property (the basepoints on the Riemann surface). Every basepoint is the image of a point of
the Riemann surface which lies on none of the curves. -/
theorem IsComplexHeegaardDiagram.exists_eq_basepoint
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) (ha : ∀ j s, ι (a j s) = α j s)
    (hb : ∀ j s, ι (b j s) = β j s) (i : Fin k) :
    ∃ p, ι p = w i ∧ (∀ j s, a j s ≠ p) ∧ ∀ j s, b j s ≠ p := by
  have hw := h.isPointed.basepoint_mem i
  have hmem : w i ∈ range ι := by
    rw [h.complexStructure.range_eq]
    exact hw.1
  obtain ⟨p, hp⟩ := hmem
  refine ⟨p, hp, fun j s hj => hw.2 (Or.inl (mem_circleSet.2 ⟨j, s, ?_⟩)),
    fun j s hj => hw.2 (Or.inr (mem_circleSet.2 ⟨j, s, ?_⟩))⟩
  · rw [← hp, ← hj]
    exact (ha j s).symm
  · rw [← hp, ← hj]
    exact (hb j s).symm

/-- Property (the common points are the crossings). A lower and an upper curve meet on the
Riemann surface exactly where the two circles cross with a sign in the manifold. -/
theorem IsComplexHeegaardDiagram.eq_iff_exists_isHeegaardCrossing
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) (ha : ∀ j s, ι (a j s) = α j s)
    (hb : ∀ j s, ι (b j s) = β j s) {i j : Fin (g + k - 1)}
    {s t : Circle} : a i s = b j t ↔ ∃ ε, IsHeegaardCrossing o H₁ H₂ (α i) (β j) s t ε :=
  ⟨fun hst => h.exists_crossing i j s t (by rw [← ha, ← hb, hst]),
    fun ⟨_, hc⟩ => h.complexStructure.isEmbedding.injective
      ((ha i s).trans (hc.eq.trans (hb j t).symm))⟩

/-- Property (without crossings there is no generator). When no lower circle meets an upper
circle and there are circles, the tori of the preimages of the lower and of the upper circles in
a symmetric product of the Riemann surface are disjoint: Heegaard Floer homology has no
generator there. -/
theorem IsComplexHeegaardDiagram.disjoint_torus
    (_h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin (g + k - 1) → ℂ) X] {q : (Fin (g + k - 1) → S) → X}
    (hq : IsSymmetricProduct q) (hn : 0 < g + k - 1) (hαβ : ∀ i j s t, α i s ≠ β j t) :
    Disjoint (torus.model q fun i => ι ⁻¹' range (α i))
      (torus.model q fun i => ι ⁻¹' range (β i)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp'⟩
  obtain ⟨σ, rfl⟩ := (hq.2.2.2.2.2 p' p).1 hpp'
  obtain ⟨s, hs⟩ := hp ⟨0, hn⟩
  obtain ⟨t, ht⟩ := hp' (σ ⟨0, hn⟩)
  refine hαβ ⟨0, hn⟩ (σ ⟨0, hn⟩) s t ?_
  rw [hs, ht]
  rfl

end General

section Boundaryless

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : S → M}

/-- Property (the smooth embeddings of Mathlib). For a map `ι` of a Riemann surface into a
manifold without boundary of finite dimension, the three conditions which the notion puts on
`ι` say together that `ι` is a smooth embedding in the sense of Mathlib: a topological embedding
which, in suitable charts around each point and its image, is a linear inclusion. -/
theorem isSmoothEmbedding_iff_isEmbedding_and_contMDiff [IsManifold 𝓘(ℝ, ℂ) ∞ S] :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ ι ↔
      Topology.IsEmbedding ι ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ ι ∧
        ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ι x) :=
  ⟨fun h => ⟨h.isEmbedding, h.contMDiff, h.isImmersion.injective_mfderiv (by simp)⟩,
    fun h => ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) h.2.1 h.2.2, h.1⟩⟩

/-- Property (a smooth embedding in the sense of Mathlib). In a three-manifold without boundary,
the Riemann surface of a complex structure on a Heegaard surface is smoothly embedded in the
sense of Mathlib. -/
theorem IsSurfaceComplexStructure.isSmoothEmbedding [T2Space M] [IsManifold 𝓘(ℂ) ω S]
    {o : Manifold.Orientation 𝓘(ℝ, E) M} {g : ℕ} {H₁ H₂ : Set M}
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ ι := by
  have h2 : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real S
  exact isSmoothEmbedding_iff_isEmbedding_and_contMDiff.2
    ⟨h.isEmbedding, h.contMDiff, h.injective_mfderiv⟩

variable [T2Space M] [IsManifold 𝓘(ℂ) ω S] {o : Manifold.Orientation 𝓘(ℝ, E) M} {g k : ℕ}
  {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M} {a b : Fin (g + k - 1) → Circle → S}

/-- Property (the curves are smooth and regular). The closed curves of the Riemann surface over
the lower circles are smooth, of nowhere vanishing velocity. -/
theorem IsComplexHeegaardDiagram.contMDiff_lower
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) (ha : ∀ j s, ι (a j s) = α j s)
    (i : Fin (g + k - 1)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => a i (Circle.exp θ)) ∧
      ∀ s, velocity (a i) s ≠ 0 := by
  have := SmoothEmbedding.isManifold_real S
  exact SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    h.complexStructure.isEmbedding h.complexStructure.contMDiff h.complexStructure.injective_mfderiv
    (ha i) (h.lower_isSmoothEmbedding i)

/-- Property (the curves are smooth and regular). The closed curves of the Riemann surface over
the upper circles are smooth, of nowhere vanishing velocity. -/
theorem IsComplexHeegaardDiagram.contMDiff_upper
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) (hb : ∀ j s, ι (b j s) = β j s)
    (i : Fin (g + k - 1)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => b i (Circle.exp θ)) ∧
      ∀ s, velocity (b i) s ≠ 0 := by
  have := SmoothEmbedding.isManifold_real S
  exact SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    h.complexStructure.isEmbedding h.complexStructure.contMDiff h.complexStructure.injective_mfderiv
    (hb i) (h.upper_isSmoothEmbedding i)

/-- Property (the frame at a crossing of two circles of the diagram). At a crossing of a lower
and an upper circle of sign `ε` in the manifold, the velocity of the lower curve followed by
that of the upper curve is a positive frame of the Riemann surface when `ε = 1` and a negative
one when `ε = -1`. -/
theorem IsComplexHeegaardDiagram.frame_pos
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) (ha : ∀ j s, ι (a j s) = α j s)
    (hb : ∀ j s, ι (b j s) = β j s) {i j : Fin (g + k - 1)}
    {s t : Circle} {ε : ℤˣ} (hc : IsHeegaardCrossing o H₁ H₂ (α i) (β j) s t ε) :
    0 < ((ε : ℤ) : ℝ) * ((starRingEnd ℂ) (velocity (a i) s) * velocity (b j) t).im := by
  rw [← show ι ∘ a i = α i from funext (ha i), ← show ι ∘ b j = β j from funext (hb j)] at hc
  exact h.complexStructure.frame (a i) (b j) s t ε ((h.contMDiff_lower ha i).2 s)
    ((h.contMDiff_upper hb j).2 t) hc

/-- Property (transversality, as linear independence). At every common point of a lower and an
upper curve on the Riemann surface the two velocities are linearly independent over the real
numbers: the curves are nowhere tangent. -/
theorem IsComplexHeegaardDiagram.linearIndependent_velocity
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) (ha : ∀ j s, ι (a j s) = α j s)
    (hb : ∀ j s, ι (b j s) = β j s) {i j : Fin (g + k - 1)}
    {s t : Circle} (hst : a i s = b j t) :
    LinearIndependent ℝ ![velocity (a i) s, velocity (b j) t] := by
  refine (LinearIndependent.pair_iff' ((h.contMDiff_lower ha i).2 s)).2 fun r hr => ?_
  obtain ⟨ε, hc⟩ := (h.eq_iff_exists_isHeegaardCrossing ha hb).1 hst
  have h1 := h.frame_pos ha hb hc
  have h2 : ((starRingEnd ℂ) (velocity (a i) s) * r • velocity (a i) s).im = 0 := by
    simp only [Complex.real_smul, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [← hr, h2, mul_zero] at h1
  exact lt_irrefl 0 h1

/-- Property (the directions of the upper circles do not matter). Running all upper circles
backwards gives a Heegaard diagram with a complex structure again. -/
theorem IsComplexHeegaardDiagram.reverse_upper
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) :
    IsComplexHeegaardDiagram o g k H₁ H₂ α (fun j u => β j u⁻¹) w ι := by
  obtain ⟨a, b, -, hb, -⟩ := h.exists_curves
  have hb' : ∀ j s, ι (b j s) = β j s := fun j s => congrFun (hb j) s
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have hd : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι := ⟨h0, h1, h2, h3, h4⟩
  refine ⟨h0.congr h0.lower_isEmbedding (fun j => ?_) (fun i => rfl) (fun j => ?_), h1, h2,
    fun j => SmoothEmbedding.isSmoothEmbedding_comp_circle h1.contMDiff h1.injective_mfderiv
      (a := fun u => b j u⁻¹) (fun u => hb' j u⁻¹) (fun u u' huu => ?_) ?_ (fun s => ?_),
    fun i j s t hst => ?_⟩
  · exact (h0.upper_isEmbedding j).comp (Homeomorph.inv Circle).isEmbedding
  · exact (Homeomorph.inv Circle).surjective.range_comp (β j)
  · exact inv_injective ((h0.upper_isEmbedding j).injective huu)
  · have hn : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun θ : ℝ => -θ) := contDiff_neg.contMDiff
    have hcomp := (hd.contMDiff_upper hb' j).1.comp hn
    have he : (fun θ : ℝ => b j (Circle.exp θ)⁻¹) =
        (fun θ : ℝ => b j (Circle.exp θ)) ∘ fun θ : ℝ => -θ := by
      funext θ
      simp [Circle.exp_neg]
    rw [he]
    exact hcomp
  · show velocity (fun u => b j u⁻¹) s ≠ 0
    rw [velocity_inv]
    exact neg_ne_zero.2 ((hd.contMDiff_upper hb' j).2 s⁻¹)
  · obtain ⟨ε, hc⟩ := h4 i j s t⁻¹ hst
    exact ⟨-ε, by simpa using hc.reverse_upper⟩

/-- Property (the directions of the lower circles do not matter). Running all lower circles
backwards gives a Heegaard diagram with a complex structure again. -/
theorem IsComplexHeegaardDiagram.reverse_lower
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) :
    IsComplexHeegaardDiagram o g k H₁ H₂ (fun i u => α i u⁻¹) β w ι := by
  obtain ⟨a, b, ha, -⟩ := h.exists_curves
  have ha' : ∀ j s, ι (a j s) = α j s := fun j s => congrFun (ha j) s
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have hd : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι := ⟨h0, h1, h2, h3, h4⟩
  refine ⟨h0.congr (fun i => ?_) h0.upper_isEmbedding (fun i => ?_) (fun j => rfl), h1,
    fun i => SmoothEmbedding.isSmoothEmbedding_comp_circle h1.contMDiff h1.injective_mfderiv
      (a := fun u => a i u⁻¹) (fun u => ha' i u⁻¹) (fun u u' huu => ?_) ?_ (fun s => ?_), h3,
    fun i j s t hst => ?_⟩
  · exact (h0.lower_isEmbedding i).comp (Homeomorph.inv Circle).isEmbedding
  · exact (Homeomorph.inv Circle).surjective.range_comp (α i)
  · exact inv_injective ((h0.lower_isEmbedding i).injective huu)
  · have hn : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun θ : ℝ => -θ) := contDiff_neg.contMDiff
    have hcomp := (hd.contMDiff_lower ha' i).1.comp hn
    have he : (fun θ : ℝ => a i (Circle.exp θ)⁻¹) =
        (fun θ : ℝ => a i (Circle.exp θ)) ∘ fun θ : ℝ => -θ := by
      funext θ
      simp [Circle.exp_neg]
    rw [he]
    exact hcomp
  · show velocity (fun u => a i u⁻¹) s ≠ 0
    rw [velocity_inv]
    exact neg_ne_zero.2 ((hd.contMDiff_lower ha' i).2 s⁻¹)
  · obtain ⟨ε, hc⟩ := h4 i j s⁻¹ t hst
    exact ⟨-ε, by simpa using hc.symm.reverse_upper.symm⟩

end Boundaryless

section Transverse

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ}
  {H₁ H₂ : Set M} {ι : S → M} {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
  {a b : Fin (g + k - 1) → Circle → S}

/-- Comparison (the orientation of a boundary). A smooth embedding of a Riemann surface onto the
Heegaard surface is a complex structure on it exactly when its orientation is that of the boundary
of `H₁`, outward normal first: the velocity of a path which leaves `H₁` for `H₂`, followed by a
positive frame `v, v'` of the Riemann surface, is a positive frame of the manifold. -/
theorem isSurfaceComplexStructure_iff_boundary_orientation :
    IsSurfaceComplexStructure o g H₁ H₂ ι ↔ IsHeegaardSplitting g H₁ H₂ ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι ∧ range ι = H₁ ∩ H₂ ∧
      ∀ (x : S) (v v' : ℂ) (c : ℝ → M) (B : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (ι x))),
        0 < ((starRingEnd ℂ) v * v').im → ContinuousAt c 0 → c 0 = ι x →
        (∀ᶠ t in nhdsWithin 0 (Ioi 0), c t ∈ H₂) →
        HasDerivAt (fun t : ℝ => chartAt (EuclideanSpace ℝ (Fin 3)) (ι x) (c t)) (B 0) 0 →
        B 1 = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x v → B 2 = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x v' →
        (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
          o.toFun (ι x) :=
  Checks.Heegaard.isSurfaceComplexStructure_iff

/-- Comparison (general position is transversality). Let `a i` and `b j` be the curves of the
Riemann surface over the circles `α i` and `β j`. The data are a diagram in general position with
a complex structure exactly when they are a pointed Heegaard diagram with smoothly embedded
circles and a complex structure on its surface, and every `a i` meets every `b j` transversally:
at each common point their velocities are linearly independent over the real numbers. -/
theorem isComplexHeegaardDiagram_iff_linearIndependent_velocity
    (ha : ∀ i s, ι (a i s) = α i s) (hb : ∀ j t, ι (b j t) = β j t) :
    IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι ↔
      IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧ IsSurfaceComplexStructure o g H₁ H₂ ι ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i)) ∧
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β j)) ∧
      ∀ i j s t, a i s = b j t →
        LinearIndependent ℝ ![velocity (a i) s, velocity (b j) t] := by
  refine ⟨fun h => ⟨h.isPointed, h.complexStructure, h.lower_isSmoothEmbedding,
    h.upper_isSmoothEmbedding, fun i j s t => h.linearIndependent_velocity ha hb⟩,
    fun ⟨hp, hc, hα, hβ, hx⟩ => ⟨hp, hc, hα, hβ, fun i j s t e => ?_⟩⟩
  have hst : a i s = b j t := hc.isEmbedding.injective (by rw [ha, hb, e])
  have hl := hx i j s t hst
  have hι := hc.contMDiff.mdifferentiable (by simp)
  have hda := Checks.Heegaard.hasDerivAt_comp_of_velocity_ne_zero (hι (a i s))
    (hc.isEmbedding.continuous_iff.2 (by
      rw [show ι ∘ a i = α i from funext (ha i)]
      exact (hα i).contMDiff.continuous)).continuousAt (hl.ne_zero 0)
  have hdb := Checks.Heegaard.hasDerivAt_comp_of_velocity_ne_zero (hι (b j t))
    (hc.isEmbedding.continuous_iff.2 (by
      rw [show ι ∘ b j = β j from funext (hb j)]
      exact (hβ j).contMDiff.continuous)).continuousAt (hl.ne_zero 1)
  rw [← hst] at hdb
  simp only [ha, hb] at hda hdb
  refine (Checks.Heegaard.exists_isHeegaardCrossing_iff hc (hα i) (hβ j) (hp.lower_subset i)
    (hp.upper_subset j) e).2 ?_
  rw [hda.deriv, hdb.deriv]
  let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (a i s)
  refine LinearIndependent.pair_iff.2 fun x y h => LinearIndependent.pair_iff.1 hl x y ?_
  have hD : D (x • velocity (a i) s + y • velocity (b j) t) = D 0 := by
    rw [map_add, map_smul, map_smul, map_zero]
    exact h
  exact hc.injective_mfderiv (a i s) hD

end Transverse

section Clifford

/-- The solid torus `x₀² + x₁² ≤ x₂² + x₃²` of the unit sphere of `ℝ⁴`. -/
def solidTorusLe : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}

/-- The solid torus `x₂² + x₃² ≤ x₀² + x₁²` of the unit sphere of `ℝ⁴`. -/
def solidTorusGe : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
    (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}

/-- The map `ι` of the torus of two angles to the unit sphere of `ℝ⁴` is
`(u, v) ↦ (u, v) / √2`. -/
def IsCliffordEmbedding (ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  ∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
    !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2]

/-- The map `ι` of the torus of two angles to the unit sphere of `ℝ⁴` is
`(u, v) ↦ (v, u) / √2`. -/
def IsSwappedCliffordEmbedding (ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Prop :=
  ∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
    !₂[(v : ℂ).re / √2, (v : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2]

/-- The map `ι` of the torus of two angles to the unit sphere of `ℝ⁴` is
`(u, v) ↦ (v, u⁻¹) / √2`. -/
def IsTurnedCliffordEmbedding (ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Prop :=
  ∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
    !₂[(v : ℂ).re / √2, (v : ℂ).im / √2, (u : ℂ).re / √2, -(u : ℂ).im / √2]

/-- Every circle of the family `α` is the circle `u ↦ (u, -1) / √2` of the Clifford torus. -/
def IsCliffordLowerCircle (α : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Prop :=
  ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) = !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0]

/-- Every circle of the family `β` is the circle `u ↦ (-1, u) / √2` of the Clifford torus. -/
def IsCliffordUpperCircle (β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Prop :=
  ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) = !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]

/-- Every circle of the family `α` is the circle `u ↦ (u, -1) / √2` run with the angle
`θ - sin θ`, that is, `u ↦ (u exp (-i Im u), -1) / √2`. -/
def IsCliffordStopCircle (α : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Prop :=
  ∀ i (u : Circle), (α i u : EuclideanSpace ℝ (Fin 4)) =
    !₂[((u * Circle.exp (-(u : ℂ).im) : Circle) : ℂ).re / √2,
      ((u * Circle.exp (-(u : ℂ).im) : Circle) : ℂ).im / √2, -1 / √2, 0]

/-- The map `ι` of the torus of two angles to the unit sphere of `ℝ⁴` is
`(u, v) ↦ (u exp (-i Im u), v) / √2`: the map `(u, v) ↦ (u, v) / √2` with the first angle `θ`
replaced by `θ - sin θ`. -/
def IsStoppedCliffordEmbedding (ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Prop :=
  ∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
    !₂[((u * Circle.exp (-(u : ℂ).im) : Circle) : ℂ).re / √2,
      ((u * Circle.exp (-(u : ℂ).im) : Circle) : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2]

/-- The point `w` of the unit sphere of `ℝ⁴` is `(1, -i) / √2`. -/
def IsCliffordBasepoint (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  (w : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2]

variable {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Example (the Clifford torus). The torus of two angles, which has the complex coordinate
`x + i y` of the angles `x`, `y`, embedded by `(u, v) ↦ (u, v) / √2`, is a complex structure on
the Heegaard surface of the splitting of the unit sphere of `ℝ⁴` into the solid tori
`x₀² + x₁² ≤ x₂² + x₃²` (lower) and `x₂² + x₃² ≤ x₀² + x₁²` (upper), for the standard
orientation. -/
theorem isSurfaceComplexStructure_clifford (hι : IsCliffordEmbedding ι) :
    IsSurfaceComplexStructure (Manifold.sphereOrientation 3) 1 solidTorusLe solidTorusGe ι := by
  obtain ⟨hemb, hrange⟩ := isEmbedding_and_range_of_coe_eq hι
  obtain ⟨-, -, α, β, -, -, hα, hβ⟩ := exists_clifford_data
  obtain ⟨w, hw⟩ := exists_clifford_basepoint
  exact ⟨(isPointedHeegaardDiagram_clifford_sphere hα hβ hw).isHeegaardSplitting,
    hemb, (AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq hι).1,
    (AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq hι).2, hrange,
    fun c c' s t ε hv hv' hc => pos_of_isHeegaardCrossing_clifford hι hv hv' hc⟩

/-- Example (a quarter turn of the torus). Embedded by `(u, v) ↦ (v, u⁻¹) / √2`, the standard
embedding after a quarter turn of the torus, which is holomorphic, the torus of two angles is
again a complex structure on the Clifford torus. -/
theorem isSurfaceComplexStructure_clifford_turn (hι : IsTurnedCliffordEmbedding ι) :
    IsSurfaceComplexStructure (Manifold.sphereOrientation 3) 1 solidTorusLe solidTorusGe ι := by
  obtain ⟨hemb, hrange⟩ := isEmbedding_and_range_of_coe_eq_turn hι
  obtain ⟨-, -, α, β, -, -, hα, hβ⟩ := exists_clifford_data
  obtain ⟨w, hw⟩ := exists_clifford_basepoint
  exact ⟨(isPointedHeegaardDiagram_clifford_sphere hα hβ hw).isHeegaardSplitting,
    hemb, (AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq_turn hι).1,
    (AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq_turn hι).2, hrange,
    fun c c' s t ε hv hv' hc => pos_of_isHeegaardCrossing_clifford_turn hι hv hv' hc⟩

/-- Value (the circles on the torus). With the standard embedding, the lower circle of the
Clifford torus is the image of `u ↦ (u, -1)` and the upper circle that of `u ↦ (-1, u)`. -/
theorem clifford_curves (hι : IsCliffordEmbedding ι) (hα : IsCliffordLowerCircle α)
    (hβ : IsCliffordUpperCircle β) (i : Fin 1) (u : Circle) :
    ι (AngleTorus.mk u (Circle.exp π)) = α i u ∧ ι (AngleTorus.mk (Circle.exp π) u) = β i u := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [hι, hα, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  · rw [hι, hβ, circle_exp_pi_re, circle_exp_pi_im, zero_div]

/-- Example (the 3-sphere, genus one). The standard pointed diagram of genus one of the unit
sphere of `ℝ⁴`, with the lower circle `u ↦ (u, -1) / √2`, the upper circle `u ↦ (-1, u) / √2`
and the basepoint `(1, -i) / √2` on the Clifford torus, and with the torus of two angles
embedded by `(u, v) ↦ (u, v) / √2`, is a Heegaard diagram with a complex structure. -/
theorem isComplexHeegaardDiagram_clifford (hι : IsCliffordEmbedding ι)
    (hα : IsCliffordLowerCircle α) (hβ : IsCliffordUpperCircle β) (hw : IsCliffordBasepoint w) :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 solidTorusLe solidTorusGe
      α β ![w] ι := by
  have hd := isPointedHeegaardDiagram_clifford_sphere hα hβ hw
  have hs := AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq hι
  refine ⟨hd, isSurfaceComplexStructure_clifford hι,
    fun i => SmoothEmbedding.isSmoothEmbedding_comp_circle hs.1 hs.2
      (fun u => (clifford_curves hι hα hβ i u).1) (hd.lower_isEmbedding i).injective
      (AngleTorus.contMDiff_fst _) fun s => ?_,
    fun i => SmoothEmbedding.isSmoothEmbedding_comp_circle hs.1 hs.2
      (fun u => (clifford_curves hι hα hβ i u).2) (hd.upper_isEmbedding i).injective
      (AngleTorus.contMDiff_snd _) fun t => ?_,
    fun i j s t hst => ?_⟩
  · exact (velocity_angleTorus_fst _ s).trans_ne one_ne_zero
  · exact (velocity_angleTorus_snd _ t).trans_ne Complex.I_ne_zero
  · rw [← (clifford_curves hι hα hβ i s).1, ← (clifford_curves hι hα hβ j t).2] at hst
    have hst' := (isSurfaceComplexStructure_clifford hι).isEmbedding.injective hst
    obtain rfl : s = Circle.exp π := congrArg Prod.fst hst'
    obtain rfl : t = Circle.exp π := (congrArg Prod.snd hst').symm
    exact ⟨1, isHeegaardCrossing_clifford_exp_pi (hα i) (hβ j)⟩

/-- Example (the data exist). There are an embedding of the torus of two angles, two circles and
a basepoint with the coordinates above; with them the standard diagram of genus one of the
3-sphere and the torus of two angles form a Heegaard diagram with a complex structure. -/
theorem exists_isComplexHeegaardDiagram_clifford :
    ∃ (ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsCliffordEmbedding ι ∧ IsCliffordLowerCircle α ∧ IsCliffordUpperCircle β ∧
      IsCliffordBasepoint w ∧
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 solidTorusLe solidTorusGe
        α β ![w] ι := by
  obtain ⟨ι, -, α, β, hι, -, hα, hβ⟩ := exists_clifford_data
  obtain ⟨w, hw⟩ := exists_clifford_basepoint
  exact ⟨ι, α, β, w, hι, hα, hβ, hw, isComplexHeegaardDiagram_clifford hι hα hβ hw⟩

/-- Value (the frame of the example). The curves over the two circles of the standard diagram
have the velocities `1` and `i`, their circles cross at the angle `π` of both with the sign `1`,
and the frame `(1, i)` which the notion asks for there is positive. -/
theorem velocity_clifford (hι : IsCliffordEmbedding ι) (hα : IsCliffordLowerCircle α)
    (hβ : IsCliffordUpperCircle β) (hw : IsCliffordBasepoint w)
    {a b : Fin 1 → Circle → AngleTorus} (ha : ∀ i s, ι (a i s) = α i s)
    (hb : ∀ i s, ι (b i s) = β i s) (s t : Circle) :
    velocity (a 0) s = 1 ∧ velocity (b 0) t = Complex.I ∧
      IsHeegaardCrossing (Manifold.sphereOrientation 3) solidTorusLe solidTorusGe (α 0) (β 0)
        (Circle.exp π) (Circle.exp π) 1 := by
  have h := (isComplexHeegaardDiagram_clifford hι hα hβ hw).complexStructure.isEmbedding
  have ha' : a 0 = fun u => AngleTorus.mk u (Circle.exp π) := funext fun u =>
    h.injective ((ha 0 u).trans (clifford_curves hι hα hβ 0 u).1.symm)
  have hb' : b 0 = fun u => AngleTorus.mk (Circle.exp π) u := funext fun u =>
    h.injective ((hb 0 u).trans (clifford_curves hι hα hβ 0 u).2.symm)
  rw [ha', hb', velocity_angleTorus_fst, velocity_angleTorus_snd]
  exact ⟨rfl, rfl, isHeegaardCrossing_clifford_exp_pi (hα 0) (hβ 0)⟩

/-- Non-example (the opposite orientation of the sphere). For the opposite orientation of the
3-sphere the torus of two angles with the standard embedding is no complex structure on the
Clifford torus: the two standard circles there cross with sign `-1`, while the velocities `1`
and `i` form a positive frame. -/
theorem not_isSurfaceComplexStructure_clifford_neg (hι : IsCliffordEmbedding ι) :
    ¬ IsSurfaceComplexStructure (-Manifold.sphereOrientation 3) 1 solidTorusLe solidTorusGe
      ι := by
  refine (isSurfaceComplexStructure_clifford hι).not_neg_orientation
    (c := fun u => AngleTorus.mk u (Circle.exp π)) (c' := fun u => AngleTorus.mk (Circle.exp π) u)
    (s := Circle.exp π) (t := Circle.exp π) ((velocity_angleTorus_fst _ _).trans_ne one_ne_zero)
    ((velocity_angleTorus_snd _ _).trans_ne Complex.I_ne_zero)
    (isHeegaardCrossing_clifford_exp_pi (fun u => ?_) fun u => ?_)
  · rw [Function.comp_apply, hι, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  · rw [Function.comp_apply, hι, circle_exp_pi_re, circle_exp_pi_im, zero_div]

/-- Non-example (the two solid tori exchanged). With the solid torus `x₂² + x₃² ≤ x₀² + x₁²` as
lower handlebody the torus of two angles with the standard embedding is no complex structure:
the Clifford torus has the opposite orientation as the boundary of that solid torus. -/
theorem not_isSurfaceComplexStructure_clifford_symm (hι : IsCliffordEmbedding ι) :
    ¬ IsSurfaceComplexStructure (Manifold.sphereOrientation 3) 1 solidTorusGe solidTorusLe
      ι := by
  refine (isSurfaceComplexStructure_clifford hι).not_symm
    (c := fun u => AngleTorus.mk u (Circle.exp π)) (c' := fun u => AngleTorus.mk (Circle.exp π) u)
    (s := Circle.exp π) (t := Circle.exp π) ((velocity_angleTorus_fst _ _).trans_ne one_ne_zero)
    ((velocity_angleTorus_snd _ _).trans_ne Complex.I_ne_zero)
    (isHeegaardCrossing_clifford_exp_pi (fun u => ?_) fun u => ?_)
  · rw [Function.comp_apply, hι, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  · rw [Function.comp_apply, hι, circle_exp_pi_re, circle_exp_pi_im, zero_div]

/-- Non-example (the complex conjugate structure). With the two factors of the torus exchanged,
that is, embedded by `(u, v) ↦ (v, u) / √2`, the torus of two angles is no complex structure on
the Clifford torus: the lower circle is then the image of the circle of the second angle, of
velocity `i`, the upper circle that of the circle of the first angle, of velocity `1`, and this
frame is negative while the crossing has sign `1`. -/
theorem not_isSurfaceComplexStructure_clifford_swap (hι : IsSwappedCliffordEmbedding ι) :
    ¬ IsSurfaceComplexStructure (Manifold.sphereOrientation 3) 1 solidTorusLe solidTorusGe
      ι := fun h => by
  have h1 := h.frame (fun u => AngleTorus.mk (Circle.exp π) u)
    (fun u => AngleTorus.mk u (Circle.exp π)) (Circle.exp π) (Circle.exp π) 1
    ((velocity_angleTorus_snd _ _).trans_ne Complex.I_ne_zero)
    ((velocity_angleTorus_fst _ _).trans_ne one_ne_zero)
    (isHeegaardCrossing_clifford_exp_pi
      (fun u => by rw [Function.comp_apply, hι, circle_exp_pi_re, circle_exp_pi_im, zero_div])
      fun u => by rw [Function.comp_apply, hι, circle_exp_pi_re, circle_exp_pi_im, zero_div])
  rw [velocity_angleTorus_snd, velocity_angleTorus_fst] at h1
  norm_num at h1

/-- Non-example (a circle with a stop). Let the lower circle be run with the angle
`θ - sin θ`, that is, as `u ↦ (u exp (-i Im u), -1) / √2`: the same simple closed curve, but
with velocity zero at its base point. With the standard embedding of the torus of two angles it
is in no diagram with a complex structure, whatever the upper circle and the basepoint. -/
theorem not_isComplexHeegaardDiagram_clifford_stop (hι : IsCliffordEmbedding ι)
    (hα : IsCliffordStopCircle α) :
    ¬ IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 solidTorusLe solidTorusGe
      α β ![w] ι := fun h => by
  have h1 := (h.contMDiff_lower
    (a := fun _ u => AngleTorus.mk (u * Circle.exp (-(u : ℂ).im)) (Circle.exp π))
    (fun i u => Subtype.ext (by
      rw [hι, hα, circle_exp_pi_re, circle_exp_pi_im, zero_div])) 0).2 1
  exact h1 (AngleTorus.deriv_chartAt_stop (Circle.exp π))

/-- Example (a smooth embedding in the sense of Mathlib). The map `(u, v) ↦ (u, v) / √2` of the
torus of two angles into the unit sphere of `ℝ⁴` is a smooth embedding in the sense of Mathlib,
for the smooth structure of the torus as a real surface. -/
theorem isSmoothEmbedding_clifford (hι : IsCliffordEmbedding ι) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real AngleTorus
  exact isSmoothEmbedding_iff_isEmbedding_and_contMDiff.2
    ⟨(isEmbedding_and_range_of_coe_eq hι).1,
      AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq hι⟩

/-- Non-example (a map with a stop, in the sense of Mathlib). The torus of two angles mapped
into the unit sphere of `ℝ⁴` by `(u, v) ↦ (u exp (-i Im u), v) / √2`, the standard embedding
with the first angle `θ` replaced by `θ - sin θ`, is not a smooth embedding in the sense of
Mathlib: the image of the circle `u ↦ (u, 1)`, which has velocity `1`, has derivative zero at
`u = 1`, so the derivative of the map is not injective there. -/
theorem not_isSmoothEmbedding_clifford_stopped (hι : IsStoppedCliffordEmbedding ι) :
    ¬ Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι := fun h => by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real AngleTorus
  obtain ⟨-, hs, hinj⟩ := isSmoothEmbedding_iff_isEmbedding_and_contMDiff.1 h
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (fun θ : ℝ => (fun u : Circle => AngleTorus.mk u 1) (Circle.exp θ)) 0 :=
    (AngleTorus.contMDiff_fst 1 0).mdifferentiableAt (by simp)
  have hv : velocity (fun u : Circle => AngleTorus.mk u 1) (Circle.exp 0) ≠ 0 := by
    rw [velocity_angleTorus_fst]
    exact one_ne_zero
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have key : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun θ : ℝ => ι (AngleTorus.mk (Circle.exp θ) 1)) 0 ≠ 0 :=
    SmoothEmbedding.mfderiv_comp_ne_zero_of_injective (f := ι)
      (γ := fun θ : ℝ => AngleTorus.mk (Circle.exp θ) 1) ((hs _).mdifferentiableAt (by simp)) hc
      (hinj _) fun h0 => hv (SmoothEmbedding.deriv_chartAt_eq_zero_of_mfderiv_eq_zero
        (c := fun u : Circle => AngleTorus.mk u 1) (θ₀ := 0) hc h0)
  refine key (SmoothEmbedding.mfderiv_eq_zero_of_fderiv_coe_eq_zero ?_)
  have hU : HasDerivAt (fun t : ℝ =>
      ((Circle.exp t * Circle.exp (-(Circle.exp t : ℂ).im) : Circle) : ℂ)) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t - Real.sin t) (1 - Real.cos 0) 0 :=
      (hasDerivAt_id 0).sub (Real.hasDerivAt_sin 0)
    have h2 := ((HasDerivAt.ofReal_comp h1).mul_const Complex.I).cexp
    have h3 : Complex.exp (((0 - Real.sin 0 : ℝ) : ℂ) * Complex.I) *
        (((1 - Real.cos 0 : ℝ) : ℂ) * Complex.I) = 0 := by simp
    rw [h3] at h2
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have him : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    change ((Circle.exp t * Circle.exp (-(Circle.exp t : ℂ).im) : Circle) : ℂ) =
      Complex.exp (((t - Real.sin t : ℝ) : ℂ) * Complex.I)
    rw [him, ← Circle.exp_add, ← sub_eq_add_neg, Circle.coe_exp]
  have hd : HasDerivAt (fun t : ℝ => ((ι (AngleTorus.mk (Circle.exp t) 1) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
      (!₂[0 / √2, 0 / √2, 0, 0] : EuclideanSpace ℝ (Fin 4)) 0 := by
    refine Manifold3.hasDerivAt_euclidean_of_forall fun i => ?_
    simp only [hι (Circle.exp _) 1]
    fin_cases i
    · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hU).div_const _
    · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hU).div_const _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  have h0 : (!₂[0 / √2, 0 / √2, 0, 0] : EuclideanSpace ℝ (Fin 4)) = 0 := by
    ext i
    fin_cases i <;> simp
  rw [h0] at hd
  rw [hd.hasFDerivAt.fderiv]
  ext
  simp

/-- Non-example (a map with a stop). The torus of two angles mapped into the unit sphere of
`ℝ⁴` by `(u, v) ↦ (u exp (-i Im u), v) / √2`, which is a homeomorphism onto the Clifford torus
and smooth but not a smooth embedding, is no complex structure on any Heegaard surface of the
3-sphere. -/
theorem not_isSurfaceComplexStructure_clifford_stopped (hι : IsStoppedCliffordEmbedding ι)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (g : ℕ)
    (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSurfaceComplexStructure o g H₁ H₂ ι := fun h =>
  not_isSmoothEmbedding_clifford_stopped hι h.isSmoothEmbedding

/-- Non-example (tangent circles). On the Clifford torus there are two smooth circles which form,
with a basepoint, a pointed Heegaard diagram of genus one, and which are in no diagram with a
complex structure: they are not in general position. -/
theorem exists_smooth_not_isComplexHeegaardDiagram :
    ∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsPointedHeegaardDiagram 1 1 solidTorusLe solidTorusGe α β w ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i)) ∧
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β j)) ∧
      ∀ ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ¬ IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 solidTorusLe solidTorusGe
          α β w ι := by
  obtain ⟨-, α, β, w, s, t, -, hd, hα, hβ, hst, hc⟩ :=
    ComplementaryLemmas.HeegaardSurface.exists_tangent_circles
  refine ⟨α, β, w, hd, hα, hβ, fun ι h => ?_⟩
  obtain ⟨ε, hε⟩ := h.exists_crossing 0 0 s t hst
  exact hc ε hε

/-- Non-example (a lower circle with a stop). On the Clifford torus there are a simple closed curve
and a smooth circle which form, with a basepoint, a pointed Heegaard diagram of genus one and cross
with a sign at every common point, and which are in no diagram with a complex structure when the
curve is the lower circle: it is run with a stop. -/
theorem exists_crossing_not_isComplexHeegaardDiagram_lower :
    ∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsPointedHeegaardDiagram 1 1 solidTorusLe solidTorusGe α β w ∧
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β j)) ∧
      (∀ i j s t, α i s = β j t → ∃ ε, IsHeegaardCrossing (Manifold.sphereOrientation 3)
        solidTorusLe solidTorusGe (α i) (β j) s t ε) ∧
      ∀ ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ¬ IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 solidTorusLe solidTorusGe
          α β w ι := by
  obtain ⟨-, α, β, w, -, hd, hα, hβ, hc⟩ :=
    ComplementaryLemmas.HeegaardSurface.exists_stopped_lower_circle
  exact ⟨α, β, w, hd, hβ, hc, fun ι h => hα 0 (h.lower_isSmoothEmbedding 0)⟩

/-- Non-example (an upper circle with a stop). The same with the upper circle run with a stop. -/
theorem exists_crossing_not_isComplexHeegaardDiagram_upper :
    ∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsPointedHeegaardDiagram 1 1 solidTorusLe solidTorusGe α β w ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i)) ∧
      (∀ i j s t, α i s = β j t → ∃ ε, IsHeegaardCrossing (Manifold.sphereOrientation 3)
        solidTorusLe solidTorusGe (α i) (β j) s t ε) ∧
      ∀ ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ¬ IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 solidTorusLe solidTorusGe
          α β w ι := by
  obtain ⟨-, α, β, w, -, hd, hα, hβ, hc⟩ :=
    ComplementaryLemmas.HeegaardSurface.exists_stopped_upper_circle
  exact ⟨α, β, w, hd, hα, hc, fun ι h => hβ 0 (h.upper_isSmoothEmbedding 0)⟩

end Clifford

section Shear

/-- The shear of the torus of two angles which turns the point `(u, v)` by the angle `g (Im v)` in
the first factor, for the smooth function `g` with `g x = exp (-1 / x)` for positive `x` and
`g x = 0` otherwise. -/
noncomputable def torusShear (p : AngleTorus) : AngleTorus :=
  AngleTorus.mk (p.1 * Circle.exp (expNegInvGlue (p.2 : ℂ).im)) p.2

/-- A curve of the torus after the shear has the velocity of the curve plus a real multiple of its
imaginary part, with a factor that depends only on the point. -/
theorem exists_velocity_torusShear : ∃ k : AngleTorus → ℝ, ∀ (c : Circle → AngleTorus) (s : Circle),
    Continuous c → velocity c s ≠ 0 → velocity (torusShear ∘ c) s =
      (((velocity c s).re + k (c s) * (velocity c s).im : ℝ) : ℂ) +
        ((velocity c s).im : ℂ) * Complex.I := by
  refine ⟨fun p => deriv (fun y => expNegInvGlue (Real.sin ((p.2 : ℂ).arg + y))) 0,
    fun c s hc hv => ?_⟩
  set Z : ℝ → ℂ := fun θ => chartAt ℂ (c s) (c (s * Circle.exp θ)) with hZdef
  have hZ : HasDerivAt Z (velocity c s) 0 := (differentiableAt_of_deriv_ne_zero hv).hasDerivAt
  have hZ0 : Z 0 = 0 := by
    change AngleTorus.chart (c s) (c (s * Circle.exp 0)) = 0
    rw [Circle.exp_zero, mul_one, AngleTorus.chart_apply, AngleTorus.angleChart_apply,
      AngleTorus.angleChart_apply, div_self', Circle.coe_one, Complex.arg_one]
    simp
  have hre : HasDerivAt (fun θ => (Z θ).re) (velocity c s).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hZ
  have him : HasDerivAt (fun θ => (Z θ).im) (velocity c s).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hZ
  set a : ℝ := ((c s).1 : ℂ).arg
  set b : ℝ := ((c s).2 : ℂ).arg
  set G : ℝ → ℝ := fun y => expNegInvGlue (Real.sin (b + y)) with hGdef
  have hG : HasDerivAt G (deriv G 0) 0 := by
    have h1 : ContDiff ℝ ∞ G :=
      expNegInvGlue.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.add contDiff_id))
    exact (h1.differentiable (by simp) 0).hasDerivAt
  have hGZ : HasDerivAt (fun θ => G (Z θ).im) (deriv G 0 * (velocity c s).im) 0 := by
    have h0 : (Z 0).im = 0 := by rw [hZ0, Complex.zero_im]
    rw [← h0] at hG
    have h1 := hG.comp 0 him
    rw [h0] at h1
    exact h1
  set φ : ℝ → ℂ := fun θ => (((a + (Z θ).re + G (Z θ).im : ℝ)) : ℂ) +
    ((b + (Z θ).im : ℝ) : ℂ) * Complex.I with hφdef
  have hφ : HasDerivAt φ ((((velocity c s).re + deriv G 0 * (velocity c s).im : ℝ) : ℂ) +
      ((velocity c s).im : ℂ) * Complex.I) 0 :=
    ((hre.const_add a).add hGZ).ofReal_comp.add
      ((him.const_add b).ofReal_comp.mul_const Complex.I)
  have hpr : ∀ᶠ θ in nhds (0 : ℝ), torusShear (c (s * Circle.exp θ)) = AngleTorus.proj (φ θ) := by
    filter_upwards [Manifold3.eventually_eq_chartAt_symm (H := ℂ) hc s] with θ hθ
    have h1 : c (s * Circle.exp θ) =
        AngleTorus.mk ((c s).1 * Circle.exp (Z θ).re) ((c s).2 * Circle.exp (Z θ).im) := hθ
    have h2 : (c s).2 * Circle.exp (Z θ).im = Circle.exp (b + (Z θ).im) := by
      rw [Circle.exp_add, Circle.exp_arg]
    have h3 : ((Circle.exp (b + (Z θ).im) : Circle) : ℂ).im = Real.sin (b + (Z θ).im) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have h4 : (φ θ).re = a + (Z θ).re + G (Z θ).im := by simp [hφdef]
    have h5 : (φ θ).im = b + (Z θ).im := by simp [hφdef]
    rw [h1, AngleTorus.proj, h4, h5, Circle.exp_add, Circle.exp_add a, Circle.exp_arg]
    change AngleTorus.mk ((c s).1 * Circle.exp (Z θ).re *
      Circle.exp (expNegInvGlue (((c s).2 * Circle.exp (Z θ).im : Circle) : ℂ).im))
      ((c s).2 * Circle.exp (Z θ).im) = _
    rw [h2, h3]
  have h0 : torusShear (c s) = AngleTorus.proj (φ 0) := by
    have h := hpr.self_of_nhds
    rwa [Circle.exp_zero, mul_one] at h
  have hd := AngleTorus.hasDerivAt_chartAt_proj_comp (p := torusShear (c s)) hφ
    (h0 ▸ mem_chart_source ℂ _)
  refine (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [hpr] with θ hθ
  exact congrArg (chartAt ℂ (torusShear (c s))) hθ

/-- Example (smooth, not analytic). The torus of two angles, mapped onto the Clifford torus by
`(u, v) ↦ (u exp (i g (Im v)), v) / √2` with `g x = exp (-1 / x)` for positive `x` and `g x = 0`
otherwise, is a complex structure on the Heegaard surface of the two solid tori, and the map is
not analytic. -/
theorem exists_isSurfaceComplexStructure_not_analytic :
    ∃ ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsSurfaceComplexStructure (Manifold.sphereOrientation 3) 1 solidTorusLe solidTorusGe ι ∧
        ¬ ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ω ι := by
  obtain ⟨ι₀, -, α, β, hι₀, -, hα, hβ⟩ := exists_clifford_data
  obtain ⟨w, hw⟩ := exists_clifford_basepoint
  have hcont : Continuous fun p : AngleTorus =>
      p.1 * Circle.exp (expNegInvGlue (p.2 : ℂ).im) :=
    AngleTorus.continuous_fst.mul (Circle.exp.continuous.comp
      ((expNegInvGlue.contDiff (n := 0)).continuous.comp (Complex.continuous_im.comp
        (continuous_subtype_val.comp AngleTorus.continuous_snd))))
  have hι : ∀ u v : Circle, ((ι₀ ∘ torusShear) (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[((u : ℂ) * Complex.exp ((expNegInvGlue (v : ℂ).im : ℂ) * Complex.I)).re / √2,
        ((u : ℂ) * Complex.exp ((expNegInvGlue (v : ℂ).im : ℂ) * Complex.I)).im / √2,
        (v : ℂ).re / √2, (v : ℂ).im / √2] := fun u v => by
    change (ι₀ (AngleTorus.mk (u * Circle.exp (expNegInvGlue (v : ℂ).im)) v) :
      EuclideanSpace ℝ (Fin 4)) = _
    rw [hι₀, Circle.coe_mul, Circle.coe_exp]
  obtain ⟨hemb, hrange⟩ := isEmbedding_and_range_of_eq_cliffordLower
    (F := fun p => (p.1 * Circle.exp (expNegInvGlue (p.2 : ℂ).im), p.2)) (ι := ι₀ ∘ torusShear)
    (hcont.prodMk AngleTorus.continuous_snd)
    ⟨fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [h2] at h1
      exact Prod.ext (mul_right_cancel h1) h2,
      fun q => ⟨AngleTorus.mk (q.1 * (Circle.exp (expNegInvGlue (q.2 : ℂ).im))⁻¹) q.2,
        Prod.ext (inv_mul_cancel_right _ _) rfl⟩⟩
    fun p => Subtype.ext ((hι₀ _ _).trans (Manifold3.coe_cliffordLower _ _).symm)
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hg : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hL : ContDiff ℝ ∞ fun q : ℂ × ℂ => (!₂[
      (q.1 * Complex.exp ((expNegInvGlue q.2.im : ℂ) * Complex.I)).re / √2,
      (q.1 * Complex.exp ((expNegInvGlue q.2.im : ℂ) * Complex.I)).im / √2,
      q.2.re / √2, q.2.im / √2] : EuclideanSpace ℝ (Fin 4)) := by
    have h : ContDiff ℝ ∞ fun q : ℂ × ℂ =>
        q.1 * Complex.exp ((expNegInvGlue q.2.im : ℂ) * Complex.I) :=
      contDiff_fst.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (hg.comp (Complex.imCLM.contDiff.comp contDiff_snd))).mul contDiff_const))
    exact SmoothEmbedding.contDiff_vec4 ((Complex.reCLM.contDiff.comp h).div_const _)
      ((Complex.imCLM.contDiff.comp h).div_const _)
      ((Complex.reCLM.contDiff.comp contDiff_snd).div_const _)
      ((Complex.imCLM.contDiff.comp contDiff_snd).div_const _)
  have hL' : Differentiable ℝ fun e : EuclideanSpace ℝ (Fin 4) =>
      ((((√2 * e 0 : ℝ) : ℂ) + ((√2 * e 1 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((expNegInvGlue (√2 * e 3) : ℂ) * Complex.I)),
      ((√2 * e 2 : ℝ) : ℂ) + ((√2 * e 3 : ℝ) : ℂ) * Complex.I) := by
    have h : ∀ i : Fin 4, Differentiable ℝ fun e : EuclideanSpace ℝ (Fin 4) => √2 * e i :=
      fun i => (SmoothEmbedding.differentiable_coord i).const_mul _
    have h' : Differentiable ℝ fun e : EuclideanSpace ℝ (Fin 4) =>
        Complex.exp (-((expNegInvGlue (√2 * e 3) : ℂ) * Complex.I)) :=
      ((Complex.ofRealCLM.differentiable.comp
        ((hg.differentiable (by simp)).comp (h 3))).mul_const _).neg.cexp
    exact ((SmoothEmbedding.differentiable_ofReal_add_ofReal_mul_I (h 0) (h 1)).mul h').prodMk
      (SmoothEmbedding.differentiable_ofReal_add_ofReal_mul_I (h 2) (h 3))
  obtain ⟨hs, hinj⟩ := AngleTorus.contMDiff_and_injective_mfderiv hemb.continuous hL hL' hι
    fun u v => by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_div_cancel₀ _ h2, Complex.re_add_im]
      rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  refine ⟨ι₀ ∘ torusShear, ⟨(isPointedHeegaardDiagram_clifford_sphere hα hβ hw).isHeegaardSplitting,
    hemb, hs, hinj, hrange, fun c c' s t ε hv hv' hc => ?_⟩, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := exists_velocity_torusShear
    have hcc : Continuous c := hemb.continuous_iff.2 hc.2.1.continuous
    have hcc' : Continuous c' := hemb.continuous_iff.2 hc.2.2.1.continuous
    have hst : c s = c' t := by
      obtain ⟨-, -, -, -, -, ψ, -, -, -, h1, h2, -⟩ := hc
      exact hemb.injective (h1.symm.trans h2)
    have h1 := hk c s hcc hv
    have h1' := hk c' t hcc' hv'
    have hne : ∀ {x y r : ℝ}, (x : ℂ) + y * Complex.I ≠ 0 →
        ((x + r * y : ℝ) : ℂ) + y * Complex.I ≠ 0 := by
      intro x y r h h0
      have him : y = 0 := by simpa using congrArg Complex.im h0
      have hre : x = 0 := by simpa [him] using congrArg Complex.re h0
      exact h (by simp [him, hre])
    have h3 := pos_of_isHeegaardCrossing_clifford hι₀ (c := torusShear ∘ c) (c' := torusShear ∘ c')
      (s := s) (t := t) (ε := ε) ?_ ?_ hc
    · change 0 < ((ε : ℤ) : ℝ) * ((starRingEnd ℂ) (velocity (torusShear ∘ c) s) *
        velocity (torusShear ∘ c') t).im at h3
      rw [h1, h1', hst] at h3
      convert h3 using 2
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
        Complex.conj_im]
      ring
    · change velocity (torusShear ∘ c) s ≠ 0
      rw [h1]
      exact hne (by rwa [Complex.re_add_im])
    · change velocity (torusShear ∘ c') t ≠ 0
      rw [h1']
      exact hne (by rwa [Complex.re_add_im])
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hE : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ω
        fun p => ((ι₀ ∘ torusShear) p : EuclideanSpace ℝ (Fin 4)) :=
      (contMDiff_coe_sphere (m := ω) (n := 3)).comp h
    have h1 := (contMDiffAt_iff.1 (hE (AngleTorus.mk 1 1))).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
      modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h1
    have hx : extChartAt 𝓘(ℝ, ℂ) (AngleTorus.mk 1 1) (AngleTorus.mk 1 1) = (0 : ℂ) := by
      change AngleTorus.chart (AngleTorus.mk 1 1) (AngleTorus.mk 1 1) = 0
      rw [AngleTorus.chart_apply, AngleTorus.angleChart_apply, AngleTorus.angleChart_apply,
        div_self', div_self', Circle.coe_one, Complex.arg_one]
      simp
    rw [hx] at h1
    have h3 : ContDiffAt ℝ ω (fun θ : ℝ => (θ : ℂ) * Complex.I) 0 :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).contDiffAt
    have h4 : AnalyticAt ℝ (fun θ : ℝ => Real.sin (expNegInvGlue (Real.sin θ)) / √2) 0 := by
      have h5 := ((EuclideanSpace.proj (1 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt.comp (0 : ℝ)
          (ContDiffAt.comp (0 : ℝ) (by simpa using h1) h3)).analyticAt
      refine h5.congr (Filter.Eventually.of_forall fun θ => ?_)
      change ((ι₀ ∘ torusShear) (AngleTorus.mk (1 * Circle.exp ((θ : ℂ) * Complex.I).re)
        (1 * Circle.exp ((θ : ℂ) * Complex.I).im)) : EuclideanSpace ℝ (Fin 4)) 1 = _
      have hr : ((θ : ℂ) * Complex.I).re = 0 := by simp
      have hi : ((θ : ℂ) * Complex.I).im = θ := by simp
      rw [hι, hr, hi, Circle.exp_zero, one_mul, one_mul, Circle.coe_one, one_mul]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Complex.exp_ofReal_mul_I_im,
        Circle.coe_exp]
    rcases h4.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · obtain ⟨r, hr, hr0⟩ := Metric.eventually_nhds_iff.1 h0
      have hm : 0 < min (r / 2) 1 := lt_min (half_pos hr) one_pos
      have hs0 : 0 < Real.sin (min (r / 2) 1) := Real.sin_pos_of_pos_of_lt_pi hm
        ((min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]))
      have h6 := hr0 (y := min (r / 2) 1) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hm]
        exact (min_le_left _ _).trans_lt (half_lt_self hr))
      have h7 : 0 < expNegInvGlue (Real.sin (min (r / 2) 1)) := expNegInvGlue.pos_of_pos hs0
      have h8 : expNegInvGlue (Real.sin (min (r / 2) 1)) ≤ 1 := by
        rw [expNegInvGlue, if_neg hs0.not_ge, Real.exp_le_one_iff]
        exact neg_nonpos.2 (inv_nonneg.2 hs0.le)
      exact (div_pos (Real.sin_pos_of_pos_of_lt_pi h7 (h8.trans_lt
        (by linarith [Real.pi_gt_three]))) (Real.sqrt_pos.2 two_pos)).ne' h6
    · obtain ⟨r, hr, hr0⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h0)
      have hm : 0 < min (r / 2) 1 := lt_min (half_pos hr) one_pos
      refine hr0 (y := -min (r / 2) 1) (by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hm]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)) (neg_ne_zero.2 hm.ne') ?_
      rw [Real.sin_neg, expNegInvGlue.zero_of_nonpos, Real.sin_zero, zero_div]
      exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi hm.le
        ((min_le_right _ _).trans (by linarith [Real.pi_gt_three])))

end Shear

section Sphere

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold

variable {ι : OnePoint ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {α β : Fin (0 + 1 - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Example (the 3-sphere, genus zero). Split the unit sphere of `ℝ⁴` into the hemispheres
`0 ≤ x₁` (lower) and `x₁ ≤ 0` (upper), without circles, and take the basepoint `(-1, 0, 0, 0)`.
With the Riemann sphere `ℂ ∪ {∞}`, which has the coordinates `z` and `1 / z`, embedded onto the
equatorial sphere `x₁ = 0` by the inverse of the stereographic projection,
`z ↦ (|z|² - 1, 0, 2 Re z, 2 Im z) / (|z|² + 1)` and `∞ ↦ (1, 0, 0, 0)`, it is a Heegaard
diagram with a complex structure, for the standard orientation of the sphere: whenever the
images of two closed curves of the Riemann sphere cross with a sign, the velocities of the two
curves form the frame asked by the sign. -/
theorem isComplexHeegaardDiagram_sphere
    (hι : ∀ z : ℂ, (ι (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1), 0, 2 * z.re / (‖z‖ ^ 2 + 1), 2 * z.im / (‖z‖ ^ 2 + 1)])
    (hι' : (ι OnePoint.infty : EuclideanSpace ℝ (Fin 4)) = !₂[1, 0, 0, 0])
    (hw : (w : EuclideanSpace ℝ (Fin 4)) = !₂[-1, 0, 0, 0]) :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 0 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 1}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0}
      α β ![w] ι := by
  obtain rfl := SphereDiagram.eq_embed hι hι'
  obtain rfl : w = SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ) := by
    rw [SphereDiagram.embed_zero]
    exact Subtype.ext (hw.trans SphereDiagram.coe_wPt.symm)
  rw [← SphereDiagram.lower_eq, ← SphereDiagram.upper_eq]
  exact SphereDiagram.isComplexHeegaardDiagram α β

/-- Value (a crossing on the Riemann sphere). For the same embedding of the Riemann sphere, the
images of the unit circle `u ↦ u` and of the real line `u ↦ Im u / (1 + Re u)`, closed through
`∞`, cross at the image of the point `1` with the sign `-1`, for the standard orientation of the
3-sphere; the velocities of the two curves there are `i` and `1`, a negative frame. -/
theorem isHeegaardCrossing_sphere
    (hι : ∀ z : ℂ, (ι (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1), 0, 2 * z.re / (‖z‖ ^ 2 + 1), 2 * z.im / (‖z‖ ^ 2 + 1)])
    (hι' : (ι OnePoint.infty : EuclideanSpace ℝ (Fin 4)) = !₂[1, 0, 0, 0]) :
    IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 1}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0}
      (ι ∘ fun u : Circle => ((u : ℂ) : OnePoint ℂ))
      (ι ∘ fun u : Circle => if (u : ℂ).re = -1 then OnePoint.infty else
        ((((u : ℂ).im / (1 + (u : ℂ).re) : ℝ) : ℂ) : OnePoint ℂ))
      1 (Circle.exp (π / 2)) (-1) ∧
    velocity (fun u : Circle => ((u : ℂ) : OnePoint ℂ)) 1 = Complex.I ∧
    velocity (fun u : Circle => if (u : ℂ).re = -1 then OnePoint.infty else
      ((((u : ℂ).im / (1 + (u : ℂ).re) : ℝ) : ℂ) : OnePoint ℂ)) (Circle.exp (π / 2)) = 1 := by
  obtain rfl := SphereDiagram.eq_embed hι hι'
  rw [← SphereDiagram.lower_eq, ← SphereDiagram.upper_eq]
  exact ⟨SphereDiagram.isHeegaardCrossing_unitCircle_realLine,
    SphereDiagram.deriv_chartAt_unitCircle, SphereDiagram.deriv_chartAt_realLine⟩

/-- Non-example (genus zero, the opposite orientation of the sphere). For the opposite
orientation of the 3-sphere the same hemispheres and embedding of the Riemann sphere are no
complex structure on the surface, although no circles are chosen on it: the images of the unit
circle and of the real line now cross with the sign `1`, while the velocities `i` and `1` of the
two curves form a negative frame. -/
theorem not_isSurfaceComplexStructure_sphere_neg
    (hι : ∀ z : ℂ, (ι (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1), 0, 2 * z.re / (‖z‖ ^ 2 + 1), 2 * z.im / (‖z‖ ^ 2 + 1)])
    (hι' : (ι OnePoint.infty : EuclideanSpace ℝ (Fin 4)) = !₂[1, 0, 0, 0]) :
    ¬ IsSurfaceComplexStructure (-Manifold.sphereOrientation 3) 0
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 1}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0}
      ι := by
  obtain ⟨hc, hv, hv'⟩ := isHeegaardCrossing_sphere hι hι'
  exact (isComplexHeegaardDiagram_sphere (α := fun i => i.elim0) (β := fun i => i.elim0)
    (w := UnknotDiagram.wPt) hι hι' SphereDiagram.coe_wPt).complexStructure.not_neg_orientation
    (by rw [hv]; exact Complex.I_ne_zero) (by rw [hv']; exact one_ne_zero) hc

/-- Non-example (genus zero, the two hemispheres exchanged). With the hemisphere `x₁ ≤ 0` as
lower handlebody and the hemisphere `0 ≤ x₁` as upper handlebody, the same embedding of the
Riemann sphere is no complex structure on the surface: the equatorial sphere now has the
opposite orientation, as the boundary of the other hemisphere. -/
theorem not_isSurfaceComplexStructure_sphere_symm
    (hι : ∀ z : ℂ, (ι (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1), 0, 2 * z.re / (‖z‖ ^ 2 + 1), 2 * z.im / (‖z‖ ^ 2 + 1)])
    (hι' : (ι OnePoint.infty : EuclideanSpace ℝ (Fin 4)) = !₂[1, 0, 0, 0]) :
    ¬ IsSurfaceComplexStructure (Manifold.sphereOrientation 3) 0
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 1}
      ι := by
  obtain ⟨hc, hv, hv'⟩ := isHeegaardCrossing_sphere hι hι'
  exact (isComplexHeegaardDiagram_sphere (α := fun i => i.elim0) (β := fun i => i.elim0)
    (w := UnknotDiagram.wPt) hι hι' SphereDiagram.coe_wPt).complexStructure.not_symm
    (by rw [hv]; exact Complex.I_ne_zero) (by rw [hv']; exact one_ne_zero) hc

end Sphere

end HeegaardFloer
