/-
Collar coordinates of a set of bands over a piece of the plane.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.Slab
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Collar coordinates of bands

The bicollars of a set of disjoint bands make one open embedding of `base × ℝ`, where `base` is a
compact piece of the plane with smooth boundary except at points carried to the curves bounding
`P`.  At a smooth boundary point it reads as a closed half-space, so such a point lies on the
boundary.  The collars of the boundary curves of the base embed in the plane with the curves
themselves on finitely many circles.

## Main definitions

* `SkeinStructure.Guts.IsBandChart`: collar coordinates of a set of bands.

## Main results

* `SkeinStructure.Guts.exists_halfSpace_chart`: the coordinates at a smooth boundary point.
* `SkeinStructure.Guts.IsBandChart.map`: homeomorphisms keeping the curves carry them along.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P T : Set X} {base : Set ℂ}

/-- The map `c` gives collar coordinates of the set `T` over the piece `base` of the plane: it is
an open embedding with `T` its zero level, the piece has a smooth boundary chart at each of its
points that is neither interior nor carried to the curves bounding `P`, and the collars of its
boundary embed in the plane with the boundary itself on finitely many circles. -/
structure IsBandChart (P T : Set X) (base : Set ℂ) (c : ↥base × ℝ → X) : Prop where
  isCompact : IsCompact base
  isOpenEmbedding : IsOpenEmbedding c
  range_zero : range (fun y => c (y, 0)) = T
  chart : ∀ y : base, c (y, 0) ∉ P ∩ parabolic P → (y : ℂ) ∈ interior base ∨
    ∃ ψ : OpenPartialHomeomorph ℂ ℂ, (y : ℂ) ∈ ψ.source ∧ (ψ y).im = 0 ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ w ∈ ψ.source, w ∈ base ↔ 0 ≤ (ψ w).im
  exists_circles : ∃ (ξ : ℂ × ℝ → ℂ) (n : ℕ) (a : Fin n → ℂ) (r : Fin n → ℝ),
    ContinuousOn ξ (frontier base ×ˢ univ) ∧ InjOn ξ (frontier base ×ˢ univ) ∧ (∀ k, 0 < r k) ∧
    ∀ y ∈ frontier base, ∀ v : ℝ, (∃ k, ‖ξ (y, v) - a k‖ = r k) ↔ v = 0

/-- Collar coordinates are carried along by a homeomorphism keeping the curves bounding `P`. -/
theorem IsBandChart.map {c : ↥base × ℝ → X} (hc : IsBandChart P T base c) (h : X ≃ₜ X)
    (hh : ∀ x, h x ∈ P ∩ parabolic P ↔ x ∈ P ∩ parabolic P) :
    IsBandChart P (h '' T) base (h ∘ c) where
  isCompact := hc.isCompact
  isOpenEmbedding := h.isOpenEmbedding.comp hc.isOpenEmbedding
  range_zero := by rw [← hc.range_zero, ← range_comp]; rfl
  chart y hy := hc.chart y fun h' => hy ((hh _).2 h')
  exists_circles := hc.exists_circles

/-- A homeomorphism keeping `P` keeps the curves bounding it. -/
theorem mem_curves_iff_of_image_eq (h : X ≃ₜ X) (hP : h '' P = P) (x : X) :
    h x ∈ P ∩ parabolic P ↔ x ∈ P ∩ parabolic P := by
  have h1 : h x ∈ P ↔ x ∈ P := by
    conv_lhs => rw [← hP]
    exact h.injective.mem_set_image
  have h2 : h x ∈ parabolic P ↔ x ∈ parabolic P := by
    conv_lhs => rw [← image_parabolic_homeomorph h hP]
    exact h.injective.mem_set_image
  exact and_congr h1 h2

/-- The closed half-space over the plane. -/
abbrev UpperSpace : Type :=
  ℂ × Ici (0 : ℝ)

/-- The closed half-space over the plane is the model half-space. -/
def upperSpaceHomeomorph : UpperSpace ≃ₜ EuclideanHalfSpace 3 where
  toFun p := ⟨!₂[(p.2 : ℝ), p.1.re, p.1.im], by simp; exact p.2.2⟩
  invFun q := ((q.1 1 : ℂ) + (q.1 2 : ℂ) * Complex.I, ⟨q.1 0, q.2⟩)
  left_inv p := by
    refine Prod.ext (Complex.ext ?_ ?_) (Subtype.ext ?_) <;> simp
  right_inv q := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    fun_prop

/-- At a smooth boundary point of the base the product with the line is a half-space: the first
coordinate is along the boundary and up the line, the last one into the base. -/
theorem exists_halfSpace_chart (y₀ : base) (ψ : OpenPartialHomeomorph ℂ ℂ)
    (hiff : ∀ w ∈ ψ.source, w ∈ base ↔ 0 ≤ (ψ w).im) :
    ∃ Φ : OpenPartialHomeomorph (↥base × ℝ) UpperSpace,
      Φ.source = {p : ↥base × ℝ | (p.1 : ℂ) ∈ ψ.source} ∧
      (∀ p ∈ Φ.source, (Φ p).1 = ((ψ p.1).re : ℂ) + (p.2 : ℂ) * Complex.I ∧
        ((Φ p).2 : ℝ) = (ψ p.1).im) ∧
      Φ.target = {q : UpperSpace | (q.1.re : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I ∈ ψ.target} ∧
      ∀ q ∈ Φ.target, (Φ.symm q).2 = q.1.im ∧
        ((Φ.symm q).1 : ℂ) = ψ.symm ((q.1.re : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I) := by
  classical
  set e : UpperSpace → ℂ := fun q => (q.1.re : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I with he
  have hec : Continuous e := by fun_prop
  set f : ↥base × ℝ → UpperSpace := fun p =>
    (((ψ p.1).re : ℂ) + (p.2 : ℂ) * Complex.I, ⟨max (ψ p.1).im 0, mem_Ici.2 (le_max_right _ _)⟩)
  set g : UpperSpace → ↥base × ℝ := fun q =>
    (if h : ψ.symm (e q) ∈ base then ⟨_, h⟩ else y₀, q.1.im)
  have hf : ∀ p : ↥base × ℝ, (p.1 : ℂ) ∈ ψ.source → e (f p) = ψ p.1 := fun p hp => by
    apply Complex.ext
    · simp [e, f]
    · simp [e, f, (hiff _ hp).1 p.1.2]
  have hg : ∀ q : UpperSpace, e q ∈ ψ.target → ((g q).1 : ℂ) = ψ.symm (e q) := fun q hq => by
    have : ψ.symm (e q) ∈ base := (hiff _ (ψ.map_target hq)).2 (by
      rw [ψ.right_inv hq, show (e q).im = (q.2 : ℝ) by simp [e]]
      exact q.2.2)
    simp [g, this]
  let Φ : OpenPartialHomeomorph (↥base × ℝ) UpperSpace :=
    { toFun := f
      invFun := g
      source := {p : ↥base × ℝ | (p.1 : ℂ) ∈ ψ.source}
      target := {q : UpperSpace | e q ∈ ψ.target}
      map_source' := fun p hp => by
        show e (f p) ∈ ψ.target
        rw [hf p hp]
        exact ψ.map_source hp
      map_target' := fun q hq => by
        show ((g q).1 : ℂ) ∈ ψ.source
        rw [hg q hq]
        exact ψ.map_target hq
      left_inv' := fun p hp => by
        refine Prod.ext (Subtype.ext ?_) (by simp [f, g])
        rw [hg _ (by rw [hf p hp]; exact ψ.map_source hp), hf p hp, ψ.left_inv hp]
      right_inv' := fun q hq => by
        have h : ψ (g q).1 = e q := by rw [hg q hq, ψ.right_inv hq]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · show ((ψ (g q).1).re : ℂ) + ((g q).2 : ℂ) * Complex.I = q.1
          rw [h]
          apply Complex.ext <;> simp [e, g]
        · show max (ψ (g q).1).im 0 = q.2
          rw [h, show (e q).im = (q.2 : ℝ) by simp [e]]
          exact max_eq_left q.2.2
      open_source := ψ.open_source.preimage (continuous_subtype_val.comp continuous_fst)
      open_target := ψ.open_target.preimage hec
      continuousOn_toFun := by
        have h : ContinuousOn (fun p : ↥base × ℝ => ψ p.1) {p | (p.1 : ℂ) ∈ ψ.source} :=
          ψ.continuousOn.comp (continuous_subtype_val.comp continuous_fst).continuousOn fun _ h => h
        refine ((Complex.continuous_ofReal.comp_continuousOn
          (Complex.continuous_re.comp_continuousOn h)).add (by fun_prop)).prodMk ?_
        exact Topology.IsInducing.subtypeVal.continuousOn_iff.2
          ((continuous_id.max continuous_const).comp_continuousOn
              (Complex.continuous_im.comp_continuousOn h))
      continuousOn_invFun := by
        refine ContinuousOn.prodMk ?_ (by fun_prop)
        refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
        exact (ψ.continuousOn_symm.comp hec.continuousOn fun _ h => h).congr fun q hq => hg q hq }
  exact ⟨Φ, rfl, fun p hp => ⟨rfl, max_eq_left ((hiff _ hp).1 p.1.2)⟩, rfl,
    fun q hq => ⟨rfl, hg q hq⟩⟩

/-- A smooth boundary point of the base lies on the boundary at every height. -/
theorem mem_boundary_of_chart {c : ↥base × ℝ → X} (hc : IsOpenEmbedding c) {y : base}
    {ψ : OpenPartialHomeomorph ℂ ℂ} (hy : (y : ℂ) ∈ ψ.source) (h0 : (ψ y).im = 0)
    (hiff : ∀ w ∈ ψ.source, w ∈ base ↔ 0 ≤ (ψ w).im) (v : ℝ) :
    c (y, v) ∈ TopManifold.boundary 3 X := by
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc]
  obtain ⟨Φ, hs, hΦ, -⟩ := exists_halfSpace_chart y ψ hiff
  have hp : (y, v) ∈ Φ.source := by rw [hs]; exact hy
  refine ⟨Φ.transHomeomorph upperSpaceHomeomorph, hp, ?_⟩
  show (upperSpaceHomeomorph (Φ (y, v))).1 0 = 0
  simpa [upperSpaceHomeomorph, h0] using (hΦ _ hp).2

/-- A point of the boundary in the range of collar coordinates is over the frontier of the base. -/
theorem mem_frontier_of_mem_boundary {c : ↥base × ℝ → X} (hc : IsOpenEmbedding c) {y : base}
    {v : ℝ} (hb : c (y, v) ∈ TopManifold.boundary 3 X) : (y : ℂ) ∈ frontier base := by
  refine ⟨subset_closure y.2, fun hint => ?_⟩
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc] at hb
  have hi : IsOpenEmbedding fun z : interior base => (⟨z, interior_subset z.2⟩ : base) :=
    ⟨IsEmbedding.inclusion interior_subset, by
      rw [show range (fun z : interior base => (⟨z, interior_subset z.2⟩ : base)) =
        Subtype.val ⁻¹' interior base from range_inclusion interior_subset]
      exact isOpen_interior.preimage continuous_subtype_val⟩
  have hj := hi.prodMap (IsOpenEmbedding.id (X := ℝ))
  rw [show (y, v) = Prod.map (fun z : interior base => (⟨z, interior_subset z.2⟩ : base)) id
      (⟨y, hint⟩, v) from rfl, TopManifold.mem_boundary_iff_of_isOpenEmbedding hj] at hb
  have : Nonempty (interior base) := ⟨⟨y, hint⟩⟩
  have hw := (isOpen_interior (s := base)).isOpenEmbedding_subtypeVal.prodMap
      (IsOpenEmbedding.id (X := ℝ))
  refine TopManifold.notMem_boundary_of_mem_source
    ((hw.toOpenPartialHomeomorph _).transHomeomorph
      ((toEuclidean : (ℂ × ℝ) ≃L[ℝ] _).toHomeomorph.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (by simp [Complex.finrank_real_complex]))).toHomeomorph)) ?_ hb
  trivial

end SkeinStructure.Guts

end
