/-
Tests for relative vector fields and for the homology relation between vector fields.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.EulerStructure.SphereField
import Canon.Lemmas.EulerStructure.TorusWinding
import Canon.Lemmas.Manifold.TangentSection
import Mathlib.Analysis.Complex.Convex
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for relative vector fields and homologous vector fields

* General facts: without boundary a relative vector field is a continuous field without zeros; a
  positive multiple of a relative vector field is homologous to it; a homotopy on the whole
  manifold gives the relation; homologous fields are joined, at each point, by a path of nonzero
  vectors; on relative vector fields the relation is an equivalence relation.
* The half-space: a constant field is relative exactly when it points out of the half-space.
* The half-plane without the origin: two relative vector fields that are not homologous, because
  the fields of a homotopy point outward along both components of the boundary.
* The quadrant, a manifold with corners: at the corner a relative vector field points out of both
  sides, so it is not tangent to one of them.
* Vector spaces: constant fields; in the plane a constant field is homologous to its opposite, on
  the line it is not; a field with a zero and a discontinuous field are not relative.
* Lie groups: left-invariant fields; on the torus the field along the second circle is homologous
  to its opposite and to the field along the first circle; on the circle a left-invariant field
  is not homologous to its opposite; the three-dimensional torus carries a relative vector field.
* The flat torus: the winding fields are pairwise non-homologous, although at every single point
  their values are joined by paths of nonzero vectors, and every relative vector field is
  homologous to exactly one of them, so the classes are `ℤ²`, the first homology of the torus.
* The 3-sphere: all fields without zeros are homologous, the complement of a point being
  contractible, so there is one class, as `H₁(S³) = 0` asks.
* A manifold with one point: the punctured component is empty.
* Manifolds with several components: being homologous is decided component by component, and on
  two points the punctured components are empty.
-/

namespace SmoothEulerStructure

open scoped Manifold Topology
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- On a manifold without boundary, a relative vector field is the same thing as a continuous
vector field without zeros. -/
theorem isRelativeVectorField_iff_of_boundaryless [BoundarylessManifold I M]
    (u : ∀ x : M, TangentSpace I x) :
    IsRelativeVectorField I u ↔
      Continuous (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0 := by
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · refine fun h => ⟨h.1, h.2, fun x hx => ?_⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

/-- A vector field which vanishes at some point is not a relative vector field. -/
theorem not_isRelativeVectorField_of_eq_zero {u : ∀ x : M, TangentSpace I x} {x : M}
    (hx : u x = 0) : ¬ IsRelativeVectorField I u := fun h => h.2.1 x hx

/-- A positive continuous multiple of a relative vector field is homologous to it, by the
straight-line homotopy. -/
theorem homologous_smul_of_pos {u : ∀ x : M, TangentSpace I x} (hu : IsRelativeVectorField I u)
    {f : M → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    Homologous I u (fun x => f x • u x) := by
  intro x
  refine ⟨fun t y => ((1 - t) + t * f y) • u y, ?_, ?_, ?_⟩
  · have h1 : Continuous (fun p : ℝ × M => (⟨p.2, u p.2⟩ : TangentBundle I M)) :=
      hu.1.comp continuous_snd
    have h2 : Continuous (fun p : ℝ × M => (1 - p.1) + p.1 * f p.2) := by fun_prop
    exact Manifold.continuousOn_tangent_smul h1.continuousOn h2.continuousOn
  · intro t ht y _
    have hc : 0 < (1 - t) + t * f y := by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0]; norm_num
      · have := mul_pos h0 (hpos y)
        linarith [ht.2]
    refine ⟨smul_ne_zero hc.ne' (hu.2.1 y), fun hy => ?_⟩
    have hout := hu.2.2 y hy
    unfold IsOutward at hout ⊢
    have hmap :
        Filter.Tendsto (fun s : ℝ => s * ((1 - t) + t * f y)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Filter.Tendsto (fun s : ℝ => s * ((1 - t) + t * f y)) (𝓝 0)
            (𝓝 (0 * ((1 - t) + t * f y))) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun s hs => mul_pos hs hc
    filter_upwards [hmap.eventually hout] with s hs
    have h3 : (s * ((1 - t) + t * f y)) • (u y : E) = s • (((1 - t) + t * f y) • (u y : E)) :=
      mul_smul _ _ _
    exact h3 ▸ hs
  · intro y _
    constructor
    · simp
    · simp

/-- Two vector fields joined by a homotopy defined on the whole manifold, through fields without
zeros that point strictly outward along the boundary, are homologous. -/
theorem homologous_of_homotopy {u v : ∀ x : M, TangentSpace I x}
    (F : ℝ → ∀ y : M, TangentSpace I y)
    (hF : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ univ))
    (hrel : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y,
      F t y ≠ 0 ∧ (y ∈ I.boundary M → IsOutward I y (F t y)))
    (h0 : F 0 = u) (h1 : F 1 = v) : Homologous I u v := fun _ =>
  ⟨F, hF.mono (prod_mono_right (subset_univ _)), fun t ht y _ => hrel t ht y,
    fun y _ => ⟨congrFun h0 y, congrFun h1 y⟩⟩

/-- If `u` and `v` are homologous and `y` is a point with another point `x` in its component,
then `u y` and `v y` are joined by a path of nonzero tangent vectors at `y`. -/
theorem Homologous.exists_path_at {u v : ∀ x : M, TangentSpace I x} (h : Homologous I u v)
    {x y : M} (hy : y ∈ connectedComponent x) (hxy : y ≠ x) :
    ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) ∧
      γ 0 = u y ∧ γ 1 = v y := by
  obtain ⟨F, hF, hF', hF''⟩ := h x
  have hyS : y ∈ connectedComponent x \ {x} := ⟨hy, hxy⟩
  refine ⟨fun t => F t y, ?_, fun t ht => (hF' t ht y hyS).1, (hF'' y hyS).1, (hF'' y hyS).2⟩
  have h1 : ContinuousOn (fun t : ℝ => (⟨y, F t y⟩ : TangentBundle I M)) (Icc 0 1) :=
    hF.comp (f := fun t : ℝ => (t, y)) (by fun_prop) fun t ht => ⟨ht, hyS⟩
  exact Manifold.continuousOn_tangent_const_base_iff.1 h1

/-- Homologous fields keep the boundary condition: if `u` and `v` are homologous and `y` is a
boundary point with another point `x` in its component, then `v` points strictly outward
at `y`. -/
theorem Homologous.isOutward_right {u v : ∀ x : M, TangentSpace I x} (h : Homologous I u v)
    {x y : M} (hy : y ∈ connectedComponent x) (hxy : y ≠ x) (hb : y ∈ I.boundary M) :
    IsOutward I y (v y) := by
  obtain ⟨F, -, hF', hF''⟩ := h x
  have hyS : y ∈ connectedComponent x \ {x} := ⟨hy, hxy⟩
  have := (hF' 1 ⟨zero_le_one, le_rfl⟩ y hyS).2 hb
  rwa [(hF'' y hyS).2] at this

/-- Being homologous is an equivalence relation on the relative vector fields of `M`: a relative
vector field is homologous to itself by the constant homotopy, a homotopy can be run backwards,
and two homotopies can be run one after the other.  So every relative vector field has a
homology class. -/
theorem homologous_equivalence :
    Equivalence fun u v : {u : ∀ x : M, TangentSpace I x // IsRelativeVectorField I u} =>
      Homologous I u.1 v.1 :=
  ⟨fun u => .of_isRelativeVectorField u.2, fun h => h.symm, fun h h' => h.trans h'⟩

end General

section HalfSpace

variable {n : ℕ} [NeZero n]

/-- On the half-space `{x | 0 ≤ x 0}`, the vector `v` points strictly outward at a boundary
point exactly when its coordinate of index `0` is negative. -/
theorem isOutward_halfSpace_iff (x : EuclideanHalfSpace n) (hx : x.1 0 = 0)
    (v : EuclideanSpace ℝ (Fin n)) : IsOutward (𝓡∂ n) x v ↔ v 0 < 0 :=
  Manifold.eventually_sub_smul_mem_interior_range_iff x hx v

/-- On the half-space `{x | 0 ≤ x 0}`, the constant vector field `v` is a relative vector field
exactly when the coordinate of index `0` of `v` is negative, so that `v` points out of the
half-space along the boundary hyperplane. -/
theorem isRelativeVectorField_halfSpace_const_iff (v : EuclideanSpace ℝ (Fin n)) :
    IsRelativeVectorField (𝓡∂ n) (fun _ : EuclideanHalfSpace n => v) ↔ v 0 < 0 := by
  constructor
  · rintro ⟨-, -, h⟩
    have h0 : (0 : EuclideanHalfSpace n) ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n) :=
      (Manifold.euclideanHalfSpace_mem_boundary_iff 0).2 rfl
    exact (isOutward_halfSpace_iff 0 rfl v).1 (h 0 h0)
  · intro hv
    refine ⟨Manifold.continuous_tangent_modelSpace_iff.2 continuous_const, fun _ h0 => ?_,
      fun x hx => (isOutward_halfSpace_iff x
        ((Manifold.euclideanHalfSpace_mem_boundary_iff x).1 hx) v).2 hv⟩
    have : v 0 = 0 := by
      have h0' : v = 0 := h0
      rw [h0']; rfl
    linarith

/-- On the half-line `[0, ∞)`, the constant field `-e₀`, which points out of the half-line at
its end point, is a relative vector field. -/
theorem isRelativeVectorField_halfLine_neg :
    IsRelativeVectorField (𝓡∂ 1)
      (fun _ : EuclideanHalfSpace 1 => -EuclideanSpace.single 0 (1 : ℝ)) :=
  (isRelativeVectorField_halfSpace_const_iff _).2 (by simp)

/-- On the half-line `[0, ∞)`, the constant field `e₀`, which points into the half-line at its
end point, is not a relative vector field. -/
theorem not_isRelativeVectorField_halfLine_pos :
    ¬ IsRelativeVectorField (𝓡∂ 1)
      (fun _ : EuclideanHalfSpace 1 => EuclideanSpace.single 0 (1 : ℝ)) := fun h => by
  have := (isRelativeVectorField_halfSpace_const_iff _).1 h
  simp at this
  linarith

/-- On the half-plane `{x | 0 ≤ x 0}`, the constant field `e₁`, which is tangent to the boundary
line, is not a relative vector field. -/
theorem not_isRelativeVectorField_halfPlane_tangent :
    ¬ IsRelativeVectorField (𝓡∂ 2)
      (fun _ : EuclideanHalfSpace 2 => EuclideanSpace.single 1 (1 : ℝ)) := fun h => by
  have := (isRelativeVectorField_halfSpace_const_iff _).1 h
  simp at this

/-- On the half-plane `{x | 0 ≤ x 0}`, the constant field `-e₀`, which points outward, is not
homologous to the constant field `e₀`, which points inward, although a rotation joins them
through fields without zeros: a homotopy has to point outward along the boundary. -/
theorem not_homologous_halfPlane_neg_pos :
    ¬ Homologous (𝓡∂ 2) (fun _ : EuclideanHalfSpace 2 => -EuclideanSpace.single 0 (1 : ℝ))
      (fun _ => EuclideanSpace.single 0 (1 : ℝ)) := fun h => by
  let y : EuclideanHalfSpace 2 := ⟨EuclideanSpace.single 1 (1 : ℝ), by simp⟩
  have hy0 : y.1 0 = 0 := by simp [y]
  have hy : y ∈ connectedComponent (0 : EuclideanHalfSpace 2) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial
  have hne : y ≠ 0 := by
    intro h0
    have := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h0
    simp [y] at this
    exact one_ne_zero this
  have hout := h.isOutward_right hy hne ((Manifold.euclideanHalfSpace_mem_boundary_iff y).2 hy0)
  have := (isOutward_halfSpace_iff y hy0 _).1 hout
  simp at this
  linarith

end HalfSpace

section PuncturedHalfPlane

/-- The half-plane `{p | 0 ≤ p 0}` without the origin: a surface whose boundary, the line `p 0 = 0`
without the origin, has two components. -/
def puncturedHalfPlane : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{p | p.1 ≠ 0}, isOpen_ne.preimage continuous_subtype_val⟩

/-- On the half-plane without the origin a lift `a ↦ (p a, σ a)` to the tangent bundle is
continuous on `s` exactly when `p` and the vector part `σ` are: every preferred chart is the
inclusion. -/
theorem continuousOn_tangent_puncturedHalfPlane_iff {X : Type*} [TopologicalSpace X] {s : Set X}
    {p : X → puncturedHalfPlane} {σ : X → EuclideanSpace ℝ (Fin 2)} :
    ContinuousOn (fun a => (⟨p a, σ a⟩ : TangentBundle (𝓡∂ 2) puncturedHalfPlane)) s ↔
      ContinuousOn p s ∧ ContinuousOn σ s := by
  have key : ∀ (x : puncturedHalfPlane) (z : TangentBundle (𝓡∂ 2) puncturedHalfPlane),
      (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x z).2 = z.2 :=
    fun _ z => tangentCoordChange_self (I := 𝓡∂ 2) (mem_extChartAt_source z.1)
  constructor
  · refine fun h => ⟨fun a ha => ((FiberBundle.continuousWithinAt_totalSpace _ _).1 (h a ha)).1,
      fun a ha => ?_⟩
    exact ((FiberBundle.continuousWithinAt_totalSpace _ _).1 (h a ha)).2.congr
      (fun b _ => (key _ ⟨p b, σ b⟩).symm) (key _ ⟨p a, σ a⟩).symm
  · exact fun h a ha => (FiberBundle.continuousWithinAt_totalSpace _ _).2 ⟨h.1 a ha,
      (h.2 a ha).congr (fun b _ => key _ ⟨p b, σ b⟩) (key _ ⟨p a, σ a⟩)⟩

/-- On the half-plane without the origin, a continuous family of nonzero vectors whose coordinate
of index `0` is negative along the boundary is a relative vector field. -/
theorem isRelativeVectorField_puncturedHalfPlane
    {u : puncturedHalfPlane → EuclideanSpace ℝ (Fin 2)} (hu : Continuous u) (h0 : ∀ p, u p ≠ 0)
    (hb : ∀ p, p.1.1 0 = 0 → u p 0 < 0) : IsRelativeVectorField (𝓡∂ 2) u := by
  refine ⟨?_, h0, fun p hp => ?_⟩
  · rw [← continuousOn_univ]
    exact continuousOn_tangent_puncturedHalfPlane_iff.2 ⟨continuousOn_id, hu.continuousOn⟩
  · have h1 : p.1.1 0 = 0 := (Manifold.euclideanHalfSpace_mem_boundary_iff p.1).1 hp
    exact (isOutward_halfSpace_iff p.1 h1 (u p)).2 (hb p h1)

/-- **Every field of a homotopy points outward, not only the first and the last.**  On the
half-plane `{p | 0 ≤ p 0}` without the origin the fields `(p₀² - p₁², 2 p₀ p₁)` and `(-1, 0)` are
relative vector fields, but they are not homologous: along a half circle around the origin the
first turns once and the second does not turn, and in a homotopy the two ends of the half circle
keep vectors that point outward. -/
theorem not_homologous_puncturedHalfPlane :
    IsRelativeVectorField (𝓡∂ 2) (fun p : puncturedHalfPlane =>
        (!₂[p.1.1 0 ^ 2 - p.1.1 1 ^ 2, 2 * p.1.1 0 * p.1.1 1] : EuclideanSpace ℝ (Fin 2))) ∧
      IsRelativeVectorField (𝓡∂ 2) (fun _ : puncturedHalfPlane =>
        (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))) ∧
      ¬ Homologous (𝓡∂ 2) (fun p : puncturedHalfPlane =>
          (!₂[p.1.1 0 ^ 2 - p.1.1 1 ^ 2, 2 * p.1.1 0 * p.1.1 1] : EuclideanSpace ℝ (Fin 2)))
        (fun _ => (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))) := by
  have hz : ∀ p : puncturedHalfPlane, p.1.1 0 = 0 → p.1.1 1 ≠ 0 := fun p h0 h1 => p.2 <| by
    ext i; fin_cases i <;> [exact h0; exact h1]
  refine ⟨isRelativeVectorField_puncturedHalfPlane (by fun_prop) (fun p h => ?_) fun p hp => ?_,
    isRelativeVectorField_puncturedHalfPlane continuous_const (fun _ h => ?_) fun _ _ => ?_,
    fun h => ?_⟩
  · have h0 : p.1.1 0 ^ 2 - p.1.1 1 ^ 2 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 : 2 * p.1.1 0 * p.1.1 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    have h2 : p.1.1 0 = 0 := by
      by_contra hne
      have h3 : p.1.1 1 = 0 := by simpa [hne] using h1
      exact hne (by simpa [h3] using h0)
    exact hz p h2 (by simpa [h2] using h0)
  · have := hz p hp
    have h2 : 0 < p.1.1 1 ^ 2 := by positivity
    simpa [hp] using h2
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  · simp
  -- polar coordinates, with values in the half-plane for every angle
  · obtain ⟨P, hPc, hP⟩ : ∃ P : ℝ × ℝ → puncturedHalfPlane, Continuous P ∧ ∀ a, (P a).1.1 =
        !₂[Real.exp a.1 * |Real.cos a.2|, Real.exp a.1 * Real.sin a.2] := by
      refine ⟨fun a => ⟨⟨!₂[Real.exp a.1 * |Real.cos a.2|, Real.exp a.1 * Real.sin a.2],
        mul_nonneg (Real.exp_pos a.1).le (abs_nonneg _)⟩, fun h0 => ?_⟩,
        Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _, fun _ => rfl⟩
      have hc : Real.cos a.2 = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
      have hs : Real.sin a.2 = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
      simpa [hc, hs] using Real.sin_sq_add_cos_sq a.2
    obtain ⟨F, hF, hF', hF''⟩ := h (P (1, 0))
    -- the half circle of radius one
    let θ : unitInterval → ℝ := fun s => Real.pi * (s - 1 / 2)
    let c : unitInterval → puncturedHalfPlane := fun s => P (0, θ s)
    have hc : Continuous c := hPc.comp (by fun_prop)
    have hc0 : ∀ s, (c s).1.1 0 = Real.cos (θ s) := fun s => by
      have h0 : 0 ≤ Real.cos (θ s) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by simp only [θ]; nlinarith [s.2.1, Real.pi_pos])
        (by simp only [θ]; nlinarith [s.2.2, Real.pi_pos])
      simp [c, hP, abs_of_nonneg h0]
    have hc1 : ∀ s, (c s).1.1 1 = Real.sin (θ s) := fun s => by simp [c, hP]
    have hmem : ∀ s, c s ∈ connectedComponent (P (1, 0)) \ {P (1, 0)} := by
      refine fun s => ⟨(isPreconnected_range hPc).subset_connectedComponent
        ⟨_, rfl⟩ ⟨_, rfl⟩, fun h0 => ?_⟩
      have h1 : Real.exp 1 = Real.cos (θ s) := by
        rw [← hc0, mem_singleton_iff.1 h0]
        simp [hP]
      linarith [Real.cos_le_one (θ s), Real.add_one_le_exp 1]
    -- the fields of the homotopy along the half circle, as complex numbers
    let φ : unitInterval × unitInterval → ℂ := fun q => planeComplex (F q.1 (c q.2))
    have hφ : Continuous φ := by
      have h1 := hF.comp_continuous (f := fun q : unitInterval × unitInterval => ((q.1 : ℝ), c q.2))
        (by fun_prop) fun q => ⟨q.1.2, hmem q.2⟩
      exact continuous_planeComplex.comp (continuousOn_univ.1
        (continuousOn_tangent_puncturedHalfPlane_iff.1 h1.continuousOn).2)
    have hφ0 : ∀ q, φ q ≠ 0 := fun q => planeComplex_ne_zero (hF' q.1 q.1.2 _ (hmem q.2)).1
    have hre : ∀ t s, Real.cos (θ s) = 0 → (φ (t, s)).re < 0 := fun t s hs => by
      have h1 : (c s).1.1 0 = 0 := (hc0 s).trans hs
      have h2 := (isOutward_halfSpace_iff (c s).1 h1 _).1 ((hF' t t.2 _ (hmem s)).2
        ((Manifold.euclideanHalfSpace_mem_boundary_iff (c s).1).2 h1))
      simpa [φ, planeComplex] using h2
    have hθ0 : Real.cos (θ 0) = 0 := by
      rw [show θ 0 = -(Real.pi / 2) by simp [θ]; ring, Real.cos_neg, Real.cos_pi_div_two]
    have hθ1 : Real.cos (θ 1) = 0 := by
      rw [show θ 1 = Real.pi / 2 by simp only [θ, Icc.coe_one]; ring, Real.cos_pi_div_two]
    have h0 : ∀ s : unitInterval, φ (0, s) = -Complex.exp (2 * Real.pi * s * Complex.I) := by
      intro s
      have h1 : φ (0, s) = Complex.exp (θ s * Complex.I) ^ 2 := by
        simp only [φ, Icc.coe_zero, (hF'' _ (hmem s)).1, Complex.exp_mul_I, planeComplex, hc0, hc1]
        push_cast
        linear_combination (-Complex.sin (θ s) ^ 2) * Complex.I_sq
      rw [h1, ← Complex.exp_nat_mul, ← neg_one_mul, ← Complex.exp_neg_pi_mul_I, ← Complex.exp_add]
      congr 1
      simp only [θ]
      push_cast
      ring
    have h1 : ∀ s : unitInterval, φ (1, s) = -1 := fun s => by
      simp [φ, (hF'' _ (hmem s)).2, planeComplex]
    -- divided by a path through the left half-plane with the same ends, they become loops
    let d : unitInterval × unitInterval → ℂ := fun q =>
      (1 - q.2 : ℝ) • φ (q.1, 0) + (q.2 : ℝ) • φ (q.1, 1)
    have hd : ∀ q, d q ≠ 0 := fun q h => by
      have h2 : (d q).re < 0 := convex_halfSpace_re_lt 0 (hre q.1 0 hθ0) (hre q.1 1 hθ1)
        (sub_nonneg.2 q.2.2.2) q.2.2.1 (sub_add_cancel _ _)
      simp [h] at h2
    have key := lift_sub_eq_of_loops
      ⟨fun q => ⟨φ q / d q, div_ne_zero (hφ0 q) (hd q)⟩, (hφ.div (by fun_prop) hd).subtype_mk _⟩
      (fun t => Subtype.ext (by simp [d, hφ0])) ⟨fun s => 2 * Real.pi * s * Complex.I, by fun_prop⟩
      ⟨fun _ => 0, continuous_const⟩ (fun s => ?_) (fun s => ?_)
    · simp at key
    · have h2 : d (0, s) = -1 := by simp [d, h0]; ring
      simp [h2, h0]
    · have h2 : d (1, s) = -1 := by simp [d, h1]; ring
      simp [h2, h1]

end PuncturedHalfPlane

section Quadrant

variable {n : ℕ}

/-- On the quadrant `{x | ∀ i, 0 ≤ x i}` a vector points strictly outward exactly when its
coordinates are negative at all the sides `x i = 0` on which the point lies.  At the corner this is
asked of all coordinates. -/
theorem isOutward_quadrant_iff (x : EuclideanQuadrant n) (v : EuclideanSpace ℝ (Fin n)) :
    IsOutward (modelWithCornersEuclideanQuadrant n) x v ↔ ∀ i, x.1 i = 0 → v i < 0 := by
  have hint : interior (range (modelWithCornersEuclideanQuadrant n)) = {y | ∀ i, 0 < y i} := by
    change interior (range (Subtype.val : EuclideanQuadrant n → _)) = _
    rw [range_euclideanQuadrant, interior_euclideanQuadrant]
  have key : IsOutward (modelWithCornersEuclideanQuadrant n) x v ↔
      ∀ i, ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < x.1 i - t * v i := by
    unfold IsOutward
    rw [hint, ← Filter.eventually_all]
    exact Iff.rfl
  rw [key]
  refine forall_congr' fun i => ⟨fun h h0 => ?_, fun h => ?_⟩
  · obtain ⟨t, ht, ht0⟩ := (h.and self_mem_nhdsWithin).exists
    rw [h0] at ht
    exact neg_of_mul_neg_right (by linarith) (le_of_lt ht0)
  · rcases (x.2 i).lt_or_eq with h0 | h0
    · have hc : Filter.Tendsto (fun t : ℝ => x.1 i - t * v i) (𝓝[>] 0) (𝓝 (x.1 i - 0 * v i)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      exact hc.eventually_const_lt (by simpa using h0)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have := mul_neg_of_pos_of_neg ht (h h0.symm)
      linarith

/-- On the quadrant a field is a relative vector field exactly when it is continuous, has no zeros
and has, at every point of a side `x i = 0`, a negative coordinate of index `i`. -/
theorem isRelativeVectorField_quadrant_iff (u : EuclideanQuadrant n → EuclideanSpace ℝ (Fin n)) :
    IsRelativeVectorField (modelWithCornersEuclideanQuadrant n) u ↔
      Continuous u ∧ (∀ x, u x ≠ 0) ∧ ∀ x i, x.1 i = 0 → u x i < 0 := by
  refine and_congr Manifold.continuous_tangent_modelSpace_iff (and_congr Iff.rfl
    (forall_congr' fun x => ⟨fun h i hi => ?_, fun h _ => (isOutward_quadrant_iff x _).2 h⟩))
  refine (isOutward_quadrant_iff x _).1 (h ?_) i hi
  change x.1 ∈ frontier (range (Subtype.val : EuclideanQuadrant n → _))
  rw [frontier, range_euclideanQuadrant, interior_euclideanQuadrant]
  exact ⟨subset_closure x.2, fun h0 => (h0 i).ne' hi⟩

/-- On the quadrant of the plane the field `(-1, -p₀)` points strictly outward along both sides but
not at the corner, where it is tangent to one of them, so it is not a relative vector field. -/
theorem not_isRelativeVectorField_quadrant_corner :
    ¬ IsRelativeVectorField (modelWithCornersEuclideanQuadrant 2)
      fun p : EuclideanQuadrant 2 => (!₂[-1, -p.1 0] : EuclideanSpace ℝ (Fin 2)) := fun h => by
  have := ((isRelativeVectorField_quadrant_iff _).1 h).2.2 0 1 rfl
  change -(0 : ℝ) < 0 at this
  simp at this

end Quadrant

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a normed space, seen as a manifold over itself, the constant vector field `v` is a
relative vector field exactly when `v ≠ 0`. -/
theorem isRelativeVectorField_const_iff (v : E) :
    IsRelativeVectorField 𝓘(ℝ, E) (fun _ : E => v) ↔ v ≠ 0 := by
  constructor
  · intro h
    exact h.2.1 0
  · intro hv
    refine ⟨Manifold.continuous_tangent_modelSpace_iff.2 continuous_const, fun _ => hv,
      fun x hx => ?_⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

/-- On a normed space, a path of nonzero vectors from `v` to `w` makes the constant vector
fields `v` and `w` homologous. -/
theorem homologous_const_of_path {v w : E} (γ : ℝ → E) (hγ : ContinuousOn γ (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) (h0 : γ 0 = v) (h1 : γ 1 = w) :
    Homologous 𝓘(ℝ, E) (fun _ : E => v) (fun _ : E => w) := by
  refine homologous_of_homotopy (fun t _ => γ t) ?_ (fun t ht y => ⟨hne t ht, fun hy => ?_⟩)
    (funext fun _ => h0) (funext fun _ => h1)
  · refine Manifold.continuousOn_tangent_modelSpace_iff.2 ⟨continuous_snd.continuousOn, ?_⟩
    exact hγ.comp continuous_fst.continuousOn fun p hp => hp.1
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact absurd hy (notMem_empty y)

/-- On a normed space, the constant vector fields given by two linearly independent vectors are
homologous: the segment between the two vectors avoids the origin. -/
theorem homologous_const_of_linearIndependent {v w : E} (h : LinearIndependent ℝ ![v, w]) :
    Homologous 𝓘(ℝ, E) (fun _ : E => v) (fun _ : E => w) := by
  refine homologous_const_of_path (fun t => (1 - t) • v + t • w) (by fun_prop)
    (fun t _ h0 => ?_)
    (by simp) (by simp)
  have := LinearIndependent.pair_iff.1 h (1 - t) t h0
  linarith [this.1, this.2]

/-- In the plane, the constant vector fields `e₀` and `-e₀` are homologous: rotate `e₀` by a
half turn. -/
theorem homologous_const_neg_plane :
    Homologous 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun _ : EuclideanSpace ℝ (Fin 2) => EuclideanSpace.single 0 (1 : ℝ))
      (fun _ => -EuclideanSpace.single 0 (1 : ℝ)) := by
  refine homologous_const_of_path
    (fun t => Real.cos (Real.pi * t) • EuclideanSpace.single 0 (1 : ℝ) +
      Real.sin (Real.pi * t) • EuclideanSpace.single 1 (1 : ℝ)) (by fun_prop) (fun t _ h0 => ?_)
    (by simp) (by simp)
  have hc : Real.cos (Real.pi * t) = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h0
    simpa using this
  have hs : Real.sin (Real.pi * t) = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h0
    simpa using this
  have := Real.sin_sq_add_cos_sq (Real.pi * t)
  rw [hc, hs] at this
  norm_num at this

/-- On the real line, the constant vector fields `1` and `-1` are not homologous: a path of
nonzero real numbers cannot change sign. -/
theorem not_homologous_const_neg_real :
    ¬ Homologous 𝓘(ℝ, ℝ) (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => (-1 : ℝ)) := by
  intro h
  have hy : (1 : ℝ) ∈ connectedComponent (0 : ℝ) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial
  obtain ⟨γ, hγ, hne, h0, h1⟩ := h.exists_path_at hy one_ne_zero
  have h0' : γ 0 = 1 := h0
  have h1' : γ 1 = -1 := h1
  have : (0 : ℝ) ∈ γ '' Icc 0 1 := by
    apply intermediate_value_Icc' zero_le_one hγ
    rw [h0', h1']
    constructor <;> norm_num
  obtain ⟨t, ht, ht0⟩ := this
  exact hne t ht ht0

/-- On the real line, the vector field `x ↦ x` is not a relative vector field: it vanishes at the
origin. -/
theorem not_isRelativeVectorField_id :
    ¬ IsRelativeVectorField 𝓘(ℝ, ℝ) (fun x : ℝ => (x : ℝ)) := fun h => h.2.1 0 rfl

/-- On the real line, the vector field equal to `-1` on the negative half-line and to `1`
elsewhere is not a relative vector field: it has no zeros but it is not continuous. -/
theorem not_isRelativeVectorField_sign :
    ¬ IsRelativeVectorField 𝓘(ℝ, ℝ)
      (fun x : ℝ => if x < 0 then (-1 : ℝ) else (1 : ℝ)) := by
  intro h
  have hc : Continuous (fun x : ℝ => if x < 0 then (-1 : ℝ) else (1 : ℝ)) :=
    (Manifold.continuous_tangent_modelSpace_iff.1 h.1)
  have : (0 : ℝ) ∈ (fun x : ℝ => if x < 0 then (-1 : ℝ) else (1 : ℝ)) '' Icc (-1) 1 := by
    apply intermediate_value_Icc (by norm_num) hc.continuousOn
    norm_num
  obtain ⟨t, -, ht⟩ := this
  by_cases h0 : t < 0
  · simp [h0] at ht
  · simp [h0] at ht

end VectorSpace

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [IsManifold I 1 G] [BoundarylessManifold I G]

/-- On a Lie group without boundary, the left-invariant vector field of a nonzero vector of the
Lie algebra is a relative vector field. -/
theorem isRelativeVectorField_mulInvariantVectorField {v : GroupLieAlgebra I G} (hv : v ≠ 0) :
    IsRelativeVectorField I (mulInvariantVectorField v) := by
  refine ⟨Manifold.continuous_mulInvariantVectorField v,
    Manifold.mulInvariantVectorField_ne_zero hv, fun x hx => ?_⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact absurd hx (notMem_empty x)

/-- On a Lie group without boundary, let `v`, `w` be linearly independent vectors of the Lie
algebra and let `(a t, b t)`, `0 ≤ t ≤ 1`, be a path in the plane avoiding the origin.  Then the
left-invariant vector fields of `a 0 • v + b 0 • w` and of `a 1 • v + b 1 • w` are
homologous. -/
theorem homologous_mulInvariantVectorField_of_path {v w : GroupLieAlgebra I G}
    (h : LinearIndependent ℝ ![v, w]) (a b : ℝ → ℝ) (ha : ContinuousOn a (Icc 0 1))
    (hb : ContinuousOn b (Icc 0 1)) (hab : ∀ t ∈ Icc (0 : ℝ) 1, a t ≠ 0 ∨ b t ≠ 0) :
    Homologous I (mulInvariantVectorField (a 0 • v + b 0 • w))
      (mulInvariantVectorField (a 1 • v + b 1 • w)) := by
  intro x
  refine ⟨fun t => mulInvariantVectorField (a t • v + b t • w), ?_,
    fun t ht y _ => ⟨?_, fun hy => ?_⟩,
    fun y _ => ⟨rfl, rfl⟩⟩
  · have h1 : ContinuousOn (fun p : ℝ × G =>
        (⟨p.2, mulInvariantVectorField v p.2⟩ : TangentBundle I G))
        (Icc 0 1 ×ˢ (connectedComponent x \ {x})) :=
      ((Manifold.continuous_mulInvariantVectorField v).comp continuous_snd).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × G =>
        (⟨p.2, mulInvariantVectorField w p.2⟩ : TangentBundle I G))
        (Icc 0 1 ×ˢ (connectedComponent x \ {x})) :=
      ((Manifold.continuous_mulInvariantVectorField w).comp continuous_snd).continuousOn
    have ha' : ContinuousOn (fun p : ℝ × G => a p.1)
        (Icc 0 1 ×ˢ (connectedComponent x \ {x})) :=
      ha.comp continuous_fst.continuousOn fun p hp => hp.1
    have hb' : ContinuousOn (fun p : ℝ × G => b p.1)
        (Icc 0 1 ×ˢ (connectedComponent x \ {x})) :=
      hb.comp continuous_fst.continuousOn fun p hp => hp.1
    have := Manifold.continuousOn_tangent_smul_add_smul h1 h2 ha' hb'
    refine this.congr fun p _ => ?_
    exact congrArg (Bundle.TotalSpace.mk p.2)
      (Manifold.mulInvariantVectorField_smul_add_smul (a p.1) (b p.1) v w p.2)
  · refine Manifold.mulInvariantVectorField_ne_zero (fun h0 => ?_) y
    have := LinearIndependent.pair_iff.1 h (a t) (b t) h0
    rcases hab t ht with h1 | h1
    · exact h1 this.1
    · exact h1 this.2
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact absurd hy (notMem_empty y)

/-- On a Lie group without boundary, the left-invariant vector fields of two linearly
independent vectors of the Lie algebra are homologous. -/
theorem homologous_mulInvariantVectorField {v w : GroupLieAlgebra I G}
    (h : LinearIndependent ℝ ![v, w]) :
    Homologous I (mulInvariantVectorField v) (mulInvariantVectorField w) := by
  have := homologous_mulInvariantVectorField_of_path h (fun t => 1 - t) (fun t => t)
    (by fun_prop) (by fun_prop) (fun t _ => by
      by_cases ht : t = 0
      · left; rw [ht]; norm_num
      · right; exact ht)
  simpa using this

/-- On a Lie group without boundary whose Lie algebra has two linearly independent vectors `v`,
`w`, the left-invariant vector field of `v` is homologous to its opposite, the left-invariant
vector field of `-v`: rotate `v` by a half turn in the plane of `v` and `w`. -/
theorem homologous_mulInvariantVectorField_neg {v w : GroupLieAlgebra I G}
    (h : LinearIndependent ℝ ![v, w]) :
    Homologous I (mulInvariantVectorField v) (mulInvariantVectorField (-v)) := by
  have := homologous_mulInvariantVectorField_of_path h (fun t => Real.cos (Real.pi * t))
    (fun t => Real.sin (Real.pi * t)) (by fun_prop) (by fun_prop) (fun t _ => by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      have := Real.sin_sq_add_cos_sq (Real.pi * t)
      rw [hc.1, hc.2] at this
      norm_num at this)
  simpa using this

end LieGroup

section Torus

/-- The vector of the Lie algebra of the torus `S¹ × S¹` which is tangent to the first circle. -/
noncomputable def torusFirst : GroupLieAlgebra ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
  ((EuclideanSpace.single 0 1, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))

/-- The vector of the Lie algebra of the torus `S¹ × S¹` which is tangent to the second circle. -/
noncomputable def torusSecond : GroupLieAlgebra ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
  ((0, EuclideanSpace.single 0 1) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))

theorem linearIndependent_torusSecond_torusFirst :
    LinearIndependent ℝ ![torusSecond, torusFirst] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 : s • ((0, EuclideanSpace.single 0 1) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) +
      t • ((EuclideanSpace.single 0 1, 0) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 0 := h
  have ha := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => z.1 0) h1
  have hb := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => z.2 0) h1
  simp at ha hb
  exact ⟨hb, ha⟩

/-- The left-invariant vector field of the torus along the second circle, whose flow lines are
the circles `x × S¹`, is a relative vector field. -/
theorem isRelativeVectorField_torusSecond :
    IsRelativeVectorField ((𝓡 1).prod (𝓡 1)) (mulInvariantVectorField torusSecond) :=
  isRelativeVectorField_mulInvariantVectorField
    (by simpa using linearIndependent_torusSecond_torusFirst.ne_zero 0)

/-- On the torus, the field along the second circle is homologous to its opposite: its class
does not depend on the orientation of the circles `x × S¹`. -/
theorem homologous_torusSecond_neg :
    Homologous ((𝓡 1).prod (𝓡 1)) (mulInvariantVectorField torusSecond)
      (mulInvariantVectorField (-torusSecond)) :=
  homologous_mulInvariantVectorField_neg linearIndependent_torusSecond_torusFirst

/-- On the torus, the field along the second circle is homologous to the field along the first
circle: its class does not depend on which factor carries the flow lines. -/
theorem homologous_torusSecond_torusFirst :
    Homologous ((𝓡 1).prod (𝓡 1)) (mulInvariantVectorField torusSecond)
      (mulInvariantVectorField torusFirst) :=
  homologous_mulInvariantVectorField linearIndependent_torusSecond_torusFirst

/-- The vector of the Lie algebra of the three-dimensional torus `S¹ × S¹ × S¹` which is tangent
to the last circle. -/
noncomputable def torusThreeLast :
    GroupLieAlgebra (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ((Circle × Circle) × Circle) :=
  (((0, 0), EuclideanSpace.single 0 1) :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))

/-- The three-dimensional torus, a closed 3-manifold, carries a relative vector field: the
left-invariant field along the last circle. -/
theorem isRelativeVectorField_torusThreeLast :
    IsRelativeVectorField (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))
      (mulInvariantVectorField torusThreeLast) := by
  refine isRelativeVectorField_mulInvariantVectorField fun h => ?_
  have h1 : (((0, 0), EuclideanSpace.single 0 1) :
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) = 0 := h
  have := congrArg (fun z : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
    EuclideanSpace ℝ (Fin 1) => z.2 0) h1
  simp at this

end Torus

section Circle

/-- In a one-dimensional space, a path from a nonzero vector to its opposite passes through
zero. -/
theorem exists_eq_zero_of_path_neg {γ : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hγ : ContinuousOn γ (Icc 0 1)) (h : γ 1 = -γ 0) : ∃ t ∈ Icc (0 : ℝ) 1, γ t = 0 := by
  have hc : ContinuousOn (fun t => γ t 0) (Icc 0 1) := by fun_prop
  have h1 : γ 1 0 = -γ 0 0 := by rw [h]; rfl
  have key : (0 : ℝ) ∈ (fun t => γ t 0) '' Icc 0 1 := by
    rcases le_total (γ 0 0) 0 with h0 | h0
    · exact intermediate_value_Icc zero_le_one hc ⟨h0, by rw [h1]; linarith⟩
    · exact intermediate_value_Icc' zero_le_one hc ⟨by rw [h1]; linarith, h0⟩
  obtain ⟨t, ht, ht0⟩ := key
  refine ⟨t, ht, ?_⟩
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  exact ht0

/-- On the circle, a left-invariant vector field is never homologous to its opposite, unlike on
the torus: a path of nonzero vectors in a line cannot join a vector to its opposite. -/
theorem not_homologous_circle_neg (v : GroupLieAlgebra (𝓡 1) Circle) :
    ¬ Homologous (𝓡 1) (mulInvariantVectorField v) (mulInvariantVectorField (-v)) := by
  intro h
  have hy : (-1 : Circle) ∈ connectedComponent (1 : Circle) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial
  have hne : (-1 : Circle) ≠ 1 := by
    intro h1
    have := congrArg (fun z : Circle => (z : ℂ)) h1
    norm_num at this
  obtain ⟨γ, hγ, hnz, h0, h1⟩ := h.exists_path_at hy hne
  have hneg : mulInvariantVectorField (-v) (-1 : Circle) =
      -mulInvariantVectorField v (-1 : Circle) :=
    map_neg (mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => (-1 : Circle) * x) 1) v
  have h1' : γ 1 = -γ 0 := by rw [h1, h0, hneg]; rfl
  obtain ⟨t, ht, ht0⟩ := exists_eq_zero_of_path_neg hγ h1'
  exact hnz t ht ht0

/-- The circle carries a relative vector field: the left-invariant field of a nonzero vector. -/
theorem isRelativeVectorField_circle :
    IsRelativeVectorField (𝓡 1)
      (mulInvariantVectorField (G := Circle) (I := 𝓡 1) (EuclideanSpace.single 0 (1 : ℝ))) := by
  refine isRelativeVectorField_mulInvariantVectorField fun h => ?_
  have h1 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) = 0 := h
  have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h1
  simp at this

end Circle

section FlatTorus

open Manifold Manifold.FlatTorus

/-- **A pair on the torus which is not homologous, without boundary and in dimension two.**  On
`ℝ² / ℤ²` the constant field `e₀` is not homologous to the field turning once along the first
coordinate circle: both have no zeros, but their winding numbers along a circle missing the
removed point are `0` and `1`. -/
theorem not_homologous_torusFrame_winding :
    ¬ Homologous (𝓡 2) (fun q : FlatTorus 2 => torusFrame 0 q)
      (fun q : FlatTorus 2 =>
        (torusPhase ![1, 0] q).re • torusFrame 0 q +
          (torusPhase ![1, 0] q).im • torusFrame 1 q) := fun h => by
  have key : ∀ (n : Fin 2 → ℤ) (q : FlatTorus 2), (torusPhase n q).re • torusFrame 0 q +
      (torusPhase n q).im • torusFrame 1 q = windingField n q := by
    intro n q
    show (torusPhase n q).re • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
      (torusPhase n q).im • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      (!₂[(torusPhase n q).re, (torusPhase n q).im] : EuclideanSpace ℝ (Fin 2))
    ext i
    fin_cases i <;> simp
  have h0 : (fun q : FlatTorus 2 => torusFrame 0 q) = windingField 0 := by
    funext q
    obtain ⟨x, rfl⟩ := proj_surjective q
    have h1 : (windingField 0 (proj x) : EuclideanSpace ℝ (Fin 2)) =
        EuclideanSpace.single 0 (1 : ℝ) := by
      refine (windingField_proj 0 x).trans ?_
      show (_ : EuclideanSpace ℝ (Fin 2)) = (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
      apply PiLp.ext
      intro i
      fin_cases i <;> simp
    exact h1.symm
  rw [h0, funext (key ![1, 0])] at h
  have := congrFun (eq_of_homologous_windingField h) 0
  simp at this

/-- At every single point of the torus the values of two winding fields are joined by a path of
nonzero tangent vectors, the rotation of the angle; so what separates their classes is that a
homotopy is continuous in the point and in the time together. -/
theorem exists_path_windingField (n m : Fin 2 → ℤ) (q : FlatTorus 2) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), Continuous γ ∧ (∀ t, γ t ≠ 0) ∧
      γ 0 = windingField n q ∧ γ 1 = windingField m q := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  let θ : (Fin 2 → ℤ) → ℝ := fun k => 2 * Real.pi * (k 0 * x 0 + k 1 * x 1)
  let a : ℝ → ℝ := fun t => (1 - t) * θ n + t * θ m
  refine ⟨fun t => !₂[Real.cos (a t), Real.sin (a t)], by fun_prop, fun t h0 => ?_, ?_, ?_⟩
  · have hc : Real.cos (a t) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    have hs : Real.sin (a t) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    have := Real.sin_sq_add_cos_sq (a t)
    rw [hc, hs] at this
    norm_num at this
  · rw [windingField_proj]
    simp [a, θ]
  · rw [windingField_proj]
    simp [a, θ]

/-- Two winding fields of the torus are homologous exactly when they have the same winding
numbers. -/
theorem homologous_windingField_iff (n m : Fin 2 → ℤ) :
    Homologous (𝓡 2) (windingField n) (windingField m) ↔ n = m :=
  ⟨eq_of_homologous_windingField, fun h => h ▸
    Homologous.of_isRelativeVectorField (isRelativeVectorField_windingField n)⟩

/-- **The classes of the torus are `H₁(T²) = ℤ²`.**  Every relative vector field of the flat
torus is homologous to the winding field of exactly one pair of integers. -/
theorem existsUnique_homologous_windingField {u : (q : FlatTorus 2) → TangentSpace (𝓡 2) q}
    (hu : IsRelativeVectorField (𝓡 2) u) :
    ∃! n : Fin 2 → ℤ, Homologous (𝓡 2) u (windingField n) := by
  obtain ⟨n, hn⟩ := exists_homologous_windingField hu
  exact ⟨n, hn, fun m hm => eq_of_homologous_windingField (hm.symm.trans hn)⟩

end FlatTorus

section SphereThree

/-- **All fields without zeros of the 3-sphere are homologous.**  In the quaternion frame such a
field is a map to `ℝ³ ∖ 0`, and the complement of a point of the sphere is contractible.  With
no point removed this would fail, since maps `S³ → S²` are classified by the Hopf invariant. -/
theorem homologous_sphereThree {c c' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
    EuclideanSpace ℝ (Fin 3)} (hc : Continuous c) (hc' : Continuous c') (h0 : ∀ x, c x ≠ 0)
    (h0' : ∀ x, c' x ≠ 0) :
    Homologous (𝓡 3) (fun x => Manifold.quatFrame x (c x))
      (fun x => Manifold.quatFrame x (c' x)) := by
  intro x
  obtain ⟨F, hF, hne, h01⟩ := exists_homotopy_quatFrame hc hc' h0 h0' x
  refine ⟨F, hF.mono (prod_mono (subset_univ _) fun y hy => hy.2),
    fun t _ y hy => ⟨hne t y hy.2, fun hb => ?_⟩, fun y hy => h01 y hy.2⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
  exact absurd hb (notMem_empty y)

end SphereThree

section Subsingleton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- On a manifold with at most one point, any two vector fields are homologous: the component of
a point, with the point removed, is empty, so nothing is asked of the homotopy. -/
theorem homologous_of_subsingleton [Subsingleton M] (u v : ∀ x : M, TangentSpace I x) :
    Homologous I u v := by
  intro x
  have hS : connectedComponent x \ {x} = ∅ := by
    ext y
    simp [Subsingleton.elim y x]
  refine ⟨fun _ => u, ?_, ?_, ?_⟩
  · rw [hS, prod_empty]; exact continuousOn_empty _
  · intro t _ y hy; rw [hS] at hy; exact absurd hy (notMem_empty y)
  · intro y hy; rw [hS] at hy; exact absurd hy (notMem_empty y)

/-- On the one-point manifold `ℝ⁰`, whose only vector field is zero, this field is homologous to
itself: the point is removed from its component before a homotopy is asked for. -/
theorem homologous_point :
    Homologous 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : EuclideanSpace ℝ (Fin 0))) (fun _ => 0) :=
  homologous_of_subsingleton _ _

end Subsingleton

section Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **The class is made of the classes on the components.**  A field `v` is homologous to `u` as
soon as, for every component, it agrees there with some field homologous to `u`; the fields
chosen for two components need not be related on any common set. -/
theorem homologous_iff_forall_component (u v : ∀ x : M, TangentSpace I x) :
    Homologous I u v ↔ ∀ x : M, ∃ w : ∀ y : M, TangentSpace I y,
      Homologous I u w ∧ ∀ y ∈ connectedComponent x, w y = v y := by
  refine ⟨fun h x => ⟨v, h, fun _ _ => rfl⟩, fun h x => ?_⟩
  obtain ⟨w, hw, hwv⟩ := h x
  obtain ⟨F, hF, hF', hF''⟩ := hw x
  exact ⟨F, hF, hF', fun y hy => ⟨(hF'' y hy).1, (hF'' y hy).2.trans (hwv y hy.1)⟩⟩

/-- On the disjoint union of two points, the zero field is homologous to itself: the other point
is another component, on which nothing is asked while the first point is removed. -/
theorem homologous_twoPoints :
    Homologous 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
      (fun _ : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0) =>
        (0 : EuclideanSpace ℝ (Fin 0))) (fun _ => 0) := by
  intro x
  have hS : connectedComponent x \ {x} = ∅ := by
    rw [connectedComponent_eq_singleton, sdiff_self]
  refine ⟨fun _ _ => (0 : EuclideanSpace ℝ (Fin 0)), ?_, ?_, ?_⟩
  · rw [hS, prod_empty]; exact continuousOn_empty _
  · intro t _ y hy; rw [hS] at hy; exact absurd hy (notMem_empty y)
  · intro y hy; rw [hS] at hy; exact absurd hy (notMem_empty y)

end Components

end SmoothEulerStructure
