import Canon.Geometry.Manifold.Corners.Compatible
import Canon.Geometry.Manifold.Corners.Sanity

/-!
# Tests for compatible charts of a manifold with corners

Compatibility is reflexive and symmetric and holds for charts with disjoint domains. For charts
with open domain and image it is the relation `OpenPartialHomeomorph.CornerCompatible` used by
atlases, so compatible charts of that kind have the same index at a common point. On the quadrant
the identity chart is compatible with the scaling `x ↦ 2x` and, on the half-line, with the
translation `x ↦ x + 1`, whose image `[1, ∞)` is not open; it is not compatible with the chart
`x ↦ x³`.
-/

namespace CornerCompatibleSanity

open Set
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- Every chart is compatible with itself: the transition map is the identity of its image. -/
theorem isCornerCompatible_self {U : Set X} {S : Set (EuclideanQuadrant m)} (φ : U ≃ₜ S) :
    φ.IsCornerCompatible φ :=
  ⟨⟨univ, id, isOpen_univ, contDiffOn_id, fun _ _ _ => ⟨mem_univ _, rfl⟩⟩,
    ⟨univ, id, isOpen_univ, contDiffOn_id, fun _ _ _ => ⟨mem_univ _, rfl⟩⟩⟩

/-- Compatibility is symmetric: the inverse of a diffeomorphism is a diffeomorphism. -/
theorem isCornerCompatible_comm {U U' : Set X} {S S' : Set (EuclideanQuadrant m)} (φ : U ≃ₜ S)
    (φ' : U' ≃ₜ S') : φ.IsCornerCompatible φ' ↔ φ'.IsCornerCompatible φ :=
  and_comm

/-- Charts with disjoint domains are compatible: there is no overlap to compare them on. -/
theorem isCornerCompatible_of_disjoint {U U' : Set X} {S S' : Set (EuclideanQuadrant m)}
    (φ : U ≃ₜ S) (φ' : U' ≃ₜ S') (h : Disjoint U U') : φ.IsCornerCompatible φ' :=
  ⟨⟨univ, id, isOpen_univ, contDiffOn_id,
      fun _ hx hx' => absurd hx' (disjoint_left.mp h hx)⟩,
    ⟨univ, id, isOpen_univ, contDiffOn_id,
      fun _ hx' hx => absurd hx' (disjoint_left.mp h hx)⟩⟩

/-- The instance of the last test for charts of the half-line. -/
theorem isCornerCompatible_of_disjoint_halfLine {U U' : Set (EuclideanQuadrant 1)}
    {S S' : Set (EuclideanQuadrant 1)} (φ : U ≃ₜ S) (φ' : U' ≃ₜ S') (h : Disjoint U U') :
    φ.IsCornerCompatible φ' :=
  isCornerCompatible_of_disjoint φ φ' h

omit [TopologicalSpace X] in
/-- For injective `f`, smoothness of the assignment `f x ↦ f' x` is smoothness of a map `t` with
`t (f x) = f' x` on the subset `f (U ∩ U')`, in the sense of `EuclideanQuadrant.SmoothOnSubset`. -/
theorem smoothTransition_iff_smoothOnSubset {U U' : Set X} (f : U → EuclideanQuadrant m)
    (f' : U' → EuclideanQuadrant m) (t : EuclideanQuadrant m → EuclideanQuadrant m)
    (ht : ∀ (x : X) (hx : x ∈ U) (hx' : x ∈ U'), t (f ⟨x, hx⟩) = f' ⟨x, hx'⟩) :
    EuclideanQuadrant.SmoothTransition f f' ↔
      EuclideanQuadrant.SmoothOnSubset
        {y | ∃ (x : X) (hx : x ∈ U), x ∈ U' ∧ f ⟨x, hx⟩ = y} t := by
  constructor
  · rintro ⟨W, g, hW, hg, h⟩
    refine ⟨W, g, hW, ?_, hg, ?_⟩
    · rintro _ ⟨_, ⟨x, hx, hx', rfl⟩, rfl⟩
      exact (h x hx hx').1
    · rintro _ ⟨x, hx, hx', rfl⟩
      rw [(h x hx hx').2, ht x hx hx']
  · rintro ⟨W, g, hW, hsub, hg, hgf⟩
    refine ⟨W, g, hW, hg, fun x hx hx' => ⟨hsub ⟨_, ⟨x, hx, hx', rfl⟩, rfl⟩, ?_⟩⟩
    rw [hgf _ ⟨x, hx, hx', rfl⟩, ht x hx hx']

/-- For charts with open domain and open image, compatibility is the relation
`OpenPartialHomeomorph.CornerCompatible` that atlases of manifolds with corners use. -/
theorem cornerCompatible_iff_isCornerCompatible
    (φ φ' : OpenPartialHomeomorph X (EuclideanQuadrant m)) :
    φ.CornerCompatible φ' ↔
      φ.toHomeomorphSourceTarget.IsCornerCompatible φ'.toHomeomorphSourceTarget := by
  have key : ∀ ψ ψ' : OpenPartialHomeomorph X (EuclideanQuadrant m),
      EuclideanQuadrant.SmoothTransition
          (fun u => (ψ.toHomeomorphSourceTarget u : EuclideanQuadrant m))
          (fun u => (ψ'.toHomeomorphSourceTarget u : EuclideanQuadrant m)) ↔
        EuclideanQuadrant.SmoothOnSubset (ψ.symm.trans ψ').source (ψ.symm.trans ψ') := by
    intro ψ ψ'
    have hsrc : (ψ.symm.trans ψ').source =
        {y | ∃ (x : X) (hx : x ∈ ψ.source), x ∈ ψ'.source ∧
          (ψ.toHomeomorphSourceTarget ⟨x, hx⟩ : EuclideanQuadrant m) = y} := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      refine (ψ.toPartialEquiv.image_source_inter_eq' ψ'.source).symm.trans ?_
      ext y
      constructor
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨x, hx, hx', rfl⟩
      · rintro ⟨x, hx, hx', rfl⟩
        exact ⟨x, ⟨hx, hx'⟩, rfl⟩
    rw [hsrc]
    refine smoothTransition_iff_smoothOnSubset _ _ _ fun x hx hx' => ?_
    show ψ' (ψ.symm (ψ x)) = ψ' x
    rw [ψ.left_inv hx]
  unfold OpenPartialHomeomorph.CornerCompatible Homeomorph.IsCornerCompatible
  rw [key φ φ', key φ' φ]

/-- Compatible charts with open domains and images have the same index at a common point of
their domains: the number of vanishing coordinates does not depend on the chart. -/
theorem cornerIndex_eq_of_isCornerCompatible
    {φ φ' : OpenPartialHomeomorph X (EuclideanQuadrant m)}
    (h : φ.toHomeomorphSourceTarget.IsCornerCompatible φ'.toHomeomorphSourceTarget) {x : X}
    (hx : x ∈ φ.source) (hx' : x ∈ φ'.source) : φ.cornerIndex x = φ'.cornerIndex x :=
  CornerSanity.cornerIndex_eq_of_cornerCompatible
    ((cornerCompatible_iff_isCornerCompatible φ φ').mpr h) hx hx'

/-- Example: the identity chart of `ℝ^m_+` and the chart `x ↦ 2x` are compatible; the transition
maps `y ↦ 2y` and `y ↦ y/2` extend to linear maps of `ℝ^m`. -/
theorem isCornerCompatible_refl_scaleChart (m : ℕ) :
    (OpenPartialHomeomorph.refl (EuclideanQuadrant m)).toHomeomorphSourceTarget.IsCornerCompatible
      (CornerSanity.scaleChart m).toHomeomorphSourceTarget :=
  (cornerCompatible_iff_isCornerCompatible _ _).mp (CornerSanity.cornerCompatible_refl_scaleChart m)

/-- The chart `x ↦ x + 1` of the half-line `ℝ^1_+ = [0, ∞)`, defined everywhere, with image the
closed subset `[1, ∞)`. -/
noncomputable def shiftChart :
    (univ : Set (EuclideanQuadrant 1)) ≃ₜ {y : EuclideanQuadrant 1 | 1 ≤ y.1 0} where
  toFun x := ⟨⟨WithLp.toLp 2 fun _ => x.1.1 0 + 1, fun _ => add_nonneg (x.1.2 0) zero_le_one⟩,
    le_add_of_nonneg_left (x.1.2 0)⟩
  invFun y := ⟨⟨WithLp.toLp 2 fun _ => y.1.1 0 - 1, fun _ => sub_nonneg.mpr y.2⟩, mem_univ _⟩
  left_inv x := Subtype.ext <| EuclideanQuadrant.ext _ _ <| by
    ext i
    rw [Subsingleton.elim i 0]
    show x.1.1 0 + 1 - 1 = x.1.1 0
    ring
  right_inv y := Subtype.ext <| EuclideanQuadrant.ext _ _ <| by
    ext i
    rw [Subsingleton.elim i 0]
    show y.1.1 0 - 1 + 1 = y.1.1 0
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ?_)
    exact ((PiLp.continuous_apply 2 _ 0).comp
      (continuous_subtype_val.comp continuous_subtype_val)).add continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ?_)
    exact ((PiLp.continuous_apply 2 _ 0).comp
      (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const

/-- The chart `shiftChart` adds one to the coordinate. -/
theorem shiftChart_apply (x : (univ : Set (EuclideanQuadrant 1))) :
    (shiftChart x).1.1 0 = x.1.1 0 + 1 :=
  rfl

/-- The image `[1, ∞)` of `shiftChart` is not an open subset of the half-line: it does not
contain the points `1 - ε` near its point `1`. -/
theorem not_isOpen_setOf_one_le : ¬ IsOpen {y : EuclideanQuadrant 1 | 1 ≤ y.1 0} := by
  intro h
  have hcont : Continuous fun t : Icc (0 : ℝ) 1 =>
      (⟨WithLp.toLp 2 fun _ => (t : ℝ), fun _ => t.2.1⟩ : EuclideanQuadrant 1) := by
    refine Continuous.subtype_mk ?_ _
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_subtype_val)
  have h' : IsOpen {t : Icc (0 : ℝ) 1 | 1 ≤ (t : ℝ)} := h.preimage hcont
  have h1 : {t : Icc (0 : ℝ) 1 | 1 ≤ (t : ℝ)} = {⟨1, by norm_num, le_rfl⟩} := by
    ext t
    constructor
    · intro ht
      exact Subtype.ext (le_antisymm t.2.2 ht)
    · intro ht
      rw [mem_singleton_iff.mp ht]
      exact le_refl (1 : ℝ)
  rw [h1] at h'
  have hc : IsClopen ({⟨1, by norm_num, le_rfl⟩} : Set (Icc (0 : ℝ) 1)) := ⟨isClosed_singleton, h'⟩
  rcases isClopen_iff.mp hc with h0 | h0
  · exact singleton_ne_empty _ h0
  · have : (⟨0, le_rfl, by norm_num⟩ : Icc (0 : ℝ) 1) ∈
        ({⟨1, by norm_num, le_rfl⟩} : Set (Icc (0 : ℝ) 1)) := h0 ▸ mem_univ _
    have h01 : (0 : ℝ) = 1 := congrArg Subtype.val (mem_singleton_iff.mp this)
    norm_num at h01

/-- Example: the identity chart of the half-line and the chart `x ↦ x + 1`, whose image is not
open, are compatible; the transition maps are the translations by `1` and by `-1`. -/
theorem isCornerCompatible_refl_shiftChart :
    (Homeomorph.refl (univ : Set (EuclideanQuadrant 1))).IsCornerCompatible shiftChart := by
  constructor
  · refine ⟨univ, fun v => v + WithLp.toLp 2 fun _ => 1, isOpen_univ,
      (contDiff_id.add contDiff_const).contDiffOn, fun x hx hx' => ⟨mem_univ _, ?_⟩⟩
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  · refine ⟨univ, fun v => v + WithLp.toLp 2 fun _ => -1, isOpen_univ,
      (contDiff_id.add contDiff_const).contDiffOn, fun x hx hx' => ⟨mem_univ _, ?_⟩⟩
    ext i
    rw [Subsingleton.elim i 0]
    show x.1 0 + 1 + -1 = x.1 0
    ring

/-- Non-example: there is a chart of the half-line, defined everywhere and cubing the
coordinate, with which the identity chart is not compatible. The transition map `x ↦ x³` is
smooth, but its inverse `x ↦ x^(1/3)` has no differentiable extension near `0`. -/
theorem exists_not_isCornerCompatible_refl_cube :
    ∃ e : (univ : Set (EuclideanQuadrant 1)) ≃ₜ (univ : Set (EuclideanQuadrant 1)),
      (∀ x, (e x).1.1 0 = (x.1.1 0) ^ 3) ∧
        ¬ (Homeomorph.refl (univ : Set (EuclideanQuadrant 1))).IsCornerCompatible e := by
  refine ⟨(CornerSanity.cubeHomeomorph 1).toOpenPartialHomeomorph.toHomeomorphSourceTarget,
    fun _ => rfl, fun h => ?_⟩
  refine CornerSanity.not_cornerCompatible_refl_of_cube
    (CornerSanity.cubeHomeomorph 1).toOpenPartialHomeomorph rfl (fun _ => rfl)
    ((cornerCompatible_iff_isCornerCompatible _ _).mpr ?_)
  exact h

/-- The same non-example with the charts in the other order: now the transition map is
`x ↦ x^(1/3)` and its inverse is the smooth map `x ↦ x³`. -/
theorem exists_not_isCornerCompatible_cube_refl :
    ∃ e : (univ : Set (EuclideanQuadrant 1)) ≃ₜ (univ : Set (EuclideanQuadrant 1)),
      (∀ x, (e x).1.1 0 = (x.1.1 0) ^ 3) ∧
        ¬ e.IsCornerCompatible (Homeomorph.refl (univ : Set (EuclideanQuadrant 1))) := by
  obtain ⟨e, he, hn⟩ := exists_not_isCornerCompatible_refl_cube
  exact ⟨e, he, fun h => hn ((isCornerCompatible_comm _ _).mp h)⟩

end CornerCompatibleSanity
