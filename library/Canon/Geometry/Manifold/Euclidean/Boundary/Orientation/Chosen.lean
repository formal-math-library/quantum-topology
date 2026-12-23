import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Form
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Embedding

namespace Manifold.BoundaryForm

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Manifold.BoundaryChartChange

/-- The map `z ↦ (0, z)` onto the hyperplane is the header's `toHyperplane`. -/
theorem insertZeroHyp_eq_toHyperplane {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    insertZeroHyp m z = toHyperplane m z := by
  apply Subtype.ext
  ext i
  change insertZero (m + 1) z i = (toHyperplane m z : EuclideanSpace ℝ (Fin (m + 1))) i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [toHyperplane, insertZero]
  · simp [toHyperplane, insertZero]

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- P8 at `n = m + 1`, for a Hausdorff σ-compact `M`: the header's
`BoundaryOrientationStatement`. -/
theorem boundaryOrientation_succ [T2Space M] [SigmaCompactSpace M] :
    BoundaryOrientationStatement (n := m + 1) M := by
  intro cs hM hcs o
  obtain ⟨N, hN⟩ := exists_outwardField (n := m + 1) M
  induction o using Quotient.inductionOn with
  | h α =>
  let : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) := cs
  have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M) := hM
  let bf := boundaryForm (m := m) (cs := cs) (hM := hM) hcs α N hN
  refine ⟨Quotient.mk _ bf, ?_⟩
  dsimp only [InducedBy]
  intro α' y β hβ hα' hβo w
  have hsr : SameRay ℝ (α'.toFun y) (bf.toFun y) := Quotient.exact hα' y
  refine (pos_iff_of_sameRay hsr (α'.ne_zero y) (bf.ne_zero y) w).trans ?_
  have h := pos_iff_of_boundary_mk α y (hN y.1 y.2) β hβ hβo fun i => toHyperplane m (w i)
  refine Iff.trans ?_ h
  change 0 < hyperplaneRestriction (N y.1) (α.toFun y.1) (fun i => insertZeroHyp m (w i)) ↔ _
  simp only [insertZeroHyp_eq_toHyperplane]

/-- P8 for a Hausdorff σ-compact `M` in every dimension `n ≥ 1`: the proposed statement
`Manifold.BoundaryChartChange.BoundaryOrientationStatementT2`. -/
theorem boundaryOrientationT2 (n : ℕ) [NeZero n] (N : Type*) [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] :
    BoundaryOrientationStatementT2 n N := by
  intro _ _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  exact boundaryOrientation_succ

end Manifold.BoundaryForm

namespace Manifold.InducedOrientation

open scoped Manifold ContDiff Bundle

open Manifold Manifold.BoundaryStatement Manifold.BoundaryChartChange Manifold.BoundaryChart
  Manifold.BoundaryForm

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

variable (m) in
/-- Pulling a form on the hyperplane `{v₁ = 0}` back to `ℝ^m` along `z ↦ (0, z)`, as a linear
map. -/
noncomputable def pullHyp :
    (boundaryHyperplane m [⋀^Fin m]→ₗ[ℝ] ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m) [⋀^Fin m]→ₗ[ℝ] ℝ) where
  toFun g := g.compLinearMap (insertZeroHyp m)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- The form of `∂M` at `y` is the pull-back of the interior product with `N y`. -/
theorem boundaryFormAt_eq_pullHyp (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1))
    (N : (y : M) → TangentSpace (𝓡∂ (m + 1)) y) (y : M) :
    boundaryFormAt α N y = pullHyp m (hyperplaneRestriction (N y) (α.toFun y)) :=
  rfl

/-- Top forms on the same ray have interior products with `u`, pulled back to `ℝ^m`, on the
same ray. -/
theorem sameRay_pullHyp_of_sameRay (u : EuclideanSpace ℝ (Fin (m + 1)))
    {f g : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ} (h : SameRay ℝ f g) :
    SameRay ℝ (pullHyp m (hyperplaneRestriction u f)) (pullHyp m (hyperplaneRestriction u g)) := by
  rw [hyperplaneRestriction_eq_smul, hyperplaneRestriction_eq_smul]
  exact ((h.map (boundaryRestriction m)).smul _).map (pullHyp m)

/-- For two outward vectors `u`, `u'`, the interior products of a top form with `u` and with
`u'`, pulled back to `ℝ^m`, lie on the same ray. -/
theorem sameRay_pullHyp_of_lt {u u' : EuclideanSpace ℝ (Fin (m + 1))} (hu : u 0 < 0)
    (hu' : u' 0 < 0) (f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    SameRay ℝ (pullHyp m (hyperplaneRestriction u f)) (pullHyp m (hyperplaneRestriction u' f)) := by
  rw [hyperplaneRestriction_eq_smul, hyperplaneRestriction_eq_smul]
  refine (((SameRay.refl (boundaryRestriction m f)).pos_smul_left ?_).pos_smul_right
    ?_).map (pullHyp m)
  · linarith
  · linarith

/-- Forms of `M` on the same ray at `y` give forms of `∂M` on the same ray at `y`. -/
theorem sameRay_boundaryFormAt {α α' : VolumeForm (𝓡∂ (m + 1)) M (m + 1)}
    (N : (y : M) → TangentSpace (𝓡∂ (m + 1)) y) (y : M)
    (h : SameRay ℝ (α.toFun y) (α'.toFun y)) :
    SameRay ℝ (boundaryFormAt α N y) (boundaryFormAt α' N y) :=
  sameRay_pullHyp_of_sameRay (N y) h

/-- Two outward vectors at `y` give forms of `∂M` on the same ray at `y`. -/
theorem sameRay_boundaryFormAt_field (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1))
    {N N' : (y : M) → TangentSpace (𝓡∂ (m + 1)) y} {y : M}
    (hN : (show EuclideanSpace ℝ (Fin (m + 1)) from N y) 0 < 0)
    (hN' : (show EuclideanSpace ℝ (Fin (m + 1)) from N' y) 0 < 0) :
    SameRay ℝ (boundaryFormAt α N y) (boundaryFormAt α N' y) :=
  sameRay_pullHyp_of_lt hN hN' (α.toFun y)

variable [cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M)]
  [hM : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M)]

/-- The orientation of `∂M` induced by an orientation `o = ⟦α⟧` of `M`, for restricted charts on
`∂M`, built from a smooth outward vector field `N`: the class of
`w ↦ α_y(N y, (0, w₁), …, (0, w_m))`. -/
noncomputable def boundaryOrientationOf (hcs : ChartsRestrict (n := m + 1) cs)
    (N : ContMDiffSection (𝓡∂ (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) (⊤ : ℕ∞)
      (TangentSpace (𝓡∂ (m + 1)) : M → Type))
    (hN : ∀ y ∈ (𝓡∂ (m + 1)).boundary M,
      (show EuclideanSpace ℝ (Fin (m + 1)) from N y) 0 < 0)
    (o : FormOrientation (𝓡∂ (m + 1)) M (m + 1)) :
    FormOrientation (𝓡 m) ((𝓡∂ (m + 1)).boundary M) m :=
  Quotient.map (fun α => boundaryForm hcs α N hN)
    (fun _ _ (h : ∀ _, SameRay ℝ _ _) y => sameRay_boundaryFormAt N y.1 (h y.1)) o

/-- The induced orientation of `∂M` does not depend on the outward field used to build it. -/
theorem boundaryOrientationOf_eq (hcs : ChartsRestrict (n := m + 1) cs)
    (N N' : ContMDiffSection (𝓡∂ (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) (⊤ : ℕ∞)
      (TangentSpace (𝓡∂ (m + 1)) : M → Type))
    (hN : ∀ y ∈ (𝓡∂ (m + 1)).boundary M,
      (show EuclideanSpace ℝ (Fin (m + 1)) from N y) 0 < 0)
    (hN' : ∀ y ∈ (𝓡∂ (m + 1)).boundary M,
      (show EuclideanSpace ℝ (Fin (m + 1)) from N' y) 0 < 0)
    (o : FormOrientation (𝓡∂ (m + 1)) M (m + 1)) :
    boundaryOrientationOf hcs N hN o = boundaryOrientationOf hcs N' hN' o := by
  induction o using Quotient.inductionOn with
  | h α =>
  exact Quotient.sound fun y => sameRay_boundaryFormAt_field α (hN y.1 y.2) (hN' y.1 y.2)

/-- The orientation `boundaryOrientationOf` is induced by `o`, outward normal first: at each
boundary point its positive frames are those that `FormOrientation.boundary o` makes positive
after `z ↦ (0, z)`. -/
theorem inducedBy_boundaryOrientationOf (hcs : ChartsRestrict (n := m + 1) cs)
    (N : ContMDiffSection (𝓡∂ (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) (⊤ : ℕ∞)
      (TangentSpace (𝓡∂ (m + 1)) : M → Type))
    (hN : ∀ y ∈ (𝓡∂ (m + 1)).boundary M,
      (show EuclideanSpace ℝ (Fin (m + 1)) from N y) 0 < 0)
    (o : FormOrientation (𝓡∂ (m + 1)) M (m + 1)) :
    InducedBy (n := m + 1) cs hM o (boundaryOrientationOf (m := m) hcs N hN o) := by
  induction o using Quotient.inductionOn with
  | h α =>
  let bf := boundaryForm (m := m) (cs := cs) (hM := hM) hcs α N hN
  let : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1 - 1))) ((𝓡∂ (m + 1)).boundary M) := cs
  have : IsManifold (𝓡 (m + 1 - 1)) ∞ ((𝓡∂ (m + 1)).boundary M) := hM
  dsimp only [InducedBy]
  intro α' y β hβ hα' hβo w
  have hsr : SameRay ℝ (α'.toFun y) (bf.toFun y) := Quotient.exact hα' y
  refine (pos_iff_of_sameRay hsr (α'.ne_zero y) (bf.ne_zero y) w).trans ?_
  have h := pos_iff_of_boundary_mk α y (hN y.1 y.2) β hβ hβo fun i => toHyperplane m (w i)
  refine Iff.trans ?_ h
  change 0 < hyperplaneRestriction (N y.1) (α.toFun y.1) (fun i => insertZeroHyp m (w i)) ↔ _
  simp only [insertZeroHyp_eq_toHyperplane]

end Manifold.InducedOrientation

namespace Manifold.InducedOrientation

open scoped Manifold ContDiff Bundle

open Manifold Manifold.BoundaryStatement Manifold.BoundaryChartChange Manifold.BoundaryChart
  Manifold.BoundaryForm

section Succ

variable {m : ℕ} (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A smooth vector field on `M` that points out of `M` at every boundary point. It is picked by
choice from `Manifold.BoundaryForm.exists_outwardField`; nothing below depends on which field is
picked. -/
noncomputable def outwardField :
    ContMDiffSection (𝓡∂ (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) (⊤ : ℕ∞)
      (TangentSpace (𝓡∂ (m + 1)) : M → Type) :=
  (exists_outwardField (n := m + 1) M).choose

/-- The field `outwardField M` points out of `M` at every boundary point. -/
theorem outwardField_lt : ∀ y ∈ (𝓡∂ (m + 1)).boundary M,
    (show EuclideanSpace ℝ (Fin (m + 1)) from outwardField M y) 0 < 0 :=
  (exists_outwardField (n := m + 1) M).choose_spec

variable {M}

/-- The orientation of `∂M`, with the restricted charts, induced by an orientation `o` of `M`
modelled on `𝓡∂ (m + 1)`, outward normal first.
Declared: Hausdorff σ-compact `M` only, narrower than the print, which asks just an oriented
tangent bundle; outward normal first; the chosen outward field is immaterial
(`boundaryOrientationSucc_eq`). -/
noncomputable def boundaryOrientationSucc (o : FormOrientation (𝓡∂ (m + 1)) M (m + 1)) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
      boundaryChartedSpace (m + 1) M
    haveI : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M) := isManifold_boundary (m + 1) M
    FormOrientation (𝓡 m) ((𝓡∂ (m + 1)).boundary M) m :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    boundaryChartedSpace (m + 1) M
  haveI : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M) := isManifold_boundary (m + 1) M
  boundaryOrientationOf (chartsRestrict_boundaryChartedSpace (m + 1) M) (outwardField M)
    (outwardField_lt M) o

/-- The chosen outward field does not matter: any smooth outward field `N` gives the same
orientation of `∂M` as `boundaryOrientationSucc`. -/
theorem boundaryOrientationSucc_eq
    (N : ContMDiffSection (𝓡∂ (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) (⊤ : ℕ∞)
      (TangentSpace (𝓡∂ (m + 1)) : M → Type))
    (hN : ∀ y ∈ (𝓡∂ (m + 1)).boundary M,
      (show EuclideanSpace ℝ (Fin (m + 1)) from N y) 0 < 0)
    (o : FormOrientation (𝓡∂ (m + 1)) M (m + 1)) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
      boundaryChartedSpace (m + 1) M
    haveI : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M) := isManifold_boundary (m + 1) M
    boundaryOrientationSucc o =
      boundaryOrientationOf (chartsRestrict_boundaryChartedSpace (m + 1) M) N hN o :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    boundaryChartedSpace (m + 1) M
  haveI : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M) := isManifold_boundary (m + 1) M
  boundaryOrientationOf_eq _ _ _ _ _ o

/-- `boundaryOrientationSucc o` is induced by `o` in the sense of the header's `InducedBy`. -/
theorem inducedBy_boundaryOrientationSucc (o : FormOrientation (𝓡∂ (m + 1)) M (m + 1)) :
    InducedBy (n := m + 1) (boundaryChartedSpace (m + 1) M) (isManifold_boundary (m + 1) M) o
      (boundaryOrientationSucc (m := m) o) :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    boundaryChartedSpace (m + 1) M
  haveI : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M) := isManifold_boundary (m + 1) M
  inducedBy_boundaryOrientationOf (chartsRestrict_boundaryChartedSpace (m + 1) M) _ _ o

end Succ

/-- The induced orientation of `∂M` in every dimension `n`, by cases on `n`: there is nothing to
build at `n = 0`, which `NeZero n` excludes, and at `n = m + 1` it is `boundaryOrientationSucc`.
An internal helper; its `n = 0` branch is closed by `absurd`. -/
noncomputable def boundaryOrientationAux : (n : ℕ) → [NeZero n] → (M : Type*) →
    [TopologicalSpace M] → [ChartedSpace (EuclideanHalfSpace n) M] →
    [IsManifold (𝓡∂ n) ∞ M] → [T2Space M] → [SigmaCompactSpace M] →
    FormOrientation (𝓡∂ n) M n →
    letI := boundaryChartedSpace n M
    haveI := isManifold_boundary n M
    FormOrientation (𝓡 (n - 1)) ((𝓡∂ n).boundary M) (n - 1)
  | 0, h, _, _, _, _, _, _ => absurd rfl (@NeZero.ne _ _ 0 h)
  | k + 1, _, _, _, _, _, _, _ => fun o => boundaryOrientationSucc (m := k) o

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- The orientation of `∂M`, with the restricted charts `boundaryChartedSpace n M`, induced by an
orientation `o` of `M`, outward normal first (Milnor–Stasheff, §17, p. 198).
Declared: Hausdorff σ-compact `M` only, narrower than the print, which asks just an oriented
tangent bundle; outward normal first; the chosen outward field is immaterial
(`boundaryOrientationSucc_eq`). -/
noncomputable def boundaryOrientation (o : FormOrientation (𝓡∂ n) M n) :
    letI := boundaryChartedSpace n M
    haveI := isManifold_boundary n M
    FormOrientation (𝓡 (n - 1)) ((𝓡∂ n).boundary M) (n - 1) :=
  boundaryOrientationAux n M o

/-- `boundaryOrientation o` is induced by `o`: at each boundary point `y`, a frame `w` of
`ℝ^{n-1}` is positive iff `(0, w)` is positive for `FormOrientation.boundary o y`. -/
theorem inducedBy_boundaryOrientation (o : FormOrientation (𝓡∂ n) M n) :
    InducedBy (boundaryChartedSpace n M) (isManifold_boundary n M) o (boundaryOrientation o) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  exact inducedBy_boundaryOrientationSucc o

end Manifold.InducedOrientation
