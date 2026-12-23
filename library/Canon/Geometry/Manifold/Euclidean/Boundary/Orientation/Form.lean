import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Field

namespace Manifold.BoundaryForm

open Manifold Manifold.BoundaryChartChange

variable {m : ℕ}

/-- The interior product with a vector `u`, restricted to the hyperplane `{v₁ = 0}`:
`w ↦ f(u, w₁, …, w_m)`. For `u = -e₁` it is `boundaryRestriction m f`. -/
noncomputable def hyperplaneRestriction (u : EuclideanSpace ℝ (Fin (m + 1)))
    (f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    boundaryHyperplane m [⋀^Fin m]→ₗ[ℝ] ℝ :=
  (AlternatingMap.curryLeft (n := m) f u).compLinearMap (boundaryHyperplane m).subtype

/-- The value of `hyperplaneRestriction u f` on hyperplane vectors `w`: `f(u, w₁, …, w_m)`. -/
theorem hyperplaneRestriction_apply (u : EuclideanSpace ℝ (Fin (m + 1)))
    (f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ)
    (w : Fin m → boundaryHyperplane m) :
    hyperplaneRestriction u f w = f (Fin.cons u fun i => (w i : EuclideanSpace ℝ _)) :=
  rfl

/-- The value of `boundaryRestriction m f` on hyperplane vectors `w`: `f(-e₁, w₁, …, w_m)`. -/
theorem boundaryRestriction_apply' (f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ)
    (w : Fin m → boundaryHyperplane m) :
    boundaryRestriction m f w =
      f (Fin.cons (-EuclideanSpace.single 0 1) fun i => (w i : EuclideanSpace ℝ _)) :=
  rfl

/-- The part of `u` in the hyperplane: `u - c · (-e₁)` with `c = -u₁` has first coordinate
`0`. -/
theorem sub_smul_neg_single_mem (u : EuclideanSpace ℝ (Fin (m + 1))) :
    u - (-u 0) • (-EuclideanSpace.single 0 1) ∈ boundaryHyperplane m := by
  simp [boundaryHyperplane]

/-- The interior product with `u`, restricted to the hyperplane, is `-u₁` times the interior
product with `-e₁`: `f(u, w) = -u₁ · f(-e₁, w)` for hyperplane vectors `w`. -/
theorem hyperplaneRestriction_eq_smul (u : EuclideanSpace ℝ (Fin (m + 1)))
    (f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    hyperplaneRestriction u f = (-u 0) • boundaryRestriction m f := by
  ext w
  set e : EuclideanSpace ℝ (Fin (m + 1)) := -EuclideanSpace.single 0 1 with he
  set c : ℝ := -u 0 with hc
  set h : boundaryHyperplane m := ⟨u - c • e, sub_smul_neg_single_mem u⟩ with hh
  rw [AlternatingMap.smul_apply, hyperplaneRestriction_apply, boundaryRestriction_apply']
  calc f (Fin.cons u fun i => (w i : EuclideanSpace ℝ _))
      = f (Fin.cons (c • e + (h : EuclideanSpace ℝ (Fin (m + 1))))
          fun i => (w i : EuclideanSpace ℝ _)) := by
        rw [hh, Submodule.coe_mk, add_sub_cancel]
    _ = f (Fin.cons (c • e) fun i => (w i : EuclideanSpace ℝ _)) :=
        alternatingMap_cons_add_hyperplane f _ h w
    _ = c • f (Fin.cons e fun i => (w i : EuclideanSpace ℝ _)) :=
        f.toMultilinearMap.cons_smul _ c e

/-- `boundaryRestriction` loses nothing: a non-zero top form has a non-zero restriction. -/
theorem boundaryRestriction_ne_zero {f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ}
    (hf : f ≠ 0) : boundaryRestriction m f ≠ 0 := by
  intro h
  apply hf
  obtain ⟨b, hbi⟩ : ∃ b : Module.Basis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))),
      ∀ i, b i = EuclideanSpace.single i 1 :=
    ⟨PiLp.basisFun 2 ℝ (Fin (m + 1)), fun i => PiLp.basisFun_apply _ _ _ _⟩
  have hmem (i : Fin m) : b i.succ ∈ boundaryHyperplane m := by
    rw [hbi]
    simp [boundaryHyperplane, (Fin.succ_ne_zero i).symm]
  let w : Fin m → boundaryHyperplane m := fun i => ⟨b i.succ, hmem i⟩
  have h0 : f (Fin.cons (-EuclideanSpace.single 0 1) fun i => b i.succ) = 0 := by
    have h' : boundaryRestriction m f w = 0 := by rw [h]; rfl
    rw [boundaryRestriction_apply'] at h'
    exact h'
  have h1 : f (Fin.cons ((-1 : ℝ) • b 0) fun i => b i.succ) =
      (-1 : ℝ) • f (Fin.cons (b 0) fun i => b i.succ) :=
    f.toMultilinearMap.cons_smul _ _ _
  have he : (-1 : ℝ) • b 0 = -EuclideanSpace.single 0 1 := by rw [hbi, neg_one_smul]
  have hs : (Fin.cons (b 0) fun i => b i.succ : Fin (m + 1) → _) = ⇑b := Fin.cons_self_tail _
  rw [he, h0, hs, neg_one_smul] at h1
  have hfb : f b = 0 := by linarith
  rw [f.eq_smul_basis_det b, hfb, zero_smul]

/-- For an outward vector `u` (`u₁ < 0`) and a non-zero top form `f`, the interior product with
`u`, restricted to the hyperplane, is not zero. -/
theorem hyperplaneRestriction_ne_zero {u : EuclideanSpace ℝ (Fin (m + 1))} (hu : u 0 < 0)
    {f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    hyperplaneRestriction u f ≠ 0 := by
  rw [hyperplaneRestriction_eq_smul]
  exact smul_ne_zero (by linarith) (boundaryRestriction_ne_zero hf)

/-- For an outward vector `u`, the interior product with `u` and the interior product with `-e₁`,
both restricted to the hyperplane, lie on the same ray. -/
theorem sameRay_hyperplaneRestriction {u : EuclideanSpace ℝ (Fin (m + 1))} (hu : u 0 < 0)
    (f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) :
    SameRay ℝ (hyperplaneRestriction u f) (boundaryRestriction m f) := by
  rw [hyperplaneRestriction_eq_smul]
  exact SameRay.sameRay_pos_smul_left _ (by linarith)

/-- For an outward vector `u` and a non-zero top form `f`, the interior product with `u`,
restricted to the hyperplane, gives the orientation `FormOrientation.boundary` reads off `f`. -/
theorem rayOfNeZero_hyperplaneRestriction {u : EuclideanSpace ℝ (Fin (m + 1))} (hu : u 0 < 0)
    {f : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    rayOfNeZero ℝ (hyperplaneRestriction u f) (hyperplaneRestriction_ne_zero hu hf) =
      rayOfNeZero ℝ (boundaryRestriction m f) (boundaryRestriction_ne_zero hf) :=
  (ray_eq_iff _ _).2 (sameRay_hyperplaneRestriction hu f)

/-- Two forms on the same ray have positive values at the same arguments. -/
theorem pos_iff_of_sameRay {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    {β γ : V [⋀^ι]→ₗ[ℝ] ℝ} (h : SameRay ℝ β γ) (hβ : β ≠ 0) (hγ : γ ≠ 0) (w : ι → V) :
    0 < β w ↔ 0 < γ w := by
  obtain ⟨r₁, r₂, h₁, h₂, hr⟩ := h.exists_pos hβ hγ
  have hw := DFunLike.congr_fun hr w
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at hw
  constructor
  · intro hb
    have : 0 < r₂ * γ w := hw ▸ mul_pos h₁ hb
    exact pos_of_mul_pos_right this h₂.le
  · intro hg
    have : 0 < r₁ * β w := hw.symm ▸ mul_pos h₂ hg
    exact pos_of_mul_pos_right this h₁.le

end Manifold.BoundaryForm

namespace Manifold.BoundaryForm

open scoped Manifold ContDiff

open Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- At `n = m + 1`, the induced orientation of the class of `α` at a boundary point `y` is the
ray of `boundaryRestriction m (α y)`: the cast along `m + 1 = m + 1 - 1 + 1` is the
identity. -/
theorem boundary_mk (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1)) (y : (𝓡∂ (m + 1)).boundary M) :
    FormOrientation.boundary (Quotient.mk _ α) y =
      rayOfNeZero ℝ (boundaryRestriction m (α.toFun y))
        (boundaryRestriction_ne_zero (α.ne_zero y)) :=
  rfl

/-- For a vector `u` with negative first coordinate, the induced orientation of the class of `α`
at `y` is the ray of `w ↦ α_y(u, w)` on the hyperplane. -/
theorem boundary_mk_eq_hyperplaneRestriction (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1))
    (y : (𝓡∂ (m + 1)).boundary M) {u : EuclideanSpace ℝ (Fin (m + 1))} (hu : u 0 < 0) :
    FormOrientation.boundary (Quotient.mk _ α) y =
      rayOfNeZero ℝ (hyperplaneRestriction u (α.toFun y))
        (hyperplaneRestriction_ne_zero hu (α.ne_zero y)) :=
  (boundary_mk α y).trans (rayOfNeZero_hyperplaneRestriction hu (α.ne_zero y)).symm

/-- The pointwise form of `InducedBy`: if `β` gives the induced orientation of `⟦α⟧` at `y`, and
`u` points out, then `α_y(u, w)` and `β w` have the same sign on hyperplane vectors `w`. -/
theorem pos_iff_of_boundary_mk (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1))
    (y : (𝓡∂ (m + 1)).boundary M) {u : EuclideanSpace ℝ (Fin (m + 1))} (hu : u 0 < 0)
    (β : boundaryHyperplane m [⋀^Fin m]→ₗ[ℝ] ℝ) (hβ : β ≠ 0)
    (hβo : rayOfNeZero ℝ β hβ = FormOrientation.boundary (Quotient.mk _ α) y)
    (w : Fin m → boundaryHyperplane m) :
    0 < hyperplaneRestriction u (α.toFun y) w ↔ 0 < β w := by
  rw [boundary_mk_eq_hyperplaneRestriction α y hu, ray_eq_iff] at hβo
  exact pos_iff_of_sameRay hβo.symm (hyperplaneRestriction_ne_zero hu (α.ne_zero y)) hβ w

/-- The same, for an orientation `o` given by any of its volume forms `α`. -/
theorem pos_iff_of_boundary (o : FormOrientation (𝓡∂ (m + 1)) M (m + 1))
    (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1)) (hα : Quotient.mk _ α = o)
    (y : (𝓡∂ (m + 1)).boundary M) {u : EuclideanSpace ℝ (Fin (m + 1))} (hu : u 0 < 0)
    (β : boundaryHyperplane m [⋀^Fin m]→ₗ[ℝ] ℝ) (hβ : β ≠ 0)
    (hβo : rayOfNeZero ℝ β hβ = o.boundary y) (w : Fin m → boundaryHyperplane m) :
    0 < hyperplaneRestriction u (α.toFun y) w ↔ 0 < β w := by
  subst hα
  exact pos_iff_of_boundary_mk α y hu β hβ hβo w

end Manifold.BoundaryForm

namespace Manifold.BoundaryForm

open scoped Manifold ContDiff Topology

open Manifold Set Manifold.BoundaryStatement Manifold.BoundaryChartChange

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M)]

omit [IsManifold (𝓡∂ (m + 1)) ∞ M] in
/-- For restricted charts, a point of `∂M` lies in the source of the chart of `∂M` at `y` exactly
when it lies in the source of the chart of `M` at `y`. -/
theorem mem_boundaryChart_source (hcs : ChartsRestrict (n := m + 1) cs)
    {y p : (𝓡∂ (m + 1)).boundary M} :
    p ∈ (chartAt (EuclideanSpace ℝ (Fin m)) y).source ↔
      p.1 ∈ (chartAt (EuclideanHalfSpace (m + 1)) y.1).source := by
  rw [(hcs.1 y).1]
  rfl

/-- For restricted charts, `z ↦ (0, z)` applied to the chart of `∂M` at `y` gives the extended
chart of `M` at `y`, on the chart's source. -/
theorem insertZero_boundaryChart (hcs : ChartsRestrict (n := m + 1) cs)
    {y p : (𝓡∂ (m + 1)).boundary M} (hp : p ∈ (chartAt (EuclideanSpace ℝ (Fin m)) y).source) :
    insertZero (m + 1) (chartAt (EuclideanSpace ℝ (Fin m)) y p) =
      extChartAt (𝓡∂ (m + 1)) y.1 p.1 := by
  have hp' := (mem_boundaryChart_source hcs).1 hp
  rw [(hcs.1 y).2 p hp]
  exact insertZero_dropZero_of_apply_zero (extChartAt_apply_zero_of_mem_boundary hp' p.2)

/-- For restricted charts, the chart change of `∂M` from `y₀` to `y` agrees with
`boundaryTransition y₀ y` near the image of `y` in the chart at `y₀`. -/
theorem boundaryChartChange_eventuallyEq (hcs : ChartsRestrict (n := m + 1) cs)
    {y₀ y : (𝓡∂ (m + 1)).boundary M} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin m)) y₀).source) :
    (chartAt (EuclideanSpace ℝ (Fin m)) y ∘ (chartAt (EuclideanSpace ℝ (Fin m)) y₀).symm)
      =ᶠ[𝓝 (chartAt (EuclideanSpace ℝ (Fin m)) y₀ y)]
        boundaryTransition (n := m + 1) y₀.1 y.1 := by
  set e₀ := chartAt (EuclideanSpace ℝ (Fin m)) y₀ with he₀
  set e := chartAt (EuclideanSpace ℝ (Fin m)) y with he
  have ht : e₀ y ∈ e₀.target := e₀.map_source hy
  have h1 : e₀.target ∈ 𝓝 (e₀ y) := e₀.open_target.mem_nhds ht
  have h2 : e₀.symm ⁻¹' e.source ∈ 𝓝 (e₀ y) := by
    refine (e₀.continuousAt_symm ht).preimage_mem_nhds (e.open_source.mem_nhds ?_)
    rw [e₀.left_inv hy]; exact mem_chart_source _ y
  filter_upwards [h1, h2] with w hw hw'
  set p := e₀.symm w with hp
  have hps : p ∈ e₀.source := e₀.map_target hw
  have hpw : e₀ p = w := e₀.right_inv hw
  have hpz : extChartAt (𝓡∂ (m + 1)) y₀.1 p.1 = insertZero (m + 1) w := by
    rw [← insertZero_boundaryChart hcs hps, hpw]
  have hps' : p.1 ∈ (extChartAt (𝓡∂ (m + 1)) y₀.1).source := by
    rw [extChartAt_source]; exact (mem_boundaryChart_source hcs).1 hps
  have hsymm : (extChartAt (𝓡∂ (m + 1)) y₀.1).symm (insertZero (m + 1) w) = p.1 := by
    rw [← hpz, (extChartAt (𝓡∂ (m + 1)) y₀.1).left_inv hps']
  change e p = dropZero (m + 1) (extChartAt (𝓡∂ (m + 1)) y.1
    ((extChartAt (𝓡∂ (m + 1)) y₀.1).symm (insertZero (m + 1) w)))
  rw [hsymm, (hcs.1 y).2 p hw']
  rfl

variable [IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M)]

/-- For restricted charts, the coordinate change of `∂M`'s tangent spaces is the restriction of
`M`'s: followed by `z ↦ (0, z)`, it is `M`'s `tangentCoordChange` on the hyperplane. -/
theorem insertZero_tangentCoordChange_boundary (hcs : ChartsRestrict (n := m + 1) cs)
    {y₀ y : (𝓡∂ (m + 1)).boundary M} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin m)) y₀).source)
    (v : EuclideanSpace ℝ (Fin m)) :
    insertZero (m + 1) (tangentCoordChange (𝓡 m) y₀ y y v) =
      tangentCoordChange (𝓡∂ (m + 1)) y₀.1 y.1 y.1 (insertZero (m + 1) v) := by
  have hd : tangentCoordChange (𝓡 m) y₀ y y =
      fderiv ℝ (boundaryTransition (n := m + 1) y₀.1 y.1)
        (chartAt (EuclideanSpace ℝ (Fin m)) y₀ y) := by
    rw [tangentCoordChange_def]
    change fderivWithin ℝ (chartAt (EuclideanSpace ℝ (Fin m)) y ∘
      (chartAt (EuclideanSpace ℝ (Fin m)) y₀).symm) (range (𝓡 m))
        (chartAt (EuclideanSpace ℝ (Fin m)) y₀ y) = _
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    exact (boundaryChartChange_eventuallyEq hcs hy).fderiv_eq
  rw [hd]
  exact fderiv_boundaryTransition_succ ((mem_boundaryChart_source hcs).1 hy)
    (mem_chart_source _ y.1) y.2 (insertZero_boundaryChart hcs hy) v

end Manifold.BoundaryForm

namespace Manifold.BoundaryForm

open scoped Manifold ContDiff Topology Bundle

open Manifold Set Manifold.BoundaryStatement Manifold.BoundaryChartChange

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

variable (m) in
/-- The map `z ↦ (0, z)`, as a linear map from `ℝ^m` onto the hyperplane `{v₁ = 0}`. -/
noncomputable def insertZeroHyp : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] boundaryHyperplane m :=
  LinearMap.codRestrict (boundaryHyperplane m) (insertZeroL (m + 1)).toLinearMap
    fun z => LinearMap.mem_ker.2 (insertZero_apply_zero (n := m + 1) z)

/-- The map `z ↦ (0, z)` onto the hyperplane is onto. -/
theorem insertZeroHyp_surjective : Function.Surjective (insertZeroHyp m) :=
  fun h => ⟨dropZero (m + 1) h, Subtype.ext (insertZero_dropZero_of_apply_zero
    (LinearMap.mem_ker.1 h.2))⟩

/-- The form of `∂M` at a point `y` of `M`: `w ↦ α_y(N y, (0, w₁), …, (0, w_m))`. -/
noncomputable def boundaryFormAt (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1))
    (N : (y : M) → TangentSpace (𝓡∂ (m + 1)) y) (y : M) :
    EuclideanSpace ℝ (Fin m) [⋀^Fin m]→ₗ[ℝ] ℝ :=
  (hyperplaneRestriction (N y) (α.toFun y)).compLinearMap (insertZeroHyp m)

/-- The value of the form of `∂M`: `α_y(N y, (0, w₁), …, (0, w_m))`. -/
theorem boundaryFormAt_apply (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1))
    (N : (y : M) → TangentSpace (𝓡∂ (m + 1)) y) (y : M) (w : Fin m → EuclideanSpace ℝ (Fin m)) :
    boundaryFormAt α N y w = α.toFun y (Fin.cons (N y) fun i => insertZero (m + 1) (w i)) :=
  rfl

/-- Where `N` points out, the form of `∂M` is not zero. -/
theorem boundaryFormAt_ne_zero (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1))
    (N : (y : M) → TangentSpace (𝓡∂ (m + 1)) y) {y : M}
    (hN : (show EuclideanSpace ℝ (Fin (m + 1)) from N y) 0 < 0) :
    boundaryFormAt α N y ≠ 0 := by
  intro h
  apply hyperplaneRestriction_ne_zero hN (α.ne_zero y)
  exact AlternatingMap.compLinearMap_injective _ insertZeroHyp_surjective
    (h.trans (AlternatingMap.zero_compLinearMap _).symm)

variable [cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M)]
  [hM : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M)]

/-- The volume form of `∂M` for restricted charts, built from a volume form `α` of `M` and a
smooth vector field `N` that points out of `M` at every boundary point. -/
noncomputable def boundaryForm (hcs : ChartsRestrict (n := m + 1) cs)
    (α : VolumeForm (𝓡∂ (m + 1)) M (m + 1))
    (N : ContMDiffSection (𝓡∂ (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) (⊤ : ℕ∞)
      (TangentSpace (𝓡∂ (m + 1)) : M → Type))
    (hN : ∀ y ∈ (𝓡∂ (m + 1)).boundary M,
      (show EuclideanSpace ℝ (Fin (m + 1)) from N y) 0 < 0) :
    VolumeForm (𝓡 m) ((𝓡∂ (m + 1)).boundary M) m where
  toFun y := boundaryFormAt α N y.1
  finrank_eq := finrank_euclideanSpace_fin
  ne_zero y := boundaryFormAt_ne_zero α N (hN y.1 y.2)
  contMDiffOn_coord x₀ v := by
    have hg := contMDiffOn_form_cons α N.contMDiff_toFun x₀.1 fun i => insertZero (m + 1) (v i)
    have hi : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ (Subtype.val : (𝓡∂ (m + 1)).boundary M → M) :=
      Manifold.BoundaryChart.contMDiff_subtypeVal (n := m + 1) cs hcs
    refine (hg.comp hi.contMDiffOn
      fun y hy => (mem_boundaryChart_source hcs).1 hy).congr fun y hy => ?_
    change α.toFun y.1 (Fin.cons (N y.1) fun i =>
        insertZero (m + 1) (tangentCoordChange (𝓡 m) x₀ y y (v i))) =
      α.toFun y.1 (Fin.cons (N y.1) fun i =>
        tangentCoordChange (𝓡∂ (m + 1)) x₀.1 y.1 y.1 (insertZero (m + 1) (v i)))
    simp_rw [insertZero_tangentCoordChange_boundary hcs hy]

end Manifold.BoundaryForm
