/-
Piecewise-linear charts onto the open cube.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.InteriorChart
import Canon.Lemmas.StatementNotions.PLTopology.Embeddings

/-!
# Charts onto the open cube

A compact subset of a manifold is engulfed by an open set if a piecewise-linear homeomorphism that
is the identity near the boundary stretches the open set over it.  The homeomorphisms are built in
charts.

## Main definitions

* `KirbySiebenmann.PLCube W O`: an open subset of `O` that is piecewise linearly homeomorphic to
  the open cube.
* `KirbySiebenmann.PLCube.toChart`: the chart as an open partial homeomorphism.
* `KirbySiebenmann.IsEngulfed O U R`: the open set `U` can be stretched over `R` inside `O`.
* `KirbySiebenmann.plEmbeddings W P A`: the piecewise-linear embeddings of `P` that fix `A`.

## Main results

* `KirbySiebenmann.exists_plCube`: every interior point has one.
* `KirbySiebenmann.PLCube.isPLOn_symm`, `KirbySiebenmann.PLCube.exists_isPLOn`: a chart and
  its inverse are piecewise linear on compact sets.
* `KirbySiebenmann.PLCube.exists_homeo`: homeomorphisms with support in a chart.
-/

open Set Metric Topology PLBlob PLTopology

noncomputable section

namespace KirbySiebenmann

variable {n : ℕ} {W : Manifold n} {O : Set W}

/-- An open subset of the part `O` of a manifold that is piecewise linearly homeomorphic to the open
cube. -/
structure PLCube (W : Manifold n) (O : Set W) where
  /-- The subset. -/
  domain : Set (Fin W.ambientDim → ℝ)
  domain_subset : domain ⊆ Subtype.val '' O
  mem_nhdsWithin : ∀ x ∈ domain, domain ∈ 𝓝[W.carrier] x
  /-- The homeomorphism. -/
  homeo : PLHomeo domain (ball (0 : Fin n → ℝ) 1)

namespace PLCube

variable (c : PLCube W O)

theorem domain_subset_carrier : c.domain ⊆ W.carrier :=
  c.domain_subset.trans (Subtype.coe_image_subset _ _)

open Classical in
/-- The chart as an open partial homeomorphism. -/
def toChart : OpenPartialHomeomorph W (Fin n → ℝ) where
  toFun x := if h : x.1 ∈ c.domain then c.homeo ⟨x, h⟩ else 0
  invFun z := inclusion c.domain_subset_carrier
    (c.homeo.symm (if h : z ∈ ball 0 1 then ⟨z, h⟩ else ⟨0, mem_ball_self one_pos⟩))
  source := {x | x.1 ∈ c.domain}
  target := ball 0 1
  map_source' x (hx : x.1 ∈ c.domain) := by
    rw [dif_pos hx]
    exact (c.homeo ⟨x, hx⟩).2
  map_target' z hz := (c.homeo.symm _).2
  left_inv' x (hx : x.1 ∈ c.domain) := by
    have h : (if h : x.1 ∈ c.domain then (c.homeo ⟨x, h⟩ : Fin n → ℝ) else 0) = c.homeo ⟨x, hx⟩ :=
      dif_pos hx
    rw [h, dif_pos (c.homeo ⟨x, hx⟩).2, Subtype.coe_eta, PLHomeo.symm_apply_apply]
  right_inv' z hz := by
    rw [dif_pos hz, dif_pos (show _ ∈ c.domain from (c.homeo.symm ⟨z, hz⟩).2)]
    exact congrArg Subtype.val (c.homeo.apply_symm_apply ⟨z, hz⟩)
  open_source := isOpen_iff_mem_nhds.2 fun x hx =>
    preimage_coe_mem_nhds_subtype.2 (c.mem_nhdsWithin x hx)
  open_target := isOpen_ball
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_subtype_val.comp (map_continuous c.homeo)).comp
      (f := fun x : {x : W | x.1 ∈ c.domain} => (⟨x.1, x.2⟩ : c.domain)) (by fun_prop)).congr
        fun x => ?_
    rw [domRestrict_apply, dif_pos (show x.1.1 ∈ c.domain from x.2)]
    rfl
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_inclusion c.domain_subset_carrier).comp (map_continuous c.homeo.symm)).congr
      fun z => ?_
    rw [domRestrict_apply, dif_pos z.2]
    rfl

theorem mem_source {x : W} : x ∈ c.toChart.source ↔ x.1 ∈ c.domain := Iff.rfl

theorem source_subset : c.toChart.source ⊆ O := fun x hx => by
  obtain ⟨y, hy, h⟩ := c.domain_subset hx
  exact Subtype.ext h ▸ hy

@[simp] theorem target_eq : c.toChart.target = ball 0 1 := rfl

theorem toChart_apply {x : W} (hx : x.1 ∈ c.domain) : c.toChart x = c.homeo ⟨x, hx⟩ := dif_pos hx

theorem toChart_symm_apply {z : Fin n → ℝ} (hz : z ∈ ball 0 1) :
    (c.toChart.symm z).1 = c.homeo.symm ⟨z, hz⟩ :=
  congrArg (fun z => (c.homeo.symm z).1) (dif_pos hz)

/-- The inverse of a chart is piecewise linear on compact sets. -/
theorem isPLOn_symm {L : Set (Fin n → ℝ)} (hL : IsCompact L) (h : L ⊆ ball 0 1) :
    IsPLOn (fun z => (c.toChart.symm z).1) L :=
  isPLOn_of_isCompact hL fun z hz =>
    have ⟨U, hU, hU'⟩ := (isPL_iff_isPLOn (f' := fun z => (c.toChart.symm z).1)
      fun z => c.toChart_symm_apply z.2).1 c.homeo.symm.isPL z (h hz)
    ⟨U, nhdsWithin_mono z h hU, hU'⟩

/-- A chart is piecewise linear on compact sets. -/
theorem exists_isPLOn : ∃ κ : (Fin W.ambientDim → ℝ) → Fin n → ℝ,
    (∀ x ∈ c.toChart.source, κ x.1 = c.toChart x) ∧
      ∀ K ⊆ c.domain, IsCompact K → IsPLOn κ K := by
  obtain ⟨κ, hκ⟩ := exists_extension c.homeo
  refine ⟨κ, fun x hx => (hκ ⟨x, hx⟩).trans (c.toChart_apply hx).symm, fun K hK hKc =>
    isPLOn_of_isCompact hKc fun x hx => ?_⟩
  obtain ⟨U, hU, hU'⟩ := (isPL_iff_isPLOn hκ).1 c.homeo.isPL x (hK hx)
  exact ⟨U, nhdsWithin_mono x hK hU, hU'⟩

/-- A bijective piecewise affine map that is the identity off a compact part of the open cube gives
a homeomorphism of the manifold. -/
theorem exists_homeo {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hK1 : K ⊆ ball 0 1)
    {H : (Fin n → ℝ) → Fin n → ℝ} (hH : DefectTQFT.IsPiecewiseAffine H) (hb : Function.Bijective H)
    (hHK : ∀ z ∉ K, H z = z) :
    ∃ h : W.Homeo W, (∀ z ∈ ball 0 1, h (c.toChart.symm z) = c.toChart.symm (H z)) ∧
      ∀ x ∉ c.toChart.symm '' K, h x = x := by
  obtain ⟨h, h1, h2⟩ := exists_homeo_of_chart c.domain_subset_carrier c.mem_nhdsWithin c.homeo
    (convex_ball 0 1) hK hK1 hH hb hHK
  refine ⟨h, fun z hz => ?_, fun x hx => h2 x fun hxc hxK => hx ⟨_, hxK, Subtype.ext ?_⟩⟩
  · obtain ⟨y, hy, hy'⟩ := h1 (c.homeo.symm ⟨z, hz⟩)
    rw [PLHomeo.apply_symm_apply] at hy'
    have h3 : c.toChart.symm z = inclusion c.domain_subset_carrier (c.homeo.symm ⟨z, hz⟩) :=
      Subtype.ext (c.toChart_symm_apply hz)
    have h4 : H z ∈ ball 0 1 := hy' ▸ (c.homeo y).2
    refine Subtype.ext ((congrArg (fun x => (h x : Fin W.ambientDim → ℝ)) h3).trans (hy.trans ?_))
    rw [c.toChart_symm_apply h4, ← c.homeo.symm_apply_apply y]
    exact congrArg (fun y => (c.homeo.symm y : Fin W.ambientDim → ℝ)) (Subtype.ext hy')
  · rw [c.toChart_symm_apply (c.homeo ⟨x, hxc⟩).2, Subtype.coe_eta, PLHomeo.symm_apply_apply]

end PLCube

/-- Every point of an open part of the interior has a chart onto the open cube. -/
theorem exists_plCube {k : ℕ} {W : Manifold (k + 1)} {O : Set W} (hO : IsOpen O)
    (hrim : Disjoint O W.rim) {x : W} (hx : x ∈ O) : ∃ c : PLCube W O, x ∈ c.toChart.source :=
  have ⟨S, e, hxS, _, hSO, hS⟩ := exists_ball_chart (disjoint_left.1 hrim hx) (hO.mem_nhds hx)
  ⟨⟨S, hSO, hS, e⟩, hxS⟩

/-- The set `R` is **engulfed** by `U` inside `O`: it lies in the image of `U` under a
piecewise-linear homeomorphism that is the identity off a compact part of `O`. -/
def IsEngulfed (O U R : Set W) : Prop :=
  ∃ h : W.Homeo W, R ⊆ h '' U ∧ ∃ C ⊆ O, IsCompact C ∧ ∀ x ∉ C, h x = x

/-- The **piecewise-linear embeddings** of `P` in the manifold `W` that fix the points of `A`. -/
def plEmbeddings (W : Manifold n) (P : Set (Fin W.ambientDim → ℝ)) (A : Set P) : Set C(P, W) :=
  {f | IsPL f ∧ Function.Injective f ∧ ∀ x ∈ A, (f x : Fin W.ambientDim → ℝ) = x}

end KirbySiebenmann

end
