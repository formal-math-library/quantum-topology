/-
The fibres of a holomorphic submersion with one-dimensional fibres are Riemann surfaces.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibredChart

/-!
# The fibres of a holomorphic submersion

Let `π : E → P` be a holomorphic map of complex manifolds with surjective derivatives whose source
has one dimension more than its target. A fibred chart of `π` has values in pairs whose second
entry is `π`; its first entry is a coordinate on every fibre. With these coordinates the fibres are
Riemann surfaces.

* `IsFibredChart`: fibred charts.
* `slice`: the coordinate that a fibred chart gives on a fibre.
* `chartedSpace`, `isManifold`: the fibre as a complex manifold of dimension one.
* `mdifferentiable_val`: the inclusion of the fibre is holomorphic.
* `mdifferentiable_of_val`: a map to the fibre is holomorphic if it is as a map to `E`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.SubmersionFibre

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup P]
  [NormedSpace ℂ P] {E : Type*} [TopologicalSpace E] [ChartedSpace V E]

/-- A fibred chart of a map: a holomorphic chart with values in pairs whose second entry is the
map. -/
structure IsFibredChart (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [ChartedSpace V E]
    (π : E → P) (Φ : OpenPartialHomeomorph E (ℂ × P)) : Prop where
  snd_eq : ∀ y ∈ Φ.source, (Φ y).2 = π y
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Φ Φ.source
  mdifferentiableOn_symm : MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Φ.symm Φ.target

variable {π : E → P} {b : P} {p : E → Prop} (hp : ∀ x, p x ↔ π x = b)

open Classical in
/-- The coordinate that a fibred chart gives on a fibre: its first entry. -/
def slice {Φ : OpenPartialHomeomorph E (ℂ × P)} (hΦ : IsFibredChart V π Φ) (x₀ : Subtype p) :
    OpenPartialHomeomorph (Subtype p) ℂ where
  toFun x := (Φ x).1
  invFun z := if h : p (Φ.symm (z, b)) then ⟨Φ.symm (z, b), h⟩ else x₀
  source := Subtype.val ⁻¹' Φ.source
  target := (fun z => (z, b)) ⁻¹' Φ.target
  map_source' x hx := by
    have h : ((Φ x).1, b) = Φ x := Prod.ext rfl (by rw [hΦ.snd_eq _ hx, (hp _).1 x.2])
    rw [mem_preimage, h]
    exact Φ.map_source hx
  map_target' z hz := by
    have h : p (Φ.symm (z, b)) := (hp _).2 (by
      rw [← hΦ.snd_eq _ (Φ.map_target hz), Φ.right_inv hz])
    rw [dif_pos h]
    exact Φ.map_target hz
  left_inv' x hx := by
    have h : ((Φ x).1, b) = Φ x := Prod.ext rfl (by rw [hΦ.snd_eq _ hx, (hp _).1 x.2])
    rw [h, dif_pos (by rw [Φ.left_inv hx]; exact x.2)]
    exact Subtype.ext (Φ.left_inv hx)
  right_inv' z hz := by
    have h : p (Φ.symm (z, b)) := (hp _).2 (by
      rw [← hΦ.snd_eq _ (Φ.map_target hz), Φ.right_inv hz])
    rw [dif_pos h]
    exact congrArg Prod.fst (Φ.right_inv hz)
  open_source := Φ.open_source.preimage continuous_subtype_val
  open_target := Φ.open_target.preimage (by fun_prop)
  continuousOn_toFun := continuous_fst.comp_continuousOn
    (Φ.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
  continuousOn_invFun := by
    refine IsEmbedding.subtypeVal.continuousOn_iff.2 ?_
    refine (Φ.continuousOn_symm.comp (f := fun z : ℂ => (z, b))
      (s := (fun z => (z, b)) ⁻¹' Φ.target) (by fun_prop) fun _ h => h).congr fun z hz => ?_
    have h : p (Φ.symm (z, b)) := (hp _).2 (by
      rw [← hΦ.snd_eq _ (Φ.map_target hz), Φ.right_inv hz])
    rw [Function.comp_apply, dif_pos h]
    rfl

/-- The value of the coordinate on a fibre. -/
theorem slice_apply {Φ : OpenPartialHomeomorph E (ℂ × P)} (hΦ : IsFibredChart V π Φ)
    (x₀ x : Subtype p) : slice hp hΦ x₀ x = (Φ x).1 :=
  rfl

/-- The inverse of the coordinate on a fibre is a slice of the inverse of the fibred chart. -/
theorem coe_slice_symm {Φ : OpenPartialHomeomorph E (ℂ × P)} (hΦ : IsFibredChart V π Φ)
    {x₀ : Subtype p} {z : ℂ} (hz : (z, b) ∈ Φ.target) :
    (((slice hp hΦ x₀).symm z : Subtype p) : E) = Φ.symm (z, b) := by
  have h : p (Φ.symm (z, b)) := (hp _).2 (by
    rw [← hΦ.snd_eq _ (Φ.map_target hz), Φ.right_inv hz])
  exact congrArg Subtype.val (dif_pos h)

/-- The fibres of a map with fibred charts round all points are charted spaces. -/
@[reducible] def chartedSpace (H : ∀ x : E, ∃ Φ, IsFibredChart V π Φ ∧ x ∈ Φ.source) :
    ChartedSpace ℂ (Subtype p) where
  atlas := {e | ∃ (Φ : OpenPartialHomeomorph E (ℂ × P)) (hΦ : IsFibredChart V π Φ) (x₀ : Subtype p),
    e = slice hp hΦ x₀}
  chartAt x := slice hp (H x).choose_spec.1 x
  mem_chart_source x := (H x).choose_spec.2
  chart_mem_atlas _ := ⟨_, _, _, rfl⟩

/-- The changes of coordinates on a fibre are holomorphic. -/
theorem differentiableOn_slice_symm_trans {Φ Φ' : OpenPartialHomeomorph E (ℂ × P)}
    (hΦ : IsFibredChart V π Φ) (hΦ' : IsFibredChart V π Φ') (x₀ x₁ : Subtype p) :
    DifferentiableOn ℂ ((slice hp hΦ x₀).symm.trans (slice hp hΦ' x₁))
      ((slice hp hΦ x₀).symm.trans (slice hp hΦ' x₁)).source := by
  have h1 : DifferentiableOn ℂ (Φ' ∘ Φ.symm) (Φ.target ∩ Φ.symm ⁻¹' Φ'.source) :=
    mdifferentiableOn_iff_differentiableOn.1 (hΦ'.mdifferentiableOn.comp
      (hΦ.mdifferentiableOn_symm.mono inter_subset_left) fun _ h => h.2)
  have h2 : ∀ z ∈ ((slice hp hΦ x₀).symm.trans (slice hp hΦ' x₁)).source,
      (z, b) ∈ Φ.target ∧ Φ.symm (z, b) ∈ Φ'.source := by
    intro z hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    have h3 : (z, b) ∈ Φ.target := hz.1
    refine ⟨h3, ?_⟩
    rw [← coe_slice_symm hp hΦ h3]
    exact hz.2
  refine (DifferentiableOn.fst (h1.comp (f := fun z : ℂ => (z, b))
    (differentiableOn_id.prodMk (differentiableOn_const _)) fun z hz => h2 z hz)).congr
      fun z hz => ?_
  change (Φ' ((slice hp hΦ x₀).symm z : Subtype p)).1 = _
  rw [coe_slice_symm hp hΦ (h2 z hz).1]
  rfl

/-- The fibres of a map with fibred charts round all points are complex manifolds. -/
theorem isManifold (H : ∀ x : E, ∃ Φ, IsFibredChart V π Φ ∧ x ∈ Φ.source) :
    letI := chartedSpace hp H
    IsManifold 𝓘(ℂ) ω (Subtype p) := by
  let _ := chartedSpace hp H
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨Φ, hΦ, x₀, rfl⟩ ⟨Φ', hΦ', x₁, rfl⟩
  have h := differentiableOn_slice_symm_trans hp hΦ hΦ' x₀ x₁
  have h2 := (h.analyticOn (OpenPartialHomeomorph.open_source _)).contDiffOn
    (n := ω) (OpenPartialHomeomorph.open_source _).uniqueDiffOn
  simpa using h2

/-- The inclusion of a fibre is holomorphic. -/
theorem mdifferentiable_val (H : ∀ x : E, ∃ Φ, IsFibredChart V π Φ ∧ x ∈ Φ.source) :
    letI := chartedSpace hp H
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) (Subtype.val : Subtype p → E) := by
  let _ := chartedSpace hp H
  have _ := isManifold hp H
  intro x
  obtain ⟨Φ, hΦ, hx⟩ := H x
  have hx' : x ∈ (slice hp hΦ x).source := hx
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (slice hp hΦ x) x :=
    mdifferentiableAt_atlas (⟨Φ, hΦ, x, rfl⟩ : slice hp hΦ x ∈ atlas ℂ (Subtype p)) hx'
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Φ.symm (slice hp hΦ x x, b) :=
    (hΦ.mdifferentiableOn_symm _ ((slice hp hΦ x).map_source hx')).mdifferentiableAt
      (Φ.open_target.mem_nhds ((slice hp hΦ x).map_source hx'))
  have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × P) (fun z : ℂ => (z, b)) (slice hp hΦ x x) :=
    mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.prodMk (differentiableAt_const b))
  refine ((h2.comp (slice hp hΦ x x) h3).comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [(slice hp hΦ x).open_source.mem_nhds hx'] with y hy
  rw [Function.comp_apply, Function.comp_apply, ← coe_slice_symm hp hΦ (x₀ := x)
    ((slice hp hΦ x).map_source hy), (slice hp hΦ x).left_inv hy]

/-- A map to a fibre is holomorphic if it is holomorphic as a map to the whole space. -/
theorem mdifferentiable_of_val (H : ∀ x : E, ∃ Φ, IsFibredChart V π Φ ∧ x ∈ Φ.source)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {M : Type*} [TopologicalSpace M]
    [ChartedSpace W M] {φ : M → Subtype p}
    (hφ : MDifferentiable 𝓘(ℂ, W) 𝓘(ℂ, V) fun x => (φ x : E)) :
    letI := chartedSpace hp H
    MDifferentiable 𝓘(ℂ, W) 𝓘(ℂ) φ := by
  let _ := chartedSpace hp H
  have _ := isManifold hp H
  intro x
  have hc : ContinuousAt φ x := IsEmbedding.subtypeVal.continuousAt_iff.2 (hφ x).continuousAt
  obtain ⟨Φ, hΦ, hx⟩ := H (φ x)
  have hx' : φ x ∈ (slice hp hΦ (φ x)).source := hx
  have h1 : MDifferentiableAt 𝓘(ℂ, W) 𝓘(ℂ) (fun y => (Φ (φ y)).1) x :=
    MDifferentiableAt.comp x (g := Prod.fst)
      (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst)
      (((hΦ.mdifferentiableOn _ hx).mdifferentiableAt (Φ.open_source.mem_nhds hx)).comp x (hφ x))
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (slice hp hΦ (φ x)).symm (slice hp hΦ (φ x) (φ x)) :=
    mdifferentiableAt_atlas_symm (⟨Φ, hΦ, φ x, rfl⟩ : slice hp hΦ (φ x) ∈ atlas ℂ (Subtype p))
      ((slice hp hΦ (φ x)).map_source hx')
  refine (h2.comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually ((slice hp hΦ (φ x)).open_source.mem_nhds hx')] with y hy
  exact ((slice hp hΦ (φ x)).left_inv hy).symm

end ComplementaryLemmas.SubmersionFibre
