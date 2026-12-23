/-
Seifert surfaces of links and the Seifert genus of knots of space in the two parts of the library.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Knot.SpanType
import Canon.Lemmas.Surface.FirstHomology
import Canon.Other.Proofs.Knot.Genus
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceManifold

/-!
# Seifert surfaces in the two parts of the library

A `Canon.SeifertSurface` of the period-one form of a link of `ℝ³` is a two-sided spanning surface
of the link.  For a knot it is hence a Seifert surface, and its genus, read there in the first
homology, is the genus of its topological type.

## Main results

* `Knot.isOrientedSpan_seifertSurface`
* `Knot.isOfType_of_hasGenus`
* `Knot.genus_le_of_hasGenus`
-/

noncomputable section

open scoped Manifold ContDiff RealInnerProductSpace
open Set Topology Filter

namespace Knot

/-- The cyclic change of coordinates `(y₀, y₁, y₂) ↦ (y₂, y₀, y₁)`. -/
def sliceTurn : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)).toContinuousLinearEquiv

theorem sliceTurn_apply (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : sliceTurn y i = y (i - 1) := by
  simp only [sliceTurn, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  fin_cases i <;> rfl

variable {n : ℕ} {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A slice chart of a Seifert surface, restricted to an open set and turned, is a chart of the
smooth structure of space. -/
theorem sliceChart_mem_maximalAtlas {L : Canon.Link} {F : Canon.SeifertSurface L}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (he : F.IsSliceChart e) {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) :
    (e.restrOpen V hV).trans sliceTurn.toHomeomorph.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) := by
  refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
  refine mem_groupoid_of_pregroupoid.2 ⟨?_, ?_⟩
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.range_id, inter_univ, preimage_id, Function.comp_def, id]
    exact sliceTurn.contDiff.comp_contDiffOn (he.smooth.mono fun x hx => hx.1.1)
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.range_id, inter_univ, preimage_id, Function.comp_def, id]
    exact he.smooth_symm.comp sliceTurn.symm.contDiff.contDiffOn fun x hx => hx.2.1

/-- A Seifert surface of the other part of the library is, off its knot, a smooth surface without boundary. -/
theorem isSurfaceAt_seifertSurface (F : Canon.SeifertSurface k.toPeriodOne)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ F.carrier \ k.carrier) : IsSurfaceAt F.carrier p := by
  have hp' : p ∉ k.toPeriodOne.image := by rw [Link.image_toPeriodOne]; exact hp.2
  obtain ⟨e, he, hpe, -, hpos⟩ := F.exists_sliceChart hp.1
  have hV : IsOpen (e.source ∩ e ⁻¹' {y | 0 < y 0}) :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      (isOpen_lt continuous_const (by fun_prop))
  refine ⟨_, sliceChart_mem_maximalAtlas he hV, ⟨⟨hpe, hpe, hpos hp'⟩, trivial⟩, ?_⟩
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hxF⟩, rfl⟩
    refine ⟨OpenPartialHomeomorph.map_source _ hx, ?_⟩
    change sliceTurn (e x) 0 = 0
    rw [sliceTurn_apply]
    exact ((he.mem_iff x hx.1.1).1 hxF).1
  · rintro ⟨hz, hz0⟩
    have hx := OpenPartialHomeomorph.map_target _ hz
    refine ⟨_, ⟨hx, ?_⟩, OpenPartialHomeomorph.right_inv _ hz⟩
    refine (he.mem_iff _ hx.1.1).2 ⟨?_, hx.1.2.2.le⟩
    have h := OpenPartialHomeomorph.right_inv _ hz
    rw [mem_ofPred_eq, ← h] at hz0
    exact (sliceTurn_apply _ 0).symm.trans hz0

/-- A Seifert surface of the other part of the library is, along its knot, a smooth surface whose boundary
curve is the knot. -/
theorem isSurfaceWithEdgeAt_seifertSurface (F : Canon.SeifertSurface k.toPeriodOne)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ k.carrier) : IsSurfaceWithEdgeAt F.carrier k.carrier p := by
  rw [← Link.image_toPeriodOne] at hp ⊢
  obtain ⟨e, he, hpe, -, -⟩ := F.exists_sliceChart (F.image_subset hp)
  refine ⟨_, sliceChart_mem_maximalAtlas he e.open_source, ⟨⟨hpe, hpe⟩, trivial⟩, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, ⟨hx, hxF⟩, rfl⟩
      refine ⟨OpenPartialHomeomorph.map_source _ hx, ?_⟩
      change sliceTurn (e x) 0 = 0 ∧ 0 ≤ sliceTurn (e x) 1
      rw [sliceTurn_apply, sliceTurn_apply]
      exact (he.mem_iff x hx.1.1).1 hxF
    · rintro ⟨hz, hz0⟩
      have hx := OpenPartialHomeomorph.map_target _ hz
      refine ⟨_, ⟨hx, ?_⟩, OpenPartialHomeomorph.right_inv _ hz⟩
      have h := OpenPartialHomeomorph.right_inv _ hz
      rw [mem_ofPred_eq, ← h] at hz0
      exact (he.mem_iff _ hx.1.1).2
        ⟨(sliceTurn_apply _ 0).symm.trans hz0.1, hz0.2.trans_eq (sliceTurn_apply _ 1)⟩
  · ext z
    constructor
    · rintro ⟨x, ⟨hx, hxC⟩, rfl⟩
      refine ⟨OpenPartialHomeomorph.map_source _ hx, ?_⟩
      change sliceTurn (e x) 0 = 0 ∧ sliceTurn (e x) 1 = 0
      rw [sliceTurn_apply, sliceTurn_apply]
      have hxF := F.image_subset hxC
      exact ⟨((he.mem_iff x hx.1.1).1 hxF).1, (he.mem_image_iff hx.1.1 hxF).1 hxC⟩
    · rintro ⟨hz, hz0⟩
      have hx := OpenPartialHomeomorph.map_target _ hz
      refine ⟨_, ⟨hx, ?_⟩, OpenPartialHomeomorph.right_inv _ hz⟩
      have h := OpenPartialHomeomorph.right_inv _ hz
      rw [mem_ofPred_eq, ← h] at hz0
      have h1 := (sliceTurn_apply _ 1).symm.trans hz0.2
      have hF := (he.mem_iff _ hx.1.1).2 ⟨(sliceTurn_apply _ 0).symm.trans hz0.1, h1.ge⟩
      exact (he.mem_image_iff hx.1.1 hF).2 h1

/-- The linear form of a function cutting out a surface with unit normal `n` at a point is a
multiple of the product with `n`. -/
theorem apply_eq_inner_mul_of_ker {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (hker : ∀ v, ⟪n, v⟫ = 0 → ℓ v = 0) (v : EuclideanSpace ℝ (Fin 3)) : ℓ v = ⟪n, v⟫ * ℓ n := by
  have h := hker (v - ⟪n, v⟫ • n) (by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring)
  rwa [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h

/-- The unit normal of a Seifert surface of the other part of the library is orthogonal to the velocities of
the curves in the surface. -/
theorem inner_normal_eq_zero (F : Canon.SeifertSurface k.toPeriodOne)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3))
    (hγ : ∀ s, 0 ≤ s → γ s ∈ F.carrier) (hw : HasDerivWithinAt γ w (Ici 0) 0) :
    ⟪F.normal (γ 0), w⟫ = 0 := by
  have hp := hγ 0 le_rfl
  obtain ⟨U, hU, hpU, f, hf, hzero, hpos, hker⟩ : ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧
      γ 0 ∈ U ∧
      ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f U ∧ (∀ y ∈ F.carrier ∩ U, f y = 0) ∧
        0 < fderiv ℝ f (γ 0) (F.normal (γ 0)) ∧
        ∀ v, ⟪F.normal (γ 0), v⟫ = 0 → fderiv ℝ f (γ 0) v = 0 := by
    by_cases h : γ 0 ∈ k.toPeriodOne.image
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
      obtain ⟨U, hU, hpU, f, g, hf, -, he, -, hpos, hker, -⟩ := F.exists_boundary_chart i t
      rw [ht] at hpU hpos hker
      exact ⟨U, hU, hpU, f, hf, fun y hy => (he.subset hy).2.1, hpos, hker⟩
    · obtain ⟨U, hU, hpU, f, hf, he, hpos, hker⟩ := F.exists_chart _ hp h
      exact ⟨U, hU, hpU, f, hf, fun y hy => (he.subset hy).2, hpos, hker⟩
  have hd : HasDerivWithinAt (fun s => f (γ s)) (fderiv ℝ f (γ 0) w) (Ici 0) 0 :=
    ((hf.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivWithinAt 0 hw
  have hnear : (fun s => f (γ s)) =ᶠ[𝓝[Ici 0] 0] fun _ => (0 : ℝ) := by
    filter_upwards [hw.continuousWithinAt.preimage_mem_nhdsWithin (hU.mem_nhds hpU),
      self_mem_nhdsWithin] with s hs hs'
    exact hzero _ ⟨hγ s hs', hs⟩
  have h0 : fderiv ℝ f (γ 0) w = 0 :=
    (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ hd
      ((hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).congr_of_eventuallyEq hnear
        (hzero _ ⟨hp, hpU⟩))
  rw [apply_eq_inner_mul_of_ker (F.norm_normal _ hp) hker, mul_eq_zero] at h0
  exact h0.resolve_right hpos.ne'

/-- A Seifert surface of the other part of the library is a two-sided spanning surface with the same
normal. -/
theorem isOrientedSpan_seifertSurface (F : Canon.SeifertSurface k.toPeriodOne) :
    IsOrientedSpan k F.carrier F.normal where
  isCompact := F.isCompact
  isConnected := F.isConnected
  isSurfaceAt := fun _ => isSurfaceAt_seifertSurface F
  isSurfaceWithEdgeAt := fun _ => isSurfaceWithEdgeAt_seifertSurface F
  continuousOn := F.continuousOn_normal
  norm_eq_one := F.norm_normal
  inner_eq_zero := inner_normal_eq_zero F

section Knot

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A surface of type `(g, 1)` has genus `g` as read in the first homology by the other part of the library,
and no other. -/
theorem hasGenus_iff_of_isOfType (F : Canon.SeifertSurface k.toPeriodOne) {g h : ℕ}
    (hF : Surface.IsOfType F.carrier g 1 0) : F.HasGenus h ↔ h = g := by
  constructor
  · intro hh
    obtain ⟨x⟩ : Nonempty F.carrier := F.isConnected.nonempty.to_subtype
    obtain ⟨e⟩ := hh x
    obtain ⟨e'⟩ := hF.nonempty_addEquiv_abelianization (m := 0) x
    have := (e.symm.trans e').toIntLinearEquiv.finrank_eq
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin,
      Link.toPeriodOne_numComponents] at this
    omega
  · rintro rfl x
    obtain ⟨e⟩ := hF.nonempty_addEquiv_abelianization (m := 0) x
    exact ⟨e⟩

/-- A Seifert surface of the other part of the library of genus `g` is a surface of type `(g, 1)`. -/
theorem isOfType_of_hasGenus (F : Canon.SeifertSurface k.toPeriodOne) {g : ℕ}
    (hg : F.HasGenus g) : Surface.IsOfType F.carrier g 1 0 := by
  obtain ⟨g', hg', -⟩ := (isOrientedSpan_seifertSurface F).exists_isOfType
  rwa [(hasGenus_iff_of_isOfType F hg').1 hg]

/-- The genus of a knot of space is at most the genus of each Seifert surface of the other
part of the library. -/
theorem genus_le_of_hasGenus (F : Canon.SeifertSurface k.toPeriodOne) {g : ℕ}
    (hg : F.HasGenus g) : genus k ≤ g :=
  genus_le (isOrientedSpan_seifertSurface F).isSeifertSurface (isOfType_of_hasGenus F hg)

end Knot

end Knot
