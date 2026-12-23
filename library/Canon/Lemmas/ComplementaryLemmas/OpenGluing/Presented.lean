/-
The pieces of the surface that a gluing stage presents.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Assemble
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Composite
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Matching

/-!
# Pieces of presented surfaces

A stage in the gluing of two surfaces presents a surface that consists of the components that have
not been contracted.  Its pieces are those of the two surfaces, except for the discs with just the
two branches of one node, which have become annuli.

## Main results

* `image_ball_eq`: a hole is determined by its centre and its boundary circle.
* `image_piece_eq`: the pieces of the presented surface.
-/

open Function Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

open StableMappingClass.Moduli (image_connectedComponent_eq)

/-- Two connected open sets with a common point and boundary in a set off both are equal. -/
theorem eq_of_closure_subset {Y : Type*} [TopologicalSpace Y] {D D' C : Set Y} (hD : IsOpen D)
    (hD' : IsOpen D') (hc : IsPreconnected D) (hc' : IsPreconnected D') {p : Y} (hp : p ∈ D)
    (hp' : p ∈ D') (hf : closure D ⊆ D ∪ C) (hf' : closure D' ⊆ D' ∪ C) (hDC : Disjoint D C)
    (hDC' : Disjoint D' C) : D = D' := by
  have key : ∀ {D D' : Set Y}, IsOpen D → IsPreconnected D' → p ∈ D → p ∈ D' →
      closure D ⊆ D ∪ C → Disjoint D' C → D' ⊆ D := fun {D D'} hD hc' hp hp' hf hDC' => by
    refine hc'.subset_left_of_subset_union hD isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_) ⟨p, hp', hp⟩
    by_cases h : y ∈ closure D
    · exact .inl ((hf h).resolve_right (disjoint_left.1 hDC' hy))
    · exact .inr h
  exact (key hD' hc hp' hp hf' hDC).antisymm (key hD hc' hp hp' hf hDC')

/-- **A hole is determined by its centre and its boundary circle.** -/
theorem image_ball_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {χ : OpenPartialHomeomorph X ℂ} {χ' : OpenPartialHomeomorph Y ℂ}
    (h : Metric.closedBall 0 1 ⊆ χ.target) (h' : Metric.closedBall 0 1 ⊆ χ'.target) {e : X → Y}
    (he : IsOpenEmbedding e) (h0 : e (χ.symm 0) = χ'.symm 0)
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) 1, e (χ.symm z) = χ'.symm z) :
    e '' (χ.symm '' Metric.ball 0 1) = χ'.symm '' Metric.ball 0 1 := by
  have hb0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hclosure : ∀ {f : ℂ → Y}, ContinuousOn f (Metric.closedBall 0 1) →
      closure (f '' Metric.ball 0 1) ⊆ f '' Metric.ball 0 1 ∪ f '' Metric.sphere 0 1 :=
    fun {f} hf => by
      rw [← image_union, Metric.ball_union_sphere]
      exact closure_minimal (image_mono Metric.ball_subset_closedBall)
        ((isCompact_closedBall _ _).image_of_continuousOn hf).isClosed
  have hc : ContinuousOn (e ∘ χ.symm) (Metric.closedBall 0 1) :=
    he.continuous.comp_continuousOn (χ.continuousOn_symm.mono h)
  have hc' : ContinuousOn χ'.symm (Metric.closedBall 0 1) := χ'.continuousOn_symm.mono h'
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.sphere (0 : ℂ) 1, z ≠ w := by
    rintro z hz _ hw rfl
    exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
  rw [← image_comp]
  refine eq_of_closure_subset (C := χ'.symm '' Metric.sphere 0 1) ?_
    (χ'.symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans h'))
    ((convex_ball _ _).isPreconnected.image _ (hc.mono Metric.ball_subset_closedBall))
    ((convex_ball _ _).isPreconnected.image _ (hc'.mono Metric.ball_subset_closedBall))
    ⟨0, hb0, rfl⟩ ⟨0, hb0, h0.symm⟩ ((hclosure hc).trans_eq ?_) (hclosure hc') ?_ ?_
  · rw [image_comp]
    exact he.isOpenMap _ (χ.symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans h))
  · exact congrArg (_ ∪ ·) (image_congr hb)
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    refine hne z hz w hw (χ.symm.injOn (h (Metric.ball_subset_closedBall hz))
      (h (Metric.sphere_subset_closedBall hw)) (he.injective ?_))
    exact hzw.symm.trans (hb w hw).symm
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    exact hne z hz w hw (χ'.symm.injOn (h' (Metric.ball_subset_closedBall hz))
      (h' (Metric.sphere_subset_closedBall hw)) hzw.symm)

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ} {A : GluingStage S T} {U : BorderedNodalSurface α γ}
  {e : U.carrier → S.carrier ⊕ T.carrier} {σ : Fin S.holes ⊕ Fin T.holes → Fin U.holes}

/-- The embedding `e` and the map `σ` of the boundary circles present `U` as the surface of the
stage `A`. -/
structure Presentation (A : GluingStage S T) (U : BorderedNodalSurface α γ)
    (e : U.carrier → S.carrier ⊕ T.carrier) (σ : Fin S.holes ⊕ Fin T.holes → Fin U.holes) :
    Prop where
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e
  isOpenEmbedding : IsOpenEmbedding e
  range_eq : range e = {x | ∀ i ∈ A.contracted, x ∉ connectedComponent (centre S T i)}
  point_eq : ∀ i ∉ A.contracted, e (U.coords.point (σ i)) = centre S T i
  rim_eq : ∀ i ∉ A.contracted, ∀ ζ, e (U.coords.boundaryParam (σ i) ζ) = rim S T i ζ
  other : ∀ j ∉ σ '' A.contractedᶜ, ∃ i ∈ A.loops,
    e (U.coords.point j) ∈ connectedComponent (centre S T i)
  node_eq : range (fun k => s((U.node k).1, (U.node k).2)) =
    Sym2.map (fun p => (σ p.1, p.2)) '' {z ∈ A.node | ∀ p ∈ z, p.1 ∉ A.loops}
  openIn_eq : ∀ o, U.openIn o = (σ (A.openIn o).1, (A.openIn o).2)
  openOut_eq : ∀ o, U.openOut o = (σ (A.openOut o).1, (A.openOut o).2)
  closed : ∀ c, U.closedOut c = σ (.inr (T.closedOut c)) ∧ U.closedMark c = T.closedMark c
  label_eq : ∀ i ∉ A.contracted, i ∉ A.loops → ∀ ζ, (i, ζ) ∉ (nodal S T).special i →
    U.label (σ i, ζ) = circleLabel S T i ζ
  loop : ∀ i ∈ A.loops, U.IsExceptionalAnnulus (σ i) ∧ ∃ q r j, s(q, r) ∈ A.node ∧ q.1 = i ∧
    j ≠ σ i ∧ U.coords.point j ∈ connectedComponent (U.coords.point (σ i)) ∧ ∃ l l',
      After (circleLabel S T i) q.2 l ∧ Before (circleLabel S T i) q.2 l' ∧
        ∀ ζ, U.label (σ i, ζ) = l ∧ U.label (j, ζ) = l'

theorem Presents.exists_presentation (h : A.Presents U) : ∃ e σ, Presentation A U e σ := by
  obtain ⟨e, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨e, σ, h1, h2, h3, fun i hi => (h4 i hi).1, fun i hi => (h4 i hi).2, h5, h6,
    fun o => congrFun h7 o, fun o => congrFun h8 o, h9, fun i hi hi' ζ hζ => h10 (i, ζ) hi hi' hζ,
    fun i hi => ?_⟩
  obtain ⟨h, q, r, j, hqr, hq, hj, hj', hlab⟩ := h11 i hi
  refine ⟨h, q, r, j, hqr, hq, hj, hj', U.label (σ i, 1), U.label (j, 1), ?_, ?_, ?_⟩
  · exact hlab.mono fun t ht => (ht 1).1.symm
  · exact hlab.mono fun t ht => (ht 1).2.symm
  · obtain ⟨t, ht⟩ := hlab.exists
    exact fun ζ => ⟨(ht ζ).1.trans (ht 1).1.symm, (ht ζ).2.trans (ht 1).2.symm⟩

/-- What is left of a component without the holes, in the charts at the holes. -/
theorem mem_part_iff {i : Fin S.holes ⊕ Fin T.holes} {x : S.carrier ⊕ T.carrier} :
    x ∈ part S T i ↔ x ∈ connectedComponent (centre S T i) ∧
      ∀ j, x ∉ (holeChart S T j).symm '' Metric.ball 0 1 := by
  refine and_congr Iff.rfl ?_
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) (j | j) ⟨z, hz, h⟩
    · exact hy j ⟨z, hz, Sum.inl_injective h⟩
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr h
    · exact hy j ⟨z, hz, Sum.inr_injective h⟩
  · intro h
    rcases x with x | x
    · exact .inl ⟨x, fun j ⟨z, hz, hj⟩ => h (.inl j) ⟨z, hz, congrArg _ hj⟩, rfl⟩
    · exact .inr ⟨x, fun j ⟨z, hz, hj⟩ => h (.inr j) ⟨z, hz, congrArg _ hj⟩, rfl⟩

namespace Presentation

variable (P : Presentation A U e σ) {i j : Fin S.holes ⊕ Fin T.holes}

include P

theorem injOn : InjOn σ A.contractedᶜ := fun i hi j hj h =>
  injective_centre ((P.point_eq i hi).symm.trans (h ▸ P.point_eq j hj))

theorem isClosed_range : IsClosed (range e) := isClosed_of_range_eq P.range_eq

/-- The components of the presented surface. -/
theorem apply_mem_iff (hi : i ∉ A.contracted) (x : U.carrier) :
    e x ∈ connectedComponent (centre S T i) ↔
      x ∈ connectedComponent (U.coords.point (σ i)) := by
  rw [← P.point_eq i hi, apply_mem_connectedComponent P.isOpenEmbedding P.isClosed_range]

theorem mem_component_iff (hi : i ∉ A.contracted) (hj : j ∉ A.contracted) :
    centre S T j ∈ connectedComponent (centre S T i) ↔
      U.coords.point (σ j) ∈ connectedComponent (U.coords.point (σ i)) := by
  rw [← P.point_eq j hj, P.apply_mem_iff hi]

/-- A component that is left has no contracted circles. -/
theorem notMem_contracted (x : U.carrier) (hj : centre S T j ∈ connectedComponent (e x)) :
    j ∉ A.contracted := fun h => by
  have h1 : e x ∈ {x | ∀ i ∈ A.contracted, x ∉ connectedComponent (centre S T i)} :=
    P.range_eq ▸ mem_range_self x
  exact h1 j h (connectedComponent_eq hj ▸ mem_connectedComponent)

/-- The holes in a component that has not become an annulus. -/
theorem exists_of_mem (hi : i ∉ A.contracted) (hi' : i ∉ A.loops) {k : Fin U.holes}
    (hk : U.coords.point k ∈ connectedComponent (U.coords.point (σ i))) :
    ∃ j, j ∉ A.contracted ∧ j ∉ A.loops ∧ σ j = k ∧
      centre S T j ∈ connectedComponent (centre S T i) := by
  by_cases h : k ∈ σ '' A.contractedᶜ
  · obtain ⟨j, hj, rfl⟩ := h
    have h1 := (P.mem_component_iff hi hj).2 hk
    refine ⟨j, hj, fun h => hi' ?_, rfl, h1⟩
    exact h.1.2 i (connectedComponent_eq h1 ▸ mem_connectedComponent) ▸ h
  · obtain ⟨l, hl, h1⟩ := P.other k h
    have h2 := (P.apply_mem_iff hi _).2 hk
    refine absurd (hl.1.2 i ?_ ▸ hl) hi'
    exact (connectedComponent_eq h1).trans (connectedComponent_eq h2).symm ▸ mem_connectedComponent

/-- The holes of the presented surface. -/
theorem image_hole_eq (hi : i ∉ A.contracted) :
    e '' ((U.coords.coord (σ i)).symm '' Metric.ball 0 1) =
      (holeChart S T i).symm '' Metric.ball 0 1 := by
  refine image_ball_eq (U.coords.closedBall_subset _) (closedBall_subset_target i)
    P.isOpenEmbedding ?_ fun z hz => ?_
  · rw [← U.coords.coord_point (σ i), (U.coords.coord (σ i)).left_inv (U.coords.point_mem _),
      P.point_eq i hi, U.coords.coord_point, ← holeChart_centre i,
      (holeChart S T i).left_inv (centre_mem_source i)]
  · obtain ⟨ζ, rfl⟩ : ∃ ζ : Circle, (ζ : ℂ)⁻¹ = z := ⟨⟨z⁻¹, mem_sphere_zero_iff_norm.2 (by
      rw [norm_inv, mem_sphere_zero_iff_norm.1 hz, inv_one])⟩, inv_inv z⟩
    exact (P.rim_eq i hi ζ).trans (holeChart_symm_inv i ζ).symm

/-- **The pieces of the presented surface** are those of the two surfaces. -/
theorem image_piece_eq (hi : i ∉ A.contracted) (hi' : i ∉ A.loops) :
    e '' piece U.coords (σ i) = part S T i := by
  have hball : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → z ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun hz => Metric.ball_subset_closedBall hz
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  ext y
  rw [mem_part_iff]
  constructor
  · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
    refine ⟨(P.apply_mem_iff hi x).2 hx, fun j hj => ?_⟩
    have hj' : j ∉ A.contracted := P.notMem_contracted x (by
      obtain ⟨z, hz, hzx⟩ := hj
      have := symm_mem_connectedComponent (closedBall_subset_target j) h0 (hball hz)
      rwa [hzx, ← holeChart_centre j, (holeChart S T j).left_inv (centre_mem_source j)] at this)
    rw [← P.image_hole_eq hj', P.isOpenEmbedding.injective.mem_set_image] at hj
    exact hxs _ hj
  · rintro ⟨hy, hys⟩
    rw [← P.point_eq i hi, ← image_connectedComponent_eq P.isOpenEmbedding P.isClosed_range] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x, ⟨hx, fun k hk => ?_⟩, rfl⟩
    have hk' : U.coords.point k ∈ connectedComponent (U.coords.point (σ i)) := by
      obtain ⟨z, hz, hzx⟩ := hk
      have := disc_subset_connectedComponent U.coords k ⟨z, hball hz, hzx⟩
      exact (connectedComponent_eq hx).trans (connectedComponent_eq this).symm ▸
        mem_connectedComponent
    obtain ⟨j, hj, -, rfl, -⟩ := P.exists_of_mem hi hi' hk'
    exact hys j (P.image_hole_eq hj ▸ mem_image_of_mem e hk)

end Presentation

end ComplementaryLemmas.GluingStage
