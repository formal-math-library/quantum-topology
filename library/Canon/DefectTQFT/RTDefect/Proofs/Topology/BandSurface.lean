/-
Surfaces with bands in bordisms.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Topology.SurfaceModel
import Canon.DefectTQFT.RTDefect.Proofs.Value.SheetTrace
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.FieldTheoryResults.RTDefect.SheetUnion

/-!
# Surfaces with bands

A coloured surface with a band in a bordism and collars over the circles of the ends is a model of
walls read as one surface.

## Main definitions and results

* `FieldTheoryResults.RTDefect.IsBandSurface`: the surfaces.
* `FieldTheoryResults.RTDefect.isBandSurface_sigma`: the union of the sheets of a model is one.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}
  {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanHalfSpace 2) L]

variable (V P P') in
/-- A coloured surface with a band in a bordism and collars over all circles of the ends, which
near the ends is their product with the depth. -/
structure IsBandSurface (c : L × ℝ → V.carrier)
    (rim : Fin P.count ⊕ Fin P'.count → EuclideanHalfSpace 1 × Circle → L)
    (col : L → WallAlgebra θ) : Prop where
  /-- The band is regular. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ c
  /-- The band is injective. -/
  injective : Injective c
  /-- The collars at the circles are regular. -/
  isLocalDiffeomorph_rim : ∀ b, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (rim b)
  /-- The collars at the circles do not meet. -/
  injective_rim : Injective fun p : Σ _ : Fin P.count ⊕ Fin P'.count,
    EuclideanHalfSpace 1 × Circle => rim p.1 p.2
  /-- The boundary lies over the circles. -/
  boundary_eq : ∀ x ∈ (𝓡∂ 2).boundary L, ∃ b z, rim b (Manifold.halfLineMk 0, z) = x
  /-- Near the ends the band is the product with the depth. -/
  exists_product : ∃ δ > (0 : ℝ), ∀ (u : EuclideanHalfSpace 1), u.1 0 < δ → ∀ z r,
    (∀ i, c (rim (.inl i) (u, z), r) = V.inCollar (u, P.annulus i (z, r))) ∧
      ∀ i, c (rim (.inr i) (u, z), r) = V.outCollar (u, P'.annulus i (z, r))
  /-- The colour is locally constant. -/
  isLocallyConstant : IsLocallyConstant col
  /-- The colours at the circles. -/
  colour_rim : ∀ b q, col (rim b q) = Sum.elim P.algebra P'.algebra b

variable {c : L × ℝ → V.carrier}
  {rim : Fin P.count ⊕ Fin P'.count → EuclideanHalfSpace 1 × Circle → L} {col : L → WallAlgebra θ}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Near the ends, on both at once. -/
theorem IsBandSurface.exists_doubleCollar (h : IsBandSurface P P' V c rim col) :
    ∃ δ > (0 : ℝ), ∀ b (u : EuclideanHalfSpace 1), u.1 0 < δ → ∀ z r,
      c (rim b (u, z), r) = V.doubleCollar (u, endsAnnulus P P' b (z, r)) := by
  obtain ⟨δ, hδ, hp⟩ := h.exists_product
  exact ⟨δ, hδ, fun b u hu z r =>
    b.casesOn (fun i => (hp u hu z r).1 i) fun i => (hp u hu z r).2 i⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A point of the band in an end lies over the circle there. -/
theorem IsBandSurface.eq_rim (h : IsBandSurface P P' V c rim col) {x : L} {r : ℝ}
    {w : (S.surface.sum S'.surface).carrier}
    (hx : c (x, r) = V.doubleCollar (Manifold.halfLineMk 0, w)) :
    ∃ b z, x = rim b (Manifold.halfLineMk 0, z) ∧ w = endsAnnulus P P' b (z, r) := by
  have hb : c (x, r) ∈ (𝓡∂ (2 + 1)).boundary V.carrier :=
    hx ▸ (V.doubleCollar_mem_boundary_iff _).2 (by simp)
  have hxb := ((h.isLocalDiffeomorph (x, r)).isBoundaryPoint_iff (n := ∞) (by simp)).2 hb
  change (x, r) ∈ ((𝓡∂ 2).prod 𝓘(ℝ)).boundary (L × ℝ) at hxb
  rw [ModelWithCorners.boundary_of_boundaryless_right] at hxb
  obtain ⟨b, z, rfl⟩ := h.boundary_eq x hxb.1
  obtain ⟨δ, hδ, hp⟩ := h.exists_doubleCollar
  exact ⟨b, z, rfl, (Prod.ext_iff.1 (V.isOpenEmbedding_doubleCollar.injective
    (hx.symm.trans (hp b _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hδ) z r)))).2⟩

section Sigma

variable (M : WallModel k P P' V)

/-- The band of all sheets of a model. -/
def sigmaBand (p : (Σ a, (M.sheet a).carrier) × ℝ) : V.carrier :=
  M.band p.1.1 (p.1.2, p.2)

/-- The collars of all sheets of a model. -/
def sigmaRim (b : Fin P.count ⊕ Fin P'.count) (q : EuclideanHalfSpace 1 × Circle) :
    Σ a, (M.sheet a).carrier :=
  ⟨M.owner b, M.rim b q⟩

/-- The sheets of a model form a surface with a band. -/
theorem isBandSurface_sigma :
    @IsBandSurface C _ _ _ _ θ S S' P P' V (Σ a, (M.sheet a).carrier) _
      (sigmaChartedSpace fun a => (M.sheet a).carrier) (sigmaBand M) (sigmaRim M)
      (fun p => M.algebra p.1) := by
  let _ := sigmaChartedSpace (H := EuclideanHalfSpace 2) fun a => (M.sheet a).carrier
  have hmk : ∀ a, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞
      (Sigma.mk (β := fun a => (M.sheet a).carrier) a) :=
    fun a => isLocalDiffeomorph_sigmaMk (fun a => (M.sheet a).carrier) (𝓡∂ 2) (n := ∞) a
  refine
    { isLocalDiffeomorph := fun ⟨⟨a, x⟩, r⟩ => IsLocalDiffeomorphAt.of_comp_right
        (p := Prod.map (Sigma.mk (β := fun a => (M.sheet a).carrier) a) id) (g := sigmaBand M)
        (x := (x, r))
        ((hmk a x).prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph r))
        (M.isLocalDiffeomorph_band a (x, r))
      injective := fun p q h => ?_
      isLocalDiffeomorph_rim := fun b q =>
        IsLocalDiffeomorphAt.comp (𝓡∂ 2) (Σ a, (M.sheet a).carrier)
          (M.isLocalDiffeomorph_rim b q) (hmk _ _)
      injective_rim := M.injective_rim
      boundary_eq := fun ⟨a, x⟩ hx => M.boundary_eq a x
        (((hmk a x).isBoundaryPoint_iff (n := ∞) (by simp)).2 hx)
      exists_product := M.exists_product
      isLocallyConstant := fun s => isOpen_sigma_iff.2 fun a => ?_
      colour_rim := fun b _ => M.algebra_owner b }
  · have h' := M.injective_band (a₁ := ⟨p.1.1, (p.1.2, p.2)⟩) (a₂ := ⟨q.1.1, (q.1.2, q.2)⟩) h
    exact congrArg (fun z : Σ a, (M.sheet a).carrier × ℝ =>
      ((⟨z.1, z.2.1⟩ : Σ a, (M.sheet a).carrier), z.2.2)) h'
  · exact isOpen_const (p := M.algebra a ∈ s) (X := (M.sheet a).carrier)

end Sigma

end FieldTheoryResults.RTDefect

end
