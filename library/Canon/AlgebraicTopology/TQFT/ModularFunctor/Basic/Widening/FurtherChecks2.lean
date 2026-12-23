import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic

open Set ExtendedSurface

namespace PreModularFunctor

/-- Into an extended disk, from any surface whose labels all equal its label with equal label,
every homeomorphism of extended surfaces gives an le-morphism; the labels agree by `hl`, and
`h₂` is not needed.
Ours, unprinted; serves Walker (1991) (2.5).
Catalogue: qt-def-disk-axiom-of-a-modular-functor. -/
theorem nonempty_hom_of_isDisk_of_homeo {L : Type} [ModularFunctor.LabelSet L]
    (Y₁ Y₂ : LabeledExtendedSurface L) (h₂ : Y₂.toExtendedSurface.IsDisk)
    (hl : ∀ i j, Y₁.label i = Y₂.label j)
    (f : Homeo Y₁.toExtendedSurface Y₂.toExtendedSurface) : Nonempty (Y₁.Hom Y₂) := by
  obtain ⟨-, i₂, hi₂, -⟩ := h₂
  refine ⟨⟨⟨Quot.mk _ f, 0⟩, f, rfl, fun i => ?_⟩⟩
  obtain ⟨j, hj⟩ := f.map_param i
  exact ⟨j, hj, hi₂ j ▸ (hl i i₂).symm⟩

/-- The carriers of two extended disks are homeomorphic by a homeomorphism carrying the boundary
circle of the one onto the boundary circle of the other (both go to the unit circle of `D²`).
Ours, unprinted; serves Walker (1991) (2.5).
Catalogue: qt-def-disk-axiom-of-a-modular-functor. -/
theorem exists_homeomorph_image_range_param_of_isDisk (Y₁ Y₂ : ExtendedSurface)
    (h₁ : Y₁.IsDisk) (h₂ : Y₂.IsDisk) :
    ∃ (h : Y₁.carrier ≃ₜ Y₂.carrier) (i₁ : Y₁.boundaryIndex) (i₂ : Y₂.boundaryIndex),
      (∀ j, j = i₁) ∧ (∀ j, j = i₂) ∧
      h '' range (Y₁.param i₁) = range (Y₂.param i₂) := by
  obtain ⟨e₁, i₁, hi₁, hr₁⟩ := h₁
  obtain ⟨e₂, i₂, hi₂, hr₂⟩ := h₂
  refine ⟨e₁.trans e₂.symm, i₁, i₂, hi₁, hi₂, ?_⟩
  have key : ∀ (Y : ExtendedSurface)
      (e : Y.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (i : Y.boundaryIndex),
      range (fun t => (e (Y.param i t) : EuclideanSpace ℝ (Fin 2))) = Metric.sphere 0 1 →
      e '' range (Y.param i) = {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        (x : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere 0 1} := by
    intro Y e i hr
    ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact hr ▸ ⟨t, rfl⟩
    · intro hx
      change (x : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere 0 1 at hx
      rw [← hr] at hx
      obtain ⟨t, ht⟩ := hx
      exact ⟨Y.param i t, ⟨t, rfl⟩, Subtype.ext ht⟩
  have hc : ⇑(e₁.trans e₂.symm) = e₂.symm ∘ e₁ := rfl
  rw [hc, Set.image_comp, key Y₁ e₁ i₁ hr₁, ← key Y₂ e₂ i₂ hr₂]
  exact e₂.toEquiv.symm_image_image _

end PreModularFunctor
