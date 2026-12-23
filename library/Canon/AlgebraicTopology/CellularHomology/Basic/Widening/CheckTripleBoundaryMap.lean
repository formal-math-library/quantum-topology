import Canon.AlgebraicTopology.CellularHomology.Basic

open Set

universe u

namespace Topology

variable {Y : Type u} [TopologicalSpace Y] {A : Set Y} {B : Set A}

/-- Given a map `φ : Y/A → Ci` with `φ ∘ ψ` homotopic to the identity of `Ci` relative to the cone
point, and an NDR-pair structure on `(Y, A)`, the composite `Σρ ∘ π ∘ φ` is the underlying map of
a boundary map of the triple `B ⊆ A ⊆ Y`: it satisfies the law `∂ ∘ ψ ≃ Σρ ∘ π`.
Catalogue: ht-con-topological-boundary-map-n-x-x-x-x. -/
theorem TripleBoundaryMap.exists_toContinuousMap_eq_of_homotopyLeftInverse
    (φ : C(PointedQuotient Y A, InclusionCofiber Y A))
    (hφ : (φ.comp (InclusionCofiber.collapseCone Y A)).HomotopicRel (ContinuousMap.id _)
      {Quot.mk _ (.inr ())})
    (hA : Nonempty (ContinuousMap.NDRPair A)) :
    ∃ d : TripleBoundaryMap Y A B, d.toContinuousMap =
      ((ReducedSuspension.map (PointedQuotient.map (.id A) (mapsTo_empty _ B)) rfl).comp
        (InclusionCofiber.collapseBase Y A)).comp φ := by
  refine ⟨⟨((ReducedSuspension.map (PointedQuotient.map (.id A) (mapsTo_empty _ B)) rfl).comp
    (InclusionCofiber.collapseBase Y A)).comp φ, ?_, hA⟩, rfl⟩
  exact hφ.comp_continuousMap ((ReducedSuspension.map (PointedQuotient.map (.id A)
    (mapsTo_empty _ B)) rfl).comp (InclusionCofiber.collapseBase Y A))

/-- Let `φ : Y/A → Ci` send the basepoint to the cone point, with `ψ ∘ φ` homotopic to the
identity of `Y/A` relative to the basepoint. Then every boundary map `∂` of the triple
`B ⊆ A ⊆ Y` is homotopic to `Σρ ∘ π ∘ φ` relative to the basepoint.
Catalogue: ht-con-topological-boundary-map-n-x-x-x-x. -/
theorem TripleBoundaryMap.homotopicRel_comp_of_homotopyRightInverse
    (d : TripleBoundaryMap Y A B) (φ : C(PointedQuotient Y A, InclusionCofiber Y A))
    (hφ₀ : φ (PointedQuotient.base Y A) = Quot.mk _ (.inr ()))
    (hφ : ((InclusionCofiber.collapseCone Y A).comp φ).HomotopicRel (ContinuousMap.id _)
      {PointedQuotient.base Y A}) :
    d.toContinuousMap.HomotopicRel
      (((ReducedSuspension.map (PointedQuotient.map (.id A) (mapsTo_empty _ B)) rfl).comp
        (InclusionCofiber.collapseBase Y A)).comp φ) {PointedQuotient.base Y A} := by
  have h₁ : (d.toContinuousMap.comp ((InclusionCofiber.collapseCone Y A).comp φ)).HomotopicRel
      d.toContinuousMap {PointedQuotient.base Y A} := by
    simpa only [ContinuousMap.comp_id] using hφ.comp_continuousMap d.toContinuousMap
  have h₂ : ((d.toContinuousMap.comp (InclusionCofiber.collapseCone Y A)).comp φ).HomotopicRel
      ((((ReducedSuspension.map (PointedQuotient.map (.id A) (mapsTo_empty _ B)) rfl).comp
        (InclusionCofiber.collapseBase Y A))).comp φ) {PointedQuotient.base Y A} := by
    obtain ⟨F⟩ := d.homotopicRel
    exact ⟨{ toHomotopy := F.toHomotopy.compContinuousMap φ
             prop' := fun t x hx ↦ by
               rw [mem_singleton_iff.1 hx]
               exact F.eq_fst t (hφ₀ ▸ rfl) }⟩
  rw [← ContinuousMap.comp_assoc] at h₁
  exact h₁.symm.trans h₂

/-- Uniqueness up to homotopy, given a based homotopy right inverse `φ` of `ψ`: any two boundary
maps of the triple `B ⊆ A ⊆ Y` are homotopic relative to the basepoint.
Catalogue: ht-con-topological-boundary-map-n-x-x-x-x. -/
theorem TripleBoundaryMap.homotopicRel_of_homotopyRightInverse
    (d d' : TripleBoundaryMap Y A B) (φ : C(PointedQuotient Y A, InclusionCofiber Y A))
    (hφ₀ : φ (PointedQuotient.base Y A) = Quot.mk _ (.inr ()))
    (hφ : ((InclusionCofiber.collapseCone Y A).comp φ).HomotopicRel (ContinuousMap.id _)
      {PointedQuotient.base Y A}) :
    d.toContinuousMap.HomotopicRel d'.toContinuousMap {PointedQuotient.base Y A} :=
  (d.homotopicRel_comp_of_homotopyRightInverse φ hφ₀ hφ).trans
    (d'.homotopicRel_comp_of_homotopyRightInverse φ hφ₀ hφ).symm

/-- The hypotheses on `φ` above are met for every pair `(Y, ∅)`: there the cone of `Ci` is a
single point and `ψ : Ci → Y/∅ = Y₊` has a based two-sided inverse, so `φ ∘ ψ` and `ψ ∘ φ` are
homotopic to the identities relative to the cone point and to the basepoint.
Catalogue: ht-con-topological-boundary-map-n-x-x-x-x. -/
theorem TripleBoundaryMap.exists_homotopyInverse_empty :
    ∃ φ : C(PointedQuotient Y (∅ : Set Y), InclusionCofiber Y ∅),
      φ (PointedQuotient.base Y ∅) = Quot.mk _ (.inr ()) ∧
      ((InclusionCofiber.collapseCone Y ∅).comp φ).HomotopicRel (ContinuousMap.id _)
        {PointedQuotient.base Y ∅} ∧
      (φ.comp (InclusionCofiber.collapseCone Y ∅)).HomotopicRel (ContinuousMap.id _)
        {Quot.mk _ (.inr ())} := by
  let φ : C(PointedQuotient Y (∅ : Set Y), InclusionCofiber Y ∅) :=
    ⟨Quot.lift (Sum.elim (fun y ↦ Quot.mk _ (.inl (.inl y))) fun _ ↦ Quot.mk _ (.inr ())) (by
        rintro (p | p) (q | q) ⟨hp, hq⟩
        · exact absurd hp (notMem_empty p)
        · exact absurd hp (notMem_empty p)
        · exact absurd hq (notMem_empty q)
        · rfl),
      continuous_quot_lift _
        ((continuous_quot_mk.comp (continuous_inl.comp continuous_inl)).sumElim continuous_const)⟩
  have h₁ : (InclusionCofiber.collapseCone Y ∅).comp φ = ContinuousMap.id _ := by
    ext x
    induction x using Quot.ind with
    | mk p => rcases p with y | _ <;> rfl
  have h₂ : φ.comp (InclusionCofiber.collapseCone Y ∅) = ContinuousMap.id _ := by
    ext x
    induction x using Quot.ind with
    | mk p =>
      rcases p with (y | ⟨⟨a, ha⟩, t⟩) | _
      · rfl
      · exact absurd ha (notMem_empty a)
      · rfl
  exact ⟨φ, rfl, h₁ ▸ .refl _, h₂ ▸ .refl _⟩

end Topology
