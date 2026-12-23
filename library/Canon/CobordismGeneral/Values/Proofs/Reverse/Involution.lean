import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Families of bordisms moved by a linear involution of the ambient space

A continuous linear involution of the ambient space acts on points by keeping the parameter.  It
carries vertical tangent spaces to vertical tangent spaces and charts to charts, and it carries a
field on a family of bordisms to one on any family whose points are the preimage, the values being
moved by the involution.  Reversing a time and reflecting a position are such involutions.

## Main definitions

* `CobordismGeneral.Values.movePoint L`: the action on points.
* `CobordismGeneral.Values.moveField L`: the field moved.

## Main results

* `CobordismGeneral.Values.verticalTangent_movePoint`: tangent spaces are moved.
* `CobordismGeneral.Values.image_preimage_inclPoint`: charts are moved.
-/

open Set Canon Canon.Bordism
open CobordismLow.Opens (value basePoint)
open scoped Topology

noncomputable section

namespace CobordismGeneral.Values

variable {n m l : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} {L : Ambient n →L[ℝ] Ambient n}

/-- A linear map of the ambient space on points, keeping the parameter. -/
def movePoint (L : Ambient n →L[ℝ] Ambient n) (p : Point n l) : Point n l := (L p.1, p.2)

/-- An involution moves points by an involution. -/
theorem movePoint_movePoint (hL : Function.Involutive L) (p : Point n l) :
    movePoint L (movePoint L p) = p :=
  Prod.ext (hL p.1) rfl

/-- The action on points is continuous. -/
theorem continuous_movePoint (L : Ambient n →L[ℝ] Ambient n) :
    Continuous (movePoint (l := l) L) :=
  (L.continuous.comp continuous_fst).prodMk continuous_snd

/-- Vertical tangent spaces of moved sets are moved. -/
theorem verticalTangent_movePoint (hL : Function.Involutive L) (M : Set (Point n l))
    (p : Point n l) :
    verticalTangent (movePoint L ⁻¹' M) p =
      (verticalTangent M (movePoint L p)).map (L : Ambient n →ₗ[ℝ] Ambient n) := by
  have key : ∀ (M : Set (Point n l)) (p : Point n l),
      (verticalTangent (movePoint L ⁻¹' M) p).map (L : Ambient n →ₗ[ℝ] Ambient n) ≤
        verticalTangent M (movePoint L p) := fun M p ↦ by
    rw [verticalTangent, Submodule.map_span, Submodule.span_le, image_subset_iff]
    intro v hv
    refine Submodule.subset_span ?_
    have himage : L '' fibre (movePoint L ⁻¹' M) p.2 ⊆ fibre M (movePoint L p).2 :=
      image_subset_iff.2 fun e he ↦ he
    obtain ⟨α, Fl, hFl, c, d, hd, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    have := hFl
    refine mem_tangentConeAt_of_seq Fl c (fun r ↦ L (d r)) ?_
      (hmem.mono fun r hr ↦ himage ⟨_, hr, map_add _ _ _⟩) ?_
    · simpa [Function.comp_def] using (L.continuous.tendsto 0).comp hd
    · simpa [Function.comp_def, map_smul] using (L.continuous.tendsto v).comp hlim
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · exact ⟨_, key M p ⟨v, hv, rfl⟩, hL v⟩
  · have h := key (movePoint L ⁻¹' M) (movePoint L p)
    rwa [← preimage_comp, show movePoint L ∘ movePoint L = id from
      funext (movePoint_movePoint hL), preimage_id, movePoint_movePoint hL] at h

/-- The finitely many coordinates of a moved set are the moved coordinates. -/
theorem image_preimage_inclPoint (hL : Function.Involutive L) {N : ℕ}
    {R : (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)} (hR : Function.Involutive R)
    (hincl : ∀ q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l,
      movePoint L (inclPoint N q) = inclPoint N (Prod.map R id q)) (M : Set (Point n l)) :
    inclPoint N ⁻¹' (movePoint L ⁻¹' M) = Prod.map R id '' (inclPoint N ⁻¹' M) := by
  ext q
  refine ⟨fun hq ↦ ⟨Prod.map R id q, ?_, Prod.ext (hR q.1) rfl⟩, ?_⟩
  · change inclPoint N _ ∈ M
    rw [← hincl]
    exact hq
  · rintro ⟨q, hq, rfl⟩
    change movePoint L _ ∈ M
    rw [← hincl, movePoint_movePoint hL]
    exact hq

/-- A family all of whose parts are moved has as points the moved points. -/
theorem mem_total_of_part_eq {σ τ : BordismFamily n m k l}
    (h : ∀ β, τ.part β = movePoint L ⁻¹' σ.part β) {p : Point n l} :
    p ∈ τ.total ↔ movePoint L p ∈ σ.total := by
  simp [BordismFamily.total, h]

variable {D : FieldType n}

/-- The field of a family on a family with the moved points, its values moved. -/
def moveField (hL : Function.Involutive L) (σ : StructuredFamily (fieldStructure D) m k a)
    (τ : BordismFamily n m k a.len)
    (h : ∀ p, p ∈ τ.total ↔ movePoint L p ∈ σ.family.total) : TangentField D τ.total where
  value p := D.map (L : Ambient n →ₗ[ℝ] Ambient n) (value σ ⟨movePoint L p.1, (h p.1).1 p.2⟩)
  continuous_value := D.continuous_map (L.continuous.comp continuous_snd)
    ((σ.str : TangentField D σ.family.total).continuous_value.comp
      (((continuous_movePoint L).comp continuous_subtype_val).subtype_mk _))
  isAdmissible p := by
    have e := (congrArg (verticalTangent · p.1)
      (show τ.total = movePoint L ⁻¹' σ.family.total from Set.ext h)).trans
        (verticalTangent_movePoint hL σ.family.total p.1)
    rw [e]
    exact D.isAdmissible_map ((σ.str : TangentField D σ.family.total).isAdmissible
      ⟨_, (h p.1).1 p.2⟩) hL.injective.injOn

end CobordismGeneral.Values
