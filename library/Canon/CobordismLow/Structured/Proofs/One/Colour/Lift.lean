import Canon.CobordismLow.Structured.Proofs.One.Colour.Basic

/-!
# The colour read against a framing

A class of a colour and a nonzero vector determines the colour as soon as the vector is chosen, as
the group of isometries of the line moves every nonzero vector.  So when the classes of a field
contain the vectors of a framing, the field is given by one continuous function to the colours.

## Main definitions

* `CobordismLow.DimensionOne.colouredField`: the field given by a framing and a map to the colours.

## Main results

* `CobordismLow.DimensionOne.colour_ext`: uniqueness of the colour.
* `CobordismLow.DimensionOne.exists_continuous_colour`: its continuity.
-/

open CategoryTheory Set Filter Topology Canon Canon.Bordism

namespace CobordismLow.DimensionOne

variable {P : Type} [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P]

/-- The colour of a class is fixed by independent vectors in it. -/
theorem colour_ext {u u' : P} {v : Fin 1 → Canon.Bordism.Ambient 1} (hv : LinearIndependent ℝ v)
    (h : Quotient.mk (structureClassSetoid (n := 1) P) (u, v) = Quotient.mk _ (u', v)) :
    u = u' := by
  obtain ⟨g, h₁, h₂⟩ := Quotient.exact h
  obtain rfl : g = 1 := Subtype.ext (Matrix.ext fun j i ↦
    Fintype.linearIndependent_iffₛ.1 hv _ _
      ((congrFun h₂ j).trans (congrFun (frameSMul_one v) j).symm) i)
  exact (one_smul _ _).symm.trans h₁

/-- An isometry of the line is the identity or changes the sign. -/
theorem eq_one_or_apply_eq_neg_one (g : Matrix.orthogonalGroup (Fin 1) ℝ) :
    g = 1 ∨ (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp g.2) 0) 0
  rcases (mul_self_eq_one_iff (a := (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0)).1
    (by simpa [Matrix.mul_apply] using h) with h | h
  · refine Or.inl (Subtype.ext (Matrix.ext fun i j ↦ ?_))
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simpa using h
  · exact Or.inr h

instance : Finite (Matrix.orthogonalGroup (Fin 1) ℝ) :=
  Finite.of_injective (fun g : (Matrix.orthogonalGroup (Fin 1) ℝ) ↦ decide (g = 1)) fun g g' h ↦ by
    simp only [decide_eq_decide] at h
    rcases eq_one_or_apply_eq_neg_one g with rfl | hg
    · exact (h.1 rfl).symm
    rcases eq_one_or_apply_eq_neg_one g' with rfl | hg'
    · exact h.2 rfl
    exact Subtype.ext (Matrix.ext fun i j ↦ by
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, hg, hg'])

variable [TopologicalSpace P]

/-- Independent vectors spanning a space are admissible there with any colour. -/
theorem isAdmissible_mk [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]
    {W : Submodule ℝ (Canon.Bordism.Ambient 1)}
    (u : P) {v : Fin 1 → Canon.Bordism.Ambient 1} (hv : LinearIndependent ℝ v)
    (hW : Submodule.span ℝ (range v) = W) :
    (structureClassType 1 P).IsAdmissible W (Quotient.mk _ (u, v)) := by
  intro u' v' h
  obtain ⟨g, -, rfl⟩ := Quotient.exact h
  refine ⟨?_, (span_range_frameSMul _ _).trans hW⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_range_frameSMul, ← Set.finrank]
  exact linearIndependent_iff_card_eq_finrank_span.1 hv

variable [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P] {a : SimplexCategory}
  {T : Set (Point 1 a.len)}

/-- The field given by a framing and a continuous map to the colours. -/
noncomputable def colouredField (φ : Framing T) (u : C(T, P)) :
    TangentField (structureClassType 1 P) T where
  value p := Quotient.mk _ (u p, φ.vec p)
  continuous_value := continuous_quotient_mk'.comp (u.continuous.prodMk φ.continuous_vec)
  isAdmissible p := isAdmissible_mk _ (φ.linearIndependent p) (φ.span_eq p)

/-- When the classes of a field contain the vectors of a framing, their colours against it form a
continuous map. -/
theorem exists_continuous_colour (ψ : TangentField (structureClassType 1 P) T) (φ : Framing T)
    (h : ∀ p, ∃ u, ψ.value p = Quotient.mk _ (u, φ.vec p)) :
    ∃ u : C(T, P), ψ = colouredField φ u := by
  choose u hu using h
  refine ⟨⟨u, continuous_iff_continuousAt.2 fun p ↦ ?_⟩, TangentField.ext (funext hu)⟩
  intro U hU
  obtain ⟨U', hU', hUo, hpU⟩ := mem_nhds_iff.1 hU
  -- a neighbourhood of the vector without opposite vectors
  set v := φ.vec p 0
  have hv : v ≠ -v := fun e ↦ (φ.linearIndependent p).ne_zero 0
    (by simpa [v, eq_neg_iff_add_eq_zero, ← two_smul ℝ] using e)
  obtain ⟨W₁, W₂, hW₁, hW₂, hvW₁, hvW₂, hd⟩ := t2_separation hv
  set W : Set (Fin 1 → Canon.Bordism.Ambient 1) := {w | w 0 ∈ W₁ ∧ -(w 0) ∈ W₂}
  have hW : IsOpen W := (hW₁.preimage (continuous_apply 0)).inter
    (hW₂.preimage (continuous_apply 0).neg)
  have hopen := (isOpenQuotientMap_class (P := P)).isOpenMap _ (hUo.prod hW)
  rw [Filter.mem_map]
  refine mem_of_superset (inter_mem
    (ψ.continuous_value.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds ⟨(u p, φ.vec p), ⟨hpU, hvW₁, hvW₂⟩, (hu p).symm⟩))
    (φ.continuous_vec.continuousAt.preimage_mem_nhds (hW.mem_nhds ⟨hvW₁, hvW₂⟩))) ?_
  rintro q ⟨⟨⟨u', w⟩, ⟨hu', hw⟩, e⟩, hq⟩
  refine hU' ?_
  obtain ⟨g, h₁, h₂⟩ := Quotient.exact (e.trans (hu q))
  dsimp only at h₁ h₂ hu' hw
  rcases eq_one_or_apply_eq_neg_one g with rfl | hg
  · rw [one_smul] at h₁
    exact h₁ ▸ hu'
  · refine absurd hq.1 fun hq₁ ↦ Set.disjoint_left.1 hd hq₁ ?_
    rw [show φ.vec q 0 = -(w 0) by rw [← congrFun h₂ 0]; simp [frameSMul, hg]]
    exact hw.2

end CobordismLow.DimensionOne
