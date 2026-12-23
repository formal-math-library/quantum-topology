import Canon.CobordismLow.DimensionTwo.Proofs.Slices.EndArcs

/-!
# Paths of values at the point

The admissible values on the tangent space of the point give vertices of the bordisms with
fields, and a path of them gives an edge.  So points whose values are joined lie in one component.

## Main definitions

* `CobordismGeneral.Values.PointValue D`: the values admissible at the point.
* `CobordismGeneral.Values.valuedPoint`: the point with a family of such values.

## Main results

* `CobordismGeneral.Values.π₀_mk_valuedPoint_eq_of_joined`
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Canon Canon.Bordism
open CobordismLow (objectIndex)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- The values admissible on the tangent space of the point. -/
abbrev PointValue (D : FieldType n) : Type :=
  {v : D.Value //
    D.IsAdmissible (Submodule.span ℝ (range fun i : Fin n ↦ ((0, Pi.single i 1) : Ambient n))) v}

variable {D : FieldType n} {a b : SimplexCategory}

/-- The point with a family of values. -/
def valuedPoint (γ : C(TopologicalSimplex a.len, PointValue D)) :
    StructuredFamily (fieldStructure D) 1 (fun _ : Fin n ↦ 0) a :=
  ⟨BordismFamily.point n a.len,
    ({ value := fun p ↦ (γ p.1.2).1
       continuous_value := continuous_subtype_val.comp
         (γ.continuous.comp (continuous_snd.comp continuous_subtype_val))
       isAdmissible := fun p ↦ by
         rw [← (Framing.standard n a).span_eq p]
         exact (γ p.1.2).2 } : TangentField D (BordismFamily.point n a.len).total)⟩

/-- **The points with values are natural in the parameters.** -/
theorem valuedPoint_map (γ : C(TopologicalSimplex b.len, PointValue D)) (f : a ⟶ b) :
    (valuedPoint γ).reindex some (fun _ ↦ OrderHom.id) f =
      valuedPoint (γ.comp (TopologicalSimplex.map f)) := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun δ ↦ Set.ext fun p ↦ ?_))
    fun _ _ _ ↦ rfl
  refine (BordismFamily.mem_reindex_part _ _ _).trans ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact isBordismFamily_cube.mem_box p h

/-- The point with one value, as a vertex. -/
abbrev valuedVertex (v : PointValue D) : ((fieldBord D).obj (objectIndex n)) _⦋0⦌ :=
  valuedPoint (a := ⦋0⦌) (ContinuousMap.const _ v)

/-- A vertex on the point is the point with its value. -/
theorem eq_valuedVertex {σ : ((fieldBord D).obj (objectIndex n)) _⦋0⦌}
    (hσ : (σ : StructuredFamily (fieldStructure D) 1 (fun _ : Fin n ↦ 0) ⦋0⦌).family =
      BordismFamily.point n 0)
    (v : PointValue D)
    (hv : ∀ p, value (σ : StructuredFamily (fieldStructure D) 1 (fun _ : Fin n ↦ 0) ⦋0⦌) p = v.1) :
    σ = valuedVertex v :=
  StructuredFamily.eq_of_value_eq hσ fun p hp _ ↦ hv ⟨p, hp⟩

/-- **Points with joined values lie in one component.** -/
theorem π₀_mk_valuedPoint_eq_of_joined {v w : PointValue D} (h : Joined v w) :
    SSet.π₀.mk (valuedVertex v) = SSet.π₀.mk (valuedVertex w) := by
  let P := h.somePath
  let σ : ((fieldBord D).obj (objectIndex n)) _⦋1⦌ :=
    valuedPoint (a := ⦋1⦌) (P.toContinuousMap.comp CobordismLow.Slices.collarParam)
  have hend : ∀ j : Fin 2, ((fieldBord D).obj (objectIndex n)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op σ = valuedVertex (P (![0, 1] j)) := fun j ↦ by
    refine (valuedPoint_map _ _).trans (congrArg (valuedPoint (a := ⦋0⦌)) ?_)
    rw [ContinuousMap.comp_assoc]
    exact (congrArg P.toContinuousMap.comp
      (CobordismLow.Slices.collarParam_comp_const j)).trans (ContinuousMap.ext fun _ ↦ rfl)
  refine SSet.π₀.sound (SSet.Edge.mk σ ?_ ?_)
  · exact ((congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ ((fieldBord D).obj (objectIndex n)).map f.op σ)
      (show SimplexCategory.δ 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)).trans (hend 0)).trans
      (congrArg valuedVertex P.source)
  · exact ((congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ ((fieldBord D).obj (objectIndex n)).map f.op σ)
      (show SimplexCategory.δ 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)).trans (hend 1)).trans
      (congrArg valuedVertex P.target)

end CobordismGeneral.Values
