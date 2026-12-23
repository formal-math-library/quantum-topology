/-
Composition of a decorated cobordism with a decorated cobordism without points.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Gluing along a surface without points

A decorated cobordism `M` from a decorated surface `E` without points can be composed with the
decorated cobordism without points of weight `n` from `E` to `E`: the manifold, the graph and
the class are those of `M`, and the weights add.  This gives gluings of decorated cobordisms
whose graph and class are arbitrary.

## Main results

* `CGP.DecoratedCobordism.isGluing_ofIsEmpty_left`: the decorated cobordism `M` with the weight
  `n + M.weight` is a gluing of the decorated cobordism without points of weight `n` and `M`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

namespace DecoratedCobordism

variable {S : DecoratedSurface r}

/-- **Composition with a decorated cobordism without points.**  For a decorated surface `E`
without points and a decorated cobordism `M` from `E` to `S`, with any graph and any class, the
decorated cobordism `M` with the weight `n + M.weight` is a gluing of the decorated cobordism
without points of weight `n`, from `E` to `E`, and `M`. -/
theorem isGluing_ofIsEmpty_left (E : DecoratedSurface r) [IsEmpty E.surface.carrier]
    (M : DecoratedCobordism E S) (n : ℤ) :
    (ofIsEmpty E E n).IsGluing M { M with weight := n + M.weight } := by
  refine ⟨fun x => isEmptyElim x, id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BordismB.IsGluing.mk continuous_of_discreteTopology continuous_id
      (fun x => isEmptyElim x) Function.injective_id (by simp)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
      (fun w _ => (Diffeomorph.refl (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞).isLocalDiffeomorph w)
      (fun w _ => Manifold.Orientation.preservesAt_id _ w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨1, one_pos, fun _ _ => rfl⟩
  · show M.graph.support = _
    rw [image_id]
    have h0 : (ofIsEmpty E E n).graph.support = ∅ :=
      eq_empty_of_forall_notMem fun x _ => isEmptyElim x
    rw [h0, image_empty, empty_union]
  · show {z ∈ M.graph.figure.1 | z.1 ∉ range _} = _
    rw [ManifoldFigure.map_id]
    ext z
    constructor
    · rintro ⟨hz, -⟩
      exact Or.inr hz
    · rintro (⟨w, -, -⟩ | hz)
      · exact isEmptyElim w.1
      · exact ⟨hz, fun ⟨b, _⟩ => isEmptyElim b⟩
  · show M.graph.figure.2 = _
    rw [ManifoldFigure.map_id]
    ext z
    constructor
    · intro hz
      exact Or.inr hz
    · rintro (⟨w, -, -⟩ | hz)
      · exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
      · exact hz
  · have hι : MapsTo (ContinuousMap.id ↥(M.graph.support)ᶜ)
        (M.graph.basePoints ∪ Subtype.val ⁻¹' (((fun x => isEmptyElim x) ∘
          (ofIsEmpty E E n).toBordismB.outEnd) '' range E.base)) M.graph.basePoints := by
      rintro x (hx | ⟨b, -, -⟩)
      · exact hx
      · exact isEmptyElim b
    refine ⟨relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (ContinuousMap.id _) hι
      M.cohomologyClass, ?_, ?_, ?_⟩
    · exact ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
        fun x => isEmptyElim x.1, fun x => isEmptyElim x.1,
        (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
    · have hκ : MapsTo (ContinuousMap.id ↥(M.graph.support)ᶜ) M.graph.basePoints
          (M.graph.basePoints ∪ Subtype.val ⁻¹' (((fun x => isEmptyElim x) ∘
            (ofIsEmpty E E n).toBordismB.outEnd) '' range E.base)) := fun x hx => Or.inl hx
      refine ⟨ContinuousMap.id _, hκ, fun _ => rfl, ?_⟩
      rw [relativeCohomology.map_map ℤ _ 1 (ContinuousMap.id _) (ContinuousMap.id _) hι hκ _
        (fun _ h => h)]
      exact LinearMap.congr_fun (relativeCohomology.map_id (R := ℤ)
        (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (S := M.graph.basePoints) (n := 1)
        (h := fun _ h => h)) _
    · have hκ : MapsTo (ContinuousMap.id ↥(M.graph.support)ᶜ) M.graph.basePoints
          (M.graph.basePoints ∪ Subtype.val ⁻¹' (((fun x => isEmptyElim x) ∘
            (ofIsEmpty E E n).toBordismB.outEnd) '' range E.base)) := fun x hx => Or.inl hx
      refine ⟨ContinuousMap.id _, hκ, fun _ => rfl, ?_⟩
      rw [relativeCohomology.map_map ℤ _ 1 (ContinuousMap.id _) (ContinuousMap.id _) hι hκ _
        (fun _ h => h)]
      exact LinearMap.congr_fun (relativeCohomology.map_id (R := ℤ)
        (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (S := M.graph.basePoints) (n := 1)
        (h := fun _ h => h)) _
  · obtain ⟨β, hβ, -⟩ := E.surface.exists_isIntersectionForm_isLagrangian_of_isEmpty ⊥
    have hsub := subsingleton_singularCohomology_surface E
    refine ⟨β, hβ, ?_⟩
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
    rfl

end DecoratedCobordism

end CGP
