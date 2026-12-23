/-
Extended morphisms and the morphisms of marked surfaces.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Image
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealSpan

/-!
# Extended morphisms are morphisms of marked surfaces

Andersen and Ueno define the morphisms of marked surfaces as pairs of an isotopy class of
diffeomorphisms that respect the marking and an integer, and their composition subtracts Wall's
triple index from the sum of the integers.  On surfaces without marked points these are the extended
morphisms with their composition, after a change of the sign of the integers.

## Main results

* `Checks.ExtendedMorphism.ofMarked_comp`: the compositions agree.
* `Checks.ExtendedMorphism.bijective_ofMarked`: without marked points the morphisms agree.
-/

open AlgebraicTopology BordismB FarTopology.ConformalBlocks Function Submodule
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ExtendedMorphism

variable {S₁ S₂ S₃ : MarkedSurface}

/-- The extended surface of a marked surface: its marked points are forgotten, and its subspace is
the real span of its Lagrangian subgroup. -/
def extend (S : MarkedSurface) : ExtendedSurface :=
  ⟨S.surface, span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian),
    isLagrangianB_span_intClassMap S⟩

/-- The isotopy class of a class of diffeomorphisms of marked surfaces, without the marking. -/
def forget : Quot (MarkedSurface.Morphism.Isotopic (S₁ := S₁) (S₂ := S₂)) →
    ClosedOrientedManifold.IsotopyClass S₁.surface S₂.surface :=
  Quot.map (fun f => ⟨f.1, f.2.1⟩) fun _ _ ⟨F, hF, h0, h1⟩ =>
    ⟨fun t => ⟨(F t).1, (F t).2.1⟩, hF, h0 ▸ rfl, h1 ▸ rfl⟩

/-- The extended morphism `(f, -s)` of a morphism `(f, s)` of marked surfaces. -/
def ofMarked (f : S₁.Morphism S₂) : ExtendedMorphism (extend S₁) (extend S₂) :=
  (forget f.isotopyClass, -f.weight)

/-- **The compositions agree.** -/
theorem ofMarked_comp (g : S₂.Morphism S₃) (f : S₁.Morphism S₂) :
    ofMarked (g.comp f) = (ofMarked g).comp (ofMarked f) := by
  obtain ⟨g, t⟩ := g
  obtain ⟨f, s⟩ := f
  induction g using Quot.ind with | mk g => ?_
  induction f using Quot.ind with | mk f => ?_
  have hβ := (extend S₃).isIntersectionForm_intersectionForm
  have := S₃.finite_singularCohomologyB_one
  have h := FrameCocycle.wallTripleIndex_eq_of_ker_le (realClassTensor S₃)
    (cupPairing_apply_realClassTensor S₃ hβ)
    ((map_baseChange_realClassTensor S₃ _).trans (span_intClassMap_push (f.trans g) S₁.lagrangian))
    ((map_baseChange_realClassTensor S₃ _).trans (span_intClassMap_push g S₂.lagrangian))
    (map_baseChange_realClassTensor S₃ S₃.lagrangian)
    (fun v hv => (S₃.isLagrangianB_realForm_baseChange S₃.cupForm_apply_eq_zero
      S₃.mem_lagrangian_of_forall_cupForm_eq_zero).mem_of_map_eq_zero
        (cupPairing_apply_realClassTensor S₃ hβ) hv)
    (S₃.realForm_apply_eq_zero (S₃.cupForm_push_apply_eq_zero _))
    (S₃.realForm_apply_eq_zero (S₃.cupForm_push_apply_eq_zero _))
    (S₃.realForm_apply_eq_zero S₃.cupForm_apply_eq_zero)
    ((extend S₃).intersectionForm_push_apply_eq_zero (Y := extend S₁)
      (forget (Quot.mk _ (f.trans g))))
    ((extend S₃).intersectionForm_push_apply_eq_zero (Y := extend S₂) (forget (Quot.mk _ g)))
    (extend S₃).intersectionForm_apply_eq_zero
  refine Prod.ext rfl ((congrArg (fun n => -(t + s - n)) h).trans ?_)
  show _ = -t + -s + _
  rw [neg_sub, sub_eq_neg_add, neg_add]
  rfl

/-- **Without marked points the morphisms agree.** -/
theorem bijective_ofMarked (h₁ : S₁.points = ∅) (h₂ : S₂.points = ∅) :
    Bijective (ofMarked (S₁ := S₁) (S₂ := S₂)) := by
  let m : ClosedOrientedManifold.OrientedDiffeo S₁.surface S₂.surface →
      MarkedSurface.Morphism.MarkedDiffeo S₁ S₂ := fun f =>
    ⟨f.1, f.2, by rw [h₁, h₂]; simp, fun p => absurd p.2 (by simp [h₁])⟩
  refine bijective_iff_has_inverse.2 ⟨fun f => ⟨Quot.map m (fun _ _ ⟨F, hF, h0, h1⟩ =>
    ⟨fun t => m (F t), hF, h0 ▸ rfl, h1 ▸ rfl⟩) f.1, -f.2⟩, ?_, ?_⟩
  · rintro ⟨⟨f⟩, s⟩
    exact congrArg (MarkedSurface.Morphism.mk (Quot.mk _ f)) (neg_neg s)
  · rintro ⟨⟨f⟩, s⟩
    exact Prod.ext rfl (neg_neg s)

end Checks.ExtendedMorphism
