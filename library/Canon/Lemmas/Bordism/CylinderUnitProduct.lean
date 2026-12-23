/-
Gluing a cylinder to a bordism with a subset which is a product near the outgoing end.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderUnit
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.ShrunkOutCollar

/-!
# The unit law for bordisms with a subset which is a product near an end

A bordism `U` is a gluing of itself and the cylinder over its outgoing end.  When a subset `L` of
`U` is the product of a set `C` of the end with the normal coordinate near that end, the two maps
can be chosen so that `L` is the union of the images of `L` and of `[0, 1] × C`.

## Main results

* `BordismB.exists_isGluing_cylinder_shrink`: the gluing with the two maps given.
* `BordismB.exists_isGluing_cylinder_of_product`.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A bordism is a gluing of itself and the cylinder over its outgoing end by a shift along a
shrunk collar and a map of the cylinder onto a part of that collar which keeps the point of the
end and reverses the heights. -/
theorem exists_isGluing_cylinder_shrink (U : BordismB M N) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ β : ℝ → ℝ, IsCollarShift σ ∧ IsCylinderReparam β ∧
      IsGluing U (cylinder N) U (collarTwist (U.shrinkOutCollar hε).outCollar σ)
        (cylinderToOutCollar (U.shrinkOutCollar hε) (cylinder N) (cylinderDiffeomorph N) β) := by
  set U' := U.shrinkOutCollar hε with hU'
  set e := cylinderDiffeomorph N with he
  have hin : ∀ p, e ((cylinder N).inCollar p) = cylinderInCollar N.carrier p := fun _ => rfl
  have hout : ∀ p, e ((cylinder N).outCollar p) = cylinderOutCollar N.carrier p := fun _ => rfl
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have hseam : ∀ w : (cylinder N).carrier,
      w ∉ (cylinder N).inCollar '' {p | p.1.1 0 = 0} → 0 < ((e w).1 : ℝ) := by
    intro w hw
    rcases (e w).1.2.1.lt_or_eq with h | h
    · exact h
    · exact absurd ((mem_inCollar_image_iff_of_cylinder (cylinder N) e hin w).2 h.symm) hw
  have hg : IsGluing U' (cylinder N) U' (collarTwist U'.outCollar σ)
      (cylinderToOutCollar U' (cylinder N) e β) := IsGluing.mk
    (continuous_collarTwist_outCollar U' hσ)
    (continuous_cylinderToOutCollar U' (cylinder N) e hβ)
    (injective_collarTwist_outCollar U' hσ)
    (injective_cylinderToOutCollar U' (cylinder N) e hβ)
    (range_union_cylinder_right U' (cylinder N) e hσ hβ)
    (collarTwist_eq_cylinderToOutCollar_iff U' (cylinder N) e hσ hβ hin)
    (fun w hw => isLocalDiffeomorphAt_collarTwist_outCollar U' hσ hw)
    (fun w hw => preservesAt_collarTwist_outCollar U' hσ hw)
    (fun w hw => isLocalDiffeomorphAt_cylinderToOutCollar U' (cylinder N) e hβ (hseam w hw))
    (fun w hw => preservesAt_cylinderToOutCollar U' (cylinder N) e hβ hout (hseam w hw))
    (isLocalDiffeomorphAt_bicollar_cylinder_right U' (cylinder N) e hσ hβ hin)
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range
      (fun h => Set.disjoint_left.1 U'.disjoint_range ⟨p, rfl⟩ h) σ⟩
    ⟨1 / 14, by norm_num, fun p hp =>
      cylinderToOutCollar_outCollar U' (cylinder N) e hβ hout p (le_of_lt hp)⟩
  -- back to the collar of `U`
  have hsame : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < δ →
      U'.outCollar p = U.outCollar p :=
    ⟨ε / 4, by linarith, fun p hp => shrunkCollar_of_lt hε hp⟩
  exact ⟨σ, β, hσ, hβ, (hg.of_equiv_source (W₁' := U) (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩ hsame
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩).of_equiv_target (X' := U)
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    ⟨1, one_pos, fun _ _ => rfl⟩ hsame⟩

/-- A bordism is a gluing of itself and a cylinder in a way which carries a subset that is a
product near the outgoing end, with the straight product over the cylinder, onto the subset. -/
theorem exists_isGluing_cylinder_of_product (U : BordismB M N) {L : Set U.carrier}
    {C : Set N.carrier} (hL : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × N.carrier,
      halfLineCoord q.1 < ε → (U.outCollar q ∈ L ↔ q.2 ∈ C)) :
    ∃ (j₁ : U.carrier → U.carrier) (j₂ : (cylinder N).carrier → U.carrier),
      IsGluing U (cylinder N) U j₁ j₂ ∧
        j₁ '' L ∪ j₂ '' {w | (cylinderDiffeomorph N w).2 ∈ C} = L := by
  obtain ⟨ε, hε, hc⟩ := hL
  set U' := U.shrinkOutCollar hε with hU'
  set e := cylinderDiffeomorph N with he
  have hc' : ∀ q : EuclideanHalfSpace 1 × N.carrier, U'.outCollar q ∈ L ↔ q.2 ∈ C := fun q =>
    hc (halfLineMap (SmoothReparam.shrink ε) q.1, q.2)
      (halfLineCoord_halfLineMap_shrink_lt hε q.1)
  obtain ⟨σ, β, hσ, hβ, hg⟩ := exists_isGluing_cylinder_shrink U hε
  refine ⟨collarTwist U'.outCollar σ, cylinderToOutCollar U' (cylinder N) e β, hg, ?_⟩
  have h₁ : ∀ w : U'.carrier, collarTwist U'.outCollar σ w ∈ L ↔ w ∈ L := by
    intro w
    by_cases hw : w ∈ range U'.outCollar
    · obtain ⟨q, rfl⟩ := hw
      rw [collarTwist_apply U'.injective_outCollar, hc', hc']
    · rw [collarTwist_of_notMem_range hw]
  have h₂ : ∀ w : (cylinder N).carrier,
      cylinderToOutCollar U' (cylinder N) e β w ∈ L ↔ (e w).2 ∈ C := fun w =>
    hc' (halfLineMk (1 - β (e w).1), (e w).2)
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro x (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact (h₁ w).2 hw
    · exact (h₂ w).2 hw
  · rcases (range_union_cylinder_right U' (cylinder N) e hσ hβ).ge (mem_univ x) with
      ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl ⟨w, (h₁ w).1 hx, rfl⟩
    · exact Or.inr ⟨w, (h₂ w).1 hx, rfl⟩

end BordismB
