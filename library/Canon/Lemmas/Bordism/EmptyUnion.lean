/-
Disjoint unions of a marked surface with an empty surface.
-/
import Canon.Lemmas.Bordism.LabeledOperations

/-!
# Disjoint unions with an empty surface

The disjoint union of a marked surface with an empty surface, on either side, is the surface itself:
forgetting the empty surface is a diffeomorphism of marked surfaces, and carries the Lagrangian
subgroup over.

## Main results

* `BordismB.MarkedSurface.exists_markedDiffeo_union_empty`,
  `BordismB.MarkedSurface.exists_markedDiffeo_empty_union`: the diffeomorphisms.
* `BordismB.MarkedSurface.push_union_empty`, `BordismB.MarkedSurface.push_empty_union`: the
  Lagrangian subgroups.
-/

noncomputable section

open AlgebraicTopology
open scoped Manifold ContDiff

namespace BordismB.MarkedSurface

variable {S R : MarkedSurface}

/-- A surface with an empty surface after it is the surface. -/
theorem exists_markedDiffeo_union_empty (S : MarkedSurface) [IsEmpty R.surface.carrier] :
    ∃ φ : Morphism.MarkedDiffeo (S.union R) S, ∀ a, φ.1 (Sum.inl a) = a := by
  let f : S.surface.carrier ⊕ R.surface.carrier → S.surface.carrier := Sum.elim id isEmptyElim
  have hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f :=
    ContMDiff.sumElim contMDiff_id fun x => isEmptyElim x
  let φ : (S.surface.sum R.surface).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier :=
    { toFun := f
      invFun := Sum.inl
      left_inv := by rintro (a | b) <;> [rfl; exact isEmptyElim b]
      right_inv := fun _ => rfl
      contMDiff_toFun := hf
      contMDiff_invFun := ContMDiff.inl }
  refine ⟨⟨φ, ?_, Set.ext fun z => ⟨?_, fun hz => ?_⟩, ?_⟩, fun _ => rfl⟩
  · exact (Manifold.Orientation.preserves_sum_iff _ _ _ f).2
      ⟨S.surface.orientation.preserves_diffeomorph_refl, fun x => isEmptyElim x⟩
  · rintro ⟨(a | b), h, rfl⟩
    · exact Finset.inl_mem_disjSum.1 h
    · exact isEmptyElim b
  · exact ⟨Sum.inl z, Finset.inl_mem_disjSum.2 hz, rfl⟩
  · rintro ⟨(a | b), h⟩ hp
    · refine (Morphism.ray_map_eq_of_mfderiv_eq (S₁ := S.union R) (S₂ := S) φ (Sum.inl a)
        (fun v => ?_) _).symm
      change mfderiv (𝓡 2) (𝓡 2) f (Sum.inl a) v = v
      rw [← Manifold.mfderiv_comp_inl f a, show f ∘ Sum.inl = id from rfl, mfderiv_id]
      rfl
    · exact (IsEmpty.false b).elim

/-- A surface with an empty surface before it is the surface. -/
theorem exists_markedDiffeo_empty_union (S : MarkedSurface) [IsEmpty R.surface.carrier] :
    ∃ φ : Morphism.MarkedDiffeo (R.union S) S, ∀ a, φ.1 (Sum.inr a) = a := by
  let f : R.surface.carrier ⊕ S.surface.carrier → S.surface.carrier := Sum.elim isEmptyElim id
  have hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f :=
    ContMDiff.sumElim (fun x => isEmptyElim x) contMDiff_id
  let φ : (R.surface.sum S.surface).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier :=
    { toFun := f
      invFun := Sum.inr
      left_inv := by rintro (a | b) <;> [exact isEmptyElim a; rfl]
      right_inv := fun _ => rfl
      contMDiff_toFun := hf
      contMDiff_invFun := ContMDiff.inr }
  refine ⟨⟨φ, ?_, Set.ext fun z => ⟨?_, fun hz => ?_⟩, ?_⟩, fun _ => rfl⟩
  · exact (Manifold.Orientation.preserves_sum_iff _ _ _ f).2
      ⟨fun x => isEmptyElim x, S.surface.orientation.preserves_diffeomorph_refl⟩
  · rintro ⟨(a | b), h, rfl⟩
    · exact isEmptyElim a
    · exact Finset.inr_mem_disjSum.1 h
  · exact ⟨Sum.inr z, Finset.inr_mem_disjSum.2 hz, rfl⟩
  · rintro ⟨(a | b), h⟩ hp
    · exact (IsEmpty.false a).elim
    · refine (Morphism.ray_map_eq_of_mfderiv_eq (S₁ := R.union S) (S₂ := S) φ (Sum.inr b)
        (fun v => ?_) _).symm
      change mfderiv (𝓡 2) (𝓡 2) f (Sum.inr b) v = v
      rw [← Manifold.mfderiv_comp_inr f b, show f ∘ Sum.inr = id from rfl, mfderiv_id]
      rfl

/-- Forgetting an empty surface after a surface carries the Lagrangian subgroup over. -/
theorem push_union_empty [IsEmpty R.surface.carrier] (φ : Morphism.MarkedDiffeo (S.union R) S)
    (hφ : ∀ a, φ.1 (Sum.inl a) = a) :
    Morphism.push (Quot.mk _ φ) (S.union R).lagrangian = S.lagrangian := by
  have := singularCohomologyB.subsingleton_of_isEmpty (X := R.surface.carrier) ℤ ℤ 1
  refine Submodule.ext fun z => ?_
  have e : singularCohomologyB.map ℤ ℤ 1
      (⟨Sum.inl, continuous_inl⟩ : C(S.surface.carrier, (S.union R).surface.carrier))
        (singularCohomologyB.map ℤ ℤ 1 ⟨φ.1, φ.1.continuous⟩ z) = z := by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (⟨φ.1, φ.1.continuous⟩ : C((S.union R).surface.carrier, S.surface.carrier)).comp
        ⟨Sum.inl, continuous_inl⟩ = ContinuousMap.id _ from ContinuousMap.ext hφ,
      singularCohomologyB.map_id]
    rfl
  show singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inl, continuous_inl⟩ : C(S.surface.carrier, (S.union R).surface.carrier))
        (singularCohomologyB.map ℤ ℤ 1 ⟨φ.1, φ.1.continuous⟩ z) ∈ S.lagrangian ∧
      singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inr, continuous_inr⟩ : C(R.surface.carrier, (S.union R).surface.carrier))
        (singularCohomologyB.map ℤ ℤ 1 ⟨φ.1, φ.1.continuous⟩ z) ∈ R.lagrangian ↔ _
  rw [e]
  refine and_iff_left ?_
  convert R.lagrangian.zero_mem

/-- Forgetting an empty surface before a surface carries the Lagrangian subgroup over. -/
theorem push_empty_union [IsEmpty R.surface.carrier] (φ : Morphism.MarkedDiffeo (R.union S) S)
    (hφ : ∀ a, φ.1 (Sum.inr a) = a) :
    Morphism.push (Quot.mk _ φ) (R.union S).lagrangian = S.lagrangian := by
  have := singularCohomologyB.subsingleton_of_isEmpty (X := R.surface.carrier) ℤ ℤ 1
  refine Submodule.ext fun z => ?_
  have e : singularCohomologyB.map ℤ ℤ 1
      (⟨Sum.inr, continuous_inr⟩ : C(S.surface.carrier, (R.union S).surface.carrier))
        (singularCohomologyB.map ℤ ℤ 1 ⟨φ.1, φ.1.continuous⟩ z) = z := by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (⟨φ.1, φ.1.continuous⟩ : C((R.union S).surface.carrier, S.surface.carrier)).comp
        ⟨Sum.inr, continuous_inr⟩ = ContinuousMap.id _ from ContinuousMap.ext hφ,
      singularCohomologyB.map_id]
    rfl
  show singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inl, continuous_inl⟩ : C(R.surface.carrier, (R.union S).surface.carrier))
        (singularCohomologyB.map ℤ ℤ 1 ⟨φ.1, φ.1.continuous⟩ z) ∈ R.lagrangian ∧
      singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inr, continuous_inr⟩ : C(S.surface.carrier, (R.union S).surface.carrier))
        (singularCohomologyB.map ℤ ℤ 1 ⟨φ.1, φ.1.continuous⟩ z) ∈ S.lagrangian ↔ _
  rw [e]
  refine and_iff_right ?_
  convert R.lagrangian.zero_mem

end BordismB.MarkedSurface
