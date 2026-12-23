/-
The mapping cylinder of a composite diffeomorphism of bordisms as a vertical gluing.
-/
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderGluing

/-!
# Mapping cylinders of composite diffeomorphisms

For diffeomorphisms of bordisms `φ : S ≃ T` and `χ : T ≃ U` which agree with the collars of the
two ends near the boundary, the mapping cylinder of the composite `χ ∘ φ` is a vertical gluing
of the mapping cylinder of `φ` and the mapping cylinder of `χ`.  All three live on cylinders:
the first copy `[0, 1] × S` is stacked below the second copy `[0, 1] × T`, which is read in
`[0, 1] × S` through `φ⁻¹`.

## Main results

* `Unoriented.BordismB.TwoBordism.isVGluing_mappingCylinder_stack`: the maps
  `(u, p) ↦ (stackLower σ u, p)` and `(u, q) ↦ (stackUpper β u, φ⁻¹ q)` present the mapping
  cylinder of `χ ∘ φ` as a vertical gluing of the mapping cylinders of `φ` and `χ`.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function Manifold _root_.BordismB

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T U : BordismB M N} {σ β : ℝ → ℝ}

/-- The mapping cylinder of a composite is a vertical gluing of the mapping cylinders: for
diffeomorphisms `φ : S ≃ T` and `χ : T ≃ U` agreeing with the collars of the two ends near the
boundary, a collar shift `σ` and a cylinder reparametrisation `β`, the maps
`(u, p) ↦ (stackLower σ u, p)` of `[0, 1] × S` and `(u, q) ↦ (stackUpper β u, φ⁻¹ q)` of
`[0, 1] × T` present the mapping cylinder of `χ ∘ φ` as a vertical gluing of the mapping
cylinder of `φ` and the mapping cylinder of `χ`, with sides glued by `stackLower σ` and
`stackUpper β`. -/
theorem isVGluing_mappingCylinder_stack
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S.inCollar p) = T.inCollar p)
    (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S.outCollar p) = T.outCollar p)
    (χ : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ U.carrier)
    (hχin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      χ (T.inCollar p) = U.inCollar p)
    (hχout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      χ (T.outCollar p) = U.outCollar p)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      (φ.trans χ) (S.inCollar p) = U.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      (φ.trans χ) (S.outCollar p) = U.outCollar p)
    (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β) :
    IsVGluing (stackLower σ) (stackUpper β) (mappingCylinder φ hφin hφout)
      (mappingCylinder χ hχin hχout) (mappingCylinder (φ.trans χ) hin hout)
      (Prod.map (stackLower σ) id) (Prod.map (stackUpper β) φ.symm) := by
  -- the diffeomorphism `(u, q) ↦ (u, φ⁻¹ q)` from `[0, 1] × T` to `[0, 1] × S`
  let E : (Icc (0 : ℝ) 1 × T.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (Icc (0 : ℝ) 1 × S.carrier) :=
    (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr φ.symm
  have hj₂ : (Prod.map (stackUpper β) φ.symm : Icc (0 : ℝ) 1 × T.carrier →
      Icc (0 : ℝ) 1 × S.carrier) = (Prod.map (stackUpper β) id :
        Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier) ∘ E := rfl
  obtain ⟨ε₁, hε₁, hφin'⟩ := hφin
  obtain ⟨ε₂, hε₂, hφout'⟩ := hφout
  refine ⟨⟨continuous_prodMap_stackLower (𝓡∂ (m + 1)) hσ, ?_⟩,
    ⟨injective_prodMap_stackLower hσ, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_,
    ⟨1, one_pos, fun p _ => prodMap_stackLower_cylinderInCollar σ p⟩,
    ⟨1 / 14, by norm_num, fun p hp => ?_⟩,
    isGluing_cylinder_stack M hσ hβ, isGluing_cylinder_stack N hσ hβ,
    min ε₁ ε₂, lt_min hε₁ hε₂, fun p _ => prodMap_cylinder_inCollar S (stackLower σ) p,
    fun p hp => ?_, fun p _ => prodMap_cylinder_outCollar S (stackLower σ) p, fun p hp => ?_⟩
  · rw [hj₂]
    exact (continuous_prodMap_stackUpper hβ).comp E.continuous
  · rw [hj₂]
    exact (injective_prodMap_stackUpper hβ).comp E.injective
  · rw [hj₂]
    exact (congrArg (range (Prod.map (stackLower σ) id : Icc (0 : ℝ) 1 × S.carrier →
      Icc (0 : ℝ) 1 × S.carrier) ∪ ·) (E.surjective.range_comp _)).trans
        (range_prodMap_stackLower_union hσ hβ)
  · intro w₁ w₂
    rw [hj₂]
    constructor
    · intro h
      obtain ⟨x, h1, h2⟩ := (prodMap_stackLower_eq_prodMap_stackUpper_iff hσ hβ _ _).1 h
      refine ⟨φ x, ?_, E.injective ?_⟩
      · exact h1.trans (congrArg (fun q => cylinderOutCollar S.carrier (halfLineMk 0, q))
          (φ.symm_apply_apply x).symm)
      · exact h2.trans (congrArg (fun q => cylinderInCollar S.carrier (halfLineMk 0, q))
          (φ.symm_apply_apply x).symm)
    · rintro ⟨q, rfl, rfl⟩
      exact (prodMap_stackLower_eq_prodMap_stackUpper_iff hσ hβ _ _).2 ⟨φ.symm q, rfl, rfl⟩
  · intro w hw
    refine isLocalDiffeomorphAt_prodMap_stackLower (𝓡∂ (m + 1)) hσ ?_
    rwa [← image_collar_comp (c := cylinderOutCollar S.carrier) φ.symm.toEquiv]
  · intro w hw
    refine (E.isLocalDiffeomorphAt_comp_diffeomorph_iff (J := (𝓡∂ 1).prod (𝓡∂ (m + 1)))
      (f := (Prod.map (stackUpper β) id : Icc (0 : ℝ) 1 × S.carrier →
        Icc (0 : ℝ) 1 × S.carrier)) (x := w)).2
      (isLocalDiffeomorphAt_prodMap_stackUpper (𝓡∂ (m + 1)) hβ ?_)
    rintro ⟨p, hp, hpw⟩
    exact hw ⟨(p.1, φ p.2), hp, E.injective ((Prod.ext rfl (φ.symm_apply_apply p.2) :
      E (cylinderInCollar T.carrier (p.1, φ p.2)) = cylinderInCollar S.carrier p).trans hpw)⟩
  · intro q
    exact (Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr φ.symm) (J := (𝓡∂ 1).prod (𝓡∂ (m + 1)))
      (f := fun p : ℝ × S.carrier => if p.1 ≤ 0 then
          (Prod.map (stackLower σ) id (cylinderOutCollar S.carrier (halfLineMk (-p.1), p.2)) :
            Icc (0 : ℝ) 1 × S.carrier)
        else Prod.map (stackUpper β) id (cylinderInCollar S.carrier (halfLineMk p.1, p.2)))
      (x := ((0 : ℝ), q))).2 (isLocalDiffeomorphAt_stackBicollar (𝓡∂ (m + 1)) hσ hβ (φ.symm q))
  · exact prodMap_stackUpper_cylinderOutCollar hβ (p.1, φ.symm (χ.symm p.2)) hp.le
  · have h := hφin' (p.1, (cylinderDiffeomorph M p.2).2) (lt_of_lt_of_le hp (min_le_left _ _))
    have h1 : (Prod.map (stackUpper β) φ.symm ((cylinder T).inCollar p) :
        Icc (0 : ℝ) 1 × S.carrier) = Prod.map (stackUpper β) id ((cylinder S).inCollar p) :=
      Prod.ext rfl ((congrArg φ.symm h.symm).trans (φ.symm_apply_apply _))
    exact h1.trans (prodMap_cylinder_inCollar S (stackUpper β) p)
  · have h := hφout' (p.1, (cylinderDiffeomorph N p.2).2) (lt_of_lt_of_le hp (min_le_right _ _))
    have h1 : (Prod.map (stackUpper β) φ.symm ((cylinder T).outCollar p) :
        Icc (0 : ℝ) 1 × S.carrier) = Prod.map (stackUpper β) id ((cylinder S).outCollar p) :=
      Prod.ext rfl ((congrArg φ.symm h.symm).trans (φ.symm_apply_apply _))
    exact h1.trans (prodMap_cylinder_outCollar S (stackUpper β) p)

end TwoBordism

end BordismB

end

end Unoriented
