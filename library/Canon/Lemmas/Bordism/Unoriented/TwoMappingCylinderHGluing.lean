/-
The mapping cylinder of a glued diffeomorphism of bordisms as a horizontal gluing.
-/
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Lemmas.Bordism.Unoriented.GluingCongr
import Canon.Lemmas.Bordism.Unoriented.GluingUnique
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderGluing

/-!
# Mapping cylinders of glued diffeomorphisms

Let `A` be a gluing of the bordisms `S` and `S'`, and `B` a gluing of `T` and `T'`.
Diffeomorphisms of bordisms `φ : S ≃ T` and `φ' : S' ≃ T'` which agree with the collars of the
ends near the boundary glue to a diffeomorphism `ψ : A ≃ B`
(`Unoriented.BordismB.IsGluing.exists_diffeomorph`), and the mapping cylinder of `ψ` is a
horizontal gluing of the mapping cylinders of `φ` and `φ'`
(`Unoriented.BordismB.TwoBordism.isHGluing_mappingCylinder`).
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function Manifold _root_.BordismB

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedManifold m} {S T : BordismB M N} {S' T' : BordismB N P}
  {A B : BordismB M P} {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}
  {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}

/-- Diffeomorphisms of the pieces glue to a diffeomorphism of the gluings: for a gluing `A` of
`S` and `S'`, a gluing `B` of `T` and `T'`, and diffeomorphisms `φ : S ≃ T` and `φ' : S' ≃ T'`
which agree with the collars of the ends near the boundary, there is a diffeomorphism
`ψ : A ≃ B`, agreeing with the collars of the ends near the boundary, which is `φ` on `S` and
`φ'` on `S'`. -/
theorem IsGluing.exists_diffeomorph (h : IsGluing S S' A a₁ a₂) (h' : IsGluing T T' B b₁ b₂)
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S.inCollar p) = T.inCollar p)
    (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S.outCollar p) = T.outCollar p)
    (φ' : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hφ'in : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ' (S'.inCollar p) = T'.inCollar p)
    (hφ'out : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      φ' (S'.outCollar p) = T'.outCollar p) :
    ∃ ψ : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier,
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        ψ (A.inCollar p) = B.inCollar p) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
        ψ (A.outCollar p) = B.outCollar p) ∧
      (∀ p, ψ (a₁ p) = b₁ (φ p)) ∧ ∀ p, ψ (a₂ p) = b₂ (φ' p) := by
  -- `B` is a gluing of `S` and `S'` as well, through `φ` and `φ'`
  have hφin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ.symm (T.inCollar p) = S.inCollar p := by
    obtain ⟨ε, hε, hc⟩ := hφin
    exact ⟨ε, hε, fun p hp => by rw [← hc p hp, φ.symm_apply_apply]⟩
  have hφout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ.symm (T.outCollar p) = S.outCollar p := by
    obtain ⟨ε, hε, hc⟩ := hφout
    exact ⟨ε, hε, fun p hp => by rw [← hc p hp, φ.symm_apply_apply]⟩
  have hφ'in' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ'.symm (T'.inCollar p) = S'.inCollar p := by
    obtain ⟨ε, hε, hc⟩ := hφ'in
    exact ⟨ε, hε, fun p hp => by rw [← hc p hp, φ'.symm_apply_apply]⟩
  have hφ'out' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      φ'.symm (T'.outCollar p) = S'.outCollar p := by
    obtain ⟨ε, hε, hc⟩ := hφ'out
    exact ⟨ε, hε, fun p hp => by rw [← hc p hp, φ'.symm_apply_apply]⟩
  have h'' : IsGluing S S' B (b₁ ∘ φ) (b₂ ∘ φ') :=
    h'.of_equiv_source φ.symm hφin' hφout' φ'.symm hφ'in' hφ'out'
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h.exists_comparison h''
  have hloc := h.isLocalDiffeomorph_comparison h'' hψ₁ hψ₂
  have hbij := h.bijective_comparison h'' hψ₁ hψ₂
  refine ⟨hloc.diffeomorphOfBijective hbij, ?_, ?_, hψ₁, hψ₂⟩
  · obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
    obtain ⟨ε', hε', hc'⟩ := h''.exists_inCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    change ψ (A.inCollar p) = B.inCollar p
    rw [← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₁,
      hc' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    obtain ⟨ε', hε', hc'⟩ := h''.exists_outCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    change ψ (A.outCollar p) = B.outCollar p
    rw [← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₂,
      hc' p (lt_of_lt_of_le hp (min_le_right _ _))]

namespace TwoBordism

/-- The mapping cylinder of a glued diffeomorphism is a horizontal gluing of the mapping
cylinders: for a gluing `A` of `S` and `S'`, a gluing `B` of `T` and `T'`, and diffeomorphisms
`φ : S ≃ T`, `φ' : S' ≃ T'` and `ψ : A ≃ B` agreeing with the collars of the ends near the
boundary, where `ψ` is `φ` on `S` and `φ'` on `S'`, the maps `(u, p) ↦ (u, a₁ p)` and
`(u, p') ↦ (u, a₂ p')` present the mapping cylinder of `ψ` as a horizontal gluing of the mapping
cylinders of `φ` and `φ'`. -/
theorem isHGluing_mappingCylinder (h : IsGluing S S' A a₁ a₂) (h' : IsGluing T T' B b₁ b₂)
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S.inCollar p) = T.inCollar p)
    (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S.outCollar p) = T.outCollar p)
    (φ' : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hφ'in : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ' (S'.inCollar p) = T'.inCollar p)
    (hφ'out : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      φ' (S'.outCollar p) = T'.outCollar p)
    (ψ : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier)
    (hψin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (A.inCollar p) = B.inCollar p)
    (hψout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      ψ (A.outCollar p) = B.outCollar p)
    (h₁ : ∀ p, ψ (a₁ p) = b₁ (φ p)) (h₂ : ∀ p, ψ (a₂ p) = b₂ (φ' p)) :
    IsHGluing (mappingCylinder φ hφin hφout) (mappingCylinder φ' hφ'in hφ'out)
      (mappingCylinder ψ hψin hψout) a₁ a₂ b₁ b₂ (Prod.map id a₁) (Prod.map id a₂) := by
  have e₁ : ∀ q, a₁ (φ.symm q) = ψ.symm (b₁ q) := fun q => by
    rw [← ψ.symm_apply_apply (a₁ (φ.symm q)), h₁, φ.apply_symm_apply]
  have e₂ : ∀ q, a₂ (φ'.symm q) = ψ.symm (b₂ q) := fun q => by
    rw [← ψ.symm_apply_apply (a₂ (φ'.symm q)), h₂, φ'.apply_symm_apply]
  exact ⟨⟨h, h'⟩,
    ⟨continuous_id.prodMap h.continuous_left, continuous_id.prodMap h.continuous_right⟩,
    ⟨injective_id.prodMap h.injective_left, injective_id.prodMap h.injective_right⟩,
    ⟨range_prodMap_union_of_isGluing h, prodMap_eq_prodMap_iff_of_isGluing h⟩,
    isLocalDiffeomorphAt_prodMap_left_of_isGluing h,
    isLocalDiffeomorphAt_prodMap_right_of_isGluing h,
    isLocalDiffeomorphAt_bicollar_prodMap_of_isGluing h,
    ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl,
      fun p _ => congrArg (fun q => (cylinder A).targetCollar (p.1, q)) (e₁ p.2),
      fun p _ => congrArg (fun q => (cylinder A).targetCollar (p.1, q)) (e₂ p.2)⟩,
    exists_prodMap_inCollar_of_isGluing h, exists_prodMap_outCollar_of_isGluing h⟩

end TwoBordism

end BordismB

end

end Unoriented
