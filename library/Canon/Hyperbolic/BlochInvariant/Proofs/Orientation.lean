/-
Orientation-preserving homeomorphisms give conjugations by Möbius transformations.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.EquivariantDegree
import Canon.Lemmas.Hyperbolic.IsometryClassification

/-!
# The isometry of an orientation-preserving homeomorphism

An isometry that conjugates a group as an orientation-preserving homeomorphism does differs from
this homeomorphism by one commuting with the group, of degree one, so its degree is one, and it is
the isometry of a Möbius transformation.

## Main results

* `Hyperbolic.carries_reflection`: the reflection has degree `-1`.
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_moebius_eq`
-/

noncomputable section

open Set Topology TopManifold FiniteTypeFoundations.LocalDegree Filter
open scoped MatrixGroups

namespace Hyperbolic

/-- The reflection of hyperbolic space has degree `-1`. -/
theorem carries_reflection (p : UpperHalfSpace) :
    Carries stdClass ((-1 : ℤ) • stdClass) (coordMap reflection) p.coordinates := by
  let τ : E3 ≃ₜ E3 :=
    { toFun := fun v : E3 => !₂[v 1, v 0, v 2]
      invFun := fun v : E3 => !₂[v 1, v 0, v 2]
      left_inv := fun v => by ext k; fin_cases k <;> simp
      right_inv := fun v => by ext k; fin_cases k <;> simp
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
        fin_cases k <;> simp <;> fun_prop)
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
        fin_cases k <;> simp <;> fun_prop) }
  refine (carries_of_semiconj_reflect (s := fun v : E3 => !₂[v 0, -(v 1), v 2]) τ (fun w => ?_)
    p.coordinates).congr ?_
  · ext k
    fin_cases k <;>
      simp [τ, DoubleModels.reflect_apply_zero, DoubleModels.reflect_apply_of_ne]
  · filter_upwards [isOpenEmbedding_coordinates.isOpen_range.mem_nhds ⟨p, rfl⟩]
    rintro _ ⟨q, rfl⟩
    rw [coordMap_apply]
    ext k
    fin_cases k <;>
      simp [UpperHalfSpace.coordinates, reflection]

namespace CompleteStructure.IsCuspCoordinates

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The isometry of an orientation-preserving homeomorphism is a Möbius transformation.** -/
theorem exists_moebius_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D : AdmissibleData S.Γ) (F : UpperHalfSpace ≃ₜ UpperHalfSpace)
    (φ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hF : ∀ γ ∈ S.Γ, ∀ x, F (γ x) = φ (γ (φ.symm (F x))))
    (hpres : PreservesStandardOrientation (coordMap F) (range UpperHalfSpace.coordinates)) :
    ∃ A : SL(2, ℂ), φ = moebius A := by
  obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection φ
  · exact ⟨A, hA⟩
  exfalso
  set G := F.trans φ.toHomeomorph.symm
  have hG : ∀ γ ∈ S.Γ, ∀ x, G (γ x) = γ (G x) := fun γ hγ x => by
    show φ.symm (F (γ x)) = γ (φ.symm (F x))
    rw [hF γ hγ, IsometryEquiv.symm_apply_apply]
  let p : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  have h1 := h.carries_of_equivariant hΓ D G hG p
  obtain ⟨hc, hi⟩ := continuousOn_injOn_coordMap F.continuous F.injective
  have h2 := (preservesStandardOrientation_iff isOpenEmbedding_coordinates.isOpen_range hc hi).1
    hpres _ ⟨p, rfl⟩
  have hrm : Carries stdClass ((-1 : ℤ) • stdClass) (coordMap φ) (G p).coordinates := by
    have hm := carries_comp_degree (b := 1) (carries_reflection (G p))
      (g := coordMap (moebius A))
      (by rw [one_smul, coordMap_apply]; exact carries_moebius A _)
    rw [mul_one] at hm
    refine hm.congr ((coordMap_comp_eventuallyEq _ _ _).trans (Eventually.of_forall fun v => ?_))
    rw [hA]
    rfl
  have h3 := carries_comp_degree (a := 1) (f := coordMap G) (g := coordMap φ)
    (x := p.coordinates) (b := -1) (by rwa [one_smul]) (by rwa [coordMap_apply])
  rw [one_mul] at h3
  have h4 : Carries stdClass ((-1 : ℤ) • stdClass) (coordMap F) p.coordinates := by
    refine h3.congr ((coordMap_comp_eventuallyEq _ _ _).trans (Eventually.of_forall fun v => ?_))
    rw [show (φ : UpperHalfSpace → UpperHalfSpace) ∘ G = F from
      funext fun x => φ.apply_symm_apply (F x)]
  exact absurd (degree_unique (.inl rfl) (.inr rfl) (by rwa [one_smul]) h4) (by norm_num)

end CompleteStructure.IsCuspCoordinates

end Hyperbolic
