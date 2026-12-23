/-
Values of chains with the same class at one point.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.LocalClass
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Separation
import Canon.Lemmas.ExtendedBloch.CuspDegree
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Values at a point

A linear map of relative chains that kills boundaries and the chains in the ends takes one value
on two cycles of the completed space whose images in the compactification have one class at a
point outside the ends.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.value_eq_of_relativeClass_eq`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree Filter CuspChains
  SingularSubdivision
  Finsupp
open scoped MatrixGroups

namespace Hyperbolic.CompleteStructure.IsCuspCoordinates

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- Every point of the manifold has a chart in the open half-space. -/
theorem exists_halfSpace_chart (S : CompleteStructure X) (x : X) :
    ∃ (U : Set X) (φ : U → EuclideanHalfSpace 3),
      IsOpen U ∧ x ∈ U ∧ IsOpenEmbedding φ ∧ ∀ u, 0 < (φ u).1 0 := by
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨e, hp, he⟩ := S.proj_isCoveringMap.isLocalHomeomorph p
  let ι : UpperHalfSpace → EuclideanHalfSpace 3 := fun q =>
    ⟨!₂[q.coordinates 2, q.coordinates 1, q.coordinates 0], by
      simpa [UpperHalfSpace.coordinates] using q.t_pos.le⟩
  have hι : IsOpenEmbedding ι := by
    let τ : E3 ≃ₜ E3 :=
      { toFun := fun v : E3 => !₂[v 2, v 1, v 0]
        invFun := fun v : E3 => !₂[v 2, v 1, v 0]
        left_inv := fun v => by ext k; fin_cases k <;> simp
        right_inv := fun v => by ext k; fin_cases k <;> simp
        continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
          fin_cases k <;> simp <;> fun_prop)
        continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
          fin_cases k <;> simp <;> fun_prop) }
    have hc : IsOpenEmbedding fun q => (ι q).1 := τ.isOpenEmbedding.comp isOpenEmbedding_coordinates
    refine .of_continuous_injective_isOpenMap (hc.continuous.subtype_mk _)
      (fun q q' hqq => hc.injective (congrArg Subtype.val hqq)) fun O hO => ?_
    refine isOpen_induced_iff.2 ⟨_, hc.isOpenMap O hO, ?_⟩
    exact Set.ext fun w => ⟨fun ⟨q, hq, hqw⟩ => ⟨q, hq, Subtype.ext hqw⟩,
      fun ⟨q, hq, hqw⟩ => ⟨q, hq, congrArg Subtype.val hqw⟩⟩
  refine ⟨e.target, fun u => ι (e.symm u), e.open_target, he ▸ e.map_source hp,
    hι.comp e.symm.isOpenEmbedding_restrict, fun u => ?_⟩
  simpa [ι, UpperHalfSpace.coordinates] using (e.symm (u : X)).t_pos

/-- **Cycles with one class at a point have one value.** -/
theorem value_eq_of_relativeClass_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {A : Type*} [AddCommGroup A] (W : SChain X 3 →ₗ[ℤ] A) :
    letI := cuspAction hΓ
    (∀ e : SChain X 3, (∀ τ ∈ e.support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      W e = 0) →
    (∀ c : SChain X 4, W (sbdry X 3 c) = 0) →
    ∀ c c' : SChain (h.ballSystem hΓ).Hat 3,
      mapDomain (Quotient.mk'' : C(Splx 2, (h.ballSystem hΓ).Hat) →
        MulAction.orbitRel.Quotient S.Γ C(Splx 2, (h.ballSystem hΓ).Hat))
          (sbdry (h.ballSystem hΓ).Hat 2 c) = 0 →
      mapDomain (Quotient.mk'' : C(Splx 2, (h.ballSystem hΓ).Hat) →
        MulAction.orbitRel.Quotient S.Γ C(Splx 2, (h.ballSystem hΓ).Hat))
          (sbdry (h.ballSystem hΓ).Hat 2 c') = 0 →
      ∀ {p : UpperHalfSpace}, S.proj p ∉ (h.ballSystem hΓ).ends (projMap S) →
      let y := CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) p)
      (∀ τ ∈ (sbdry _ 2 (push (h.hatProj hΓ) 3 c)).support, range τ ⊆ ({y}ᶜ : Set _)) →
      (∀ τ ∈ (sbdry _ 2 (push (h.hatProj hΓ) 3 c')).support, range τ ⊆ ({y}ᶜ : Set _)) →
      relativeClass ({y}ᶜ : Set _) (push (h.hatProj hΓ) 3 c) =
        relativeClass ({y}ᶜ : Set _) (push (h.hatProj hΓ) 3 c') →
      W ((h.ballSystem hΓ).project (projMap S) 3 ((h.ballSystem hΓ).toRelative 3 c)) =
        W ((h.ballSystem hΓ).project (projMap S) 3 ((h.ballSystem hΓ).toRelative 3 c')) := by
  let _ := cuspAction hΓ
  intro hWe hWb c c' hcyc hcyc' p hpe y hb hb' hcl
  have := h.t2Space_cuspCompactification hΓ
  have : T2Space X := S.t2Space_quotient
  have hdiff : relativeClass ({y}ᶜ : Set _)
      (push (h.hatProj hΓ) 3 c - push (h.hatProj hΓ) 3 c') = 0 := by
    rw [relativeClass_sub _ _ hb hb', hcl, sub_self]
  obtain ⟨b, e, hbe, he⟩ := (relativeClass_eq_zero_iff _ (fun τ hτ => by
    classical
    rw [map_sub] at hτ
    rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h' | h'
    · exact hb τ h'
    · exact hb' τ h')).1 hdiff
  refine (h.ballSystem hΓ).value_eq_of_local (projMap S) (h.hatProj hΓ)
    (j := S.toCompactification) hWe hWb
    (fun x z => S.proj_eq_iff_exists_apply_eq.trans ⟨fun ⟨γ, hγ, e⟩ => ⟨⟨γ⁻¹, S.Γ.inv_mem hγ⟩,
      e ▸ γ.symm_apply_apply z⟩, fun ⟨γ, e⟩ => ⟨γ.1⁻¹, S.Γ.inv_mem γ.2,
        e ▸ γ.1.symm_apply_apply x⟩⟩)
    (h.hatProj_smul hΓ) (S.isOpenEmbedding_toCompactification hΓ)
    (fun x => (S.toCompactification_proj x).symm) (fun q => S.mk_ofCusp_notMem_range q) hpe
    (fun z hz hloc => exists_eq_sbdry_add_of_local (exists_halfSpace_chart S)
      (h.isCompact_compl_ends hΓ) (h.isPreconnected_compl_ends hΓ) hpe z hz hloc)
    c c' hcyc hcyc' b e (fun τ hτ hmem => he τ hτ ?_ rfl) hbe
  rw [show y = S.toCompactification (projMap S p) from (S.toCompactification_proj p).symm]
  exact hmem

end Hyperbolic.CompleteStructure.IsCuspCoordinates

end
