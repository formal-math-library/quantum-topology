/-
The hyperbolic structure that a homeomorphism pulls back from a complete hyperbolic structure.
-/
import Canon.Hyperbolic.Completion
import Canon.Lemmas.Checks.Hyperbolic.MetricCompleteness

/-!
# Pulling back a complete hyperbolic structure

Let `X` be the orbit space of hyperbolic 3-space by the group `Γ` of a complete hyperbolic structure
`S`. A homeomorphism `f` of `X` lifts to a homeomorphism `F` of hyperbolic 3-space. The structure
that `f` pulls back from `S` has the developing map `F`. It is complete, and `f` is an isometry from
`X` with this structure to `X` with the structure `S`.

## Main statements

* `ComparisonTheorems.CompleteEnd.exists_tendsto_of_isComplete`: the Cauchy sequences of a complete
  structure converge.
* `ComparisonTheorems.CompleteEnd.exists_forall_proj_eq`: homeomorphisms of `X` lift.
* `ComparisonTheorems.CompleteEnd.exists_dev_eq`: a lift is a developing map.
* `ComparisonTheorems.CompleteEnd.hyperbolicEDist_of_dev_eq`: the distance of the structure with this
  developing map.
-/

open Set Filter Topology unitInterval
open scoped ENNReal

noncomputable section

namespace ComparisonTheorems.CompleteEnd

open Hyperbolic

variable {X : Type*} [TopologicalSpace X]

/-- A Cauchy sequence for the distance of a complete hyperbolic structure converges. -/
theorem exists_tendsto_of_isComplete {E Γ : Type*} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
    {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} {P : DevelopingPair e} (hP : P.IsComplete)
    {u : ℕ → X}
    (hu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, P.hyperbolicEDist (u m) (u n) < ε) :
    ∃ x, Tendsto u atTop (𝓝 x) := by
  have : CompleteSpace P.manifoldStructure.Metrized :=
    (Checks.MetricCompleteness.isComplete_iff P).1 hP
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (β := ℕ)
    (EMetric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn => (P.pathEDist_manifoldStructure _ _).trans_lt (hN m hm n hn)⟩ :
      CauchySeq (α := P.manifoldStructure.Metrized) u)
  exact ⟨x, hx.trans_eq (P.manifoldStructure.nhds_metrized_eq x)⟩

variable (S : CompleteStructure X) {f : X ≃ₜ X}
  {F : Hyperbolic.UpperHalfSpace ≃ₜ Hyperbolic.UpperHalfSpace}

/-- A homeomorphism of the orbit space lifts to hyperbolic 3-space. -/
theorem exists_forall_proj_eq (f : X ≃ₜ X) :
    ∃ F : Hyperbolic.UpperHalfSpace ≃ₜ Hyperbolic.UpperHalfSpace,
      ∀ p, S.proj (F p) = f (S.proj p) := by
  have : LocallyPathConnectedSpace Hyperbolic.UpperHalfSpace :=
    UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨q, hq⟩ := S.proj_surj (f (S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)))
  obtain ⟨F, hF, -⟩ := (S.proj_isQuotientCoveringMap.homeomorph_comp f).isCoveringMap
    |>.exists_homeomorph_of_simplyConnected S.proj_isCoveringMap _ q hq.symm
  exact ⟨F, congrFun hF⟩

/-- A homeomorphism of hyperbolic 3-space that commutes with the group of a complete hyperbolic
structure induces a homeomorphism of the orbit space. -/
theorem exists_homeomorph_forall_proj_eq (hF : ∀ γ ∈ S.Γ, ∀ p, F (γ p) = γ (F p)) :
    ∃ f : X ≃ₜ X, ∀ p, S.proj (F p) = f (S.proj p) := by
  have key : ∀ G : Hyperbolic.UpperHalfSpace ≃ₜ Hyperbolic.UpperHalfSpace,
      (∀ γ ∈ S.Γ, ∀ p, G (γ p) = γ (G p)) →
        ∃ f : X → X, Continuous f ∧ ∀ p, S.proj (G p) = f (S.proj p) := fun G hG => by
    have h : ∀ p, S.proj (G p) = S.proj (G (Function.surjInv S.proj_surj (S.proj p))) := fun p => by
      obtain ⟨γ, hγ, h⟩ := S.proj_eq_iff_exists_mem.1 (Function.surjInv_eq S.proj_surj (S.proj p))
      exact ((S.proj_apply_of_mem hγ _).symm.trans
        (congrArg S.proj ((hG γ hγ _).symm.trans (congrArg G h)))).symm
    refine ⟨fun x => S.proj (G (Function.surjInv S.proj_surj x)), ?_, h⟩
    refine (S.proj_isOpenMap.isQuotientMap S.proj_continuous S.proj_surj).continuous_iff.2 ?_
    exact (S.proj_continuous.comp G.continuous).congr h
  obtain ⟨f, hf, hfF⟩ := key F hF
  obtain ⟨f', hf', hfF'⟩ := key F.symm fun γ hγ p => by
    rw [F.symm_apply_eq, hF γ hγ, F.apply_symm_apply]
  refine ⟨⟨⟨f, f', S.proj_surj.forall.2 fun p => ?_, S.proj_surj.forall.2 fun p => ?_⟩, hf, hf'⟩,
    hfF⟩
  · rw [← hfF, ← hfF', F.symm_apply_apply]
  · rw [← hfF', ← hfF, F.apply_symm_apply]

variable {S}

/-- A lift of a homeomorphism of the orbit space is equivariant for an endomorphism of the group. -/
theorem exists_forall_apply_eq (hF : ∀ p, S.proj (F p) = f (S.proj p)) :
    ∃ h : S.Γ →* S.Γ, ∀ (γ : S.Γ) p, F (γ • p) = h γ • F p := by
  have key : ∀ γ : S.Γ, ∃ δ : S.Γ, ∀ p, F (γ • p) = δ • F p := fun γ => by
    have hproj : ∀ (δ : S.Γ) p, S.proj (δ • p) = S.proj p := fun δ => S.proj_apply_of_mem δ.2
    set o : Hyperbolic.UpperHalfSpace := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
    obtain ⟨δ, hδ, h⟩ := S.proj_eq_iff_exists_mem.1
      ((hF o).trans ((congrArg f (hproj γ o)).symm.trans (hF (γ • o)).symm))
    refine ⟨⟨δ, hδ⟩, congrFun (S.proj_isCoveringMap.eq_of_comp_eq
      (F.continuous.comp γ.1.continuous) (δ.continuous.comp F.continuous) (funext fun p => ?_) o
      h.symm)⟩
    exact (hF _).trans ((congrArg f (hproj γ p)).trans
      ((hF p).symm.trans (hproj ⟨δ, hδ⟩ (F p)).symm))
  choose h hh using key
  have hfree : ∀ {δ δ' : S.Γ} {p}, δ • p = δ' • p → δ = δ' := fun {δ δ' p} e => by
    have : δ'⁻¹ * δ = 1 := Subtype.ext (S.free _ (δ'⁻¹ * δ).2 p (by
      show (δ'⁻¹ * δ) • p = p
      rw [mul_smul, e, inv_smul_smul]))
    exact (inv_mul_eq_one.1 this).symm
  refine ⟨⟨⟨h, ?_⟩, fun γ δ => ?_⟩, hh⟩
  · refine hfree (p := F (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)) ?_
    rw [← hh, one_smul, one_smul]
  · refine hfree (p := F (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)) ?_
    rw [← hh, mul_smul, mul_smul, hh, hh]

/-- A lift of a homeomorphism of the orbit space is the developing map of a hyperbolic structure. -/
theorem exists_dev_eq (hF : ∀ p, S.proj (F p) = f (S.proj p)) :
    ∃ P : DevelopingPair S.universalCovering.homeomorph, P.dev = F := by
  have := S.t2Space_and_secondCountableTopology.1
  have := S.t2Space_and_secondCountableTopology.2
  obtain ⟨h, hh⟩ := exists_forall_apply_eq hF
  exact ⟨DevelopingPair.ofDev S.homeomorph S.isQuotientCoveringMap_quotientMk inferInstance F
    (S.Γ.subtype.comp h) F.isLocalHomeomorph hh, rfl⟩

variable {P : DevelopingPair S.universalCovering.homeomorph}

/-- A structure whose developing map is a homeomorphism is complete. -/
theorem isComplete_of_dev_eq (hP : P.dev = F) : P.IsComplete := by
  unfold DevelopingPair.IsComplete
  rw [hP]
  exact F.isCoveringMap

/-- If the developing map lifts a homeomorphism of the orbit space, this homeomorphism is an
isometry onto the orbit space with its complete structure. -/
theorem hyperbolicEDist_of_dev_eq (hF : ∀ p, S.proj (F p) = f (S.proj p)) (hP : P.dev = F)
    (x y : X) : P.hyperbolicEDist x y = S.developingPair.hyperbolicEDist (f x) (f y) := by
  have hF' : ∀ p, S.proj (F.symm p) = f.symm (S.proj p) := fun p => by
    rw [f.eq_symm_apply, ← hF, F.apply_symm_apply]
  refine le_antisymm (le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => ?_)
    (le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => ?_)
  · refine iInf_le_of_le ((F.symm : C(_, _)).comp a) (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
    · exact (hF' _).trans (f.symm_apply_eq.2 h0)
    · exact (hF' _).trans (f.symm_apply_eq.2 h1)
    · have h : (fun t => P.dev (F.symm (a t))) = a := funext fun t => by
        rw [hP, F.apply_symm_apply]
      exact (congrArg (eVariationOn · univ) h).le
  · refine iInf_le_of_le ((F : C(_, _)).comp a) (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
    · exact (hF _).trans (congrArg f h0)
    · exact (hF _).trans (congrArg f h1)
    · have h : (fun t => F (a t)) = fun t => P.dev (a t) := by rw [hP]
      exact (congrArg (eVariationOn · univ) h).le

end ComparisonTheorems.CompleteEnd

end
