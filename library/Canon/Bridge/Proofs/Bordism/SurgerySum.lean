/-
Surgery inside one part of a disjoint union of surface bordisms of this library.
-/
import Canon.Bridge.Proofs.Bordism.SurgeryGluing
import Canon.CGP.DecoratedCobordism

/-!
# Surgery inside a part of a disjoint union

Surgery inside one of two bordisms of this library, read in the other part of the library, is surgery inside
every bordism equivalent to their disjoint union, by a map that is the surgery map on that part
and the identity on the other.

## Main results

* `BordismB.exists_toOther_of_isBordismEquiv`: an equivalence in the other part of the library.
* `BordismB.exists_isSurgeryAlong_sum`: surgery inside a disjoint union.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace BordismB

variable {S T S' T' : ClosedOrientedManifold 2}

/-- An equivalence of bordisms is one in the other part of the library. -/
theorem exists_toOther_of_isBordismEquiv {A B : BordismB S T}
    (ψ : A.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier) (hψ : CGP.IsBordismEquiv A B ψ) :
    ∃ Φ : A.toOther.carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ B.toOther.carrier,
      Canon.IsOrientationPreserving A.toOther.orientation B.toOther.orientation Φ ∧
      (∀ x, Φ ∘ A.toOther.inCollar =ᶠ[𝓝 (x, 0)] B.toOther.inCollar) ∧
      (∀ y, Φ ∘ A.toOther.outCollar =ᶠ[𝓝 (y, 0)] B.toOther.outCollar) ∧
      ∀ a, Φ (A.toOtherPoint a) = B.toOtherPoint (ψ a) := by
  obtain ⟨ho, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := hψ
  have hc : ∀ {X : Type} [TopologicalSpace X] (x : X) {r : ℝ}, 0 < r →
      ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)), p.swap.1.1 0 < r := fun x r hr =>
    (Canon.Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (by simpa using hr)
  refine ⟨(A.toOtherDiffeomorph.symm.trans ψ).trans B.toOtherDiffeomorph, fun a => ?_,
    fun x => ?_, fun y => ?_, fun a => rfl⟩
  · obtain ⟨a, rfl⟩ := A.toOtherPoint.surjective a
    exact IsGluing.preservesOrientationAt_toOtherPoint (ψ.mdifferentiable (by simp) a) (ho a)
  · filter_upwards [hc x hε] with p hp
    exact congrArg B.toOtherPoint (hin p.swap hp)
  · filter_upwards [hc y hδ] with p hp
    exact congrArg B.toOtherPoint (hout p.swap hp)

variable {ι : Type*}

/-- Surgery inside the first part of a disjoint union is surgery inside the union. -/
theorem exists_isSurgeryAlong_sum {W W' : BordismB S T} {U : BordismB S' T'}
    {X X' : BordismB (S.sum S') (T.sum T')}
    (f : (W.sum U).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.carrier)
    (hf : CGP.IsBordismEquiv (W.sum U) X f)
    (f' : (W'.sum U).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X'.carrier)
    (hf' : CGP.IsBordismEquiv (W'.sum U) X' f')
    {τ : ι → Circle × ℂ → W.toOther.carrier} {σ : ι → Circle × ℂ → W'.toOther.carrier}
    {ψ : W.toOther.carrier → W'.toOther.carrier}
    (h : W.toOther.IsSurgeryAlong W'.toOther τ σ ψ) :
    ∃ (σ' : ι → Circle × ℂ → X'.toOther.carrier) (ψ' : X.toOther.carrier → X'.toOther.carrier),
      X.toOther.IsSurgeryAlong X'.toOther
        (fun i p => X.toOtherPoint (f (Sum.inl (W.toOtherPoint.symm (τ i p))))) σ' ψ' ∧
      (∀ w, ψ' (X.toOtherPoint (f (Sum.inl (W.toOtherPoint.symm w)))) =
        X'.toOtherPoint (f' (Sum.inl (W'.toOtherPoint.symm (ψ w))))) ∧
      ∀ u, ψ' (X.toOtherPoint (f (Sum.inr u))) = X'.toOtherPoint (f' (Sum.inr u)) := by
  obtain ⟨F, hF, hFi, hFo, hFp⟩ := exists_toOther_of_isBordismEquiv f hf
  obtain ⟨F', hF', hFi', hFo', hFp'⟩ := exists_toOther_of_isBordismEquiv f' hf'
  -- the sum of the copies, with the ends of the copy of the sum
  let Φ := W.sumCopyDiffeomorph U
  let Φ' := W'.sumCopyDiffeomorph U
  let A := (W.sum U).toOther.mapDiffeomorph Φ (W.isOrientationPreserving_sumCopyDiffeomorph U)
  let A' := (W'.sum U).toOther.mapDiffeomorph Φ' (W'.isOrientationPreserving_sumCopyDiffeomorph U)
  have h₀ := h.sum_right (U := W.toOther.sum U.toOther) (V := U.toOther) (V' := U.toOther)
    (Diffeomorph.refl _ _ _) (fun p => Canon.preservesOrientationAt_id p)
    (fun _ => EventuallyEq.rfl)
    (fun _ => EventuallyEq.rfl) (Diffeomorph.refl _ _ _)
    (fun p => Canon.preservesOrientationAt_id p) (fun _ => EventuallyEq.rfl)
    fun _ => EventuallyEq.rfl
  have h₁ : A.IsSurgeryAlong A' (fun i p => Sum.inl (τ i p)) (fun i p => Sum.inl (σ i p))
      (Sum.map ψ id) := by
    refine ⟨h₀.gluing, h₀.range_subset, h₀.range_newTube_subset, fun x => ?_, fun y => ?_⟩
    · filter_upwards [h₀.comp_inCollar x] with p hp
      exact (congrArg (Sum.map ψ id) (W.sumCopyDiffeomorph_inCollar U p)).trans
        (hp.trans (W'.sumCopyDiffeomorph_inCollar U p).symm)
    · filter_upwards [h₀.comp_outCollar y] with p hp
      exact (congrArg (Sum.map ψ id) (W.sumCopyDiffeomorph_outCollar U p)).trans
        (hp.trans (W'.sumCopyDiffeomorph_outCollar U p).symm)
  -- read in the given bordisms
  have hΦ : Canon.IsOrientationPreserving A.orientation (W.sum U).toOther.orientation Φ.symm :=
    (W.isOrientationPreserving_sumCopyDiffeomorph U).symm_diffeomorph
  have hΦ' : Canon.IsOrientationPreserving A'.orientation (W'.sum U).toOther.orientation Φ'.symm :=
    (W'.isOrientationPreserving_sumCopyDiffeomorph U).symm_diffeomorph
  have h₂ := (h₁.map Φ.symm Φ'.symm hΦ hΦ'
    (fun _ => Eventually.of_forall fun _ => Φ.symm_apply_apply _)
    (fun _ => Eventually.of_forall fun _ => Φ.symm_apply_apply _)
    (fun _ => Eventually.of_forall fun _ => Φ'.symm_apply_apply _)
    (fun _ => Eventually.of_forall fun _ => Φ'.symm_apply_apply _)).map F F' hF hF' hFi hFo hFi'
      hFo'
  have hl : ∀ w, Φ.symm (Sum.inl w) = (W.sum U).toOtherPoint (Sum.inl (W.toOtherPoint.symm w)) :=
    fun w => rfl
  have hr : ∀ w, Φ.symm (Sum.inr w) = (W.sum U).toOtherPoint (Sum.inr (U.toOtherPoint.symm w)) :=
    fun w => rfl
  have hl' : ∀ w, Φ'.symm (Sum.inl w) =
      (W'.sum U).toOtherPoint (Sum.inl (W'.toOtherPoint.symm w)) := fun w => rfl
  have hr' : ∀ w, Φ'.symm (Sum.inr w) =
      (W'.sum U).toOtherPoint (Sum.inr (U.toOtherPoint.symm w)) := fun w => rfl
  have hτ : (fun i => F ∘ fun p => Φ.symm (Sum.inl (τ i p))) =
      fun i p => X.toOtherPoint (f (Sum.inl (W.toOtherPoint.symm (τ i p)))) :=
    funext fun i => funext fun p => (congrArg F (hl _)).trans (hFp _)
  have hF₁ : ∀ a, F.symm (X.toOtherPoint (f a)) = (W.sum U).toOtherPoint a := fun a =>
    F.injective ((F.apply_symm_apply _).trans (hFp a).symm)
  refine ⟨_, _, hτ ▸ h₂, fun w => ?_, fun u => ?_⟩
  · show F' (Φ'.symm (Sum.map ψ id (Φ (F.symm _)))) = _
    exact (congrArg (fun x => F' (Φ'.symm (Sum.map ψ id (Φ x))))
      ((hF₁ _).trans (hl w).symm)).trans
      ((congrArg (fun x => F' (Φ'.symm (Sum.map ψ id x))) (Φ.apply_symm_apply _)).trans
        ((congrArg F' (hl' _)).trans (hFp' _)))
  · show F' (Φ'.symm (Sum.map ψ id (Φ (F.symm _)))) = _
    exact (congrArg (fun x => F' (Φ'.symm (Sum.map ψ id (Φ x))))
      ((hF₁ _).trans (hr (U.toOtherPoint u)).symm)).trans
      ((congrArg (fun x => F' (Φ'.symm (Sum.map ψ id x))) (Φ.apply_symm_apply _)).trans
        ((congrArg F' (hr' _)).trans (hFp' _)))

end BordismB

end
