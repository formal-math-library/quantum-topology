/-
Surgery restricted to a part of a closed bordism.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Bordism.PieceInverse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryPieces
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation

/-!
# Surgery restricted to a part

Surgery in a bordism between empty surfaces restricts to a part that holds the tubes and the part
of the surgered bordism onto which the gluing map carries the first.

## Main results

* `Canon.Bordism.IsSurgeryAlong.exists_part`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism.IsSurgeryAlong

variable {X Y : ClosedOrientedManifold 2} [IsEmpty X.carrier] [IsEmpty Y.carrier]
  {B B' A A' : Bordism X Y} {ι : Type*} {τ : ι → Circle × ℂ → B.carrier}
  {σ : ι → Circle × ℂ → B'.carrier} {ψ : B.carrier → B'.carrier}
  {e : A.carrier → B.carrier} {e' : A'.carrier → B'.carrier}

omit [IsEmpty X.carrier] [IsEmpty Y.carrier] in
/-- The inverse of a part is a local diffeomorphism that preserves orientations. -/
private theorem invFun_spec [Nonempty A.carrier] (hi : Injective e)
    (hd : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ e)
    (ho : IsOrientationPreserving A.orientation B.orientation e) {w : B.carrier}
    (hw : w ∈ range e) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (invFun e) w ∧
      PreservesOrientationAt B.orientation A.orientation (invFun e) w := by
  obtain ⟨z, rfl⟩ := hw
  have he : invFun e ∘ e =ᶠ[𝓝 z] id :=
    Eventually.of_forall fun u => leftInverse_invFun hi u
  have h := (hd z).of_comp_right
    (((Diffeomorph.refl (collarModel 2) A.carrier ∞).isLocalDiffeomorph z).congr_of_eventuallyEq he)
  exact ⟨h, PreservesOrientationAt.of_comp_right (ho z) ((preservesOrientationAt_id z).congr he)
    (h.mdifferentiableAt (by simp)) ((hd z).mdifferentiableAt (by simp))⟩

/-- **Surgery restricted to a part.** -/
theorem exists_part (h : B.IsSurgeryAlong B' τ σ ψ) [Nonempty A.carrier] [Nonempty A'.carrier]
    (hd : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ e) (hi : Injective e)
    (ho : IsOrientationPreserving A.orientation B.orientation e)
    (hd' : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ e') (hi' : Injective e')
    (ho' : IsOrientationPreserving A'.orientation B'.orientation e')
    (hτ : ∀ i, range (τ i) ⊆ range e) (hσ : ∀ i, range (σ i) ⊆ range e')
    (himg : ψ '' (range e ∩ coresExterior τ) = range e' ∩ coresExterior σ) :
    ∃ (τ₀ : ι → Circle × ℂ → A.carrier) (σ₀ : ι → Circle × ℂ → A'.carrier)
      (ψ₀ : A.carrier → A'.carrier),
      A.IsSurgeryAlong A' τ₀ σ₀ ψ₀ ∧ (∀ i p, e (τ₀ i p) = τ i p) ∧
      (∀ i p, e' (σ₀ i p) = σ i p) ∧
      ∀ a, e a ∈ coresExterior τ → e' (ψ₀ a) = ψ (e a) := by
  have hg := h.gluing
  let τ₀ : ι → Circle × ℂ → A.carrier := fun i => invFun e ∘ τ i
  let σ₀ : ι → Circle × ℂ → A'.carrier := fun i => invFun e' ∘ σ i
  let ψ₀ : A.carrier → A'.carrier := fun a => invFun e' (ψ (e a))
  have eτ : ∀ i p, e (τ₀ i p) = τ i p := fun i p => invFun_eq (hτ i (mem_range_self p))
  have eσ : ∀ i p, e' (σ₀ i p) = σ i p := fun i p => invFun_eq (hσ i (mem_range_self p))
  have hmem : ∀ {a}, e a ∈ coresExterior τ → ψ (e a) ∈ range e' := fun {a} ha =>
    (himg.le ⟨e a, ⟨mem_range_self a, ha⟩, rfl⟩).1
  have eψ : ∀ a, e a ∈ coresExterior τ → e' (ψ₀ a) = ψ (e a) := fun a ha => invFun_eq (hmem ha)
  have hext : ∀ a, a ∈ coresExterior τ₀ ↔ e a ∈ coresExterior τ := fun a => by
    refine not_congr ⟨fun hm => ?_, fun hm => ?_⟩ <;> obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
    · exact mem_iUnion.2 ⟨i, c, (eτ i (c, 0)).symm.trans (congrArg e hc)⟩
    · exact mem_iUnion.2 ⟨i, c, hi ((eτ i (c, 0)).trans hc)⟩
  have hext' : ∀ b, b ∈ coresExterior σ₀ ↔ e' b ∈ coresExterior σ := fun b => by
    refine not_congr ⟨fun hm => ?_, fun hm => ?_⟩ <;> obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
    · exact mem_iUnion.2 ⟨i, c, (eσ i (c, 0)).symm.trans (congrArg e' hc)⟩
    · exact mem_iUnion.2 ⟨i, c, hi' ((eσ i (c, 0)).trans hc)⟩
  have hmaps : ∀ a, e a ∈ coresExterior τ →
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ ψ₀ a ∧
        PreservesOrientationAt A.orientation A'.orientation ψ₀ a := fun a ha => by
    obtain ⟨hl, hp⟩ := invFun_spec hi' hd' ho' (hmem ha)
    have hψ := h.isLocalDiffeomorphAt ha
    have h₁ : IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (ψ ∘ e) a :=
      (hd a).comp _ _ hψ
    refine ⟨h₁.comp _ _ hl, hp.comp (f := ψ ∘ e) ?_ (hl.mdifferentiableAt (by simp))
      (h₁.mdifferentiableAt (by simp))⟩
    exact PreservesOrientationAt.comp (g := ψ) (f := e)
      (hg.orientation _ fun i hm => ha (mem_iUnion.2 ⟨i, hm⟩)) (ho a)
      (hψ.mdifferentiableAt (by simp)) (hd.mdifferentiable (by simp) a)
  have hσd : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (collarModel 2) ∞ (σ₀ i) := fun i p =>
    (hg.newTube_isLocalDiffeomorph i p).comp _ _
      (invFun_spec hi' hd' ho' (hσ i (mem_range_self p))).1
  have hint : ∀ a : A.carrier, (collarModel 2).IsInteriorPoint a := fun a =>
    A.isInteriorPoint_of_isEmpty a
  refine ⟨τ₀, σ₀, ψ₀,
    { gluing :=
        { link := ⟨fun i => (hg.link.tube i).comp_of_range_subset (hτ i)
            (fun u hu v hv huv => (invFun_eq hu).symm.trans
              ((congrArg e huv).trans (invFun_eq hv)))
            (fun u hu => (invFun_spec hi hd ho hu).1) (fun u hu => (invFun_spec hi hd ho hu).2),
            fun i k hik => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1
              (hg.link.disjoint hik) ⟨p, rfl⟩
              ⟨q, (eτ k q).symm.trans ((congrArg e (hq.trans hp.symm)).trans (eτ i p))⟩,
            hg.link.finite⟩
          newTube_isOpenEmbedding := fun i =>
            .of_continuous_injective_isOpenMap (hσd i).contMDiff.continuous
              (fun p q hpq => (hg.newTube_isOpenEmbedding i).injective
                ((eσ i p).symm.trans ((congrArg e' hpq).trans (eσ i q)))) (hσd i).isOpenMap
          newTube_isLocalDiffeomorph := hσd
          newTube_disjoint := fun i k hik => disjoint_left.2 fun _ ⟨c, hc⟩ ⟨d, hd₂⟩ =>
            disjoint_left.1 (hg.newTube_disjoint hik) ⟨c, rfl⟩
              ⟨d, (eσ k (d, 0)).symm.trans
                ((congrArg e' (hd₂.trans hc.symm)).trans (eσ i (c, 0)))⟩
          contMDiffOn := fun a ha =>
            ((hmaps a ((hext a).1 ha)).1.contMDiffAt).contMDiffWithinAt
          injOn := fun a ha b hb hab => hi (hg.injOn ((hext a).1 ha) ((hext b).1 hb)
            ((eψ a ((hext a).1 ha)).symm.trans
              ((congrArg e' hab).trans (eψ b ((hext b).1 hb)))))
          image_compl := ?_
          orientation := fun a ha => (hmaps a ((hext a).1 fun hm =>
            (mem_iUnion.1 hm).elim ha)).2
          gluing := fun i z x hx => congrArg (invFun e')
            ((congrArg ψ (eτ i (z, x))).trans (hg.gluing i z x hx))
          nhds_le_map := fun a _ hb =>
            absurd hb ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint a)) }
      range_subset := fun i _ _ => hint _
      range_newTube_subset := fun i _ _ => A'.isInteriorPoint_of_isEmpty _
      comp_inCollar := fun x => isEmptyElim x
      comp_outCollar := fun y => isEmptyElim y },
    eτ, eσ, eψ⟩
  ext b
  refine ⟨?_, fun hb => ?_⟩
  · rintro ⟨a, ha, rfl⟩
    refine (hext' _).2 ?_
    rw [eψ a ((hext a).1 ha)]
    exact (himg.le ⟨e a, ⟨mem_range_self a, (hext a).1 ha⟩, rfl⟩).2
  · obtain ⟨_, ⟨⟨a, rfl⟩, ha⟩, hab⟩ := himg.ge ⟨mem_range_self b, (hext' b).1 hb⟩
    exact ⟨a, (hext a).2 ha, hi' ((eψ a ha).trans hab)⟩

end Canon.Bordism.IsSurgeryAlong

end
