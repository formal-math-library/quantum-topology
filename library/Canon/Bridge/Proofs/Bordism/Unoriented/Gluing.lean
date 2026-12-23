/-
Gluings of unoriented bordisms in the two parts of the library.
-/
import Canon.Bridge.Proofs.Bordism.Unoriented.Congr
import Canon.Bordism.Unoriented.Gluing
import Canon.Lemmas.Bordism.Unoriented.GluingUnique
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Gluings of unoriented bordisms in the two parts of the library

A gluing of two bordisms, in the sense of the recognition principle of this library, is
equivalent to the composite which the other part of the library forms from the same two bordisms.

## Main results

* `Unoriented.BordismB.IsGluing.isEquivalent_comp_toOther`: the comparison with the composite.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {m : ℕ}

/-- Off the outgoing boundary, in the two ways of writing it. -/
theorem notMem_outSeam_toOther_iff {M N : ClosedManifold m} (W : BordismB M N) (w : W.carrier) :
    w ∉ W.outCollar '' {p | p.1.1 0 = 0} ↔
      W.toOtherPoint w ∉ range fun y => W.toOther.outCollar (y, 0) := by
  rw [IsGluing.mem_outSeam_iff]
  simp only [mem_range, comp_apply, Prod.swap, _root_.BordismB.halfLineMk_zero]
  exact not_congr (exists_congr fun y => ⟨fun h => congrArg W.toOtherPoint h.symm,
    fun h => (W.toOtherPoint.injective h).symm⟩)

/-- Off the incoming boundary, in the two ways of writing it. -/
theorem notMem_inSeam_toOther_iff {M N : ClosedManifold m} (W : BordismB M N) (w : W.carrier) :
    w ∉ W.inCollar '' {p | p.1.1 0 = 0} ↔
      W.toOtherPoint w ∉ range fun y => W.toOther.inCollar (y, 0) := by
  rw [IsGluing.mem_inSeam_iff]
  simp only [mem_range, comp_apply, Prod.swap, _root_.BordismB.halfLineMk_zero]
  exact not_congr (exists_congr fun y => ⟨fun h => congrArg W.toOtherPoint h.symm,
    fun h => (W.toOtherPoint.injective h).symm⟩)

namespace IsGluing

variable {M N P : ClosedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The map from the composite of the other part of the library to a gluing. -/
def otherDesc (h : IsGluing W₁ W₂ X j₁ j₂) :
    (W₁.toOther.gluing W₂.toOther).Space → X.toOther.carrier :=
  (W₁.toOther.gluing W₂.toOther).desc (fun w => X.toOtherPoint
      (j₁ ((W₁.toOtherPoint).symm w)))
    (fun w => X.toOtherPoint
      (j₂ ((W₂.toOtherPoint).symm w)))
    fun y => congrArg _ ((h.eq_iff _ _).2 ⟨y, by rw [_root_.BordismB.halfLineMk_zero]; rfl,
      by rw [_root_.BordismB.halfLineMk_zero]; rfl⟩)

variable (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- On the first piece the comparison map is `j₁`. -/
theorem otherDesc_inl (w : W₁.carrier) :
    h.otherDesc ((W₁.toOther.gluing W₂.toOther).inl (W₁.toOtherPoint w)) =
      X.toOtherPoint (j₁ w) :=
  rfl

/-- On the second piece the comparison map is `j₂`. -/
theorem otherDesc_inr (w : W₂.carrier) :
    h.otherDesc ((W₁.toOther.gluing W₂.toOther).inr (W₂.toOtherPoint w)) =
      X.toOtherPoint (j₂ w) :=
  rfl

/-- The comparison map is bijective. -/
theorem bijective_otherDesc : Bijective h.otherDesc := by
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · obtain (⟨a, rfl⟩ | ⟨a, rfl⟩) := (W₁.toOther.gluing W₂.toOther).exists_inl_or_inr a <;>
      obtain (⟨b, rfl⟩ | ⟨b, rfl⟩) := (W₁.toOther.gluing W₂.toOther).exists_inl_or_inr b <;>
      replace hab := (X.toOtherPoint).injective hab
    · exact congrArg _ ((W₁.toOtherPoint).symm.injective (h.injective_left hab))
    · obtain ⟨y, ha, hb⟩ := (h.eq_iff _ _).1 hab
      rw [_root_.BordismB.halfLineMk_zero] at ha hb
      refine (W₁.toOther.gluing W₂.toOther).inl_eq_inr_iff.2 ⟨y, ?_, ?_⟩
      exacts [(Equiv.symm_apply_eq _).1 ha, (Equiv.symm_apply_eq _).1 hb]
    · obtain ⟨y, hb, ha⟩ := (h.eq_iff _ _).1 hab.symm
      rw [_root_.BordismB.halfLineMk_zero] at ha hb
      refine ((W₁.toOther.gluing W₂.toOther).inl_eq_inr_iff.2 ⟨y, ?_, ?_⟩).symm
      exacts [(Equiv.symm_apply_eq _).1 hb, (Equiv.symm_apply_eq _).1 ha]
    · exact congrArg _ ((W₂.toOtherPoint).symm.injective (h.injective_right hab))
  · obtain ⟨x, rfl⟩ := (X.toOtherPoint).surjective x
    obtain (⟨w, rfl⟩ | ⟨w, rfl⟩) := h.exists_eq x
    exacts [⟨_, h.otherDesc_inl w⟩, ⟨_, h.otherDesc_inr w⟩]

/-- The comparison map carries the seam to the bicollar. -/
theorem otherDesc_seam (q : N.carrier × ℝ) :
    h.otherDesc ((W₁.toOther.gluing W₂.toOther).seam q) =
      X.toOtherPoint (bicollar W₁ W₂ j₁ j₂ q.swap) := by
  unfold Canon.Manifold.CollarGluing.seam bicollar
  simp only [Prod.fst_swap, Prod.snd_swap, _root_.BordismB.halfLineMk_eq]
  split_ifs <;> rfl

/-- The comparison map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_otherDesc :
    IsLocalDiffeomorph (Canon.collarModel m) (Canon.collarModel m) ∞ h.otherDesc := by
  have eX := X.toOtherDiffeomorph.isLocalDiffeomorph
  set G := W₁.toOther.gluing W₂.toOther
  have hseam : ∀ y, IsLocalDiffeomorphAt (Canon.collarModel m) (Canon.collarModel m) ∞
      h.otherDesc (G.seam (y, 0)) := fun y => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (G.isLocalDiffeomorph_seam (y, 0)) ?_
    rw [show h.otherDesc ∘ G.seam =
      X.toOtherPoint ∘ bicollar W₁ W₂ j₁ j₂ ∘ Prod.swap from
      funext h.otherDesc_seam]
    exact (((Diffeomorph.prodComm (𝓡 m) 𝓘(ℝ) N.carrier ℝ ∞).isLocalDiffeomorph _).comp _ _
      (h.isLocalDiffeomorphAt_bicollar y)).comp _ _ (eX _)
  intro p
  obtain (⟨w, rfl⟩ | ⟨w, rfl⟩) := G.exists_inl_or_inr p
  · by_cases hw : w ∈ G.away₁
    · obtain ⟨w, rfl⟩ := (W₁.toOtherPoint).surjective w
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (G.isLocalDiffeomorphAt_inl hw) ?_
      exact (W₁.toOtherDiffeomorph.symm.isLocalDiffeomorph _).comp _ _
        ((h.isLocalDiffeomorphAt_left w ((notMem_outSeam_toOther_iff W₁ w).2 hw)).comp _ _ (eX _))
    · obtain ⟨y, rfl⟩ := not_not.1 hw
      simpa [G.inl_collar₁] using hseam y
  · by_cases hw : w ∈ G.away₂
    · obtain ⟨w, rfl⟩ := (W₂.toOtherPoint).surjective w
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (G.isLocalDiffeomorphAt_inr hw) ?_
      exact (W₂.toOtherDiffeomorph.symm.isLocalDiffeomorph _).comp _ _
        ((h.isLocalDiffeomorphAt_right w ((notMem_inSeam_toOther_iff W₂ w).2 hw)).comp _ _ (eX _))
    · obtain ⟨y, rfl⟩ := not_not.1 hw
      simpa [G.inr_collar₂] using hseam y

/-- **Gluings in the two parts of the library.**  A gluing is equivalent to the composite of the other
part of the library. -/
theorem isEquivalent_comp_toOther :
    (W₁.toOther.comp W₂.toOther).IsEquivalent X.toOther := by
  refine ⟨h.isLocalDiffeomorph_otherDesc.diffeomorphOfBijective h.bijective_otherDesc,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨ε, hε, he⟩ := h.exists_inCollar
    exact (eventually_of_strip hε he x).mono fun p hp => congrArg X.toOtherPoint hp
  · obtain ⟨ε, hε, he⟩ := h.exists_outCollar
    exact (eventually_of_strip hε he y).mono fun p hp => congrArg X.toOtherPoint hp

end IsGluing

end BordismB

end

end Unoriented
