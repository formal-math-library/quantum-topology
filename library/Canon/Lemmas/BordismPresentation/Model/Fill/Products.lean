/-
Ball pairs carried along injective maps.
-/
import Canon.Lemmas.Topology.BallCuts

/-!
# Embedded images of ball pairs

## Main results

* `BordismPresentation.Model.Fill.isBallPair_image_of_injOn`: a ball pair is carried along a
  continuous map injective on the ball.
-/

open Set Metric Function BallCut

noncomputable section

namespace BordismPresentation.Model.Fill

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A T : Set X}

/-- A ball pair is carried along a continuous map which is injective on the ball. -/
theorem isBallPair_image_of_injOn [T2Space Y] (h : IsBallPair E A T) {f : X → Y}
    (hf : ContinuousOn f A) (hi : InjOn f A) : IsBallPair E (f '' A) (f '' (A ∩ T)) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 h.isCompact
  obtain ⟨a, ha⟩ := h
  let g : A → f '' A := fun x => ⟨f x, mem_image_of_mem f x.2⟩
  have hg : Bijective g := ⟨fun x y hxy => Subtype.ext (hi x.2 y.2 (congrArg Subtype.val hxy)),
    fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
  have hgc : Continuous g := (hf.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
  let e : A ≃ₜ f '' A := hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
  refine ⟨e.symm.trans a, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Homeomorph.trans_apply, e.symm_apply_apply, ← ha]
  constructor
  · rintro ⟨x', ⟨hx', hT⟩, hxx⟩
    rwa [← hi hx' x.2 hxx]
  · exact fun hT => ⟨x, ⟨x.2, hT⟩, rfl⟩

end BordismPresentation.Model.Fill
