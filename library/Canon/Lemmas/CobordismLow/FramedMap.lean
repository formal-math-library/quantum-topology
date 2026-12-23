import Canon.CobordismLow.Framed.TwoBordism
import Canon.Lemmas.CobordismLow.Submanifold

/-!
# Maps that carry one framing exactly to another

A framed map between framed surfaces is a smooth map between the carriers whose differential
sends the vector fields of the source to those of the target. Framed maps compose, are injective
on tangent vectors, and determine the target where they reach it.

## Main definitions

* `CobordismLow.FramedSurface.IsFramedMap f S T`: `f` carries the framing of `S` to that of `T`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

/-- `f` is a smooth map of the carrier of `S` into that of `T` whose differential sends the two
vector fields of `S` to those of `T`. -/
def IsFramedMap (f : SurfaceSpace → SurfaceSpace) (S T : FramedSurface) : Prop :=
  MapsTo f S.carrier T.carrier ∧ ContDiffOn ℝ ∞ f S.carrier ∧
    ∀ p ∈ S.carrier, ∀ i, fderivWithin ℝ f S.carrier p (S.frame p i) = T.frame (f p) i

variable {f g f' : SurfaceSpace → SurfaceSpace} {S T U S' T' : FramedSurface} {p : SurfaceSpace}

namespace IsFramedMap

/-- A framed map sends the carrier into the carrier. -/
theorem mapsTo (h : IsFramedMap f S T) : MapsTo f S.carrier T.carrier :=
  h.1

/-- A framed map is smooth on the carrier. -/
theorem contDiffOn (h : IsFramedMap f S T) : ContDiffOn ℝ ∞ f S.carrier :=
  h.2.1

/-- A framed map is differentiable within the carrier. -/
theorem differentiableWithinAt (h : IsFramedMap f S T) (hp : p ∈ S.carrier) :
    DifferentiableWithinAt ℝ f S.carrier p :=
  (h.2.1 p hp).differentiableWithinAt (by simp)

/-- The differential of a framed map sends the fields of the source to those of the target. -/
theorem fderivWithin_frame (h : IsFramedMap f S T) (hp : p ∈ S.carrier) (i : Fin 2) :
    fderivWithin ℝ f S.carrier p (S.frame p i) = T.frame (f p) i :=
  h.2.2 p hp i

/-- A framed map is injective on tangent vectors. -/
theorem injOn_fderivWithin (h : IsFramedMap f S T) (hp : p ∈ S.carrier) :
    InjOn (fderivWithin ℝ f S.carrier p)
      (Submodule.span ℝ (tangentConeAt ℝ S.carrier p) : Set SurfaceSpace) := by
  intro v hv w hw he
  obtain ⟨a, ha⟩ := (S.isTangentFrame p hp).exists_sum_smul_eq S.isSubmanifold
    (Submodule.sub_mem _ hv hw)
  have hD : fderivWithin ℝ f S.carrier p (v - w) = 0 := by rw [map_sub, he, sub_self]
  simp only [← ha, map_sum, map_smul, h.fderivWithin_frame hp] at hD
  have h0 := Fintype.linearIndependent_iff.1 (T.isTangentFrame _ (h.mapsTo hp)).2.1 a hD
  rw [← sub_eq_zero, ← ha]
  simp [h0]

/-- Framed maps compose. -/
theorem comp (hg : IsFramedMap g T U) (hf : IsFramedMap f S T) : IsFramedMap (g ∘ f) S U := by
  refine ⟨hg.mapsTo.comp hf.mapsTo, hg.contDiffOn.comp hf.contDiffOn hf.mapsTo, fun p hp i ↦ ?_⟩
  rw [fderivWithin_comp_apply (hg.differentiableWithinAt (hf.mapsTo hp))
    (hf.differentiableWithinAt hp) hf.mapsTo ((S.isTangentFrame p hp).2.2 i),
    hf.fderivWithin_frame hp, hg.fderivWithin_frame (hf.mapsTo hp)]
  rfl

/-- Being a framed map depends only on the values on the carrier. -/
theorem congr (h : IsFramedMap f S T) (he : EqOn f' f S.carrier) : IsFramedMap f' S T := by
  refine ⟨h.mapsTo.congr he.symm, h.contDiffOn.congr he, fun p hp i ↦ ?_⟩
  rw [fderivWithin_congr he (he hp), he hp]
  exact h.fderivWithin_frame hp i

/-- A smooth inverse of a framed map is a framed map. -/
theorem inverse (hf : IsFramedMap f S T) (hg : MapsTo g T.carrier S.carrier)
    (hgd : ContDiffOn ℝ ∞ g T.carrier) (hgf : LeftInvOn g f S.carrier)
    (hfg : LeftInvOn f g T.carrier) : IsFramedMap g T S := by
  refine ⟨hg, hgd, fun q hq i ↦ ?_⟩
  have hp := hg hq
  have hd : DifferentiableWithinAt ℝ g T.carrier (f (g q)) := by
    rw [hfg hq]
    exact (hgd q hq).differentiableWithinAt (by simp)
  have e := fderivWithin_apply_of_eventuallyEq_id (h := g ∘ f) (s := S.carrier) (x := g q)
    (eventually_nhdsWithin_of_forall fun p hp ↦ hgf hp) (hgf hp)
    ((S.isTangentFrame _ hp).2.2 i)
  rw [fderivWithin_comp_apply hd (hf.differentiableWithinAt hp) hf.mapsTo
    ((S.isTangentFrame _ hp).2.2 i), hf.fderivWithin_frame hp, hfg hq] at e
  exact e

/-- A framed map moves to the translated surfaces. -/
theorem translate (h : IsFramedMap f S T) (a b : ℝ) :
    IsFramedMap (fun q ↦ f (q - (a, (b, 0))) + (a, (b, 0))) (S.translate a b)
      (T.translate a b) := by
  set v : SurfaceSpace := (a, (b, 0))
  refine ⟨fun q hq ↦ ?_, ?_, fun q hq i ↦ ?_⟩
  · change f (q - v) + v - v ∈ T.carrier
    rw [add_sub_cancel_right]
    exact h.mapsTo hq
  · exact (h.contDiffOn.comp (contDiff_id.sub contDiff_const).contDiffOn fun p hp ↦ hp).add
      contDiffOn_const
  · have hd : HasFDerivWithinAt (fun x ↦ f (x - v) + v)
        ((fderivWithin ℝ f S.carrier (q - v)).comp (ContinuousLinearMap.id ℝ SurfaceSpace))
        (S.translate a b).carrier q :=
      ((h.differentiableWithinAt hq).hasFDerivWithinAt.comp q
        ((hasFDerivWithinAt_id q _).sub_const v) fun p hp ↦ hp).add_const v
    rw [fderivWithin_apply_of_mem_span hd (((S.translate a b).isTangentFrame q hq).2.2 i)]
    change fderivWithin ℝ f S.carrier (q - v) (S.frame (q - v) i) = T.frame (f (q - v) + v - v) i
    rw [add_sub_cancel_right, h.fderivWithin_frame hq]

end IsFramedMap

/-- The identity is a framed map. -/
theorem isFramedMap_id (S : FramedSurface) : IsFramedMap id S S :=
  ⟨mapsTo_id _, contDiffOn_id, fun p hp i ↦
    fderivWithin_apply_of_eventuallyEq_id EventuallyEq.rfl rfl ((S.isTangentFrame p hp).2.2 i)⟩

/-- The images of two framed maps out of one surface agree on a set where each point of either is
the common value of the two maps at a point near which they are equal. -/
theorem agreeOn_of_isFramedMap {A : Set SurfaceSpace} (hf : IsFramedMap f S T)
    (hf' : IsFramedMap f' S T')
    (hT : ∀ q ∈ A, q ∈ T.carrier → ∃ p ∈ S.carrier, f p = q ∧ f =ᶠ[𝓝[S.carrier] p] f')
    (hT' : ∀ q ∈ A, q ∈ T'.carrier → ∃ p ∈ S.carrier, f' p = q ∧ f =ᶠ[𝓝[S.carrier] p] f') :
    AgreeOn A T T' := by
  intro q hq
  have hkey : ∀ p ∈ S.carrier, f =ᶠ[𝓝[S.carrier] p] f' →
      f p = f' p ∧ T.frame (f p) = T'.frame (f' p) := fun p hp he ↦
    ⟨he.self_of_nhdsWithin hp, funext fun i ↦ by
      rw [← hf.fderivWithin_frame hp, ← hf'.fderivWithin_frame hp,
        he.fderivWithin_eq (he.self_of_nhdsWithin hp)]⟩
  by_cases hm : q ∈ T.carrier
  · obtain ⟨p, hp, rfl, he⟩ := hT q hq hm
    obtain ⟨e, e'⟩ := hkey p hp he
    exact ⟨⟨fun _ ↦ e ▸ hf'.mapsTo hp, fun _ ↦ hm⟩, e'.trans (by rw [e])⟩
  · have hm' : q ∉ T'.carrier := fun h ↦ by
      obtain ⟨p, hp, rfl, he⟩ := hT' q hq h
      exact hm ((hkey p hp he).1 ▸ hf.mapsTo hp)
    exact ⟨iff_of_false hm hm', by rw [T.frame_eq_zero _ hm, T'.frame_eq_zero _ hm']⟩

/-- A framed map which is onto and is carried by the same map to another surface determines its
target. -/
theorem eq_of_isFramedMap (hf : IsFramedMap f S T) (hf' : IsFramedMap f S T')
    (hT : T.carrier ⊆ f '' S.carrier) (hT' : T'.carrier ⊆ f '' S.carrier) : T = T' := by
  have h := agreeOn_of_isFramedMap (A := univ) hf hf'
    (fun q _ hq ↦ (hT hq).imp fun p hp ↦ ⟨hp.1, hp.2, EventuallyEq.rfl⟩)
    fun q _ hq ↦ (hT' hq).imp fun p hp ↦ ⟨hp.1, hp.2, EventuallyEq.rfl⟩
  exact FramedSurface.ext (Set.ext fun q ↦ (h q trivial).1) (funext fun q ↦ (h q trivial).2)

end FramedSurface

end CobordismLow
