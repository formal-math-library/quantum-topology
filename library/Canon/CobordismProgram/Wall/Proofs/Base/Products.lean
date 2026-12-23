import Canon.CobordismGeneral.Assembly.Proofs.FieldModel
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Collar
import Canon.CobordismProgram.Wall.Proofs.Base.Worlds
import Canon.CobordismProgram.Wall.Proofs.Slices.Local

/-!
# Products of sliced walls among the regular walls

Read as bordisms with fields of frames, the framed bordisms with regular walls, without critical
points and with a condition on the first coordinate and the last times, are those of the class of
regular walls whose frames have nonzero last times with the condition.  So the products with the
interval of sliced bordisms with walls map locally onto them.

## Main definitions

* `CobordismProgram.Walls.regularPlace K`, `regularClass K`: the condition and the class.
* `CobordismProgram.Walls.wallProduct K`: the products with the interval.

## Main results

* `CobordismProgram.Walls.isRegular_iff_lastTimes_ne_zero`.
* `CobordismProgram.Walls.isLocal_wallProduct`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon Canon.Bordism
open CobordismLow (Local.IsLocal Local.Sub Local.isLocal_of_isIso Opens.fieldBord Opens.value)
open CobordismLow.Slices (IsRegular)
open CobordismGeneral.Slices (forgetLast lastTimes)
open CobordismGeneral.Values (frameFraming span_value_frame)

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ}

/-- **A framed family has no critical points of the last time exactly when the last times of its
frames do not vanish.** -/
theorem isRegular_iff_lastTimes_ne_zero {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m k a) :
    IsRegular σ.family ↔ ∀ p : σ.family.total, lastTimes (Opens.value σ p) ≠ 0 := by
  refine ⟨fun h ↦ CobordismGeneral.Slices.lastTimes_ne_zero (σ := σ.family) h
    (frameFraming σ).str, fun h p hp c ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h ⟨p, hp⟩)
  refine ⟨(c (Fin.last n) / lastTimes (Opens.value σ ⟨p, hp⟩) i) • Opens.value σ ⟨p, hp⟩ i, ?_,
    fun i' hi' ↦ ?_⟩
  · rw [← span_value_frame σ ⟨p, hp⟩]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · obtain rfl : i' = Fin.last n := le_antisymm (Fin.le_last i') hi'
    exact div_mul_cancel₀ _ hi

variable (K : ℝ → (Fin (n + 1) → ℝ) → Prop)

/-- The condition at the wall with nonzero last times meeting a condition. -/
def regularPlace (z : Ambient (n + 1) × (frameType (n + 1) (n + 1)).Value) : Prop :=
  basePlace z ∧ lastTimes z.2 ≠ 0 ∧ K (wallCoord z.1) (lastTimes z.2)

/-- **The regular walls without critical points and with a condition on the first coordinate and
the last times.** -/
abbrev regularClass : Local.Sub (Opens.fieldBord (frameType (n + 1) (n + 1))) :=
  placeSub (frameType (n + 1) (n + 1)) isShapeProperty_isTransverse (regularPlace K)

/-- They are regular walls. -/
theorem regularClass_le_baseSub : regularClass K ≤ baseSub n :=
  placeSub_mono _ fun _ h ↦ h.1

/-- An open condition gives an open condition on places and values. -/
theorem isOpen_regularPlace
    (hK : IsOpen (Set.ofPred fun z : ℝ × (Fin (n + 1) → ℝ) ↦ K z.1 z.2)) :
    IsOpen (Set.ofPred (regularPlace K)) := by
  have hb : Continuous fun z : Ambient (n + 1) × (frameType (n + 1) (n + 1)).Value ↦
      lastTimes z.2 :=
    continuous_pi fun i ↦ (continuous_apply (Fin.last n)).comp
      (continuous_snd.comp ((continuous_apply i).comp continuous_snd))
  exact isOpen_basePlace.inter ((isOpen_ne_fun hb continuous_const).inter
    (hK.preimage (((continuous_apply 0).comp (continuous_fst.comp continuous_fst)).prodMk hb)))

/-- The regular walls as bordisms with frames as fields. -/
def toRegularClass : (regularWallSubOn K).toDiagram ⟶ (regularClass K).toDiagram :=
  Local.Sub.lift ((regularWallSubOn K).ι ≫ (CobordismGeneral.Assembly.framesIso (n + 1)).hom)
    (regularClass K) fun {d L} z ↦ by
      let σ : StructuredFamily (framingStructure (n + 1)) _ (fun i ↦ (d.2.unop i).len) L.unop := z.1
      exact ⟨z.2.1.transverse, fun q ↦ ⟨z.2.1.wallRegular q,
        CobordismGeneral.Slices.lastTimes_ne_zero z.2.1.regular σ.str q, z.2.2 q⟩⟩

/-- They are all of them. -/
theorem isIso_toRegularClass : IsIso (toRegularClass K) := by
  refine Local.Sub.isIso_lift
    ((regularWallSubOn K).ι ≫ (CobordismGeneral.Assembly.framesIso (n + 1)).hom) _
    (fun {d L} z ↦ (((toRegularClass K).app d).app L z).2) (fun {d L} x y e ↦ Subtype.ext ?_)
    fun {d L} z hz ↦ ?_
  · exact (ConcreteCategory.bijective_of_isIso
      (((CobordismGeneral.Assembly.framesIso (n + 1)).hom.app d).app L)).1 e
  · let σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) _
      (fun i ↦ (d.2.unop i).len) L.unop := z
    refine ⟨⟨frameFraming σ, ⟨(isRegular_iff_lastTimes_ne_zero σ).2 fun p ↦ (hz.2 p).2.1, hz.1,
      fun q ↦ (hz.2 q).1⟩, fun q ↦ (hz.2 q).2.2⟩, ?_⟩
    exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- **The products of sliced walls with the interval**, as bordisms with frames as fields. -/
def wallProduct : forgetLast n ⋙ (slicedWallSubOn K).toDiagram ⟶ (regularClass K).toDiagram :=
  toRegularWallOn K ≫ toRegularClass K

/-- **The products map locally.** -/
theorem isLocal_wallProduct : Local.IsLocal (wallProduct K) :=
  have := isIso_toRegularClass K
  isLocal_toRegularWallOn.comp (Local.isLocal_of_isIso _)

end CobordismProgram.Walls
