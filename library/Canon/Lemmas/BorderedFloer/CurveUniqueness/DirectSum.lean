/-
Reducing a collection of pulled tight curves by sums of parallel components.
-/
import Canon.BorderedFloer.CurveSum
import Canon.Lemmas.BorderedFloer.CurvePosition.RegularClass
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Collection
import Canon.Lemmas.BorderedFloer.CurveUniqueness.EquivalenceClass

/-!
# Sums of parallel pulled tight components

Freely homotopic pulled tight curves that are not periodic are regularly homotopic, so the merged
collection of a collection of pulled tight curves carries on each component the direct sum of the
components parallel to it.

## Main statements

* `BorderedFloer.CurveUniqueness.exists_isReducedCollection_isDirectSum`: the merged collection.
-/

namespace BorderedFloer.CurveUniqueness

open PuncturedTorus in
/-- A collection and one obtained by summing the local systems of parallel components, run either
way, have the same type D structures. -/
theorem isTypeDOfCurves_iff_of_sum_parallel {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G}
    {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) {r r' : ℕ} {C : Fin r → DecoratedCurve}
    {C' : Fin r' → DecoratedCurve} (f : Fin r → Fin r') (hf : Function.Surjective f)
    (hsum : ∀ b, ∃ e : ((c : {c // f c = b}) → Fin (C c).rank → ZMod 2) ≃ₗ[ZMod 2]
        (Fin (C' b).rank → ZMod 2), ∀ c : {c // f c = b},
      (IsFreelyHomotopic (C c).curve (C' b).curve ∧ ∀ v,
        e (Pi.single c ((C c).monodromy.val.mulVec v)) =
          (C' b).monodromy.val.mulVec (e (Pi.single c v))) ∨
      (IsFreelyHomotopic (C c).curve (fun t => (C' b).curve (-t)) ∧ ∀ v,
        e (Pi.single c ((C c).monodromy.val.mulVec v)) =
          ((C' b).monodromy⁻¹).val.mulVec (e (Pi.single c v)))) :
    IsTypeDOfCurves N C H ↔ IsTypeDOfCurves N C' H := by
  classical
  choose e he using hsum
  let p : Fin r → Prop := fun c => IsFreelyHomotopic (C c).curve (C' (f c)).curve ∧ ∀ v,
    e (f c) (Pi.single ⟨c, rfl⟩ ((C c).monodromy.val.mulVec v)) =
      (C' (f c)).monodromy.val.mulVec (e (f c) (Pi.single ⟨c, rfl⟩ v))
  let D : Fin r → DecoratedCurve := fun c =>
    ⟨if p c then (C c).curve else fun t => (C c).curve (-t), (C c).rank,
      if p c then (C c).monodromy else (C c).monodromy⁻¹, (C c).rank_pos, by
        split
        exacts [(C c).isImmersed, isImmersedCurve_reverse (C c).isImmersed]⟩
  have hCD : ∀ c, p c ∧ (D c).curve = (C c).curve ∧ (D c).monodromy = (C c).monodromy ∨
      ¬ p c ∧ (D c).curve = (fun t => (C c).curve (-t)) ∧
        (D c).monodromy = (C c).monodromy⁻¹ := fun c => by
    by_cases hp : p c
    · exact Or.inl ⟨hp, if_pos hp, if_pos hp⟩
    · exact Or.inr ⟨hp, if_neg hp, if_neg hp⟩
  have hrefl : ∀ c, IsFreelyHomotopic (fun t => H.symm ((C c).curve t))
      (fun t => H.symm ((C c).curve t)) := fun c =>
    isFreelyHomotopic_torusChange (isTorusChange_symm hH)
      (isFreelyHomotopic_refl (C c).isImmersed.1)
  have h₁ : IsTypeDOfCurves N C H ↔ IsTypeDOfCurves N D H := by
    refine ⟨fun hN => isTypeDOfCurves_of_equiv hN hH (Equiv.refl _) fun c => ?_,
      fun hN => isTypeDOfCurves_of_equiv hN hH (Equiv.refl _) fun c => ?_⟩ <;>
      refine ⟨LinearEquiv.refl _ _, ?_⟩ <;>
      simp only [Equiv.refl_apply] <;>
      rcases hCD c with ⟨-, hc, hm⟩ | ⟨-, hc, hm⟩
    · rw [hc, hm]; exact Or.inl ⟨hrefl c, fun _ => rfl⟩
    · rw [hc, hm]
      exact Or.inr ⟨by simpa using hrefl c, fun v =>
        congrArg (fun M : GL (Fin (C c).rank) (ZMod 2) => M.val.mulVec v)
          (inv_inv (C c).monodromy).symm⟩
    · rw [hc, hm]; exact Or.inl ⟨hrefl c, fun _ => rfl⟩
    · rw [hc, hm]
      exact Or.inr ⟨isFreelyHomotopic_reverse (hrefl c), fun _ => rfl⟩
  refine h₁.trans (isTypeDOfCurves_iff_of_sum hH f hf (fun c => ?_) e fun b c u => ?_)
  · rcases hCD c with ⟨hp, hc, -⟩ | ⟨hp, hc, -⟩ <;> rw [hc]
    · exact hp.1
    · have h := ((he (f c) ⟨c, rfl⟩).resolve_left hp).1
      simpa using isFreelyHomotopic_reverse h
  · obtain ⟨c, rfl⟩ := c
    rcases hCD c with ⟨hp, -, hm⟩ | ⟨hp, -, hm⟩ <;> rw [hm]
    · exact hp.2 u
    · have h := ((he (f c) ⟨c, rfl⟩).resolve_left hp).2 ((C c).monodromy⁻¹.val.mulVec u)
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec] at h
      rw [h, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]

/-- **Reduction of a collection** of pulled tight curves none of which is periodic. -/
theorem exists_isReducedCollection_isDirectSum (r₁ : ℕ) (C₁ : Fin r₁ → DecoratedCurve)
    (hC₁ : ∀ c, IsReducedCollection fun _ : Fin 1 => C₁ c)
    (ht : ∀ c, (C₁ c).IsImage id (C₁ c)) :
    ∃ (r₂ : ℕ) (C₂ : Fin r₂ → DecoratedCurve) (f : Fin r₁ → Fin r₂),
      IsReducedCollection C₂ ∧ (∀ b, (C₂ b).IsImage id (C₂ b)) ∧ Function.Surjective f ∧
      (∀ b, DecoratedCurve.IsDirectSum (fun c : {c // f c = b} => C₁ c) (C₂ b)) ∧
      ∀ (H : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
        (IsTypeDOfCurves N C₁ H ↔ IsTypeDOfCurves N C₂ H) := by
  obtain ⟨r₂, C₂, f, hred, himage, hf, hsum, -⟩ := exists_isReducedCollection r₁ C₁
    fun c => CurvePosition.not_isProperPower_of_isReducedCollection (hC₁ c) (fun _ => (ht c).1) 0
  refine ⟨r₂, C₂, f, hred, himage, hf, fun b => ?_,
    fun H hH n N => isTypeDOfCurves_iff_of_sum_parallel hH f hf hsum⟩
  obtain ⟨e, he⟩ := hsum b
  have key : ∀ c : {c // f c = b}, ∃ A, (C₁ c).HasMonodromyAlong (C₂ b).curve A ∧
      ∀ v, e (Pi.single c (A.val.mulVec v)) =
        (C₂ b).monodromy.val.mulVec (e (Pi.single c v)) := fun c => by
    rcases he c with ⟨h, hv⟩ | ⟨h, hv⟩
    · exact ⟨_, Or.inl ⟨CurvePosition.isRegularlyHomotopic_of_isPulledTight (ht c).1
        (himage b).1 h, rfl⟩, hv⟩
    · let d : DecoratedCurve := ⟨fun t => (C₂ b).curve (-t), (C₂ b).rank, (C₂ b).monodromy,
        (C₂ b).rank_pos, isImmersedCurve_reverse (C₂ b).isImmersed⟩
      refine ⟨_, Or.inr ⟨CurvePosition.isRegularlyHomotopic_of_isPulledTight (c' := d) (ht c).1
        (isPulledTight_reverse (d := d) (himage b).1 rfl) h, rfl⟩, fun v => ?_⟩
      have := hv ((C₁ c).monodromy⁻¹.val.mulVec v)
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec] at this
      rw [this, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]
  choose A hA hv using key
  exact ⟨_, (C₂ b).isImmersed, A, _, e, hA,
    Or.inl ⟨CurvePosition.isRegularlyHomotopic_of_isPulledTight (himage b).1 (himage b).1
      (PuncturedTorus.isFreelyHomotopic_refl (C₂ b).isImmersed.1), rfl⟩, hv⟩

end BorderedFloer.CurveUniqueness
