import Canon.Bridge.Proofs.InfinityCat.Powers.Restrictions
import Canon.InfinityCat.RelativeTensor

/-!
# Directions of a restriction

An underlying monoidal infinity-category of a restriction to some of the tensor products is one
of the infinity-category with all of them, in the direction which the axis is sent to.

## Main results

* `InfinityCat.IsUnderlyingMonoidal.of_isDeltaRestriction`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {n N : ℕ}

/-- An axis of a restriction is an axis. -/
theorem DeltaN.incl_comp_axes (σ : Fin n ↪ Fin N) (k : Fin n) :
    DeltaN.incl.{u} k ⋙ DeltaN.axes σ = DeltaN.incl (σ k) := by
  refine DeltaN.functor_ext fun j => ?_
  change DeltaN.incl.{u} k ⋙
    Function.extend σ DeltaN.coord (fun _ => (Functor.const _).obj ⦋1⦌) j =
      DeltaN.coord 0 ⋙ inclFactor (σ k) j
  by_cases h : ∃ i, σ i = j
  · obtain ⟨i, rfl⟩ := h
    rw [σ.injective.extend_apply]
    show DeltaN.coord 0 ⋙ inclFactor k i = _
    simp only [inclFactor, σ.apply_eq_iff_eq]
  · rw [Function.extend_apply' _ _ _ h]
    have hj : j ≠ σ k := fun e => h ⟨k, e.symm⟩
    simp only [inclFactor, if_neg hj]
    rfl

/-- An underlying monoidal infinity-category of a restriction is one of the infinity-category
restricted. -/
theorem IsUnderlyingMonoidal.of_isDeltaRestriction {C C' D : SSet.{u}} {σ : Fin n ↪ Fin N}
    {p' : C' ⟶ NDelta.{u} N} {p : C ⟶ NDelta.{u} n} (hp' : IsDeltaMonoidal N p')
    (hres : IsDeltaRestriction σ p' p) {k : Fin n} {r : D ⟶ NDelta.{u} 1}
    (hr : IsUnderlyingMonoidal p k r) : IsUnderlyingMonoidal p' (σ k) r := by
  obtain ⟨t', sq'⟩ := hres
  obtain ⟨-, t, sq⟩ := hr
  refine ⟨hp', t ≫ t', ?_⟩
  have h := sq.paste_horiz sq'
  have e : NDelta.incl.{u} k ≫ NDelta.axes σ = NDelta.incl (σ k) :=
    congrArg (fun F : DeltaN.{u} 1 ⥤ DeltaN.{u} N => nerveMap F.op) (DeltaN.incl_comp_axes σ k)
  exact e ▸ h

end InfinityCat
