import Canon.InfinityCat.DeltaOfSymmetric
import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.CutAxis

/-!
# Directions of tensor products coming from a symmetric monoidal structure

For tensor products coming from a symmetric monoidal structure, every monoidal infinity-category
coming from it is an underlying one in each direction.

## Main results

* `InfinityCat.IsDeltaOfSymmetric.isUnderlyingMonoidal`
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

/-- A monoidal infinity-category coming from `q` is an underlying one, in any direction, of the
one with `n` tensor products coming from `q`. -/
theorem IsDeltaOfSymmetric.isUnderlyingMonoidal {n : ℕ} {C D V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {p : C ⟶ NDelta.{u} n} (hp : IsDeltaMonoidal n p) (hpq : IsDeltaOfSymmetric q p)
    {r : D ⟶ NDelta.{u} 1} (hr : IsDeltaOfSymmetric q r) (k : Fin n) :
    IsUnderlyingMonoidal p k r := by
  obtain ⟨t, sq⟩ := hpq
  obtain ⟨t', sq'⟩ := hr
  have w : t' ≫ q = (r ≫ NDelta.incl.{u} k) ≫ NDelta.cut n := by
    rw [Category.assoc, NDelta.incl_comp_cut]
    exact sq'.w
  refine ⟨hp, sq.lift t' (r ≫ NDelta.incl k) w, IsPullback.of_right ?_ (sq.lift_snd _ _ w) sq⟩
  rw [sq.lift_fst, NDelta.incl_comp_cut]
  exact sq'

end InfinityCat
