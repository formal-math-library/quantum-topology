import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Arcs
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.TorusAction

/-!
# Universal arcs moved by characters

A torus acts on the arcs in a unipotent group by power series at its characters. Deep points stay
deep, and universal arcs stay universal.

## Main result

* `PositiveGradedBialgebra.IsUniversalArc.act`
-/

universe u

namespace PositiveGradedBialgebra

open HopfAlgebra

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {T : CharacterAction k H Λ} {l : Λ →+ ℤ}

/-- Characters keep deep points. -/
theorem IsDeep.act {R : Type u} [CommRing R] [Algebra k R] {g : Points k H (PowerSeries R)}
    (h : IsDeep T.grading l g) (t : Multiplicative Λ →* PowerSeries R) :
    IsDeep T.grading l (T.act t g) := fun x a ha => by
  rw [T.pointHom_act_apply, T.mem_grading.1 ha, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  exact (h x a ha).mul_right _

/-- **Characters move universal arcs to universal arcs.** -/
theorem IsUniversalArc.act {A : Type u} [CommRing A] [Algebra k A]
    {u : Points k H (PowerSeries A)} (hu : IsUniversalArc T.grading l u)
    (θ : Multiplicative Λ →* PowerSeries k) : IsUniversalArc T.grading l
      (T.act ((PowerSeries.map (algebraMap k A)).toMonoidHom.comp θ) u) := by
  intro R _ _ g
  let t : Multiplicative Λ →* PowerSeries R :=
    (PowerSeries.map (algebraMap k R)).toMonoidHom.comp θ
  let t' : Multiplicative Λ →* PowerSeries R := t.comp invMonoidHom
  have h1 : t * t' = 1 := MonoidHom.ext fun x => by simp [t', ← map_mul]
  let f := MonoidHom.mk' (T.act t) (T.act_mul t)
  have h2 (v : A →ₐ[k] R) : (pointsMap k H (PowerSeries.mapAlgHom v)
      (T.act ((PowerSeries.map (algebraMap k A)).toMonoidHom.comp θ) u))⁻¹ * g =
        f ((pointsMap k H (PowerSeries.mapAlgHom v) u)⁻¹ * T.act t' g) := by
    have h3 : ((PowerSeries.mapAlgHom v : _ →* _)).comp
        ((PowerSeries.map (algebraMap k A)).toMonoidHom.comp θ) = t :=
      MonoidHom.ext fun x => PowerSeries.ext fun n => by simp [t, PowerSeries.mapAlgHom_apply]
    rw [map_mul, map_inv, T.map_act, h3]
    exact congrArg _ (((T.act_act t t' g).symm.trans (h1 ▸ T.act_one g)).symm)
  simp only [h2]
  refine (existsUnique_congr fun v => ⟨fun h => h.act t, fun h => ?_⟩).1 (hu R (T.act t' g))
  have h3 := h.act t'
  rwa [MonoidHom.mk'_apply, ← T.act_act, mul_comm, h1, T.act_one] at h3

end PositiveGradedBialgebra
