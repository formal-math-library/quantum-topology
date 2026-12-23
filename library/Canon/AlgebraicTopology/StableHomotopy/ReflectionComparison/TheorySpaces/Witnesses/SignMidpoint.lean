import Canon.Lemmas.StableHomotopy.EquivariantFiberExact
import Canon.Lemmas.StableHomotopy.SwapAveraging

/-!
# Evaluation of a loop of the sign representation at its fixed point

The reflection of the sphere `S^σ` fixes the midpoint of the loop parameter, so that the value of a
loop there is an equivariant map `Ω^σ Y → Y`.

## Main definitions

* `GSpectrum.signMidpoint Y`: this map.
-/

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace GSpectrum

/-- The midpoint of the interval. -/
def midpoint : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The reflection fixes the midpoint. -/
theorem signReflection_midpoint (g : ℤˣ) : signReflection g midpoint = midpoint := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · exact Subtype.ext (sub_half 1)

/-- The value of a loop at a time. -/
def loopValue (Y : SequentialSpectrum.{0}) (t : I) : Y.loop ⟶ Y where
  app n := ⟨fun p : Path (Y.base n) (Y.base n) => p t,
    continuous_eval.comp (continuous_id.prodMk continuous_const)⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The value of a loop at its midpoint, the fixed point of the reflection. -/
def signMidpoint (Y : GSpectrum.{0} ℤˣ) : Y.signLoop ⟶ Y :=
  ⟨loopValue Y.toSequentialSpectrum midpoint, fun n g (p : Path (Y.base n) (Y.base n)) =>
    congrArg (fun t => Y.act n g (p t)) (signReflection_midpoint g)⟩

/-- The values of the loops at the midpoint are null-homotopic without the action. -/
theorem hoForget_map_signMidpoint (Y : GSpectrum.{0} ℤˣ) :
    hoForget.map ((toBorelHomotopyCategory ℤˣ).map (signMidpoint Y)) = 0 := by
  let h : SequentialSpectrum.Homotopy (loopValue Y.toSequentialSpectrum midpoint) 0 :=
    .ofLevelwise (fun n => ⟨fun q : Path (Y.base n) (Y.base n) × I => q.1 (midpoint * σ q.2),
        continuous_eval.comp (continuous_fst.prodMk (continuous_const.mul
          (unitInterval.continuous_symm.comp continuous_snd)))⟩)
      (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun n p => congrArg (p : Path (Y.base n) (Y.base n)) (by simp))
      fun n p => (congrArg (p : Path (Y.base n) (Y.base n)) (by simp)).trans
        (p : Path (Y.base n) (Y.base n)).source
  exact h.eq_in_ho.trans (Functor.map_zero _ _ _)

end GSpectrum
