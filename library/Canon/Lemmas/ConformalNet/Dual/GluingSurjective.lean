/-
The black gluing interval.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.Gluing

/-!
# The black gluing interval

The gluing interval fills the black gluing interval.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

/-- Reflecting the gluing interval onto the black side is onto. -/
theorem map_toGluingBlack_surjective (T : Net) :
    Function.Surjective (T.map toGluingBlack) := by
  intro w
  let g : Interval.Emb gluingBlack gluingInterval := Interval.Emb.reflect 1
    (by norm_num [gluingInterval, gluingBlack]) (by norm_num [gluingInterval, gluingBlack])
  refine ⟨T.map g w, ?_⟩
  rw [← T.map_comp, T.map_congr (g := Interval.Emb.id gluingBlack)
    (fun t => sub_sub_cancel (1 : ℝ) (t : ℝ)), T.map_id]

end Net

end ConformalNet
