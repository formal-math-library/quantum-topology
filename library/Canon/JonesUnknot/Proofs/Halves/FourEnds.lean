/-
Two crossings on a disc with four ends that a least diagram does not have.
-/
import Canon.JonesUnknot.Proofs.Halves.Exchange
import Canon.JonesUnknot.Proofs.Halves.Words

/-!
# Two letters on a disc with four ends

Two crossings that are added to a disc with four ends may make a part of a diagram with more
crossings than necessary: if one crossing is added on one end and the other one on the remaining
three, then only two arcs lead out of the disc with the second crossing.

## Main result

* `RefinedNotions.JonesUnknot.isRelation_summand`: a part with two ends.
-/

namespace RefinedNotions.JonesUnknot

variable {X : Disc} {m : ℕ}

/-- One crossing is added on one end of a disc with four ends, and another one on the other three
ends. -/
theorem Disc.IsGrown.shrinks_summand (hX : X.IsGrown m) (h4 : X.rim.length = 4) (b b' : Bool) :
    (((X.attach 1 b).rotate 3).attach 3 b').Shrinks := by
  have h := exchange hX.isWellFormed (r := 1) (r' := 3) (t := 0) (q := 1) le_rfl (by omega)
    (.inl rfl) (by norm_num) (by norm_num) b b'
  have h2 : ((X.rotate 1).attach 3 b').Shrinks :=
    IsGrown.shrinks (m := max m 2) (((hX.mono (le_max_left m 2)).rotate 1).attach (by norm_num)
      (by norm_num) (by rw [length_rim_rotate, h4]; norm_num) b'
      (by rw [length_rim_attach, length_rim_rotate, h4]; exact le_max_right m 2))
      (by rw [length_rim_attach, length_rim_rotate, h4])
  refine Shrinks.congr ?_ (Setoid.symm h)
  exact ((h2.rotate _).attach ((hX.isWellFormed.rotate _).attach (by norm_num) _ |>.rotate _)
    (by norm_num) (by rw [length_rim_rotate, length_rim_attach, length_rim_rotate, h4]; norm_num)
      _).rotate _

/-- **A part with two ends** arises when one crossing is added on one end of a disc with four ends
and another one on the other three ends. -/
theorem isRelation_summand {h g : ℕ} (hh : h % 6 / 2 = 0) (hg : g / 2 = 11) :
    IsRelation 4 [h] g [] 32 := by
  intro A k hA hm
  refine ⟨by rw [hm]; exact ⟨by norm_num, by omega, trivial⟩, trivial, fun h => absurd h (by simp),
    fun _ => ?_⟩
  have key := (hA.rotate (h / 6)).shrinks_summand (by rw [Disc.length_rim_rotate, hm])
    (h % 2 == 1) (g % 2 == 1)
  rw [List.foldl_cons, List.foldl_nil, Disc.act, Disc.act, hh, show g / 6 = 3 by omega,
    show g % 6 / 2 + 1 = 3 by omega]
  exact key

end RefinedNotions.JonesUnknot
