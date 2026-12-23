/-
The identity behind the invariance of shadow sums under the third move.
-/
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The identity of the third move

An alternating closed function `F` of four points, invariant under two maps `u` and `w` which are
their own inverses, gives the two sides of a slid triangle equal weights: the twelve corners on
either side differ by seven boundaries of five points and by pairs of corners that `u` or `w`
carry onto each other.

## Main results

* `Canon.triangle_identity_odd`, `Canon.triangle_identity_even`
-/

namespace Canon

section

variable {Y A : Type*} [AddCommGroup A] {F : Y → Y → Y → Y → A}
  (swap0 : ∀ a b c d, F a b c d + F b a c d = 0) (swap1 : ∀ a b c d, F a b c d + F a c b d = 0)
  (swap2 : ∀ a b c d, F a b c d + F a b d c = 0) (zero₀₁ : ∀ a c d, F a a c d = 0)
  (closed : ∀ a b c d e, F b c d e - F a c d e + F a b d e - F a b c e + F a b c d = 0)
  {ξ o n k : Y} {s u w : Y → Y} (uu : ∀ a, u (u a) = a) (ww : ∀ a, w (w a) = a)
  (un : u n = n) (wk : w k = k)
include swap0 swap1 swap2 zero₀₁ closed uu ww un wk

omit ww wk in
/-- The weights of the two sides of a slid triangle agree, for the first order of its two lower
strands. -/
theorem triangle_identity_odd (hu : ∀ a b c d, F (u a) (u b) (u c) (u d) = F a b c d) :
    (F ξ (u ξ) n (u o) -
      F ξ (u (s ξ)) n (u o) -
      F ξ ξ n o +
      F ξ (s ξ) n o) +
    (F ξ (w (s ξ)) k (w o) -
      F ξ (w ξ) k (w o) -
      F ξ (s ξ) k o +
      F ξ ξ k o) +
    (F ξ (u (w ξ)) n (u k) -
      F ξ (u ξ) n (u k) -
      F ξ (w ξ) n k +
      F ξ ξ n k) =
    (F ξ (u (w ξ)) n (u (w o)) -
      F ξ (u (w (s ξ))) n (u (w o)) -
      F ξ (w ξ) n (w o) +
      F ξ (w (s ξ)) n (w o)) +
    (F ξ (u (w (s ξ))) (u k) (u (w o)) -
      F ξ (u (w ξ)) (u k) (u (w o)) -
      F ξ (u (s ξ)) (u k) (u o) +
      F ξ (u ξ) (u k) (u o)) +
    (F ξ (u (w (s ξ))) n (u k) -
      F ξ (u (s ξ)) n (u k) -
      F ξ (w (s ξ)) n k +
      F ξ (s ξ) n k) := by
  have i1 : F ξ (s ξ) o n = F (u ξ) (u (s ξ)) (u o) n := by
    simpa only [uu, un] using (hu ξ (s ξ) o n).symm
  have i2 : F ξ (u (w (s ξ))) n (u (w o)) = F (u ξ) (w (s ξ)) n (w o) := by
    simpa only [uu, un] using (hu ξ (u (w (s ξ))) n (u (w o))).symm
  have i3 : F ξ (u (w (s ξ))) (u (w o)) (u k) = F (u ξ) (w (s ξ)) (w o) k := by
    simpa only [uu, un] using (hu ξ (u (w (s ξ))) (u (w o)) (u k)).symm
  have i4 : F ξ (u (s ξ)) (u o) (u k) = F (u ξ) (s ξ) o k := by
    simpa only [uu, un] using (hu ξ (u (s ξ)) (u o) (u k)).symm
  have i5 : F ξ (u ξ) (u o) (u k) = F (u ξ) ξ o k := by
    simpa only [uu, un] using (hu ξ (u ξ) (u o) (u k)).symm
  have i6 : F ξ (u (w (s ξ))) n (u k) = F (u ξ) (w (s ξ)) n k := by
    simpa only [uu, un] using (hu ξ (u (w (s ξ))) n (u k)).symm
  have i7 : F ξ (s ξ) n k = F (u ξ) (u (s ξ)) n (u k) := by
    simpa only [uu, un] using (hu ξ (s ξ) n k).symm
  have i8 : F (u ξ) n k (w o) = F ξ n (u k) (u (w o)) := by
    simpa only [uu, un] using (hu (u ξ) n k (w o)).symm
  have i9 : F (u (w ξ)) n (u (w o)) (u k) = F (w ξ) n (w o) k := by
    simpa only [uu, un] using (hu (u (w ξ)) n (u (w o)) (u k)).symm
  have i10 : F ξ (u ξ) (u (s ξ)) (u k) = F (u ξ) ξ (s ξ) k := by
    simpa only [uu, un] using (hu ξ (u ξ) (u (s ξ)) (u k)).symm
  have i11 : F ξ (s ξ) (u ξ) o = F (u ξ) (u (s ξ)) ξ (u o) := by
    simpa only [uu, un] using (hu ξ (s ξ) (u ξ) o).symm
  linear_combination (norm := abel)
    - (zero₀₁ ξ n o) + (swap2 ξ (s ξ) n o) - (swap2 ξ (s ξ) k o) + (zero₀₁ ξ k o) +
    (zero₀₁ ξ n k) - (swap2 ξ (u (w (s ξ))) (u k) (u (w o))) + (swap2 ξ (u (w ξ)) (u k) (u
    (w o))) + (swap2 ξ (u (s ξ)) (u k) (u o)) - (swap2 ξ (u ξ) (u k) (u o)) - (closed (u
    ξ) (w (s ξ)) n k (w o)) - (closed ξ (u (w ξ)) n (u (w o)) (u k)) + (closed ξ (w (s ξ))
    n k (w o)) - (closed ξ (w ξ) n k (w o)) - (closed ξ (u ξ) (u (s ξ)) n (u k)) + (closed
    ξ (s ξ) (u ξ) o k) + (closed ξ (u ξ) (u (s ξ)) n (u o)) - (i1) - (swap2 (u ξ) (u (s
    ξ)) (u o) n) + (i2) + (i3) + (swap2 (u ξ) (w (s ξ)) (w o) k) - (i4) - (swap0 (u ξ) (s
    ξ) o k) + (i5) + (swap0 (u ξ) ξ o k) - (i6) - (i7) - (i8) - (swap2 ξ n (u k) (u (w
    o))) + (i9) + (swap2 (w ξ) n (w o) k) - (i10) - (swap0 (u ξ) ξ (s ξ) k) + (swap1 ξ (u
    ξ) (s ξ) k) - (i11) - (swap1 (u ξ) (u (s ξ)) ξ (u o)) + (swap0 (u ξ) ξ (u (s ξ)) (u
    o))

omit uu un in
/-- The weights of the two sides of a slid triangle agree, for the second order of its two lower
strands. -/
theorem triangle_identity_even (hw : ∀ a b c d, F (w a) (w b) (w c) (w d) = F a b c d) :
    (F ξ (u ξ) n (u o) -
      F ξ (u (s ξ)) n (u o) -
      F ξ ξ n o +
      F ξ (s ξ) n o) +
    (F ξ (w (s ξ)) k (w o) -
      F ξ (w ξ) k (w o) -
      F ξ (s ξ) k o +
      F ξ ξ k o) +
    (F ξ (w ξ) k (w n) -
      F ξ (w (u ξ)) k (w n) -
      F ξ ξ k n +
      F ξ (u ξ) k n) =
    (F ξ (w (u ξ)) (w n) (w (u o)) -
      F ξ (w (u (s ξ))) (w n) (w (u o)) -
      F ξ (w ξ) (w n) (w o) +
      F ξ (w (s ξ)) (w n) (w o)) +
    (F ξ (w (u (s ξ))) k (w (u o)) -
      F ξ (w (u ξ)) k (w (u o)) -
      F ξ (u (s ξ)) k (u o) +
      F ξ (u ξ) k (u o)) +
    (F ξ (w (s ξ)) k (w n) -
      F ξ (w (u (s ξ))) k (w n) -
      F ξ (s ξ) k n +
      F ξ (u (s ξ)) k n) := by
  have i1 : F ξ (u (s ξ)) n (u o) = F (w ξ) (w (u (s ξ))) (w n) (w (u o)) := by
    simpa only [ww, wk] using (hw ξ (u (s ξ)) n (u o)).symm
  have i2 : F ξ (w (s ξ)) k (w o) = F (w ξ) (s ξ) k o := by
    simpa only [ww, wk] using (hw ξ (w (s ξ)) k (w o)).symm
  have i3 : F ξ (w ξ) k (w o) = F (w ξ) ξ k o := by
    simpa only [ww, wk] using (hw ξ (w ξ) k (w o)).symm
  have i4 : F ξ (w (u ξ)) k (w n) = F (w ξ) (u ξ) k n := by
    simpa only [ww, wk] using (hw ξ (w (u ξ)) k (w n)).symm
  have i5 : F ξ (w (u ξ)) (w (u o)) (w n) = F (w ξ) (u ξ) (u o) n := by
    simpa only [ww, wk] using (hw ξ (w (u ξ)) (w (u o)) (w n)).symm
  have i6 : F ξ (w ξ) (w o) (w n) = F (w ξ) ξ o n := by
    simpa only [ww, wk] using (hw ξ (w ξ) (w o) (w n)).symm
  have i7 : F ξ (w (s ξ)) (w o) (w n) = F (w ξ) (s ξ) o n := by
    simpa only [ww, wk] using (hw ξ (w (s ξ)) (w o) (w n)).symm
  have i8 : F ξ (w (u ξ)) k (w (u o)) = F (w ξ) (u ξ) k (u o) := by
    simpa only [ww, wk] using (hw ξ (w (u ξ)) k (w (u o))).symm
  have i9 : F ξ (u (s ξ)) (u o) k = F (w ξ) (w (u (s ξ))) (w (u o)) k := by
    simpa only [ww, wk] using (hw ξ (u (s ξ)) (u o) k).symm
  have i10 : F ξ (s ξ) n k = F (w ξ) (w (s ξ)) (w n) k := by
    simpa only [ww, wk] using (hw ξ (s ξ) n k).symm
  have i11 : F ξ (u (s ξ)) n k = F (w ξ) (w (u (s ξ))) (w n) k := by
    simpa only [ww, wk] using (hw ξ (u (s ξ)) n k).symm
  have i12 : F ξ (s ξ) (w ξ) k = F (w ξ) (w (s ξ)) ξ k := by
    simpa only [ww, wk] using (hw ξ (s ξ) (w ξ) k).symm
  have i13 : F ξ (s ξ) (w ξ) n = F (w ξ) (w (s ξ)) ξ (w n) := by
    simpa only [ww, wk] using (hw ξ (s ξ) (w ξ) n).symm
  have i14 : F ξ k (w (u o)) (w n) = F (w ξ) k (u o) n := by
    simpa only [ww, wk] using (hw ξ k (w (u o)) (w n)).symm
  have i15 : F ξ n (u o) k = F (w ξ) (w n) (w (u o)) k := by
    simpa only [ww, wk] using (hw ξ n (u o) k).symm
  linear_combination (norm := abel)
    - (zero₀₁ ξ n o) + (swap2 ξ (s ξ) n o) - (swap2 ξ (s ξ) k o) + (zero₀₁ ξ k o) -
    (zero₀₁ ξ k n) + (swap2 ξ (u ξ) k n) - (swap2 ξ (w (u ξ)) (w n) (w (u o))) + (swap2 ξ
    (w (u (s ξ))) (w n) (w (u o))) + (swap2 ξ (w ξ) (w n) (w o)) - (swap2 ξ (w (s ξ)) (w
    n) (w o)) + (swap2 ξ (u (s ξ)) k (u o)) - (swap2 ξ (u ξ) k (u o)) + (swap2 ξ (s ξ) k
    n) - (swap2 ξ (u (s ξ)) k n) + (closed ξ (s ξ) (w ξ) o k) - (closed ξ (s ξ) (w ξ) o n)
    - (closed ξ (w (u (s ξ))) k (w (u o)) (w n)) + (closed (u ξ) (w ξ) n (u o) k) +
    (closed ξ (u ξ) n (u o) k) + (closed (w ξ) (w (u (s ξ))) k (w (u o)) (w n)) + (closed
    ξ (w ξ) (w (s ξ)) k (w n)) - (i1) - (swap2 (w ξ) (w (u (s ξ))) (w n) (w (u o))) + (i2)
    + (swap0 (w ξ) (s ξ) k o) - (swap2 (s ξ) (w ξ) k o) - (i3) - (swap0 (w ξ) ξ k o) +
    (swap2 ξ (w ξ) k o) - (i4) - (swap0 (w ξ) (u ξ) k n) + (swap2 (u ξ) (w ξ) k n) + (i5)
    + (swap0 (w ξ) (u ξ) (u o) n) - (swap2 (u ξ) (w ξ) (u o) n) - (i6) - (swap0 (w ξ) ξ o
    n) + (i7) + (swap0 (w ξ) (s ξ) o n) + (i8) + (swap0 (w ξ) (u ξ) k (u o)) - (swap2 (u
    ξ) (w ξ) k (u o)) - (i9) - (swap2 (w ξ) (w (u (s ξ))) (w (u o)) k) - (i10) - (swap2 (w
    ξ) (w (s ξ)) (w n) k) + (i11) + (swap2 (w ξ) (w (u (s ξ))) (w n) k) + (i12) + (swap1
    (w ξ) (w (s ξ)) ξ k) - (swap0 (w ξ) ξ (w (s ξ)) k) - (i13) - (swap1 (w ξ) (w (s ξ)) ξ
    (w n)) + (swap0 (w ξ) ξ (w (s ξ)) (w n)) - (i14) - (swap1 (w ξ) k (u o) n) + (swap2 (w
    ξ) (u o) k n) - (swap1 (w ξ) (u o) n k) + (i15) + (swap1 (w ξ) (w n) (w (u o)) k) -
    (swap2 (w ξ) (w (u o)) (w n) k) + (swap1 (w ξ) (w (u o)) k (w n))

end

end Canon
