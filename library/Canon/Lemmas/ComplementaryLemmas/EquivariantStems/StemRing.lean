import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Stems

/-!
# The graded ring of stable stems

The composition product of stable stems is associative with unit, additive in both factors, and
graded commutative up to the classes of the two reflections.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {g : Bool} {d d' e e' f f' k : ℤ × ℤ} {F F' G G' : BasedMap Coordinates Coordinates}

namespace Stem

lemma mk_congr (h : F = G) {hF : IsStableMap g d F} {hG : IsStableMap g d G} : mk F hF = mk G hG :=
  congrArg (Quotient.mk _) (Subtype.ext h)

/-- A class regarded in an equal degree. -/
def cast (h : d = e) : Stem g d → Stem g e :=
  Quotient.map (fun F => ⟨F.1, h ▸ F.2⟩) fun _ _ hF => h ▸ hF

@[simp] lemma cast_rfl (x : Stem g d) : cast rfl x = x := by
  induction x using Stem.ind
  rfl

@[simp] lemma cast_cast (h : d = e) (h' : e = f) (x : Stem g d) :
    cast h' (cast h x) = cast (h.trans h') x := by
  subst h h'; simp

lemma cast_add (h : d = e) (x y : Stem g d) : cast h (x + y) = cast h x + cast h y := by
  subst h; simp

@[simp] lemma cast_comp (h : d + e = f) (h' : f = k) (x : Stem g d) (y : Stem g e) :
    cast h' (comp h x y) = comp (h.trans h') x y := by
  subst h'; simp

@[simp] lemma comp_cast_left (h : d' + e = f) (h' : d = d') (x : Stem g d) (y : Stem g e) :
    comp h (cast h' x) y = comp (by rw [h', h]) x y := by
  subst h'; simp

@[simp] lemma comp_cast_right (h : d + e' = f) (h' : e = e') (x : Stem g d) (y : Stem g e) :
    comp h x (cast h' y) = comp (by rw [h', h]) x y := by
  subst h'; simp

lemma comp_assoc {a b : ℤ × ℤ} (h : d + e = a) (h₁ : a + f = k) (h₂ : e + f = b) (h₃ : d + b = k)
    (x : Stem g d) (y : Stem g e) (z : Stem g f) :
    comp h₁ (comp h x y) z = comp h₃ x (comp h₂ y z) := by
  induction x using Stem.ind
  induction y using Stem.ind
  induction z using Stem.ind
  exact mk_congr (mul_assoc _ _ _)

/-- The unit, in a degree equal to `0`. -/
def one (g : Bool) (h : d = 0) : Stem g d := mk 1 (h ▸ isStable_one)

@[simp] lemma cast_one (h : d = 0) (h' : d = e) : cast h' (one g h) = one g (h'.symm.trans h) := rfl

@[simp] lemma comp_one (h : d + e = f) (h' : e = 0) (x : Stem g d) :
    comp h x (one g h') = cast (by rw [← h, h', add_zero]) x := by
  induction x using Stem.ind
  exact mk_congr (mul_one _)

@[simp] lemma one_comp (h : d + e = f) (h' : d = 0) (x : Stem g e) :
    comp h (one g h') x = cast (by rw [← h, h', zero_add]) x := by
  induction x using Stem.ind
  exact mk_congr (one_mul _)

/-- Composition with `k.1` reflections of a coordinate with trivial action and `k.2` reflections of
a coordinate with sign. -/
def twist (k : ℤ × ℤ) : Stem g d → Stem g d :=
  Quotient.map (fun F => ⟨F.1 * signs k, F.2.mul (add_zero d) (isStable_signs k)⟩)
    fun _ _ h => h.mul (add_zero d) (isStable_signs (g := g) k).refl

lemma twist_twist (k l : ℤ × ℤ) (x : Stem g d) : twist k (twist l x) = twist (l + k) x := by
  induction x using Stem.ind
  exact mk_congr (by rw [signs_add, mul_assoc])

lemma twist_congr {k l : ℤ × ℤ} (h : Even (k.1 + l.1)) (h' : Even (k.2 + l.2)) (x : Stem g d) :
    twist k x = twist l x := by
  induction x using Stem.ind
  exact mk_congr (by rw [signs_congr h h'])

@[simp] lemma twist_zero (x : Stem g d) : twist 0 x = x := by
  induction x using Stem.ind
  exact mk_congr (by simp [signs, sgn_of_even])

@[simp] lemma twist_zero' (x : Stem g d) : twist (0, 0) x = x := twist_zero x

@[simp] lemma twist_self (k : ℤ × ℤ) (x : Stem g d) : twist k (twist k x) = x := by
  rw [twist_twist, twist_congr (l := 0) ⟨k.1, by simp⟩ ⟨k.2, by simp⟩, twist_zero]

@[simp] lemma cast_twist (h : d = e) (k : ℤ × ℤ) (x : Stem g d) :
    cast h (twist k x) = twist k (cast h x) := by
  subst h; simp

lemma twist_add (k : ℤ × ℤ) (x y : Stem g d) : twist k (x + y) = twist k x + twist k y := by
  have h (z : Stem g d) : twist k z = comp (add_zero d) z (mk (signs k) (isStable_signs k)) := by
    induction z using Stem.ind
    rfl
  rw [h, h, h, add_comp]

@[simp] lemma comp_twist_right (h : d + e = f) (k : ℤ × ℤ) (x : Stem g d) (y : Stem g e) :
    comp h x (twist k y) = twist k (comp h x y) := by
  induction x using Stem.ind
  induction y using Stem.ind
  exact mk_congr (mul_assoc _ _ _).symm

@[simp] lemma comp_twist_left (h : d + e = f) (k : ℤ × ℤ) (x : Stem g d) (y : Stem g e) :
    comp h (twist k x) y = twist k (comp h x y) := by
  induction x using Stem.ind with | h F hF => ?_
  induction y using Stem.ind with | h G hG => ?_
  refine mk_eq_iff.2 ?_
  have := hF.refl.mul h (htp_signs_comm k hG)
  rw [← mul_assoc, ← mul_assoc] at this
  exact this.symm

/-- Graded commutativity of the stable stems. -/
theorem comp_comm (h : d + e = f) (x : Stem g d) (y : Stem g e) :
    comp h x y = twist (d.1 * e.1, d.2 * e.2) (comp ((add_comm e d).trans h) y x) := by
  subst h
  induction x using Stem.ind with | h F hF => ?_
  induction y using Stem.ind with | h G hG => ?_
  exact mk_eq_iff.2 (htp_comm hF hG)

end Stem

end ComplementaryLemmas.EquivariantStems
