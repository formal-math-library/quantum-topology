import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.StemRing

/-!
# Forgetting the involution

An equivariant stable map is a stable map. Without the involution a coordinate with sign can be
exchanged for a coordinate with trivial action, so that the two kinds of reflections agree.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {d e f : ℤ × ℤ} {F G : BasedMap Coordinates Coordinates}

lemma IsStable.forget {T : Type*} [TopologicalSpace T] {H : T → BasedMap Coordinates Coordinates}
    (h : IsStable true d H) : IsStable false d H := ⟨h.family, h.level, fun h => by cases h⟩

namespace Stem

/-- The underlying class of an equivariant class. -/
def forget : Stem true d → Stem false d :=
  Quotient.map (fun F => ⟨F.1, F.2.forget⟩) fun _ _ h => by
    obtain ⟨H, hH, h⟩ := h
    exact ⟨H, hH.forget, h⟩

lemma forget_mk (hF : IsStableMap true d F) : (mk F hF).forget = mk F hF.forget := rfl

lemma forget_comp (h : d + e = f) (x : Stem true d) (y : Stem true e) :
    (comp h x y).forget = comp h x.forget y.forget := by
  induction x using Stem.ind
  induction y using Stem.ind
  rfl

lemma forget_one (h : d = 0) : (one true h).forget = one false h := rfl

lemma forget_cast (h : d = e) (x : Stem true d) : (cast h x).forget = cast h x.forget := by
  subst h; simp

lemma forget_twist (k : ℤ × ℤ) (x : Stem true d) : (twist k x).forget = twist k x.forget := by
  induction x using Stem.ind
  rfl

lemma forget_add (x y : Stem true d) : (x + y).forget = x.forget + y.forget := by
  induction x using Stem.ind
  induction y using Stem.ind
  rfl

end Stem

/-- The first coordinate with sign is made the first coordinate with trivial action. -/
def move : (BasedMap Coordinates Coordinates)ˣ where
  val := ofFun (signDir.symm.trans trivDir)
  inv := ofFun (trivDir.symm.trans signDir)
  val_inv := by rw [mul_def, ofFun_comp]; exact congrArg ofFun (funext fun e => by simp)
  inv_val := by rw [mul_def, ofFun_comp]; exact congrArg ofFun (funext fun e => by simp)

lemma move_place (s : ℝ) :
    (move : BasedMap Coordinates Coordinates) * place true s = place false s := rfl

lemma isLevel_move : IsLevel (0, 1) (1, 0) (move : BasedMap Coordinates Coordinates) := fun K => by
  refine ext_place true fun s => ?_
  have h1 : tail (0, 1) K = shift signDir K := tail_sign K
  have h2 : tail (1, 0) K = shift trivDir K := tail_triv K
  rw [mul_assoc, mul_assoc, h1, h2, move_place]
  have h3 := shift_mul_place true s K
  have h4 := shift_mul_place false s K
  change shift signDir K * _ = _ at h3
  change shift trivDir K * _ = _ at h4
  rw [h3, h4, ← mul_assoc, move_place]

lemma IsLevel.inv {P N : ℕ × ℕ} {u : (BasedMap Coordinates Coordinates)ˣ}
    (h : IsLevel P N (u : BasedMap Coordinates Coordinates)) :
    IsLevel N P ((u⁻¹ : (BasedMap Coordinates Coordinates)ˣ) : BasedMap Coordinates Coordinates) :=
  fun K => by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_assoc, Units.mul_inv, mul_one]

lemma isStable_move : IsStableMap false (-1, 1) (move : BasedMap Coordinates Coordinates) where
  family := isFamily_const (continuous_extend_homeomorph (signDir.symm.trans trivDir))
  level := ⟨(0, 1), (1, 0), by simp, fun _ => isLevel_move⟩
  equivariant h := by cases h

lemma isStable_move_inv : IsStableMap false (1, -1)
    ((move⁻¹ : (BasedMap Coordinates Coordinates)ˣ) : BasedMap Coordinates Coordinates) where
  family := isFamily_const (continuous_extend_homeomorph (trivDir.symm.trans signDir))
  level := ⟨(1, 0), (0, 1), by simp, fun _ => isLevel_move.inv⟩
  equivariant h := by cases h

lemma isStable_move_zpow (n : ℤ) : IsStableMap false (-n, n)
    ((move ^ n : (BasedMap Coordinates Coordinates)ˣ) : BasedMap Coordinates Coordinates) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, neg_zero]; exact isStable_one
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul]
    exact ih.mul (by refine Prod.ext ?_ ?_ <;> simp; ring) isStable_move
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul]
    exact ih.mul (by refine Prod.ext ?_ ?_ <;> simp <;> ring) isStable_move_inv

lemma move_mul_reflect : (move : BasedMap Coordinates Coordinates) * reflect true =
    reflect false * (move : BasedMap Coordinates Coordinates) := by
  refine ext_place true fun s => ?_
  have h (b : Bool) : reflect b * place b s = place b (-s) := BasedMap.ext fun e =>
    first_coe (c := dir b) (k := ofFun fun s => -s) rfl e
  rw [mul_assoc, mul_assoc, h, move_place, move_place, h]

/-- Without the involution, the two kinds of reflections are homotopic. -/
lemma htp_reflect : Htp false 0 (reflect true) (reflect false) := by
  have h1 := htp_reflect_comm (g := false) false isStable_move
  have h2 := isStable_move_inv.refl.mul (f := 0) (by simp) h1
  rw [← move_mul_reflect, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at h2
  exact h2.symm

namespace Stem

/-- Without the involution, a twist only depends on the parity of the number of reflections. -/
lemma twist_false {k l : ℤ × ℤ} (h : Even (k.1 + k.2 + (l.1 + l.2))) (x : Stem false d) :
    twist k x = twist l x := by
  have key (n : ℤ) : Htp false 0 (sgn true n) (sgn false n) := by
    unfold sgn
    split_ifs
    exacts [isStable_one.refl, htp_reflect]
  have key' (k : ℤ × ℤ) : Htp false 0 (signs k) (sgn false (k.1 + k.2)) := by
    rw [sgn_add]
    exact (isStable_sgn false k.1).refl.mul (zero_add 0) (key k.2)
  induction x using Stem.ind with | h F hF => ?_
  refine mk_eq_iff.2 (hF.refl.mul (add_zero d) ((key' k).trans ?_))
  rw [sgn_congr h]
  exact (key' l).symm

end Stem

end ComplementaryLemmas.EquivariantStems
