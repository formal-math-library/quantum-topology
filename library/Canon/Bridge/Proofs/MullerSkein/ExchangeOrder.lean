import Canon.Bridge.Proofs.MullerSkein.BoxMoves
import Canon.Bridge.Proofs.MullerSkein.Value

/-!
# The straight pictures carry the orders of an exchange

In a box at two neighbouring ends at the heights `0` and `1` the picture with the second end above
gives the lift of the link at the given heights and the picture with the first end above the lift
at heights with the two ends exchanged.

## Main results

* `Canon.MarkedSurface.ExchangeBox.mk_liftTangle_neg`, `mk_liftTangle_pos`: the two classes.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} {a b : L.ends}

namespace ExchangeBox

variable (B : ExchangeBox L h a b)
variable {R : Type*} [CommRing R] (hS : S.BoundaryMarked)
  (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier) (q : Rˣ)

/-- Two choices of heights with one order of any two ends at a marked point have one class. -/
lemma mk_liftTangle_eq_of_order {g g' : Fin L.numCurves → ℝ → ℝ} {s s' : ℝ}
    (G : IsLiftHeight L g s) (G' : IsLiftHeight L g' s')
    (hord : ∀ x y : L.ends, L.endPoint x = L.endPoint y →
      (g x.1.1 (endParam x.1.2) < g y.1.1 (endParam y.1.2) ↔
        g' x.1.1 (endParam x.1.2) < g' y.1.1 (endParam y.1.2))) :
    _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q (liftTangle hS G) =
      _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q (liftTangle hS G') :=
  _root_.Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _ (isotopicB_liftTangle hS G G'
    fun i hi x j hj y e => hord ⟨(i, x), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      ⟨(j, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩ e)

variable (hp : L.endPoint a = L.endPoint b) (ha : h a.1.1 (endParam a.1.2) = 0)
  (hb : h b.1.1 (endParam b.1.2) = 1)
  (hfar : ∀ z : L.ends, L.endPoint z = L.endPoint a → z ≠ a → z ≠ b →
    6 ≤ |h z.1.1 (endParam z.1.2)|)
  (hab : a ≠ b) (H : IsLiftHeight L h r) (hr : r ≤ 1 / 4)

include hp ha hb hfar in
/-- The picture with the second end above gives the class of the lift. -/
theorem mk_liftTangle_neg :
    _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q (liftTangle hS H) =
      _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q
        (liftTangle hS (B.isLiftHeight_lineHeight hab H hr negPicture)) := by
  refine mk_liftTangle_eq_of_order hS o q H _ fun x y e => ?_
  have h0 := H.width_pos
  rw [B.lineHeight_end hab, B.lineHeight_end hab]
  have hz : negPicture.height false 0 = 0 ∧ negPicture.height true 0 = 1 :=
    ⟨rfl, endProfile_zero⟩
  rw [hz.1, hz.2]
  have out : ∀ z w : L.ends, L.endPoint z = L.endPoint w → (w = a ∨ w = b) → z ≠ a → z ≠ b →
      h z.1.1 (endParam z.1.2) ≤ -6 ∨ 6 ≤ h z.1.1 (endParam z.1.2) := fun z w e hw h1 h2 =>
    le_abs'.1 (hfar z (e.trans (hw.elim (fun hw => hw ▸ rfl) fun hw => hw ▸ hp.symm)) h1 h2)
  rcases eq_or_ne x a with rfl | hxa
  · rcases eq_or_ne y x with rfl | hya
    · simp
    rcases eq_or_ne y b with rfl | hyb
    · simp [hya, ha, hb]; linarith
    · rcases out y x e.symm (.inl rfl) hya hyb with q1 | q1 <;> simp [hya, hyb, ha]
  rcases eq_or_ne x b with rfl | hxb
  · rcases eq_or_ne y x with rfl | hyb
    · simp
    rcases eq_or_ne y a with rfl | hya
    · simp only [hxa, if_false, if_true, ha, hb]
      exact iff_of_false (by linarith) (by linarith)
    · rcases out y x e.symm (.inr rfl) hya hyb with q1 | q1 <;> simp [hxa, hya, hyb, hb] <;>
        constructor <;> intro <;> linarith
  rcases eq_or_ne y a with rfl | hya
  · rcases out x y e (.inl rfl) hxa hxb with q1 | q1 <;> simp [hxa, hxb, ha]
  rcases eq_or_ne y b with rfl | hyb
  · rcases out x y e (.inr rfl) hxa hxb with q1 | q1 <;> simp [hxa, hxb, hya, hb] <;>
      constructor <;> intro <;> linarith
  · simp [hxa, hxb, hya, hyb]

include hp ha hb hfar in
/-- The picture with the first end above gives the class of a lift with the two ends exchanged
and every other pair of ends in its order. -/
theorem mk_liftTangle_pos {h' : Fin L.numCurves → ℝ → ℝ} {r' : ℝ} (H' : IsLiftHeight L h' r')
    (hswap : h' b.1.1 (endParam b.1.2) < h' a.1.1 (endParam a.1.2))
    (hkeep : ∀ x y : L.ends, L.endPoint x = L.endPoint y → x ≠ y →
      ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      0 < (h x.1.1 (endParam x.1.2) - h y.1.1 (endParam y.1.2)) *
        (h' x.1.1 (endParam x.1.2) - h' y.1.1 (endParam y.1.2))) :
    _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q
        (liftTangle hS (B.isLiftHeight_lineHeight hab H hr posPicture)) =
      _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q (liftTangle hS H') := by
  refine mk_liftTangle_eq_of_order hS o q _ H' fun x y e => ?_
  have h0 := H.width_pos
  rw [B.lineHeight_end hab, B.lineHeight_end hab]
  have hz : posPicture.height false 0 = 1 ∧ posPicture.height true 0 = 0 :=
    ⟨endProfile_zero, rfl⟩
  rw [hz.1, hz.2]
  have out : ∀ z w : L.ends, L.endPoint z = L.endPoint w → (w = a ∨ w = b) → z ≠ a → z ≠ b →
      h z.1.1 (endParam z.1.2) ≤ -6 ∨ 6 ≤ h z.1.1 (endParam z.1.2) := fun z w e hw h1 h2 =>
    le_abs'.1 (hfar z (e.trans (hw.elim (fun hw => hw ▸ rfl) fun hw => hw ▸ hp.symm)) h1 h2)
  rcases eq_or_ne x y with rfl | hxy
  · simp
  by_cases hpair : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [hxy, hxy.symm, if_false, if_true]
    · exact iff_of_false (by linarith) (by linarith)
    · exact iff_of_true (by linarith) (by linarith)
  have hk := hkeep x y e hxy hpair
  have hiff : h x.1.1 (endParam x.1.2) < h y.1.1 (endParam y.1.2) ↔
      h' x.1.1 (endParam x.1.2) < h' y.1.1 (endParam y.1.2) := by
    constructor <;> intro h1 <;> by_contra h2
    · nlinarith [not_lt.1 h2]
    · nlinarith [not_lt.1 h2]
  rw [← hiff]
  rcases eq_or_ne x a with rfl | hxa
  · have hyb : y ≠ b := fun e' => hpair (.inl ⟨rfl, e'⟩)
    rcases out y x e.symm (.inl rfl) hxy.symm hyb with q1 | q1 <;>
      simp [hxy.symm, hyb, ha] <;> constructor <;> intro <;> linarith
  rcases eq_or_ne x b with rfl | hxb
  · have hya : y ≠ a := fun e' => hpair (.inr ⟨rfl, e'⟩)
    rcases out y x e.symm (.inr rfl) hya hxy.symm with q1 | q1 <;>
      simp [hxa, hya, hxy.symm, hb] <;> constructor <;> intro <;> linarith
  rcases eq_or_ne y a with rfl | hya
  · rcases out x y e (.inl rfl) hxa hxb with q1 | q1 <;> simp [hxa, hxb, ha] <;>
      constructor <;> intro <;> linarith
  rcases eq_or_ne y b with rfl | hyb
  · rcases out x y e (.inr rfl) hxa hxb with q1 | q1 <;> simp [hxa, hxb, hya, hb] <;>
      constructor <;> intro <;> linarith
  · simp [hxa, hxb, hya, hyb]

end ExchangeBox

end Canon.MarkedSurface

end
