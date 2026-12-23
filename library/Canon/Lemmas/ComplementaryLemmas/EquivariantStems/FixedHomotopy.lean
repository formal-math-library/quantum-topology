import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Transfer

/-!
# Geometric fixed points and powers of the Euler class

Stable maps that only act on coordinates with trivial action are homotopic through equivariant
stable maps if they are homotopic at all. Therefore an equivariant stable map whose geometric fixed
points are null-homotopic is annihilated by a power of the Euler class.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {d : ℤ × ℤ} {F G : BasedMap Coordinates Coordinates} {p n : ℕ}

lemma IsLevel.flip_mul (h : IsLevel (p, 0) (n, 0) F) : flip * F = F * flip := by
  have e (p : ℕ) : tail (p, 0) flip = flip := (tail_flip (p, 0)).trans (tail_zero flip)
  have := h flip
  rw [e, e] at this
  exact this.symm

lemma isLevel_move_pow (q : ℕ) : IsLevel (0, q) (q, 0)
    ((move ^ q : (BasedMap Coordinates Coordinates)ˣ) : BasedMap Coordinates Coordinates) := by
  induction q with
  | zero => exact isLevel_one 0
  | succ q ih =>
    have h1 : IsLevel (0, q + 1) (1, q) (move : BasedMap Coordinates Coordinates) := by
      simpa [add_comm] using isLevel_move.add (0, q)
    have h2 := ih.add (1, 0)
    rw [Prod.mk_add_mk, Prod.mk_add_mk, zero_add, add_zero] at h2
    rw [pow_succ, Units.val_mul]
    exact h2.mul h1

/-- A homotopy between maps that only act on coordinates with trivial action can be replaced by one
through such maps: coordinates with trivial action take the places of those with sign that the
homotopy moves. -/
theorem IsLevel.exists_homotopy {a : ℤ} (hd : (p : ℤ) = n + a) (hF : IsLevel (p, 0) (n, 0) F)
    (hG : IsLevel (p, 0) (n, 0) G) (h : Htp false (a, 0) F G) :
    ∃ (r : ℕ) (H : unitInterval → BasedMap Coordinates Coordinates), IsStable true (a, 0) H ∧
      (∀ t, IsLevel (p + r, 0) (n + r, 0) (H t)) ∧ H 0 = F ∧ H 1 = G := by
  obtain ⟨H, hH, rfl, rfl⟩ := h
  obtain ⟨⟨P, q⟩, ⟨N, q'⟩, ⟨hP, hq⟩, hL⟩ := hH.level
  obtain rfl : q = q' := by simpa using hq
  simp only at hP
  have e : N + p = n + P := by omega
  let m : (BasedMap Coordinates Coordinates)ˣ := move ^ q
  have hm : IsStableMap false (-(q : ℤ), q) (m : BasedMap Coordinates Coordinates) := by
    have := isStable_move_zpow q
    rwa [zpow_natCast] at this
  have hm' : IsStableMap false ((q : ℤ), -(q : ℤ))
      ((m⁻¹ : (BasedMap Coordinates Coordinates)ˣ) : BasedMap Coordinates Coordinates) := by
    have := isStable_move_zpow (-q)
    rwa [zpow_neg, zpow_natCast, neg_neg] at this
  let K (t : unitInterval) : BasedMap Coordinates Coordinates :=
    tail (n + P, 0) m * H t * tail (p + P, 0) (m⁻¹ : (BasedMap Coordinates Coordinates)ˣ)
  have hK : IsStable false (a, 0) K := (((hm.tail (n + P, 0)).reparam (u := fun _ => ())
    continuous_const).mul (f := (a - q, (q : ℤ))) (by ext <;> simp; ring) hH).mul
      (by ext <;> simp) ((hm'.tail (p + P, 0)).reparam (u := fun _ => ()) continuous_const)
  have hK' (t : unitInterval) : IsLevel (p + (P + q), 0) (n + (P + q), 0) (K t) := by
    have h1 := isLevel_tail (isLevel_move_pow q) (n + P, 0)
    have h2 := isLevel_tail (isLevel_move_pow q).inv (p + P, 0)
    have h3 := (hL t).add (p, 0)
    simp only [Prod.mk_add_mk, zero_add, add_zero, add_assoc, e, add_comm P p] at h1 h2 h3
    exact (h1.mul h3).mul h2
  have hK'' {F : BasedMap Coordinates Coordinates} (hF : IsLevel (p, 0) (n, 0) F) :
      tail (n + P, 0) m * F * tail (p + P, 0) (m⁻¹ : (BasedMap Coordinates Coordinates)ˣ) = F := by
    have h1 := hF.add (P, 0) m
    rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero] at h1
    rw [← h1, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  exact ⟨P + q, K, ⟨hK.family, hK.level, fun _ t => (hK' t).flip_mul⟩, hK', hK'' hF, hK'' hG⟩

lemma isStable_euler_pow {g : Bool} (q : ℕ) : IsStableMap g (0, -q) (place true 0 ^ q) := by
  induction q with
  | zero => exact isStable_one
  | succ q ih =>
    rw [pow_succ]
    exact ih.mul (by ext <;> simp; ring) isStable_euler

lemma places_replicate (q : ℕ) : places [] (.replicate q 0) = place true 0 ^ q := by
  simp [places]

/-- An equivariant stable map whose geometric fixed points are null-homotopic is annihilated by a
power of the Euler class. -/
theorem exists_htp_mul_pow (hF : IsStableMap true d F) (h : Htp false (d.1, 0) (fixed F) 0) :
    ∃ q : ℕ, Htp true (d.1, d.2 - q) (F * place true 0 ^ q) 0 := by
  obtain ⟨P, N, hd, hP⟩ := hF.level
  obtain ⟨r, H, hH, -, h0, h1⟩ := (isLevel_fixed (hP ()) (hF.equivariant rfl ())).exists_homotopy
    hd.1 (isLevel_zero _ _) h
  refine ⟨P.2, ?_⟩
  rw [← places_replicate, mul_zeros (hP ()) (hF.equivariant rfl ()), places_replicate]
  exact (isStable_euler_pow N.2).refl.mul (by ext <;> simp [hd.2]) ⟨H, hH, h0, h1⟩

end ComplementaryLemmas.EquivariantStems
