/-
Signs and positive Laurent expressions in the development of a triangulation.
-/
import Canon.Lemmas.Cluster.Farey.Length

/-!
# Positive Laurent expressions in the development of a triangulation

An element is a positive Laurent expression of a chart if it is built by sums and products from
the variables of the darts, their inverses and the monomials in the coefficients.  No quotient of
two sums is allowed, so this is finer than the positive cone of the chart.  The coordinates of
the plain cusps of the development are, up to sign, positive Laurent expressions or zero, with
the sign of the integer coordinates: the two turns act by triangular matrices whose entries are
positive Laurent expressions.

## Main definitions

* `Cluster.Farey.Chart.IsLaurentPos`: positive Laurent expressions.
* `Cluster.Farey.Chart.LaurentSign`: zero, positive or negative Laurent, as an integer says.

## Main results

* `Cluster.Farey.Chart.laurentSign_det₂_plain`: the determinant of two plain cusps.
-/

namespace Cluster.Farey.Chart

variable {D L : Type*} [Field L] (C : Chart D L)

/-- The elements built by sums and products from the variables of the darts, their inverses and
the monomials in the coefficients. -/
inductive IsLaurentPos : L → Prop
  /-- The variable of a dart. -/
  | x (d : D) : IsLaurentPos (C.x d)
  /-- The inverse of the variable of a dart. -/
  | x_inv (d : D) : IsLaurentPos (C.x d)⁻¹
  /-- A monomial in the coefficients. -/
  | mono {m : L} (hm : m ∈ C.mono) : IsLaurentPos m
  /-- A sum. -/
  | add {a b : L} (ha : IsLaurentPos a) (hb : IsLaurentPos b) : IsLaurentPos (a + b)
  /-- A product. -/
  | mul {a b : L} (ha : IsLaurentPos a) (hb : IsLaurentPos b) : IsLaurentPos (a * b)

variable {C}

/-- A positive Laurent expression is positive. -/
theorem IsLaurentPos.mem_pos {z : L} (h : C.IsLaurentPos z) : z ∈ C.pos := by
  induction h with
  | x d => exact C.x_mem d
  | x_inv d => exact C.pos.inv_mem (C.x_mem d)
  | mono hm => exact C.mono_le hm
  | add _ _ ha hb => exact C.pos.add_mem ha hb
  | mul _ _ ha hb => exact C.pos.mul_mem ha hb

/-- One is a positive Laurent expression. -/
theorem IsLaurentPos.one : C.IsLaurentPos 1 :=
  .mono C.mono.one_mem

/-- The quotient of the variables of two darts is a positive Laurent expression. -/
theorem IsLaurentPos.x_div_x (d e : D) : C.IsLaurentPos (C.x d / C.x e) := by
  rw [div_eq_mul_inv]
  exact .mul (.x d) (.x_inv e)

/-- The inverse of a monomial is a positive Laurent expression. -/
theorem IsLaurentPos.mono_inv {m : L} (hm : m ∈ C.mono) : C.IsLaurentPos m⁻¹ :=
  .mono (C.mono_inv hm)

/-- The first corner coefficient is a positive Laurent expression. -/
theorem IsLaurentPos.cornerA (d : D) : C.IsLaurentPos (C.cornerA d) :=
  .x_div_x _ _

/-- The second corner coefficient is a positive Laurent expression. -/
theorem IsLaurentPos.cornerB (d : D) : C.IsLaurentPos (C.cornerB d) :=
  .x_div_x _ _

variable (C) in
/-- The element is zero, a positive Laurent expression or the negative of one, as the integer is
zero, positive or negative. -/
def LaurentSign (z : L) (n : ℤ) : Prop :=
  n = 0 ∧ z = 0 ∨ 0 < n ∧ C.IsLaurentPos z ∨ n < 0 ∧ C.IsLaurentPos (-z)

namespace LaurentSign

variable {z z' c : L} {n n' : ℤ}

/-- Zero has the sign of zero. -/
theorem zero : C.LaurentSign 0 0 :=
  .inl ⟨rfl, rfl⟩

/-- A positive Laurent expression has every positive sign. -/
theorem of_pos (hn : 0 < n) (h : C.IsLaurentPos z) : C.LaurentSign z n :=
  .inr (.inl ⟨hn, h⟩)

/-- The sign may be read off any positive multiple of the integer. -/
theorem pos_mul (h : C.LaurentSign z n) {k : ℤ} (hk : 0 < k) : C.LaurentSign z (k * n) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hn, hz⟩ | ⟨hn, hz⟩
  · exact .inl ⟨mul_zero k, rfl⟩
  · exact .inr (.inl ⟨mul_pos hk hn, hz⟩)
  · exact .inr (.inr ⟨mul_neg_of_pos_of_neg hk hn, hz⟩)

/-- Negation changes the sign. -/
theorem neg (h : C.LaurentSign z n) : C.LaurentSign (-z) (-n) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hn, hz⟩ | ⟨hn, hz⟩
  · exact .inl ⟨neg_zero, neg_zero⟩
  · exact .inr (.inr ⟨by omega, by rwa [neg_neg]⟩)
  · exact .inr (.inl ⟨by omega, hz⟩)

/-- A sign may be multiplied on both sides. -/
theorem unit_mul (h : C.LaurentSign z n) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    C.LaurentSign ((ε : L) * z) (ε * n) := by
  rcases hε with rfl | rfl
  · simpa using h
  · simpa using h.neg

/-- A positive Laurent factor keeps the sign. -/
theorem mul_left (h : C.LaurentSign z n) (hc : C.IsLaurentPos c) : C.LaurentSign (c * z) n := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hn, hz⟩ | ⟨hn, hz⟩
  · exact .inl ⟨rfl, mul_zero c⟩
  · exact .inr (.inl ⟨hn, hc.mul hz⟩)
  · exact .inr (.inr ⟨hn, by rw [← mul_neg]; exact hc.mul hz⟩)

/-- A factor whose inverse is a positive Laurent expression is cancelled. -/
theorem of_mul_left (h : C.LaurentSign (c * z) n) (hc : c ≠ 0) (hc' : C.IsLaurentPos c⁻¹) :
    C.LaurentSign z n := by
  simpa [← mul_assoc, inv_mul_cancel₀ hc] using h.mul_left hc'

/-- Signs of factors multiply. -/
theorem mul (h : C.LaurentSign z n) (h' : C.LaurentSign z' n') :
    C.LaurentSign (z * z') (n * n') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hn, hz⟩ | ⟨hn, hz⟩
  · exact .inl ⟨zero_mul n', zero_mul z'⟩
  · exact (h'.mul_left hz).pos_mul hn
  · have := ((h'.mul_left hz).pos_mul (show 0 < -n by omega)).neg
    simpa using this

/-- Terms that are not of opposite signs add. -/
theorem add (h : C.LaurentSign z n) (h' : C.LaurentSign z' n') (hs : 0 ≤ n * n') :
    C.LaurentSign (z + z') (n + n') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hn, hz⟩ | ⟨hn, hz⟩
  · simpa using h'
  · rcases h' with ⟨rfl, rfl⟩ | ⟨hn', hz'⟩ | ⟨hn', hz'⟩
    · exact .inr (.inl ⟨by omega, by simpa using hz⟩)
    · exact .inr (.inl ⟨by omega, hz.add hz'⟩)
    · exact absurd (mul_neg_of_pos_of_neg hn hn') (not_lt.2 hs)
  · rcases h' with ⟨rfl, rfl⟩ | ⟨hn', hz'⟩ | ⟨hn', hz'⟩
    · exact .inr (.inr ⟨by omega, by simpa using hz⟩)
    · exact absurd (mul_neg_of_neg_of_pos hn hn') (not_lt.2 hs)
    · exact .inr (.inr ⟨by omega, by rw [neg_add]; exact hz.add hz'⟩)

/-- An element with the sign of a nonzero integer, times that sign, is positive Laurent. -/
theorem sign_mul (h : C.LaurentSign z n) (hn : n ≠ 0) : C.IsLaurentPos ((n.sign : L) * z) := by
  rcases h with ⟨rfl, -⟩ | ⟨hn', hz⟩ | ⟨hn', hz⟩
  · exact absurd rfl hn
  · simpa [Int.sign_eq_one_of_pos hn'] using hz
  · simpa [Int.sign_eq_neg_one_of_neg hn'] using hz

end LaurentSign

variable (C) in
/-- For the sign `ε`, the coordinates of the vector `v` times `ε`, the second one negated, have
the signs of those of the integer vector `n`, which are not negative. -/
def InLaurentCone (ε : ℤ) (v : L × L) (n : ℤ × ℤ) : Prop :=
  C.LaurentSign ((ε : L) * v.1) (ε * n.1) ∧ C.LaurentSign (-((ε : L) * v.2)) (-(ε * n.2)) ∧
    0 ≤ ε * n.1 ∧ ε * n.2 ≤ 0

/-- A turn keeps the cone, changing the sign. -/
theorem InLaurentCone.turn {ε : ℤ} {d : D} (b : Bool) {v : L × L} {n : ℤ × ℤ}
    (h : C.InLaurentCone ε v n) :
    C.InLaurentCone (-ε) (C.act d (Farey.turn b) v) (actInt (Farey.turn b) n) := by
  obtain ⟨h1, h2, hn1, hn2⟩ := h
  cases b with
  | false =>
    rw [act_turn_false, actInt_turn_false]
    have hy : C.IsLaurentPos (C.y (C.rot d)) := .mono (C.y_mem _)
    refine ⟨?_, ?_, by simpa using hn1, by linarith⟩
    · convert h1.mul_left ((IsLaurentPos.cornerA d).mul hy) using 1
      · push_cast; ring
      · ring
    · convert h2.add (h1.mul_left ((IsLaurentPos.cornerB d).mul hy))
        (mul_nonneg (by linarith) hn1) using 1
      · push_cast; ring
      · ring
  | true =>
    rw [act_turn_true, actInt_turn_true]
    refine ⟨?_, ?_, by linarith, by linarith⟩
    · convert (h2.mul_left (IsLaurentPos.cornerA d)).add
        (h1.mul_left (IsLaurentPos.mono (C.y_mem (C.rot (C.rot d)))))
        (mul_nonneg (by linarith) hn1) using 1
      · push_cast; ring
      · ring
    · convert h2.mul_left (IsLaurentPos.cornerB d) using 1
      · push_cast; ring
      · ring

/-- Turns keep the cone. -/
theorem InLaurentCone.turns (d : D) (l : List Bool) {ε : ℤ} {v : L × L} {n : ℤ × ℤ}
    (h : C.InLaurentCone ε v n) :
    C.InLaurentCone ((-1) ^ l.length * ε) (C.act d (Farey.turns l) v)
      (actInt (Farey.turns l) n) := by
  induction l generalizing d with
  | nil => simpa [Farey.turns, act, actInt] using h
  | cons b l ih =>
    rw [Farey.turns, act_append, actInt_append]
    simpa [pow_succ, mul_comm, mul_left_comm] using (ih _).turn b

variable (C)

/-- The suffixes of normal words send the starting cusp into the cone. -/
theorem inLaurentCone_tail (d : D) (i : Fin 3) :
    C.InLaurentCone (-1) (C.act d (tail i) (0, 1)) (actInt (tail i) (0, 1)) := by
  match i with
  | 0 =>
    refine ⟨?_, ?_, by simp [tail, actInt], by simp [tail, actInt]⟩
    · simpa [tail, act, actInt] using (LaurentSign.zero (C := C))
    · simpa [tail, act, actInt] using LaurentSign.of_pos one_pos (IsLaurentPos.one (C := C))
  | 1 =>
    refine ⟨?_, ?_, by simp [tail, actInt], by simp [tail, actInt]⟩
    · simpa [tail, act, actInt] using LaurentSign.of_pos one_pos (IsLaurentPos.cornerA d)
    · simpa [tail, act, actInt] using LaurentSign.of_pos one_pos (IsLaurentPos.cornerB d)
  | 2 =>
    have h1 := C.x_ne_zero d
    have h2 := C.x_ne_zero (C.rot d)
    have h3 := C.x_ne_zero (C.rot (C.rot d))
    refine ⟨?_, ?_, by simp [tail, actInt], by simp [tail, actInt]⟩
    · have : C.cornerA d * C.cornerB (C.rot d) = 1 := by
        simp only [Chart.cornerA, Chart.cornerB, C.rot_rot_rot]
        field_simp
      simpa [tail, act, actInt, this] using
        LaurentSign.of_pos one_pos (IsLaurentPos.one (C := C))
    · have : -C.cornerA (C.rot d) + C.cornerB d * C.cornerB (C.rot d) = 0 := by
        simp only [Chart.cornerA, Chart.cornerB, C.rot_rot_rot]
        field_simp
        ring
      simpa [tail, act, actInt, this] using (LaurentSign.zero (C := C))

/-- The first coordinate of a developed cusp has the sign of that of the integer cusp. -/
theorem laurentSign_act_fst (d : D) (w : List Move) :
    C.LaurentSign (C.act d w (0, 1)).1 (actInt w (0, 1)).1 := by
  obtain ⟨p, l, i, -, η, hη, m, hm, ha, hi⟩ := C.exists_sim_normalWord d w
  suffices h : C.LaurentSign (C.act d (normalWord p l i) (0, 1)).1
      (actInt (normalWord p l i) (0, 1)).1 by
    rw [ha, hi]
    simpa [mul_assoc] using (h.mul_left (.mono hm)).unit_mul hη
  have key : ∀ e : D, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      C.InLaurentCone ε (C.act e (turns l ++ tail i) (0, 1))
        (actInt (turns l ++ tail i) (0, 1)) := fun e => by
    refine ⟨_, ?_, by
      rw [act_append, actInt_append]; exact (C.inLaurentCone_tail _ i).turns e l⟩
    rcases neg_one_pow_eq_or ℤ l.length with h | h <;> simp [h]
  cases p with
  | false =>
    obtain ⟨ε, hε, h, -⟩ := key d
    rcases hε with rfl | rfl
    · simpa [normalWord] using h
    · simpa [normalWord] using h.neg
  | true =>
    obtain ⟨ε, hε, -, h, -⟩ := key (C.glue d)
    have h' : C.LaurentSign (-(C.act (C.glue d) (turns l ++ tail i) (0, 1)).2)
        (-(actInt (turns l ++ tail i) (0, 1)).2) := by
      rcases hε with rfl | rfl
      · simpa using h
      · simpa using h.neg
    simpa [normalWord, act, actInt] using h'

/-- Moving two vectors by a common word keeps the sign of their determinant. -/
theorem laurentSign_det₂_act_iff (d : D) (w : List Move) {u v : L × L} {n k : ℤ × ℤ} :
    C.LaurentSign (det₂ (C.act d w u) (C.act d w v)) (det₂ (actInt w n) (actInt w k)) ↔
      C.LaurentSign (det₂ u v) (det₂ n k) := by
  rw [C.det₂_act, det₂_actInt]
  refine ⟨fun h => h.of_mul_left ?_ ?_, fun h =>
    h.mul_left ((IsLaurentPos.x_div_x _ _).mul (.mono (C.weight_mem d w)))⟩
  · exact mul_ne_zero (div_ne_zero (C.x_ne_zero _) (C.x_ne_zero _))
      (C.mono_ne_zero (C.weight_mem d w))
  · rw [mul_inv, inv_div]
    exact (IsLaurentPos.x_div_x _ _).mul (IsLaurentPos.mono_inv (C.weight_mem d w))

/-- The determinant of two plain cusps has the sign of that of their integer vectors. -/
theorem laurentSign_det₂_plain (d : D) (w w' : List Move) :
    C.LaurentSign (det₂ (C.act d w (0, 1)) (C.act d w' (0, 1)))
      (det₂ (actInt w (0, 1)) (actInt w' (0, 1))) := by
  obtain ⟨-, ε, hε, m, hm, ha, hi⟩ : C.Sim d w' (w ++ (wordInv w ++ w')) := by
    simpa using ((C.sim_append_wordInv d w).append_right w').symm
  have h : C.LaurentSign (det₂ (C.act d w (0, 1)) (C.act d (w ++ (wordInv w ++ w')) (0, 1)))
      (det₂ (actInt w (0, 1)) (actInt (w ++ (wordInv w ++ w')) (0, 1))) := by
    rw [act_append, actInt_append, laurentSign_det₂_act_iff]
    convert (C.laurentSign_act_fst (C.dest d w) (wordInv w ++ w')).neg using 1 <;> simp [det₂]
  rw [ha, hi]
  convert (h.mul_left (.mono hm)).unit_mul hε using 1 <;> simp only [det₂] <;> ring

end Cluster.Farey.Chart
