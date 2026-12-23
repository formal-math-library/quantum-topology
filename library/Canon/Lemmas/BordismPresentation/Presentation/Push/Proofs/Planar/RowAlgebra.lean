/-
Group algebra of the twists of intervals along a row of handles.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.StarAlgebra

/-!
# Intervals along a row of handles, in a group

The elements `I s t` stand for the twists of the intervals of the ends of a row of pairs, the
pair `j` at `2 * j` and `2 * j + 1`, and `b j` for the loop of the handle `j`.  The torus relation
at a handle, with one letter in front of or behind its pair, turns each lantern into an
expression of a longer interval by shorter ones, the loops and the ends.  So when neighbouring
handles are linked all intervals lie in the group which these generate.

## Main definitions

* `Push.halfSquare`, `Push.skipElement`, `Push.crossElement`, `Push.joinElement`: the words used.
* `Push.IsHandle`, `Push.IsLinked`, `Push.IsHandleRow`: the relations.

## Main results

* `Push.eq_conj_of_lantern`: the lantern of a torus moves the skipped pair to the last.
* `Push.IsHandle.map`, `Push.IsLinked.map`: images of the relations.
* `Push.IsHandleRow.interval_mem`: the intervals are generated.
-/

namespace BordismPresentation.Push

open MappingClass

variable {G : Type*} [Group G] {b d f y : G}

/-- The square of the half twist of a loop and two tubes. -/
def halfSquare (b d f : G) : G :=
  b * (d * f) * b * (d * f) * (b * (d * f) * b * (d * f))

/-- The third power of a braiding chain is the product there and back times the square. -/
theorem chain_cube (hd : d * b * d = b * d * b) :
    (d * b) ^ 3 = b * (d * d) * b * (d * d) := by
  calc (d * b) ^ 3 = d * b * d * (b * d * b) := by simp only [pow_three]; group
    _ = d * b * d * (d * b * d) := by rw [← hd]
    _ = d * (b * (d * d) * b) * d := by group
    _ = b * (d * d) * b * d * d := by rw [← thereBack_mul hd]
    _ = _ := mul_assoc _ _ _

/-- The third power of a braiding chain commutes with its loop. -/
theorem commute_chain_cube (hd : d * b * d = b * d * b) : Commute ((d * b) ^ 3) b := by
  show (d * b) ^ 3 * b = b * (d * b) ^ 3
  rw [chain_cube hd]
  have h := thereBack_mul hd
  calc b * (d * d) * b * (d * d) * b = b * (d * d) * b * d * (d * b) := by group
    _ = d * (b * (d * d) * b) * (d * b) := by rw [h]
    _ = d * b * d * (d * b * d) * b := by group
    _ = b * d * b * (b * d * b) * b := by rw [hd]
    _ = b * d * b * b * (d * b * b) := by group
    _ = b * (d * b * (b * d * b) * b) := by group
    _ = b * (d * b * (d * b * d) * b) := by rw [hd]
    _ = b * (d * b) ^ 3 := by simp only [pow_three]; group
    _ = _ := by rw [chain_cube hd]

/-- **The lantern of a torus moves the skipped pair to the last.** -/
theorem eq_conj_of_lantern (hd : d * b * d = b * d * b) (hf : f * b * f = b * f * b)
    (hdf : Commute d f)
    (hl : (d * b) ^ 3 * (d * b) ^ 3 * f * y = halfSquare b d f * (d * d)) :
    y = (d * b) ^ 3 * f * ((d * b) ^ 3)⁻¹ := by
  have hC := chain_cube hd
  have hW : halfSquare b d f =
      b * (d * d) * b * (d * d) * (f * (b * (d * d) * b) * f) :=
    half_sq_eq hd hf hdf
  have ha := annular_braid hd hf hdf
  have hc := commute_thereBack_sq hd
  have hdd : f * (d * d) = d * d * f := (hdf.mul_left hdf).eq.symm
  generalize b * (d * d) * b = T at hC hW ha hc
  generalize d * d = u at hC hW hl hdd hc
  generalize (d * b) ^ 3 = C at hC hl ⊢
  have h1 : f * C * f * C = C * f * C * f := by
    subst hC
    calc f * (T * u) * f * (T * u) = f * T * (u * f) * T * u := by group
      _ = f * T * f * (u * T) * u := by rw [← hdd]; group
      _ = f * T * f * T * (u * u) := by rw [← hc]; group
      _ = T * (f * T * (f * u) * u) := by rw [ha]; group
      _ = T * (f * (T * u) * (u * f)) := by
        rw [← hdd]
        calc T * (f * T * (f * u) * u) = T * (f * T * (u * f) * u) := by rw [hdd]
          _ = T * (f * (T * u) * (f * u)) := by group
      _ = T * (f * (u * T) * (u * f)) := by rw [hc]
      _ = T * ((f * u) * T * u * f) := by group
      _ = _ := by rw [hdd]; group
  have h2 : C * f * y = f * C * f := by
    calc C * f * y = C⁻¹ * (C * C * f * y) := by group
      _ = f * T * f * u := by rw [hl, hW, hC]; group
      _ = f * T * (u * f) := by rw [← hdd]; group
      _ = _ := by rw [hC]; group
  calc y = (C * f)⁻¹ * (f * C * f * C) * C⁻¹ := by rw [← h2]; group
    _ = _ := by rw [h1]; group

/-- The pair of a handle and a letter behind it skipping the middle end. -/
def skipElement (I : ℕ → ℕ → G) (j t : ℕ) : G :=
  (I (2 * j) (2 * j + 2))⁻¹ * (I (2 * j) t * I (2 * j + 2) t * I (2 * j + 1) (2 * j + 2) *
    I (2 * j) (2 * j + 1) * (I (2 * j + 1) t)⁻¹)

/-- The letter in front of a pair, its first end and the letters behind, skipping the second
end. -/
def crossElement (I : ℕ → ℕ → G) (j t : ℕ) : G :=
  (I (2 * j + 1) (2 * j + 4))⁻¹ * (I (2 * j + 1) t * I (2 * j + 4) t *
    I (2 * j + 3) (2 * j + 4) * I (2 * j + 1) (2 * j + 3) * (I (2 * j + 3) t)⁻¹)

/-- The tube joining a handle to the next one. -/
def joinElement (I : ℕ → ℕ → G) (j : ℕ) : G :=
  (I (2 * j + 2) (2 * j + 4))⁻¹ * ((skipElement I j (2 * j + 3))⁻¹ *
    (skipElement I j (2 * j + 4) * I (2 * j + 3) (2 * j + 4) * I (2 * j + 2) (2 * j + 3) *
      I (2 * j) (2 * j + 1)))

/-- The relations of the ends of one pair, its loop and the intervals ending by `n`. -/
structure IsHandle (I : ℕ → ℕ → G) (b : G) (j n : ℕ) : Prop where
  /-- The two ends of a pair are alike. -/
  ends_eq : I (2 * j) (2 * j + 1) = I (2 * j + 1) (2 * j + 2)
  /-- The end braids with the loop. -/
  braid : I (2 * j + 1) (2 * j + 2) * b * I (2 * j + 1) (2 * j + 2) =
    b * I (2 * j + 1) (2 * j + 2) * b
  /-- The pair is the sixth power of the chain. -/
  pair : I (2 * j) (2 * j + 2) =
    (I (2 * j + 1) (2 * j + 2) * b) ^ 3 * (I (2 * j + 1) (2 * j + 2) * b) ^ 3
  /-- With the letters behind, the skipped pair braids with the loop. -/
  skip_braid {t : ℕ} : 2 * j + 2 < t → t ≤ n →
    skipElement I j t * b * skipElement I j t = b * skipElement I j t * b
  /-- The torus relation with the letters behind. -/
  skip_torus {t : ℕ} : 2 * j + 2 < t → t ≤ n →
    halfSquare b (I (2 * j + 1) (2 * j + 2)) (skipElement I j t) = I (2 * j) t * I (2 * j + 2) t

/-- The relations of the loop `b` of a pair with the ends of the pair in front of it. -/
structure IsLinked (I : ℕ → ℕ → G) (b : G) (j n : ℕ) : Prop where
  /-- The letter in front with the first end braids with the loop. -/
  front_braid : I (2 * j + 1) (2 * j + 3) * b * I (2 * j + 1) (2 * j + 3) =
    b * I (2 * j + 1) (2 * j + 3) * b
  /-- The torus relation with a letter in front. -/
  front_torus : halfSquare b (I (2 * j + 3) (2 * j + 4)) (I (2 * j + 1) (2 * j + 3)) =
    I (2 * j + 1) (2 * j + 4) * I (2 * j + 1) (2 * j + 2)
  /-- The first letter in front with the first end, skipping one, braids with the loop. -/
  link_braid : skipElement I j (2 * j + 3) * b * skipElement I j (2 * j + 3) =
    b * skipElement I j (2 * j + 3) * b
  /-- The torus relation with that letter. -/
  link_torus : halfSquare b (I (2 * j + 3) (2 * j + 4)) (skipElement I j (2 * j + 3)) =
    skipElement I j (2 * j + 4) * I (2 * j) (2 * j + 1)
  /-- The intervals containing the pair or behind it keep its loop. -/
  commute_loop {t : ℕ} : 2 * j + 4 < t → t ≤ n →
    Commute b (I (2 * j + 1) (2 * j + 4)) ∧ Commute b (I (2 * j + 1) t) ∧
      Commute b (I (2 * j + 4) t)
  /-- The crossing pair braids with the loop. -/
  cross_braid {t : ℕ} : 2 * j + 4 < t → t ≤ n →
    crossElement I j t * b * crossElement I j t = b * crossElement I j t * b

/-- The relations of the intervals up to `n` along `g` handles with their loops. -/
structure IsHandleRow (I : ℕ → ℕ → G) (b : ℕ → G) (g n : ℕ) : Prop where
  /-- Intervals which do not cross commute. -/
  commute (s t s' t' : ℕ) : (s' ≤ s ∧ t ≤ t') ∨ t ≤ s' → Commute (I s t) (I s' t')
  /-- Each handle. -/
  handle {j : ℕ} : j < g → IsHandle I (b j) j n
  /-- Each two neighbours. -/
  linked {j : ℕ} : j + 1 < g → IsLinked I (b (j + 1)) j n

section Map

variable {G' : Type*} [Group G'] (φ : G →* G') {I : ℕ → ℕ → G} {I' : ℕ → ℕ → G'} {j i k n : ℕ}

theorem map_halfSquare (b d f : G) :
    φ (halfSquare b d f) = halfSquare (φ b) (φ d) (φ f) := by
  simp [halfSquare]

theorem map_skipElement (e : ∀ s t, t ≤ n → φ (I s t) = I' (2 * i + s) (2 * i + t)) {t : ℕ}
    (h₁ : 2 * j + 2 ≤ t) (h₂ : t ≤ n) :
    φ (skipElement I j t) = skipElement I' (i + j) (2 * i + t) := by
  simp only [skipElement, map_mul, map_inv]
  rw [e _ _ (h₁.trans h₂), e _ _ h₂, e _ _ h₂, e _ _ (h₁.trans h₂), e _ _ (by omega), e _ _ h₂]
  simp only [Nat.mul_add, Nat.add_assoc]

theorem map_crossElement (e : ∀ s t, t ≤ n → φ (I s t) = I' (2 * i + s) (2 * i + t)) {t : ℕ}
    (h₁ : 2 * j + 4 ≤ t) (h₂ : t ≤ n) :
    φ (crossElement I j t) = crossElement I' (i + j) (2 * i + t) := by
  simp only [crossElement, map_mul, map_inv]
  rw [e _ _ (h₁.trans h₂), e _ _ h₂, e _ _ h₂, e _ _ (h₁.trans h₂), e _ _ (by omega), e _ _ h₂]
  simp only [Nat.mul_add, Nat.add_assoc]

/-- A homomorphism keeping intervals, moved along the row, keeps the relations of a handle. -/
theorem IsHandle.map {b : G} (h : IsHandle I b j n) (hj : 2 * j + 2 ≤ n)
    (e : ∀ s t, t ≤ n → φ (I s t) = I' (2 * i + s) (2 * i + t)) (hk : i + j = k) :
    IsHandle I' (φ b) k (2 * i + n) := by
  subst hk
  have e' : ∀ s t, t ≤ n → ∀ {s' t'}, s' = 2 * i + s → t' = 2 * i + t → φ (I s t) = I' s' t' :=
    fun s t h _ _ a c => by rw [a, c]; exact e s t h
  have e₀ : φ (I (2 * j) (2 * j + 2)) = I' (2 * (i + j)) (2 * (i + j) + 2) :=
    e' _ _ hj (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← e' (2 * j) (2 * j + 1) (by omega) (by omega) (by omega), h.ends_eq]
    exact e' _ _ hj (by omega) (by omega)
  · rw [← e' (2 * j + 1) (2 * j + 2) hj (by omega) (by omega), ← map_mul, ← map_mul, h.braid,
      map_mul, map_mul]
  · rw [← e₀, ← e' (2 * j + 1) (2 * j + 2) hj (by omega) (by omega), h.pair]
    simp
  all_goals
    intro t h₁ h₂
    obtain ⟨t, rfl⟩ : ∃ u, t = 2 * i + u := ⟨t - 2 * i, by omega⟩
    rw [← map_skipElement φ e (j := j) (show 2 * j + 2 ≤ t by omega) (show t ≤ n by omega)]
  · rw [← map_mul, ← map_mul, h.skip_braid (by omega) (by omega), map_mul, map_mul]
  · rw [← e' (2 * j + 1) (2 * j + 2) hj (by omega) (by omega), ← map_halfSquare,
      h.skip_torus (show 2 * j + 2 < t by omega) (by omega), map_mul]
    exact congrArg₂ (· * ·) (e' _ _ (by omega) (by omega) rfl) (e' _ _ (by omega) (by omega) rfl)

/-- A homomorphism keeping intervals, moved along the row, keeps the relations of neighbours. -/
theorem IsLinked.map {b : G} (h : IsLinked I b j n) (hj : 2 * j + 4 ≤ n)
    (e : ∀ s t, t ≤ n → φ (I s t) = I' (2 * i + s) (2 * i + t)) (hk : i + j = k) :
    IsLinked I' (φ b) k (2 * i + n) := by
  subst hk
  have e' : ∀ s t, t ≤ n → ∀ {s' t'}, s' = 2 * i + s → t' = 2 * i + t → φ (I s t) = I' s' t' :=
    fun s t h _ _ a c => by rw [a, c]; exact e s t h
  have ek := map_skipElement φ e (j := j) (show 2 * j + 2 ≤ 2 * j + 3 by omega) (by omega)
  rw [show 2 * i + (2 * j + 3) = 2 * (i + j) + 3 by omega] at ek
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e' (2 * j + 1) (2 * j + 3) (by omega) (by omega) (by omega), ← map_mul, ← map_mul,
      h.front_braid, map_mul, map_mul]
  · rw [← e' (2 * j + 3) (2 * j + 4) hj (by omega) (by omega),
      ← e' (2 * j + 1) (2 * j + 3) (by omega) (by omega) (by omega), ← map_halfSquare,
      h.front_torus, map_mul]
    exact congrArg₂ (· * ·) (e' _ _ hj (by omega) (by omega))
      (e' _ _ (by omega) (by omega) (by omega))
  · rw [← ek, ← map_mul, ← map_mul, h.link_braid, map_mul, map_mul]
  · rw [← e' (2 * j + 3) (2 * j + 4) hj (by omega) (by omega), ← ek, ← map_halfSquare,
      h.link_torus, map_mul, map_skipElement φ e (by omega) hj,
      show 2 * i + (2 * j + 4) = 2 * (i + j) + 4 by omega]
    exact congrArg _ (e' _ _ (by omega) (by omega) (by omega))
  all_goals
    intro t h₁ h₂
    obtain ⟨t, rfl⟩ : ∃ u, t = 2 * i + u := ⟨t - 2 * i, by omega⟩
  · obtain ⟨c₁, c₂, c₃⟩ := h.commute_loop (t := t) (by omega) (by omega)
    rw [← e' (2 * j + 1) (2 * j + 4) hj (by omega) (by omega),
      ← e' (2 * j + 1) t (by omega) (by omega) rfl, ← e' (2 * j + 4) t (by omega) (by omega) rfl]
    have k : ∀ {x : G}, Commute b x → Commute (φ b) (φ x) := fun {x} c =>
      (map_mul φ b x).symm.trans ((congrArg φ c.eq).trans (map_mul φ x b))
    exact ⟨k c₁, k c₂, k c₃⟩
  · rw [← map_crossElement φ e (j := j) (show 2 * j + 4 ≤ t by omega) (show t ≤ n by omega),
      ← map_mul, ← map_mul, h.cross_braid (by omega) (by omega), map_mul, map_mul]

end Map

namespace IsHandleRow

variable {I : ℕ → ℕ → G} {b : ℕ → G} {H : Subgroup G} {g n j t : ℕ} (h : IsHandleRow I b g n)
include h

/-- The skipped pair commutes with the end it skips. -/
theorem commute_skipElement (hj : j < g) (ht : 2 * j + 2 ≤ t) :
    Commute (I (2 * j + 1) (2 * j + 2)) (skipElement I j t) := by
  rw [skipElement, (h.handle hj).ends_eq]
  refine (h.commute _ _ _ _ (by omega)).inv_right.mul_right ?_
  refine ((((h.commute _ _ _ _ (by omega)).mul_right (h.commute _ _ _ _ (by omega))).mul_right
    (Commute.refl _)).mul_right (Commute.refl _)).mul_right (h.commute _ _ _ _ (by omega)).inv_right

/-- The last pair is the skipped one moved by the chain. -/
theorem last_eq (hj : j < g) (h₁ : 2 * j + 2 < t) (h₂ : t ≤ n) :
    I (2 * j + 1) t = (I (2 * j + 1) (2 * j + 2) * b j) ^ 3 * skipElement I j t *
      ((I (2 * j + 1) (2 * j + 2) * b j) ^ 3)⁻¹ := by
  have hh := h.handle hj
  refine eq_conj_of_lantern hh.braid (hh.skip_braid h₁ h₂) (h.commute_skipElement hj h₁.le) ?_
  rw [← hh.pair, hh.skip_torus h₁ h₂, skipElement, hh.ends_eq]
  group

/-- **The joining tube is the skipped end moved by the chain of the next handle.** -/
theorem join_eq (hj : j + 1 < g) :
    joinElement I j = ((I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3)⁻¹ *
      skipElement I j (2 * j + 3) * (I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3 := by
  have hh := h.handle hj
  have hd : I (2 * j + 3) (2 * j + 4) * b (j + 1) * I (2 * j + 3) (2 * j + 4) =
      b (j + 1) * I (2 * j + 3) (2 * j + 4) * b (j + 1) := hh.braid
  have he : I (2 * j + 2) (2 * j + 3) = I (2 * j + 3) (2 * j + 4) := hh.ends_eq
  have hp : I (2 * j + 2) (2 * j + 4) = (I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3 *
      (I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3 := hh.pair
  have hdf : ∀ s u, (s ≤ 2 * j + 3 ∧ 2 * j + 4 ≤ u) ∨ u ≤ 2 * j + 3 →
      Commute (I (2 * j + 3) (2 * j + 4)) (I s u) := fun s u k => k.elim
    (fun k => h.commute _ _ _ _ (Or.inl k)) (fun k => (h.commute _ _ _ _ (Or.inr k)).symm)
  have hPP : ∀ s u, (s ≤ 2 * j + 2 ∧ 2 * j + 4 ≤ u) ∨ u ≤ 2 * j + 2 →
      Commute (I (2 * j + 2) (2 * j + 4)) (I s u) := fun s u k => k.elim
    (fun k => h.commute _ _ _ _ (Or.inl k)) (fun k => (h.commute _ _ _ _ (Or.inr k)).symm)
  have e : I (2 * j + 2) (2 * j + 4) * joinElement I j * (I (2 * j + 2) (2 * j + 4))⁻¹ =
      (I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3 * skipElement I j (2 * j + 3) *
        ((I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3)⁻¹ := by
    refine eq_conj_of_lantern hd (h.linked hj).link_braid ?_ ?_
    · rw [skipElement]
      exact (hdf _ _ (by omega)).inv_right.mul_right (((((hdf _ _ (by omega)).mul_right
        (hdf _ _ (by omega))).mul_right (hdf _ _ (by omega))).mul_right
          (hdf _ _ (by omega))).mul_right
          (hdf _ _ (by omega)).inv_right)
    · rw [(h.linked hj).link_torus, ← hp, joinElement, he]
      have k₁ : Commute (I (2 * j + 2) (2 * j + 4)) (skipElement I j (2 * j + 4)) := by
        rw [skipElement]
        exact (hPP _ _ (by omega)).inv_right.mul_right (((((hPP _ _ (by omega)).mul_right
          (hPP _ _ (by omega))).mul_right (hPP _ _ (by omega))).mul_right
            (hPP _ _ (by omega))).mul_right (hPP _ _ (by omega)).inv_right)
      have k₂ : Commute (I (2 * j + 2) (2 * j + 4)) (I (2 * j + 3) (2 * j + 4)) :=
        (hdf _ _ (by omega)).symm
      generalize skipElement I j (2 * j + 3) = K
      generalize skipElement I j (2 * j + 4) = L at k₁
      have k₃ := hdf (2 * j) (2 * j + 1) (by omega)
      have k₄ := hPP (2 * j) (2 * j + 1) (by omega)
      generalize I (2 * j + 2) (2 * j + 4) = P at k₁ k₂ k₄
      generalize I (2 * j + 3) (2 * j + 4) = d at k₂ k₃
      generalize I (2 * j) (2 * j + 1) = a at k₃ k₄
      have k : Commute P (L * d * d * a) := ((k₁.mul_right k₂).mul_right k₂).mul_right k₄
      rw [show P * K * (P * (P⁻¹ * (K⁻¹ * (L * d * d * a))) * P⁻¹) =
        P * (L * d * d * a) * P⁻¹ by group]
      rw [k.eq, show L * d * d * a * P * P⁻¹ = L * (d * d) * a by group, mul_assoc L,
        (k₃.mul_left k₃).eq, mul_assoc]
  rw [hp] at e
  calc joinElement I j = ((I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3 *
        (I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3)⁻¹ *
      ((I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3 * skipElement I j (2 * j + 3) *
        ((I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3)⁻¹) *
      ((I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3 *
        (I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3) := by rw [← e]; group
    _ = _ := by group

variable (hend : ∀ i, i < g → I (2 * i + 1) (2 * i + 2) ∈ H) (hloop : ∀ i, i < g → b i ∈ H)
include hend hloop

omit h in
/-- The chain of a handle lies in the subgroup. -/
theorem chain_mem (hj : j < g) : (I (2 * j + 1) (2 * j + 2) * b j) ^ 3 ∈ H :=
  pow_mem (mul_mem (hend j hj) (hloop j hj)) 3

/-- The last pair gives the skipped one. -/
theorem skipElement_mem (hj : j < g) (h₁ : 2 * j + 2 < t) (h₂ : t ≤ n)
    (hm : I (2 * j + 1) t ∈ H) : skipElement I j t ∈ H := by
  have hC := chain_mem hend hloop hj
  have e := h.last_eq hj h₁ h₂
  generalize (I (2 * j + 1) (2 * j + 2) * b j) ^ 3 = C at hC e
  rw [show skipElement I j t = C⁻¹ * I (2 * j + 1) t * C by rw [e]; group]
  exact mul_mem (mul_mem (inv_mem hC) hm) hC

/-- An interval from the first end of a pair from the intervals behind. -/
theorem even_mem (hj : j < g) (h₁ : 2 * j + 2 < t) (h₂ : t ≤ n)
    (hlast : I (2 * j + 1) t ∈ H) (hrest : I (2 * j + 2) t ∈ H) : I (2 * j) t ∈ H := by
  rw [← mul_inv_cancel_right (I (2 * j) t) (I (2 * j + 2) t), ← (h.handle hj).skip_torus h₁ h₂]
  have hf := h.skipElement_mem hend hloop hj h₁ h₂ hlast
  have hd := hend j hj
  have hx := mul_mem (mul_mem (mul_mem (hloop j hj) (mul_mem hd hf)) (hloop j hj)) (mul_mem hd hf)
  exact mul_mem (mul_mem hx hx) (inv_mem hrest)

variable (hn : 2 * g ≤ n) (hlink : ∀ i, i + 1 < g → joinElement I i ∈ H)
include hn hlink

/-- A letter in front of a pair with its first end. -/
theorem front_mem (hj : j + 1 < g) : I (2 * j + 1) (2 * j + 3) ∈ H := by
  have hC : (I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3 ∈ H := chain_mem hend hloop hj
  have hl := hlink j hj
  have e := h.join_eq hj
  generalize (I (2 * j + 3) (2 * j + 4) * b (j + 1)) ^ 3 = C at hC e
  have hs : skipElement I j (2 * j + 3) ∈ H := by
    rw [show skipElement I j (2 * j + 3) = C * joinElement I j * C⁻¹ by rw [e]; group]
    exact mul_mem (mul_mem hC hl) (inv_mem hC)
  rw [h.last_eq (by omega) (show 2 * j + 2 < 2 * j + 3 by omega) (by omega)]
  exact mul_mem (mul_mem (chain_mem hend hloop (by omega)) hs)
    (inv_mem (chain_mem hend hloop (by omega)))

/-- A letter in front of a pair with both of its ends. -/
theorem odd_short_mem (hj : j + 1 < g) : I (2 * j + 1) (2 * j + 4) ∈ H := by
  rw [← mul_inv_cancel_right (I (2 * j + 1) (2 * j + 4)) (I (2 * j + 1) (2 * j + 2)),
    ← (h.linked hj).front_torus]
  have hd : I (2 * j + 3) (2 * j + 4) ∈ H := hend (j + 1) hj
  have hb := hloop (j + 1) hj
  have hf := h.front_mem hend hloop hn hlink hj
  have hx := mul_mem (mul_mem (mul_mem hb (mul_mem hd hf)) hb) (mul_mem hd hf)
  exact mul_mem (mul_mem hx hx) (inv_mem (hend j (by omega)))

/-- An interval over a pair from a letter in front of it, from shorter ones. -/
theorem odd_mem (hj : j + 1 < g) (h₁ : 2 * j + 4 < t) (h₂ : t ≤ n)
    (hlast : I (2 * j + 3) t ∈ H) (hrest : I (2 * j + 4) t ∈ H) : I (2 * j + 1) t ∈ H := by
  obtain ⟨hcb, hab, hnb⟩ := (h.linked hj).commute_loop h₁ h₂
  have hfb := (h.linked hj).cross_braid h₁ h₂
  have heb : I (2 * j + 3) t * b (j + 1) * I (2 * j + 3) t =
      b (j + 1) * I (2 * j + 3) t * b (j + 1) := by
    have hs := (h.handle hj).skip_braid (t := t) (by omega) h₂
    have hC := commute_chain_cube (h.handle hj).braid
    have e := h.last_eq (j := j + 1) hj (by omega) h₂
    rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega] at e hC
    generalize (I (2 * j + 3) (2 * (j + 1) + 2) * b (j + 1)) ^ 3 = C at hC e
    generalize skipElement I (j + 1) t = f at hs e
    rw [e]
    calc C * f * C⁻¹ * b (j + 1) * (C * f * C⁻¹)
        = C * f * (C⁻¹ * b (j + 1) * C) * f * C⁻¹ := by group
      _ = C * (f * b (j + 1) * f) * C⁻¹ := by
          rw [mul_assoc C⁻¹, ← hC.eq, inv_mul_cancel_left]; group
      _ = C * b (j + 1) * f * (b (j + 1) * C⁻¹) := by rw [hs]; group
      _ = b (j + 1) * C * f * (C⁻¹ * b (j + 1)) := by rw [hC.eq, hC.symm.inv_right.eq]
      _ = _ := by group
  have hd : I (2 * j + 3) (2 * j + 4) ∈ H := hend (j + 1) hj
  have hq : I (2 * j + 1) (2 * j + 3) * I (2 * j + 3) (2 * j + 4) ∈ H :=
    mul_mem (h.front_mem hend hloop hn hlink hj) hd
  have hT : b (j + 1) * (I (2 * j + 1) (2 * j + 3) * I (2 * j + 3) (2 * j + 4)) * b (j + 1) ∈ H :=
    mul_mem (mul_mem (hloop (j + 1) hj) hq) (hloop (j + 1) hj)
  have c₁ : ∀ s u, (s ≤ 2 * j + 1 ∧ 2 * j + 3 ≤ u) ∨ 2 * j + 3 ≤ s →
      Commute (I (2 * j + 1) (2 * j + 3)) (I s u) := fun s u hsu => h.commute _ _ _ _ hsu
  have c₂ : ∀ s u, (s ≤ 2 * j + 3 ∧ 2 * j + 4 ≤ u) ∨ 2 * j + 4 ≤ s →
      Commute (I (2 * j + 3) (2 * j + 4)) (I s u) := fun s u hsu => h.commute _ _ _ _ hsu
  let c := I (2 * j + 1) (2 * j + 4)
  let Z := I (2 * j + 1) t * I (2 * j + 4) t
  let q := I (2 * j + 1) (2 * j + 3) * I (2 * j + 3) (2 * j + 4)
  have hqf : Commute q (crossElement I j t) := by
    refine Commute.mul_left ?_ ?_ <;> rw [crossElement]
    · exact (c₁ _ _ (by omega)).inv_right.mul_right (((((c₁ _ _ (by omega)).mul_right
        (c₁ _ _ (by omega))).mul_right (c₁ _ _ (by omega))).mul_right (Commute.refl _)).mul_right
          (c₁ _ _ (by omega)).inv_right)
    · exact (c₂ _ _ (by omega)).inv_right.mul_right (((((c₂ _ _ (by omega)).mul_right
        (c₂ _ _ (by omega))).mul_right (Commute.refl _)).mul_right
          (c₁ _ _ (by omega)).symm).mul_right (c₂ _ _ (by omega)).inv_right)
  have hZq : Commute Z q :=
    (((c₁ _ _ (by omega)).mul_right (c₁ _ _ (by omega))).symm).mul_right
      ((c₂ _ _ (by omega)).mul_right (c₂ _ _ (by omega))).symm
  have hZb : Commute Z (b (j + 1)) := hab.symm.mul_left hnb.symm
  have hl : crossElement I j t * I (2 * j + 3) t * c = Z * q := by
    have hcZ : Commute c (Z * q) :=
      (((h.commute _ _ _ _ (by omega)).mul_right (h.commute _ _ _ _ (by omega)))).mul_right
        ((c₁ _ _ (by omega)).symm.mul_right (c₂ _ _ (by omega)).symm)
    have e : c * (crossElement I j t * I (2 * j + 3) t) = Z * q := by
      show I (2 * j + 1) (2 * j + 4) * (crossElement I j t * I (2 * j + 3) t) =
        I (2 * j + 1) t * I (2 * j + 4) t *
          (I (2 * j + 1) (2 * j + 3) * I (2 * j + 3) (2 * j + 4))
      rw [(c₁ (2 * j + 3) (2 * j + 4) (Or.inr le_rfl)).eq, crossElement]
      group
    calc crossElement I j t * I (2 * j + 3) t * c
        = c⁻¹ * (c * (crossElement I j t * I (2 * j + 3) t)) * c := by group
      _ = _ := by rw [e, mul_assoc, ← hcZ.eq, inv_mul_cancel_left]
  have hm := flip_eq_move hfb heb hqf hcb.symm hZb hZq hl
  have hf : crossElement I j t ∈ H := by
    have e : crossElement I j t = (b (j + 1) * q * b (j + 1))⁻¹ * I (2 * j + 3) t *
        (b (j + 1) * q * b (j + 1)) := by rw [hm]; group
    rw [e]
    exact mul_mem (mul_mem (inv_mem hT) hlast) hT
  have e : I (2 * j + 1) t =
      crossElement I j t * I (2 * j + 3) t * c * q⁻¹ * (I (2 * j + 4) t)⁻¹ := by
    rw [hl, mul_inv_cancel_right]
    exact (mul_inv_cancel_right _ _).symm
  rw [e]
  exact mul_mem (mul_mem (mul_mem (mul_mem hf hlast) (h.odd_short_mem hend hloop hn hlink hj))
    (inv_mem hq))
    (inv_mem hrest)

/-- **The intervals are generated by the ends, the loops and the joining tubes.** -/
theorem interval_mem (s t : ℕ) (hst : s < t) (ht : t ≤ 2 * g) : I s t ∈ H := by
  obtain ⟨k, hk⟩ : ∃ k, t - s ≤ k := ⟨t - s, le_rfl⟩
  induction k generalizing s t with
  | zero => omega
  | succ k ih =>
    rcases Nat.even_or_odd s with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul] at *
      have hj : j < g := by omega
      rcases (show t = 2 * j + 1 ∨ t = 2 * j + 2 ∨ 2 * j + 2 < t by omega) with rfl | rfl | h₁
      · rw [(h.handle hj).ends_eq]
        exact hend j hj
      · rw [(h.handle hj).pair]
        exact mul_mem (chain_mem hend hloop hj) (chain_mem hend hloop hj)
      · exact h.even_mem hend hloop hj h₁ (by omega)
          (ih _ _ (by omega) ht (by omega)) (ih _ _ h₁ ht (by omega))
    · rcases (show t = 2 * j + 2 ∨ t = 2 * j + 3 ∨ t = 2 * j + 4 ∨ 2 * j + 4 < t by omega) with
        rfl | rfl | rfl | h₁
      · exact hend j (by omega)
      · exact h.front_mem hend hloop hn hlink (by omega)
      · exact h.odd_short_mem hend hloop hn hlink (by omega)
      · exact h.odd_mem hend hloop hn hlink (by omega) h₁ (by omega)
          (ih _ _ (by omega) ht (by omega)) (ih _ _ h₁ ht (by omega))

end IsHandleRow

end BordismPresentation.Push
